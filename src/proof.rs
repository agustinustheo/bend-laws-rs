//! Kani proof support: the same laws and machines, checked for every value
//! up to a bound instead of on samples.
//!
//! This module exists only under `cargo kani` (`cfg(kani)`). The crate gains no
//! dependency: Kani supplies the `kani` crate itself.
//!
//! - [`any_bend`]: a symbolic value of any [`Bend`] type, standing for every
//!   value up to a depth.
//! - [`prove_bounded`]: every sequence of at most `depth` actions, with every
//!   action value, keeps a [`Machine`]'s invariant.
//! - [`prove_inductive`]: the invariant holds initially and every action
//!   preserves it, so it holds after any number of steps.
//!
//! Keep `Machine::check` cheap for Kani: return fixed messages
//! (`Err("balance over the cap".into())`), not `format!` of state values.
//! Kani has to model the formatter on symbolic values, which can fail to
//! finish. To see the values of a failing run, ask Kani for them:
//! `cargo kani -Z concrete-playback --concrete-playback=print`.
//!
//! A passing harness is a proof within its bound, by Kani's model of Rust. It
//! is not a proof for unbounded inputs, except for [`prove_inductive`], whose
//! conclusion holds for every trace length.
//!
//! What a pass assumes:
//! - Every value is reachable through `kani::any()`. A derived `Arbitrary`
//!   covers every value; a hand-written one that covers fewer weakens the
//!   proof, and one that never satisfies `check` makes [`prove_inductive`]
//!   pass vacuously.
//! - [`any_bend`] builds values with `map_layer` and `embed`, so it covers
//!   every value only if those are correct. A `map_layer` or `embed` that
//!   rewrites a field also removes the inputs that would expose it, and the
//!   laws pass on what is left. `bend_laws!` therefore also checks
//!   `map_layer_identity` (on an arbitrary `Layer<u8>`) and `project_embed`
//!   (on [`any_layer`]), whose inputs are not built that way.
//! - The type has a non-recursive variant. Otherwise no finite value exists,
//!   [`any_bend`] prunes every path, and the harness passes vacuously.
//!
//! To check that a harness is not vacuous, add
//! `kani::cover!(condition)` for a case it should reach; Kani reports
//! whether the condition is satisfiable. An unsatisfiable cover is reported
//! but does not fail the harness. [`prove_bounded`] and [`prove_inductive`]
//! include one for "some action is accepted".
//!
//! `#[kani::should_panic]` passes on any panic, including an overflow inside
//! `step`. When you use it to show a bug exists, check once without it that
//! the failing check is the invariant.

use crate::Bend;
use crate::explore::Machine;

/// A symbolic value of `T`, standing for every value of `T` at most
/// `max_depth` levels deep at once.
///
/// It grows the value with [`Bend::bend`]: each layer is `kani::any()`, so
/// every variant and every non-recursive field value is possible, and a
/// recursive field is only allowed while depth remains.
///
/// Needs `T::Layer<()>: kani::Arbitrary`. For a `bend_type!` type, add
/// `#[cfg_attr(kani, derive(kani::Arbitrary))]` to its attributes: they are
/// copied to the generated `Layer` too.
///
/// A harness calling this needs `#[kani::unwind(n)]` with `n > max_depth`,
/// because folding the value recurses once per level.
///
/// If no variant of `T` is free of recursive fields, there is no value to
/// produce and every path is pruned, so the harness passes vacuously.
pub fn any_bend<T: Bend>(max_depth: u32) -> T
where
    T::Layer<()>: ::kani::Arbitrary,
{
    T::bend(max_depth, &mut |left: u32| {
        let layer: T::Layer<()> = ::kani::any();
        T::map_layer(layer, |()| {
            // Choosing a variant with a recursive field needs depth left.
            ::kani::assume(left > 0);
            left - 1
        })
    })
}

/// One symbolic layer of `T` whose children are [`any_bend`] values at most
/// `max_depth - 1` deep, so the value it describes is at most `max_depth`
/// deep. The layer itself is not built with `map_layer` or `embed`'s output,
/// so laws checked on it are not hidden by a bug in them.
pub fn any_layer<T: Bend>(max_depth: u32) -> T::Layer<T>
where
    T::Layer<()>: ::kani::Arbitrary,
{
    let layer: T::Layer<()> = ::kani::any();
    T::map_layer(layer, |()| {
        ::kani::assume(max_depth > 0);
        any_bend::<T>(max_depth - 1)
    })
}

/// Every sequence of at most `depth` actions from `m.init()`, with every value
/// of each action, keeps `m.check`.
///
/// Unlike [`explore`](crate::explore::explore), actions are `kani::any()`
/// rather than the list from `m.actions`, so values you would not think to
/// list (`u32::MAX`, an off-by-one boundary) are covered. `m.step` must reject
/// (return `None`) any action that is invalid in a state.
///
/// Call it from a harness with `#[kani::unwind(n)]`, `n > depth`.
pub fn prove_bounded<M: Machine>(m: &M, depth: usize)
where
    M::Action: ::kani::Arbitrary,
{
    let mut state = m.init();
    assert!(
        m.check(&state).is_ok(),
        "the initial state breaks the invariant"
    );
    for _ in 0..depth {
        let action: M::Action = ::kani::any();
        if let Some(next) = m.step(&state, &action) {
            ::kani::cover!(true, "some action is accepted");
            state = next;
            assert!(
                m.check(&state).is_ok(),
                "an action sequence breaks the invariant"
            );
        }
    }
}

/// The invariant holds for `m.init()`, and from *any* state satisfying it,
/// *any* action keeps it. By induction it then holds after any number of
/// steps, with no depth bound.
///
/// "Any" means every value `kani::any()` produces, so the `Arbitrary` impls
/// of `State` and `Action` must cover every value (a derived one does). A
/// machine that rejects every action passes trivially; the cover
/// "some action is accepted" shows whether that happened.
///
/// A failure does not always mean a reachable bug: the invariant may be too
/// weak to imply itself (it admits an unreachable state from which a step
/// breaks it). Kani's concrete playback shows the state; strengthen `m.check`
/// to rule it out, or use [`prove_bounded`] to see whether it is reachable.
pub fn prove_inductive<M: Machine>(m: &M)
where
    M::State: ::kani::Arbitrary,
    M::Action: ::kani::Arbitrary,
{
    assert!(
        m.check(&m.init()).is_ok(),
        "the initial state breaks the invariant"
    );
    let state: M::State = ::kani::any();
    ::kani::assume(m.check(&state).is_ok());
    let action: M::Action = ::kani::any();
    if let Some(next) = m.step(&state, &action) {
        ::kani::cover!(true, "some action is accepted");
        assert!(m.check(&next).is_ok(), "the invariant is not inductive");
    }
}
