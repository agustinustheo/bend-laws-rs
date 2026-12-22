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
//! finish. The trace in Kani's counterexample shows the values anyway.
//!
//! A passing harness is a proof within its bound, by Kani's model of Rust. It
//! is not a proof for unbounded inputs, except for [`prove_inductive`], whose
//! conclusion holds for every trace length.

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
/// A failure does not always mean a reachable bug: the invariant may be too
/// weak to imply itself (it admits an unreachable state from which a step
/// breaks it). Kani's counterexample shows the state; strengthen `m.check`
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
        assert!(m.check(&next).is_ok(), "the invariant is not inductive");
    }
}
