# bend-laws

[Bend](https://bend-lang.com)'s `fold` and `bend` for Rust, the algebraic laws behind them as executable checks, and a bounded state-machine explorer built on the same idea. `no_std` (with `alloc`) by default, `std` optional, so it works in Polkadot SDK runtime crates as well as ordinary ones.

## Bend in Rust

In Bend, `~` marks a recursive field, `fold` consumes a structure bottom-up and `bend` grows one from a seed:

```text
type Tree: Node { ~left, ~right } | Leaf { value }
```

The same shape in Rust:

```rust
use bend_laws::{bend, bend_type, fold};

bend_type! {
    #[derive(Clone, Debug, PartialEq)]
    mod tree: Tree<T> {
        Node { ~left, ~right },
        Leaf { value: T },
    }
}
use tree::{Layer, Tree};

// bend d = 0: when d < 10: Node { fork(d+1), fork(d+1) } else: Leaf { d }
let t = bend!(Tree<u32>; d = 0 => if d < 10 {
    Layer::Node { left: fork(d + 1), right: fork(d + 1) }
} else {
    Layer::Leaf { value: d }
});

// fold t: Node => left + right, Leaf => value
let total = fold!(t;
    Layer::Node { left, right } => left + right,
    Layer::Leaf { value } => value as u64,
);
```

`bend_type!` generates the recursive type, its one-layer base functor `Layer<T, R>` (recursive fields become `R`), and an impl of the `Bend` trait:

| Method | Meaning |
|--------|---------|
| `fold` | catamorphism: consume bottom-up |
| `bend` | anamorphism: grow from a seed, `fork(x)` seeds a child |
| `hylo` | `fold(bend(seed))` without building the structure in memory |
| `fold_par` (`std`) | fold sibling subtrees on separate threads, as Bend does |

Attributes on the type are copied to both generated enums, so SCALE derives (`Encode`, `Decode`, `TypeInfo`) work. `no-std-check/` is a `#![no_std]` crate that does this and builds for `wasm32v1-none`, a target that has only `core` and `alloc`.

## The laws

`laws::*` checks the properties that make it safe to rewrite and parallelise folds. Each panics with a message naming the broken law:

| Law | Statement |
|-----|-----------|
| `reflection` | `fold(embed) = id` |
| `iso` | `embed . project = id` |
| `functor_identity` | `map_layer(l, id) = l` |
| `hylo_fusion` | `fold(bend(s)) = hylo(s)` |
| `fold_fusion` | if `h . alg = alg2 . map(h)` then `h . fold(alg) = fold(alg2)` |
| `parallel_fold` (`std`) | for a pure algebra, `fold_par = fold` |

`bend_laws!` turns the structural ones into `#[test]`s from sample values.

## Bounded state-machine exploration

`explore::explore` checks an invariant over every action sequence up to a given length, and returns a shortest sequence that breaks it. It is written as a `hylo`: `bend` grows the tree of action sequences from the initial state and `fold` searches it, so the tree is never stored and memory stays proportional to the depth.

```rust
use bend_laws::explore::{explore, Machine};

struct Counter;
#[derive(Clone, Copy, Debug, PartialEq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]   // lets Kani pick any `Op`
enum Op { Inc, Dec }

impl Machine for Counter {
    type State = i32;
    type Action = Op;
    fn init(&self) -> i32 { 0 }
    fn actions(&self, _: &i32) -> Vec<Op> { vec![Op::Inc, Op::Dec] }
    fn step(&self, &n: &i32, a: &Op) -> Option<i32> {   // None = rejected
        Some(match a { Op::Inc => n + 1, Op::Dec => n - 1 })
    }
    fn check(&self, &n: &i32) -> Result<(), String> {
        if n >= 0 { Ok(()) } else { Err("counter below zero".into()) }
    }
}

let cx = explore(&Counter, 4).unwrap();
assert_eq!(cx.trace, [Op::Dec]);
assert_eq!(cx.violation, "counter below zero");
```

`step` can call real code, for example dispatch a call in a mock runtime and replay the accepted actions, so the check runs on the implementation itself.

## Tracking known defects

`finding!` ties a known defect to a law that returns `Err(evidence)` while the defect reproduces, and to a status:

```rust
bend_laws::finding! {
    /// Counter could go below zero.
    BUG_042: fixed => counter_law()
}
```

| Status | Defect reproduces | Defect gone |
|--------|-------------------|-------------|
| `open`, `accepted` | passes, prints the evidence | fails: mark it `fixed` |
| `fixed` | fails: regression, prints the evidence | passes |

A fix therefore has to change the status, and from then on the test guards against the defect coming back.

Don't commit `open` reproducers of security bugs to a public repository: an `open` law is a working exploit until the fix is deployed. Keep those private and publish the law as `fixed` with the fix.

## Proofs with Kani

Tests check samples. [Kani](https://github.com/model-checking/kani) checks every value up to a bound, by compiling the code to a SAT problem. The same laws and machines can be checked both ways. The crate gains no dependency: `cargo kani` supplies the `kani` crate and sets `cfg(kani)`, and the `bend_laws::proof` module exists only then.

```sh
cargo install --locked kani-verifier && cargo kani setup   # once
cargo kani --workspace --tests
```

Your own `#[cfg(kani)]` and `#[cfg_attr(kani, ...)]` items need `cfg(kani)` declared, or `rustc` warns about an unknown cfg:

```toml
[lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ['cfg(kani)'] }
```

**Laws for every value up to a depth.** Derive `kani::Arbitrary` under `cfg(kani)` (the attribute is copied to the generated `Layer`), and add `kani_depth`:

```rust
bend_type! {
    #[derive(Clone, Debug, PartialEq)]
    #[cfg_attr(kani, derive(kani::Arbitrary))]
    mod tree: Tree<T> { Node { ~left, ~right }, Leaf { value: T } }
}
bend_laws! { tree_laws for Tree<u32>, samples = [grow(3)], kani_depth = 2 }
```

The `#[test]`s still run on the samples; `cargo kani` also proves `reflection`, `iso` and `functor_identity` for every tree of depth at most 2 and every `u32` in its leaves. `any_bend` builds those trees with `map_layer` and `embed`, so a bug in them could hide its own counterexamples; two more harnesses, `map_layer_identity` and `project_embed`, check them on inputs not built that way. `proof::any_bend::<T>(depth)` gives that symbolic value for your own harnesses. Cost grows quickly with depth: for the binary tree in `tests/tree.rs`, depth 2 takes 10 to 35 seconds per law, depth 3 minutes. `kani_depth` is 0 to 6, and each harness gets `#[kani::unwind(depth + 2)]`. That bound covers every loop in the harness, so a type whose fields loop when compared or cloned (an array, a `Vec`) needs `kani_unwind = <n>` as well (more than 32 for `Tree<[u32; 8]>`: comparing it loops over 32 bytes).

**Machines with every action value.** `explore` tries only the actions you list. `proof::prove_bounded` draws each action from `kani::any()`, so a value nobody lists is covered too. `proof::prove_inductive` proves the invariant holds initially and that any action from any state satisfying it keeps it, so it holds after any number of steps:

```rust
#[cfg(kani)]
mod proofs {
    use bend_laws::proof::{prove_bounded, prove_inductive};

    #[kani::proof]
    #[kani::unwind(5)]          // more than the depth
    fn holds_for_4_steps() { prove_bounded(&Bank { buggy: false }, 4) }

    #[kani::proof]
    fn holds_forever() { prove_inductive(&Bank { buggy: false }) }
}
```

`no-std-check/` does the same for a SCALE-encodable type in a `no_std` crate.

`tests/vault.rs` has a cap check written with `wrapping_add`. `explore` passes it: no listed deposit triggers the wrap. Kani finds `Deposit(1)` then a deposit near `u32::MAX` in under a second, and proves the `checked_add` version for every trace length.

Keep `check` messages fixed strings (`Err("balance over the cap".into())`). A `format!` of a symbolic value makes Kani model the formatter, which can run without finishing. To see the values of a failing run, use `cargo kani -Z concrete-playback --concrete-playback=print`.

`#[kani::should_panic]` passes on any panic, overflow included, so check once without it that the failure is the invariant. `prove_bounded` and `prove_inductive` report a cover, "some action is accepted", so a machine that rejects everything is visible.

A pass assumes every value is reachable through `kani::any()` (true for a derived `Arbitrary`) and that the type has a non-recursive variant. `src/proof.rs` explains both. `kani::cover!` checks that a harness reaches a case.

Limits: a pass holds within the bound (except `prove_inductive`), and against Kani's model of Rust. An invariant can be true but not inductive: then `prove_inductive` fails on an unreachable state, and the fix is a stronger invariant. Kani does not model threads, so `fold_par` is not covered. Kani works best on pure transition logic; a whole mock runtime is usually too big, which is where `explore` remains the tool.

## How this relates to proptest

This is property-based, state-machine testing with Bend's vocabulary. [`proptest`](https://crates.io/crates/proptest) and [`proptest-state-machine`](https://crates.io/crates/proptest-state-machine) are the mature tools for the same job. They give random, longer sequences with shrinking, saved regression files and comparison against a reference model. `explore` differs in being exhaustive within its bound, `no_std`, and dependency-free. Its limits: it only explores the actions you list, a clean run means "nothing found within the bound", and the search grows exponentially with depth.

## Testing

```sh
cargo test --workspace                          # std
cargo test -p bend_laws --no-default-features   # no std
cargo build -p bend_laws -p no-std-check --no-default-features --target wasm32v1-none
cargo kani --workspace --tests                  # proofs (needs Kani)
```

## License

MIT or Apache-2.0, at your option.
