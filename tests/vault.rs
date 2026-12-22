//! A bug that `explore` misses and Kani finds: an overflow check done with
//! wrapping arithmetic. It only triggers for deposits near `u32::MAX`, a value
//! nobody lists in `Machine::actions`.
//!
//! `cargo test` runs the `explore` check (which passes, missing the bug).
//! `cargo kani --tests` runs the proofs at the bottom: Kani finds the bug in
//! the buggy vault, and proves the fixed one for any number of steps.

use bend_laws::explore::{Machine, explore};

const CAP: u32 = 1_000;

/// A balance capped at `CAP`, with a ledger of the net amount deposited.
#[derive(Clone, Copy, Debug, PartialEq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
struct Vault {
    balance: u32,
    net: i64,
}

#[derive(Clone, Copy, Debug, PartialEq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
enum Call {
    Deposit(u32),
    Withdraw(u32),
}

/// `buggy` checks the cap with `wrapping_add`, so a huge deposit wraps
/// around to a small balance and passes the check.
struct Bank {
    buggy: bool,
}

impl Machine for Bank {
    type State = Vault;
    type Action = Call;

    fn init(&self) -> Vault {
        Vault { balance: 0, net: 0 }
    }

    fn actions(&self, _: &Vault) -> Vec<Call> {
        // The values a test author would think of.
        vec![
            Call::Deposit(1),
            Call::Deposit(500),
            Call::Deposit(CAP),
            Call::Withdraw(1),
            Call::Withdraw(500),
        ]
    }

    fn step(&self, v: &Vault, call: &Call) -> Option<Vault> {
        match *call {
            Call::Deposit(x) => {
                let new = if self.buggy {
                    Some(v.balance.wrapping_add(x))
                } else {
                    v.balance.checked_add(x)
                }
                .filter(|&b| b <= CAP)?;
                Some(Vault {
                    balance: new,
                    net: v.net + i64::from(x),
                })
            }
            Call::Withdraw(x) if x <= v.balance => Some(Vault {
                balance: v.balance - x,
                net: v.net - i64::from(x),
            }),
            Call::Withdraw(_) => None,
        }
    }

    fn check(&self, v: &Vault) -> Result<(), String> {
        if v.balance > CAP {
            Err("balance over the cap".into())
        } else if i64::from(v.balance) != v.net {
            Err("balance disagrees with the ledger".into())
        } else {
            Ok(())
        }
    }
}

#[test]
fn explore_misses_the_overflow() {
    // Every sequence of 4 listed calls is fine, so the bug goes unnoticed.
    assert!(explore(&Bank { buggy: true }, 4).is_none());
}

#[test]
fn the_overflow_is_real() {
    let bank = Bank { buggy: true };
    let v = bank.step(&bank.init(), &Call::Deposit(1)).unwrap();
    let v = bank.step(&v, &Call::Deposit(u32::MAX)).unwrap();
    assert_eq!(
        bank.check(&v),
        Err("balance disagrees with the ledger".into())
    );
}

#[cfg(kani)]
mod proofs {
    use super::*;
    use bend_laws::proof::{prove_bounded, prove_inductive};

    /// Kani tries every deposit value and finds the wrap-around in 2 steps.
    #[kani::proof]
    #[kani::unwind(3)]
    #[kani::should_panic]
    fn buggy_vault_breaks_within_2_steps() {
        prove_bounded(&Bank { buggy: true }, 2);
    }

    /// Every sequence of up to 4 calls, with any amounts, keeps the invariant.
    #[kani::proof]
    #[kani::unwind(5)]
    fn fixed_vault_holds_for_4_steps() {
        prove_bounded(&Bank { buggy: false }, 4);
    }

    /// The invariant is inductive, so it holds after any number of calls.
    #[kani::proof]
    fn fixed_vault_holds_forever() {
        prove_inductive(&Bank { buggy: false });
    }

    /// The buggy vault is not inductive either.
    #[kani::proof]
    #[kani::should_panic]
    fn buggy_vault_is_not_inductive() {
        prove_inductive(&Bank { buggy: true });
    }
}
