# Collatz17 on the blank tape

`Silmaril.Computability.BusyBeaver.Collatz17.Thms` formalizes the reduction for
the 17-state, two-symbol Cryptids Collatz beeper. `exactBeeper` identifies
the typed machine with the existing catalogue decoder, including state O
as the observation source. The execution proof checks its decoded matrix
against the literal for every state and read symbol. [Cryptids catalogue](bbchallenge-cryptids.md) ·
[Public Collatz17 specification](https://github.com/Mira-Cult/math/blob/6fddf84c6226bd97000bea7c78d4a815349c88b9/turing-machines/collatz/beeping17/README.md)

The tape uses absolute integer positions. In `C n v K` the head is at 0 in
state A, the counter occupies `[-n,-2]`, and the active field occupies
`[0,K)` with a hole at `v - 1`. The separator at `-1` and every cell
outside the two fields are blank. `blank` establishes `C 1 1 1`, and
`startup` checks the first return to A at step 6, in `C 2 2 2`.
The only beep through that return occurs at attempt 6. Attempt `t + 1`
observes the source state after `t` successful transitions. Time zero is
silent.

| First-return theorem | Starting configuration | Resulting configuration | Beeps |
| --- | --- | --- | ---: |
| `even` | `C(n, 2k, K)` with `k ≥ 1` | `C(n, k, K)` | 0 |
| `odd` | `C(n, 2k+1, K)` with `k ≥ 1` | `C(n, 3k+2, max(K, 3k+2))` | 0 |
| `reset` | `C(n, 1, K)` with `n ≥ 1` | `C(n+1, n+1, max(K, n+1))` | `n` |

The macros assume the starting value fits in the starting field. Each
theorem checks the entire resulting tape and rules out any earlier
return to A. The arithmetic proofs track the marker and the value hole
through each scan. The reset proof tracks the temporary counter hole and
counts each exit from O, including the final exit at the separator.
`count_zero_iff` turns the arithmetic counts into silence at every attempt
in those segments. The generic macros give positive finite durations.

`infinitelyOften_iff` connects infinitely many beeps to the ordinary
`Collatz.Conjecture`. `eventuallySilent_iff` connects eventual silence
to the existence of a positive ordinary Collatz counterexample. The lift
uses `Collatz.acceleratedStep_eq_iterate` to account for the skipped even
update and uses arbitrarily long silent execution prefixes for an orbit
that avoids 1. `least_counterexample_count` proves that a least positive
counterexample `b` gives exactly `b * (b - 1) / 2` beeps in the whole run.
These theorems establish the reduction. [Ordinary Collatz API](../../../Silmaril/Computability/Collatz/Thms.lean)

```sh
lake build --wfail +Silmaril.Computability.BusyBeaver.Collatz17.Thms
make check CHECK_TARGETS='+Silmaril.Computability.BusyBeaver.Collatz17.Thms'
```
