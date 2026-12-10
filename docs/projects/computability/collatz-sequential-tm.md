# Sequential Collatz on a blank tape

The machine in `Silmaril.Computability.CollatzTM.Sequential.Defs` starts with a
blank bi-infinite tape and one head at cell zero. The tape alphabet is a product
of two three-symbol tracks. The saved track uses an anchor at cell zero and `n`
unary marks in cells `1` through `n`. The scratch track uses the three symbols
of the per-input Collatz machine. Both tracks are blank before the first
two transitions, which install the anchor and the first saved mark.
[Per-input machine](busy-beaver.md#per-input-collatz-machine)

Each round uses the following tape routines.

1. Write a scratch boundary under the saved anchor and copy the saved marks
   onto the scratch track. Return to the boundary and enter the per-input
   machine's start state.
2. Execute the per-input transition table on scratch. Each lifted instruction
   moves the shared head once and preserves the saved symbol. The control
   records which side of the anchor the head is on so it can return after the
   scratch boundary has moved.
3. Intercept the per-input machine's undefined transition at its singleton
   success configuration. Erase the scratch mark and boundary, return to the
   saved anchor, and enter the designated `beep` state. The next instruction
   emits the beep on exit and starts the scan to append a saved mark.
4. Append one mark and return to the anchor. The next round starts with empty
   scratch and saved input `n + 1`.

`Sequential.Thms` connects these routines to the physical execution trace.
`count_succ` equates the bounded counter's increment with the Busy Beaver
exit observation on the next attempt. `emits_at_least_iff` refines the pure
sequence of successful inputs. `infinitely_often_iff` characterizes the full
`Collatz.Conjecture` by arbitrarily late beeps. In
`emits_exactly_iff_least_counterexample`, exactly `k` beeps followed by silence
means that input `k + 1` never reaches one and that every smaller positive
input does. `live` shows that the machine keeps executing indefinitely,
including during a silent suffix. [Beep convention](busy-beaver.md#beeping-busy-beaver) · [Pure Collatz specification](collatz-cycle-search.md)

The concrete table has 56 states and nine typed symbols. A two-symbol recoding
would require a separate simulation and a proof that it preserves the exit
observation. The legacy single-letter table format has room for up to 26 state
rows. [Busy Beaver notation](busy-beaver.md)

```sh
lake build --wfail +Silmaril.Computability.CollatzTM.Sequential.Examples
```

The executable examples observe the first exit at attempt 16 and inspect the
saved inputs and cleared scratch immediately before the first three exits.
The first five beeps occur at attempts 16, 50, 816, 890 and 1470.
