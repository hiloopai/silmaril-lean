module

public import Silmaril.SSA.NominalResumptions.Cantor
public import Silmaril.SSA.NominalResumptions.Obstruction
public import Silmaril.SSA.NominalResumptions.Runs
public import Silmaril.SSA.NominalResumptions.Strength

/-!
# Bounded nominal resumption layers

New comparison for **Neel Krishnaswami**, *ssa-v2*,
`notes/lab-assertions-monad.md` §§2–3. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/guides/ssa-nominal-resumptions.md`.

`Early.accessible` and `Early.final` apply to the restricted-outcome
frame proposal. `no_bounded_base` refutes the claimed monad premise.
For lawful bases, `Display.resumptions` gives final coalgebras,
`freeOn` gives the free complete Elgot monad and `coproduct`
proves the universal property of the extension.
`accessible_hasTerminal` and `accessibleResumptions` give an independent
existence proof for arbitrary accessible nominal endofunctors and bases.
`Early.resumption_no_pairing` rules out cartesian strength for individually
invariant frame families, independently of the sequencing operations.
`Early.unrestricted_no_final` and `Early.no_uniform_bound` show why a
result-dependent bound fails in the presence of a neutral part.
-/
