module

public import Silmaril.SSA.SameBaseConsequence.Set
public import Silmaril.SSA.SameBaseConsequence.Sharpness
public import Silmaril.SSA.SameBaseConsequence.Transfer

/-!
# Same-base consequence for Neel Krishnaswami's calculi

`Orbit.separation` distinguishes the two unrestricted model classes
by closed equations on Set. `pure_entails_iff` and `grade_entails_iff`
give positive results. See `docs/projects/compilers/ssa-same-base-consequence.md`.
-/
