module

public import Silmaril.SSA.BaseStructure.Standard.Thms
import Silmaril.Proofs.SSA.BasePreservation.Expansion.Factor

/-! Reverse stoup β in Neel Krishnaswami's base assertion calculus.
New proofs for *ssa-v2*, `notes/lab-assertions.md` §6.1 (S7).
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.BasePreservation.Expansion

open Ref Nom SSA.Std BaseStructure BaseStructure.Standard

variable {N : Type} [DecidableEq N] [Infinite N] {G : Specs (model N)} {C : Ctx sig}
  {u v : sig.LTy} {L : LTyR (model N) C u} {m : Mode}

variable {t : RTm (model N) C u (.lab v)} {r : RTm (model N) C v .reg}
  {P : Assn (model N) C} {ε : Fx}
  {z : sig.LTy} {s : RTm (model N) C v (.lab z)} {M : LTyR (model N) C z}

/-- A single intermediate label type works for all occurrences, in both modes.
The region grade is forgotten. Both output typings are regular. -/
theorem factor_reg (d : On G (HeapTypicality.effects N) NoInv (.reg m L (r.ssubst t) P ε)) :
    ∃ K, On G (HeapTypicality.effects N) Regular (.lab m L t K) ∧
      On G (HeapTypicality.effects N) Regular (.reg m K r P Fx.none) :=
  Proofs.factor_reg d

/-- The analogous decomposition of a label term, retaining all entry assertions. -/
theorem factor_lab (d : On G (HeapTypicality.effects N) NoInv (.lab m L (s.ssubst t) M)) :
    ∃ K, On G (HeapTypicality.effects N) Regular (.lab m L t K) ∧
      On G (HeapTypicality.effects N) Regular (.lab m K s (M.set .none)) :=
  Proofs.factor_lab d

/-- Recover the original region effect and the equation from the substituted typing alone. -/
theorem expand_reg (d : On G (HeapTypicality.effects N) NoInv (.reg m L (r.ssubst t) P ε)) :
    Der G (HeapTypicality.effects N) (.reg m L (.slet t r) P ε) ∧
    Der G (HeapTypicality.effects N) (.eqReg L (.slet t r) (r.ssubst t) P) :=
  Proofs.expand_reg d

/-- Reverse label stoup β with the original mode and all entry effects. -/
theorem expand_lab (d : On G (HeapTypicality.effects N) NoInv (.lab m L (s.ssubst t) M)) :
    Der G (HeapTypicality.effects N) (.lab m L (.slet t s) M) ∧
    Der G (HeapTypicality.effects N) (.eqLab L (.slet t s) (s.ssubst t) M) :=
  Proofs.expand_lab d

/-- At unequal effects, the ordinary subtyping projection from a meet can fail
even when both entry preconditions are the same and inhabited. -/
theorem mixed_meet :
    let U : LTyR (model N) [] (.arr .unit) := .arr .unit .emp .one
    ¬ SubD (U.meet (U.set .none)) U := by
  simp only [LTyR.meet, LTyR.set]
  intro h
  exact ((h.sound.2 PUnit.unit).1 trivial).2

end SSA.BasePreservation.Expansion
