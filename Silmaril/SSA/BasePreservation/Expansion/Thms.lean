module

public import Silmaril.SSA.BasePreservation.Expansion.Defs
import Silmaril.Proofs.SSA.BasePreservation.Expansion.Context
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


section Context

variable {S : Sig} {W : Type} [NomSepAlg N W] {I : Model N S W}
  {Γ Δ : Ctx S} {l : S.LTy} {X : S.CTy} {a b : RTm I Γ l X} {μ : Mode}

/-- The expanded program contracts to its source. -/
theorem Extract.contract (e : Extract μ a b) : Contract b a :=
  Proofs.reverse_contract e

/-- Extraction commutes with value substitution and preserves the adjacency test. -/
theorem Extract.subst (e : Extract μ a b) (σ : Subst Γ Δ) : Extract μ (a.subst σ) (b.subst σ) :=
  Proofs.extract_subst e σ

theorem Extract.wk (e : Extract μ a b) (A : S.Ty) : Extract μ (a.wk (A := A)) b.wk :=
  Proofs.extract_wk e A

variable {x y : RTm (model N) C u .reg} {p q : RTm (model N) C u (.lab z)}

/-- Exact contextual expansion. Request either the source mode or partial mode.
Only total requests require adjacency. The result is in the original system. -/
theorem Extract.reg (e : Extract μ x y) (hm : Mode.Below μ m)
    (d : On G (HeapTypicality.effects N) Regular (.reg m L x P ε)) :
    Der G (HeapTypicality.effects N) (.reg μ L y P ε) :=
  Proofs.extract_reg e hm d

/-- Expansion in labels, including both arguments of a total loop. -/
theorem Extract.lab (e : Extract μ p q) (hm : Mode.Below μ m)
    (d : On G (HeapTypicality.effects N) Regular (.lab m L p M)) :
    Der G (HeapTypicality.effects N) (.lab μ L q M) :=
  Proofs.extract_lab e hm d

/-- Allow equality-based effect transfer by forgetting the region grade. -/
theorem Extract.loose_reg (e : Extract μ x y) (hm : Mode.Below μ m)
    (d : On G (HeapTypicality.effects N) NoInv (.reg m L x P ε)) :
    Der G (HeapTypicality.effects N) (.reg μ L y P Fx.none) :=
  .narrowReg (e.reg hm (erase_reg d)) (SubD.seq L .none)

/-- Only the entry effects are forgotten. -/
theorem Extract.loose_lab (e : Extract μ p q) (hm : Mode.Below μ m)
    (d : On G (HeapTypicality.effects N) NoInv (.lab m L p M)) :
    Der G (HeapTypicality.effects N) (.lab μ L q (M.set .none)) := by
  rw [← seq_none]
  exact .narrowLab (e.lab hm (erase_lab d)) (SubD.seq L .none)

end Context

end SSA.BasePreservation.Expansion
