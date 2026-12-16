module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOps.Thms

/-!
# Reading the two CAS postconditions

Silmaril consequences of Neel Krishnaswami's `casSpec` in *ssa-v2*,
`lean/SSA/RA/Atomic/StageOps.lean` at
`ba3d87698082dbf9c06f1f019977db8371870361`.
See `docs/ssa/ssa-v2/krishnaswami-stage-clauses.md`.
-/

public section

namespace SSA.Designated.RAV.Atomic

open Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.RAV.Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : Ref.ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}
  (he : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v)
  (a : TokAnn Fam) (l : 𝔸) (w w' : Val 𝔸) (p : LPart 𝔸 (StW 𝔸 Fam) T.Fml)

/-- On a successful comparison the postcondition retains the token. -/
theorem casSpec_post_success_iff :
    p ∈ (casSpec T app he).post a (l, w, w') .unit (.inr .unit) ↔ p ∈ atE T a.q l a.fam :=
  ⟨And.left, fun hp => ⟨hp, Or.inl rfl⟩⟩

/-- Failure reports a distinct value with a satisfiable family and retains the token. -/
theorem casSpec_post_failure_iff (y : Val 𝔸) :
    p ∈ (casSpec T app he).post a (l, w, w') .unit (.inl y) ↔
      p ∈ atE T a.q l a.fam ∧ y ≠ w ∧ (T.sem (app a.fam y)).Nonempty := by
  change (_ ∧ (Sum.inl y = Sum.inr PUnit.unit ∨ ∃ z, Sum.inl y = Sum.inl z ∧ _)) ↔ _
  simp

/-- A failed CAS can report any pure fact entailed by the family at the value seen. -/
theorem casSpec_failure_fact {y : Val 𝔸} {P : Val 𝔸 → Prop}
    (entails : ∀ z r, r ∈ T.sem (app a.fam z) → P z)
    (hp : p ∈ (casSpec T app he).post a (l, w, w') .unit (.inl y)) : P y := by
  obtain ⟨_, _, r, hr⟩ := (casSpec_post_failure_iff he a l w w' p y).mp hp
  exact entails y r hr

end SSA.Designated.RAV.Atomic
