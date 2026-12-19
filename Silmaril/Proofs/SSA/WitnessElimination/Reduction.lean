module

public import Silmaril.Proofs.SSA.WitnessElimination.Names
public import Silmaril.Proofs.SSA.WitnessElimination.Prune
import Silmaril.SSA.RecordBasis.Witness.Thms

/-! A three-way exact test for Neel Krishnaswami's base label rule.
See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessElimination.Proofs
open Ref SSA.Std RecordBasis RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

private theorem forward {b : SBase} (m : ¬ ReducedFailure N Γ)
    (h : AmbiguousFailure N Γ (.base b)) : NumberFailure N Γ ∨ NameFailure N Γ := by
  obtain ⟨C, A, t, u, P, _, _, inv, _, d, bad⟩ := h
  let L := LTyR.arr (I := model N) (Γ := Γ) C .top .one
  by_cases q : EqAt L t u (hidden (diagonal P))
  · cases b with
    | loc | tid | lck =>
      rw [diagonal_covers (fun _ _ _ y _ => ⟨y, rfl⟩)] at q
      exact (bad q).elim
    | val =>
      left
      have e : EqAt L.wk t.wk u.wk (numbers P) := d.subEq (.arr (fun _ _ z => z.1) (Fx.le_refl _))
      apply persist (P := numbers P) m (fun _ _ _ _ z => z.2) (fun δ _ z => inv δ ⟨z.1.1, z.2⟩) e
      intro g
      apply bad
      refine (union m g q).subEq (.arr ?_ (Fx.le_refl _))
      rintro ⟨γ, x⟩ w ⟨y, h⟩
      cases y with
      | num n => exact .inl ⟨.num n, h, n, rfl⟩
      | name a => exact .inr ⟨triple a, a, rfl, h⟩
  · right
    refine persist m ?_ (diagonal_invisible inv) (diagonal_premise d) q
    rintro γ x w y ⟨a, eq, _⟩
    exact ⟨a, eq⟩

theorem original {Y : sig.Ty} {accept : (model N).ty Y → Prop}
    (f : PersistentFailure N Γ Y accept) : ExFailure N Γ Y := by
  obtain ⟨C, A, t, u, P, _, _, min, orbit, _, _, _, d, bad⟩ := f
  apply RecordBasis.ex_failure_iff.mpr
  exact ⟨C, A, t, u, P, min, orbit, d, fun e => bad [] (e.subEq (.arr (fun _ _ z => z.1) (Fx.le_refl _)))⟩

theorem failure_iff : (∃ Γ Y, ExFailure N Γ Y) ↔
    (∃ Γ, ReducedFailure N Γ) ∨ (∃ Γ, NumberFailure N Γ) ∨ (∃ Γ, NameFailure N Γ) := by
  constructor
  · intro f
    rcases RecordBasis.all_failure_iff.mp f with h | ⟨Γ, b, h⟩
    · exact .inl h
    by_cases m : ReducedFailure N Γ
    · exact .inl ⟨Γ, m⟩
    · exact .inr ((forward m h).imp (fun n => ⟨Γ, n⟩) (fun r => ⟨Γ, r⟩))
  · rintro (⟨Γ, h⟩ | ⟨Γ, h⟩ | ⟨Γ, h⟩)
    · exact ⟨Γ, _, RecordBasis.bit_failure_iff.mpr h⟩
    · exact ⟨Γ, _, original h⟩
    · exact ⟨Γ, _, original h⟩

end SSA.WitnessElimination.Proofs
