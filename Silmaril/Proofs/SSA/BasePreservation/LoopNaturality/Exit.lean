module

public import Silmaril.Proofs.SSA.BasePreservation.LoopNaturality.Rounds

/-! Introduce an immediate exit using a unit variant. Restore the
precise entry effects after elimination via fix β and pair β. -/

public section

namespace SSA.BasePreservation.LoopNaturality.Proofs

open Nom Ref SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l j k : sig.LTy}
  {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {m : Mode} {s : RTm (model N) Γ l (.lab k)}

private theorem unit_ex (R : LTyR (model N) Γ k) : SubD (R.wk (A := .unit)).ex R := by
  induction R with
  | top => exact .top
  | prod _ _ ih ik => exact .prod ih ik
  | arr => exact .arr (fun _ _ a => ⟨(), a⟩) (Fx.le_refl _)

theorem wrap (d : Proven (.lab m L s M)) : Proven (.lab m L (direct s) M) := by
  cases m
  · exact .fix d (.fst .stoup)
  · let ρ : (model N).ty .unit → (model N).ty .unit → Prop := fun _ _ => False
    have he : ∀ (π : FinPerm N) a b, ρ a b → ρ (π • a) (π • b) := fun _ _ _ a => a
    refine .subLab (.fixTotal ρ he ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩ d ?_) (unit_ex M)
    exact .fst .stoup

private theorem part (d : Proven (.lab m L s M)) : Proven (.lab .part L s M) :=
  toMode_lab d (Mode.Below.part _)

theorem unwrap (d : Proven (.lab m L (direct s) M)) :
    Proven (.lab m L s M) ∧ Proven (.eqLab L (direct s) s M) := by
  have q := strip d
  have a := part d
  obtain ⟨t, eq⟩ := RootBeta.expand (.fst s (direct s)) trivial (part q)
  have b := Der.fixBeta (.subLab a (SubD.set_none M)) t
  have e := Der.effEqLab (.transLab b eq) rfl (LTyR.set_set M .none .none)
  exact ⟨.eqEffectLab q (LTyR.set_set M .none .none) (.symmLab e) a, e⟩

theorem tree (x : RTm (model N) Γ l (.lab j)) (u : RTm (model N) Γ j (.lab k)) (γ : (model N).env Γ) :
    (direct (u.ssubst x)).den γ = (inside x u).den γ :=
  RTm.den_fix_nat x u (.fst .stoup) γ

end SSA.BasePreservation.LoopNaturality.Proofs
