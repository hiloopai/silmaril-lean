module

public import Silmaril.SSA.ImplementationReset.Defs
public import Silmaril.SSA.ImplementationReset.Recovery.Thms
import Silmaril.SSA.BaseStructure.Thms
import Silmaril.SSA.Krishnaswami.Conc.MetaBeta.Thms

/-! The source composition and the sound reset theory over Krishnaswami's heap. -/

public section

namespace SSA.Ref.ImplementationReset.Proofs

open Nom SepAlg SSA.Std RepresentationHavoc RepresentationHavoc.Cache

noncomputable section

variable {Γ : Ctx sig} {l : sig.LTy}

private theorem subst_id {p : sig.CTy} (r : RTm M Γ l p) : r.subst (Subst.id _) = r := by
  induction r <;> simp only [RTm.subst, Subst.lift_id, Tm.subst_id, Assn.substS_id, *]

private theorem use_ax {b L P} {r s : RTm M Γ l .reg} (h : Equation b L r s P) :
    Der (theory b) effects (.eqReg L r s P) := by
  have d := Der.ax (Sg := theory b) (𝓔 := effects) (Subst.id Γ) .emp h
  simpa only [subst_id, Assn.substS_id, LTyR.substS_id, LTyR.star_emp, SSA.Std.star_emp] using d

theorem hidden_equation :
    Der (theory true) effects (.eqReg middle (left.ssubst reset) (right.ssubst reset) start) :=
  use_ax .hidden

theorem axiom_image {L P} {r s : RTm M Γ l .reg} (h : (theory false).ax L r s P) :
    ∃ D : LTyR M Γ l, RepresentationHavoc.Precise D ∧
      Der (theory true) effects (.eqReg L (r.ssubst (eta D)) (s.ssubst (eta D)) P) := by
  cases h
  exact ⟨layout slot, layout_precise slot, use_ax .hidden⟩

private theorem read_slot (hide : Bool) :
    Der (theory hide) effects (.reg .tot finish.wk (load (slot.wk (B := (.base .val : sig.Ty))))
      (((pt data zero).wk.and (Assn.eqTop zero)).star (ptAny slot).wk)
      (Fx.both (actFx .read) Fx.none)) := by
  let a : sig.Ty := .base .val
  let c : Loc (a :: a :: inputs) := .var (.s (.s .z))
  let Z : Assn M (a :: a :: inputs) := (pt data zero).wk.wk
  let P := (pt c (.var .z)).star Z
  refine .conseq (.exReg (A := a) (P := P) ?_) ?_
  · refine Der.op (Sg := theory hide) (𝓔 := effects) (f := SEOp.read) (ε := Fx.none) c (.var .z) (F := Z) ?_
    refine .conseq (.app .stoup (.var .z) (Fx.le_refl Fx.none)) ?_
    rintro ⟨⟨⟨γ, x⟩, v⟩, _⟩ w ⟨h, g, ⟨_, hh⟩, hg, j⟩
    refine ⟨g, h, hg, ⟨v, ?_⟩, join_comm j⟩
    change h = Heap.single (M.val c ((γ, x), v)) (M.val (.var .z : Value (a :: a :: inputs)) ((γ, x), v)) at hh
    simpa only [c, slot, Model.val_var, Model.var] using hh
  · rintro ⟨γ, x⟩ w ⟨h, g, ⟨hh, _⟩, ⟨v, hg⟩, j⟩
    refine ⟨v, g, h, ?_, hh, join_comm j⟩
    simpa only [pt, c, slot, Set.mem_ofPred_eq, Model.val_var, Model.var] using hg

theorem reader_typed (hide : Bool) : Der (theory hide) effects (.lab .tot finish reader middle) :=
  Der.lam (𝓔 := effects) (ε := Fx.none) (.subEffectReg (read_slot hide) (Fx.le_none _))

theorem source_derivation :
    Der (theory false) effects (.eqReg finish (.slet reader left) (.slet reader right) start) :=
  .congSletReg (.reflLab (.forgetLab (reader_typed false))) (use_ax .raw)

theorem target_valid {j : Judg M effects} (d : Der (theory true) effects j) : j.Valid := by
  apply Der.sound (Sg := theory true) equivariant noInvent Heap.w1 SSA.Std.w2 (specs_valid (𝔸 := ℕ)) ?_ d
  intro Γ l L r s P h
  cases h
  exact after_havoc data slot zero

theorem axiom_instances {Δ} (σ : Subst inputs Δ) (Z : Assn M Δ) :
    Der (theory true) effects (.eqReg ((middle.substS σ).star Z)
      ((left.subst σ).ssubst (reset.subst σ)) ((right.subst σ).ssubst (reset.subst σ))
      ((start.substS σ).star Z)) := by
  rw [← BaseStructure.ssubst_subst, ← BaseStructure.ssubst_subst]
  exact .ax σ Z .hidden

theorem remaining_rules :
    ImplementationMaps.Rules (ImplementationMaps.Effects.identity (fun _ => none) effects)
      (Recovery.withoutAxioms (theory false)) (theory true) := by
  have H := ImplementationMaps.identity_rules (theory true) effects
  exact { logic := H.logic, kept := H.kept, fresh := H.fresh, typed := H.typed,
          ax := fun h => h.elim, newComm := H.newComm, thread := H.thread }

end
end SSA.Ref.ImplementationReset.Proofs
