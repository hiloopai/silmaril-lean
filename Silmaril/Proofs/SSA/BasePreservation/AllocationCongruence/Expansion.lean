module

public import Silmaril.SSA.BasePreservation.AllocationCongruence.Defs
public import Silmaril.SSA.BasePreservation.Endpoints.Thms
public import Silmaril.SSA.RuleCorrespondence.Derived
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-! # Lift a tail equation through generation and inhale

New results for Neel Krishnaswami's *ssa-v2*, base §§4.7–4.8 and S2.
See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/allocation-congruence.md`. -/

public section
noncomputable section

namespace SSA.BasePreservation.AllocationCongruence
open Nom Ref SSA.Std SepAlg BaseStructure Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
local notation "Md" => model N
local notation "Eff" => HeapTypicality.effects N

namespace Proofs
variable {j : Site.J N}

theorem embed (h : Proven j) : WithAlloc j := by
  induction h with
  | ax _ _ p => exact p.elim
  | _ => rule_by_tag SSA.Ref.Der <;> assumption

private theorem valid (h : Proven j) : j.Valid :=
  Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid (fun _ _ _ _ t => t.elim) h

theorem heap (h : WithAlloc j) : WithHeap j := by
  induction h with
  | ax σ F p =>
    cases p with
    | allocNew a b => exact .ax σ F ⟨.allocNew _ _, (valid a).typ, (valid b).typ⟩
  | _ => rule_by_tag SSA.Ref.Der <;> assumption

variable {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
  {r s : RTm (model N) (Addr :: Γ) l .reg} {v : Tm sig .pure Γ (.base .val)}

private theorem after_inhale :
    (((pt (.var .z) v.wk).wk (A := .unit)).star ((P.wk.and .fresh).wk)).Entails (post v P).wk := by
  rintro ⟨⟨γ, x⟩, y⟩ _ ⟨p, q, hp, ⟨hq, hf⟩, j⟩
  refine ⟨⟨p, q, ?_, hq, j⟩, hf⟩
  change p = Heap.single x ((Md).val v γ)
  change p = Heap.single ((Md).val (.var .z) (γ, x)) ((Md).val v.wk (γ, x)) at hp
  erw [Model.val_var, Model.val_wk'] at hp
  exact hp

theorem endpoints (d : Proven (.reg .part L.wk r (post v P) Fx.none)) :
    Proven (.reg .part L (.op .alloc v r) P Fx.none) ∧ Proven (.reg .part L (expand v r) P Fx.none) := by
  have h := Der.opFresh (𝓔 := Eff) (ε := Fx.none) (f := SEOp.alloc) v .unit rfl d
  rw [alloc_preAt, emp_star] at h
  have g := weaken_nameFree (heapSubst N) d .unit (fun _ => supp_punit _)
  have b := Der.inhale (𝓔 := Eff) (ε := Fx.none) (Der.conseq g after_inhale)
  have c := Der.new (𝓔 := Eff) (ε := Fx.none.both .none) b
  exact ⟨.subEffectReg h (Fx.le_none _), .subEffectReg c (Fx.le_none _)⟩

theorem via_expansion {S : Specs Md} (d : Der S Eff (.eqReg L.wk r s (post v P))) :
    Der S Eff (.eqReg L (expand v r) (expand v s) P) := by
  have g := weaken_nameFree (heapSubst N) d .unit (fun _ => supp_punit _)
  exact .congNew (.congInhale (.conseqEq g after_inhale))

theorem expand_eq (d : Proven (.reg .part L.wk r (post v P) Fx.none)) :
    WithAlloc (.eqReg L (.op .alloc v r) (expand v r) P) := by
  obtain ⟨a, b⟩ := endpoints d
  have e := Der.ax (Sg := allocSpecs N) (𝓔 := Eff) (Subst.id Γ) .emp (Expansion.allocNew a b)
  simpa only [RuleCorrespondence.subst_identity, Assn.substS_id, LTyR.substS_id, LTyR.star_emp, Std.star_emp] using e

theorem typed_fresh (h : Proven (.eqReg L.wk r s (post v P))) :
    WithAlloc (.eqReg L (.op .alloc v r) (.op .alloc v s) P) := by
  obtain ⟨a, b⟩ := Endpoints.region (S := specs N) (fun _ _ _ _ t => t) h
  exact .transReg (expand_eq a) (.transReg (embed (via_expansion h)) (.symmReg (expand_eq b)))

private theorem allocated (a : ValidReg .part L.wk r (post v P) .none) : TypReg L (.op .alloc v r) P := by
  have h := ValidReg.opFresh Std.equivariant Std.noInvent Heap.w1 ((specs N).sp .alloc)
    Std.allocSpec_valid (ro := False) (det := False) False.elim False.elim v .unit a
  rw [alloc_preAt, emp_star] at h
  exact h.typ

theorem heap_fresh (d : WithHeap (.eqReg L.wk r s (post v P))) :
    WithHeap (.eqReg L (.op .alloc v r) (.op .alloc v s) P) := by
  have g := via_expansion d
  have a := RuleCorrespondence.base_sound d
  have b := RuleCorrespondence.base_sound g
  have x := RuleCorrespondence.apply_rule (E := Eff) (.allocNew v r) (allocated a.1) b.1.typ
  have y := RuleCorrespondence.apply_rule (E := Eff) (.allocNew v s) (allocated a.2.1) b.2.1.typ
  exact .transReg x (.transReg g (.symmReg y))

end Proofs
end SSA.BasePreservation.AllocationCongruence
