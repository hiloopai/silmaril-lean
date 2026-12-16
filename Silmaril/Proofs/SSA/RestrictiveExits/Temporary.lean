module

public import Silmaril.SSA.RestrictiveExits.Temporary

/-! Type the allocation and free at an unrestricted exit, transfer the
effect across the pinned allocFree law, then strengthen with roInv. -/

public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Proofs.Temporary

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Std
open scoped ProdAlg
open RestrictiveExits.Temporary

local instance temporaryParts : SepAlg (Owned (thr ℕ)) :=
  (inferInstance : NomSepAlg ℕ (Owned (thr ℕ))).toSepAlg

private abbrev D := CDer (specs ℕ) (eff ℕ) (ax ℕ)
private def wide (Γ : Ctx sig) : LTyR (thr ℕ).parts Γ Cell.ret := .arr _ .top .one

theorem witness (a b : ℕ) : ∃ w ∈ formula.assn.sat (((), b), a), w.1.1 = Heap.single a (.name b) := by
  rw [formula, fml_pt_assn]
  refine ⟨((Heap.single a (.name b), (emp : Owned (thr ℕ)).1.2), .none), ⟨?_, rfl, rfl⟩, rfl⟩
  change Heap.single a (.name b) = Heap.single ((model ℕ).val key _) ((model ℕ).val ptr _)
  simp only [key, ptr, Model.val]
  rfl

theorem mismatch : Join (Heap.single 1 (.num 0)) pointer (pointer.set 1 (.num 0)) ∧
    ∀ B h, ¬ (model ℕ).mach.ActStep ⟨SEOp.alloc, Val.num 0⟩ pointer B (1 : ℕ) h := by
  have addr : 1 ∉ pointer.dom := by
    change 1 ∉ ({0} : Finset ℕ)
    decide
  refine ⟨join_comm (Heap.join_single addr _), ?_⟩
  rintro B h ⟨_, hs, hm, hb, hd⟩
  have hn : 1 ∈ supp (𝔸 := ℕ) pointer := by
    rw [pointer, Heap.supp_single, Val.supp_name]
    simp
  exact (Std.alloc_mem hs hm hb (by simp [Val.supp_num]) hd).2.1 hn

private theorem body {Γ : Ctx sig} (P : CAssn (thr ℕ) Γ) :
    D (.reg .part (wide Γ) (Cell.block.emb (thr ℕ)) P Fx.one) := by
  have s : D (.lab .part (wide Γ) .stoup (wide Γ)) := .stoup _
  exact .sletReg _ (.fst _ (.pair _ s s))
    (.conseq _ (.app _ s .unit ⟨id, id, id⟩) (fun _ _ _ => trivial))

private theorem temporary_ro : D (.reg .part (wide ctx) (before.emb (thr ℕ)) formula.assn Fx.one) := by
  let P := formula.assn
  let loc : Tm sig .pure (.base .loc :: ctx) (.base .loc) := .var .z
  have free := CDer.op (Sg := specs ℕ) (𝓔 := eff ℕ) (Ax := ax ℕ) (f := SEOp.free)
    (L := wide (.base .loc :: ctx)) (F := P.wk) (ε := Fx.one) .part loc .unit (body _)
  have release := CDer.conseq (P' := (liftA (thr ℕ) (((specs ℕ).sp .alloc).postAt zero .unit)).star P.wk)
    .part free (by
      rintro ⟨γ, x⟩ w ⟨q, d, hq, hd, j⟩
      refine ⟨q, d, ⟨⟨(model ℕ).val zero γ, ?_⟩, hq.2⟩, hd, j⟩
      change q.1.1 = Heap.single ((model ℕ).val loc (γ, x)) _
      simp only [loc, Model.val_var]
      exact hq.1)
  have first := CDer.op (Sg := specs ℕ) (𝓔 := eff ℕ) (Ax := ax ℕ) (f := SEOp.alloc)
    (L := wide ctx) (F := P) (ε := (actFx .free).both Fx.one) .part zero .unit release
  have start := CDer.conseq (P' := P) .part first
    (fun _ w hw => ⟨emp, w, ⟨rfl, rfl, rfl⟩, hw, join_comm (join_emp w)⟩)
  have law : ax ℕ (wide ctx) (before.emb (thr ℕ)) (Cell.block.emb (thr ℕ)) P :=
    .allocFree zero (Cell.block.emb (thr ℕ))
  have e : D (.eqReg false (wide ctx) (before.emb (thr ℕ)) (Cell.block.emb (thr ℕ)) P) :=
    .law (Ty := D) (.ax law) (fun _ => id) start (body P)
  exact .eqEffectReg _ start e (body P)

theorem typed : CDer (specs ℕ) (eff ℕ) (ax ℕ) (.reg .part keep (before.emb (thr ℕ)) formula.assn Fx.one) := by
  have h := CDer.roInv .part temporary_ro trivial formula.assn .emp (eff ℕ).one
  refine .subEffectReg _ (.narrowReg .part (.conseq .part h
    (fun _ w hw => ⟨w, emp, ⟨hw, hw⟩, rfl, join_emp w⟩)) ?_) (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))
  refine .arr ?_ ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  rintro γ w ⟨u, e, ⟨_, hu⟩, rfl, hj⟩
  rwa [join_func hj (join_emp u)]

end Silmaril.SSA.RestrictiveExits.Proofs.Temporary
