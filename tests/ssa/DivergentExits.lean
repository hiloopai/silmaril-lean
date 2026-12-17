module

import Silmaril.SSA.RestrictiveExits.Divergence.Thms

/-! Partial S8 at a choice that can either return or repeat. -/

open SSA SSA.Ref SSA.Std SSA.SepAlg Silmaril.SSA.RestrictiveExits
open scoped ProdAlg
noncomputable section

variable {N : Type} [DecidableEq N] [Infinite N]
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)
private abbrev ret : sig.LTy := .arr .unit
private abbrev K : LTyR (thr N).parts [] ret := .arr .unit .emp .one

private def body : Lbl sig [] (.prod ret ret) ret :=
  .lam (.op .ch .unit (.case (.var .z)
    (.app (.fst .stoup) .unit) (.app (.snd .stoup) .unit)))

private def live : Reg sig [] ret := .app (.fix .stoup body) .unit

private theorem typed : Admits (specs N) .unit K (live.emb T) .emp := by
  intro γ _ w hw
  refine ⟨fun _ => {emp}, ?_, hw⟩
  intro _ v hv
  refine ⟨(), (), emp, v, ⟨rfl, rfl, rfl⟩, ?_, join_comm (join_emp _)⟩
  rintro (x|x) _ p ⟨h, t, o⟩ z j
  all_goals
    have e : p = emp := Prod.ext (Prod.ext h t) o
    subst p
    have eq := join_func j (join_comm (join_emp v))
    subst z
    simp only [LTm.emb, wp, Model.val]
    exact hv

private theorem no_induction (B : sig.Ty) :
    (emp : Owned T) ∉ Terminating.twp (specs N) B (live.emb T) () (K.at ()) () := by
  intro d
  apply d (fun _ => ∅)
  rintro x v ⟨g, a, p, u, hp, k, j⟩
  have h := k (.inr ()) (fun e => SEOp.noConfusion e) p hp v j
  simp only [LTm.emb, Terminating.twp, Model.val] at h
  exact h

private theorem no_empty (B : sig.Ty) :
    (emp : Owned T) ∉ wp (specs N) B (live.emb T) () (fun _ => ∅) () := by
  rintro ⟨U, k, hi⟩
  obtain ⟨g, a, p, u, hp, h, j⟩ := k () hi
  have e := h (.inl ()) (fun l => SEOp.noConfusion l) p hp _ j
  simp only [LTm.emb, wp, Model.val] at e
  exact e

private theorem entered : D (.reg .part K (live.emb T) .emp .none) :=
  .subEffectReg .part (type_reg (𝓔 := eff N) (Ax := ax N) typed).choose_spec (Fx.le_none _)

private theorem diverges : Divergence.MayDiverge live () (emp : Owned T) := by
  by_contra nd
  exact no_induction .unit ((Divergence.twp_iff .unit K live () emp).mpr ⟨typed () () rfl, nd⟩)

-- The same input really can return. Thus the divergent restriction
-- must retain the original postcondition.
example : Divergence.MayDiverge live () (emp : Owned T) ∧
    ∃ C x h, (model N).Mt.Exits (Tree.cut ((live.emb T).den ())) emp C (.inl x) h := by
  refine ⟨diverges, ?_⟩
  by_contra no
  have v := CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid
    (teqEq N) sat_teqEq_inner keepsEff_teqEq entered
  have k := v.1 () emp rfl _ Finset.subset_union_left Finset.subset_union_right
  have nf := k.not_faults_cut (Model.mt_equivariant equivariant) (Model.mt_noInvent noInvent Heap.w1) (join_emp _)
  exact no_empty .unit (ReadOnly.empty_of_no_exits (g := emp) nf
    (fun C x h i => no ⟨C, x, h, i⟩) (typed () () rfl))

private def padded : Reg sig [] ret :=
  .app (.fst (.fix .stoup (.pair (LTm.dropR (N := ret) body) (.snd (.snd .stoup))))) .unit

private theorem rewriteBlocks : LEqv live padded :=
  .app_congr (LEqv.fix_dead .stoup body (.snd (.snd .stoup))).symm (.refl _)

example : Divergence.MayDiverge padded () (emp : Owned T) :=
  (Divergence.agree_reg rewriteBlocks entered rfl).mp diverges

example (b : Bool) : D (.eqReg b K (live.emb T) (padded.emb T) .emp) ↔
    D (.eqReg b K (live.emb T) (padded.emb T) (Divergence.region live .emp)) :=
  Divergence.equation_reg_iff rewriteBlocks entered

private def old : Lbl sig [] ret ret := .fix .stoup body

private def extended : Lbl sig [] ret ret :=
  .fst (.fix .stoup (.pair (LTm.dropR (N := ret) body) (.snd (.snd .stoup))))

-- Both partial label typings follow from the same input calculation.
example (b : Bool) : D (.eqLab b K (old.emb T) (extended.emb T) (K.set .none)) ↔
    D (.eqLab b K (old.emb T) (extended.emb T) (Divergence.label old (K.set .none))) := by
  have e : LEqv old extended := (LEqv.fix_dead ..).symm
  have a : Admits (specs N) .unit K (old.emb T) K := fun γ _ => typed γ ()
  exact Divergence.equation_lab_iff e (type_lab a) (type_lab ((Uniform.admits_iff e).mp a))
