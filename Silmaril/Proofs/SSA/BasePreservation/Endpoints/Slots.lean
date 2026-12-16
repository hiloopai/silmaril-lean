module

public import Silmaril.SSA.BasePreservation.Endpoints.Defs
import Silmaril.SSA.Krishnaswami.Conc.MetaBeta.Thms
import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-! A pure representation by a product of slots suffices. We only
need to preserve support, so no decoding of values or terms is needed. -/

public section

namespace SSA.BasePreservation.Endpoints.Proofs

open Ref Nom SSA.Std BaseStructure Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty}
  {l : sig.LTy} {r s : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}

theorem slot_small (x : (model N).ty slot) : (supp (𝔸 := N) x).card ≤ 1 := by
  change Val N ⊕ (N ⊕ N) at x
  rcases x with (n | a) | a | a <;>
    simp only [Res.supp_inl, Res.supp_inr, Val.supp_num, Val.supp_name, supp_name,
      Finset.card_singleton, Finset.card_empty, Nat.zero_le, le_refl]

private abbrev shape : sig.Ty → sig.Ty
  | .base _ | .unit | .zero => slot
  | .prod a b | .sum a b => .prod (shape a) (shape b)

private def pad : (A : sig.Ty) → Tm sig .pure Γ (shape A)
  | .base _ | .unit | .zero => .inl (numT 0)
  | .prod a b | .sum a b => .pair (pad a) (pad b)

private def pack : {Γ : Ctx sig} → (A : sig.Ty) → Tm sig .pure Γ A → Tm sig .pure Γ (shape A)
  | _, .zero, v => .abort v
  | _, .unit, _ => .inl (numT 0)
  | _, .base .val, v => .inl v
  | _, .base .loc, v => .inl (Tm.pop (S := sig) SPOp.ptr v)
  | _, .base .tid, v => .inr (.inl v)
  | _, .base .lck, v => .inr (.inr v)
  | _, .prod a b, v => .letpair v (.pair (pack a (.var (.s .z))) (pack b (.var .z)))
  | _, .sum a b, v => .case v (.pair (pack a (.var .z)) (pad b)) (.pair (pad a) (pack b (.var .z)))

private theorem padding (A : sig.Ty) (γ : (model N).env Γ) :
    supp (𝔸 := N) ((model N).val (pad A) γ) = ∅ := by
  induction A <;>
    simp_all only [pad, Model.val, val_numT, Res.supp_inl, Val.supp_num, supp_prod, Finset.union_empty]

private theorem packed (v : Tm sig .pure Γ A) (γ : (model N).env Γ) :
    supp (𝔸 := N) ((model N).val (pack A v) γ) = supp ((model N).val v γ) := by
  induction A generalizing Γ with
  | zero => cases (model N).val v γ
  | unit => simp only [pack, Model.val, val_numT, Res.supp_inl, Val.supp_num, supp_punit]
  | base b =>
    cases b <;> simp only [pack, Model.val, Res.supp_inl, Res.supp_inr]
    exact (Val.supp_name _).trans (supp_name _).symm
  | prod a b ih ik =>
    simp only [pack, Model.val, supp_prod, ih, ik, Model.var]
    exact (supp_prod _ _).symm
  | sum a b ih ik =>
    cases e : (model N).val v γ with
    | inl x =>
      simp only [pack, Model.val, e, supp_prod, ih, Model.var, Res.supp_inl]
      rw [padding (Γ := a :: Γ) b (γ, x), Finset.union_empty]
    | inr x =>
      simp only [pack, Model.val, e, supp_prod, ik, Model.var, Res.supp_inr]
      rw [padding (Γ := b :: Γ) a (γ, x), Finset.empty_union]

private theorem forget {X : sig.CTy} (r : RTm (model N) Γ l X) (σ : Subst Γ Δ) (v : Tm sig .pure Δ A) :
    r.wk.subst (σ.cons v) = r.subst σ := by
  rw [wk_eq_subst, subst_subst, Subst.wk_comp_cons]

variable {S : Specs (model N)}

theorem reindex {j : Site.J N} (h : Der S (HeapTypicality.effects N) (wk B j)) (σ : Subst (ctx j) Δ)
    (v : Tm sig .pure Δ B)
    (cover : ∀ δ, supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ) ∪ supp ((model N).val v δ)) :
    Der S (HeapTypicality.effects N) (subst (heapSubst N) j σ) := by
  have hs (δ : (model N).env Δ) : supp (𝔸 := N) ((model N).substEnv (σ.cons v) δ) = supp δ := by
    refine Finset.Subset.antisymm (supp_substEnv _ _) ?_
    rw [Model.substEnv_cons, supp_cons]
    exact cover δ
  clear cover
  revert σ
  cases j <;> simp only [ctx] <;> intro σ hs
  all_goals have f := der_subst (heapSubst N) h (σ.cons v) hs
  all_goals simp only [subst, ctx, wk, forget, LTyR.substS_wk_cons, Assn.substS_wk_cons] at f ⊢
  all_goals exact f

private theorem unpack {j : Site.J N} (h : Der S (HeapTypicality.effects N) (wk (shape A) j)) :
    Der S (HeapTypicality.effects N) (wk A j) := by
  rw [← wk_subst]
  apply reindex h _ (pack A (.var .z))
  rintro ⟨γ, a⟩
  simp only [Model.substEnv_ofRen, supp_prod, packed, Model.val, Model.var]
  rw [(model N).renEnv_wk (A := A)]

theorem base {j : Site.J N} (h : Der S (HeapTypicality.effects N) (wk slot j)) (b : SBase) :
    Der S (HeapTypicality.effects N) (wk (.base b) j) :=
  unpack h

private def Extends (N : Type) [DecidableEq N] [Infinite N] (A : sig.Ty) :=
  ∀ {Γ l} {L : LTyR (model N) Γ l} {r s : RTm (model N) Γ l .reg} {P : Assn (model N) Γ},
    Proven (.eqReg L r s P) → Proven (.eqReg (L.wk (A := A)) r.wk s.wk P.wk)

private theorem product (h : Extends N A) (k : Extends N B) : Extends N (.prod A B) := by
  intro Γ l L r s P d
  let u : Tm sig .pure (.prod A B :: Γ) A := .letpair (.var .z) (.var (.s .z))
  let v : Tm sig .pure (.prod A B :: Γ) B := .letpair (.var .z) (.var .z)
  let σ := ((Subst.ofRen Ren.wk).cons u).cons v
  have hs (δ : (model N).env (.prod A B :: Γ)) :
      supp (𝔸 := N) ((model N).substEnv σ δ) = supp δ := by
    obtain ⟨γ, a, b⟩ := δ
    simp only [σ, Model.substEnv_cons, Model.substEnv_ofRen, u, v, Model.val, Model.var]
    simp only [supp_prod, Finset.union_assoc]
    rw [(model N).renEnv_wk (A := .prod A B)]
  have f := der_subst (heapSubst N) (k (h d)) σ hs
  simpa only [subst, ctx, σ, forget, LTyR.substS_wk_cons, Assn.substS_wk_cons, ← wk_eq_subst,
    LTyR.substS_ofRen, Assn.substS_ofRen, ← LTyR.wk_eq_ren, ← Assn.wk_eq_ren] using f

private theorem all_sorts (h : Extends N slot) (A : sig.Ty) : Extends N A := by
  have k : Extends N (shape A) := by
    induction A <;> first | exact h | exact product (by assumption) (by assumption)
  intro Γ l L r s P d
  exact unpack (j := .eqReg L r s P) (k d)

theorem single_sort :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      (∀ {Γ l} {L : LTyR (model N) Γ l} {r s : RTm (model N) Γ l .reg} {P : Assn (model N) Γ},
        Proven (.eqReg L r s P) → Proven (.eqReg (L.wk (A := slot)) r.wk s.wk P.wk)) := by
  refine ⟨fun h _ _ _ _ _ _ d => h _ slot d, fun h => weakening_iff.mpr ?_⟩
  rintro ⟨o⟩
  exact o.after (all_sorts h o.added o.before)

end SSA.BasePreservation.Endpoints.Proofs
