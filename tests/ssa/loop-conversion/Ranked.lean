module

import Silmaril.SSA.LoopConversion.Ranked.Thms
import Silmaril.SSA.LoopConversion.Range.Thms

/-!
# Loop conversions on Neel Krishnaswami's standard SC heap

The first client uses the outer equation rules. The example below
it proves the semantic square for every size of a choice of writes.
No assumption on the contents of the addressed cell is needed.
-/

namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref SSA.Std Nom SepAlg LoopConversion
open scoped ProdAlg
noncomputable section

example {A : Type} [DecidableEq A] [Infinite A] {M : LTyR (thr A).parts [] loc} (own : HasCell M) (n : ℕ)
    {t u : Label (A := A) (.prod done loc) loc}
    (a : CValidLab (.prod output M) t M) (b : CValidLab (.prod output numeric) u numeric)
    (sq : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A)
      (.eqLab true (.prod output numeric) (t.ssubst (Labels.edge (putUpTo n))) ((putUpTo n).ssubst u) M)) :
    CEqLab (PoolOrders.SC.Std.poolEq A) output (.fix .stoup t) ((putUpTo n).ssubst (.fix .stoup u)) M :=
  Ranked.standard (SafeRel.ValidLab.stoup (R := scPart (thr A)) scPart_ret output)
    a b sq.toOn (putUpTo_backup own n)

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) := (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg

private abbrev E := PoolOrders.SC.Std.poolEq ℕ
private def cells : LTyR (thr ℕ).parts [] loc :=
  .arr _ ⟨fun γ => {q | ∃ v, q.1.1.val γ.2 = some v}, fun π γ q ⟨v, hv⟩ => by
    refine ⟨π • v, ?_⟩
    change (π • q.1.1).val (π γ.2) = _
    simp [hv]⟩ Fx.none

private theorem owns : HasCell cells := by
  rintro _ _ _ ⟨_, h⟩
  exact Heap.mem_dom_of_eq_some h

-- Address 1 occurs only in the old contents of cell 0.
private theorem erases (n : ℕ) : ¬ Retained cells n := by
  intro keep
  let p : LPart ℕ (Heap ℕ) (thr ℕ).Fml := ((Heap.single 0 (.name 1), emp), Obs.none)
  have val : p.1.1.val 0 = some (.name 1) := by simp [p, Heap.single, Heap.set_val]
  have h := keep () 0 p ⟨_, val⟩ _ val
  dsimp only [p] at h
  rw [SSA.Std.set_single, supp_prod, Heap.supp_single, Val.supp_num, supp_emp, Val.supp_name] at h
  simp at h

-- After the store either exit with the address or pass it back to the loop.
private abbrev round := Label (A := ℕ) (.prod loc loc) loc
private def branch : round := Labels.choose (.fst .stoup) (.snd .stoup)

private theorem branch_valid : CValidLab (.prod cells cells) branch numeric := by
  have jumps (b : Bool) : CValidLabT (.prod cells cells)
      (if b then .fst .stoup else .snd .stoup : round) numeric := by
    rintro γ x q ⟨i, hi⟩ D hd hp k O eq
    have hx : Supports (↑D : Set ℕ) (Tree.ret x : (thr ℕ).Tr ℕ) :=
      SSA.Ref.supports_ret_of (Finset.subset_union_right.trans hd)
    cases b
    · exact Machine.safeDTot_retRev (Machine.supports_ret_inr.mpr hx) ⟨⟨.num i, hi⟩, fun _ => rfl⟩
    · exact Machine.safeDTot_retRev (Machine.supports_ret_inl.mpr hx) ⟨⟨.num i, hi⟩, fun _ => rfl⟩
  exact (Labels.choose_total (jumps true) (jumps false)).forget

private theorem seq {m k l} {J : LTyR (thr ℕ).parts [] m} {K : LTyR (thr ℕ).parts [] k}
    {L : LTyR (thr ℕ).parts [] l} {a : Label k m} {b : Label l k}
    (va : CValidLab K a J) (vb : CValidLab L b K) : CValidLab L (a.ssubst b) J := by
  intro γ x p mem D hx hp
  rw [CTm.den_ssubst_lab]
  exact SafeAt.bind equivariantD16 Heap.w1 (b.funSupports_den γ) (Finset.subset_union_left.trans hx) hp
    (va γ x p mem D hx hp) (vb γ)

-- Compare a store at the beginning of each round with one initial store
-- followed by stores on backedges. These rounds agree by associativity.
private theorem rotate (n : ℕ) :
    let h := putUpTo (A := ℕ) n
    CEqLab E cells (.fix .stoup (h.ssubst branch)) (h.ssubst (.fix .stoup (branch.ssubst (Labels.edge h)))) cells := by
  let h := putUpTo (A := ℕ) n
  let t := h.ssubst branch
  let u := branch.ssubst (Labels.edge h)
  have id {m} (J : LTyR (thr ℕ).parts [] m) : CEqLab (ξ := Comp.all9BA []) E J .stoup .stoup J :=
    CEqLab.refl equivariantD16 Heap.w1 (SafeRel.ValidLab.stoup (R := scPart (thr ℕ)) scPart_ret J)
  have vh := (putUpTo_total owns n).forget
  have i := id (.prod cells numeric)
  have edge : CValidLab (.prod cells numeric) (Labels.edge h) (.prod cells cells) :=
    (i.fst.pair (CEqLab.refl equivariantD16 Heap.w1 (seq vh i.snd.left))).left
  have vt := seq vh branch_valid
  have vu := seq branch_valid edge
  have same (γ : (model ℕ).env []) (x : ℕ) :
      (t.ssubst (Labels.edge h)).den γ x = (h.ssubst u).den γ x := by
    simp only [t, u, CTm.den_ssubst_lab, Tree.bind_assoc]
    congr 1
    funext y
    rw [CTm.den_ssubst_lab]
  have sq : UniformDer.Square E cells cells numeric t u h := by
    intro γ x p mem D hx hp
    change RelAt E _ _ _ ((t.ssubst (Labels.edge h)).den γ x) _ _
    rw [same]
    exact CEqLab.refl (E := E) equivariantD16 Heap.w1 (seq vh vu) γ x p mem D hx hp
  have rank : UniformSwap.NoRankDrop cells (t.ssubst (Labels.edge h)) (h.ssubst u) := by
    intro γ x p mem D hx
    rw [same]
    exact fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl
  exact Ranked.simulation equivariantD16 noInventD16 Heap.w1 localActD16 (id cells).left vt vu rank
    (finiteBranching _) sq (putUpTo_backup owns n)

example (n : ℕ) :
    let h := putUpTo (A := ℕ) (n + 1)
    ¬ Retained cells n ∧ ¬ Labels.Single cells h ∧
    CEqLab E cells (.fix .stoup (h.ssubst branch)) (h.ssubst (.fix .stoup (branch.ssubst (Labels.edge h)))) cells := by
  refine ⟨erases n, ?_, rotate (n + 1)⟩
  intro single
  let w := Heap.single (0 : ℕ) (.name 1)
  have mem : Labels.Owned cells () 0 w := ⟨emp, Obs.none, .name 1, by simp [w, Heap.single, Heap.set_val]⟩
  exact Nat.succ_ne_zero n ((putUpTo_one_iff (n + 1) () 0 w (by simp [w])).mp (single () 0 w mem))

end
end SSA.Designated.SC.Std.PrivateStore
