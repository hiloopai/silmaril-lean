module

public import Silmaril.SSA.TypedCompleteness.Existing.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Existing.Core

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Existing.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
open SSA.TypedCompleteness.Proofs (realize_wk)

variable {A : sig.Ty} {r s : Reg sig Γ (.arr A)} {P : Assn (model N) Γ}
  {U : Assn (model N) (A :: Γ)}

private def select (w : Heap N) (p : N → Prop) [DecidablePred p] : Heap N where
  dom := w.dom.filter p
  val x := if p x then w.val x else none
  hdom x := by by_cases hx : p x <;> simp [hx, w.hdom]

omit [Infinite N] in
private theorem split_heap (w : Heap N) (D : Finset N) :
    ∃ h g, Join h g w ∧ h.dom.card ≤ D.card ∧ Disjoint D g.dom := by
  let h := select w (· ∈ D)
  let g := select w (· ∉ D)
  have hh : h.dom ⊆ D := fun _ hx => (Finset.mem_filter.mp hx).2
  have hg : Disjoint D g.dom := Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_filter.mp hy).2 hx
  refine ⟨h, g, Heap.join_iff.mpr ⟨hg.mono_left hh, ?_⟩, Finset.card_le_card hh, hg⟩
  apply Heap.ext_val
  funext x
  rw [Heap.union_val]
  by_cases hx : x ∈ D <;> simp [h, g, select, hx]

theorem existing_ren {p : sig.CTy} {t : LTm sig Γ l p} {Δ : Ctx sig}
    (ht : existing t) (ρ : Ren Γ Δ) : existing (t.ren ρ) := by
  induction t generalizing Δ with
  | stoup | top | abort => trivial
  | fst _ ih | snd _ ih | app _ _ ih | let_ _ _ ih | letpair _ _ ih | lam _ ih => exact ih ht _
  | pair _ _ ih jh | slet _ _ ih jh | case _ _ _ ih jh => exact ⟨ih ht.1 _, jh ht.2 _⟩
  | op _ _ _ ih => exact ⟨ht.1, ih ht.2 _⟩
  | fix => exact ht.1.elim

private theorem replay_exit (hr : existing r) {γ : (model N).env Γ} {a : (model N).ty A}
    {w u : Heap N} (hx : (model N).M.Exits ((realize (model N) r).den γ) w ∅ a u) :
    ∃ D, D.card ≤ visits r ∧ Replays ((realize (model N) r).den γ) w D a u := by
  let L : LTyR (model N) Γ (.arr A) := .arr A .top .one
  have dt := total_of_returns (L := L) (P := wp L r) hr (fun _ _ h => h)
  have ht : TypReg (L.set .one) (realize (model N) r) (wp L r) := (sound dt).typ
  obtain ⟨D, b, v, hD, h⟩ := footprint hr γ w (ht γ w ⟨a, u, hx, trivial⟩ _ _ (join_emp w)).1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (unique hr hx ⟨_, _, _, whole h, rfl⟩)
  exact ⟨D, hD, h⟩

-- For two successful runs with the same output, remove the part
-- outside *both* sets of visited addresses. Heap cancellation gives
-- the same result on the remaining small input.
theorem shared_core (hr : existing r) (hs : existing s) {γ : (model N).env Γ}
    {w u : Heap N} {a : (model N).ty A}
    (hx : (model N).M.Exits ((realize (model N) r).den γ) w ∅ a u)
    (hy : (model N).M.Exits ((realize (model N) s).den γ) w ∅ a u) :
    ∃ h g q, Join h g w ∧ h.dom.card ≤ visits r + visits s ∧ Join q g u ∧
      (model N).M.Exits ((realize (model N) r).den γ) h ∅ a q ∧
      (model N).M.Exits ((realize (model N) s).den γ) h ∅ a q := by
  obtain ⟨D, hD, hd⟩ := replay_exit hr hx
  obtain ⟨E, hE, he⟩ := replay_exit hs hy
  obtain ⟨h, g, hj, hb, hg⟩ := split_heap w (D ∪ E)
  obtain ⟨hdg, heg⟩ := Finset.disjoint_union_left.mp hg
  obtain ⟨q, hq, hjq⟩ := hd h g hj hdg
  obtain ⟨v, hv, hjv⟩ := he h g hj heg
  have eq := join_cancel hjv hjq
  subst v
  exact ⟨h, g, q, hj, hb.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hD hE)), hjq, hq, hv⟩

theorem single (hr : existing r) (hs : existing s) (h : Common (.arr A U .one) r s P) :
    Der (specs N) (effects N) (.eqReg (.arr A U .one) (realize (model N) r) (realize (model N) s) P) := by
  let k := visits r + visits s
  have hn : Named (small k (Assn.top (I := model N) (Γ := Γ))) :=
    named_iff_bounded.mpr ⟨k, fun _ _ hh => hh.2⟩
  obtain ⟨B, C, hc, he⟩ := hn
  let H := core r.wk s.wk C
  let V := U.map (fun δ : (model N).env (A :: B :: Γ) => (δ.1.1, δ.2)) fun _ _ => rfl
  let F := compatible (answer r.wk H) V
  have d := core_frame r.wk s.wk C V (existing_ren hr Ren.wk) (existing_ren hs Ren.wk) hc
  refine .conseqEq (Der.exEq (P := H.star F) ?_) ?_
  · rw [realize_wk, realize_wk]
    exact d
  intro γ w hw
  obtain ⟨a, u, hx, hy, hu⟩ := h γ w hw
  obtain ⟨m, g, q, hj, hb, hjq, hq, hv⟩ := shared_core hr hs hx hy
  have hm : m ∈ C.ex.sat γ := by rw [he]; exact ⟨trivial, hb⟩
  obtain ⟨e, hm⟩ := hm
  have h₁ : (model N).M.Exits ((realize (model N) (r.wk (B := B))).den (γ, e)) m ∅ a q := by
    rwa [← realize_wk, RTm.den_wk]
  have h₂ : (model N).M.Exits ((realize (model N) (s.wk (B := B))).den (γ, e)) m ∅ a q := by
    rwa [← realize_wk, RTm.den_wk]
  have hh : m ∈ H.sat (γ, e) := ⟨hm, a, q, h₁, h₂⟩
  exact ⟨e, m, g, hh, ⟨a, q, u, ⟨m, hh, h₁⟩, hjq, hu⟩, hj⟩

end SSA.TypedCompleteness.Existing.Proofs
