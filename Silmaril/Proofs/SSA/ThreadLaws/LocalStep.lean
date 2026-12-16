module

public import Silmaril.Proofs.SSA.ThreadLaws.Schedule

/-! Transport a scheduled base action between two pool frames. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t a : 𝔸} {q : E.Q}

local notation "Thread" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Resource" => Part 𝔸 W Fml
local notation "State" => Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

variable (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
  {B : Finset 𝔸} {a₀ : S.Act} {b₀ : S.R a₀} {h g w h' w' g₂ w₂ w₂' : W}

include hW in
theorem pers_move (hl : M.PersAct a₀) (h0 : M.step a₀ h ≠ none)
    (hj : Join h g w) (hs : M.ActStep a₀ w B b₀ w') (hj' : Join h' g w')
    (hj₂ : Join h g₂ w₂) (hj₂' : Join h' g₂ w₂') (ha : Disjoint B (supp a₀))
    (hd : Disjoint B (supp w₂)) : M.ActStep a₀ w₂ B b₀ w₂' := by
  obtain ⟨O, ho, hm, hb, hw⟩ := hs
  have hg₂ : Disjoint B (supp g₂) := hd.mono_right (by rw [hW _ _ _ hj₂]; exact Finset.subset_union_right)
  obtain ⟨O₂, ho₂, hm₂⟩ := hl.move h0 hj ho hm hb ha hw hj' hj₂ hj₂' hg₂
  refine ⟨O₂, ho₂, hm₂, ?_, hd⟩
  rw [supp_prod, hW _ _ _ hj'] at hb
  rw [supp_prod, hW _ _ _ hj₂']
  rw [hW _ _ _ hj] at hw
  intro x hx
  rcases Finset.mem_union.mp (hb hx) with he | he
  · exact Finset.mem_union_left _ he
  rcases Finset.mem_union.mp he with he | he
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ he)
  · exact (Finset.disjoint_left.mp hw hx (Finset.mem_union_right _ he)).elim

include hW in
theorem local_move (hl : M.LocalAct a₀) (h0 : M.step a₀ h ≠ none)
    (hj : Join h g w) (hs : M.ActStep a₀ w B b₀ w') (hj' : Join h' g w')
    (hj₂ : Join h g₂ w₂) (ha : Disjoint B (supp a₀)) (hd : Disjoint B (supp w₂)) :
    ∃ w₂', Join h' g₂ w₂' ∧ M.ActStep a₀ w₂ B b₀ w₂' := by
  obtain ⟨O, ho, hm, hb, hw⟩ := hs
  have hg₂ : Disjoint B (supp g₂) := hd.mono_right (by rw [hW _ _ _ hj₂]; exact Finset.subset_union_right)
  obtain ⟨w₂', _, hj₂', _⟩ := hl.move h0 hj ho hm hb ha hw hj' hj₂ hg₂
  exact ⟨w₂', hj₂', pers_move hW hl.persAct h0 hj ⟨O, ho, hm, hb, hw⟩ hj' hj₂ hj₂' ha hd⟩

include hI in
theorem base_names (ha : supp a₀ ⊆ D) (hw : supp w ⊆ D) (hs : M.ActStep a₀ w B b₀ w') :
    D ∪ (supp w ∪ supp (b₀, w')) ∪ supp w = D ∪ B := by
  obtain ⟨O, ho, hm, hb, _⟩ := hs
  have he := hI _ _ _ ho _ hm
  rw [Res.supp_mk] at he
  have hq : supp (b₀, w') ⊆ D ∪ B := by
    intro x hx
    by_cases hp : x ∈ B
    · exact Finset.mem_union_right _ hp
    · exact Finset.mem_union_left _ ((Finset.union_subset ha hw) (he (Finset.mem_sdiff.mpr ⟨hx, hp⟩)))
  exact Finset.Subset.antisymm
    (Finset.union_subset (Finset.union_subset Finset.subset_union_left
      (Finset.union_subset (hw.trans Finset.subset_union_left) hq)) (hw.trans Finset.subset_union_left))
    (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      (((hb.trans Finset.subset_union_right).trans Finset.subset_union_right).trans Finset.subset_union_left))

noncomputable abbrev base (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Thread) : Thread :=
  Tree.node ⟨.inl k, v⟩ κ

variable {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml} {b : S.Ret k}

theorem arg_known (hk : Known E D σ q) (ht : σ.pool.val t = some (base k v κ, p)) :
    supp (𝔸 := 𝔸) (ActSig.Act.mk (S := S) k v) ⊆ D := by
  rw [ActSig.supp_act]
  have hh := Tree.supports_node_arg (Cfg.supports_thr hk.pool ht).2.1
  exact supp_subset (show Supports (↑D : Set 𝔸) v from hh)

include hW hI in
theorem base_step (hk : Known E D σ q) (hf : Fits sem σ (E.part q))
    (ht : σ.pool.val t = some (base k v κ, p)) (hl : M.LocalAct ⟨k, v⟩)
    (hs : M.ActStep ⟨k, v⟩ p.1 B b h') (hd : Disjoint B D) :
    By M sem E t (D, σ, q) (D ∪ B, σ.setThr t (κ b) (h', p.2), q) := by
  obtain ⟨z, hz⟩ := hf
  obtain ⟨e, he, hj⟩ := hz.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  have ha := arg_known hk ht
  have hw := hk.supp_whole hz
  have h0 : M.step ⟨k, v⟩ p.1 ≠ none := by obtain ⟨_, he, _⟩ := hs; rw [he]; exact Option.some_ne_none _
  obtain ⟨w', hj', hx⟩ := local_move hW hl h0 (join_emp _) hs (join_emp _) hj.1
    (hd.mono_right ha) (hd.mono_right hw)
  rw [← base_names hI ha hw hx]
  exact .mk hz (.base ht he hj hx hj') (hd.mono_right (Finset.union_subset subset_rfl hw))

include hW hI in
theorem base_inv (hk : Known E D σ q) (ht : σ.pool.val t = some (base k v κ, p))
    (hl : M.PersAct ⟨k, v⟩) (h0 : M.step ⟨k, v⟩ p.1 ≠ none)
    {u : State} (hs : By M sem E t (D, σ, q) u) :
    ∃ B b h', M.ActStep ⟨k, v⟩ p.1 B b h' ∧ Disjoint B D ∧
      u = (D ∪ B, σ.setThr t (κ b) (h', p.2), q) := by
  cases hs with
  | mk hf hs hd =>
    obtain ⟨e, _, b, w', h', he, hj, hx, hj', rfl, rfl⟩ := hs.base_inv ht
    obtain rfl := join_func hj (hf.thr_join ht he)
    have ha := arg_known hk ht
    have hw := hk.supp_whole hf
    have hd' := hd.mono_right Finset.subset_union_left
    have hp : supp p.1 ⊆ D := (by rw [hW _ _ _ hj.1] at hw; exact Finset.subset_union_left.trans hw)
    exact ⟨_, b, h', pers_move hW hl h0 hj.1 hx hj' (join_emp _) (join_emp _)
      (hd'.mono_right ha) (hd'.mono_right hp), hd', by rw [base_names hI ha hw hx]⟩

end SSA.Pool.ThreadLaws
