module

public import Silmaril.SSA.HavocResponse.Defs

/-! # Availability, single cells and precise supersets under selection -/

public section

namespace SSA.HavocResponse.Proofs

open Nom Ref SepAlg SSA.Std
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

theorem refill_sub (A : sig.Ty) (P : Assn I Γ) : (refill A P).Entails P := by
  cases A <;> first | exact fun _ _ hp => hp | exact fun _ _ hp => hp.1

private theorem no_room {S : Set (Heap 𝔸)} (hs : Selectable S) (l : 𝔸) :
    ∃ g : Heap 𝔸, l ∉ supp g ∧ ∀ p ∈ S, ¬ ∃ w, Join g p w := by
  obtain ⟨_, x, y, ⟨ne, _⟩, h⟩ := hs
  have key : ∃ a, l ≠ a ∧ ∀ p ∈ S, a ∈ p.dom := by
    by_cases e : l = x
    · exact ⟨y, e ▸ ne, fun p hp => (h p hp).2⟩
    · exact ⟨x, e, fun p hp => (h p hp).1⟩
  obtain ⟨a, ha, owned⟩ := key
  refine ⟨Heap.single a (.num 0), ?_, ?_⟩
  · simp [Heap.supp_single, Val.supp_num, ha]
  · rintro p hp ⟨w, j⟩
    exact Finset.disjoint_left.mp j.1 (Finset.mem_singleton_self a) (owned p hp)

theorem available {A : sig.Ty} {P : Assn I (A :: Γ)} (hav : P.Avail) : refill A P = P := by
  cases A <;> try rfl
  apply Assn.ext
  rintro ⟨γ, u⟩
  ext p
  refine ⟨fun hp => hp.1, fun hp => ⟨hp, fun hs => ?_⟩⟩
  obtain ⟨g, _, no⟩ := no_room hs (Classical.arbitrary 𝔸)
  obtain ⟨_, p, hp, j⟩ := hav γ g
  exact (no p hp j).elim

theorem availableNu {A : sig.Ty} {P : Assn I (A :: .base .loc :: Γ)}
    (hav : P.AvailNu) : (refill A P).AvailNu := by
  cases A <;> try exact hav
  intro γ w l hl hw
  obtain ⟨u, p, hp, j⟩ := hav γ w l hl hw
  refine ⟨u, p, ⟨hp, fun hs => ?_⟩, j⟩
  obtain ⟨g, hg, no⟩ := no_room hs l
  obtain ⟨_, p, hp, j⟩ := hav γ g l hl hg
  exact (no p hp j).elim

omit [Infinite 𝔸] in
private theorem single_not_selected {S : Set (Heap 𝔸)} {l : 𝔸} {v : Val 𝔸}
    (h : Heap.single l v ∈ S) : ¬ Selectable S := by
  rintro ⟨_, x, y, ⟨ne, _⟩, keys⟩
  obtain ⟨hx, hy⟩ := keys _ h
  exact ne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)

theorem selected_cell {P : Assn I Γ} (l : Tm sig .pure Γ (.base .loc))
    (h : P.Entails (ptAny l)) : selected P = P := by
  apply Assn.ext
  intro γ
  ext p
  refine ⟨fun hp => hp.1, fun hp => ⟨hp, fun hs => ?_⟩⟩
  obtain ⟨v, rfl⟩ := h γ hp
  exact (single_not_selected hp hs).elim

private theorem support_of_unique {J : Fam 𝔸 Unit (Heap 𝔸)}
    (unique : ∀ p ∈ J.sat (), ∀ q ∈ J.sat (), p = q) {p : Heap 𝔸} (hp : p ∈ J.sat ()) :
    supp (𝔸 := 𝔸) p ⊆ supp J := by
  refine supp_subset fun π hπ => ?_
  have fix : π • J = J := smul_eq_of_fixes_supp hπ
  apply unique _ _ p hp
  rw [← fix, Fam.smul_sat]
  exact Set.smul_mem_smul_set hp

theorem alternative (P Q : Assn I Γ) (γ : (I).env Γ) (sub : P.Entails Q)
    (hd : ((Q.wk (A := .unit)).fam γ).Determinate) :
    let K := ((selected P).wk (A := .unit)).fam γ
    let J := ((selected Q).wk (A := .unit)).fam γ
    K = (P.wk (A := .unit)).fam γ ∨ (K = J ∧ ∀ p ∈ J.sat (), supp (𝔸 := 𝔸) p ⊆ supp J) := by
  dsimp only
  by_cases hs : Selectable (P.sat γ)
  · right
    have ht : Selectable (Q.sat γ) := selectable_mono hs (sub γ) hd
    obtain ⟨p, hp, zp⟩ := hs.1
    constructor
    · apply Fam.ext
      funext u
      ext q
      constructor
      · exact fun h => ⟨sub γ h.1, fun _ => h.2 hs⟩
      · intro h
        have eq := unique_zeroed hd (sub γ hp) h.1 zp (h.2 ht)
        subst q
        exact ⟨hp, fun _ => zp⟩
    · exact fun _ hx => support_of_unique (J := ((selected Q).wk (A := .unit)).fam γ)
        (fun _ hu _ hv => unique_zeroed hd hu.1 hv.1 (hu.2 ht) (hv.2 ht)) hx
  · left
    apply Fam.ext
    funext u
    ext q
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => (hs h').elim⟩⟩

end SSA.HavocResponse.Proofs
