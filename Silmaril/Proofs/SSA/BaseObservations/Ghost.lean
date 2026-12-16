module

public import Silmaril.SSA.BaseObservations.Ghost.Defs
import Silmaril.SSA.ExecutionComparison.Names.Thms

public section

namespace SSA.BaseObservations.Proofs

open Nom SepAlg Machine
open scoped Pointwise

variable {𝔸 W T : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : ActSig} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {El : T → Type} [∀ s, Nominal 𝔸 (El s)] {s : T}
  (M : Machine 𝔸 S W) (F : Fam 𝔸 (El s) W) {P : Set W} {Q : Set (El s × W)}
  {D : Finset 𝔸}

private theorem unframed {A : Type} [Nominal 𝔸 A] {R : Set (A × W)}
    {B C : Finset 𝔸} {x y : A} {t u v : W}
    (e : Res.mk B (x, t) = Res.mk C (y, v)) (hb : Avoids B R) (hc : Avoids C R)
    (j : Join u emp v) (hq : (y, u) ∈ R) : (x, t) ∈ R := by
  have hem : supp (𝔸 := 𝔸) (emp : W) = ∅ :=
    Finset.subset_empty.mp (supp_subset (fun π _ => NomSepAlg.smul_emp π))
  obtain ⟨r, hj, hr⟩ := ExecutionComparison.Names.frame_rep e.symm hc hb
    (by rw [hem]; exact disjoint_bot_right) (by rw [hem]; exact disjoint_bot_right) j hq
  rwa [join_func (join_emp r) hj] at hr

theorem inhale_iff (hw : NomSepAlg.W1 𝔸 W) (hq : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (inhaleT S s F) P Q ↔ P ⊆ inhalePre F Q D := by
  constructor
  · intro ht h hh x p t hp hj hd
    obtain ⟨O, he, hr⟩ := Machine.Triple.of_op ht h hh emp h (join_emp h)
    change some (inhaleSet F h) = some O at he
    cases Option.some.inj he
    obtain ⟨C, y, r, v, heq, _, hc, hrj, hqr⟩ := hr _
      ⟨x, p, t, hp, hj, hd.mono_right Finset.subset_union_left, rfl⟩
    exact unframed heq ⟨D, hq, hd.mono_right Finset.subset_union_right⟩ hc hrj hqr
  · intro H
    apply Machine.Triple.op
    intro h hh g w hj
    refine ⟨inhaleSet F w, rfl, ?_⟩
    intro o ho
    change Res 𝔸 (El s × W) at o
    obtain ⟨C, ⟨x, t⟩, he, hd⟩ := Res.exists_rep_disjoint o (supp w ∪ supp F ∪ D)
    let B := C ∩ supp (𝔸 := 𝔸) (x, t)
    have e : o = Res.mk B (x, t) := he.trans (Res.mk_inter_supp C _).symm
    have hd' : Disjoint B (supp w ∪ supp F ∪ D) := hd.mono_left Finset.inter_subset_left
    obtain ⟨p, hp, hjp, hb⟩ := inhaleSet_mk hw (e ▸ ho) Finset.inter_subset_right
      (hd'.mono_right Finset.subset_union_left)
    obtain ⟨u, hu, hut⟩ := join_assoc (join_comm hj) hjp
    have dw : Disjoint B (supp (𝔸 := 𝔸) h ∪ supp g) := by
      rw [← hw h g w hj]
      exact hd'.mono_right (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
    have dq := hd'.mono_right Finset.subset_union_right
    refine ⟨B, x, u, t, e, dw.mono_right Finset.subset_union_right,
      ⟨D, hq, dq⟩, join_comm hut, H hh x p u hp hu ?_⟩
    rw [← hb]
    exact Finset.disjoint_union_right.mpr ⟨dw.mono_right Finset.subset_union_left, dq⟩

private theorem hasOutcome {α : Type} {O O' : Set α} (he : orFault O = some O') :
    O.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr (by intro h; simp [orFault, h] at he)

theorem exhale_iff (hw : NomSepAlg.W1 𝔸 W) (hd : F.Determinate)
    (hq : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (exhaleT S s F) P Q ↔ P ⊆ exhalePre F Q := by
  constructor
  · intro ht h hh
    obtain ⟨O, he, hr⟩ := Machine.Triple.of_op ht h hh emp h (join_emp h)
    change orFault (exhaleSet F h) = some O at he
    obtain ⟨_, x, r, p, hj, hp, _⟩ := hasOutcome he
    rw [exhaleSet_eq hd hj hp hw, orFault_singleton] at he
    cases Option.some.inj he
    obtain ⟨C, y, u, v, heq, _, hc, hu, hv⟩ := hr _ (Set.mem_singleton _)
    exact ⟨x, r, p, hj, hp, unframed heq ⟨D, hq, disjoint_bot_left⟩ hc hu hv⟩
  · intro H
    apply Machine.Triple.op
    intro h hh g w hj
    obtain ⟨x, r, p, hjp, hp, hx⟩ := H hh
    obtain ⟨v, hjr, hjv⟩ := join_assoc (join_comm hjp) hj
    refine ⟨{Res.mk ∅ (x, v)}, ?_, ?_⟩
    · change orFault (exhaleSet F w) = _
      rw [exhaleSet_eq hd (join_comm hjv) hp hw, orFault_singleton]
      rfl
    · intro o ho
      exact ⟨∅, x, r, v, ho, disjoint_bot_left, ⟨D, hq, disjoint_bot_left⟩, hjr, hx⟩

theorem observe_iff (hw : NomSepAlg.W1 𝔸 W) (hf : F.Functional)
    (hq : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (observeT S s F) P Q ↔ P ⊆ observePre F Q := by
  constructor
  · intro ht h hh
    obtain ⟨O, he, hr⟩ := Machine.Triple.of_op ht h hh emp h (join_emp h)
    change orFault (observeSet F h) = some O at he
    obtain ⟨_, x, r, p, hj, hp, _⟩ := hasOutcome he
    rw [observeSet_eq hf hj hp hw, orFault_singleton] at he
    cases Option.some.inj he
    obtain ⟨C, y, u, v, heq, _, hc, hu, hv⟩ := hr _ (Set.mem_singleton _)
    exact ⟨x, r, p, hj, hp, unframed heq ⟨D, hq, disjoint_bot_left⟩ hc hu hv⟩
  · intro H
    apply Machine.Triple.op
    intro h hh g w hj
    obtain ⟨x, r, p, hjp, hp, hx⟩ := H hh
    obtain ⟨v, _, hjv⟩ := join_assoc (join_comm hjp) hj
    refine ⟨{Res.mk ∅ (x, w)}, ?_, ?_⟩
    · change orFault (observeSet F w) = _
      rw [observeSet_eq hf (join_comm hjv) hp hw, orFault_singleton]
      rfl
    · intro o ho
      exact ⟨∅, x, h, w, ho, disjoint_bot_left, ⟨D, hq, disjoint_bot_left⟩, hj, hx⟩

theorem wand_strict (z : 𝔸) :
    let Q : Set (𝔸 × W) := {v | v.1 ≠ z}
    Supports ({z} : Set 𝔸) Q ∧
      inhalePre (names 𝔸 W) Q {z} = Set.univ ∧ wandPre (names 𝔸 W) Q = ∅ := by
  have hf : supp (𝔸 := 𝔸) (names 𝔸 W) = ∅ := by
    apply Finset.subset_empty.mp
    apply supp_subset
    intro π _
    ext x : 2
    rw [Fam.smul_sat]
    change π • ({emp} : Set W) = {emp}
    rw [Set.smul_set_singleton, NomSepAlg.smul_emp]
  refine ⟨supports_set ?_, Set.eq_univ_of_forall ?_, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  · intro π hπ v hv e
    exact hv (π.injective (e.trans (hπ z rfl).symm))
  · intro h x p t _ _ hd e
    change x = z at e
    subst x
    rw [hf, Finset.sdiff_empty, supp_prod, supp_name] at hd
    exact Finset.disjoint_left.mp hd (Finset.mem_union_left _ (Finset.mem_singleton_self z))
      (Finset.mem_union_right _ (Finset.mem_singleton_self z))
  · intro h H
    exact H z emp rfl h (join_emp h) rfl

end SSA.BaseObservations.Proofs
