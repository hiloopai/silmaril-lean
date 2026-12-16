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

private def events {A : Type} [Nominal 𝔸 A] (keep : Bool) (R : Fam 𝔸 A W) (w : W) :
    Set (Res 𝔸 (A × W)) :=
  {o | ∃ x r p, Join r p w ∧ p ∈ R.sat x ∧
    o = Res.mk (supp (𝔸 := 𝔸) x \ (supp R ∪ supp w)) (x, if keep then w else r)}

private theorem split_iff (keep : Bool) (a : S.Act) (R : Fam 𝔸 (S.R a) W)
    {U : Set (S.R a × W)} (step : ∀ w, M.step a w = orFault (events keep R w))
    (hw : NomSepAlg.W1 𝔸 W) (hq : Supports (↑D : Set 𝔸) U) :
    M.Triple (Tree.op a) P U ↔ P ⊆ framedPre keep R U D := by
  have avoidsFrame {h g w : W} (j : Join h g w) (x : S.R a) :
      Disjoint (supp (𝔸 := 𝔸) x \ (supp R ∪ supp w)) (supp g) := by
    rw [hw h g w j]
    exact Finset.disjoint_left.mpr fun _ hx hg =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ (Finset.mem_union_right _ hg))
  constructor
  · intro ht h hh
    obtain ⟨_, he, _⟩ := ht.of_op h hh emp h (join_emp h)
    rw [step] at he
    obtain ⟨_, x, r, p, j, hp, _⟩ := hasOutcome he
    refine ⟨⟨x, r, p, j, hp⟩, ?_⟩
    intro g w hj x' r' p' j' hp' hd
    obtain ⟨O, he, hr⟩ := ht.of_op h hh g w hj
    rw [step] at he
    rw [← orFault_eq_some he] at hr
    obtain ⟨B, y, v, t, e, hb, hc, jv, hqv⟩ := hr _ ⟨x', r', p', j', hp', rfl⟩
    exact ExecutionComparison.Names.frame_rep e.symm hc ⟨D, hq, hd⟩ hb (avoidsFrame hj x') jv hqv
  · intro H
    apply Machine.Triple.op
    intro h hh g w hj
    obtain ⟨⟨x, r, p, j, hp⟩, hh'⟩ := H hh
    obtain ⟨v, _, hv⟩ := join_assoc (join_comm j) hj
    have hn : (events keep R w).Nonempty := ⟨_, x, v, p, join_comm hv, hp, rfl⟩
    refine ⟨_, by rw [step, orFault, ite_eq_right hn.ne_empty], ?_⟩
    rintro o ⟨y, u, k, ju, hk, he⟩
    let L := supp (𝔸 := 𝔸) R ∪ supp w
    let B := supp (𝔸 := 𝔸) y \ L
    obtain ⟨π, fix, hd⟩ := exists_fresh_perm B L D Finset.sdiff_disjoint
    have fixed {z : W} (hz : supp (𝔸 := 𝔸) z ⊆ supp w) : π • z = z :=
      supp_supports z π (fun b hb => fix b (Finset.mem_union_right _ (hz hb)))
    have hwu := hw u k w ju
    have hu : π • u = u := fixed (by rw [hwu]; exact Finset.subset_union_left)
    have hk' := Fam.smul_mem (fun b hb => fix b (Finset.mem_union_left _ hb)) hk
    rw [fixed (z := k) (by rw [hwu]; exact Finset.subset_union_right)] at hk'
    have eB : B.map π.toEmbedding = supp (π • y) \ L := by
      rw [show B = _ \ L from rfl, Finset.map_sdiff_perm, ← supp_smul, FinPerm.map_eq_of_fixes fix]
    rw [eB] at hd
    obtain ⟨t, jt, ht⟩ := hh' g w hj (π • y) u k ju hk' hd
    refine ⟨_, π • y, t, _, ?_, avoidsFrame hj (π • y), ⟨D, hq, hd⟩, jt, ht⟩
    have so : supp (𝔸 := 𝔸) o ⊆ L := by
      cases keep with
      | false => exact exhaleSet_supp hw ⟨y, u, k, ju, hk, he⟩
      | true => exact observeSet_supp ⟨y, u, k, ju, hk, he⟩
    rw [← supp_supports o π (fun b hb => fix b (so hb)), he, Res.smul_mk]
    change Res.mk (B.map π.toEmbedding) (π • y, π • (if keep then w else u)) = _
    rw [eB]
    cases keep <;> simp [fixed (Finset.Subset.refl _), hu, L]

theorem exhale_framed (hw : NomSepAlg.W1 𝔸 W) (hq : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (exhaleT S s F) P Q ↔ P ⊆ framedPre false F Q D := by
  exact split_iff (M.withGhost El) false ⟨.inr (.exhale s), F⟩ F (fun _ => rfl) hw hq

theorem observe_framed (hw : NomSepAlg.W1 𝔸 W) (hq : Supports (↑D : Set 𝔸) Q) :
    (M.withGhost El).Triple (observeT S s F) P Q ↔ P ⊆ framedPre true F Q D := by
  exact split_iff (M.withGhost El) true ⟨.inr (.observe s), F⟩ F (fun _ => rfl) hw hq

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem split_exhale (hd : F.Determinate) : splitPre false F Q = exhalePre F Q := by
  ext h
  constructor
  · rintro ⟨⟨x, r, p, hj, hp⟩, hq⟩
    exact ⟨x, r, p, hj, hp, hq x r p hj hp⟩
  · rintro ⟨x, r, p, hj, hp, hq⟩
    refine ⟨⟨x, r, p, hj, hp⟩, ?_⟩
    intro y t u hj' hp'
    obtain ⟨rfl, rfl⟩ := hd hj hj' hp hp'
    exact hq

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem split_observe (hf : F.Functional) : splitPre true F Q = observePre F Q := by
  ext h
  constructor
  · rintro ⟨⟨x, r, p, hj, hp⟩, hq⟩
    exact ⟨x, r, p, hj, hp, hq x r p hj hp⟩
  · rintro ⟨x, r, p, hj, hp, hq⟩
    refine ⟨⟨x, r, p, hj, hp⟩, ?_⟩
    intro y t u hj' hp'
    rw [← hf hj hj' hp hp']
    exact hq

private theorem determined {A : Type} [Nominal 𝔸 A] {U : Set (A × W)}
    (hu : U.Subsingleton) {x : A} {r : W} (h : (x, r) ∈ U)
    (hd : Supports (↑D : Set 𝔸) U) : supp (𝔸 := 𝔸) (x, r) ⊆ D :=
  supp_subset fun _ f => hu (hd.smul_mem f h) h

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem outputs_unique_iff {A : Type} [Nominal 𝔸 A] (R : Fam 𝔸 A W) :
    (outputs R).Subsingleton ↔ ({h | ∃ x, h ∈ R.sat x} : Set W).Subsingleton ∧ R.Functional := by
  constructor
  · intro hr
    constructor
    · rintro p ⟨x, hx⟩ q ⟨y, hy⟩
      exact congrArg Prod.snd (hr (show (x, p) ∈ outputs R from hx) (show (y, q) ∈ outputs R from hy))
    · intro _ _ p _ q x y _ _ hx hy
      exact congrArg Prod.fst (hr (show (x, p) ∈ outputs R from hx) (show (y, q) ∈ outputs R from hy))
  · rintro ⟨hp, hf⟩ ⟨x, p⟩ hx ⟨y, q⟩ hy
    obtain rfl := hp ⟨x, hx⟩ ⟨y, hy⟩
    exact Prod.ext (hf (join_comm (join_emp p)) (join_comm (join_emp p)) hx hy) rfl

theorem inhale_singleton {A : Type} [Nominal 𝔸 A] {R : Fam 𝔸 A W} {x : A} {r g v : W}
    (hr : (outputs R).Subsingleton) (hx : (x, r) ∈ outputs R) (jr : Join r g v) :
    inhaleSet R g = {Res.mk ∅ (x, v)} := by
  have hs : Supports (↑(supp (𝔸 := 𝔸) R) : Set 𝔸) (outputs R) :=
    supports_set (fun π f _ hx => Fam.smul_mem f hx)
  have hb := Finset.sdiff_eq_empty_iff_subset.mpr (determined hr hx hs)
  ext o
  constructor
  · rintro ⟨y, u, z, hy, ju, _, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hr (show (y, u) ∈ outputs R from hy) hx)
    rw [join_func (join_comm ju) jr, hb]
    rfl
  · rintro rfl
    exact ⟨x, r, v, hx, join_comm jr, by rw [hb]; exact disjoint_bot_left, by rw [hb]⟩

theorem replace_zero {t : T} (R : Fam 𝔸 (El t) W)
    (he : (M.withGhost El).Equivariant) (hi : (M.withGhost El).NoInvent)
    (hw : NomSepAlg.W1 𝔸 W) (hd : F.Determinate) (hr : (outputs R).Subsingleton)
    {c : Tree (ghostSig 𝔸 S El W).R (El t)}
    (hc : (M.withGhost El).TripleTotal c {h | ∃ x, h ∈ F.sat x} (outputs R))
    (hn : (M.withGhost El).Nb D c {h | ∃ x, h ∈ F.sat x}) :
    (M.withGhost El).Agree c ((exhaleT S s F).bind (fun _ => inhaleT S t R))
      {h | ∃ x, h ∈ F.sat x} := by
  intro h hh g w j
  have H := hc.1 h hh g w j
  have nd := (hc.2 h hh g w j).1
  have shape : ∀ o, (M.withGhost El).ExitsTo c w o →
      ∃ x r v, (x, r) ∈ outputs R ∧ Join r g v ∧ o = Res.mk ∅ (x, v) := by
    rintro _ ⟨B, y, u, e, rfl⟩
    obtain ⟨C, x, r, v, eq, hg, ⟨D', hs, hC⟩, jr, hx⟩ := H.2 _ _ _ e
    refine ⟨x, r, v, hx, jr, eq.trans (Res.mk_congr ?_)⟩
    have dx := hC.mono_right (determined hr hx hs)
    rw [supp_prod] at dx
    have dj : Disjoint C (supp (𝔸 := 𝔸) (x, v)) := by
      rw [supp_prod, hw r g v jr, ← Finset.union_assoc, Finset.disjoint_union_right]
      exact ⟨dx, hg⟩
    exact fun a ha => iff_of_false (fun k => Finset.disjoint_left.mp dj k ha)
      (Finset.notMem_empty a)
  obtain ⟨o, eo⟩ := ((hn h hh g w j).2.1).resolve_left nd
  obtain ⟨x, r, v, hx, jr, rfl⟩ := shape _ eo
  have hc' : (M.withGhost El).OutIs c w {Res.mk ∅ (x, v)} := by
    refine ⟨H.1, nd, fun o => ⟨?_, fun e => e.symm ▸ eo⟩⟩
    intro h'
    obtain ⟨y, u, z, hy, ju, rfl⟩ := shape _ h'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hr hy hx)
    rw [join_func ju jr]
    rfl
  have hv := inhale_singleton hr hx jr
  obtain ⟨e, hp⟩ := hh
  let a : (ghostSig 𝔸 S El W).Act := ⟨.inr (.inhale t), R⟩
  let b : (ghostSig 𝔸 S El W).Act := ⟨.inr (.exhale s), F⟩
  have inh : (M.withGhost El).step a g = some {Res.mk ∅ (x, v)} := congrArg some hv
  have exh : (M.withGhost El).step b w = some {Res.mk ∅ (e, g)} := by
    change orFault (exhaleSet F w) = _
    rw [exhaleSet_eq hd (join_comm j) hp hw, orFault_singleton]
    rfl
  exact (hc'.out_eq (outIs_op inh)).trans (out_op_bind_uniq he hi
    (d := fun _ => inhaleT S t R) (fun π f _ => Tree.supports_op (supp_supports a) π f) exh).symm

end SSA.BaseObservations.Proofs
