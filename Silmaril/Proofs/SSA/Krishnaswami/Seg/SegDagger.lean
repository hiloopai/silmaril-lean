module

public import Silmaril.SSA.Krishnaswami.Seg.SegDagger.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegDagger.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

variable {sc : Finset 𝔸} {f : X → FsTree 𝔸 S (Y ⊕ X)}

local notation "𝓕" => (fun (x : X) (p : W × E.FsQ) => M.segFam E G (f x) p)

local notation "𝓡" => Machine.rsys M (fun x => Subtype.val (f x)) E

section Rounds

variable (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hN : E.Named G)
  (hf : FunSupports (↑sc : Set 𝔸) fun x => (f x).1)

include hE hI hW hN hf

theorem proof_round_of_move {u u' : Finset 𝔸 × X × W × E.Q} {k : Res 𝔸 (X × (W × E.FsQ))} {b : Bool}
    (hR : RC G sc u k) (hm : (𝓡).move u b u') :
    ∃ (m : Seg.Mark) (k' : Res 𝔸 (X × (W × E.FsQ))), m.marked = b ∧
      (m, Sum.inr k') ∈ (Seg.body 𝓕 k).ex ∧ RC G sc u' k' := by
  obtain ⟨D, x, h, q⟩ := u
  obtain ⟨D', x', h', q'⟩ := u'
  obtain ⟨C, qf, hq, hk, hrep⟩ := hR
  obtain rfl : qf.1 = q := hq
  obtain rfl : k = Res.mk C (x, (h, qf)) := hk
  have hrep : LRep (E := E) G sc D C x (h, qf) := hrep
  obtain ⟨B, N, e, hD⟩ := hm
  obtain rfl : D' = D ∪ B ∪ N := hD
  have e : M.AExits E.flag D (f x).1 h (E.withFlag qf.1 false) B N (Sum.inr x') h'
    (E.withFlag q' b) := e
  obtain ⟨m, e', hmb⟩ := e.flag_marks 1 rfl
  have e' : M.AExits E.marks D (f x).1 h (E.withMarks qf.1 1) B N (Sum.inr x') h'
    (E.withMarks q' m) := e'
  obtain ⟨q₀, hq₀, hmem, hdis, hrep', -⟩ := body_inr_of hE hI hW hN hf hrep e'
  exact ⟨m, _, hmb, hmem, C ∪ (B ∪ N), q₀, hq₀, rfl, hrep'⟩

theorem proof_move_of_round {u : Finset 𝔸 × X × W × E.Q} {k k' : Res 𝔸 (X × (W × E.FsQ))}
    {m : Seg.Mark} (hR : RC G sc u k) (hm : (m, Sum.inr k') ∈ (Seg.body 𝓕 k).ex) :
    ∃ u', (𝓡).move u m.marked u' ∧ RC G sc u' k' := by
  obtain ⟨D, x, h, q⟩ := u
  obtain ⟨C, qf, hq, hk, hrep⟩ := hR
  obtain rfl : qf.1 = q := hq
  obtain rfl : k = Res.mk C (x, (h, qf)) := hk
  have hrep : LRep (E := E) G sc D C x (h, qf) := hrep
  obtain ⟨B, N, x', h', q', e, rfl, hdis, hrep'⟩ := body_inr_run hE hI hW hN hf hrep hm
  exact ⟨(D ∪ B ∪ N, x', h', q'.1), ⟨B, N, e.marks_flag, rfl⟩, C ∪ (B ∪ N), q', rfl, rfl, hrep'⟩

theorem proof_reach_of_rsys {u u' : Finset 𝔸 × X × W × E.Q} {k : Res 𝔸 (X × (W × E.FsQ))}
    (hR : RC G sc u k) (hr : (𝓡).Reach u u') :
    ∃ (m : Seg.Mark) (k' : Res 𝔸 (X × (W × E.FsQ))),
      Seg.Obs.Reach (Seg.body 𝓕) m k k' ∧ RC G sc u' k' := by
  induction hr with
  | refl => exact ⟨1, k, Seg.Obs.Reach.refl k, hR⟩
  | @tail u₁ u₂ _ ht ih =>
    obtain ⟨m, k₁, hr₁, hR₁⟩ := ih
    rcases ht with hf' | ⟨b, hmv⟩
    · exact hf'.elim
    · obtain ⟨m', k₂, -, hmem, hR₂⟩ := proof_round_of_move hE hI hW hN hf hR₁ hmv
      exact ⟨m * m', k₂, hr₁.tail hmem, hR₂⟩

theorem proof_rsys_of_reach {m : Seg.Mark} {k k' : Res 𝔸 (X × (W × E.FsQ))}
    (hr : Seg.Obs.Reach (Seg.body 𝓕) m k k') :
    ∀ u : Finset 𝔸 × X × W × E.Q, RC G sc u k → ∃ u', RC G sc u' k' ∧ (𝓡).Reach u u' ∧
      (m.marked = true → ∃ u₁ u₂, (𝓡).Reach u u₁ ∧ (𝓡).move u₁ true u₂ ∧ (𝓡).Reach u₂ u') := by
  induction hr with
  | refl z => exact fun u hR => ⟨u, hR, Sys.Reach.refl _, fun h => by simp at h⟩
  | @head m m' z z₁ z₂ hm _ ih =>
    intro u hR
    obtain ⟨u₁, hmv, hR₁⟩ := proof_move_of_round hE hI hW hN hf hR hm
    obtain ⟨u', hR', hr', hmk⟩ := ih u₁ hR₁
    refine ⟨u', hR', (Sys.Reach.move hmv).trans hr', fun hmm => ?_⟩
    rw [Seg.Mark.marked_mul, Bool.or_eq_true] at hmm
    rcases hmm with h1 | h1
    · rw [h1] at hmv
      exact ⟨u, u₁, Sys.Reach.refl _, hmv, hr'⟩
    · obtain ⟨v₁, v₂, a, b, c⟩ := hmk h1
      exact ⟨v₁, v₂, (Sys.Reach.move hmv).trans a, b, c⟩

theorem proof_infM_of_rsys {u : Finset 𝔸 × X × W × E.Q} {k : Res 𝔸 (X × (W × E.FsQ))}
    (hR : RC G sc u k) (hi : (𝓡).Inf u) : Seg.Obs.InfM (Seg.body 𝓕) k := by
  refine ⟨fun k => ∃ u, RC G sc u k ∧ (𝓡).Inf u, ⟨u, hR, hi⟩, ?_⟩
  rintro k ⟨u, hR, hi⟩
  obtain ⟨u₁, u₂, hr, hm, hi'⟩ := hi.unfold
  obtain ⟨m, k₁, hr₁, hR₁⟩ := proof_reach_of_rsys hE hI hW hN hf hR hr
  obtain ⟨m', k₂, hm', hmem, hR₂⟩ := proof_round_of_move hE hI hW hN hf hR₁ hm
  exact ⟨m * m', k₂, hr₁.tail hmem, by simp [hm'], u₂, hR₂, hi'⟩

theorem proof_rsys_of_infM {u : Finset 𝔸 × X × W × E.Q} {k : Res 𝔸 (X × (W × E.FsQ))}
    (hR : RC G sc u k) (hi : Seg.Obs.InfM (Seg.body 𝓕) k) : (𝓡).Inf u := by
  refine ⟨fun u => ∃ u' k, (𝓡).Reach u u' ∧ RC G sc u' k ∧ Seg.Obs.InfM (Seg.body 𝓕) k,
    ⟨u, k, Sys.Reach.refl _, hR, hi⟩, ?_⟩
  rintro u ⟨u', k, hr, hR, hi⟩
  obtain ⟨m, k', hr', hm, hi'⟩ := hi.unfold
  obtain ⟨u'', hR'', -, hmk⟩ := proof_rsys_of_reach hE hI hW hN hf hr' u' hR
  obtain ⟨v₁, v₂, a, b, c⟩ := hmk hm
  exact ⟨v₁, v₂, hr.trans a, b, u'', k', c, hR'', hi'⟩

theorem proof_body_inf_of_term {u : Finset 𝔸 × X × W × E.Q} {k : Res 𝔸 (X × (W × E.FsQ))}
    (hR : RC G sc u k) (ht : M.ATerm (fun x => (f x).1) E u) : (Seg.body 𝓕 k).inf := by
  obtain ⟨D, x, h, q⟩ := u
  obtain ⟨C, qf, hq, hk, hrep⟩ := hR
  obtain rfl : qf.1 = q := hq
  obtain rfl : k = Res.mk C (x, (h, qf)) := hk
  have hrep : LRep (E := E) G sc D C x (h, qf) := hrep
  rw [body_inf_iff hE hI hW hN hf hrep, segFam_inf_iff hE hI hW hN (f x) (h, qf) (hrep.known hf)]
  rcases ht with hi | ⟨B, N, y, h', q', e, hi⟩
  · exact hi
  · refine e.runs.infs ?_
    have hd : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
        (fun y : Y => (Tree.ret (Sum.inl y) : Tree S.R (Y ⊕ X))) :=
      fun π _ y => by simp [Tree.smul_ret]
    have := AInfs.bind_left hd (Finset.empty_subset _) hi
    rwa [Tree.ret_bind] at this

theorem proof_ainfs_of_reach {m : Seg.Mark} {k k₁ : Res 𝔸 (X × (W × E.FsQ))}
    (hr : Seg.Obs.Reach (Seg.body 𝓕) m k k₁) :
    (Seg.body 𝓕 k₁).inf → ∀ (D C : Finset 𝔸) (x : X) (p : W × E.FsQ), k = Res.mk C (x, p) →
      LRep (E := E) G sc D C x p →
      M.AInfs E D (Tree.dagger (fun x => (f x).1) x) p.1 p.2.1 := by
  induction hr with
  | refl z =>
    rintro hi D C x p rfl hrep
    rw [body_inf_iff hE hI hW hN hf hrep,
      segFam_inf_iff hE hI hW hN (f x) p (hrep.known hf)] at hi
    have := AInfs.bind_left hf.resume hrep.sub_sc hi
    rwa [← Tree.dagger_fix (fun x => (f x).1) x] at this
  | @head m m' z z₁ z₂ hm _ ih =>
    rintro hi D C x p rfl hrep
    obtain ⟨B₁, N₁, x', h₁, q₁, e₁, rfl, hdis, hrep'⟩ := body_inr_run hE hI hW hN hf hrep hm
    exact (AExits.dagger_next hf hrep.sub_sc e₁.of_marks).infs
      (ih hi _ _ x' (h₁, q₁) rfl hrep')

end Rounds

theorem proof_segFam_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) {f : X → FsTree 𝔸 S (Y ⊕ X)} (hf : FsTree.Adm f) (x : X) (p : W × E.FsQ) :
    M.segFam E G (FsTree.dagger f x) p =
      Seg.ndagger (E.nenv hN).div (fun x p => M.segFam E G (f x) p) x p := by
  have hv := FsTree.dagger_val hf x
  obtain ⟨sc, hf⟩ := hf
  obtain ⟨D, hD⟩ : ∃ D : Finset 𝔸,
      D = segKnown G (FsTree.dagger f x) p ∪ sc ∪ supp x := ⟨_, rfl⟩
  have hDk : segKnown G (FsTree.dagger f x) p ⊆ D := by
    rw [hD]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hrep : LRep (E := E) G sc D ∅ x p :=
    { base := Finset.union_subset (fun a ha => hDk (by simp [segKnown, ha]))
        (by rw [hD]; exact Finset.subset_union_right.trans Finset.subset_union_left)
      res := by rw [hD]; exact Finset.subset_union_right
      part := fun a ha => hDk (by simp [segKnown, ha])
      state := fun a ha => hDk (by simp [segKnown, ha])
      apart := Finset.disjoint_empty_left _ }
  clear hD
  unfold Seg.ndagger
  refine Seg.Obs.ext' (fun m o => ?_) (fun d => ?_) ?_
  · constructor
    · intro ho
      obtain ⟨B, N, y, h', q', e, rfl, -⟩ := segFam_ex_run hE hI hW hN _ p hDk ho
      rw [hv] at e
      have r := AExits.rounds hI hW hf e _ (Tree.dagger_fix _ x) (hrep.aknown_marks hN hf)
        hrep.sub_sc
      obtain ⟨q₀, m', hq₀, hm', hmem⟩ := dagger_ex_of hE hI hW hN hf r ∅ x p.2 rfl rfl hrep
      obtain rfl : q₀ = q' := Subtype.ext hq₀
      obtain rfl : m = m' := hm'.trans (one_mul _)
      rw [Finset.empty_union] at hmem
      exact hmem
    · intro ho
      obtain ⟨a, k₁, b, hr, hex, rfl⟩ := Seg.Obs.mem_dagger_ex.1 ho
      obtain ⟨B, N, y, h', q', e, rfl⟩ := dagger_ex_run hE hI hW hN hf hr hex D ∅ x p rfl hrep
      rw [← hv] at e
      obtain ⟨q₀, hq₀, hmem, -⟩ := segFam_ex_of hE hI hW hN _ p hDk e
      obtain rfl : q₀ = q' := Subtype.ext hq₀
      rw [Finset.empty_union]
      exact hmem
  · rw [segFam_dead_iff hE hI hW hN _ p hDk d]
    constructor
    · rintro ⟨B, N, c', h', q', r, hd⟩
      rw [hv] at r
      have rr := ARuns.rounds hI hW hf r _ (Tree.dagger_fix _ x) (hrep.aknown hN hf) hrep.sub_sc
      obtain ⟨q₀, hq₀, hq₀s, hcov, hdiv⟩ :=
        dagger_dead_of hE hI hW hN hf rr ∅ x p.2 rfl rfl hrep
      obtain rfl : q₀ = q' := Subtype.ext hq₀
      have hB : ∀ z : E.FsQ ⊕ E.FsQ, supp (𝔸 := 𝔸) z = supp q₀ →
          Res.mk (∅ ∪ (B ∪ N)) z = Res.mk N z := fun z hz => by
        rw [Finset.empty_union]
        exact Seg.mk_union_of_disjoint N (disjoint_state hrep.sub_state r.disjoint hq₀s z hz)
      rcases hd with rfl | ⟨hdv, rfl⟩
      · rw [← hB _ (Seg.supp_inl _)]
        exact hcov
      · rw [← hB _ (Seg.supp_inr _)]
        exact hdiv hdv
    · intro hd
      obtain ⟨m, k₁, hr, hd'⟩ := Seg.Obs.mem_dagger_dead.1 hd
      obtain ⟨B, N, t', h', q', r, hBq, hd''⟩ :=
        dagger_dead_run hE hI hW hN hf hr hd' D ∅ x p rfl hrep
      rw [← hv] at r
      have hB : ∀ z : E.FsQ ⊕ E.FsQ, supp (𝔸 := 𝔸) z = supp q' →
          Res.mk (∅ ∪ (B ∪ N)) z = Res.mk N z := fun z hz => by
        rw [Finset.empty_union]
        refine Seg.mk_union_of_disjoint N ?_
        rw [hz]
        exact hBq
      refine ⟨B, N, t', h', q', r, ?_⟩
      rcases hd'' with rfl | ⟨hdv, rfl⟩
      · exact Or.inl (hB _ (Seg.supp_inl _))
      · exact Or.inr ⟨hdv, hB _ (Seg.supp_inr _)⟩
  · rw [segFam_inf_iff hE hI hW hN _ p hDk, hv]
    have hR : RC (E := E) G sc (D, x, p.1, p.2.1) (Res.mk ∅ (x, p)) := ⟨∅, p.2, rfl, rfl, hrep⟩
    constructor
    · intro hi
      rcases AInfs.rounds hI hW hf hi (Finset.union_subset hrep.sub_sc hrep.res) hrep.part
        (hN.mono hrep.sub_G) hrep.supports_state with h1 | ⟨u₁, hr, ht⟩
      · exact Or.inr (proof_infM_of_rsys hE hI hW hN hf hR h1)
      · obtain ⟨m, k₁, hr₁, hR₁⟩ := proof_reach_of_rsys hE hI hW hN hf hR hr
        exact Or.inl ⟨m, k₁, hr₁, proof_body_inf_of_term hE hI hW hN hf hR₁ ht⟩
    · rintro (⟨m, k₁, hr, hi⟩ | hi)
      · exact proof_ainfs_of_reach hE hI hW hN hf hr hi D ∅ x p rfl hrep
      · exact rsys_inf hf (proof_rsys_of_infM hE hI hW hN hf hR hi) hrep.sub_sc

end Machine

end SSA
