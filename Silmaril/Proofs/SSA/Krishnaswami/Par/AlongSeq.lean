module

public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/AlongSeq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

section Compose

variable {E : Env 𝔸 W} {sd : Finset 𝔸} {d : X → Tree S.R Y}

theorem AExits.proof_bind (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R X}
    {h h₁ : W} {q q₁ : E.Q} {B₁ N₁ : Finset 𝔸} {x : X}
    (e₁ : M.AExits E D c h q B₁ N₁ x h₁ q₁) :
    ∀ {B₂ N₂ : Finset 𝔸} {y : Y} {h₂ : W} {q₂ : E.Q}, sd ⊆ D →
      M.AExits E (D ∪ B₁ ∪ N₁) (d x) h₁ q₁ B₂ N₂ y h₂ q₂ →
      M.AExits E D (Tree.bind c d) h q (B₁ ∪ B₂) (N₁ ∪ N₂) y h₂ q₂ := by
  induction e₁ with
  | ret D x h q =>
    intro B₂ N₂ y h₂ q₂ _ e₂
    rwa [Tree.ret_bind, Finset.empty_union, Finset.empty_union, ← Finset.union_empty D,
      ← Finset.union_empty (D ∪ ∅)]
  | @step D c c' h h' w w' h'' q q'' B B' N x hj hs hj' hdis _ ih =>
    intro B₂ N₂ y h₂ q₂ hsd e₂
    rw [Finset.union_assoc]
    refine AExits.step hj (hs.bind hd (hdis.mono_right hsd)) hj' hdis
      (ih (hsd.trans Finset.subset_union_left) ?_)
    rwa [← Finset.union_assoc D] at e₂
  | @move D c h w h'' q q' q'' B N N' x acc hm hj hdis hdh _ ih =>
    intro B₂ N₂ y h₂ q₂ hsd e₂
    rw [Finset.union_assoc]
    refine AExits.move hm hj hdis hdh (ih (hsd.trans Finset.subset_union_left) ?_)
    have e : D ∪ N ∪ B ∪ N' = D ∪ B ∪ (N ∪ N') := by grind
    rwa [e]

theorem ARuns.proof_bind_left (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c c' : Tree S.R X}
    {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') :
    sd ⊆ D → M.ARuns E D (Tree.bind c d) h q B N (Tree.bind c' d) h' q' := by
  induction r with
  | refl D c h q => exact fun _ => ARuns.refl D _ h q
  | step hj hs hj' hdis _ ih =>
    intro hsd
    exact ARuns.step hj (hs.bind hd (hdis.mono_right hsd)) hj' hdis
      (ih (hsd.trans Finset.subset_union_left))
  | move hm hj hdis hdh _ ih =>
    intro hsd
    exact ARuns.move hm hj hdis hdh (ih (hsd.trans Finset.subset_union_left))

theorem AExits.proof_bind_ret (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R X}
    {h h₁ : W} {q q₁ : E.Q} {B₁ N₁ : Finset 𝔸} {x : X}
    (e₁ : M.AExits E D c h q B₁ N₁ x h₁ q₁) (hsd : sd ⊆ D) :
    M.ARuns E D (Tree.bind c d) h q B₁ N₁ (d x) h₁ q₁ := by
  have r₁ := e₁.runs.proof_bind_left hd hsd
  rwa [Tree.ret_bind] at r₁

theorem AExits.proof_bind_runs (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R X}
    {h h₁ h' : W} {q q₁ q' : E.Q} {B₁ N₁ B₂ N₂ : Finset 𝔸} {x : X} {t' : Tree S.R Y}
    (e₁ : M.AExits E D c h q B₁ N₁ x h₁ q₁) (hsd : sd ⊆ D)
    (r₂ : M.ARuns E (D ∪ B₁ ∪ N₁) (d x) h₁ q₁ B₂ N₂ t' h' q') :
    M.ARuns E D (Tree.bind c d) h q (B₁ ∪ B₂) (N₁ ∪ N₂) t' h' q' :=
  (e₁.proof_bind_ret hd hsd).trans r₂

theorem ADiv.proof_bind_left (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R X}
    {h : W} {q : E.Q} (hsd : sd ⊆ D) (hdiv : M.ADiv E D c h q) :
    M.ADiv E D (Tree.bind c d) h q := by
  refine ADiv.coind (fun D t h q => ∃ c, t = Tree.bind c d ∧ sd ⊆ D ∧ M.ADiv E D c h q)
    ⟨c, rfl, hsd, hdiv⟩ ?_
  rintro D _ h q ⟨c, rfl, hsd, hdiv⟩
  rcases hdiv.unfold with rfl | ⟨w, B, c', w', h', hj, hs, hj', hdis, hd'⟩
  · exact Or.inl (Tree.bot_bind d)
  · exact Or.inr ⟨w, B, _, w', h', hj, hs.bind hd (hdis.mono_right hsd), hj', hdis,
      c', rfl, hsd.trans Finset.subset_union_left, hd'⟩

theorem AInfs.proof_bind_left (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R X}
    {h : W} {q : E.Q} (hsd : sd ⊆ D) (hi : M.AInfs E D c h q) :
    M.AInfs E D (Tree.bind c d) h q := by
  refine AInfs.coind (fun D t h q => ∃ c, t = Tree.bind c d ∧ sd ⊆ D ∧ M.AInfs E D c h q)
    ⟨c, rfl, hsd, hi⟩ ?_
  rintro D _ h q ⟨c, rfl, hsd, hi⟩
  obtain ⟨B, N, c₁, h₁, q₁, N₀, q₂, w, r, hmv, hj, hd', hdh, hi'⟩ := hi.unfold
  exact ⟨B, N, _, h₁, q₁, N₀, q₂, w, r.proof_bind_left hd hsd, hmv, hj, hd', hdh, c₁, rfl,
    hsd.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans
      Finset.subset_union_left)), hi'⟩

theorem proof_asys_bind (hd : FunSupports (↑sd : Set 𝔸) d) :
    Sys.Sim (M.asys E) (M.asys E) (fun (s : Finset 𝔸 × Tree S.R X × W × E.Q)
      (s' : Finset 𝔸 × Tree S.R Y × W × E.Q) =>
      sd ⊆ s.1 ∧ s' = (s.1, Tree.bind s.2.1 d, s.2.2.1, s.2.2.2)) where
  step := by
    rintro s _ s₁ ⟨hsd, rfl⟩ hs
    obtain ⟨w, B, w', hj, hst, hj', hdis, hD, hq⟩ := asys_step_iff.1 hs
    exact ⟨(s₁.1, Tree.bind s₁.2.1 d, s₁.2.2.1, s₁.2.2.2),
      (asys_step_iff (M := M)).2 ⟨w, B, w', hj, hst.bind hd (hdis.mono_right hsd), hj', hdis, hD,
        hq⟩,
      by rw [hD]; exact hsd.trans Finset.subset_union_left, rfl⟩
  move := by
    rintro s _ b s₁ ⟨hsd, rfl⟩ hm
    obtain ⟨N, w, hmv, hj, hdis, hdh, hD, hc, hh⟩ := asys_move_iff.1 hm
    exact ⟨b, (s₁.1, Tree.bind s₁.2.1 d, s₁.2.2.1, s₁.2.2.2),
      (asys_move_iff (M := M)).2 ⟨N, w, hmv, hj, hdis, hdh, hD, by rw [hc], hh⟩, id,
      by rw [hD]; exact hsd.trans Finset.subset_union_left, rfl⟩
  bot := by
    rintro s _ ⟨-, rfl⟩ (hb : s.2.1 = ⊥)
    show Tree.bind s.2.1 d = ⊥
    rw [hb, Tree.bot_bind]

end Compose

section Decompose

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {d : X → Tree S.R Y}

theorem AExits.proof_of_bind (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    {t : Tree S.R Y} {h h₂ : W} {q q₂ : E.Q} {B N : Finset 𝔸} {y : Y}
    (e : M.AExits E D t h q B N y h₂ q₂) :
    ∀ {c : Tree S.R X}, t = Tree.bind c d → AKnown E D c h q →
      ∃ B₁ N₁ x h₁ q₁ B₂ N₂, M.AExits E D c h q B₁ N₁ x h₁ q₁ ∧
        M.AExits E (D ∪ B₁ ∪ N₁) (d x) h₁ q₁ B₂ N₂ y h₂ q₂ ∧ B = B₁ ∪ B₂ ∧ N = N₁ ∪ N₂ := by
  induction e with
  | ret D y h q =>
    intro c ht k
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at ht
      exact (Tree.bot_ne_ret y ht.symm).elim
    · rw [Tree.ret_bind] at ht
      refine ⟨∅, ∅, x, h, q, ∅, ∅, AExits.ret D x h q, ?_, by simp, by simp⟩
      rw [← ht, Finset.union_empty, Finset.union_empty]
      exact AExits.ret D y h q
    · rw [Tree.bind_node] at ht
      exact (Tree.ret_ne_node y a _ ht).elim
  | @step D t t' h h' w w' h'' q q'' B B' N y hj hs hj' hdis e ih =>
    intro c ht k
    subst ht
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at hs
      exact (M.not_step_bot hs).elim
    · rw [Tree.ret_bind] at hs
      refine ⟨∅, ∅, x, h, q, B ∪ B', N, AExits.ret D x h q, ?_, by simp, by simp⟩
      rw [Finset.union_empty, Finset.union_empty]
      exact AExits.step hj hs hj' hdis e
    · obtain ⟨b, rfl, hs'⟩ := hs.of_bind_node k.tree hdis
      obtain ⟨B₁, N₁, x, h₁, q₁, B₂, N₂, e₁, e₂, rfl, rfl⟩ := ih rfl (k.step hI hW hj hs' hj')
      refine ⟨B ∪ B₁, N₁, x, h₁, q₁, B₂, N₂, AExits.step hj hs' hj' hdis e₁, ?_,
        (Finset.union_assoc _ _ _).symm, rfl⟩
      rwa [← Finset.union_assoc D]
  | @move D t h w h'' q q' q'' B N N' y acc hm hj hdis hdh e ih =>
    intro c ht k
    obtain ⟨B₁, N₁, x, h₁, q₁, B₂, N₂, e₁, e₂, rfl, rfl⟩ := ih ht (k.move hm)
    refine ⟨B₁, N ∪ N₁, x, h₁, q₁, B₂, N₂, AExits.move hm hj hdis hdh e₁, ?_, rfl,
      (Finset.union_assoc _ _ _).symm⟩
    have e : D ∪ B₁ ∪ (N ∪ N₁) = D ∪ N ∪ B₁ ∪ N₁ := by grind
    rwa [e]

theorem ARuns.proof_of_bind (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    {t t' : Tree S.R Y} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸}
    (r : M.ARuns E D t h q B N t' h' q') :
    ∀ {c : Tree S.R X}, t = Tree.bind c d → AKnown E D c h q →
      (∃ c', M.ARuns E D c h q B N c' h' q' ∧ t' = Tree.bind c' d) ∨
      ∃ B₁ N₁ x h₁ q₁ B₂ N₂, M.AExits E D c h q B₁ N₁ x h₁ q₁ ∧
        M.ARuns E (D ∪ B₁ ∪ N₁) (d x) h₁ q₁ B₂ N₂ t' h' q' ∧ B = B₁ ∪ B₂ ∧ N = N₁ ∪ N₂ := by
  induction r with
  | refl D t h q =>
    intro c ht _
    exact Or.inl ⟨c, ARuns.refl D c h q, ht⟩
  | @step D t t₁ t' h h₁ w w' h' q q' B B' N hj hs hj' hdis r ih =>
    intro c ht k
    subst ht
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at hs
      exact (M.not_step_bot hs).elim
    · rw [Tree.ret_bind] at hs
      refine Or.inr ⟨∅, ∅, x, h, q, B ∪ B', N, AExits.ret D x h q, ?_, by simp, by simp⟩
      rw [Finset.union_empty, Finset.union_empty]
      exact ARuns.step hj hs hj' hdis r
    · obtain ⟨b, rfl, hs'⟩ := hs.of_bind_node k.tree hdis
      rcases ih rfl (k.step hI hW hj hs' hj') with
        ⟨c', r₁, rfl⟩ | ⟨B₁, N₁, x, h₂, q₁, B₂, N₂, e₁, r₂, rfl, rfl⟩
      · exact Or.inl ⟨c', ARuns.step hj hs' hj' hdis r₁, rfl⟩
      · refine Or.inr ⟨B ∪ B₁, N₁, x, h₂, q₁, B₂, N₂, AExits.step hj hs' hj' hdis e₁, ?_,
          (Finset.union_assoc _ _ _).symm, rfl⟩
        rwa [← Finset.union_assoc D]
  | @move D t t' h w h' q q₀ q' B N N' acc hm hj hdis hdh r ih =>
    intro c ht k
    rcases ih ht (k.move hm) with
      ⟨c', r₁, rfl⟩ | ⟨B₁, N₁, x, h₂, q₁, B₂, N₂, e₁, r₂, rfl, rfl⟩
    · exact Or.inl ⟨c', ARuns.move hm hj hdis hdh r₁, rfl⟩
    · refine Or.inr ⟨B₁, N ∪ N₁, x, h₂, q₁, B₂, N₂, AExits.move hm hj hdis hdh e₁, ?_, rfl,
        (Finset.union_assoc _ _ _).symm⟩
      have e : D ∪ B₁ ∪ (N ∪ N₁) = D ∪ N ∪ B₁ ∪ N₁ := by grind
      rwa [e]

theorem ADiv.proof_of_bind (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    {c : Tree S.R X} {h : W} {q : E.Q} (k : AKnown E D c h q)
    (hdiv : M.ADiv E D (Tree.bind c d) h q) :
    M.ADiv E D c h q ∨ ∃ B₁ x h₁, M.AExits E.still D c h q B₁ ∅ x h₁ q ∧
      M.ADiv E (D ∪ B₁) (d x) h₁ q := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnd, hne⟩ := hcon
  apply hnd
  refine ADiv.coind (fun D c h q => AKnown E D c h q ∧ M.ADiv E D (Tree.bind c d) h q ∧
    ¬ ∃ B₁ x h₁, M.AExits E.still D c h q B₁ ∅ x h₁ q ∧ M.ADiv E (D ∪ B₁) (d x) h₁ q)
    ⟨k, hdiv, hne⟩ ?_
  rintro D c h q ⟨k, hdiv, hne⟩
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact Or.inl rfl
  · refine (hne ⟨∅, x, h, AExits.ret (E := E.still) D x h q, ?_⟩).elim
    rwa [Finset.union_empty, ← Tree.ret_bind x d]
  · rcases hdiv.unfold with h0 | ⟨w, B, e', w', h', hj, hs, hj', hdis, hd'⟩
    · rw [Tree.bind_node] at h0
      exact (Tree.bot_ne_node a _ h0.symm).elim
    · obtain ⟨b, rfl, hs'⟩ := hs.of_bind_node k.tree hdis
      refine Or.inr ⟨w, B, κ b, w', h', hj, hs', hj', hdis, k.step hI hW hj hs' hj', hd', ?_⟩
      rintro ⟨B₁, x, h₁, e₁, hd₁⟩
      refine hne ⟨B ∪ B₁, x, h₁, AExits.step (E := E.still) hj hs' hj' hdis e₁, ?_⟩
      rwa [← Finset.union_assoc D]

theorem AInfs.proof_of_bind (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    {c : Tree S.R X} {h : W} {q : E.Q} (k : AKnown E D c h q)
    (hi : M.AInfs E D (Tree.bind c d) h q) :
    M.AInfs E D c h q ∨ ∃ B₁ N₁ x h₁ q₁, M.AExits E D c h q B₁ N₁ x h₁ q₁ ∧
      M.AInfs E (D ∪ B₁ ∪ N₁) (d x) h₁ q₁ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hnd, hne⟩ := hcon
  apply hnd
  refine AInfs.coind (fun D c h q => AKnown E D c h q ∧ M.AInfs E D (Tree.bind c d) h q ∧
    ¬ ∃ B₁ N₁ x h₁ q₁, M.AExits E D c h q B₁ N₁ x h₁ q₁ ∧ M.AInfs E (D ∪ B₁ ∪ N₁) (d x) h₁ q₁)
    ⟨k, hi, hne⟩ ?_
  rintro D c h q ⟨k, hi, hne⟩
  obtain ⟨B, N, t₁, h₁, q₁, N₀, q₂, w, r, hmv, hj, hd, hdh, hi'⟩ := hi.unfold
  rcases r.proof_of_bind hI hW rfl k with
    ⟨c₁, r₁, rfl⟩ | ⟨B₁, N₁, x, h₂, q₃, B₂, N₂, e₁, r₂, rfl, rfl⟩
  · refine ⟨B, N, c₁, h₁, q₁, N₀, q₂, w, r₁, hmv, hj, hd, hdh, (r₁.known hI hW k).move hmv, hi',
      ?_⟩
    rintro ⟨B₁, N₁, x, h₂, q₃, e₁, hi₁⟩
    refine hne ⟨B ∪ B₁, N ∪ (N₀ ∪ N₁), x, h₂, q₃,
      (r₁.trans (AExits.move hmv hj hd hdh e₁).runs).exits rfl, ?_⟩
    have e : D ∪ (B ∪ B₁) ∪ (N ∪ (N₀ ∪ N₁)) = D ∪ B ∪ N ∪ N₀ ∪ B₁ ∪ N₁ := by grind
    rw [e]
    exact hi₁
  · refine (hne ⟨B₁, N₁, x, h₂, q₃, e₁, r₂.infs ?_⟩).elim
    have e : D ∪ B₁ ∪ N₁ ∪ B₂ ∪ N₂ = D ∪ (B₁ ∪ B₂) ∪ (N₁ ∪ N₂) := by grind
    rw [e]
    exact AInfs.move hmv hj hd hdh hi'

end Decompose

section Replace

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {sk : Finset 𝔸} {k : X → Tree S.R Y}

theorem AExits.proof_known_next (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hk : FunSupports (↑sk : Set 𝔸) k) {D : Finset 𝔸} {c : Tree S.R X} {h h₁ : W} {q q₁ : E.Q}
    {B N : Finset 𝔸} {x : X} (kn : AKnown E D c h q) (hsk : sk ⊆ D)
    (e : M.AExits E D c h q B N x h₁ q₁) :
    AKnown E (D ∪ N ∪ supp (𝔸 := 𝔸) (x, h₁)) (k x) h₁ q₁ ∧
      supp (𝔸 := 𝔸) (x, h₁) ⊆ D ∪ B ∪ N := by
  have k₁ := e.known hI hW kn
  have hsub : supp (𝔸 := 𝔸) (x, h₁) ⊆ D ∪ B ∪ N := by
    rw [supp_prod]
    exact Finset.union_subset k₁.supp_ret k₁.part
  refine ⟨⟨kn.env.mono (Finset.subset_union_left.trans Finset.subset_union_left), ?_, ?_, ?_⟩,
    hsub⟩
  · refine (hk.apply x).mono (Finset.coe_subset.2 ?_)
    rw [supp_prod]
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (Or.inl (hsk ha))
    · exact Or.inr (Or.inl ha)
  · rw [supp_prod]
    exact Finset.subset_union_right.trans Finset.subset_union_right
  · exact (e.state_supports kn.env kn.state).mono (Finset.coe_subset.2 Finset.subset_union_left)

theorem AExitsTo.proof_bind_of (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hk : FunSupports (↑sk : Set 𝔸) k) {D : Finset 𝔸} {c : Tree S.R X} {h h₁ h₂ : W}
    {q q₁ q₂ : E.Q} {B₁ N₁ B₂ N₂ : Finset 𝔸} {x : X} {y : Y} (kn : AKnown E D c h q)
    (hsk : sk ⊆ D) (hB₁ : Disjoint B₁ (D ∪ N₁))
    (ho : M.AExitsTo E D c h q N₁ q₁ (Res.mk B₁ (x, h₁)))
    (e₂ : M.AExits E (D ∪ B₁ ∪ N₁) (k x) h₁ q₁ B₂ N₂ y h₂ q₂) :
    M.AExitsTo E D (Tree.bind c k) h q (N₁ ∪ N₂) q₂ (Res.mk (B₁ ∪ B₂) (y, h₂)) := by
  obtain ⟨B', e₁, hrel, hgar⟩ := ho.exact hE kn hB₁ (B₂ ∪ N₂)
  have hd₂ := e₂.disjoint
  have hn₂ := e₂.names_disjoint
  have hd₁ := e₁.disjoint
  have hch : Disjoint (B₂ ∪ N₂) (D ∪ B' ∪ N₁) := by
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_sdiff] at *
    grind
  have e₂' := e₂.change hch
  refine ⟨B' ∪ B₂, y, h₂, e₁.proof_bind hk hsk e₂', Res.mk_congr fun a ha => ?_⟩
  obtain ⟨kx, -⟩ := e₁.proof_known_next hI hW hk kn hsk
  have k₂ := e₂.known hI hW kx
  have ha' : a ∈ D ∪ N₁ ∪ supp (𝔸 := 𝔸) (x, h₁) ∪ B₂ ∪ N₂ := by
    rw [supp_prod] at ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact k₂.supp_ret ha
    · exact k₂.part ha
  simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_sdiff] at *
  grind

theorem AExitsTo.proof_bind_runs_of (hE : M.Equivariant)
    (hk : FunSupports (↑sk : Set 𝔸) k) {D : Finset 𝔸} {c : Tree S.R X} {h h₁ h₂ : W}
    {q q₁ q₂ : E.Q} {B₁ N₁ B₂ N₂ : Finset 𝔸} {x : X} {t' : Tree S.R Y} (kn : AKnown E D c h q)
    (hsk : sk ⊆ D) (hB₁ : Disjoint B₁ (D ∪ N₁))
    (ho : M.AExitsTo E D c h q N₁ q₁ (Res.mk B₁ (x, h₁)))
    (r₂ : M.ARuns E (D ∪ B₁ ∪ N₁) (k x) h₁ q₁ B₂ N₂ t' h₂ q₂) :
    ∃ B', M.AExits E D c h q B' N₁ x h₁ q₁ ∧
      (∀ a ∈ supp (𝔸 := 𝔸) (x, h₁), (a ∈ B' ↔ a ∈ B₁)) ∧
      M.ARuns E (D ∪ B' ∪ N₁) (k x) h₁ q₁ B₂ N₂ t' h₂ q₂ ∧
      M.ARuns E D (Tree.bind c k) h q (B' ∪ B₂) (N₁ ∪ N₂) t' h₂ q₂ := by
  obtain ⟨B', e₁, hrel, hgar⟩ := ho.exact hE kn hB₁ (B₂ ∪ N₂)
  have hd₂ := r₂.disjoint
  have hn₂ := r₂.names_disjoint
  have hd₁ := e₁.disjoint
  have hch : Disjoint (B₂ ∪ N₂) (D ∪ B' ∪ N₁) := by
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_sdiff] at *
    grind
  have r₂' := r₂.change hch
  exact ⟨B', e₁, hrel, r₂', e₁.proof_bind_runs hk hsk r₂'⟩

theorem AExitsTo.proof_bind_covers (hE : M.Equivariant)
    (hk : FunSupports (↑sk : Set 𝔸) k) {D : Finset 𝔸} {c : Tree S.R X} {h h₁ : W}
    {q q₁ q' : E.Q} {B₁ N₁ : Finset 𝔸} {x : X} (kn : AKnown E D c h q) (hsk : sk ⊆ D)
    (hB₁ : Disjoint B₁ (D ∪ N₁)) (ho : M.AExitsTo E D c h q N₁ q₁ (Res.mk B₁ (x, h₁)))
    (hc : M.ACovers E (D ∪ B₁ ∪ N₁) (k x) h₁ q₁ q') : M.ACovers E D (Tree.bind c k) h q q' := by
  obtain ⟨B₂, N₂, t', h₂, r₂⟩ := aCovers_iff.1 hc
  obtain ⟨B', -, -, -, r⟩ := ho.proof_bind_runs_of hE hk kn hsk hB₁ r₂
  exact r.covers

theorem AExits.proof_known_rep (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hk : FunSupports (↑sk : Set 𝔸) k) {D : Finset 𝔸} {c : Tree S.R X} {h h₁ : W} {q q₁ : E.Q}
    {B₁ B' N₁ : Finset 𝔸} {x : X} (kn : AKnown E D c h q) (hsk : sk ⊆ D)
    (e₁ : M.AExits E D c h q B' N₁ x h₁ q₁)
    (hrel : ∀ a ∈ supp (𝔸 := 𝔸) (x, h₁), (a ∈ B' ↔ a ∈ B₁)) :
    AKnown E (D ∪ N₁ ∪ supp (𝔸 := 𝔸) (x, h₁)) (k x) h₁ q₁ ∧
      D ∪ N₁ ∪ supp (𝔸 := 𝔸) (x, h₁) ⊆ D ∪ B₁ ∪ N₁ ∧
      D ∪ N₁ ∪ supp (𝔸 := 𝔸) (x, h₁) ⊆ D ∪ B' ∪ N₁ := by
  obtain ⟨kx, hsub⟩ := e₁.proof_known_next hI hW hk kn hsk
  refine ⟨kx, ?_, ?_⟩
  · intro a ha
    have := @hsub a
    have := hrel a
    simp only [Finset.mem_union] at *
    grind
  · intro a ha
    have := @hsub a
    simp only [Finset.mem_union] at *
    grind

theorem AExitsTo.proof_bind_divAt (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hk : FunSupports (↑sk : Set 𝔸) k) {D : Finset 𝔸} {c : Tree S.R X} {h h₁ : W}
    {q q₁ q' : E.Q} {B₁ N₁ : Finset 𝔸} {x : X} (kn : AKnown E D c h q) (hsk : sk ⊆ D)
    (hB₁ : Disjoint B₁ (D ∪ N₁)) (ho : M.AExitsTo E D c h q N₁ q₁ (Res.mk B₁ (x, h₁)))
    (hd : M.ADivAt E (D ∪ B₁ ∪ N₁) (k x) h₁ q₁ q') : M.ADivAt E D (Tree.bind c k) h q q' := by
  obtain ⟨B₂, N₂, t', h₂, r₂, hd₂⟩ := aDivAt_iff.1 hd
  obtain ⟨B', e₁, hrel, r₂', r⟩ := ho.proof_bind_runs_of hE hk kn hsk hB₁ r₂
  obtain ⟨kx, hs₁, hs₂⟩ := e₁.proof_known_rep hI hW hk kn hsk hrel
  refine r.divAt (ADiv.change hE hI hW (r₂.known hI hW kx) ?_ ?_ hd₂)
  · exact Finset.union_subset_union_left (Finset.union_subset_union_left hs₁)
  · refine (Finset.union_subset_union_left (Finset.union_subset_union_left hs₂)).trans ?_
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    tauto

theorem AExitsTo.proof_bind_infs (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hk : FunSupports (↑sk : Set 𝔸) k) {D : Finset 𝔸} {c : Tree S.R X} {h h₁ : W}
    {q q₁ : E.Q} {B₁ N₁ : Finset 𝔸} {x : X} (kn : AKnown E D c h q) (hsk : sk ⊆ D)
    (hB₁ : Disjoint B₁ (D ∪ N₁)) (ho : M.AExitsTo E D c h q N₁ q₁ (Res.mk B₁ (x, h₁)))
    (hi : M.AInfs E (D ∪ B₁ ∪ N₁) (k x) h₁ q₁) : M.AInfs E D (Tree.bind c k) h q := by
  obtain ⟨B', e₁, hrel, -⟩ := ho.exact hE kn hB₁ ∅
  obtain ⟨kx, hs₁, hs₂⟩ := e₁.proof_known_rep hI hW hk kn hsk hrel
  exact (e₁.proof_bind_ret hk hsk).infs (AInfs.change hE hI hW kx hs₁ hs₂ hi)

end Replace

section Bind

variable {s : Finset 𝔸} {c c' : Tree S.R X} {d d' : X → Tree S.R Y} {h : W}

theorem AgreeNom.proof_bind_aux (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hd' : FunSupports (↑s : Set 𝔸) d') (hcc : M.AgreeNom s c c' h)
    (hdd : ∀ x h', M.AExit s c h x h' → M.AgreeNom (s ∪ supp x ∪ supp h') (d x) (d' x) h')
    (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (hsD : s ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) :
    (∀ (N : Finset 𝔸) (q'' : E.Q) (o : Res 𝔸 (Y × W)),
      M.AExitsTo E D (Tree.bind c d) h q N q'' o → M.AExitsTo E D (Tree.bind c' d') h q N q'' o) ∧
    (∀ q' : E.Q, M.ACovers E D (Tree.bind c d) h q q' →
      M.ACovers E D (Tree.bind c' d') h q q') ∧
    (∀ q' : E.Q, M.ADivAt E D (Tree.bind c d) h q q' →
      M.ADivAt E D (Tree.bind c' d') h q q') ∧
    (M.AInfs E D (Tree.bind c d) h q → M.AInfs E D (Tree.bind c' d') h q) := by
  have kn : AKnown E D c h q := ⟨hN, hc.mono (Finset.coe_subset.2 hsD), hh.trans hsD, hq⟩
  have kn' : AKnown E D c' h q := ⟨hN, hc'.mono (Finset.coe_subset.2 hsD), hh.trans hsD, hq⟩
  -- what an exit of `c` gives
  have key : ∀ {B₁ N₁ : Finset 𝔸} {x : X} {h₁ : W} {q₁ : E.Q},
      M.AExits E D c h q B₁ N₁ x h₁ q₁ →
      M.AExitsTo E D c' h q N₁ q₁ (Res.mk B₁ (x, h₁)) ∧
      M.AgreeNom (s ∪ supp x ∪ supp h₁) (d x) (d' x) h₁ ∧
      s ∪ supp x ∪ supp h₁ ⊆ D ∪ B₁ ∪ N₁ ∧ E.Named (D ∪ B₁ ∪ N₁) ∧
      Supports (↑(D ∪ B₁ ∪ N₁) : Set 𝔸) q₁ ∧ E.Fits h₁ q₁ := by
    intro B₁ N₁ x h₁ q₁ e₁
    have k₁ := e₁.known hI hW kn
    have hs₁ : s ∪ supp x ∪ supp h₁ ⊆ D ∪ B₁ ∪ N₁ :=
      Finset.union_subset (Finset.union_subset
        (hsD.trans (Finset.subset_union_left.trans Finset.subset_union_left)) k₁.supp_ret) k₁.part
    exact ⟨(hcc.exits E D q hsD hN hq hf N₁ q₁ _).1 ⟨B₁, x, h₁, e₁, rfl⟩,
      hdd x h₁ ⟨E, inferInstance, D, q, B₁, N₁, q₁, hsD, hN, hq, hf, e₁⟩, hs₁, k₁.env, k₁.state,
      e₁.fits hf⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro N q'' o ⟨B, y, h₂, e, rfl⟩
    obtain ⟨B₁, N₁, x, h₁, q₁, B₂, N₂, e₁, e₂, rfl, rfl⟩ := e.proof_of_bind hI hW rfl kn
    obtain ⟨ho', hag, hs₁, hN₁, hq₁, hf₁⟩ := key e₁
    obtain ⟨B₂', y', h₂', e₂', heq⟩ :=
      (hag.exits E _ q₁ hs₁ hN₁ hq₁ hf₁ N₂ q'' _).1 ⟨B₂, y, h₂, e₂, rfl⟩
    have := AExitsTo.proof_bind_of hE hI hW hd' kn' hsD e₁.disjoint ho' e₂'
    rwa [show Res.mk (B₁ ∪ B₂) (y, h₂) = Res.mk (B₁ ∪ B₂') (y', h₂') by
      rw [← Res.nu_mk, heq, Res.nu_mk]]
  · intro q' hcv
    obtain ⟨B, N, t', h', r⟩ := aCovers_iff.1 hcv
    rcases r.proof_of_bind hI hW rfl kn with
      ⟨c₁, r₁, rfl⟩ | ⟨B₁, N₁, x, h₁, q₁, B₂, N₂, e₁, r₂, rfl, rfl⟩
    · obtain ⟨B', N', c₁', h₁', r'⟩ :=
        aCovers_iff.1 ((hcc.covers E D q hsD hN hq hf q').1 r₁.covers)
      exact (r'.proof_bind_left hd' hsD).covers
    · obtain ⟨ho', hag, hs₁, hN₁, hq₁, hf₁⟩ := key e₁
      exact AExitsTo.proof_bind_covers hE hd' kn' hsD e₁.disjoint ho'
        ((hag.covers E _ q₁ hs₁ hN₁ hq₁ hf₁ q').1 r₂.covers)
  · intro q' hdv
    obtain ⟨B, N, t', h', r, hdiv⟩ := aDivAt_iff.1 hdv
    rcases r.proof_of_bind hI hW rfl kn with
      ⟨c₁, r₁, rfl⟩ | ⟨B₁, N₁, x, h₁, q₁, B₂, N₂, e₁, r₂, rfl, rfl⟩
    · rcases ADiv.proof_of_bind hI hW (r₁.known hI hW kn) hdiv with h1 | ⟨B₁, x, h₁, e₁, hd₁⟩
      · obtain ⟨B', N', c₁', h₁', r', hd''⟩ :=
          aDivAt_iff.1 ((hcc.divAt E D q hsD hN hq hf q').1 (r₁.divAt h1))
        exact (r'.proof_bind_left hd' hsD).divAt (ADiv.proof_bind_left hd'
          (hsD.trans (Finset.subset_union_left.trans Finset.subset_union_left)) hd'')
      · have e := (r₁.trans e₁.of_still.runs).exits rfl
        rw [Finset.union_empty] at e
        obtain ⟨ho', hag, hs₁, hN₁, hq₁, hf₁⟩ := key e
        have e' : D ∪ (B ∪ B₁) ∪ N = D ∪ B ∪ N ∪ B₁ := by grind
        exact AExitsTo.proof_bind_divAt hE hI hW hd' kn' hsD e.disjoint ho'
          ((hag.divAt E _ q' hs₁ hN₁ hq₁ hf₁ q').1 (ADiv.divAt (by rw [e']; exact hd₁)))
    · obtain ⟨ho', hag, hs₁, hN₁, hq₁, hf₁⟩ := key e₁
      have e' : D ∪ B₁ ∪ N₁ ∪ B₂ ∪ N₂ = D ∪ (B₁ ∪ B₂) ∪ (N₁ ∪ N₂) := by grind
      exact AExitsTo.proof_bind_divAt hE hI hW hd' kn' hsD e₁.disjoint ho'
        ((hag.divAt E _ q₁ hs₁ hN₁ hq₁ hf₁ q').1 (r₂.divAt (by rw [e']; exact hdiv)))
  · intro hi
    rcases AInfs.proof_of_bind hI hW kn hi with h1 | ⟨B₁, N₁, x, h₁, q₁, e₁, hi₁⟩
    · exact AInfs.proof_bind_left hd' hsD ((hcc.infs E D q hsD hN hq hf).1 h1)
    · obtain ⟨ho', hag, hs₁, hN₁, hq₁, hf₁⟩ := key e₁
      exact AExitsTo.proof_bind_infs hE hI hW hd' kn' hsD e₁.disjoint ho'
        ((hag.infs E _ q₁ hs₁ hN₁ hq₁ hf₁).1 hi₁)

theorem AgreeNom.proof_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hd : FunSupports (↑s : Set 𝔸) d) (hd' : FunSupports (↑s : Set 𝔸) d')
    (hcc : M.AgreeNom s c c' h)
    (hdd : ∀ x h', M.AExit s c h x h' → M.AgreeNom (s ∪ supp x ∪ supp h') (d x) (d' x) h') :
    M.AgreeNom s (Tree.bind c d) (Tree.bind c' d') h := by
  have hdd' : ∀ x h', M.AExit s c' h x h' →
      M.AgreeNom (s ∪ supp x ∪ supp h') (d' x) (d x) h' :=
    fun x h' hx => (hdd x h' (hx.congr hE hc hh hcc.symm)).symm
  have h1 := fun (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] D q hsD hN hq hf =>
    AgreeNom.proof_bind_aux hE hI hW hc hc' hh hd' hcc hdd E D q hsD hN hq hf
  have h2 := fun (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] D q hsD hN hq hf =>
    AgreeNom.proof_bind_aux hE hI hW hc' hc hh hd hcc.symm hdd' E D q hsD hN hq hf
  exact ⟨fun E _ D q hsD hN hq hf N q'' o =>
      ⟨(h1 E D q hsD hN hq hf).1 N q'' o, (h2 E D q hsD hN hq hf).1 N q'' o⟩,
    fun E _ D q hsD hN hq hf q' =>
      ⟨(h1 E D q hsD hN hq hf).2.1 q', (h2 E D q hsD hN hq hf).2.1 q'⟩,
    fun E _ D q hsD hN hq hf q' =>
      ⟨(h1 E D q hsD hN hq hf).2.2.1 q', (h2 E D q hsD hN hq hf).2.2.1 q'⟩,
    fun E _ D q hsD hN hq hf =>
      ⟨(h1 E D q hsD hN hq hf).2.2.2, (h2 E D q hsD hN hq hf).2.2.2⟩⟩

end Bind

end Machine

end SSA
