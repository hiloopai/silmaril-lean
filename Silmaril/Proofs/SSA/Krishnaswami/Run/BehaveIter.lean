module

public import Silmaril.SSA.Krishnaswami.Run.BehaveSeq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/BehaveIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

section Supp

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X Y : Type*} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem proof_supp_inl (y : Y) : supp (𝔸 := 𝔸) (Sum.inl y : Y ⊕ X) = supp y := by
  apply Finset.Subset.antisymm
  · exact supp_subset fun π hπ => by rw [Sum.smul_inl, smul_eq_of_fixes_supp hπ]
  · exact supp_subset fun π hπ =>
      Sum.inl.inj (show (Sum.inl (π • y) : Y ⊕ X) = Sum.inl y from by
        rw [← Sum.smul_inl]; exact smul_eq_of_fixes_supp hπ)

theorem proof_supp_inr (x : X) : supp (𝔸 := 𝔸) (Sum.inr x : Y ⊕ X) = supp x := by
  apply Finset.Subset.antisymm
  · exact supp_subset fun π hπ => by rw [Sum.smul_inr, smul_eq_of_fixes_supp hπ]
  · exact supp_subset fun π hπ =>
      Sum.inr.inj (show (Sum.inr (π • x) : Y ⊕ X) = Sum.inr x from by
        rw [← Sum.smul_inr]; exact smul_eq_of_fixes_supp hπ)

end Supp

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem OneOut.proof_of_exit {e : Tree S.R Z} {w : W} (h : M.OneOut e w) {B : Finset 𝔸} {z : Z}
    {w₁ : W} (hex : M.Exits e w B z w₁) :
    ¬ M.Diverges e w ∧ ∀ o', M.ExitsTo e w o' → o' = Res.mk B (z, w₁) := by
  obtain ⟨-, ⟨-, hno⟩ | ⟨o, -, hnd, huniq⟩⟩ := h
  · exact (hno _ ⟨B, z, w₁, hex, rfl⟩).elim
  · have := huniq _ ⟨B, z, w₁, hex, rfl⟩
    exact ⟨hnd, fun o' ho' => (huniq o' ho').trans this.symm⟩

variable {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)}
  {sc sQ sQI D : Finset 𝔸} {g : W}

theorem proof_dagger_nonempty (hE : M.Equivariant)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hne : ∀ x h g w, (x, h) ∈ I → SepAlg.Join h g w →
      M.Diverges (c x) w ∨ ∃ o, M.ExitsTo (c x) w o)
    {x : X} {h w : W} (hh : (x, h) ∈ I) (hj : SepAlg.Join h g w)
    (hno : ∀ o, ¬ M.ExitsTo (Tree.dagger c x) w o) : M.Diverges (Tree.dagger c x) w := by
  refine LoopDiverges.diverges hE hcs (D := supp g ∪ sQI ∪ sc) Finset.subset_union_right ?_
  refine ⟨fun x w => (∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) ∧
    ∀ o, ¬ M.ExitsTo (Tree.dagger c x) w o, ⟨⟨h, hj, hh⟩, hno⟩, ?_⟩
  rintro x w ⟨⟨h, hj, hh⟩, hno⟩
  have hh' : h ∈ {h | (x, h) ∈ I} := hh
  rcases hne x h g w hh hj with h1 | ⟨o, B₀, z₀, w₀, hx₀, rfl⟩
  · exact Or.inl h1
  · obtain ⟨B, z, w₁, hex, -, hB⟩ := hx₀.exists_rep_disjoint hE (supp g ∪ sQI ∪ sc)
    have hBc : Disjoint B sc := hB.mono_right Finset.subset_union_right
    cases z with
    | inl y =>
      exfalso
      have h4 := hex.bind hcs.resume hBc (Exits.ret y w₁)
      rw [← Tree.dagger_fix] at h4
      exact hno _ ⟨_, _, _, h4, rfl⟩
    | inr x' =>
      obtain ⟨h₁, hj₁, hm₁⟩ := (hc x).exits hQI hh' hj hex
        (hB.mono_right Finset.subset_union_left)
      refine Or.inr ⟨B, x', w₁, hex, hB, ⟨h₁, hj₁, hm₁⟩, ?_⟩
      rintro o ⟨B₂, y, w₂, hx₂, rfl⟩
      have hx₂' : M.Exits (Sum.elim Tree.ret (Tree.dagger c) (Sum.inr x')) w₁ B₂ y w₂ := hx₂
      have h4 := hex.bind hcs.resume hBc hx₂'
      rw [← Tree.dagger_fix] at h4
      exact hno _ ⟨_, _, _, h4, rfl⟩

theorem RExits.proof_unique (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hdet : ∀ x, M.Det (c x) {h | (x, h) ∈ I}) (hD : supp g ∪ sQI ∪ sc ⊆ D)
    {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y} (h : M.RExits c D e w B y w') :
    ∀ x, e = c x → (∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) →
      ¬ M.Diverges (Tree.dagger c x) w ∧ ∀ B' y' w'', M.Exits (Tree.dagger c x) w B' y' w'' →
        Res.mk B' (y', w'') = Res.mk B (y, w') := by
  have hDc : sc ⊆ D := Finset.subset_union_right.trans hD
  have hDg : supp g ∪ sQI ⊆ D := Finset.subset_union_left.trans hD
  induction h with
  | @done e w w' B y hex hB =>
    rintro x rfl ⟨h₀, hj, hm⟩
    have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
    obtain ⟨hnd, huniq⟩ := (hdet x h₀ hm' g w hj).proof_of_exit hex
    have hBc := hB.mono_right hDc
    constructor
    · intro hdv
      rw [Tree.dagger_fix] at hdv
      have := diverges_bind_uniq hE (hcs.apply x) hcs.resume huniq hBc hdv hnd
      exact M.not_diverges_ret (x := y) this
    · intro B' y' w'' hex'
      rw [Tree.dagger_fix] at hex'
      obtain ⟨B'', y'', w''', h3, heq3⟩ :=
        exits_bind_uniq hE hI (hcs.apply x) hcs.resume huniq hBc hex'
      have h3' : M.Exits (Tree.ret y) w' B'' y'' w''' := h3
      obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.1 h3'
      rw [heq3, Finset.union_empty]
  | @next e w w₁ w' B B' x' y hex hB _ ih =>
    rintro x rfl ⟨h₀, hj, hm⟩
    have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
    obtain ⟨hnd, huniq⟩ := (hdet x h₀ hm' g w hj).proof_of_exit hex
    have hBc := hB.mono_right hDc
    obtain ⟨h₁, hj₁, hm₁⟩ := (hc x).exits hQI hm' hj hex (hB.mono_right hDg)
    obtain ⟨ihd, ihu⟩ := ih x' rfl ⟨h₁, hj₁, hm₁⟩
    constructor
    · intro hdv
      rw [Tree.dagger_fix] at hdv
      have := diverges_bind_uniq hE (hcs.apply x) hcs.resume huniq hBc hdv hnd
      exact ihd this
    · intro Bs ys ws hex'
      rw [Tree.dagger_fix] at hex'
      obtain ⟨B'', y'', w''', h3, heq3⟩ :=
        exits_bind_uniq hE hI (hcs.apply x) hcs.resume huniq hBc hex'
      rw [heq3, ← Res.nu_mk, ihu _ _ _ h3, Res.nu_mk]

theorem Det.proof_dagger (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hdet : ∀ x, M.Det (c x) {h | (x, h) ∈ I}) (x : X) :
    M.Det (Tree.dagger c x) {h | (x, h) ∈ I} := by
  intro h hh g w hj
  refine ⟨(Triple.dagger hE hcs hQ hQI hc x h hh g w hj).1, ?_⟩
  by_cases hex : ∃ o, M.ExitsTo (Tree.dagger c x) w o
  · obtain ⟨o, B, y, w', hx, rfl⟩ := hex
    obtain ⟨B₁, y₁, w₁, hr, heq⟩ := hx.rounds hE hcs (D := supp g ∪ sQI ∪ sc ∪ supp x) (by
      intro a; simp only [Finset.mem_union]; tauto)
    obtain ⟨hnd, huniq⟩ := hr.proof_unique hE hI hcs hQI hc hdet Finset.subset_union_left x rfl
      ⟨h, hj, hh⟩
    refine Or.inr ⟨_, ⟨B, y, w', hx, rfl⟩, hnd, ?_⟩
    rintro o' ⟨B', y', w'', hx', rfl⟩
    rw [huniq _ _ _ hx', heq]
  · refine Or.inl ⟨proof_dagger_nonempty hE hcs hQI hc (fun x h g w hh hj => ?_) hh hj
      (fun o ho => hex ⟨o, ho⟩), fun o ho => hex ⟨o, ho⟩⟩
    have hh' : h ∈ {h | (x, h) ∈ I} := hh
    obtain ⟨-, h1 | ⟨o, ho, -⟩⟩ := hdet x h hh' g w hj
    · exact Or.inl h1.1
    · exact Or.inr ⟨o, ho⟩

theorem RExits.proof_ro (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hro : ∀ x, M.Ro (c x) {h | (x, h) ∈ I}) (hD : supp g ∪ sQI ∪ sc ⊆ D)
    {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y} (h : M.RExits c D e w B y w') :
    ∀ x, e = c x → (∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) →
      w' = w ∧ Disjoint B (supp (y, w')) := by
  have hDc : sc ⊆ D := Finset.subset_union_right.trans hD
  have hDg : supp g ∪ sQI ⊆ D := Finset.subset_union_left.trans hD
  induction h with
  | @done e w w' B y hex hB =>
    rintro x rfl ⟨h₀, hj, hm⟩
    have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
    obtain ⟨-, ⟨-, hno⟩ | ⟨z₀, -, -, huniq⟩⟩ := hro x h₀ hm' g w hj
    · exact (hno _ ⟨_, _, _, hex, rfl⟩).elim
    obtain ⟨e₁, hB₁⟩ := Res.eq_of_mk_eq_mk_empty (huniq _ ⟨_, _, _, hex, rfl⟩)
    refine ⟨congrArg Prod.snd e₁, ?_⟩
    rw [supp_prod, proof_supp_inl] at hB₁
    rw [supp_prod]
    exact hB₁
  | @next e w w₁ w' B B' x' y hex hB hr ih =>
    rintro x rfl ⟨h₀, hj, hm⟩
    have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
    obtain ⟨-, ⟨-, hno⟩ | ⟨z₀, -, -, huniq⟩⟩ := hro x h₀ hm' g w hj
    · exact (hno _ ⟨_, _, _, hex, rfl⟩).elim
    obtain ⟨e₁, hB₁⟩ := Res.eq_of_mk_eq_mk_empty (huniq _ ⟨_, _, _, hex, rfl⟩)
    obtain rfl : w₁ = w := congrArg Prod.snd e₁
    obtain ⟨h₁, hj₁, hm₁⟩ := (hc x).exits hQI hm' hj hex (hB.mono_right hDg)
    obtain ⟨rfl, hB'⟩ := ih x' rfl ⟨h₁, hj₁, hm₁⟩
    refine ⟨rfl, ?_⟩
    obtain ⟨Bs, ys, ws, hxs, heqs⟩ := hr.exits hcs hDc
    rw [← Tree.dagger_fix] at hxs
    have hsub := hxs.supp_subset hI (hcs.dagger.apply x')
    rw [← heqs, Res.supp_mk] at hsub
    rw [supp_prod, proof_supp_inr] at hB₁
    rw [Finset.disjoint_union_left]
    refine ⟨?_, hB'⟩
    rw [Finset.disjoint_left]
    intro a haB ha
    have ha' : a ∈ supp (y, w') \ B' :=
      Finset.mem_sdiff.2 ⟨ha, fun hb => Finset.disjoint_left.1 hB' hb ha⟩
    have := hsub ha'
    simp only [Finset.mem_union] at this
    rcases this with (h1 | h1) | h1
    · exact Finset.disjoint_left.1 hB haB (hDc h1)
    · exact Finset.disjoint_left.1 hB₁ haB (Finset.mem_union_left _ h1)
    · exact Finset.disjoint_left.1 hB₁ haB (Finset.mem_union_right _ h1)

theorem Ro.proof_dagger (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hro : ∀ x, M.Ro (c x) {h | (x, h) ∈ I}) (x : X) :
    M.Ro (Tree.dagger c x) {h | (x, h) ∈ I} := by
  intro h hh g w hj
  obtain ⟨hnf, hr⟩ := Det.proof_dagger hE hI hcs hQ hQI hc (fun x => (hro x).det) x h hh g w hj
  refine ⟨hnf, ?_⟩
  rcases hr with h1 | ⟨o, ⟨B, y, w', hx, rfl⟩, hnd, huniq⟩
  · exact Or.inl h1
  · obtain ⟨B₁, y₁, w₁, hr, heq⟩ := hx.rounds hE hcs (D := supp g ∪ sQI ∪ sc ∪ supp x) (by
      intro a; simp only [Finset.mem_union]; tauto)
    obtain ⟨rfl, hB₁⟩ := hr.proof_ro hI hcs hQI hc hro Finset.subset_union_left x rfl ⟨h, hj, hh⟩
    have e : Res.mk B (y, w') = Res.mk ∅ (y₁, w₁) := heq.trans (Res.mk_congr fun a ha => by
      have : a ∉ B₁ := fun hb => Finset.disjoint_left.1 hB₁ hb ha
      simp [this])
    refine Or.inr ⟨y₁, ?_, hnd, fun o' ho' => (huniq o' ho').trans e⟩
    rw [← e]
    exact ⟨B, y, w', hx, rfl⟩

theorem RExitsG.proof_nb {D₀ : Finset 𝔸} (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hnb : ∀ x, M.Nb (D₀ ∪ supp x) (c x) {h | (x, h) ∈ I})
    {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y} (h : M.RExitsG c D e w B y w') :
    ∀ x h₀, e = c x → (x, h₀) ∈ I → SepAlg.Join h₀ g w →
      D₀ ∪ supp x ∪ supp h₀ ∪ supp g ∪ sQI ⊆ D →
      ∃ h', SepAlg.Join h' g w' ∧ supp (y, h') ⊆ D₀ ∪ supp x ∪ supp h₀ ∪ B := by
  induction h with
  | @done D e w w' B y hex hB =>
    rintro x h₀ rfl hm hj hD
    have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
    obtain ⟨h', hj', hs'⟩ := (hnb x h₀ hm' g w hj).2.2 B (Sum.inl y) w' hex (hB.mono_right (by
      intro a ha; apply hD; simp only [Finset.mem_union] at ha ⊢; tauto))
    refine ⟨h', hj', ?_⟩
    rw [supp_prod, proof_supp_inl] at hs'
    rw [supp_prod]
    exact hs'
  | @next D e w w₁ w' B B' x' y hex hB _ ih =>
    rintro x h₀ rfl hm hj hD
    have hm' : h₀ ∈ {h | (x, h) ∈ I} := hm
    obtain ⟨h₁', hj₁', hs₁⟩ := (hnb x h₀ hm' g w hj).2.2 B (Sum.inr x') w₁ hex
      (hB.mono_right (by
        intro a ha; apply hD; simp only [Finset.mem_union] at ha ⊢; tauto))
    obtain ⟨h₁, hj₁, hm₁⟩ := (hc x).exits hQI hm' hj hex (hB.mono_right (by
      intro a ha; apply hD; simp only [Finset.mem_union] at ha ⊢; tauto))
    obtain rfl := SepAlg.join_cancel hj₁ hj₁'
    rw [supp_prod, proof_supp_inr] at hs₁
    have hs₁' : ∀ a, a ∈ supp x' ∨ a ∈ supp h₁ →
        a ∈ D₀ ∨ a ∈ supp x ∨ a ∈ supp h₀ ∨ a ∈ B := by
      intro a ha
      have := hs₁ (by simp only [Finset.mem_union]; exact ha)
      simp only [Finset.mem_union] at this
      tauto
    obtain ⟨h', hj', hs'⟩ := ih x' h₁ rfl hm₁ hj₁ (by
      intro a ha
      have h1 := hs₁' a
      have h2 := @hD a
      simp only [Finset.mem_union] at ha h2 ⊢
      tauto)
    refine ⟨h', hj', ?_⟩
    intro a ha
    have h1 := hs₁' a
    have h2 := hs' ha
    simp only [Finset.mem_union] at h2 ⊢
    tauto

theorem Nb.proof_dagger (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {D₀ : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hnb : ∀ x, M.Nb (D₀ ∪ supp x) (c x) {h | (x, h) ∈ I}) (x : X) :
    M.Nb (D₀ ∪ supp x) (Tree.dagger c x) {h | (x, h) ∈ I} := by
  intro h hh g w hj
  refine ⟨(Triple.dagger hE hcs hQ hQI hc x h hh g w hj).1, ?_, ?_⟩
  · by_cases hex : ∃ o, M.ExitsTo (Tree.dagger c x) w o
    · exact Or.inr hex
    · refine Or.inl (proof_dagger_nonempty hE hcs hQI hc (fun x h g w hh hj => ?_) hh hj
        (fun o ho => hex ⟨o, ho⟩))
      have hh' : h ∈ {h | (x, h) ∈ I} := hh
      exact (hnb x h hh' g w hj).2.1
  · intro B y w' hex hB
    obtain ⟨B₁, y₁, w₁, hr, heq⟩ := hex.roundsG hE hcs
      (D := D₀ ∪ supp x ∪ supp h ∪ supp g ∪ sQI ∪ sc) (by
        intro a; simp only [Finset.mem_union]; tauto)
    obtain ⟨h', hj', hs'⟩ := (hr.mono (D' := D₀ ∪ supp x ∪ supp h ∪ supp g ∪ sQI)
      Finset.subset_union_left).proof_nb hQI hc hnb x h rfl hh hj subset_rfl
    exact nb_rep hW1 heq hB (hr.disjoint.mono_right (by
      intro a; simp only [Finset.mem_union]; tauto)) hj' hs'

end Machine

end SSA
