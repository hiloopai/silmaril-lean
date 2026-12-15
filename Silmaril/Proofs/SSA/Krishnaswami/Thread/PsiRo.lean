module

public import Silmaril.SSA.Krishnaswami.Thread.PsiRo.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiRo.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

variable {M : Machine 𝔸 S W} {X Y Z Z' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Z']

theorem AgreeNom.proof_segEnd (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {s D : Finset 𝔸} {c : Tree S.R Z} {x : Z} {h g w : W} (hs : Supports (↑D : Set 𝔸) c)
    (hnf : ¬ M.Faults c h) (hj : Join h g w) (hag : M.AgreeNom s c (Tree.ret x) w) :
    ∃ D', M.SegEnd D c h D' x h := by
  obtain ⟨B, hav⟩ := hag.exitsAv_ret hE D
  obtain ⟨D', h', hend, hj'⟩ := hav.segEnd hW hP hs hnf hj
  obtain rfl := join_cancel hj' hj
  exact ⟨D', hend⟩

theorem proof_psiRo_safe {D : Finset 𝔸} {c : Tree S.R Z} {h : W} (hΨ : M.psiRo Z D c h) :
    ¬ M.Faults c h :=
  (hΨ emp h (join_emp h)).1

theorem proof_psiRo_ret (D : Finset 𝔸) (z : Z) (h : W) : M.psiRo Z D (Tree.ret z) h :=
  fun _ _ _ => ⟨M.not_faults_ret, Or.inr ⟨z, AgreeNom.refl _ _ _⟩⟩

theorem proof_psiRo_frame {D : Finset 𝔸} {c : Tree S.R Z} {h g w : W} (hΨ : M.psiRo Z D c h)
    (hj : Join h g w) : M.psiRo Z D c w := fun g' w' hj' => by
  obtain ⟨gg, -, hw'⟩ := join_assoc hj hj'
  exact hΨ gg w' hw'

theorem proof_psiRo_smul (hE : M.Equivariant) (π : FinPerm 𝔸) {D : Finset 𝔸} {c : Tree S.R Z} {h : W}
    (hΨ : M.psiRo Z D c h) : M.psiRo Z (D.map π.toEmbedding) (π • c) (π • h) := by
  intro g w hj
  have hj' : Join h (π⁻¹ • g) (π⁻¹ • w) := by
    have := NomSepAlg.join_smul π⁻¹ hj
    rwa [inv_smul_smul] at this
  obtain ⟨hnf, hag⟩ := hΨ _ _ hj'
  have e : (D ∪ supp (π⁻¹ • w)).map π.toEmbedding = D.map π.toEmbedding ∪ supp w := by
    rw [Finset.map_union, map_supp, smul_inv_smul]
  refine ⟨fun hf => hnf ?_, ?_⟩
  · have := hf.smul hE π⁻¹
    rwa [inv_smul_smul] at this
  · rcases hag with h1 | ⟨x, h1⟩
    · have := h1.smul hE π
      rw [e, Tree.smul_bot, smul_inv_smul] at this
      exact Or.inl this
    · have := h1.smul hE π
      rw [e, Tree.smul_ret, smul_inv_smul] at this
      exact Or.inr ⟨π • x, this⟩

theorem proof_psiRo_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {D : Finset 𝔸} {c : Tree S.R Z} {k : Z → Tree S.R Z'} {h : W}
    (hc : Supports (↑D : Set 𝔸) c) (hk : FunSupports (↑D : Set 𝔸) k) (hΨ : M.psiRo Z D c h)
    (hend : ∀ D' z h', M.SegEnd D c h D' z h' → M.psiRo Z' D' (k z) h') :
    M.psiRo Z' D (Tree.bind c k) h := by
  intro g w hj
  obtain ⟨hnf, hag⟩ := hΨ g w hj
  have hcs : Supports (↑(D ∪ supp w) : Set 𝔸) c :=
    hc.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hks : FunSupports (↑(D ∪ supp w) : Set 𝔸) k :=
    hk.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hws : supp w ⊆ D ∪ supp w := Finset.subset_union_right
  have hbot : Supports (↑(D ∪ supp w) : Set 𝔸) (⊥ : Tree S.R Z') := fun π _ => Tree.smul_bot π
  rcases hag with h0 | ⟨x, hx⟩
  · refine ⟨fun hf => ?_, Or.inl ?_⟩
    · rcases Halts.of_bind hE hE.fault hc ((M.faults_iff_halts _ _).1 hf) ∅ with
        h1 | ⟨B₁, x, w', h1, -, -⟩
      · exact hnf h1
      · exact h0.not_exits hE h1
    · have := AgreeNom.bind hE hI hW hcs (fun π _ => Tree.smul_bot π) hws hks hks h0
        fun x h' _ => AgreeNom.refl _ _ _
      rwa [Tree.bot_bind] at this
  · have hsx : supp x ⊆ D ∪ supp w := hx.supp_ret hI hW hcs hws
    obtain ⟨D', hD'⟩ := hx.proof_segEnd hE hW hP hc (proof_psiRo_safe hΨ) hj
    obtain ⟨hnf', hag'⟩ := hend D' x h hD' g w hj
    have hkx : Supports (↑(D ∪ supp w) : Set 𝔸) (k x) :=
      (hks.apply x).mono (Finset.coe_subset.2 (Finset.union_subset subset_rfl hsx))
    have hb : M.AgreeNom (D ∪ supp w) (Tree.bind c k) (k x) w := by
      have := AgreeNom.bind hE hI hW hcs (supports_ret_of_supp hsx) hws hks hks hx
        fun x h' _ => AgreeNom.refl _ _ _
      rwa [Tree.ret_bind] at this
    refine ⟨fun hf => ?_, ?_⟩
    · rcases Halts.of_bind hE hE.fault hc ((M.faults_iff_halts _ _).1 hf) ∅ with
        h1 | ⟨B₁, x', w', h1, -, h2⟩
      · exact hnf h1
      · obtain ⟨rfl, rfl⟩ := hx.exits_ret hE h1
        exact hnf' h2
    · rcases hag' with h1 | ⟨y, h1⟩
      · exact Or.inl (hb.trans (h1.forget hE hI hW hkx hbot hws))
      · exact Or.inr ⟨y, hb.trans (h1.forget_ret hE hI hW hkx hws)⟩

section Loop

variable {f : X → Tree S.R (Y ⊕ X)} {s : Finset 𝔸} {w : W}

theorem proof_roBody_ret {x : X} {r : Y ⊕ X} (hr : M.AgreeNom (s ∪ supp x) (f x) (Tree.ret r) w) :
    M.roBody f s w x = Tree.ret r := by
  have hx : ∃ r, M.AgreeNom (s ∪ supp x) (f x) (Tree.ret r) w := ⟨r, hr⟩
  rw [roBody, dite_eq_left hx]
  exact congrArg Tree.ret ((Classical.choose_spec hx).symm.trans hr).ret_inj

theorem proof_roBody_bot {x : X} (hb : M.AgreeNom (s ∪ supp x) (f x) ⊥ w) : M.roBody f s w x = ⊥ := by
  have hx : ¬ ∃ r, M.AgreeNom (s ∪ supp x) (f x) (Tree.ret r) w := fun ⟨r, hr⟩ =>
    AgreeNom.bot_ne_ret (hb.symm.trans hr)
  rw [roBody, dite_eq_right hx]

theorem proof_roBody_cases (x : X) : M.roBody f s w x = ⊥ ∨ ∃ z, M.roBody f s w x = Tree.ret z := by
  by_cases hx : ∃ r, M.AgreeNom (s ∪ supp x) (f x) (Tree.ret r) w
  · exact Or.inr ⟨_, dite_eq_left hx⟩
  · exact Or.inl (dite_eq_right hx)

theorem proof_roBody_funSupports (hE : M.Equivariant) (hf : FunSupports (↑s : Set 𝔸) f)
    (hw : supp w ⊆ s) : FunSupports (↑s : Set 𝔸) (M.roBody f s w) := by
  -- an agreement of a round, carried by a permutation that fixes `s`
  have tr : ∀ σ : FinPerm 𝔸, (∀ a ∈ s, σ a = a) → ∀ (x : X) (t : Tree S.R (Y ⊕ X)),
      M.AgreeNom (s ∪ supp x) (f x) t w →
        M.AgreeNom (s ∪ supp (σ • x)) (f (σ • x)) (σ • t) w := by
    intro σ hσ x t ht
    have := ht.smul hE σ
    rwa [Finset.map_union, FinPerm.map_eq_of_fixes hσ, map_supp,
      hf σ (fun a ha => hσ a (Finset.mem_coe.1 ha)),
      smul_eq_of_fixes_supp (fun a ha => hσ a (hw ha))] at this
  intro π hπ x
  have hπ' : ∀ a ∈ s, π a = a := fun a ha => hπ a (Finset.mem_coe.2 ha)
  by_cases hx : ∃ r, M.AgreeNom (s ∪ supp x) (f x) (Tree.ret r) w
  · obtain ⟨r, hr⟩ := hx
    have := tr π hπ' x _ hr
    rw [Tree.smul_ret] at this
    rw [proof_roBody_ret hr, Tree.smul_ret, proof_roBody_ret this]
  · have hx' : ¬ ∃ r, M.AgreeNom (s ∪ supp (π • x)) (f (π • x)) (Tree.ret r) w := by
      rintro ⟨r, hr⟩
      have := tr π⁻¹ (fun a ha => FinPerm.inv_apply_of_fixes (hπ' a ha)) (π • x) _ hr
      rw [inv_smul_smul, Tree.smul_ret] at this
      exact hx ⟨_, this⟩
    rw [roBody, roBody, dite_eq_right hx, dite_eq_right hx', Tree.smul_bot]

theorem proof_dagger_bot_or_ret {f' : X → Tree S.R (Y ⊕ X)}
    (hf' : ∀ x, f' x = ⊥ ∨ ∃ z, f' x = Tree.ret z) (x : X) :
    Tree.dagger f' x = ⊥ ∨ ∃ y, Tree.dagger f' x = Tree.ret y := by
  by_cases hb : Tree.dagger f' x = ⊥
  · exact Or.inl hb
  · obtain ⟨x', -, hne, he⟩ := Tree.dagger_ne_bot hb
    rw [he, Tree.dagger_fix]
    rcases hf' x' with h1 | ⟨z, h1⟩
    · rw [h1, Tree.bot_bind]
      exact Or.inl rfl
    · cases z with
      | inl y =>
        rw [h1, Tree.ret_bind]
        exact Or.inr ⟨y, rfl⟩
      | inr x'' => exact (hne x'' h1).elim

end Loop

theorem proof_psiRo_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {f : X → Tree S.R (Y ⊕ X)} {I : Finset 𝔸 → X → W → Prop}
    {D₀ : Finset 𝔸} (hf : FunSupports (↑D₀ : Set 𝔸) f)
    (H : ∀ D x h, D₀ ⊆ D → I D x h → Supports (↑D : Set 𝔸) (f x) ∧ M.psiRo (Y ⊕ X) D (f x) h ∧
      ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → I D' x' h') :
    ∀ D x h, D₀ ⊆ D → I D x h → M.psiRo Y D (Tree.dagger f x) h := by
  intro D x h hD hI0 g w hj
  have hfs : FunSupports (↑(D₀ ∪ supp w) : Set 𝔸) f :=
    hf.mono (Finset.coe_subset.2 Finset.subset_union_left)
  -- what a round does from a state of the loop
  have round : ∀ x, (∃ D, D₀ ⊆ D ∧ I D x h) → ¬ M.Faults (f x) w ∧
      (M.AgreeNom (D₀ ∪ supp w ∪ supp x) (f x) ⊥ w ∨
        ∃ r, M.AgreeNom (D₀ ∪ supp w ∪ supp x) (f x) (Tree.ret r) w ∧
          ∀ x', r = Sum.inr x' → ∃ D, D₀ ⊆ D ∧ I D x' h) := by
    rintro x ⟨D, hD, hIx⟩
    obtain ⟨hsup, hΨ, hnext⟩ := H D x h hD hIx
    obtain ⟨hnf, hag⟩ := hΨ g w hj
    have hfx : Supports (↑(D₀ ∪ supp w ∪ supp x) : Set 𝔸) (f x) := hfs.apply x
    have hws : supp w ⊆ D₀ ∪ supp w ∪ supp x :=
      Finset.subset_union_right.trans Finset.subset_union_left
    refine ⟨hnf, ?_⟩
    rcases hag with h1 | ⟨r, h1⟩
    · exact Or.inl (h1.forget hE hI hW hfx (fun π _ => Tree.smul_bot π) hws)
    · refine Or.inr ⟨r, h1.forget_ret hE hI hW hfx hws, ?_⟩
      rintro x' rfl
      obtain ⟨D', hD'⟩ := h1.proof_segEnd hE hW hP hsup (proof_psiRo_safe hΨ) hj
      exact ⟨D', hD.trans hD'.subset, hnext D' x' h hD'⟩
  -- the loop agrees with the loop of the `ret`s and `⊥`s
  have hloop : M.AgreeNom (D₀ ∪ supp w ∪ supp x ∪ supp w) (Tree.dagger f x)
      (Tree.dagger (M.roBody f (D₀ ∪ supp w) w) x) w := by
    refine AgreeNom.dagger hE hI hW (J := fun x w' => w' = w ∧ ∃ D, D₀ ⊆ D ∧ I D x h) hfs
      (proof_roBody_funSupports hE hfs Finset.subset_union_right) ?_ ?_ ⟨rfl, D, hD, hI0⟩
    · rintro x _ ⟨rfl, hx⟩
      rcases (round x hx).2 with h1 | ⟨r, h1, -⟩
      · rw [proof_roBody_bot h1]
        exact h1.mono Finset.subset_union_left
      · rw [proof_roBody_ret h1]
        exact h1.mono Finset.subset_union_left
    · rintro x _ x' h' ⟨rfl, hx⟩ hex
      rcases (round x hx).2 with h1 | ⟨r, h1, hnext⟩
      · exact ((h1.mono Finset.subset_union_left).not_exit hex).elim
      · obtain ⟨hr, rfl⟩ := (h1.mono Finset.subset_union_left).exit_ret hex
        exact ⟨rfl, hnext x' hr.symm⟩
  have hdx : Supports (↑(D ∪ supp w) : Set 𝔸) (Tree.dagger f x) := by
    rw [Tree.dagger_fix]
    refine (Tree.supports_bind (H D x h hD hI0).1 hf.resume).mono ?_
    intro a ha
    rcases ha with ha | ha
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 ha))
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (hD (Finset.mem_coe.1 ha)))
  have hws : supp w ⊆ D ∪ supp w := Finset.subset_union_right
  refine ⟨fun hfl => ?_, ?_⟩
  · -- a run of the loop that faults is rounds that return to the loop, and one that faults
    have hR := Halts.rounds hE hE.fault hf ((M.faults_iff_halts _ _).1 hfl)
      (D := D₀ ∪ supp x) subset_rfl
    have key : ∀ {e : Tree S.R (Y ⊕ X)} {w₁ : W},
        M.RHalts (fun a w => M.step a w = none) f (D₀ ∪ supp x) e w₁ →
          ∀ x, e = f x → w = w₁ → (∃ D, D₀ ⊆ D ∧ I D x h) → False := by
      intro e w₁ hR
      induction hR with
      | here hh =>
        rintro x rfl rfl hx
        exact (round x hx).1 hh
      | next hex _ _ ih =>
        rintro x rfl rfl hx
        rcases (round x hx).2 with h1 | ⟨r, h1, hnext⟩
        · exact h1.not_exits hE hex
        · obtain ⟨hr, rfl⟩ := h1.exits_ret hE hex
          exact ih _ rfl rfl (hnext _ hr.symm)
    exact key hR x rfl rfl ⟨D, hD, hI0⟩
  · rcases proof_dagger_bot_or_ret (proof_roBody_cases (M := M) (f := f) (s := D₀ ∪ supp w) (w := w)) x with
      h1 | ⟨y, h1⟩
    · rw [h1] at hloop
      exact Or.inl (hloop.forget hE hI hW hdx (fun π _ => Tree.smul_bot π) hws)
    · rw [h1] at hloop
      exact Or.inr ⟨y, hloop.forget_ret hE hI hW hdx hws⟩

theorem proof_segLaws_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) : M.SegLaws (psiRo M) where
  safe := proof_psiRo_safe
  ret := proof_psiRo_ret
  frame := proof_psiRo_frame
  bind := proof_psiRo_bind hE hI hW hP
  dagger := proof_psiRo_dagger hE hI hW hP

end Machine

end SSA
