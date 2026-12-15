module

public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiNb.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y Z Z' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Z']

variable {M}

section Ends

variable {E : Env 𝔸 W} {sd : Finset 𝔸} {d : Z → Tree S.R Z'}

theorem AEnds.proof_bind (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R Z}
    {h h₁ : W} {q q₁ q' : E.Q} {B₁ N₁ : Finset 𝔸} {x : Z} (hsd : sd ⊆ D)
    (e₁ : M.AExits E D c h q B₁ N₁ x h₁ q₁) (he : M.AEnds E (D ∪ B₁ ∪ N₁) (d x) h₁ q₁ q') :
    M.AEnds E D (Tree.bind c d) h q q' := by
  rcases he with ⟨B₂, N₂, y, h₂, e₂⟩ | ⟨B₂, N₂, c₂, h₂, r₂, hdv⟩
  · exact Or.inl ⟨_, _, y, h₂, e₁.bind hd hsd e₂⟩
  · refine Or.inr ⟨_, _, c₂, h₂, e₁.bind_runs hd hsd r₂, ?_⟩
    have e : D ∪ (B₁ ∪ B₂) ∪ (N₁ ∪ N₂) = D ∪ B₁ ∪ N₁ ∪ B₂ ∪ N₂ := by grind
    rwa [e]

theorem AEnds.proof_bind_left (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R Z}
    {h : W} {q q' : E.Q} (hsd : sd ⊆ D)
    (he : ∃ B N c' h', M.ARuns E D c h q B N c' h' q' ∧ M.ADiv E.still (D ∪ B ∪ N) c' h' q') :
    M.AEnds E D (Tree.bind c d) h q q' := by
  obtain ⟨B, N, c', h', r, hdv⟩ := he
  exact Or.inr ⟨B, N, _, h', r.bind_left hd hsd, ADiv.bind_left hd
    (hsd.trans (Finset.subset_union_left.trans Finset.subset_union_left)) hdv⟩

end Ends

theorem proof_psiNb_safe {D : Finset 𝔸} {c : Tree S.R Z} {h : W} (hΨ : psiNb M Z D c h) :
    ¬ M.Faults c h :=
  (hΨ emp h (join_emp h)).1

theorem proof_psiNb_ret (D : Finset 𝔸) (z : Z) (h : W) : psiNb M Z D (Tree.ret z) h :=
  fun _ _ _ => ⟨M.not_faults_ret, fun _ _ _ _ _ _ _ _ _ B N _ h' r =>
    Or.inl ⟨B, N, z, h', r.exits r.of_ret.1⟩⟩

theorem proof_psiNb_frame {D : Finset 𝔸} {c : Tree S.R Z} {h g w : W} (hΨ : psiNb M Z D c h)
    (hj : Join h g w) : psiNb M Z D c w := by
  intro g' w' hj'
  obtain ⟨gg, -, hj''⟩ := join_assoc hj hj'
  exact hΨ gg w' hj''

theorem proof_psiNb_out {D : Finset 𝔸} {c : Tree S.R Z} {h g w : W} (hΨ : psiNb M Z D c h)
    (hj : Join h g w) : ¬ M.Faults c w ∧ (M.Diverges c w ∨ ∃ o, M.ExitsTo c w o) := by
  obtain ⟨hnf, hnb⟩ := hΨ g w hj
  refine ⟨hnf, ?_⟩
  rcases hnb (Env.triv 𝔸 W) (D ∪ supp w) PUnit.unit PUnit.unit subset_rfl (Env.triv_named _)
    (Env.triv_supports _ _) (Env.triv_fits _ _) _ _ _ _ (ARuns.refl _ c w _) with
    ⟨B, N, x, h', e⟩ | ⟨B, N, c', h', r, hdv⟩
  · exact Or.inr ⟨_, B, x, h', e.exits_triv.1, rfl⟩
  · exact Or.inl (r.reaches_triv.diverges hdv.diverges_triv)

theorem NbAt.proof_smul (hE : M.Equivariant) (π : FinPerm 𝔸) {D : Finset 𝔸} {c : Tree S.R Z} {w : W}
    (hnb : M.NbAt D c w) : M.NbAt (D.map π.toEmbedding) (π • c) (π • w) := by
  intro E _ D₁ q q' hD hN hq hfit B N c' h' r
  -- the moves and the frames of `E`, seen through `π`, and back
  have down : ∀ (q : E.Q) (N : Finset 𝔸) (acc : Bool) (q' : E.Q), E.move q N acc q' →
      (E.twist π).move q (N.map π⁻¹.toEmbedding) acc q' := fun q N acc q' hm => by
    change E.move q ((N.map π⁻¹.toEmbedding).map π.toEmbedding) acc q'
    rwa [FinPerm.map_inv_map]
  have up : ∀ q : E.Q, E.frame q = π • (E.twist π).frame q := fun q =>
    (smul_inv_smul π (E.frame q)).symm
  -- the run, beside the environment seen through `π`
  have r' := r.transport hE (E₁ := E) (E₂ := E.twist π) (fun q => q) π⁻¹ (fun _ => rfl) down
  rw [inv_smul_smul, inv_smul_smul] at r'
  have hD' : D ∪ supp w ⊆ D₁.map π⁻¹.toEmbedding := by
    intro a ha
    rw [FinPerm.mem_map, inv_inv]
    apply hD
    rcases Finset.mem_union.1 ha with ha | ha
    · exact Finset.mem_union_left _ (by rw [FinPerm.mem_map, FinPerm.inv_apply_self]; exact ha)
    · exact Finset.mem_union_right _ (by rw [mem_supp_smul, FinPerm.inv_apply_self]; exact ha)
  have hq' : @Supports 𝔸 (E.twist π).Q _ (↑(D₁.map π⁻¹.toEmbedding) : Set 𝔸) q :=
    (Env.supports_twist (E := E) (π := π)).2 (by rwa [FinPerm.map_inv_map])
  have hfit' : (E.twist π).Fits w q := by
    have := hfit.transport (E₁ := E) (E₂ := E.twist π) (fun q => q) π⁻¹ (fun _ => rfl)
    rwa [inv_smul_smul] at this
  rcases hnb (E.twist π) (D₁.map π⁻¹.toEmbedding) q q' hD' (hN.twist π) hq' hfit' _ _ _ _ r' with
    ⟨B₁, N₁, x, h₁, e⟩ | ⟨B₁, N₁, c₁, h₁, r₁, hdv⟩
  · have e' := e.transport hE (E₁ := E.twist π) (E₂ := E) (fun q => q) π up
      fun _ _ _ _ hm => hm
    rw [FinPerm.map_inv_map] at e'
    exact Or.inl ⟨_, _, _, _, e'⟩
  · have r₁' := r₁.transport hE (E₁ := E.twist π) (E₂ := E) (fun q => q) π up
      fun _ _ _ _ hm => hm
    have hdv' := hdv.transport hE (E₁ := (E.twist π).still) (E₂ := E.still) (fun q => q) π up
    rw [FinPerm.map_inv_map] at r₁'
    rw [Finset.map_union, Finset.map_union, FinPerm.map_inv_map] at hdv'
    exact Or.inr ⟨_, _, _, _, r₁', hdv'⟩

theorem proof_psiNb_smul (hE : M.Equivariant) (π : FinPerm 𝔸) {D : Finset 𝔸} {c : Tree S.R Z}
    {h : W} (hΨ : psiNb M Z D c h) : psiNb M Z (D.map π.toEmbedding) (π • c) (π • h) := by
  intro g w hj
  have hj' : Join h (π⁻¹ • g) (π⁻¹ • w) := by
    have := NomSepAlg.join_smul π⁻¹ hj
    rwa [inv_smul_smul] at this
  obtain ⟨hnf, hnb⟩ := hΨ _ _ hj'
  refine ⟨fun hf => hnf ?_, ?_⟩
  · have := hf.smul hE π⁻¹
    rwa [inv_smul_smul] at this
  · have := hnb.proof_smul hE π
    rwa [smul_inv_smul] at this

theorem AExits.proof_segEnd (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {g : W} {D₁ : Finset 𝔸} {c : Tree S.R Z}
    {w w₁ : W} {q q₁ : E.Q} {B N : Finset 𝔸} {z : Z} (e : M.AExits E D₁ c w q B N z w₁ q₁) :
    ∀ {D : Finset 𝔸} {h : W}, AKnown E D₁ c w q → D ⊆ D₁ → Supports (↑D : Set 𝔸) c →
      ¬ M.Faults c h → Join h g w →
      ∃ D' h₁, M.SegEnd D c h D' z h₁ ∧ Join h₁ g w₁ ∧ D' ⊆ D₁ ∪ B ∪ N := by
  induction e with
  | ret D₁ z w q =>
    intro D h _ hD _ _ hj
    exact ⟨D, h, SegEnd.ret D z h, hj, by rwa [Finset.union_empty, Finset.union_empty]⟩
  | @step D₁ c c' w w' ww ww' w₁ q q₁ B B' N z hjw hs hjw' hdis _ ih =>
    intro D h k hD hsup hnf hj
    obtain ⟨gf, hgf, hw⟩ := join_assoc hj hjw
    have k' := k.step hI hW hjw hs hjw'
    have hs₀ := hs
    obtain ⟨a, κ, O, b, rfl, hO, hmem, hsub, hav, hdw, rfl⟩ := hs₀
    obtain ⟨kd, v⟩ := a
    obtain ⟨h₁, hj₁, -, hnf₁⟩ :=
      (persInv_acts hW (𝒜 := fun _ : S.Act => True) (X := Z) fun a _ => hP a).frame
        ⟨acts_true _, hnf⟩ hw hs
    obtain ⟨x, hx1, hx2⟩ := join_assoc' hj₁ hgf
    obtain rfl : x = w' := join_cancel hx2 hjw'
    have hsup' : Supports (↑(D ∪ supp ww ∪ supp (b, ww')) : Set 𝔸) (κ b) := by
      refine Tree.supports_sub_of_supports hsup
        (Finset.subset_union_left.trans Finset.subset_union_left) ?_
      refine supports_mono ?_ (supp_supports b)
      rw [supp_prod]
      exact Finset.coe_subset.2 (Finset.subset_union_left.trans Finset.subset_union_right)
    have hD' : D ∪ supp ww ∪ supp (b, ww') ⊆ D₁ ∪ B := by
      have hww : supp ww ⊆ D₁ := by
        rw [hW _ _ _ hjw]
        exact Finset.union_subset k.part (k.env.supp_frame k.state)
      have hN := StepN.names_subset hI (⟨⟨kd, v⟩, κ, O, b, rfl, hO, hmem, hsub, hav, hdw, rfl,
        rfl⟩ : M.StepN _ ww B (supp (b, ww')) (κ b) ww') k.tree
      intro a ha
      have h1 := @hN a
      have h2 := @hww a
      have h3 := @hD a
      simp only [Finset.mem_union] at ha h1 ⊢
      grind
    obtain ⟨D', h₂, hrun, hj₂, hsub'⟩ := ih k' hD' hsup' hnf₁ hx1
    refine ⟨D', h₂, SegEnd.step hw ⟨O, hO, hmem, hsub, hdw⟩ (hdis.mono_right hD) hj₁ hrun,
      hj₂, ?_⟩
    rwa [Finset.union_assoc D₁] at hsub'
  | @move D₁ c w ww w₁ q q' q₁ B N N' z acc hm hjw hdis hdh _ ih =>
    intro D h k hD hsup hnf hj
    obtain ⟨D', h₂, hrun, hj₂, hsub'⟩ :=
      ih (k.move hm) (hD.trans Finset.subset_union_left) hsup hnf hj
    refine ⟨D', h₂, hrun, hj₂, ?_⟩
    have e : D₁ ∪ B ∪ (N ∪ N') = D₁ ∪ N ∪ B ∪ N' := by grind
    rwa [e]

theorem Faults.proof_runs_triv (hE : M.Equivariant) {c : Tree S.R Z} {w : W} (hf : M.Faults c w)
    (D : Finset 𝔸) (q : (Env.triv 𝔸 W).Q) :
    ∃ B c' w' a κ, M.ARuns (Env.triv 𝔸 W) D c w q B ∅ c' w' q ∧ c' = Tree.node a κ ∧
      M.step a w' = none := by
  obtain ⟨c', w', a, κ, hav, hc', hstep⟩ :=
    ((M.faults_iff_halts _ _).1 hf).avoiding hE hE.fault D
  obtain ⟨B, r⟩ := hav.runs q subset_rfl
  exact ⟨B, c', w', a, κ, r, hc', hstep⟩

theorem proof_psiNb_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {D : Finset 𝔸} {c : Tree S.R Z} {k : Z → Tree S.R Z'} {h : W}
    (hc : Supports (↑D : Set 𝔸) c) (hk : FunSupports (↑D : Set 𝔸) k) (hΨ : psiNb M Z D c h)
    (hΨk : ∀ D' z h', M.SegEnd D c h D' z h' → psiNb M Z' D' (k z) h') :
    psiNb M Z' D (Tree.bind c k) h := by
  intro g w hj
  obtain ⟨hnf, hnb⟩ := hΨ g w hj
  have hnf₀ : ¬ M.Faults c h := proof_psiNb_safe hΨ
  -- what an exit of `c` beside an environment gives
  have key : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {q q₁ : E.Q}
      {B₁ N₁ : Finset 𝔸} {x : Z} {w₁ : W}, D ∪ supp w ⊆ D₁ → E.Named D₁ →
      Supports (↑D₁ : Set 𝔸) q → E.Fits w q → M.AExits E D₁ c w q B₁ N₁ x w₁ q₁ →
      ¬ M.Faults (k x) w₁ ∧ ∀ (q' : E.Q) (B N : Finset 𝔸) (t' : Tree S.R Z') (h' : W),
        M.ARuns E (D₁ ∪ B₁ ∪ N₁) (k x) w₁ q₁ B N t' h' q' →
        M.AEnds E D₁ (Tree.bind c k) w q q' := by
    intro E _ D₁ q q₁ B₁ N₁ x w₁ hD hN hq hfit e₁
    have hDD : D ⊆ D₁ := Finset.subset_union_left.trans hD
    have kn : AKnown E D₁ c w q :=
      ⟨hN, hc.mono (Finset.coe_subset.2 hDD), Finset.subset_union_right.trans hD, hq⟩
    obtain ⟨D', h₁, hx, hj₁, hD'⟩ := e₁.proof_segEnd hI hW hP kn hDD hc hnf₀ hj
    obtain ⟨hnf', hnb'⟩ := hΨk D' x h₁ hx g w₁ hj₁
    have k₁ := e₁.known hI hW kn
    exact ⟨hnf', fun q' B N t' h' r => AEnds.proof_bind hk hDD e₁
      (hnb' E _ q₁ q' (Finset.union_subset hD' k₁.part) k₁.env k₁.state (e₁.fits hfit) B N t' h'
        r)⟩
  refine ⟨fun hf => ?_, fun E _ D₁ q q' hD hN hq hfit B N t' h' r => ?_⟩
  · -- a fault of `c ; k` is a fault of `c`, or an exit of `c` and a fault of `k`
    obtain ⟨B, t'', w'', a, κ, r, rfl, hstep⟩ := hf.proof_runs_triv hE (D ∪ supp w) PUnit.unit
    have hal : ∀ {q₁ : (Env.triv 𝔸 W).Q} {B₁ N₁ : Finset 𝔸} {x : Z} {w₁ : W},
        M.AExits (Env.triv 𝔸 W) (D ∪ supp w) c w PUnit.unit B₁ N₁ x w₁ q₁ →
        ¬ M.Faults (k x) w₁ := fun e =>
      (key (Env.triv 𝔸 W) subset_rfl (Env.triv_named _) (Env.triv_supports _ _)
        (Env.triv_fits _ _) e).1
    have kn : AKnown (Env.triv 𝔸 W) (D ∪ supp w) c w PUnit.unit :=
      ⟨Env.triv_named _, hc.mono (Finset.coe_subset.2 Finset.subset_union_left),
        Finset.subset_union_right, Env.triv_supports _ _⟩
    rcases r.of_bind hI hW rfl kn with ⟨c', r₁, hc'⟩ | ⟨B₁, N₁, x, w₁, q₁, B₂, N₂, e₁, r₂, -, -⟩
    · rcases Tree.cases c' with rfl | ⟨x, rfl⟩ | ⟨a₀, κ₀, rfl⟩
      · rw [Tree.bot_bind] at hc'
        exact Tree.bot_ne_node a κ hc'.symm
      · rw [Tree.ret_bind] at hc'
        exact hal (r₁.exits rfl) ⟨_, w'', a, κ, Reaches.refl _ _, hc'.symm, hstep⟩
      · rw [Tree.bind_node] at hc'
        obtain rfl := Tree.node_act_inj hc'
        exact hnf ⟨_, w'', _, κ₀, r₁.reaches_triv, rfl, hstep⟩
    · exact hal e₁ ⟨_, w'', a, κ, r₂.reaches_triv, rfl, hstep⟩
  · have hDD : D ⊆ D₁ := Finset.subset_union_left.trans hD
    have kn : AKnown E D₁ c w q :=
      ⟨hN, hc.mono (Finset.coe_subset.2 hDD), Finset.subset_union_right.trans hD, hq⟩
    rcases r.of_bind hI hW rfl kn with
      ⟨c', r₁, rfl⟩ | ⟨B₁, N₁, x, w₁, q₁, B₂, N₂, e₁, r₂, rfl, rfl⟩
    · -- the run is in `c`: `c` exits at `q'` or diverges there
      rcases hnb E D₁ q q' hD hN hq hfit _ _ _ _ r₁ with ⟨B₁, N₁, x, w₁, e₁⟩ | hdv
      · exact (key E hD hN hq hfit e₁).2 q' _ _ _ _ (ARuns.refl _ _ _ _)
      · exact AEnds.proof_bind_left hk hDD hdv
    · -- `c` has exited, and the run is in `k x`
      exact (key E hD hN hq hfit e₁).2 q' _ _ _ _ r₂

section Dagger

variable {f : X → Tree S.R (Y ⊕ X)} {I : Finset 𝔸 → X → W → Prop} {D₀ : Finset 𝔸} {g : W}

local notation "res" e:max => Tree.bind e (Sum.elim Tree.ret (Tree.dagger f))

variable (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
  (hf : FunSupports (↑D₀ : Set 𝔸) f)
  (H : ∀ D x h, D₀ ⊆ D → I D x h → Supports (↑D : Set 𝔸) (f x) ∧ psiNb M (Y ⊕ X) D (f x) h ∧
    ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → I D' x' h')

section

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {x : X} {w : W} {q : E.Q}

omit [Nominal 𝔸 X] in
theorem LoopAt.proof_sub (hl : LoopAt I D₀ g E D₁ x w q) : D₀ ⊆ D₁ := by
  obtain ⟨D, h, hD₀, -, -, hD, -, -, -⟩ := hl
  exact hD₀.trans (Finset.subset_union_left.trans hD)

omit [Nominal 𝔸 X] in
theorem LoopAt.proof_still (hl : LoopAt I D₀ g E D₁ x w q) : LoopAt I D₀ g E.still D₁ x w q := by
  obtain ⟨D, h, hD₀, hIx, hj, hD, hN, hq, hfit⟩ := hl
  exact ⟨D, h, hD₀, hIx, hj, hD, hN.still, hq, hfit⟩

include H in
theorem LoopAt.proof_known (hl : LoopAt I D₀ g E D₁ x w q) : AKnown E D₁ (f x) w q := by
  obtain ⟨D, h, hD₀, hIx, hj, hD, hN, hq, -⟩ := hl
  exact ⟨hN, (H D x h hD₀ hIx).1.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans hD)),
    Finset.subset_union_right.trans hD, hq⟩

include H in
theorem LoopAt.proof_nb (hl : LoopAt I D₀ g E D₁ x w q) :
    ¬ M.Faults (f x) w ∧ ∀ (q' : E.Q) (B N : Finset 𝔸) (c' : Tree S.R (Y ⊕ X)) (h' : W),
      M.ARuns E D₁ (f x) w q B N c' h' q' → M.AEnds E D₁ (f x) w q q' := by
  obtain ⟨D, h, hD₀, hIx, hj, hD, hN, hq, hfit⟩ := hl
  obtain ⟨hnf, hnb⟩ := (H D x h hD₀ hIx).2.1 g w hj
  exact ⟨hnf, fun q' => hnb E D₁ q q' hD hN hq hfit⟩

include hI hW hP H in
theorem LoopAt.proof_next (hl : LoopAt I D₀ g E D₁ x w q) {B N : Finset 𝔸} {x' : X} {w₁ : W}
    {q₁ : E.Q} (e : M.AExits E D₁ (f x) w q B N (Sum.inr x') w₁ q₁) :
    LoopAt I D₀ g E (D₁ ∪ B ∪ N) x' w₁ q₁ := by
  have kn := hl.proof_known H
  obtain ⟨D, h, hD₀, hIx, hj, hD, hN, hq, hfit⟩ := hl
  obtain ⟨hsup, hΨ, hnext⟩ := H D x h hD₀ hIx
  obtain ⟨D', h₁, hx, hj₁, hD'⟩ :=
    e.proof_segEnd hI hW hP kn (Finset.subset_union_left.trans hD) hsup (proof_psiNb_safe hΨ) hj
  have k₁ := e.known hI hW kn
  exact ⟨D', h₁, hD₀.trans hx.subset, hnext D' x' h₁ hx, hj₁, Finset.union_subset hD' k₁.part,
    k₁.env, k₁.state, e.fits hfit⟩

include hI hW hP H in
theorem LoopAt.proof_silent {x'' : X} (hs : Tree.Silent f x x'') (hl : LoopAt I D₀ g E D₁ x w q) :
    LoopAt I D₀ g E D₁ x'' w q := by
  induction hs with
  | refl => exact hl
  | @step x x₁ x'' h1 _ ih =>
    have e : M.AExits E D₁ (f x) w q ∅ ∅ (Sum.inr x₁) w q := by
      rw [h1]
      exact AExits.ret D₁ _ w q
    have := hl.proof_next hI hW hP H e
    rw [Finset.union_empty, Finset.union_empty] at this
    exact ih this

end

include hI hW hP hf H in
theorem LoopAt.proof_ends_still {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {x : X}
    {w : W} {q : E.still.Q} (hl : LoopAt I D₀ g E.still D₁ x w q) :
    (∃ B N y w₂ q₂, M.AExits E.still D₁ (Tree.dagger f x) w q B N y w₂ q₂) ∨
      M.ADiv E.still D₁ (Tree.dagger f x) w q := by
  have hres := hf.resume
  by_contra hcon
  refine hcon (Or.inr (ALoopDiv.div hf hl.proof_sub ⟨fun D x w q => LoopAt I D₀ g E.still D x w q ∧
    ¬ ((∃ B N y w₂ q₂, M.AExits E.still D (Tree.dagger f x) w q B N y w₂ q₂) ∨
      M.ADiv E.still D (Tree.dagger f x) w q), ⟨hl, hcon⟩, ?_⟩))
  rintro D x w q ⟨hl, hcon⟩
  rcases (hl.proof_nb H).2 q _ _ _ _ (ARuns.refl (E := E.still) D (f x) w q) with
    ⟨B, N, z, w₁, e⟩ | ⟨B, N, c', h', r, hdv⟩
  · cases z with
    | inl y =>
      refine (hcon (Or.inl ⟨B ∪ ∅, N ∪ ∅, y, w₁, q, ?_⟩)).elim
      rw [Tree.dagger_fix]
      exact e.bind hres hl.proof_sub (show M.AExits E.still _
        (Sum.elim Tree.ret (Tree.dagger f) (Sum.inl y)) w₁ q ∅ ∅ y w₁ q from AExits.ret _ y w₁ q)
    | inr x₁ =>
      refine Or.inr ⟨B, N, x₁, w₁, q, e, hl.proof_next hI hW hP H e, fun hfin => hcon ?_⟩
      rcases hfin with ⟨B₂, N₂, y, w₂, q₂, e₂⟩ | hdv
      · refine Or.inl ⟨B ∪ B₂, N ∪ N₂, y, w₂, q₂, ?_⟩
        rw [Tree.dagger_fix]
        exact e.bind hres hl.proof_sub (show M.AExits E.still _
          (Sum.elim Tree.ret (Tree.dagger f) (Sum.inr x₁)) w₁ q B₂ N₂ y w₂ q₂ from e₂)
      · refine Or.inr ?_
        rw [Tree.dagger_fix]
        exact e.bind_div hres hl.proof_sub (show M.ADiv E.still _
          (Sum.elim Tree.ret (Tree.dagger f) (Sum.inr x₁)) w₁ q from hdv)
  · exact Or.inl (r.div hdv)

include hI hW hP hf H in
theorem ARRuns.proof_ends {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸}
    {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y} {w h' : W} {q q' : E.Q} {B N : Finset 𝔸}
    (r : M.ARRuns f E D₁ e w q B N t' h' q') :
    ∀ x, e = f x → LoopAt I D₀ g E D₁ x w q → M.AEnds E D₁ (Tree.dagger f x) w q q' := by
  have hres := hf.resume
  induction r with
  | @here D₁ e e' w h' q q' B N r =>
    rintro x rfl hl
    rw [Tree.dagger_fix]
    rcases (hl.proof_nb H).2 q' _ _ _ _ r with ⟨B₁, N₁, z, w₁, e₁⟩ | hdv
    · refine AEnds.proof_bind hres hl.proof_sub e₁ ?_
      cases z with
      | inl y =>
        exact Or.inl ⟨∅, ∅, y, w₁, show M.AExits E _
          (Sum.elim Tree.ret (Tree.dagger f) (Sum.inl y)) w₁ q' ∅ ∅ y w₁ q' from
          AExits.ret _ y w₁ q'⟩
      | inr x₁ =>
        -- the round has returned to the loop at `q'`: the loop goes on beside `q'`
        rcases (hl.proof_next hI hW hP H e₁).proof_still.proof_ends_still hI hW hP hf H with
          ⟨B₂, N₂, y, w₂, q₂, e₂⟩ | hdv
        · obtain ⟨rfl, -⟩ := e₂.runs.still_state
          exact Or.inl ⟨B₂, N₂, y, w₂, e₂.of_still⟩
        · exact Or.inr ⟨∅, ∅, _, w₁, ARuns.refl _ _ _ _, by
            rwa [Finset.union_empty, Finset.union_empty]⟩
    · exact AEnds.proof_bind_left hres hl.proof_sub hdv
  | @next D₁ e t' w w₁ h' q q₁ q' B₁ N₁ B₂ N₂ x' e₁ _ ih =>
    rintro x rfl hl
    rw [Tree.dagger_fix]
    exact AEnds.proof_bind hres hl.proof_sub e₁ (ih x' rfl (hl.proof_next hI hW hP H e₁))

include hI hW hP H in
theorem ARRuns.proof_not_faults {D₁ : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y} {w w' : W}
    {q q' : (Env.triv 𝔸 W).Q} {B N : Finset 𝔸}
    (r : M.ARRuns f (Env.triv 𝔸 W) D₁ e w q B N t' w' q') :
    ∀ x, e = f x → LoopAt I D₀ g (Env.triv 𝔸 W) D₁ x w q →
      ∀ (a : S.Act) (κ : S.R a → Tree S.R Y), t' = Tree.node a κ → M.step a w' ≠ none := by
  induction r with
  | @here D₁ e e' w w' q q' B N r =>
    rintro x rfl hl a κ ht hstep
    rcases Tree.cases e' with rfl | ⟨z, rfl⟩ | ⟨a₀, κ₀, rfl⟩
    · rw [Tree.bot_bind] at ht
      exact Tree.bot_ne_node a κ ht
    · cases z with
      | inl y =>
        rw [Tree.ret_bind] at ht
        exact Tree.ret_ne_node y a κ ht
      | inr x₁ =>
        -- the round has returned to the loop: the node is the first of a later round
        have hl₁ := hl.proof_next hI hW hP H (r.exits rfl)
        rw [Tree.ret_bind] at ht
        have ht₁ : Tree.dagger f x₁ = Tree.node a κ := ht
        have hne : Tree.dagger f x₁ ≠ ⊥ := by
          rw [ht₁]
          exact (Tree.bot_ne_node a κ).symm
        obtain ⟨x'', hsil, hterm, heq⟩ := Tree.dagger_ne_bot hne
        have hl'' := hl₁.proof_silent hI hW hP H hsil
        have ht' : res (f x'') = Tree.node a κ := by
          rw [← Tree.dagger_fix, ← heq]
          exact ht₁
        rcases Tree.cases (f x'') with h0 | ⟨z, h0⟩ | ⟨a₀, κ₀, h0⟩
        · rw [h0, Tree.bot_bind] at ht'
          exact Tree.bot_ne_node a κ ht'
        · cases z with
          | inl y =>
            rw [h0, Tree.ret_bind] at ht'
            exact Tree.ret_ne_node y a κ ht'
          | inr x₂ => exact hterm x₂ h0
        · rw [h0, Tree.bind_node] at ht'
          obtain rfl := Tree.node_act_inj ht'
          exact (hl''.proof_nb H).1 ⟨_, w', _, κ₀, Reaches.refl _ _, h0, hstep⟩
    · rw [Tree.bind_node] at ht
      obtain rfl := Tree.node_act_inj ht
      exact (hl.proof_nb H).1 ⟨_, w', _, κ₀, r.reaches_triv, rfl, hstep⟩
  | @next D₁ e t' w w₁ w' q q₁ q' B₁ N₁ B₂ N₂ x' e₁ _ ih =>
    rintro x rfl hl a κ ht hstep
    exact ih x' rfl (hl.proof_next hI hW hP H e₁) a κ ht hstep

end Dagger

theorem proof_psiNb_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {f : X → Tree S.R (Y ⊕ X)} {I : Finset 𝔸 → X → W → Prop}
    {D₀ : Finset 𝔸} (hf : FunSupports (↑D₀ : Set 𝔸) f)
    (H : ∀ D x h, D₀ ⊆ D → I D x h → Supports (↑D : Set 𝔸) (f x) ∧
      psiNb M (Y ⊕ X) D (f x) h ∧
      ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → I D' x' h')
    (D : Finset 𝔸) (x : X) (h : W) (hD₀ : D₀ ⊆ D) (hIx : I D x h) :
    psiNb M Y D (Tree.dagger f x) h := by
  intro g w hj
  have hl : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q),
      D ∪ supp w ⊆ D₁ → E.Named D₁ → Supports (↑D₁ : Set 𝔸) q → E.Fits w q →
      LoopAt I D₀ g E D₁ x w q :=
    fun E _ D₁ q hD hN hq hfit => ⟨D, h, hD₀, hIx, hj, hD, hN, hq, hfit⟩
  refine ⟨fun hfl => ?_, fun E _ D₁ q q' hD hN hq hfit B N t' h' r => ?_⟩
  · obtain ⟨B, t'', w'', a, κ, r, rfl, hstep⟩ := hfl.proof_runs_triv hE (D ∪ supp w) PUnit.unit
    have hl₀ := hl (Env.triv 𝔸 W) (D ∪ supp w) PUnit.unit subset_rfl (Env.triv_named _)
      (Env.triv_supports _ _) (Env.triv_fits _ _)
    exact (r.rounds hI hW hf (f x) (Tree.dagger_fix f x) (hl₀.proof_known H) hl₀.proof_sub).proof_not_faults hI hW
      hP H x rfl hl₀ a κ rfl hstep
  · have hl₁ := hl E D₁ q hD hN hq hfit
    exact (r.rounds hI hW hf (f x) (Tree.dagger_fix f x) (hl₁.proof_known H) hl₁.proof_sub).proof_ends hI hW hP hf
      H x rfl hl₁

theorem proof_segLaws_nb (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) : M.SegLaws (psiNb M) where
  safe := proof_psiNb_safe
  ret := proof_psiNb_ret
  frame := proof_psiNb_frame
  bind := proof_psiNb_bind hE hI hW hP
  dagger := proof_psiNb_dagger hE hI hW hP

end Machine

end SSA
