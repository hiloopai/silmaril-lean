module

public import Silmaril.SSA.Krishnaswami.Thread.TEqFrameRun.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqFrameRun.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

section Plus

variable {E : Env 𝔸 W} {f g h hf w : W}

open Classical in
omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Env.proof_plus_frame {q : E.Q} (hg : Join f (E.frame q) g) : (E.plus f).frame q = g := by
  show (if h : ∃ w, Join f (E.frame q) w then h.choose else emp) = g
  split_ifs with h
  · exact join_func h.choose_spec hg
  · exact (h ⟨g, hg⟩).elim

open Classical in
omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Env.proof_plus_frame_none {q : E.Q} (hex : ¬ ∃ w, Join f (E.frame q) w) :
    (E.plus f).frame q = emp := by
  show (if h : ∃ w, Join f (E.frame q) w then h.choose else emp) = emp
  split_ifs
  rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_plus_out {fr : W} (hg : Join f fr g) (hw : Join h g w) :
    ∃ y, Join h f y ∧ Join y fr w := by
  obtain ⟨y, h1, h2⟩ := join_assoc (join_comm hg) (join_comm hw)
  exact ⟨y, join_comm h1, join_comm h2⟩

theorem Env.Named.proof_plus [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G)
    (hfG : supp f ⊆ G) : (E.plus f).Named G where
  frame := fun π hπ (q : E.Q) => by
    have hfπ : π • f = f := smul_eq_of_fixes_supp fun a ha => hπ a (hfG ha)
    show (E.plus f).frame (π • q) = π • (E.plus f).frame q
    by_cases hex : ∃ w, Join f (E.frame q) w
    · obtain ⟨g, hg⟩ := hex
      have hg' : Join f (E.frame (π • q)) (π • g) := by
        have := NomSepAlg.join_smul π hg
        rwa [hfπ, ← hN.frame π hπ q] at this
      rw [Env.proof_plus_frame hg, Env.proof_plus_frame hg']
    · have hex' : ¬ ∃ w, Join f (E.frame (π • q)) w := fun ⟨w, hw⟩ => hex ⟨π⁻¹ • w, by
        have := NomSepAlg.join_smul π⁻¹ hw
        rwa [hN.frame π hπ q, inv_smul_smul, inv_smul_eq_iff.2 hfπ.symm] at this⟩
      rw [Env.proof_plus_frame_none hex, Env.proof_plus_frame_none hex', NomSepAlg.smul_emp]
  move := fun π hπ q N acc q' hm => ⟨hN.move π hπ q N acc q' hm.1, by
    have hfπ : π • f = f := smul_eq_of_fixes_supp fun a ha => hπ a (hfG ha)
    obtain ⟨w, hw⟩ := hm.2
    refine ⟨π • w, ?_⟩
    have := NomSepAlg.join_smul π hw
    rwa [hfπ, ← hN.frame π hπ q'] at this⟩
  made := fun s q N acc q' hs hq hm => hN.made s q N acc q' hs hq hm.1

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Env.proof_fits_plus {q : E.Q} (hj : Join h f hf) (hfit : E.Fits hf q) :
    (E.plus f).Fits h q ∧ ∃ g, Join f (E.frame q) g := by
  obtain ⟨w, hw⟩ := hfit
  obtain ⟨g, hg, hw'⟩ := join_assoc hj hw
  exact ⟨⟨w, by rw [Env.proof_plus_frame hg]; exact hw'⟩, g, hg⟩

end Plus

section Fin

variable {D D₁ B B' N sw sb : Finset 𝔸}

omit [Infinite 𝔸] in
private theorem fin_step (hD : D ⊆ D₁) (hww : sw ⊆ D₁) (hN : sb ⊆ D₁ ∪ sw ∪ B) :
    D ∪ sw ∪ sb ⊆ D₁ ∪ B := by
  intro a ha
  have h1 := @hD a
  have h2 := @hww a
  have h3 := @hN a
  simp only [Finset.mem_union] at ha h3 ⊢
  tauto

end Fin

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

theorem SafeD.proof_cut_step (hI : M.NoInvent) {D D₁ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {T T' : Tree S.R (Tree.End 𝔸 Fml S X)} {h g w w' : W} {τ : Tok 𝔸 Fml} {B : Finset 𝔸}
    (hs : M.SafeD sem Q Sp D c (h, τ)) (hT : Tree.cut c = T) (hst : M.Step T w B T' w')
    (hj : Join h g w) (hd : Disjoint B D₁) (hD : D ⊆ D₁) (hww : supp w ⊆ D₁)
    (hsup : Supports (↑D₁ : Set 𝔸) T) :
    ∃ (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (h₁ : W), Tree.cut c₁ = T' ∧ Join h₁ g w' ∧
      ∃ D', D' ⊆ D₁ ∪ B ∧ M.SafeD sem Q Sp D' c₁ (h₁, τ) := by
  have hs₀ := hst
  obtain ⟨a, κ₀, O, b, rfl, hO, hmem, hsub, hav, hdw, rfl⟩ := hs₀
  have hN := StepN.names_subset hI (⟨a, κ₀, O, b, rfl, hO, hmem, hsub, hav, hdw, rfl,
    rfl⟩ : M.StepN _ w B (supp (b, w')) (κ₀ b) w') hsup
  rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k₁, v, κ, rfl⟩ | ⟨k₁, v, κ, rfl⟩
  · rw [Tree.cut_bot] at hT
    exact (Tree.bot_ne_node _ _ hT).elim
  · rw [Tree.cut_ret] at hT
    exact (Tree.ret_ne_node _ _ _ hT).elim
  · rw [Tree.cut_node] at hT
    obtain rfl := Tree.node_act_inj hT
    obtain rfl := Tree.node_inj hT
    obtain ⟨h₂, hj₂, hR⟩ := (hs.unfold.base k₁ v κ rfl g w hj).2 B b w'
      ⟨O, hO, hmem, hsub, hdw⟩ (hd.mono_right hD)
    exact ⟨κ b, h₂, rfl, hj₂, _, fin_step hD hww hN, hR⟩
  · rw [Tree.cut_thr] at hT
    exact (Tree.ret_ne_node _ _ _ hT).elim

theorem SafeD.proof_aexits_unframe (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {f : W} {τ : Tok 𝔸 Fml} {D₁ : Finset 𝔸}
    {T : Tree S.R (Tree.End 𝔸 Fml S X)} {hf hf' : W} {q q'' : E.Q} {B N : Finset 𝔸}
    {z : Tree.End 𝔸 Fml S X} (e : M.AExits E D₁ T hf q B N z hf' q'') :
    ∀ {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W}, Tree.cut c = T →
      AKnown E D₁ T hf q → D ⊆ D₁ → Join h f hf → M.SafeD sem Q Sp D c (h, τ) →
      ∃ h', Join h' f hf' ∧ M.AExits (E.plus f) D₁ T h q B N z h' q'' := by
  induction e with
  | ret D₁ z hf q =>
    intro D c h _ _ _ hj _
    exact ⟨h, hj, AExits.ret _ _ _ _⟩
  | @step D₁ T T' hf hf₁ w w' hf'' q q'' B B' N z hjw hs hjw' hdis _ ih =>
    intro D c h hT k hD hj hsafe
    have k' := k.step hI hW hjw hs hjw'
    have hww : supp w ⊆ D₁ := by
      rw [hW _ _ _ hjw]
      exact Finset.union_subset k.part (k.env.supp_frame k.state)
    obtain ⟨g, hg, hw⟩ := join_assoc hj hjw
    obtain ⟨c₁, h₁, hT₁, hj₁, D', hD', hs₁⟩ := hsafe.proof_cut_step hI hT hs hw hdis hD hww k.tree
    obtain ⟨y, hy, hyw⟩ := proof_plus_out hg hj₁
    obtain rfl : y = hf₁ := join_cancel hyw hjw'
    obtain ⟨h', hj', ex⟩ := ih hT₁ k' hD' hy hs₁
    refine ⟨h', hj', AExits.step (E := E.plus f) (h' := h₁) ?_ hs ?_ hdis ex⟩
    · rw [Env.proof_plus_frame hg]
      exact hw
    · rw [Env.proof_plus_frame hg]
      exact hj₁
  | @move D₁ T hf w hf'' q q' q'' B N N' z acc hm hjw hdis hdh _ ih =>
    intro D c h hT k hD hj hsafe
    obtain ⟨g, hg, hw⟩ := join_assoc hj hjw
    obtain ⟨h', hj', ex⟩ := ih hT (k.move hm) (hD.trans Finset.subset_union_left) hj hsafe
    refine ⟨h', hj', AExits.move (E := E.plus f) (w := w) ⟨hm, g, hg⟩ ?_ hdis ?_ ex⟩
    · rw [Env.proof_plus_frame hg]
      exact hw
    · refine hdh.mono_right ?_
      rw [hW _ _ _ hj]
      exact Finset.subset_union_left

theorem proof_asys_unframe (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {f : W} {τ : Tok 𝔸 Fml} :
    Sys.Sim (M.asys E) (M.asys (E.plus f))
      (fun (s : Finset 𝔸 × Tree S.R (Tree.End 𝔸 Fml S X) × W × E.Q)
        (s' : Finset 𝔸 × Tree S.R (Tree.End 𝔸 Fml S X) × W × (E.plus f).Q) =>
        ∃ (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (h : W), Tree.cut c = s.2.1 ∧
          AKnown E s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ D ⊆ s.1 ∧ Join h f s.2.2.1 ∧
          M.SafeD sem Q Sp D c (h, τ) ∧ s' = (s.1, s.2.1, h, s.2.2.2)) where
  step := by
    rintro ⟨D₁, T, hf, q⟩ _ ⟨D₁', T', hf₁, q₁⟩ ⟨D, c, h, hT, k, hD, hj, hsafe, rfl⟩ hst
    dsimp only at hT k hD hj
    obtain ⟨w, B, w', hjw, hs, hjw', hdis, rfl, rfl⟩ := asys_step_iff.1 hst
    have k' := k.step hI hW hjw hs hjw'
    have hww : supp w ⊆ D₁ := by
      rw [hW _ _ _ hjw]
      exact Finset.union_subset k.part (k.env.supp_frame k.state)
    obtain ⟨g, hg, hw⟩ := join_assoc hj hjw
    obtain ⟨c₁, h₁, hT₁, hj₁, D', hD', hs₁⟩ := hsafe.proof_cut_step hI hT hs hw hdis hD hww k.tree
    obtain ⟨y, hy, hyw⟩ := proof_plus_out hg hj₁
    obtain rfl : y = hf₁ := join_cancel hyw hjw'
    refine ⟨(D₁ ∪ B, T', h₁, q₁), (asys_step_iff (E := E.plus f)).2
      ⟨w, B, w', ?_, hs, ?_, hdis, rfl, rfl⟩, D', c₁, h₁, hT₁, k', hD', hy, hs₁, rfl⟩
    · rw [Env.proof_plus_frame hg]
      exact hw
    · rw [Env.proof_plus_frame hg]
      exact hj₁
  move := by
    rintro ⟨D₁, T, hf, q⟩ _ acc ⟨D₁', T', hf₁, q'⟩ ⟨D, c, h, hT, k, hD, hj, hsafe, rfl⟩ hmv
    dsimp only at hT k hD hj
    obtain ⟨N, w, hm, hjw, hdis, hdh, rfl, rfl, rfl⟩ := asys_move_iff.1 hmv
    obtain ⟨g, hg, hw⟩ := join_assoc hj hjw
    refine ⟨acc, (D₁ ∪ N, T', h, q'), (asys_move_iff (E := E.plus f)).2
      ⟨N, w, ⟨hm, g, hg⟩, ?_, hdis, ?_, rfl, rfl, rfl⟩, id, D, c, h, hT, k.move hm,
      hD.trans Finset.subset_union_left, hj, hsafe, rfl⟩
    · rw [Env.proof_plus_frame hg]
      exact hw
    · refine hdh.mono_right ?_
      rw [hW _ _ _ hj]
      exact Finset.subset_union_left
  bot := by
    rintro s _ ⟨D, c, h, -, -, -, -, -, rfl⟩ hb
    exact hb

section Back

variable {Z : Type u} [Nominal 𝔸 Z]

theorem AExits.proof_plus_frame (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W} {f : W} {D : Finset 𝔸}
    {T : Tree S.R Z} {h h' : W} {q q'' : (E.plus f).Q} {B N : Finset 𝔸} {x : Z}
    (e : M.AExits (E.plus f) D T h q B N x h' q'') :
    ∀ {hf : W}, Join h f hf → (∃ g, Join f (E.frame q) g) → supp f ⊆ D →
      ∃ hf', Join h' f hf' ∧ M.AExits E D T hf q B N x hf' q'' := by
  induction e with
  | ret D x h q =>
    intro hf hj _ _
    exact ⟨hf, hj, AExits.ret _ _ _ _⟩
  | @step D T T' h h₁ w w' h'' q q'' B B' N x hjw hs hjw' hdis _ ih =>
    intro hf hj hdef hfD
    obtain ⟨g, hg⟩ := hdef
    rw [Env.proof_plus_frame hg] at hjw hjw'
    obtain ⟨y, hy, hyw⟩ := proof_plus_out hg hjw
    rw [join_func hy hj] at hyw
    obtain ⟨y₁, hy₁, hyw₁⟩ := proof_plus_out hg hjw'
    obtain ⟨hf', hj', ex⟩ := ih hy₁ ⟨g, hg⟩ (hfD.trans Finset.subset_union_left)
    exact ⟨hf', hj', AExits.step (E := E) hyw hs hyw₁ hdis ex⟩
  | @move D T h w h'' q q' q'' B N N' x acc hm hjw hdis hdh _ ih =>
    intro hf hj _ hfD
    obtain ⟨hm₁, g', hg'⟩ := hm
    rw [Env.proof_plus_frame hg'] at hjw
    obtain ⟨y, hy, hyw⟩ := proof_plus_out hg' hjw
    rw [join_func hy hj] at hyw
    obtain ⟨hf', hj', ex⟩ := ih hj ⟨g', hg'⟩ (hfD.trans Finset.subset_union_left)
    refine ⟨hf', hj', AExits.move (E := E) hm₁ hyw hdis ?_ ex⟩
    rw [hW _ _ _ hj]
    exact Finset.disjoint_union_right.2 ⟨hdh, hdis.mono_right hfD⟩

theorem proof_asys_plus_frame (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W} {f : W} :
    Sys.Sim (M.asys (E.plus f)) (M.asys E)
      (fun (s : Finset 𝔸 × Tree S.R Z × W × (E.plus f).Q)
        (s' : Finset 𝔸 × Tree S.R Z × W × E.Q) =>
        ∃ hf : W, Join s.2.2.1 f hf ∧ (∃ g, Join f (E.frame s.2.2.2) g) ∧ supp f ⊆ s.1 ∧
          s' = (s.1, s.2.1, hf, s.2.2.2)) where
  step := by
    rintro ⟨D, T, h, q⟩ _ ⟨D', T', h₁, q₁⟩ ⟨hf, hj, ⟨g, hg⟩, hfD, rfl⟩ hst
    dsimp only at hj hg hfD
    obtain ⟨w, B, w', hjw, hs, hjw', hdis, rfl, rfl⟩ := asys_step_iff.1 hst
    rw [Env.proof_plus_frame hg] at hjw hjw'
    obtain ⟨y, hy, hyw⟩ := proof_plus_out hg hjw
    rw [join_func hy hj] at hyw
    obtain ⟨y₁, hy₁, hyw₁⟩ := proof_plus_out hg hjw'
    exact ⟨(D ∪ B, T', y₁, q₁), (asys_step_iff (E := E)).2 ⟨w, B, w', hyw, hs, hyw₁, hdis, rfl, rfl⟩,
      y₁, hy₁, ⟨g, hg⟩, hfD.trans Finset.subset_union_left, rfl⟩
  move := by
    rintro ⟨D, T, h, q⟩ _ acc ⟨D', T', h₁, q'⟩ ⟨hf, hj, -, hfD, rfl⟩ hmv
    dsimp only at hj hfD
    obtain ⟨N, w, ⟨hm₁, g', hg'⟩, hjw, hdis, hdh, rfl, rfl, rfl⟩ := asys_move_iff.1 hmv
    rw [Env.proof_plus_frame hg'] at hjw
    obtain ⟨y, hy, hyw⟩ := proof_plus_out hg' hjw
    rw [join_func hy hj] at hyw
    refine ⟨acc, (D ∪ N, T', hf, q'), (asys_move_iff (E := E)).2
      ⟨N, w, hm₁, hyw, hdis, ?_, rfl, rfl, rfl⟩, id, hf, hj, ⟨g', hg'⟩,
      hfD.trans Finset.subset_union_left, rfl⟩
    rw [hW _ _ _ hj]
    exact Finset.disjoint_union_right.2 ⟨hdh, hdis.mono_right hfD⟩
  bot := by
    rintro s _ ⟨hf, -, -, -, rfl⟩ hb
    exact hb

end Back

theorem RelHalf.proof_cut_frame (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {ρ : Finset 𝔸 → Tree.End 𝔸 Fml S X → Tree.End 𝔸 Fml S X → W → Prop} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {h f hf : W} {τ : Tok 𝔸 Fml} (hj : Join h f hf)
    (hfD : supp f ⊆ D) (hh : supp h ⊆ D) (hs : M.SafeD sem Q Sp D c (h, τ))
    (hr : M.RelHalf ρ D (Tree.cut c) (Tree.cut c') h) :
    M.RelHalf (fun G e e' hf' => ∃ h', Join h' f hf' ∧ ρ G e e' h' ∧ D ⊆ G ∧ supp h' ⊆ G ∧
      ∃ D'', D'' ⊆ G ∧ EndSafe M sem Q Sp τ D'' e h') D (Tree.cut c) (Tree.cut c') hf := by
  refine ⟨fun E _ D₂ q hD₂ hN hq hfit B N e hf' q'' ex F => ?_,
    fun E _ D₂ q hD₂ hN hq hfit q' hcv => ?_, fun E _ D₂ q hD₂ hN hq hfit q' hdv => ?_,
    fun E _ D₂ q hD₂ hN hq hfit hi => ?_⟩
  all_goals
    obtain ⟨hfit', hdef⟩ := Env.proof_fits_plus hj hfit
    have hN' := hN.proof_plus (hfD.trans hD₂)
    have hsup := (Tree.supports_cut hs.supports).mono (Finset.coe_subset.2 hD₂)
    have hhf : supp hf ⊆ D₂ := by
      rw [hW _ _ _ hj]
      exact Finset.union_subset (hh.trans hD₂) (hfD.trans hD₂)
    have kn : AKnown E D₂ (Tree.cut c) hf q := ⟨hN, hsup, hhf, hq⟩
    have kn' : AKnown (E.plus f) D₂ (Tree.cut c) h q := ⟨hN', hsup, hh.trans hD₂, hq⟩
    have down := proof_asys_unframe (sem := sem) (Q := Q) (Sp := Sp) (τ := τ) (E := E) (f := f) hI hW
    have up := proof_asys_plus_frame (M := M) (Z := Tree.End 𝔸 Fml S X) (E := E) (f := f) hW
    have hR₀ : ∃ (D₀ : Finset 𝔸) (c₀ : Tree (thrSigF 𝔸 Fml S).R X) (h₀ : W),
        Tree.cut c₀ = Tree.cut c ∧ AKnown E D₂ (Tree.cut c) hf q ∧ D₀ ⊆ D₂ ∧ Join h₀ f hf ∧
          M.SafeD sem Q Sp D₀ c₀ (h₀, τ) ∧
          ((D₂, Tree.cut c, h, q) : Finset 𝔸 × Tree S.R (Tree.End 𝔸 Fml S X) × W × (E.plus f).Q) =
            (D₂, Tree.cut c, h₀, q) :=
      ⟨D, c, h, rfl, kn, hD₂, hj, hs, rfl⟩
    have hR₁ : ∃ hf₀ : W, Join h f hf₀ ∧ (∃ g, Join f (E.frame q) g) ∧ supp f ⊆ D₂ ∧
        ((D₂, Tree.cut c', hf, q) : Finset 𝔸 × Tree S.R (Tree.End 𝔸 Fml S X) × W × E.Q) =
          (D₂, Tree.cut c', hf₀, q) :=
      ⟨hf, hj, hdef, hfD.trans hD₂, rfl⟩
  · obtain ⟨h', hj', ex'⟩ := SafeD.proof_aexits_unframe hI hW ex rfl kn hD₂ hj hs
    obtain ⟨B', e', ex'', hfresh, hρ⟩ :=
      hr.exits (E.plus f) D₂ q hD₂ hN' hq hfit' B N e h' q'' ex' F
    obtain ⟨hf'', hj'', ex₃⟩ := ex''.proof_plus_frame hW hj hdef (hfD.trans hD₂)
    rw [join_func hj'' hj'] at ex₃
    obtain ⟨D'', hD'', -, ht⟩ := SafeD.aexits (τ := τ) hI hW ex' rfl kn' hD₂ hs
    exact ⟨B', e', ex₃, hfresh, h', hj', hρ,
      hD₂.trans (Finset.subset_union_left.trans Finset.subset_union_left),
      (ex'.known hI hW kn').part.trans ends_sub_left, D'', hD''.trans ends_sub_left, ht⟩
  · obtain ⟨D', c₁, h₁, r⟩ := hcv
    obtain ⟨v, hv, -, -, h₂, -, -, -, -, -, rfl⟩ := down.reach hR₀ r
    obtain ⟨D'', c₂, h₃, r'⟩ :=
      hr.covers (E.plus f) D₂ q hD₂ hN' hq hfit' q' ⟨_, _, _, hv⟩
    obtain ⟨v', hv', hf₀, -, -, -, rfl⟩ := up.reach hR₁ r'
    exact ⟨_, _, _, hv'⟩
  · obtain ⟨D', c₁, h₁, r, hd⟩ := hdv
    obtain ⟨v, hv, hRv⟩ := down.reach hR₀ r
    have hdv' := down.div hRv hd
    obtain ⟨-, -, h₂, -, -, -, -, -, rfl⟩ := hRv
    obtain ⟨D'', c₂, h₃, r', hd'⟩ :=
      hr.divAt (E.plus f) D₂ q hD₂ hN' hq hfit' q' ⟨_, _, _, hv, hdv'⟩
    obtain ⟨v', hv', hRv'⟩ := up.reach hR₁ r'
    have hd'' := up.div hRv' hd'
    obtain ⟨hf₀, -, -, -, rfl⟩ := hRv'
    exact ⟨_, _, _, hv', hd''⟩
  · exact up.inf hR₁ (hr.infs (E.plus f) D₂ q hD₂ hN' hq hfit' (down.inf hR₀ hi))

theorem RelNom.proof_cut_frame (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {ρ : Finset 𝔸 → Tree.End 𝔸 Fml S X → Tree.End 𝔸 Fml S X → W → Prop} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {h f hf : W} {τ : Tok 𝔸 Fml} (hj : Join h f hf)
    (hfD : supp f ⊆ D) (hh : supp h ⊆ D) (hs : M.SafeD sem Q Sp D c (h, τ))
    (hs' : M.SafeD sem Q Sp D c' (h, τ)) (hr : M.RelNom ρ D (Tree.cut c) (Tree.cut c') h) :
    M.RelNom (fun G e e' hf' => ∃ h', Join h' f hf' ∧ ρ G e e' h' ∧ D ⊆ G ∧ supp h' ⊆ G ∧
      ∃ D'', D'' ⊆ G ∧ (EndSafe M sem Q Sp τ D'' e h' ∨ EndSafe M sem Q Sp τ D'' e' h'))
      D (Tree.cut c) (Tree.cut c') hf :=
  ⟨(RelHalf.proof_cut_frame hI hW hj hfD hh hs hr.left).mono subset_rfl
      fun _ _ _ _ ⟨h', hj', hρ, hDG, hh', D'', hD'', ht⟩ =>
        ⟨h', hj', hρ, hDG, hh', D'', hD'', Or.inl ht⟩,
    (RelHalf.proof_cut_frame hI hW hj hfD hh hs' hr.right).mono subset_rfl
      fun _ _ _ _ ⟨h', hj', hρ, hDG, hh', D'', hD'', ht⟩ =>
        ⟨h', hj', hρ, hDG, hh', D'', hD'', Or.inr ht⟩⟩

end Machine

end SSA
