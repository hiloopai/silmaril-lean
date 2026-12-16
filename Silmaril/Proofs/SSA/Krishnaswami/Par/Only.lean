module

public import Silmaril.SSA.Krishnaswami.Par.Only.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Only.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {X : Type u} [Nominal 𝔸 X]

section Sub

variable {M' M : Machine 𝔸 S W}

theorem Sub.proof_reaches_of (h : M'.Sub M) {c c' : Tree S.R X} {w w' : W}
    (hr : M.Reaches c w c' w') (hnf : ¬ M'.Faults c w) :
    M'.Reaches c w c' w' ∧ ¬ M'.Faults c' w' := by
  induction hr with
  | refl c w => exact ⟨Reaches.refl c w, hnf⟩
  | step hs _ ih =>
    have hs' := h.step_of hnf hs
    obtain ⟨h1, h2⟩ := ih (not_faults_step hnf hs')
    exact ⟨Reaches.step hs' h1, h2⟩

theorem Sub.proof_not_faults (h : M'.Sub M) {c : Tree S.R X} {w : W} (hnf : ¬ M'.Faults c w) :
    ¬ M.Faults c w := by
  rintro ⟨c', w', a, κ, hr, e, hn⟩
  obtain ⟨h1, h2⟩ := h.proof_reaches_of hr hnf
  refine h2 ⟨c', w', a, κ, Reaches.refl c' w', e, ?_⟩
  rcases h a w' with h3 | h3
  · exact h3
  · exact h3.trans hn

theorem Sub.proof_exits_of (h : M'.Sub M) {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (hx : M.Exits c w B x w') (hnf : ¬ M'.Faults c w) : M'.Exits c w B x w' := by
  induction hx with
  | ret x w => exact Exits.ret x w
  | step hs _ ih =>
    have hs' := h.step_of hnf hs
    exact Exits.step hs' (ih (not_faults_step hnf hs'))

theorem Sub.proof_diverges_of (h : M'.Sub M) {c : Tree S.R X} {w : W} (hd : M.Diverges c w)
    (hnf : ¬ M'.Faults c w) : M'.Diverges c w := by
  obtain ⟨D, hD, hstep⟩ := hd
  refine ⟨fun c w => D c w ∧ ¬ M'.Faults c w, ⟨hD, hnf⟩, ?_⟩
  rintro c w ⟨hc, hn⟩
  rcases hstep c w hc with rfl | ⟨B, c', w', hs, hD'⟩
  · exact Or.inl rfl
  · have hs' := h.step_of hn hs
    exact Or.inr ⟨B, c', w', hs', hD', not_faults_step hn hs'⟩

theorem Sub.proof_blocked_of (h : M'.Sub M) {c : Tree S.R X} {w : W} (hb : M.Blocked c w)
    (hnf : ¬ M'.Faults c w) : M'.Blocked c w := by
  obtain ⟨c', w', a, κ, hr, e, hO⟩ := hb
  obtain ⟨h1, h2⟩ := h.proof_reaches_of hr hnf
  have hn : M'.step a w' ≠ none := fun e' => h2 ⟨c', w', a, κ, Reaches.refl c' w', e, e'⟩
  exact ⟨c', w', a, κ, h1, e, (h.step_eq hn).trans hO⟩

end Sub

section Only

variable {M : Machine 𝔸 S W} {𝒜 : S.Act → Prop}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_only_step_of {a : S.Act} (h : 𝒜 a) (w : W) : (M.only 𝒜).step a w = M.step a w := by
  simp [only, h]

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_only_step_not {a : S.Act} (h : ¬ 𝒜 a) (w : W) : (M.only 𝒜).step a w = none := by
  simp [only, h]

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_only_mem {a : S.Act} {w : W} (h : (M.only 𝒜).step a w ≠ none) : 𝒜 a := by
  by_contra hn
  exact h (proof_only_step_not hn w)

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_only_sub (M : Machine 𝔸 S W) (𝒜 : S.Act → Prop) : (M.only 𝒜).Sub M := fun a w => by
  by_cases h : 𝒜 a
  · exact Or.inr (proof_only_step_of h w)
  · exact Or.inl (proof_only_step_not h w)

theorem proof_only_persAct (h : ∀ a, 𝒜 a → M.PersAct a) (a : S.Act) : (M.only 𝒜).PersAct a where
  safe h0 hj := by
    have ha := proof_only_mem h0
    rw [proof_only_step_of ha] at h0 ⊢
    exact (h a ha).safe h0 hj
  frame h0 hj hO := by
    have ha := proof_only_mem h0
    rw [proof_only_step_of ha] at h0 hO
    exact (h a ha).frame h0 hj hO
  move h0 hj hO hmem hsub hda hdw hj' hj₂ hj₂' hd := by
    have ha := proof_only_mem h0
    rw [proof_only_step_of ha] at h0 hO
    obtain ⟨O₂, h1, h2⟩ := (h a ha).move h0 hj hO hmem hsub hda hdw hj' hj₂ hj₂' hd
    exact ⟨O₂, (proof_only_step_of ha _).trans h1, h2⟩

theorem proof_only_localAct (h : ∀ a, 𝒜 a → M.LocalAct a) (a : S.Act) : (M.only 𝒜).LocalAct a where
  safe h0 hj := by
    have ha := proof_only_mem h0
    rw [proof_only_step_of ha] at h0 ⊢
    exact (h a ha).safe h0 hj
  frame h0 hj hO := by
    have ha := proof_only_mem h0
    rw [proof_only_step_of ha] at h0 hO
    exact (h a ha).frame h0 hj hO
  move h0 hj hO hmem hsub hda hdw hj' hj₂ hd := by
    have ha := proof_only_mem h0
    rw [proof_only_step_of ha] at h0 hO
    obtain ⟨w₂', O₂, h1, h2, h3⟩ := (h a ha).move h0 hj hO hmem hsub hda hdw hj' hj₂ hd
    exact ⟨w₂', O₂, h1, (proof_only_step_of ha _).trans h2, h3⟩

theorem proof_only_equivariant (hE : M.Equivariant) (h𝒜 : ∀ (π : FinPerm 𝔸) a, 𝒜 a → 𝒜 (π • a)) :
    (M.only 𝒜).Equivariant := fun π a w => by
  by_cases ha : 𝒜 a
  · rw [proof_only_step_of (h𝒜 π a ha), proof_only_step_of ha]
    exact hE π a w
  · have ha' : ¬ 𝒜 (π • a) := fun h' => ha (by
      have := h𝒜 π⁻¹ _ h'
      rwa [inv_smul_smul] at this)
    rw [proof_only_step_not ha', proof_only_step_not ha]
    rfl

theorem proof_only_noInvent (hI : M.NoInvent) : (M.only 𝒜).NoInvent := fun a w O hO => by
  have ha : 𝒜 a := proof_only_mem (by rw [hO]; exact Option.some_ne_none O)
  rw [proof_only_step_of ha] at hO
  exact hI a w O hO

theorem Safe.proof_only {I : Set W} {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸} {c : Tree S.R X}
    {h : W} (hA : Acts 𝒜 c) (hs : M.Safe I D c h Q) : (M.only 𝒜).Safe I D c h Q := by
  refine ⟨fun D c h => Acts 𝒜 c ∧ M.Safe I D c h Q, ⟨hA, hs⟩, ?_⟩
  rintro D c h ⟨hA, hs⟩
  obtain ⟨hsup, hret, hstep⟩ := hs.unfold
  refine ⟨hsup, hret, fun s hs' g w hsI hj hg => ?_⟩
  obtain ⟨hnf, hst⟩ := hstep s hs' g w hsI hj hg
  refine ⟨fun a κ e => ?_, fun B N c' w' hs₁ hd => ?_⟩
  · subst e
    rw [proof_only_step_of hA.node.1]
    exact hnf a κ rfl
  · obtain ⟨h', s', hs'', hI', hj', hg', hr⟩ := hst B N c' w' ((proof_only_sub M 𝒜).stepN hs₁) hd
    refine ⟨h', s', hs'', hI', hj', hg', ?_, hr⟩
    obtain ⟨a, κ, O, b, rfl, -, -, -, -, -, rfl, -⟩ := hs₁
    exact hA.node.2 b

end Only

end Machine

end SSA
