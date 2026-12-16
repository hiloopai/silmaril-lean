module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafe.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

variable (M : Machine 𝔸 S W)

variable {Fml : Type u} [Nominal 𝔸 Fml]
  (sem : Fml → Set (Part 𝔸 W Fml)) (Ψ : SegPred M)
  (gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop) {X : Type u} [Nominal 𝔸 X]

variable {M sem Ψ gen}

variable {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem PiSafeFRev.proof_mono {R R' : SafeRelD 𝔸 S W Fml X}
    (hR : ∀ Q Sp D c p, R Q Sp D c p → R' Q Sp D c p) (hF : M.PiSafeFRev sem Ψ gen R Q Sp D c p) :
    M.PiSafeFRev sem Ψ gen R' Q Sp D c p where
  sup := hF.sup
  seg := hF.seg
  exit := hF.exit
  node D' t h' hx := ⟨(hF.node D' t h' hx).1, (hF.node D' t h' hx).2.mono hR⟩

theorem PiSafeRev.proof_unfold (hs : M.PiSafeRev sem Ψ gen Q Sp D c p) :
    M.PiSafeFRev sem Ψ gen (M.PiSafeRev sem Ψ gen) Q Sp D c p := by
  obtain ⟨R, hR, hstep⟩ := hs
  exact (hstep _ _ _ _ _ hR).proof_mono fun Q Sp D c p h => ⟨R, h, hstep⟩

theorem PiSafeRev.proof_fold (h : M.PiSafeFRev sem Ψ gen (M.PiSafeRev sem Ψ gen) Q Sp D c p) :
    M.PiSafeRev sem Ψ gen Q Sp D c p :=
  ⟨fun Q Sp D c p => M.PiSafeFRev sem Ψ gen (M.PiSafeRev sem Ψ gen) Q Sp D c p, h,
    fun _ _ _ _ _ h => h.proof_mono fun _ _ _ _ _ h => h.proof_unfold⟩

theorem PiSafeRev.proof_coind (R : SafeRelD 𝔸 S W Fml X)
    (hstep : ∀ Q Sp D c p, R Q Sp D c p →
      M.PiSafeFRev sem Ψ gen (fun Q Sp D c p => R Q Sp D c p ∨ M.PiSafeRev sem Ψ gen Q Sp D c p)
        Q Sp D c p)
    (h : R Q Sp D c p) : M.PiSafeRev sem Ψ gen Q Sp D c p :=
  ⟨fun Q Sp D c p => R Q Sp D c p ∨ M.PiSafeRev sem Ψ gen Q Sp D c p, Or.inl h,
    fun Q Sp D c p h => h.elim (hstep Q Sp D c p) fun h =>
      h.proof_unfold.proof_mono fun _ _ _ _ _ h => Or.inr h⟩

theorem proof_piSafe_retRev {x : X} (hs : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hΨ : Ψ (Tree.End 𝔸 Fml S X) D (Tree.ret (Sum.inl x)) p.1) (hQ : (x, p) ∈ Q D) :
    M.PiSafeRev sem Ψ gen Q Sp D (Tree.ret x) p := by
  refine PiSafeRev.proof_fold ⟨hs, ?_, fun D' x' h' hx => ?_, fun D' t h' hx => ?_⟩
  · rw [Tree.cut_ret]
    exact hΨ
  · rw [Tree.cut_ret] at hx
    obtain ⟨e, rfl, rfl⟩ := hx.of_ret
    obtain rfl : x' = x := Sum.inl.inj e
    exact hQ
  · rw [Tree.cut_ret] at hx
    obtain ⟨e, -, -⟩ := hx.of_ret
    cases e

theorem proof_piSafe_thrRev {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hΨ : Ψ (Tree.End 𝔸 Fml S X) D
      (Tree.ret (Sum.inr (Tree.fs 𝔸 (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ)))) p.1)
    (hg : gen ⟨.inr k, v⟩ p)
    (hF : M.SafeDFRev sem (M.PiSafeRev sem Ψ gen) Q Sp D
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p) :
    M.PiSafeRev sem Ψ gen Q Sp D (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p := by
  refine PiSafeRev.proof_fold ⟨hF.sup, ?_, fun D' x' h' hx => ?_, fun D' t h' hx => ?_⟩
  · rw [Tree.cut_thr]
    exact hΨ
  · rw [Tree.cut_thr] at hx
    obtain ⟨e, -, -⟩ := hx.of_ret
    cases e
  · rw [Tree.cut_thr] at hx
    obtain ⟨e, rfl, rfl⟩ := hx.of_ret
    obtain rfl := Sum.inr.inj e
    rw [Tree.fs_val hF.sup]
    refine ⟨fun a κ' e' => ?_, hF⟩
    obtain rfl := Tree.node_act_inj e'
    exact hg

theorem proof_piSafe_thrFRev {c : Tree S.R X} (hs : Supports (↑D : Set 𝔸) c)
    (hΨ : Ψ (Tree.End 𝔸 Fml S X) D (Tree.bind c fun x => Tree.ret (Sum.inl x)) p.1)
    (hQ : ∀ D' x h', M.SegEnd D c p.1 D' x h' → (x, ((h', p.2) : Part 𝔸 W Fml)) ∈ Q D') :
    M.PiSafeRev sem Ψ gen Q Sp D (Tree.thrF c) p := by
  refine PiSafeRev.proof_fold ⟨Tree.thrF_supports hs, ?_, fun D' x' h' hx => ?_, fun D' t h' hx => ?_⟩
  · rw [Tree.cut_thrF]
    exact hΨ
  · rw [Tree.cut_thrF] at hx
    obtain ⟨D₁, x₁, h₁, h1, h2⟩ := hx.of_bind
    obtain ⟨e, rfl, rfl⟩ := h2.of_ret
    obtain rfl : x' = x₁ := Sum.inl.inj e
    exact hQ _ _ _ h1
  · rw [Tree.cut_thrF] at hx
    obtain ⟨D₁, x₁, h₁, h1, h2⟩ := hx.of_bind
    obtain ⟨e, -, -⟩ := h2.of_ret
    cases e

theorem PiSafeRev.proof_conseq (hs : M.PiSafeRev sem Ψ gen Q Sp D c p) (hQ : ∀ D, Q D ⊆ Q' D)
    (hS : ∀ D, Sp D ⊆ Sp' D) : M.PiSafeRev sem Ψ gen Q' Sp' D c p := by
  refine PiSafeRev.proof_coind (fun Q₁ Sp₁ D c p => ∃ Q₀ Sp₀, M.PiSafeRev sem Ψ gen Q₀ Sp₀ D c p ∧
    (∀ D, Q₀ D ⊆ Q₁ D) ∧ ∀ D, Sp₀ D ⊆ Sp₁ D) ?_ ⟨Q, Sp, hs, hQ, hS⟩
  rintro Q₁ Sp₁ D c p ⟨Q₀, Sp₀, hs, hQ, hS⟩
  have hF := hs.proof_unfold
  refine ⟨hF.sup, hF.seg, fun D' x h' hx => hQ _ (hF.exit D' x h' hx),
    fun D' t h' hx => ⟨(hF.node D' t h' hx).1, ?_⟩⟩
  have hn := (hF.node D' t h' hx).2
  obtain ⟨k, v, κ, e⟩ := hx.thr_of_cut hF.sup
  rw [e] at hn ⊢
  exact hn.node_map hn.sup (fun h => hS _ h)
    (fun _ _ _ _ h => Or.inl ⟨Q₀, Sp₀, h, hQ, hS⟩) (fun _ _ _ _ _ h => Or.inr h)

end Machine

end SSA
