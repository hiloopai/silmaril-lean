module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Take

/-!
# Progress by an actual marked move

Adapted from Krishnaswami’s `PoolLoopCong5`.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs

theorem inf_stage (H : Square M sem J J' sd c c' τ)
    (fresh : NoIsolation M sem J sd c τ) {D_R D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {a : A} {b : A'} {p : Part 𝔸 W Fml}
    (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
    (hi : (sys M sem E).Inf (D, σ.setThr t (Tree.dagger c a) p, q)) :
    (sys M sem E).Inf (D_R, σ, q) ∨
      ∃ (s₁ s₂ s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (a₂ : A) (b₂ : A')
        (p₂ : Part 𝔸 W Fml),
        (sys M sem E).Reach (D_R, σ, q) s₁ ∧ (sys M sem E).move s₁ true s₂ ∧
          (sys M sem E).Reach s₂ s₃ ∧
          BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ b₂ p₂ ∧
          (sys M sem E).Inf (D₂, s₃.2.1.setThr t (Tree.dagger c a₂) p₂, s₃.2.2) := by
  have hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q : E.Q,
      (fun _ : E.Q => False) q → (fun _ : E.Q => False) (π • q) := fun _ _ _ h => h
  obtain ⟨g₁, hside⟩ := split_sideD16 hB.thr hB.good.fits
  -- the pool of `c`: up to the first marked move, a run of the one thread with `n` rounds
  obtain ⟨u₁, u₂, hr, hm, hi₂⟩ := hi.unfold
  obtain ⟨n, hn⟩ := rounds_prefix H hB hside (fun _ => False) hr
  obtain ⟨D₁, τ₁, x₁, b₁, hrτ, hR₁⟩ := hn n le_rfl
  obtain ⟨bm, ⟨D₂, τ₂, x₂⟩, hv₂, hbm, hR₂⟩ := (resume_splitRev H.hW).move _ _ _ _ hR₁ hm
  obtain rfl : bm = true := hbm rfl
  have hmG : (sys M sem (E.loop M sem c fun _ => False)).move (D₁, τ₁, (x₁, b₁)) true
      (D₂, τ₂, (x₂, true)) := by
    have h := gate_m (M := M) (sem := sem) (d := Tree.go c) (F := fun _ : E.Q => False)
      (ok := fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => (fun _ : E.Q => False) x.2.2)
      b₁ hv₂
    rwa [Bool.or_true] at h
  have hiR : (sys M sem (E.resume M sem (Tree.go c) fun _ => False)).Inf (D₂, τ₂, x₂) :=
    inf_resume_iff.2 (Sys3.inf_apart_false_iff.2 ((resume_splitRev H.hW).inf hR₂ hi₂))
  have hiG : (sys M sem (E.loop M sem c fun _ => False)).Inf (D₂, τ₂, (x₂, true)) :=
    (gate_open _).inf rfl hiR
  have hinf : (sys M sem (E.loop M sem c fun _ => False)).Inf
      (D, Cfg.one σ.toTbl t (Tree.rounds c n a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), false)) :=
    Sys.Inf.of_reach hrτ (Sys.Inf.of_move hmG hiG)
  -- the rounds of `c'`, beside the environment that chooses
  obtain ⟨U, sub, cases⟩ := transfer H hB fresh hF (.inl rfl) hside n (.inl hinf)
  have hU := grow H hB sub
  rcases cases with same | ⟨w₁, acc, w₂, hVw, hmv, hTk, rest⟩
  · exact .inl ((resume_merge H.hW H.hM).inf (hU.brelR hside n) (goal_inf same))
  · -- a result on the right is taken, after a marked move
    right
    have hflw : w₁.2.2.2 = true := by
      obtain ⟨s, b', r', u, g', -, -, hfl, -⟩ := hTk
      exact hfl.resolve_right fun h => h
    -- the pool of `c'` has the run, with a marked move
    obtain ⟨m₁, m₂, hr1, hmm, hr2⟩ := gate_marked hVw rfl hflw
    obtain ⟨s₁, hs₁, hB₁⟩ :=
      (resume_merge H.hW H.hM).reach (hU.brelR hside n) (reach_resume_iff.1 hr1)
    have hmm' : (W3r M sem E (Tree.go c')).m m₁ true m₂ := by
      rw [sys_resume] at hmm
      have h2 : ((W3r M sem E (Tree.go c')).b m₁ m₂ ∧ (true = true → False)) ∨
          (W3r M sem E (Tree.go c')).m m₁ true m₂ := hmm
      exact h2.resolve_left fun h' => h'.2 rfl
    obtain ⟨bm', s₂, hs₂, hbm', hB₂⟩ := (resume_merge H.hW H.hM).move _ _ _ _ hB₁ hmm'
    obtain rfl : bm' = true := hbm' rfl
    obtain ⟨s₃, hs₃, hB₃⟩ := (resume_merge H.hW H.hM).reach hB₂ (reach_resume_iff.1 hr2)
    obtain ⟨a₂, b', r', -, -, -, hBd, hBR, hKg⟩ := take H hU hF hside n hVw hmv hTk hB₃
      ((hs₁.trans (Sys.Reach.move hs₂)).trans hs₃)
    -- from there the run is one of the pool with the loop of `c` at the state chosen
    exact ⟨s₁, s₂, s₃, w₂.1, a₂, b', r', hs₁, hs₂, hs₃, hBd,
      (resume_merge H.hW H.hM).inf hBR (goal_inf (rest hKg))⟩

theorem infs_loop (H : Square M sem J J' sd c c' τ)
    (fresh : NoIsolation M sem J sd c τ) {D : Finset 𝔸} {a : A} {b : A'}
    {p : Part 𝔸 W Fml} {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : τ a = b) (hmL : (a, p) ∈ Machine.namesPost J D) (hmR : (b, p) ∈ J' D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' b) p o) q := by
  have hB := start H hsd ha hb heq hmL hmR hK hF
  have hi' : (sys M sem E).Inf
      (D, (Cfg.one T t (Tree.dagger c' b) p o).setThr t (Tree.dagger c a) p, q) := by
    rw [Cfg.setThr_oneD16]
    exact hi
  show (sys M sem E).Inf (D, Cfg.one T t (Tree.dagger c' b) p o, q)
  refine ⟨fun s => (sys M sem E).Inf s ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (a₂ : A) (b₂ : A')
      (p₂ : Part 𝔸 W Fml),
      (sys M sem E).Reach s s₃ ∧ BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ b₂ p₂ ∧
        (sys M sem E).Inf (D₂, s₃.2.1.setThr t (Tree.dagger c a₂) p₂, s₃.2.2),
    Or.inr ⟨_, _, _, _, _, Sys.Reach.refl _, hB, hi'⟩, ?_⟩
  rintro s (hs | ⟨s₃, D₂, a₂, b₂, p₂, hr, hB₂, hi₂⟩)
  · obtain ⟨s₁, s₂, h1, h2, h3⟩ := hs.unfold
    exact ⟨s₁, s₂, h1, h2, Or.inl h3⟩
  · rcases inf_stage H fresh hB₂ hi₂ with
      hs | ⟨s₁, s₂, s₃', D₃, a₃, b₃, p₃, h1, h2, h3, hB₃, hi₃⟩
    · obtain ⟨s₁, s₂, h1, h2, h3⟩ := hs.unfold
      exact ⟨s₁, s₂, hr.trans h1, h2, Or.inl h3⟩
    · exact ⟨s₁, s₂, hr.trans h1, h2, Or.inr ⟨s₃', _, _, _, _, h3, hB₃, hi₃⟩⟩

end Proofs

end SSA.Pool.UniformSwap
