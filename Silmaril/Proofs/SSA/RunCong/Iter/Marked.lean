module

public import Silmaril.SSA.RunCong.Iter.Defs
import Silmaril.Proofs.SSA.RunCong.Iter.Gate
import Silmaril.Proofs.SSA.RunCong.Iter.Boundary

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.15 row 2,
`212a869c4e9041f8e76f2ae708ad5dfabe25f039`. See `NOTICES/KrishnaswamiSSA`.
Silmaril, 2026-12-17. Adapt Krishnaswami's marked-move coinduction
in SC `PoolLoopCong5` to common feedback under run validity.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

namespace Iter.Proofs

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}
  {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {a : A} {p g₁ : Part 𝔸 W Fml}

/-- Either the comparison already yields an infinite marked run, or
the target makes a marked move before the next boundary. -/
private theorem marked_stage (H : RoundsHyp M sem J sd c c')
    (hB : BdrySound M sem E J J sd c' id id t D_R D σ q a a p)
    (hi : (sys M sem E).Inf (D, σ.setThr t (Tree.dagger c a) p, q)) :
    (sys M sem E).Inf (D_R, σ, q) ∨
      ∃ (s₁ s₂ s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (a₂ : A) (p₂ : Part 𝔸 W Fml),
        (sys M sem E).Reach (D_R, σ, q) s₁ ∧ (sys M sem E).move s₁ true s₂ ∧
          (sys M sem E).Reach s₂ s₃ ∧
          BdrySound M sem E J J sd c' id id t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ a₂ p₂ ∧
          (sys M sem E).Inf (D₂, s₃.2.1.setThr t (Tree.dagger c a₂) p₂, s₃.2.2) := by
  have hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q : E.Q,
      (fun _ : E.Q => False) q → (fun _ : E.Q => False) (π • q) := fun _ _ _ h => h
  obtain ⟨g₁, hside⟩ := split_sideD16 hB.thr hB.fits
  -- Keep the gate closed until the first mark.
  obtain ⟨u₁, u₂, hr, hm, hi₂⟩ := hi.unfold
  obtain ⟨ℓ, hℓ⟩ := split_prefix H hB hF hside false hr
  obtain ⟨n, m, hn, _, hle⟩ := H.rounds D a p hB.base hB.supL hB.memL ℓ
  obtain ⟨D₁, τ₁, x₁, b₁, hrτ, hR₁⟩ := hℓ n hn
  obtain ⟨bm, ⟨D₂, τ₂, x₂⟩, hv₂, hbm, hR₂⟩ := (resume_split_sound H.hW).move _ _ _ _ hR₁ hm
  obtain rfl : bm = true := hbm rfl
  have hmG : (sys M sem (E.loop M sem c fun _ => False)).move (D₁, τ₁, (x₁, b₁)) true
      (D₂, τ₂, (x₂, true)) := by
    have h := gate_m (M := M) (sem := sem) (d := Tree.go c) (F := fun _ : E.Q => False)
      (ok := fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => (fun _ : E.Q => False) x.2.2)
      b₁ hv₂
    rwa [Bool.or_true] at h
  have hiR : (sys M sem (E.resume M sem (Tree.go c) fun _ => False)).Inf (D₂, τ₂, x₂) :=
    inf_resume_iff.2 (Sys3.inf_apart_false_iff.2 ((resume_split_sound H.hW).inf hR₂ hi₂))
  have hiG : (sys M sem (E.loop M sem c fun _ => False)).Inf (D₂, τ₂, (x₂, true)) :=
    (gate_open _).inf rfl hiR
  have hinf : (sys M sem (E.loop M sem c fun _ => False)).Inf
      (D, Cfg.one σ.toTbl t (Tree.rounds c n a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), false)) :=
    Sys.Inf.of_reach hrτ (Sys.Inf.of_move hmG hiG)
  have hinf' := (transfer H hB hF hside hle false).infs hinf
  rcases inf_both (loops_agree (c := c) (c' := c')) hinf' with hV | ⟨w₁, acc, w₂, ⟨hUw, hVw⟩, hmv, hTk, hUi⟩
  · left
    have h1 := (gate_sim (M := M) (sem := sem)
      (E₀ := E.resume M sem (Tree.go c') fun _ => False) _).inf rfl hV
    exact (resume_merge H.hW H.hM).inf (hB.brelR hside m)
      (Sys3.inf_apart_false_iff.1 (inf_resume_iff.1 h1))
  · right
    have hflw : w₁.2.2.2 = true := by
      obtain ⟨s, b', r', u, g', -, -, hfl, -⟩ := hTk
      exact hfl.resolve_right fun h => h
    obtain ⟨m₁, m₂, hr1, hmm, hr2⟩ := gate_marked hVw rfl hflw
    obtain ⟨s₁, hs₁, hB₁⟩ :=
      (resume_merge H.hW H.hM).reach (hB.brelR hside m) (reach_resume_iff.1 hr1)
    have hmm' : (W3r M sem E (Tree.go c')).m m₁ true m₂ := by
      rw [sys_resume] at hmm
      have h2 : ((W3r M sem E (Tree.go c')).b m₁ m₂ ∧ (true = true → False)) ∨
          (W3r M sem E (Tree.go c')).m m₁ true m₂ := hmm
      exact h2.resolve_left fun h' => h'.2 rfl
    obtain ⟨bm', s₂, hs₂, hbm', hB₂⟩ := (resume_merge H.hW H.hM).move _ _ _ _ hB₁ hmm'
    obtain rfl : bm' = true := hbm' rfl
    obtain ⟨s₃, hs₃, hB₃⟩ := (resume_merge H.hW H.hM).reach hB₂ (reach_resume_iff.1 hr2)
    obtain ⟨a₂, r', -, -, -, hBd, hBR, hKg⟩ := take H hB hF hside m hUw hmv hTk hB₃
      ((hs₁.trans (Sys.Reach.move hs₂)).trans hs₃)
    have hVi := (loops_after_take (c := c) (c' := c')).inf ⟨rfl, hKg⟩ hUi
    have h1 := (gate_sim (M := M) (sem := sem)
      (E₀ := E.resume M sem (Tree.go c') fun _ => False) _).inf rfl hVi
    exact ⟨s₁, s₂, s₃, w₂.1, a₂, r', hs₁, hs₂, hs₃, hBd,
      (resume_merge H.hW H.hM).inf hBR (Sys3.inf_apart_false_iff.1 (inf_resume_iff.1 h1))⟩

theorem marked (H : RoundsHyp M sem J sd c c') {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' a) p o) q := by
  have hB := start H hsd ha hm hK hF
  have hi' : (sys M sem E).Inf
      (D, (Cfg.one T t (Tree.dagger c' a) p o).setThr t (Tree.dagger c a) p, q) := by
    rw [Cfg.setThr_oneD16]
    exact hi
  show (sys M sem E).Inf (D, Cfg.one T t (Tree.dagger c' a) p o, q)
  refine ⟨fun s => (sys M sem E).Inf s ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (a₂ : A) (p₂ : Part 𝔸 W Fml),
      (sys M sem E).Reach s s₃ ∧ BdrySound M sem E J J sd c' id id t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ a₂ p₂ ∧
        (sys M sem E).Inf (D₂, s₃.2.1.setThr t (Tree.dagger c a₂) p₂, s₃.2.2),
    Or.inr ⟨_, _, _, _, Sys.Reach.refl _, hB, hi'⟩, ?_⟩
  rintro s (hs | ⟨s₃, D₂, a₂, p₂, hr, hB₂, hi₂⟩)
  · obtain ⟨s₁, s₂, h1, h2, h3⟩ := hs.unfold
    exact ⟨s₁, s₂, h1, h2, Or.inl h3⟩
  · rcases marked_stage H hB₂ hi₂ with
      hs | ⟨s₁, s₂, s₃', D₃, a₃, p₃, h1, h2, h3, hB₃, hi₃⟩
    · obtain ⟨s₁, s₂, h1, h2, h3⟩ := hs.unfold
      exact ⟨s₁, s₂, hr.trans h1, h2, Or.inl h3⟩
    · exact ⟨s₁, s₂, hr.trans h1, h2, Or.inr ⟨s₃', _, _, _, h3, hB₃, hi₃⟩⟩

end Iter.Proofs

end SSA.Pool
