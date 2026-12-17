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

/-- Progress with a real external mark, or a complete target run. -/
abbrev Progress (_H : Square M sem J J' sd c c' τ) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (t : 𝔸) (D_R : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Y) (q : E.Q) : Prop :=
    (sys M sem E).Inf (D_R, σ, q) ∨
      ∃ (s₁ s₂ s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (a₂ : A) (b₂ : A')
        (p₂ : Part 𝔸 W Fml),
        (sys M sem E).Reach (D_R, σ, q) s₁ ∧ (sys M sem E).move s₁ true s₂ ∧
          (sys M sem E).Reach s₂ s₃ ∧
          BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t s₃.1 D₂ s₃.2.1 s₃.2.2 a₂ b₂ p₂ ∧
          (sys M sem E).Inf (D₂, s₃.2.1.setThr t (Tree.dagger c a₂) p₂, s₃.2.2)

/-- Every sufficiently long batch can postpone resumption until after a mark. -/
theorem inf_ready (H : Square M sem J J' sd c c' τ)
    (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    (hi : (sys M sem E).Inf (D, σ.setThr t (Tree.dagger c a) p, q)) :
    ∃ n, ∀ m ≥ n, (sys M sem (E.loop M sem c fun _ => False)).Inf
      (here E D σ t (Tree.rounds c m a) p g₁ q) := by
  -- the pool of `c`: up to the first marked move, a run of the one thread with `n` rounds
  obtain ⟨u₁, u₂, hr, hm, hi₂⟩ := hi.unfold
  obtain ⟨n, hn⟩ := rounds_prefix H hB hside (fun _ => False) hr
  refine ⟨n, ?_⟩
  intro m hmle
  obtain ⟨D₁, τ₁, x₁, b₁, hrτ, hR₁⟩ := hn m hmle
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
  exact Sys.Inf.of_reach hrτ (Sys.Inf.of_move hmG hiG)

/-- Read a raised gate flag back as an actual marked observer move. -/
theorem marked_reach (H : Square M sem J J' sd c c' τ)
    (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    {n : ℕ} {w₁ : GState S E A'}
    (hVw : (sys M sem (E.loop M sem c' fun _ => False)).Reach
      (here E D σ t (Tree.rounds c' n b) p g₁ q) w₁) (hflw : w₁.2.2.2 = true) :
    ∃ s₁ s₂ s₃, (sys M sem E).Reach (D_R, σ, q) s₁ ∧ (sys M sem E).move s₁ true s₂ ∧
      (sys M sem E).Reach s₂ s₃ ∧ BRel sem E (Tree.go c') (w₁.1, w₁.2.1, w₁.2.2.1) s₃ := by
  obtain ⟨m₁, m₂, hr1, hmm, hr2⟩ := gate_marked hVw rfl hflw
  obtain ⟨s₁, hs₁, hB₁⟩ :=
    (resume_merge H.hW H.hM).reach (hB.brelR hside n) (reach_resume_iff.1 hr1)
  have hmm' : (W3r M sem E (Tree.go c')).m m₁ true m₂ := by
    rw [sys_resume] at hmm
    have h2 : ((W3r M sem E (Tree.go c')).b m₁ m₂ ∧ (true = true → False)) ∨
        (W3r M sem E (Tree.go c')).m m₁ true m₂ := hmm
    exact h2.resolve_left fun h' => h'.2 rfl
  obtain ⟨bm', s₂, hs₂, hbm', hB₂⟩ := (resume_merge H.hW H.hM).move _ _ _ _ hB₁ hmm'
  obtain rfl : bm' = true := hbm' rfl
  obtain ⟨s₃, hs₃, hB₃⟩ := (resume_merge H.hW H.hM).reach hB₂ (reach_resume_iff.1 hr2)
  exact ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, hB₃⟩

theorem progress_of_guess (H : Square M sem J J' sd c c' τ)
    (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    {n : ℕ}
    (hi : Goal (fun _ => False) (sys M sem (Choose M sem E (Allowed J D τ) c τ fun _ => False))
      (here E D σ t (Tree.rounds c n a) p g₁ q)) : Progress H E t D_R σ q := by
  have hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q : E.Q,
      (fun _ : E.Q => False) q → (fun _ : E.Q => False) (π • q) := fun _ _ _ h => h
  rcases project_win H hB hF hside n hi with same | ⟨w₁, acc, w₂, hVw, hmv, hTk, rest⟩
  · exact .inl ((resume_merge H.hW H.hM).inf (hB.brelR hside n) (goal_inf same))
  · -- a result on the right is taken, after a marked move
    right
    have hflw : w₁.2.2.2 = true := by
      obtain ⟨s, b', r', u, g', -, -, hfl, -⟩ := hTk
      exact hfl.resolve_right fun h => h
    obtain ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, hB₃⟩ := marked_reach H hB hside hVw hflw
    obtain ⟨a₂, b', r', -, -, -, hBd, hBR, hKg⟩ := take H hB hF hside n hVw hmv hTk hB₃
      ((hs₁.trans (Sys.Reach.move hs₂)).trans hs₃)
    -- from there the run is one of the pool with the loop of `c` at the state chosen
    exact ⟨s₁, s₂, s₃, w₂.1, a₂, b', r', hs₁, hs₂, hs₃, hBd,
      (resume_merge H.hW H.hM).inf hBR (goal_inf (rest hKg))⟩

theorem inf_stage (H : Square M sem J J' sd c c' τ)
    (fresh : NoIsolation M sem J sd c τ) {D_R D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {a : A} {b : A'} {p : Part 𝔸 W Fml}
    (hB : BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)
    (hi : (sys M sem E).Inf (D, σ.setThr t (Tree.dagger c a) p, q)) : Progress H E t D_R σ q := by
  obtain ⟨g₁, hside⟩ := split_sideD16 hB.thr hB.good.fits
  obtain ⟨n, hn⟩ := inf_ready H hB hside hi
  obtain ⟨U, sub, win⟩ := reserve H fresh hB (fun _ _ _ h => h) (.inl rfl) hside n (.inl (hn n le_rfl))
  exact progress_of_guess H (grow H hB sub) hside win

theorem infs_of_progress (H : Square M sem J J' sd c c' τ)
    (advance : ∀ {D_R D σ q a b p},
      BdryD16 M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p →
      (sys M sem E).Inf (D, σ.setThr t (Tree.dagger c a) p, q) → Progress H E t D_R σ q)
    {D : Finset 𝔸} {a : A} {b : A'}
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
  · rcases advance hB₂ hi₂ with
      hs | ⟨s₁, s₂, s₃', D₃, a₃, b₃, p₃, h1, h2, h3, hB₃, hi₃⟩
    · obtain ⟨s₁, s₂, h1, h2, h3⟩ := hs.unfold
      exact ⟨s₁, s₂, hr.trans h1, h2, Or.inl h3⟩
    · exact ⟨s₁, s₂, hr.trans h1, h2, Or.inr ⟨s₃', _, _, _, _, h3, hB₃, hi₃⟩⟩

theorem infs_loop (H : Square M sem J J' sd c c' τ)
    (fresh : NoIsolation M sem J sd c τ) {D : Finset 𝔸} {a : A} {b : A'}
    {p : Part 𝔸 W Fml} {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : τ a = b) (hmL : (a, p) ∈ Machine.namesPost J D) (hmR : (b, p) ∈ J' D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' b) p o) q :=
  infs_of_progress H (inf_stage H fresh) hsd ha hb heq hmL hmR hK hF hi

end Proofs

end SSA.Pool.UniformSwap
