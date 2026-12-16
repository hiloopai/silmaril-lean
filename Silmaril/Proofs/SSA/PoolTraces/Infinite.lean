module

public import Silmaril.Proofs.SSA.PoolTraces.Boundary

/-! Adapt the proof by gated stages. A switch of continuations in any
thread can occur only after a marked move.

Based on Neel Krishnaswami’s *ssa-v2*, `lean/SSA/Thread/`,
`PoolLoopCong5`. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {J : Inv 𝔸 W Fml Y A} {s₀ sd : Finset 𝔸}
  {c c' : A → Tr 𝔸 Fml S (Y ⊕ A)} {t : 𝔸}

theorem infiniteStage (H : Progress M sem J s₀ sd c c')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {ρ' : Cfg 𝔸 S W Fml Y}
    (hB : Boundary M sem E J sd c c' u' D σ₁ x σc qc ρ')
    (hi : (sys M sem E).Inf (D, σc, qc)) :
    (sys M sem E).Inf u' ∨
      ∃ (s₁ s₂ s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸)
        (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A)) (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)
        (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
        (sys M sem E).Reach u' s₁ ∧ (sys M sem E).move s₁ true s₂ ∧
          (sys M sem E).Reach s₂ s₃ ∧
          Boundary M sem E J sd c c' s₃ D₂ σ₁₂ x₂ σc₂ qc₂ ρ'₂ ∧
          (sys M sem E).Inf (D₂, σc₂, qc₂) := by
  have hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q : E.Q,
      (fun _ : E.Q => False) q → (fun _ : E.Q => False) (π • q) := fun _ _ _ h => h
  -- the pool of `c`: up to the first marked move, a run of the first pool with `n` rounds
  obtain ⟨u₁, u₂, hr, hm, hi₂⟩ := hi.unfold
  obtain ⟨n, hn⟩ := hB.prefix H (fun _ => False) false hr
  obtain ⟨D₁, τ₁, x₁, b₁, hrτ, hR₁⟩ := hn n le_rfl
  obtain ⟨bm, ⟨D₂, τ₂, x₂⟩, hv₂, hbm, hR₂⟩ := (resume_split H.hW).move _ _ _ _ hR₁ hm
  obtain rfl : bm = true := hbm rfl
  have hmG : (sys M sem (E.loop M sem c fun _ => False)).move (D₁, τ₁, (x₁, b₁)) true
      (D₂, τ₂, (x₂, true)) := by
    have h := gate_m (M := M) (sem := sem) (d := Tree.go c) (F := fun _ : E.Q => False)
      (ok := fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => (fun _ : E.Q => False) x.2.2)
      b₁ hv₂
    rwa [Bool.or_true] at h
  have hiR : (sys M sem (E.resume M sem (Tree.go c) fun _ => False)).Inf (D₂, τ₂, x₂) :=
    inf_resume_iff.2 (Sys3.inf_apart_false_iff.2 ((resume_split H.hW).inf hR₂ hi₂))
  have hiG : (sys M sem (E.loop M sem c fun _ => False)).Inf (D₂, τ₂, (x₂, true)) :=
    (gate_open _).inf rfl hiR
  have hinf : (sys M sem (E.loop M sem c fun _ => False)).Inf
      (D, mapLive (unroll c n) σ₁, (x, false)) :=
    Sys.Inf.of_reach hrτ (Sys.Inf.of_move hmG hiG)
  -- the rounds of `c'`
  have hinf' : (sys M sem (E.loop M sem c fun _ => False)).Inf
      (D, mapLive (unroll c' n) σ₁, (x, false)) :=
    (hB.poolLe H hF n false).infs hinf
  rcases (gate_agree (M := M) (sem := sem) (E := E) (d := Tree.go c) (d' := Tree.go c')
    (fun _ => rfl) (fun _ => False)
    (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => (fun _ : E.Q => False) x.2.2)).inf hinf'
    with hV | ⟨⟨Dw, σw, xw, bw⟩, hUw, hVw, ⟨hfl, s, a', r', ho⟩, hUi⟩
  · -- no result on the right is taken: the run is one of the pool of `c'`
    left
    have h1 := (gate_sim (M := M) (sem := sem)
      (E₀ := E.resume M sem (Tree.go c') fun _ => False) _).inf rfl hV
    exact (resume_merge H.hW H.hM).inf (hB.right_brel n)
      (Sys3.inf_apart_false_iff.1 (inf_resume_iff.1 h1))
  · -- a result on the right is in the outbox, after a marked move
    right
    obtain rfl : bw = true := hfl.resolve_right fun h => h
    obtain ⟨Dc, σc₀, qc₀, -, hDc, hK₀, hBc, hnext⟩ := hB.next H hF n hUw
    -- the pool of `c` has an infinite run from there
    have h1 := (gate_sim (M := M) (sem := sem)
      (E₀ := E.resume M sem (Tree.go c) fun _ => False) _).inf rfl hUi
    have hic : (sys M sem E).Inf (Dc, σc₀, qc₀) :=
      (resume_merge H.hW H.hM).inf hBc (Sys3.inf_apart_false_iff.1 (inf_resume_iff.1 h1))
    have hic' : (sys M sem E).Inf (Dw, σc₀, qc₀) :=
      (more_sim H.hW H.hE H.hsem hK₀.env Dw).inf (moreRel_one hK₀ hDc) hic
    -- the pool of `c'` has the run, with a marked move
    obtain ⟨m₁, m₂, hr1, hmm, hr2⟩ := gate_marked hVw rfl rfl
    obtain ⟨s₁, hs₁, hB₁⟩ :=
      (resume_merge H.hW H.hM).reach (hB.right_brel n) (reach_resume_iff.1 hr1)
    have hmm' : (W3r M sem E (Tree.go c')).m m₁ true m₂ := by
      rw [sys_resume] at hmm
      have h2 : ((W3r M sem E (Tree.go c')).b m₁ m₂ ∧ (true = true → False)) ∨
          (W3r M sem E (Tree.go c')).m m₁ true m₂ := hmm
      exact h2.resolve_left fun h' => h'.2 rfl
    obtain ⟨bm', s₂, hs₂, hbm', hB₂⟩ := (resume_merge H.hW H.hM).move _ _ _ _ hB₁ hmm'
    obtain rfl : bm' = true := hbm' rfl
    obtain ⟨s₃, hs₃, hB₃⟩ := (resume_merge H.hW H.hM).reach hB₂ (reach_resume_iff.1 hr2)
    obtain ⟨τ, ρ'₀, hBd⟩ := hnext s₃ hB₃
    exact ⟨s₁, s₂, s₃, Dw, _, xw, σc₀, qc₀, ρ'₀, hs₁, hs₂, hs₃, hBd, hic'⟩

/-- **(P4), loops, the infinite traces.**  With the hypotheses of the congruence, if the pool of the
one thread `c† a`, at a part of the invariant, has a run with infinitely many marked moves beside an
environment with names, so has the pool of `c'† a`. -/
theorem infiniteContexts (H : Progress M sem J s₀ sd c c') {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) {Sp : Stops 𝔸 W Fml}
    (hm : (windows M sem J).ok Sp D (Tree.ret (.inr a)) p)
    (hSp : StopOk sem Sp o) (hmon : Monotone Sp)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' a) p o) q := by
  obtain ⟨σ₁, x, ρ', hB⟩ := Boundary.start H hsd ha hm hSp hmon hK hF
  show (sys M sem E).Inf (D, Cfg.one T t (Tree.dagger c' a) p o, q)
  refine ⟨fun s => (sys M sem E).Inf s ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A))
      (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)
      (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
      (sys M sem E).Reach s s₃ ∧ Boundary M sem E J sd c c' s₃ D₂ σ₁₂ x₂ σc₂ qc₂ ρ'₂ ∧
        (sys M sem E).Inf (D₂, σc₂, qc₂),
    Or.inr ⟨_, _, _, _, _, _, _, Sys.Reach.refl _, hB, hi⟩, ?_⟩
  rintro s (hs | ⟨s₃, D₂, σ₁₂, x₂, σc₂, qc₂, ρ'₂, hr, hB₂, hi₂⟩)
  · obtain ⟨s₁, s₂, h1, h2, h3⟩ := hs.unfold
    exact ⟨s₁, s₂, h1, h2, Or.inl h3⟩
  · rcases infiniteStage H hB₂ hi₂ with
      hs | ⟨s₁, s₂, s₃', D₃, σ₁₃, x₃, σc₃, qc₃, ρ'₃, h1, h2, h3, hB₃, hi₃⟩
    · obtain ⟨s₁, s₂, h1, h2, h3⟩ := hs.unfold
      exact ⟨s₁, s₂, hr.trans h1, h2, Or.inl h3⟩
    · exact ⟨s₁, s₂, hr.trans h1, h2,
        Or.inr ⟨s₃', _, _, _, _, _, _, h3, hB₃, hi₃⟩⟩

end SSA.Pool.PoolTraces.Proofs
