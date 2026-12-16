module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong5.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong4.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong5.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {t : 𝔸}

theorem proof_bdry_inf_stageRev (H : LoopHypRev M sem J sd c c')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A} {r : Part 𝔸 W Fml}
    {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {ρ' : Cfg 𝔸 S W Fml Y}
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ')
    (hi : (sys M sem E).Inf (D, σc, qc)) :
    (sys M sem E).Inf u' ∨
      ∃ (s₁ s₂ s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸)
        (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A)) (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (a₂ : A)
        (r₂ : Part 𝔸 W Fml) (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
        (sys M sem E).Reach u' s₁ ∧ (sys M sem E).move s₁ true s₂ ∧
          (sys M sem E).Reach s₂ s₃ ∧
          BdryAtRev M sem E J sd c c' t s₃ D₂ σ₁₂ x₂ a₂ r₂ σc₂ qc₂ ρ'₂ ∧
          (sys M sem E).Inf (D₂, σc₂, qc₂) := by
  have hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q : E.Q,
      (fun _ : E.Q => False) q → (fun _ : E.Q => False) (π • q) := fun _ _ _ h => h
  -- the pool of `c`: up to the first marked move, a run of the first pool with `n` rounds
  obtain ⟨u₁, u₂, hr, hm, hi₂⟩ := hi.unfold
  obtain ⟨n, hn⟩ := hB.prefix H (fun _ => False) false hr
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
      (D, σ₁.setThr t (Tree.rounds c n a) r, (x, false)) :=
    Sys.Inf.of_reach hrτ (Sys.Inf.of_move hmG hiG)
  -- the rounds of `c'`
  have hinf' : (sys M sem (E.loop M sem c fun _ => False)).Inf
      (D, σ₁.setThr t (Tree.rounds c' n a) r, (x, false)) :=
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
    obtain ⟨rfl, Dc, σc₀, qc₀, -, hDc, hK₀, hBc, hnext⟩ := hB.next H hF n hUw ho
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
    obtain ⟨ρ'₀, hBd⟩ := hnext s₃ hB₃
    exact ⟨s₁, s₂, s₃, Dw, _, xw, a', r', σc₀, qc₀, ρ'₀, hs₁, hs₂, hs₃, hBd, hic'⟩

theorem proof_infs_daggerRev (H : LoopHypRev M sem J sd c c') {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml}
    {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hi : Infs M sem E D (Cfg.one T t (Tree.dagger c a) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' a) p o) q := by
  obtain ⟨σ₁, x, ρ', hB⟩ := BdryAtRev.start H hsd ha hm hK hF
  show (sys M sem E).Inf (D, Cfg.one T t (Tree.dagger c' a) p o, q)
  refine ⟨fun s => (sys M sem E).Inf s ∨
    ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A))
      (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (a₂ : A) (r₂ : Part 𝔸 W Fml)
      (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
      (sys M sem E).Reach s s₃ ∧ BdryAtRev M sem E J sd c c' t s₃ D₂ σ₁₂ x₂ a₂ r₂ σc₂ qc₂ ρ'₂ ∧
        (sys M sem E).Inf (D₂, σc₂, qc₂),
    Or.inr ⟨_, _, _, _, _, _, _, _, _, Sys.Reach.refl _, hB, hi⟩, ?_⟩
  rintro s (hs | ⟨s₃, D₂, σ₁₂, x₂, a₂, r₂, σc₂, qc₂, ρ'₂, hr, hB₂, hi₂⟩)
  · obtain ⟨s₁, s₂, h1, h2, h3⟩ := hs.unfold
    exact ⟨s₁, s₂, h1, h2, Or.inl h3⟩
  · rcases proof_bdry_inf_stageRev H hB₂ hi₂ with
      hs | ⟨s₁, s₂, s₃', D₃, σ₁₃, x₃, a₃, r₃, σc₃, qc₃, ρ'₃, h1, h2, h3, hB₃, hi₃⟩
    · obtain ⟨s₁, s₂, h1, h2, h3⟩ := hs.unfold
      exact ⟨s₁, s₂, hr.trans h1, h2, Or.inl h3⟩
    · exact ⟨s₁, s₂, hr.trans h1, h2,
        Or.inr ⟨s₃', _, _, _, _, _, _, _, _, h3, hB₃, hi₃⟩⟩

end Pool

end SSA
