module

public import Silmaril.SSA.ExecGhost.Runs.Defs

/-!
# Bidirectional S12 for Krishnaswami's pool and scheduler

New Silmaril proofs. For fresh names we use the chain construction of
*ssa-v2*, lean/SSA/Thread/PoolClosed2.lean. See NOTICES/KrishnaswamiSSA.
-/

public section

namespace SSA.ExecGhost.Proofs

open Nom Machine Relation

variable {𝔸 W X : Type} {S : ActSig} [DecidableEq 𝔸] [Infinite 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [NomSepAlg 𝔸 W]
  {p : S.Kind → Kind} {M : Machine 𝔸 S W} {σ τ σ' τ' : St 𝔸 S X} {w w' : W}
local notation "State" => St 𝔸 S X

variable {R : St 𝔸 S X → St 𝔸 S X → W → Prop} {rank : St 𝔸 S X → St 𝔸 S X → ℕ}

/-- The target can prepare its next visible step before the source chooses
fresh names. Only unmatched source steps have to decrease the rank. -/
private structure Ready (M : Machine 𝔸 S W) (R : State → State → W → Prop)
    (rank : State → State → ℕ) (σ τ ν : State) (w : W) : Prop where
  finish : ∀ x, σ.Done x → ν.Done x
  fault : M.PoolFault σ w → M.PoolFault ν w
  stuck : M.PoolStuck σ w → M.PoolStuck ν w
  bot : ∀ i, σ.tree i = some ⊥ → ν.tree i = some ⊥
  step : ∀ {B σ' w'}, M.PoolStep σ w B σ' w' → Disjoint B (supp ν) →
    (∃ τ', M.PoolStep ν w B τ' w' ∧ R σ' τ' w') ∨
    (B = ∅ ∧ w' = w ∧ R σ' τ w ∧ rank σ' τ < rank σ τ)

private def Sim (p : S.Kind → Kind) (M : Machine 𝔸 S W) (R : State → State → W → Prop)
    (rank : State → State → ℕ) : Prop :=
  ∀ σ τ w, R σ τ w → ∃ ν, ReflTransGen (Silent p M w) τ ν ∧ Ready M R rank σ τ ν w

private def Paired (p : S.Kind → Kind) (M : Machine 𝔸 S W) (σ τ : State) (w : W) : Prop :=
  Link (Erases p) σ τ ∧ Valid p M σ w

private theorem eraseSim : Sim p M (Paired (X := X) p M) (weight p) := by
  rintro σ τ w ⟨L, hv⟩
  refine ⟨τ, .refl, done_of_erases L, erase_fault L hv, erase_stuck L hv,
    fun _ => bottom_of_erases L, ?_⟩
  intro B σ' w' hs hd
  rcases erase_step L hv hs hd with ⟨τ', hs', L'⟩ | ⟨rfl, rfl, he⟩
  · exact .inl ⟨τ', hs', L', valid_step hv hs⟩
  · obtain ⟨L', hr⟩ := erase_silent L he
    exact .inr ⟨rfl, rfl, ⟨L', valid_step hv hs⟩, hr⟩

private theorem liftSim : Sim p M (fun τ σ w => Paired (X := X) p M σ τ w) (fun _ _ => 0) := by
  rintro τ σ w ⟨L, hv⟩
  obtain ⟨ν, hp, hv', L', F⟩ := normalize L hv
  refine ⟨ν, hp, done_of_aligned F, lift_fault F, lift_stuck F,
    fun _ => bottom_of_aligned F, ?_⟩
  intro B τ' w' hs hd
  obtain ⟨σ', hs', L''⟩ := lift_aligned L' F hs hd
  exact .inl ⟨σ', hs', L'', valid_step hv' hs'⟩

private theorem prefixExits {B : Finset 𝔸} {x : X} (h : ReflTransGen (Silent p M w) σ τ)
    (hx : M.PoolExits τ w B x w') : M.PoolExits σ w B x w' := by
  induction h with
  | refl => exact hx
  | tail _ hs ih => exact ih (by simpa using PoolExits.step (silent_step hs) hx)

private theorem prefixReaches (h : ReflTransGen (Silent p M w) σ τ)
    (hr : M.PoolReaches τ w τ' w') : M.PoolReaches σ w τ' w' := by
  induction h with
  | refl => exact hr
  | tail _ hs ih => exact ih (.step (silent_step hs) hr)

private theorem simExits (hE : M.Equivariant) (sim : Sim (X := X) p M R rank) (h : R σ τ w)
    {o : Res 𝔸 (X × W)} (hx : M.withSched.ExitsTo (run σ) w o) :
    M.withSched.ExitsTo (run τ) w o := by
  obtain ⟨B, x, v, hRun, hEq⟩ := (exitsTo_run_iff hE).mp hx
  let Rel (s : State) (w : W) (a : State × State × W) :=
    w = a.2.2 ∧ ReflTransGen (Silent p M w) a.1 a.2.1 ∧ Ready M R rank s a.1 a.2.1 w
  let T (a : State × State × W) (B : Finset 𝔸) (b : State × State × W) :=
    ∀ C x v, M.PoolExits b.1 b.2.2 C x v → M.PoolExits a.1 a.2.2 (B ∪ C) x v
  have advance : ∀ s w a B s' w', Rel s w a → M.PoolStep s w B s' w' →
      Disjoint B (supp a.2.1) → ∃ a', T a B a' ∧ Rel s' w' a' := by
    rintro s w ⟨t, ν, _⟩ B s' w' ⟨rfl, hp, hr⟩ hs hd
    rcases hr.step hs hd with ⟨t', hs', h'⟩ | ⟨rfl, hw, h', _⟩
    · obtain ⟨ν', hp', hr'⟩ := sim _ _ _ h'
      exact ⟨(t', ν', w'), fun _ _ _ e => prefixExits hp (.step hs' e), rfl, hp', hr'⟩
    · subst w'
      obtain ⟨ν', hp', hr'⟩ := sim _ _ _ h'
      exact ⟨(t, ν', _), fun _ _ _ e => by simpa using e, rfl, hp', hr'⟩
  have chain : ∀ {a b B}, Chain T a B b → T a B b := by
    intro a b B hc
    induction hc with
    | refl => exact fun _ _ _ e => by simpa using e
    | step ht _ ih => exact fun _ _ _ e => by rw [Finset.union_assoc]; exact ht _ _ _ (ih _ _ _ e)
  obtain ⟨ν, hp, hr⟩ := sim _ _ _ h
  obtain ⟨C, y, u, s, a, hc, ⟨he, hp', hr'⟩, hy, eq⟩ :=
    hRun.chain hE Rel (fun a => supp a.2.1) T advance (a := (τ, ν, w)) ⟨rfl, hp, hr⟩
  have ey := prefixExits hp' (PoolExits.done (M := M) (hr'.finish _ hy))
  have e := chain hc ∅ y u (he ▸ ey)
  exact (exitsTo_run_iff hE).mpr ⟨C, y, u, by simpa using e, hEq.trans eq⟩

/-- Rename only when the fresh names of a source step intersect the
support of the prepared target. The accumulated permutation also acts
on the endpoint of the finite path. -/
private theorem simReach (hE : M.Equivariant) (sim : Sim p M R rank)
    (hr : M.PoolReaches σ w σ' w') (h : R σ τ w) :
    ∃ (π : FinPerm 𝔸) (τ' : State), M.PoolReaches τ w τ' (π • w') ∧ R (π • σ') τ' (π • w') := by
  suffices go : ∀ (ρ : FinPerm 𝔸) (τ : State), R (ρ • σ) τ (ρ • w) →
      ∃ (π : FinPerm 𝔸) (τ' : State), M.PoolReaches τ (ρ • w) τ' (π • w') ∧ R (π • σ') τ' (π • w') by
    simpa using go 1 τ (by simpa using h)
  clear h
  induction hr with
  | refl => exact fun ρ τ h => ⟨ρ, τ, .refl _ _, h⟩
  | @step s s' _ v v' _ B hs _ ih =>
    intro ρ τ h
    obtain ⟨ν, hp, hv⟩ := sim _ _ _ h
    have hs₁ := hs.smul hE ρ
    let F : Finset 𝔸 := supp ν ∪ supp (ρ • s) ∪ supp (ρ • v)
    obtain ⟨α, fix, hd⟩ := exists_fresh_swap (B.map ρ.toEmbedding) F
    have hf : ∀ b ∈ F, b ∉ B.map ρ.toEmbedding → α b = b :=
      fun b hb hn => fix b hn (fun ha => Finset.disjoint_left.mp hd ha hb)
    have es : α • (ρ • s) = ρ • s := smul_eq_of_fixes_supp fun b hb =>
      hf b (by simp [F, hb]) fun ha => Finset.disjoint_left.mp hs₁.disjoint_st ha hb
    have ev : α • (ρ • v) = ρ • v := smul_eq_of_fixes_supp fun b hb =>
      hf b (by simp [F, hb]) fun ha => Finset.disjoint_left.mp hs₁.disjoint_w ha hb
    have hs₂ := hs₁.smul hE α
    rw [es, ev, ← mul_smul, ← mul_smul] at hs₂
    rcases hv.step hs₂ (hd.mono_right fun b hb => by simp [F, hb]) with
      ⟨t', ht, h'⟩ | ⟨_, eq, h', _⟩
    · obtain ⟨π, u, hr', hu⟩ := ih (α * ρ) t' h'
      exact ⟨π, u, prefixReaches hp (.step ht hr'), hu⟩
    · obtain ⟨π, u, hr', hu⟩ := ih (α * ρ) τ (by rw [eq]; exact h')
      exact ⟨π, u, eq ▸ hr', hu⟩

private theorem transReach (hr : M.PoolReaches σ w τ w') {v : W}
    (hs : M.PoolReaches τ w' τ' v) : M.PoolReaches σ w τ' v := by
  induction hr with
  | refl => exact hs
  | step e _ ih => exact .step e (ih hs)

private theorem simFaults (hE : M.Equivariant) (sim : Sim p M R rank) (h : R σ τ w)
    (hf : M.PoolFaults σ w) : M.PoolFaults τ w := by
  obtain ⟨s, v, hr, hf⟩ := hf
  obtain ⟨π, t, hs, h'⟩ := simReach hE sim hr h
  obtain ⟨ν, hp, hv⟩ := sim _ _ _ h'
  have hf' := (body_faults_iff.mpr hf).smul (withSched_equivariant hE) π
  rw [smul_body] at hf'
  exact ⟨_, _, transReach hs (prefixReaches hp (.refl _ _)), hv.fault (body_faults_iff.mp hf')⟩

private theorem simDeadlocks (hE : M.Equivariant) (sim : Sim p M R rank) (h : R σ τ w)
    (hf : M.PoolDeadlocks σ w) : M.PoolDeadlocks τ w := by
  obtain ⟨s, v, hr, hf⟩ := hf
  obtain ⟨π, t, hs, h'⟩ := simReach hE sim hr h
  obtain ⟨ν, hp, hv⟩ := sim _ _ _ h'
  have hf' := (body_blocked_iff.mpr hf).smul (withSched_equivariant hE) π
  rw [smul_body] at hf'
  exact ⟨_, _, transReach hs (prefixReaches hp (.refl _ _)), hv.stuck (body_blocked_iff.mp hf')⟩

private theorem simDiverges (hE : M.Equivariant) (sim : Sim p M R rank) (h : R σ τ w)
    (hd : M.withSched.Diverges (run σ) w) : M.withSched.Diverges (run τ) w := by
  let live (t : State) (v : W) := ∃ s, R s t v ∧ M.withSched.Diverges (run s) v
  let next (t : State) (v : W) := (∃ i, t.tree i = some ⊥) ∨
    ∃ B u v', M.PoolStep t v B u v' ∧ live u v'
  let pending (t : State) (v : W) := ∃ u v', M.PoolReaches t v u v' ∧ next u v'
  have progress : ∀ t v, live t v → pending t v := by
    rintro t v ⟨s, hst, hs⟩
    generalize he : rank s t = n
    induction n using Nat.strong_induction_on generalizing s with
    | ind n ih =>
      obtain ⟨ν, hp, hv⟩ := sim _ _ _ hst
      rcases diverges_run_step hE hs (supp ν) with ⟨i, hb⟩ | ⟨B, s', v', e, fresh, hs'⟩
      · exact ⟨ν, v, prefixReaches hp (.refl _ _), .inl ⟨i, hv.bot i hb⟩⟩
      · rcases hv.step e fresh with ⟨t', e', h'⟩ | ⟨_, eq, h', dec⟩
        · exact ⟨ν, v, prefixReaches hp (.refl _ _), .inr ⟨B, t', v', e', s', h', hs'⟩⟩
        · subst v'
          exact ih _ (he ▸ dec) s' h' hs' rfl
  apply diverges_of_poolDiverges hE
  refine ⟨pending, progress τ w ⟨σ, h, hd⟩, ?_⟩
  rintro t v ⟨u, v', hr, hn⟩
  cases hr with
  | refl =>
    rcases hn with hb | ⟨B, u, v', e, h'⟩
    · exact .inl hb
    · exact .inr ⟨B, u, v', e, progress _ _ h'⟩
  | step e rest => exact .inr ⟨_, _, _, e, _, _, rest, hn⟩

/-- Every reachable source state projects, up to fresh names, to a
reachable state with the same physical state and lock table. -/
theorem erase_reaches (hE : M.Equivariant) (L : Link (Erases p) σ τ) (hv : Valid p M σ w)
    (hr : M.PoolReaches σ w σ' w') :
    ∃ (π : FinPerm 𝔸) (τ' : St 𝔸 S X), M.PoolReaches τ w τ' (π • w') ∧
      Link (Erases p) (π • σ') τ' := by
  obtain ⟨π, t, ht, h, _⟩ := simReach hE eraseSim hr ⟨L, hv⟩
  exact ⟨π, t, ht, h⟩

theorem lift_reaches (hE : M.Equivariant) (L : Link (Erases p) σ τ) (hv : Valid p M σ w)
    (hr : M.PoolReaches τ w τ' w') :
    ∃ (π : FinPerm 𝔸) (σ' : St 𝔸 S X), M.PoolReaches σ w σ' (π • w') ∧
      Link (Erases p) σ' (π • τ') ∧ Valid p M σ' (π • w') := by
  exact simReach hE liftSim hr ⟨L, hv⟩

/-- No specification or ghost node is ever executed on the erased side. -/
theorem erased_runnable (hE : M.Equivariant) (L : Link (Erases p) σ τ) (hv : Valid p M σ w)
    (hr : M.PoolReaches τ w τ' w') {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
    {f : (thrSig 𝔸 S).R a → Thread 𝔸 S X} (ht : τ'.tree i = some (Tree.node a f)) :
    classify p a.kind = .run := by
  obtain ⟨π, _, _, L', hv'⟩ := lift_reaches hE L hv hr
  have hu := St.smul_tree π τ' i
  rw [ht, Option.map_some, Tree.smul_node] at hu
  have out := erased_kind L' hv' hu
  exact out

/-- S12 for arbitrary finite scheduler pools. No safety or termination
premise is imposed on visible actions or on the lock protocol. -/
theorem same_runs (hE : M.Equivariant) (L : Link (Erases p) σ τ) (hv : Valid p M σ w) :
    SameRuns M σ τ w := by
  have h : Paired p M σ τ w := ⟨L, hv⟩
  refine ⟨fun _ => ⟨simExits hE eraseSim h, simExits hE liftSim h⟩, ?_, ?_,
    ⟨simDiverges hE eraseSim h, simDiverges hE liftSim h⟩⟩
  · rw [faults_run_iff hE, faults_run_iff hE]
    exact ⟨simFaults hE eraseSim h, simFaults hE liftSim h⟩
  · rw [blocked_run_iff hE, blocked_run_iff hE]
    exact ⟨simDeadlocks hE eraseSim h, simDeadlocks hE liftSim h⟩

end SSA.ExecGhost.Proofs
