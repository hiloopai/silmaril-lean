module

public import Silmaril.Machine.BPF.Isolation.Defs
public import Silmaril.Machine.BPF.Model.Thms

public section

namespace Silmaril.Proofs.Machine.BPF.Isolation
open Silmaril.Machine.BPF
open Extended Isolation

variable {H K σ : Type} {cfg : Config} {support : Verifier.Pred (Program H K)}
variable {env : Environment H K σ} {p : Program H K}

private theorem world_eq {a b : World σ} (m : ∀ i, a.memory i = b.memory i)
    (packet : a.packet = b.packet) (shared : a.shared = b.shared) : a = b := by
  have mem := funext m
  cases a; cases b; cases mem; cases packet; cases shared; rfl

private theorem restore (s : State σ) (w : World σ) : view s (overlay w s.world) = s := by
  have eq : overlay s.world (overlay w s.world) = s.world := by
    refine world_eq ?_ rfl rfl
    intro i; by_cases h : stack i <;> simp [overlay, h]
  unfold view; rw [eq]; rfl

private theorem commit (w u v : World σ) : overlay (overlay w u) v = overlay w v := by
  refine world_eq ?_ rfl rfl
  intro i; by_cases h : stack i <;> simp [overlay, h]

private theorem initial_commit (w : World σ) (ctx : Word) :
    overlay w (initial w ctx).world = w := by
  refine world_eq ?_ rfl rfl
  intro i
  by_cases h : stack i
  · simp [overlay, h]
  · have h₀ : ¬ (frameBase 0 ≤ i ∧ i < frameBase 0 + frameSize) := by
      unfold stack maxFrames at h; omega
    simp only [overlay, ite_eq_right h, initial, Memory.frame, Memory.replace, ite_eq_right h₀,
      ite_eq_right (show ¬ (frameBase 0 ≤ i ∧ i < frameBase 0 + maxFrames * frameSize) from h)]

/-- Both representations retain exactly the same local step results. -/
private def pack (base : Option (World σ)) (r : StepResult σ) :=
  (r, match base with | none => r.state.world | some w => overlay w r.state.world)

private def engine (support : Verifier.Pred (Program H K)) (cfg : Config)
    (env : Environment H K σ) (p : Program H K) (base : Option (World σ)) :=
  (Semantics.extendedVM support).single
    (match base with | none => Semantics.extendedEnv cfg env | some _ => environment cfg env) p

variable {a b : Option (World σ)}

private theorem unpack {r e y} (h : (engine support cfg env p a).step (pack a r) e y) :
    ∃ s d, r = .next s ∧ Admits cfg p env d s ∧ e = some ((p, s), Semantics.issue cfg p d s) ∧
      y = pack a (Semantics.issue cfg p d s).2 := by
  cases r with
  | stop => exact h.elim
  | next s =>
    cases a with
    | none =>
      obtain ⟨_, ⟨d, hd, rfl, hw⟩, he, hy⟩ := h
      exact ⟨s, d, rfl, hd, he, Prod.ext hy hw⟩
    | some w =>
      obtain ⟨_, ⟨d, hd, ha, hw⟩, he, hy⟩ := h
      simp only [pack, StepResult.state, restore, commit] at hd ha hw
      subst_vars
      exact ⟨s, d, rfl, hd, rfl, Prod.ext hy hw⟩

private theorem repack {s d} (h : Admits cfg p env d s) :
    (engine support cfg env p b).step (pack b (.next s))
      (some ((p, s), Semantics.issue cfg p d s)) (pack b (Semantics.issue cfg p d s).2) := by
  cases b with
  | none => exact ⟨_, ⟨d, h, rfl, rfl⟩, rfl, rfl⟩
  | some w =>
    refine ⟨Semantics.issue cfg p d s, ⟨d, ?_, ?_, ?_⟩, rfl, rfl⟩
    · simpa only [pack, StepResult.state, restore] using h
    · simp only [pack, StepResult.state, restore]
    · exact (commit ..).symm

private theorem shift {r e y} (h : (engine support cfg env p a).step (pack a r) e y) :
    y = pack a y.1 ∧ (engine support cfg env p b).step (pack b r) e (pack b y.1) := by
  obtain ⟨_, _, rfl, hd, rfl, rfl⟩ := unpack h
  exact ⟨rfl, repack hd⟩

private theorem path_shift {r es y} (h : Model.Path (engine support cfg env p a) (pack a r) es y) :
    y = pack a y.1 ∧ Model.Path (engine support cfg env p b) (pack b r) es (pack b y.1) := by
  induction es generalizing r with
  | nil => cases h; exact ⟨rfl, .nil _⟩
  | cons e es ih =>
    cases h with
    | cons edge tail =>
      obtain ⟨eq, he⟩ := shift (b := b) edge
      rw [eq] at tail
      obtain ⟨hy, hp⟩ := ih tail
      exact ⟨hy, .cons he hp⟩

private theorem diverges_shift {r es}
    (h : (engine support cfg env p a).Runs (pack a r) (.diverges es)) :
    (engine support cfg env p b).Runs (pack b r) (.diverges es) := by
  obtain ⟨xs, hx, he⟩ := h
  have consistent (n) : xs n = pack a (xs n).1 := by
    induction n with
    | zero => rw [hx]; rfl
    | succ n ih =>
      have edge := he n
      rw [ih] at edge
      exact (shift (b := b) edge).1
  refine ⟨fun n => pack b (xs n).1, congrArg (fun x => pack b x.1) hx, fun n => ?_⟩
  have edge := he n
  rw [consistent n] at edge
  exact (shift (b := b) edge).2

private theorem run_shift (w : World σ) (localState : StepResult σ)
    (run : Model.Run (Semantics.Tick H K σ) (Word × World σ) Reject) :
    (engine support cfg env p (some w)).Runs (pack (some w) localState) run ↔
      ∃ r, (engine support cfg env p none).Runs (pack none localState) r ∧
        r.map id (sharedReturn w) id = run := by
  constructor
  · intro h
    cases run with
    | diverges es => exact ⟨.diverges es, diverges_shift h, rfl⟩
    | finite es result =>
      obtain ⟨y, hp, o, ho, rfl⟩ := h
      obtain ⟨hy, hp'⟩ := path_shift (b := none) hp
      refine ⟨.finite es (o.map (fun v => (v, y.1.state.world)) id),
        ⟨_, hp', o, ho, rfl⟩, ?_⟩
      have eq : y.2 = overlay w y.1.state.world := congrArg Prod.snd hy
      cases o <;> simp [Model.Run.map, Model.Result.map, sharedReturn, eq]
  · rintro ⟨r, h, rfl⟩
    cases r with
    | diverges => exact diverges_shift h
    | finite es result =>
      obtain ⟨y, hp, o, ho, rfl⟩ := h
      obtain ⟨hy, hp'⟩ := path_shift (b := some w) hp
      simp only [Model.Run.map, List.map_id]
      refine ⟨_, hp', o, ho, ?_⟩
      have eq : y.2 = y.1.state.world := congrArg Prod.snd hy
      cases o <;> simp [Model.Result.map, sharedReturn, pack, eq]

theorem singleton_iff (w : World σ) (ctx : Word)
    (run : Model.Run (Semantics.Tick H K σ) (Word × World σ) Reject) :
    (profile support cfg env).allows (fun _ : Unit => p) (w, fun _ => ctx)
      (run.map Model.tag Model.singleton Model.tag) ↔
      ∃ r, (Semantics.extendedProfile support cfg env (fun v => initial w v)).allows p ctx r ∧
        r.map id (sharedReturn w) id = run := by
  let z := StepResult.next (initial w ctx)
  have hs : Model.singleton (pack (some w) z) = start w (fun _ : Unit => ctx) := by
    simp [Model.singleton, pack, z, StepResult.state, initial_commit, start]
  have agree := (Semantics.extendedVM support).singleton_iff (environment cfg env) p
    (pack (some w) z) run
  rw [hs] at agree
  constructor
  · rintro ⟨ok, _, rfl, hr⟩
    obtain ⟨r, h, eq⟩ := (run_shift w z run).mp (agree.mp hr)
    exact ⟨r, ⟨ok (), _, rfl, h⟩, eq⟩
  · rintro ⟨r, ⟨ok, _, rfl, h⟩, eq⟩
    exact ⟨fun _ => ok, _, rfl, agree.mpr ((run_shift w z run).mpr ⟨r, h, eq⟩)⟩

theorem sequential_nonempty_of_singleton
    (h : (profile Safety.FaultFree cfg env).NonemptyOn (fun _ : Unit => p)) :
    (sequential cfg env).NonemptyOn p := by
  rintro ⟨w, ctx⟩
  obtain ⟨r, hs, _, rfl, hr⟩ := h (w, fun _ => ctx)
  have single := ((Semantics.extendedVM Safety.FaultFree).unembed (environment cfg env) p).runs hr
  let z := StepResult.next (initial w ctx)
  have eq : Model.project (start w (fun _ : Unit => ctx)) = pack (some w) z := by
    simp [Model.project, pack, z, StepResult.state, initial_commit, start]
  rw [eq] at single
  obtain ⟨r', hr', _⟩ := (run_shift w z _).mp single
  exact ⟨r', hs (), _, rfl, hr'⟩

end Silmaril.Proofs.Machine.BPF.Isolation
