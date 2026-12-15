module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Reflection.Finite
public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Reflection.CallDivergence

/-! # Divergence inside a step or through infinitely many completed steps -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H}
  {mi : ModuleInst} {idx : FuncIdx} {addr : Nat} {ready : Store H → Prop}
  {s t : Store H} {k : Nat} {fuel : BitVec 32}

private theorem prepend (hc : Invoked P host addr s t (status 0))
    (h : ReachesDivergentCall P host addr k t) : ReachesDivergentCall P host addr (k + 1) s := by
  obtain ⟨u, path, div⟩ := h
  exact ⟨u, .more hc path, div⟩

private theorem reachZero (h : ReachesDivergentCall P host addr 0 s) : Diverges P host (invoke s addr []) := by
  obtain ⟨t, path, div⟩ := h
  generalize some 0 = b at path
  cases path
  exact div

private theorem reachSucc (h : ReachesDivergentCall P host addr (k + 1) s) :
    ∃ t, Invoked P host addr s t (status 0) ∧ ReachesDivergentCall P host addr k t := by
  obtain ⟨u, path, div⟩ := h
  generalize eq : some (k + 1) = b at path
  cases path with
  | stop _ h => exact (h.ne_zero rfl).elim
  | @more left _ _ t _ _ hc rest =>
    cases left <;> cases eq
    exact ⟨t, hc, u, rest, div⟩

private theorem divergesCall (ok : StepOK P host mi idx addr ready) (hs : ready s)
    (h : Diverges P host (invoke s addr [])) : StepDiverges P host mi idx s :=
  fun _ hf => (call_div_iff ok hs hf).mpr h

private theorem runInsideOfReach (ok : StepOK P host mi idx addr ready) (hs : ready s)
    (limit : k < fuel.toNat) (h : ReachesDivergentCall P host addr k s) :
    Diverges P host (runStart mi idx s fuel) := by
  induction k generalizing s fuel with
  | zero =>
    have ne : fuel ≠ 0 := by intro he; simp [he] at limit
    exact run_diverges_of_call ne (divergesCall ok hs (reachZero h))
  | succ k ih =>
    obtain ⟨t, hc, rest⟩ := reachSucc h
    have ne : fuel ≠ 0 := by intro he; simp [he] at limit
    rw [fuel_pred ne] at limit
    exact InfiniteTrace.of_steps (run_more ne ((callIff ok hs).mpr hc))
      (ih (readyNext ok hs hc) (Nat.lt_of_succ_lt_succ limit) rest)

private theorem driveInsideOfReach (ok : StepOK P host mi idx addr ready) (hs : ready s)
    (h : ReachesDivergentCall P host addr k s) : Diverges P host (driveStart mi idx s) := by
  induction k generalizing s with
  | zero => exact drive_diverges_of_call (divergesCall ok hs (reachZero h))
  | succ k ih =>
    obtain ⟨t, hc, rest⟩ := reachSucc h
    obtain ⟨_, first, path⟩ := drive_more ((callIff ok hs).mpr hc)
    exact InfiniteTrace.of_steps (path.head first) (ih (readyNext ok hs hc) rest)

private theorem driveOfTrace (ok : StepOK P host mi idx addr ready) (hs : ready s)
    (h : InfiniteTrace (fun s t => Invoked P host addr s t (status 0)) s) :
    Diverges P host (driveStart mi idx s) := by
  apply drive_forever
  let I u := ready u ∧ InfiniteTrace (fun s t => Invoked P host addr s t (status 0)) u
  refine InfiniteTrace.coinduct I ?_ ⟨hs, h⟩
  rintro u ⟨hu, trace⟩
  obtain ⟨v, hc, tail⟩ := trace.unfold
  exact ⟨v, (callIff ok hu).mpr hc, readyNext ok hu hc, tail⟩

theorem runDivIff (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    Diverges P host (runStart mi idx s fuel) ↔
      ∃ k, k < fuel.toNat ∧ ReachesDivergentCall P host addr k s := by
  constructor
  · intro h
    generalize eq : fuel.toNat = n
    induction n using Nat.strongRecOn generalizing s fuel with
    | ind n ih =>
      rcases loopInfinite (b := fuel) (runTrip ok) hs h with inside | ⟨t, x, hb, hc, ht, tail⟩
      · obtain ⟨nz, hp⟩ := fuelInfinite inside
        have hd := poll_div ok hs rfl (by exact Nat.lt_succ_self 1) hp
        rw [← eq, fuel_pred nz]
        exact ⟨0, Nat.zero_lt_succ _, s, .pause, (call_div_iff ok hs rfl).mp hd⟩
      · have he : fuel.toNat = x.toNat + 1 := Option.some.inj hb
        obtain ⟨k, lt, hk⟩ := ih x.toNat (by omega) ht tail rfl
        exact ⟨k + 1, by omega, prepend hc hk⟩
  · rintro ⟨k, lt, h⟩
    exact runInsideOfReach ok hs lt h

theorem driveDivIff (ok : StepOK P host mi idx addr ready) (hs : ready s) :
    Diverges P host (driveStart mi idx s) ↔
      (∃ k, ReachesDivergentCall P host addr k s) ∨
        InfiniteTrace (fun u v => Invoked P host addr u v (status 0)) s := by
  constructor
  · intro h
    by_cases he : ∃ k, ReachesDivergentCall P host addr k s
    · exact .inl he
    right
    let I u := ready u ∧ Diverges P host (driveStart mi idx u) ∧ ¬ ∃ k, ReachesDivergentCall P host addr k u
    refine InfiniteTrace.coinduct I ?_ ⟨hs, h, he⟩
    rintro u ⟨hu, div, no⟩
    rcases loopInfinite (b := ()) (driveTrip ok) hu div with inside | ⟨v, _, _, hc, hv, tail⟩
    · have hd := poll_div ok hu rfl (by exact Nat.zero_lt_one) inside
      exact (no ⟨0, u, .pause, (call_div_iff ok hu rfl).mp hd⟩).elim
    refine ⟨v, hc, hv, tail, ?_⟩
    rintro ⟨k, hk⟩
    exact no ⟨k + 1, prepend hc hk⟩
  · rintro (⟨k, hk⟩ | trace)
    · exact driveInsideOfReach ok hs hk
    · exact driveOfTrace ok hs trace

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
