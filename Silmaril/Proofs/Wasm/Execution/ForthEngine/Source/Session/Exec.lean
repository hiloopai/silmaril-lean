module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Session.Exec
public import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source.Session.Proofs

open ForthEngine.Session (call? call?_mono call_iff)
open ForthEngine.Session.Engine (Cmd named)
open Core SingleThreaded SingleThreaded.Det

variable {H : Type} {o : GrowOracle} {mi : ModuleInst} {s t : Store H} {cs : List Cmd}
  {out : Outcome} {n k : Nat}

private theorem cons (c : Cmd) : setup? o n mi s (c :: cs) =
    (call? o n mi s c.encode >>= fun (u, r) =>
      if r = ack then setup? o n mi u cs else some (u, .stopped r (c :: cs))) := rfl

theorem setupMono (h : setup? o n mi s cs = some (t, out)) (le : n ≤ k) :
    setup? o k mi s cs = some (t, out) := by
  induction cs generalizing s with
  | nil => exact h
  | cons c cs ih =>
    rw [cons] at h ⊢
    cases hit : call? o n mi s c.encode with
    | none => simp [hit] at h
    | some p =>
      obtain ⟨u, r⟩ := p
      rw [hit] at h
      rw [call?_mono hit le]
      by_cases hr : r = ack
      · simp [hr] at h ⊢
        exact ih h
      · simpa [hr] using h

theorem sound (hs : StoreOk s) (h : setup? o n mi s cs = some (t, out)) :
    Submitted (named (profile o) noHost mi) s cs t out := by
  induction cs generalizing s with
  | nil => cases h; exact .nil _
  | cons c cs ih =>
    rw [cons] at h
    cases hit : call? o n mi s c.encode with
    | none => simp [hit] at h
    | some p =>
      obtain ⟨u, r⟩ := p
      have reply := (call_iff hs).mpr ⟨n, hit⟩
      simp [hit] at h
      split at h
      · subst r
        exact .more reply (ih (reply.preserves_noHost hs).1 h)
      · cases h
        exact .stop reply (by assumption)

theorem complete (hs : StoreOk s) (h : Submitted (named (profile o) noHost mi) s cs t out) :
    ∃ n, setup? o n mi s cs = some (t, out) := by
  induction h with
  | nil => exact ⟨0, rfl⟩
  | stop h ne =>
    obtain ⟨n, hn⟩ := (call_iff hs).mp h
    exact ⟨n, by simp [cons, hn, ne]⟩
  | more h tail ih =>
    obtain ⟨n, hn⟩ := (call_iff hs).mp h
    obtain ⟨k, hk⟩ := ih (ForthEngine.Session.Call.preserves_noHost hs h).1
    refine ⟨max n k, ?_⟩
    simp [cons, call?_mono hn (Nat.le_max_left _ k)]
    exact setupMono hk (Nat.le_max_right _ _)

end Silmaril.Wasm.Execution.ForthEngine.Source.Session.Proofs
