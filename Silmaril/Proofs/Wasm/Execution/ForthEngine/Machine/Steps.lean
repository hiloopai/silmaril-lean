module

public import Silmaril.Wasm.Execution.ForthEngine.Machine.Spec

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs

variable {b : Bounds} {env : Env} {s : State}

private theorem same (h : Fits b s) (e : Status) : Safe b s (s, e) :=
  ⟨h, rfl, fun _ => rfl⟩

private theorem next (h : Fits b s) (xs : List Cell) (hx : xs.length ≤ b.data.toNat) :
    Safe b s (s.next xs, .ok) :=
  ⟨⟨h.1, hx, h.2.2⟩, rfl, fun hn => (hn rfl).elim⟩

private theorem grow (h : Fits b s) (x : Cell) : Safe b s (growData b env s x) := by
  simp only [growData, push]
  split
  · exact same h _
  · split
    · exact next h _ (by simp; omega)
    · exact same h _

private theorem bin (h : Fits b s) (f : Cell → Cell → Except Status Cell) :
    Safe b s (binary s f) := by
  unfold binary
  split
  · split
    · exact same h _
    · apply next h
      have := h.2.1
      grind
  · exact same h _

theorem preflightOk {id : Cell} {r : Request} (hr : preflight b env s id = .ok r) :
    r.id = id ∧ env.arity id = some (r.args.length, r.outputs) ∧
      r.args.reverse ++ r.rest = s.data ∧ r.rest.length + r.outputs ≤ b.data.toNat := by
  unfold preflight at hr
  split at hr
  · cases hr
  · split at hr
    · cases hr
    · dsimp only at hr
      split at hr
      · cases hr
      · split at hr
        · cases hr
        · cases hr
          simp only [List.length_reverse, List.length_take, List.reverse_reverse,
            List.take_append_drop, List.length_drop, true_and]
          grind

theorem validDispatch (h : Fits b s) (op : Op) (imm : Cell) :
    (dispatch b env s op imm).Valid b s := by
  cases op <;> simp only [dispatch, Action.Valid]
  case halt => exact same h _
  case lit => exact grow h _
  case dup | over =>
    split
    · exact grow h _
    · exact same h _
  case add | sub | mul | eq | lt | div | mod | and | or | xor => exact bin h _
  case tuck | twoDup =>
    split
    · unfold growTo
      split
      · exact same h _
      split
      · exact next h _ (by omega)
      · exact same h _
    · exact same h _
  case drop | swap | rot | zeroEq | nip | twoDrop =>
    split
    · apply next h
      have := h.2.1
      grind
    · exact same h _
  case jump | jz | call | ret =>
    unfold Safe Fits at *
    grind [State.next]
  case builtin =>
    cases he : preflight b env s imm with
    | error _ => exact same h _
    | ok _ => exact (preflightOk he).2.2.2

theorem validOpen (h : Fits b s) : (openStep b env s).Valid b s := by
  unfold openStep
  split
  · exact same h _
  · split
    · exact same h _
    · exact validDispatch h _ _

theorem finish (h : Fits b s) {a : Action} (ha : a.Valid b s) :
    Safe b s (a.finish env s) := by
  cases a with
  | done r => exact ha
  | external r =>
    apply next h
    rw [List.length_append, List.length_reverse, (env.invoke r.id r.args r.outputs).property,
      Nat.add_comm]
    exact ha

theorem runFits (h : Fits b s) (n : Nat) :
    Fits b (run b env n s).1 ∧ (run b env n s).1.code = s.code := by
  induction n generalizing s with
  | zero => exact ⟨h, rfl⟩
  | succ n ih =>
    have hs : Safe b s (step b env s) := finish h (validOpen h)
    simp only [run]
    split
    · obtain ⟨hv, hc⟩ := ih hs.1
      exact ⟨hv, hc.trans hs.2.1⟩
    · exact ⟨hs.1, hs.2.1⟩

theorem runAdd (i j : Nat) (s : State) :
    run b env (i + j) s =
      if (run b env i s).2 = .ok then run b env j (run b env i s).1 else run b env i s := by
  induction i generalizing s with
  | zero => simp [run]
  | succ i ih =>
    simp only [Nat.succ_add, run]
    by_cases hk : (step b env s).2 = .ok <;> simp [hk, ih]

end Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs
