module

public import Silmaril.Machine.Ghidra.Backends.Codec.Observation.Defs

/-! No codec operation inspects the event history. Prefixing it therefore
commutes with a step, even when that step aborts. -/

namespace Silmaril.Machine.Ghidra.Backends.Codec.Observation.Proofs

open Varint.Codec

private def addLog (p : Array Event) (s : State) : State :=
  { s with events := p ++ s.events }

private def extend (p : Array Event) : Flow → Flow
  | .done r s => .done r (addLog p s)
  | .next pc r s => .next pc r (addLog p s)

private theorem region_log (p : Array Event) (l : Layout) (s : State) (k : Kind) (a n : Nat) :
    region l (addLog p s) k a n = region l s k a n := rfl

private theorem load_log (p : Array Event) (l : Layout) (s : State) (a : Nat) :
    load l (addLog p s) a = (load l s a).map (fun t => (t.1, addLog p t.2)) := by
  simp only [load, region_log]
  cases region l s .load a 1 with
  | error _ => rfl
  | ok tag =>
    simp only [bind, Except.bind, addLog]
    cases s.bytes[a - s.base]?.join with
    | none => rfl
    | some v => simp only [pure, Except.pure, Except.map, Array.push_eq_append, Array.append_assoc]

private theorem store_log (p : Array Event) (l : Layout) (s : State) (a n v : Nat) :
    store l (addLog p s) a n v = (store l s a n v).map (addLog p) := by
  simp only [store, region_log]
  split
  · cases region l s .store a n with
    | error _ => rfl
    | ok tag =>
      simp only [bind, Except.bind, pure, Except.pure, Except.map, addLog,
        Array.push_eq_append, Array.append_assoc]
  · rfl

private theorem ops_log (p : Array Event) (l : Layout) (dst : Nat)
    (ops : List Op) (w : Scratch) (s : State) :
    executeOps l dst ops w (addLog p s) = (executeOps l dst ops w s).map (extend p) := by
  induction ops generalizing w s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | unary op d a =>
      simp only [executeOps]
      split
      · cases w.read a with
        | error _ => rfl
        | ok v =>
          cases ht : w.write d (op.eval d.size a.size v) <;> simp [bind, Except.bind, ht, ih, Except.map]
      · rfl
    | binary op d a b =>
      simp only [executeOps]
      split
      · cases w.read a with
        | error _ => rfl
        | ok x =>
          cases w.read b with
          | error _ => rfl
          | ok y =>
            cases ht : w.write d (op.eval a.size x y) <;> simp [bind, Except.bind, ht, ih, Except.map]
      · rfl
    | LOAD_RAM d a =>
      simp only [executeOps, load_log]
      split
      · cases w.read a with
        | error _ => rfl
        | ok addr =>
          simp only [bind, Except.bind]
          cases load l s addr with
          | error _ => rfl
          | ok t =>
            obtain ⟨v, s'⟩ := t
            simp only [Except.map]
            cases w.write d v with
            | error _ => rfl
            | ok w' => exact ih _ _
      · rfl
    | STORE_RAM a b =>
      simp only [executeOps, store_log]
      split
      · cases w.read a with
        | error _ => rfl
        | ok addr =>
          cases w.read b with
          | error _ => rfl
          | ok v =>
            simp only [bind, Except.bind]
            cases store l s addr b.size v with
            | error _ => rfl
            | ok s' => exact ih _ _
      · rfl
    | CBRANCH target cond =>
      cases rest with
      | cons => rfl
      | nil =>
        simp only [executeOps]
        split
        · cases w.read cond <;> rfl
        · rfl
    | BRANCH => cases rest <;> rfl
    | RETURN => rfl

private theorem step_log (p : Array Event) (i : Instr) (l : Layout) (r : Regs) (s : State) :
    i.step l r (addLog p s) = (i.step l r s).map (extend p) := by
  unfold Instr.step
  split
  · rfl
  · exact ops_log p l _ _ _ s

public theorem keep_step (i : Instr) (l : Layout) (r : Regs) (s : State) (log : Array Event) :
    (i.step l r { s with events := log }).map unpack =
      ((i.step l r s).map unpack).map
        (fun t => (t.1, update false s.events.size log t.2)) := by
  let blank := { s with events := #[] }
  have side (p : Array Event) : i.step l r { s with events := p } =
      (i.step l r blank).map (extend p) := by
    rw [← step_log]
    simp [addLog, blank]
  have raw := side s.events
  change i.step l r s = _ at raw
  rw [side log, raw]
  cases i.step l r blank with
  | error _ => rfl
  | ok f =>
    cases f <;> simp [Except.map, unpack, extend, addLog, update, withLog, keep, Array.extract_append]

end Silmaril.Machine.Ghidra.Backends.Codec.Observation.Proofs
