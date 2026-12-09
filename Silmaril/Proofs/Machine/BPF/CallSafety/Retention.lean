module

public import Silmaril.Machine.BPF.CallSafety.Defs
import Silmaril.Machine.BPF.Extended.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.CallSafety
open Silmaril.Machine.BPF Silmaril.Machine.BPF.CallSafety
open Extended ISA ISA.Extended
variable {σ : Type} {s t : State σ} {cfg : Config} {i : Core} {r : Reg}

private theorem bind_ok {α β : Type} (x : Check α) (f : α → Check β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- Stores may change values but cannot make a previously readable byte unreadable. -/
private theorem store_kind {m m' : Memory} {size : Size} {addr val v : Word} {k : Kind}
    (stored : m.store cfg.host cfg.aligned size addr val = .ok m')
    (valid : k.holds m v) : k.holds m' v := by
  have region : ∀ {n}, Region m v n → Region m' v n := by
    intro n h
    refine { h with readable := ?_ }
    intro j hj
    rw [Extended.store_eq stored]
    unfold Memory.replace
    split
    · exact ⟨_, rfl⟩
    · exact h.readable j hj
  cases k with
  | word | exact => exact valid
  | region => exact region valid
  | nullable => exact valid.imp_right region

private def Preserved (s t : State σ) (r : Reg) : Prop :=
  t.regs.get r = s.regs.get r ∧ ∀ k : Kind, ∀ v, k.holds s.world.memory v → k.holds t.world.memory v

private theorem write_keeps {dst : Reg} {v : Word} (ne : r ≠ dst)
    (written : (State.write { s with pc := s.pc + 1 } dst v) = .ok t) : Preserved s t r := by
  simp only [State.write] at written
  split at written
  · contradiction
  · cases written
    simp [Preserved, Registers.get, Registers.put, ne]

private theorem preserves (keep : retains i r) (edge : coreStep cfg i s = .next t) :
    Preserved s t r := by
  have exec : execCore cfg i s = .ok (.next t) := by
    unfold coreStep at edge
    split at edge
    · cases edge; assumption
    · contradiction
  cases i <;> simp [retains] at keep
  all_goals simp only [execCore, bind_ok] at exec
  case movsx =>
    split at exec
    · contradiction
    · simp only [bind_ok] at exec
      obtain ⟨_, _, _, written, eq⟩ := exec
      cases eq
      exact write_keeps keep written
  all_goals
    repeat' (guard_hyp exec : ∃ _, _; obtain ⟨_, effect, exec⟩ := exec)
    cases exec
    first
    | exact write_keeps keep effect
    | exact ⟨rfl, fun _ _ h => store_kind effect h⟩
    | exact ⟨rfl, fun _ _ h => h⟩
    | split <;> exact ⟨rfl, fun _ _ h => h⟩

theorem inheritTags {a : Facts} {b : Safety.Facts} (h : Covers a s)
    (covered : Safety.Covers b t) (edge : coreStep cfg i s = .next t) :
    Covers (a.inheritTags i b) t := by
  refine ⟨covered, ?_⟩
  intro r k mem v get
  obtain ⟨old, keep⟩ := List.mem_filter.mp mem
  obtain ⟨same, valid⟩ := preserves keep edge
  exact valid k v (h.tagged r k old v (same.symm.trans get))

end Silmaril.Proofs.Machine.BPF.CallSafety
