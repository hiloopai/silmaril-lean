module

public import Silmaril.Machine.BPF.CallSafety.Defs
import Silmaril.Machine.BPF.Extended.Thms
import Silmaril.Proofs.Machine.BPF.CallSafety.State

public section
namespace Silmaril.Proofs.Machine.BPF.CallSafety
open Silmaril.Machine.BPF Silmaril.Machine.BPF.CallSafety
open Extended ISA ISA.Extended
variable {H K σ : Type} {policy : Policy H K} {cfg : Config} {p : Program H K}
    {env : Environment H K σ} {a : Facts} {s : State σ} {bs : List Facts}
    {target : Sum H K} {sig : Signature}

private theorem arguments (h : Covers a s)
    (ok : ∀ arg ∈ sig.args, argReg arg.1 ∈ a.base.ready ∧
      (arg.2 = .word ∨ arg.2 = a.kind (argReg arg.1))) :
    sig.accepts (request target s) := by
  intro arg mem
  obtain ⟨ready, matchesKind⟩ := ok arg mem
  obtain ⟨v, get⟩ := h.base.ready _ ready
  refine ⟨v, ?_, ?_⟩
  · change s.regs (argReg arg.1) = some v
    unfold Registers.get at get
    split at get
    · contradiction
    split at get
    · cases get; assumption
    · contradiction
  · rcases matchesKind with any | same
    · rw [any]; trivial
    · rw [same]; exact kind h get

private theorem returned (h : Covers a s) {v : Word} {w : World σ}
    (ok : sig.allows (request target s) (.returned v w)) :
    Covers ⟨{ a.base.packet with written := a.base.written.filter inStack }, [(0, sig.result)]⟩
      { s with pc := s.pc + 1, regs := s.regs.returned v, world := w } := by
  obtain ⟨result, frame⟩ := ok
  refine ⟨⟨by simp [Safety.Facts.packet, Safety.Facts.advance, h.base.pc],
    h.base.top, h.base.fp, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    simp only [Safety.Facts.packet, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hr
    rcases hr with rfl | ⟨old, kept⟩
    · exact ⟨v, rfl⟩
    have saved := Extended.resume_saved (s := s) v w r kept
    change s.regs.returned v r = s.regs r at saved
    simpa only [Registers.get, saved] using h.base.ready r old
  · intro i lo hi
    change (w.memory i).writable
    rw [frame i (decide_eq_true ⟨lo, hi⟩)]
    exact h.base.writable i lo hi
  · intro i hi
    obtain ⟨old, inside⟩ := List.mem_filter.mp hi
    change ∃ b, (w.memory i).byte? = some b
    rw [frame i inside]
    exact h.base.written i old
  · intro r k mem x hx
    simp at mem
    obtain ⟨rfl, rfl⟩ := mem
    change Except.ok v = Except.ok x at hx
    cases hx
    exact result

theorem call (hc : Contract policy env) (h : Covers a s)
    (act : dispatch cfg p s = .call (request target s)) (ok : a.call policy target = some bs) :
    (system policy cfg p env).good s ∧ ∀ t, Step cfg p env s (.next t) → ∃ b ∈ bs, Covers b t := by
  cases bound : policy.resolve target with
  | none => simp [Facts.call, bound] at ok
  | some sig =>
    simp [Facts.call, bound, guard, List.all_eq_true, Option.bind_eq_some_iff] at ok
    obtain ⟨args, rfl⟩ := ok
    have valid : sig.accepts (request target s) := arguments h (by grind)
    have allowed := fun reply he => hc (request target s) reply sig he bound valid
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro req eq
      rw [act] at eq
      cases eq
      exact ⟨sig, bound, valid⟩
    · intro e t edge
      obtain ⟨reply, he, eq⟩ := (step_call act _).mp edge
      cases reply <;> cases eq
      exact ⟨allowed _ he, _, act, ⟨sig, bound, valid⟩, he⟩
    · intro t edge
      obtain ⟨reply, he, eq⟩ := (step_call act _).mp edge
      cases reply <;> cases eq
      exact ⟨_, .head _, returned h (allowed _ he)⟩

end Silmaril.Proofs.Machine.BPF.CallSafety
