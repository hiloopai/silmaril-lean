module

public import Silmaril.Computability.BusyBeaver.ZFC549.Outer.Defs
import Silmaril.Computability.BusyBeaver.ZFC549.Checker.Thms

public section

namespace Silmaril.Computability.BusyBeaver.ZFC549.Outer.Proofs

open Checker Relation

private theorem right_le_pair (a b : Nat) : b ≤ pair a b := by
  let n := a + b
  have hn : n ≤ triangular n := by
    cases h : n with
    | zero => simp
    | succ k =>
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
      exact Nat.mul_le_mul_left _ (by omega)
  unfold pair
  dsimp [n] at hn
  omega

private theorem decode_rest_le (code : Nat) : (decode code).2 ≤ code := by
  have h : (decode code).2 ≤ pack (decode code).1 (decode code).2 := by
    exact (right_le_pair _ _).trans ((right_le_pair _ _).trans
      ((right_le_pair _ _).trans (right_le_pair _ _)))
  rw [pack_decode] at h
  exact h

theorem reaches_reload (remaining nextproof : Nat) :
    Cursor.Reaches ⟨remaining, nextproof⟩ ⟨0, nextproof⟩ := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    by_cases h : remaining = 0
    · subst remaining
      exact .refl
    · have hb := decode_rest_le (remaining - 1)
      have ht : (decode (remaining - 1)).2 < remaining := by omega
      exact ReflTransGen.head (by simp [Cursor.advance, Cursor.load, h])
        (ih _ ht)

theorem reaches_candidate (n : Nat) : Cursor.Reaches ⟨0, 0⟩ ⟨0, n⟩ := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    apply ReflTransGen.trans ih
    exact ReflTransGen.head (by rfl) (reaches_reload (decode n).2 (n + 1))

theorem live_or_return (body : Command → Stack → Option Stack) {start finish : Cursor}
    (h : Cursor.Reaches start finish) (initial : Stack) :
    (∃ stack, LiveReaches body (start, initial) (finish, stack)) ∨
      ∃ c stack, LiveReaches body (start, initial) (c, stack) ∧
        Cursor.Reaches c finish ∧ body c.command stack = none := by
  induction h with
  | refl => exact .inl ⟨initial, .refl⟩
  | @tail prior later _ hstep ih =>
    rcases ih with ⟨stack, hlive⟩ | ⟨c, stack, hlive, hremaining, hreturn⟩
    · cases hb : body prior.command stack with
      | none => exact .inr ⟨prior, stack, hlive, ReflTransGen.single hstep, hb⟩
      | some next => exact .inl ⟨next, hlive.tail ⟨hstep, hb⟩⟩
    · exact .inr ⟨c, stack, hlive, hremaining.tail hstep, hreturn⟩

theorem witnessPayload_eq : witnessPayload = 35201709282492 := by decide

theorem beforeWitness_commands :
    let c : Cursor := ⟨1, witnessPayload - 3⟩
    let d := c.advance
    let e := d.advance
    let f := e.advance
    let g := f.advance
    [c.command, d.command, e.command, f.command, g.command] =
        [⟨0, 0, 0, 0⟩, ⟨14, 4, 87, 1⟩, ⟨15, 3, 88, 0⟩, ⟨0, 0, 0, 0⟩, ⟨16, 2, 89, 0⟩] ∧
      g.advance = ⟨0, witnessPayload⟩ := by
  decide +kernel

theorem reaches_suffix_start : Cursor.Reaches ⟨0, 0⟩ ⟨1, witnessPayload - 3⟩ := by
  apply ReflTransGen.trans (reaches_candidate (witnessPayload - 4))
  have h : ((⟨0, witnessPayload - 4⟩ : Cursor).advance).advance =
      ⟨1, witnessPayload - 3⟩ := by decide +kernel
  exact ReflTransGen.head rfl (ReflTransGen.single h)

theorem witness_command : Cursor.command ⟨0, witnessPayload⟩ = ⟨17, 1, 0, 12⟩ := by
  simp [Cursor.command, Cursor.load, witnessPayload, decode_pack]

theorem return_by_witness (body : Command → Stack → Option Stack) (initial : Stack)
    (hWitness : ∀ stack, body ⟨17, 1, 0, 12⟩ stack = none) :
    ∃ c stack, LiveReaches body (⟨0, 0⟩, initial) (c, stack) ∧
      Cursor.Reaches c ⟨0, witnessPayload⟩ ∧ body c.command stack = none := by
  rcases live_or_return body (reaches_candidate witnessPayload) initial with h | h
  · obtain ⟨stack, reached⟩ := h
    exact ⟨⟨0, witnessPayload⟩, stack, reached, .refl, by rw [witness_command]; exact hWitness stack⟩
  · exact h

private theorem wim_ne_wal (a b : Nat) : pair 2 a ≠ pair 4 b := by
  intro h
  have h' := congrArg (fun n => (unpair n).1) h
  simp [unpair_pair] at h'

theorem predecessor_step (incoming : Stack) (slot14 : Nat) :
    step ⟨16, 2, 89, 0⟩ (predecessorStack incoming slot14) =
      some ⟨0, pair b1Zero (pair incoming.top incoming.tail)⟩ := by
  rw [step_detachment]
  unfold predecessorStack
  simp only [Stack.push, unpair_pair, safety]
  have h : detachmentMatches b1Zero (pair 4 (pair slot14 3)) 2 = false := by
    simp [detachmentMatches, wim_ne_wal]
  change some (Stack.mk (if detachmentMatches b1Zero (pair 4 (pair slot14 3)) 2 then 2 else 0)
    (pair b1Zero (pair incoming.top incoming.tail))) = _
  simp [h]

theorem predecessor_step_ne_empty (incoming : Stack) (slot14 : Nat) :
    step ⟨16, 2, 89, 0⟩ (predecessorStack incoming slot14) ≠ some ⟨0, 0⟩ := by
  rw [predecessor_step]
  intro h
  have he := congrArg Stack.tail (Option.some.inj h)
  have hp : 0 < b1Zero := by decide
  change pair b1Zero (pair incoming.top incoming.tail) = 0 at he
  unfold pair at he
  omega

theorem live_suffix (body : Command → Stack → Option Stack) (incoming : Stack) (slot14 : Nat)
    (hB1 : ∀ s, body ⟨0, 0, 0, 0⟩ s = some (s.push b1Zero))
    (h14 : ∀ s, body ⟨14, 4, 87, 1⟩ s = some (s.push slot14))
    (hGen : ∀ s, body ⟨15, 3, 88, 0⟩ s = some ⟨pair 4 (pair s.top 3), s.tail⟩)
    (hDet : ∀ s, body ⟨16, 2, 89, 0⟩ s = step ⟨16, 2, 89, 0⟩ s) :
    ∃ stack, LiveReaches body (⟨1, witnessPayload - 3⟩, incoming)
      (⟨0, witnessPayload⟩, stack) ∧ stack ≠ ⟨0, 0⟩ := by
  let c : Cursor := ⟨1, witnessPayload - 3⟩
  let d := c.advance
  let e := d.advance
  let f := e.advance
  let g := f.advance
  have hcommands : [c.command, d.command, e.command, f.command, g.command] =
      [⟨0, 0, 0, 0⟩, ⟨14, 4, 87, 1⟩, ⟨15, 3, 88, 0⟩, ⟨0, 0, 0, 0⟩,
        ⟨16, 2, 89, 0⟩] ∧ g.advance = ⟨0, witnessPayload⟩ := beforeWitness_commands
  simp only [List.cons.injEq, and_true] at hcommands
  obtain ⟨⟨hc, hd, he, hf, hg⟩, hend⟩ := hcommands
  let first := incoming.push b1Zero
  let second := first.push slot14
  let third : Stack := ⟨pair 4 (pair second.top 3), second.tail⟩
  let fourth := third.push b1Zero
  let out : Stack := ⟨0, pair b1Zero (pair incoming.top incoming.tail)⟩
  have once {atCursor : Cursor} {s t : Stack} (h : body atCursor.command s = some t) :
      LiveReaches body (atCursor, s) (atCursor.advance, t) :=
    ReflTransGen.single ⟨rfl, h⟩
  have hstep : body g.command fourth = some out := by
    rw [hg, hDet]
    exact predecessor_step incoming slot14
  have htrace := (once (show body c.command incoming = some first by rw [hc]; exact hB1 _)).trans
    ((once (show body d.command first = some second by rw [hd]; exact h14 _)).trans
    ((once (show body e.command second = some third by rw [he]; exact hGen _)).trans
    ((once (show body f.command third = some fourth by rw [hf]; exact hB1 _)).trans (once hstep))))
  refine ⟨out, ?_, ?_⟩
  · rw [hend] at htrace
    exact htrace
  · intro h
    apply predecessor_step_ne_empty incoming slot14
    rw [predecessor_step]
    exact congrArg some h

theorem witness_hits_every_stack (stack : Stack) :
    checkCandidate witnessPayload stack = .hit ⟨1, pair stack.top stack.tail⟩ := by
  unfold witnessPayload
  simp only [checkCandidate, checkWithin, decode_pack]
  rw [step_overflow _ _ (by decide)]
  rfl

theorem additiveResult_ne_exit (minor major conclusion : Nat) :
    additiveResult minor major conclusion ≠ 1 := by
  unfold additiveResult
  dsimp only
  split
  · unfold pair
    omega
  · decide

end Silmaril.Computability.BusyBeaver.ZFC549.Outer.Proofs
