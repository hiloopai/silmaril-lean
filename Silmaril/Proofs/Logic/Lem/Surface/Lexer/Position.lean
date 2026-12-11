module

public import Silmaril.Logic.Lem.Surface.Lexer.Source.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs

public section

namespace Silmaril.Proofs.Logic.Lem.Surface.Lexer

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Lexer

@[simp] private theorem size_nil : byteSize [] = 0 := rfl

@[simp] private theorem size_app (xs ys : List Char) :
    byteSize (xs ++ ys) = byteSize xs + byteSize ys := by
  simp [byteSize, String.ofList_append]

@[simp] private theorem size_cons (c : Char) (xs : List Char) :
    byteSize (c :: xs) = c.utf8Size + byteSize xs := by
  rw [← List.singleton_append, size_app]
  simp [byteSize]

private theorem length_le_size (cs : List Char) : cs.length ≤ byteSize cs := by
  induction cs with
  | nil => simp
  | cons c cs ih => have := c.utf8Size_pos; simp only [List.length_cons, size_cons]; omega

@[simp] private theorem offset_advance (p : Position) (c : Char) :
    (advance p c).offset = p.offset + c.utf8Size := by
  unfold advance
  split <;> simp_all <;> rfl

@[simp] private theorem offset_by (p : Position) (xs : List Char) :
    (advanceBy p xs).offset = p.offset + byteSize xs := by
  induction xs generalizing p with
  | nil => simp [advanceBy]
  | cons c xs ih =>
    change (advanceBy (advance p c) xs).offset = _
    simp [ih, Nat.add_assoc]

private def InRange (i j : Nat) (d : Diagnostic) : Prop :=
  i ≤ d.span.start.offset ∧ d.span.start.offset < d.span.stop.offset ∧ d.span.stop.offset ≤ j

private theorem prefix_error (a : Nat) (p : Position) (c : Char) (xs cs : List Char)
    (ha : a ≤ p.offset) (hp : xs <+: cs) (message) :
    InRange a (p.offset + byteSize (c :: cs)) ⟨⟨p, advanceBy p (c :: xs)⟩, message⟩ := by
  obtain ⟨ys, rfl⟩ := hp
  have := c.utf8Size_pos
  simp [InRange, ha]
  omega

end Silmaril.Proofs.Logic.Lem.Surface.Lexer
