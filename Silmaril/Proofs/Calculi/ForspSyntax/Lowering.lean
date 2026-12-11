module

public import Silmaril.Calculi.ForspSyntax.Defs

/-! # Exact preservation of the object stream -/

namespace Silmaril.Calculi.ForspSyntax.Proofs

open Forsp

variable {S D P : Type}

public theorem read_expand (a : Alphabet S D) (xs : Forms) (q : Leaf)
    (hq : q.objects a = [Obj.sym (P := P) a.quote]) :
    (xs.expand q).read (P := P) a = xs.read a := by
  induction xs with
  | nil => rfl
  | list body xs hb hx => simp [Forms.expand, Forms.read, hb, hx]
  | leaf t xs ih =>
    cases t with
    | tick => simp only [Forms.expand, Forms.read, ih, hq]; rfl
    | string s => simp [Forms.expand, Forms.read, ih]
    | scalar k s => cases k <;> simp only [Forms.expand, Forms.read, ih, hq] <;> rfl

private theorem word_agree {s : String} (h : s ≠ "quote") :
    (typed .primitive).word s = (typed .symbol).word s := by
  simp [typed, QuoteMode.name, h]

public theorem read_typed_modes (xs : Forms) (h : xs.avoidsQuoteName) :
    xs.read (P := P) (typed .primitive) = xs.read (typed .symbol) := by
  induction xs with
  | nil => rfl
  | list body xs hb hx => simp [Forms.read, hb h.1, hx h.2]
  | leaf t xs ih =>
    cases t with
    | tick | string _ =>
      simp only [Forms.read, ih h]; rfl
    | scalar k s =>
      cases k <;> simp only [Forms.read, ih h.2, Leaf.objects, word_agree h.1] <;> rfl

private theorem list_inj (xs ys : List (Obj S D P)) (h : Obj.list xs = Obj.list ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> cases h; rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      have eq := Obj.pair.inj h
      rw [eq.1, ih ys eq.2.1]

private theorem spelling {s : String} (h :
    object (P := P) ((typed .primitive).word s) = object ((typed .symbol).word s)) :
    s ≠ "quote" := by
  rintro rfl
  change Obj.sym (Name.word "quote") = Obj.sym Name.quote at h
  cases h

public theorem avoids_of_read_eq (xs : Forms)
    (h : xs.read (P := P) (typed .primitive) = xs.read (typed .symbol)) :
    xs.avoidsQuoteName := by
  induction xs with
  | nil => trivial
  | list body xs hb hx =>
    have eq := List.cons.inj h
    exact ⟨hb (list_inj _ _ eq.1), hx eq.2⟩
  | leaf t xs ih =>
    cases t with
    | tick | string _ => exact ih (List.cons.inj h).2
    | scalar k s =>
      cases k with
      | plain =>
        have eq := List.cons.inj h
        exact ⟨spelling eq.1, ih eq.2⟩
      | pop | push =>
        have eq := List.cons.inj (List.cons.inj h).2
        exact ⟨spelling eq.1, ih (List.cons.inj eq.2).2⟩

end Silmaril.Calculi.ForspSyntax.Proofs
