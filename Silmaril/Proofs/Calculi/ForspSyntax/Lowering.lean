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

end Silmaril.Calculi.ForspSyntax.Proofs
