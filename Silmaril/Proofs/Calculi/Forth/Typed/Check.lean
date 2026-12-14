module

public import Silmaril.Calculi.Forth.Typed.Check.Defs

/-! # Validation of recursive dictionary contracts -/

namespace Silmaril.Calculi.Forth.Typed.Proofs

variable {A N P T : Type} [DecidableEq N] {decls : Declarations N T}

private theorem member {n : N} {e : Effect T} (h : lookup n decls = some e) : (n, e) ∈ decls := by
  induction decls with
  | nil => cases h
  | cons hd tail ih =>
    obtain ⟨k, v⟩ := hd
    simp only [lookup] at h
    split at h
    · rename_i he; cases he; cases h; exact .head _
    · exact .tail _ (ih h)

public theorem validate [DecidableEq T] {S : Spec A P T} (c : Checker S) {d : Dictionary A N P}
    (h : c.validate d decls) : DictTyped S (signatures decls) d := by
  intro n e he
  have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ (member he)
  unfold Checker.checkDecl at hc
  cases hw : d n with
  | none => simp [hw] at hc
  | some ws =>
    simp only [hw, decide_eq_true_eq] at hc
    obtain ⟨⟨o, f⟩, _, eq⟩ := Option.map_eq_some_iff.mp hc
    exact ⟨ws, rfl, ⟨eq ▸ f⟩⟩

end Silmaril.Calculi.Forth.Typed.Proofs
