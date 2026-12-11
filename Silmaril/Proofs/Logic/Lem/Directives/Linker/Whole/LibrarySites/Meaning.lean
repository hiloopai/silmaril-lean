module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Defs
import Silmaril.Logic.Lem.Library.Word.Dimension

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Proofs
open Core Elaboration Reconstruction Library

variable {P : Word.Profile} {D : TypeModel} {t : Surface.Target}

theorem spelling_iff {c xs text args} (on : (wordToken t).isSome) :
    Word.typeRepOK t P c xs (.backend text args) = true ↔ Spelling P t c xs text args := by
  have token : wordToken t = some (if t == .hol then "words$word" else "Word.word") := by
    cases t <;> first | rfl | cases on
  constructor
  · intro h
    unfold Word.typeRepOK at h
    split at h
    · cases ‹Surface.TypeNode.backend text args = _›
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
      · exact .itself on
      · exact .word token
    · cases ‹Surface.TypeNode.backend text args = _›
      simp only [Bool.and_eq_true, beq_iff_eq, Option.map_eq_some_iff] at h
      obtain ⟨head, n, found, rfl⟩ := h
      exact head.symm ▸ .width on found
    · cases h
  · intro spell
    cases spell with
    | word e =>
      rw [e, Option.some.injEq] at token
      simp [Word.typeRepOK, token]
    | itself => simp [Word.typeRepOK]
    | width _ found => simp [Word.typeRepOK, found]

theorem interpretation {c xs text args} (h : Spelling P t c xs text args) (m : P.Realizes D) :
    ∀ ν, table P t text c.arity = some (D.interpret c ν) := by
  cases h with
  | word on =>
    intro ν
    rw [m.word]
    simp only [table, on, ↓reduceIte]; rfl
  | itself on =>
    intro ν
    rw [m.witness]
    cases t <;> simp [wordToken, table] at * <;> rfl
  | width on found =>
    intro ν
    rw [m.widths _ _ found]
    obtain ⟨tok, ht⟩ := Option.isSome_iff_exists.mp on
    have eq := (P.lookup_some found).1
    rw [eq] at found
    simp only [table, ht, found]; rfl

theorem wordAt_width {name n text} (token : wordToken t = some text) (found : P.lookup name = some n) :
    wordAt (table P) t text n = some ⟨BitVec n, 0⟩ := by
  have dim := P.index_width found
  rw [(P.lookup_some found).1] at found
  simp only [wordAt, table, token, found, ↓reduceIte]
  change some (⟨BitVec (P.width (Word.index n)), 0⟩ : HOL.Pointed) = _
  rw [dim]

theorem empty {w v : World} {s d pub} {f : Extension w v} (h : Header P t s f d pub) :
    Whole.operands d.val = [] := by
  cases h with
  | carrier a => rw [a.original]; rfl
  | request q =>
    obtain ⟨_, _, _, _, _, _, e, _⟩ := q
    rw [e]; rfl
  | rename | warning => rfl

theorem of_typeRep {w v : World} {s d pub} {f : Extension w v} (h : Header P t s f d pub)
    {dst id ps rhs} (e : d.val = .directive (.typeRep dst id ps rhs)) :
    Nonempty (Carrier P t s d pub) := by
  cases h with
  | carrier a => exact ⟨a⟩
  | request q =>
    obtain ⟨_, _, _, _, _, _, other, _⟩ := q
    rw [e] at other; cases other
  | rename | warning => cases e

end Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Proofs
