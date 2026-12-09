module

public import Silmaril.Formats.Grammar.Alphabet.Prefix.Defs
import Silmaril.Formats.Grammar.Alphabet.Thms
import Silmaril.Formats.Grammar.Prefix.Thms
import Silmaril.Semantics.Accept.Regex.Thms

public section
namespace Silmaril.Proofs.Formats.Grammar.Alphabet.Prefix

open Silmaril.Accept.Regex
open Silmaril.Formats.Grammar
open Silmaril.Formats.Grammar.Alphabet (AsciiClass)

variable {cls : AsciiClass} {input values rest : Silmaril.Formats.Tokenization.Bytes} {b : UInt8}

theorem ofByte?_eq_ofChar? (cls : AsciiClass) (b : UInt8) :
    cls.ofByte? b = cls.ofChar? (Char.ofNat b.toNat) := by
  have hb : (Char.ofNat b.toNat).toNat = b.toNat :=
    Silmaril.Ascii.toNat_ofNat_of_lt (Nat.lt_trans b.toNat_lt (by decide))
  simp only [AsciiClass.ofByte?, AsciiClass.ofChar?, Silmaril.Formats.Ascii.Checked.Char.ofByte?,
    Silmaril.Formats.Ascii.Checked.Char.ofChar?, hb]

private theorem mem_byteRegex_singleton :
    [b] ∈ cls.byteRegex.eval Empty.elim ↔ cls.testByte b = true := by
  simp [AsciiClass.byteRegex]

theorem byteParser_models (cls : AsciiClass) : Prefix.Models cls.byteParser cls.byteSpec := by
  simpa only [AsciiClass.byteParser, AsciiClass.byteSpec, mem_byteRegex_singleton] using
    Prefix.satisfy_models cls.testByte

private theorem byteSpec_iff :
    cls.byteSpec input b rest ↔ input = b :: rest ∧ [b] ∈ cls.byteRegex.eval Empty.elim := by
  change (∃ consumed, ([b] ∈ cls.byteRegex.eval Empty.elim ∧ consumed = [b]) ∧
    input = consumed ++ rest) ↔ _
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨[b], ⟨h, rfl⟩, rfl⟩

theorem byteParser_eq_some_iff :
    cls.byteParser input = some (b, rest) ↔
      input = b :: rest ∧ [b] ∈ cls.byteRegex.eval Empty.elim :=
  (byteParser_models cls input b rest).trans byteSpec_iff

private theorem stops_iff {rest : Silmaril.Formats.Tokenization.Bytes} :
    cls.Stops rest ↔ ∀ b tail, ¬ cls.byteSpec rest b tail := by
  cases rest with
  | nil => simp [AsciiClass.Stops, byteSpec_iff]
  | cons b tail =>
    constructor
    · intro h value suffix hs
      obtain ⟨he, hm⟩ := byteSpec_iff.mp hs
      cases he
      exact h hm
    · intro h hb
      exact h b tail (byteSpec_iff.mpr ⟨rfl, hb⟩)

private theorem mem_byteRegex_star :
    values ∈ cls.byteRegex.star.eval Empty.elim ↔
      ∀ b ∈ values, [b] ∈ cls.byteRegex.eval Empty.elim := by
  simp [AsciiClass.byteRegex, mem_kstar_letters]

private theorem many_spec_iff :
    Prefix.Spec.Many cls.byteSpec input values rest ↔
      input = values ++ rest ∧ values ∈ cls.byteRegex.star.eval Empty.elim ∧ cls.Stops rest := by
  simp only [mem_byteRegex_star]
  constructor
  · intro h
    induction h with
    | stop failed => exact ⟨rfl, by simp, stops_iff.mpr failed⟩
    | step one _ _ ih =>
      obtain ⟨rfl, hhead⟩ := byteSpec_iff.mp one
      obtain ⟨rfl, htail, hstop⟩ := ih
      exact ⟨rfl, by simpa using And.intro hhead htail, hstop⟩
  · rintro ⟨rfl, hmembers, hstop⟩
    induction values with
    | nil => exact .stop (stops_iff.mp hstop)
    | cons b bs ih =>
      have hhead := hmembers b List.mem_cons_self
      have htail : ∀ x ∈ bs, [x] ∈ cls.byteRegex.eval Empty.elim :=
        fun x hx => hmembers x (List.mem_cons_of_mem _ hx)
      exact .step (byteSpec_iff.mpr ⟨rfl, hhead⟩) (by simp) (ih htail)

theorem manyBytes_eq_some_iff :
    cls.manyBytes input = some (values, rest) ↔
      input = values ++ rest ∧ values ∈ cls.byteRegex.star.eval Empty.elim ∧ cls.Stops rest :=
  (Prefix.many_models (byteParser_models cls) input values rest).trans many_spec_iff

theorem mem_byteRegex_oneOrMore_iff :
    values ∈ cls.byteRegex.oneOrMore.eval Empty.elim ↔
      values ≠ [] ∧ values ∈ cls.byteRegex.star.eval Empty.elim := by
  rw [Expr.eval_oneOrMore, oneOrMore, Language.mem_mul, mem_byteRegex_star]
  constructor
  · rintro ⟨head, hhead, tail, htail, rfl⟩
    obtain ⟨b, hb, rfl⟩ := mem_letters.mp hhead
    have hall := And.intro (mem_byteRegex_singleton.mpr hb) (mem_byteRegex_star.mp htail)
    exact ⟨by simp, by simpa using hall⟩
  · rintro ⟨hnonempty, hall⟩
    cases values with
    | nil => contradiction
    | cons b bs =>
      exact ⟨[b], hall b List.mem_cons_self, bs,
        mem_byteRegex_star.mpr (fun x hx => hall x (List.mem_cons_of_mem _ hx)), rfl⟩

theorem oneOrMoreBytes_eq_some_iff :
    cls.oneOrMoreBytes input = some (values, rest) ↔
      input = values ++ rest ∧ values ∈ cls.byteRegex.oneOrMore.eval Empty.elim ∧ cls.Stops rest := by
  simp only [AsciiClass.oneOrMoreBytes, Option.filter_eq_some_iff, manyBytes_eq_some_iff,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, mem_byteRegex_oneOrMore_iff]
  tauto

theorem observe_manyBytes_iff {result : Prefix.Observation Silmaril.Formats.Tokenization.Bytes} :
    Prefix.observe cls.manyBytes input = some result ↔
      input = result.value ++ result.rest ∧
        result.value ∈ cls.byteRegex.star.eval Empty.elim ∧ cls.Stops result.rest ∧
        result.stop = result.value.length := by
  rw [AsciiClass.manyBytes, Prefix.observe_iff (Prefix.many_models (byteParser_models cls)),
    many_spec_iff]
  constructor
  · rintro ⟨⟨hsplit, hword, hstop⟩, consumed, hconsumed, hspan⟩
    have he : consumed = result.value := List.append_cancel_right (hconsumed.symm.trans hsplit)
    exact ⟨hsplit, hword, hstop, hspan.trans (congrArg List.length he)⟩
  · rintro ⟨hsplit, hword, hstop, hspan⟩
    exact ⟨⟨hsplit, hword, hstop⟩, result.value, hsplit, hspan⟩

end Silmaril.Proofs.Formats.Grammar.Alphabet.Prefix
