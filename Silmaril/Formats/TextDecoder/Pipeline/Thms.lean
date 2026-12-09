module

public import Silmaril.Formats.TextDecoder.Pipeline.Defs
public import Silmaril.Formats.TextDecoder.String.Thms
import Silmaril.Proofs.Formats.TextDecoder.Pipeline

/-!
# End-to-end pipelines: functors and laws

* `charsToText : CharDecoder ⥤ ListHomDecoder String` decodes a sequence to
  `String.ofList (l.map X.dec)` (`charsToText_dec`).
* `charsToUtf8 : CharDecoder ⥤ ListHomDecoder ByteString` produces the UTF-8
  encoding of that text (`charsToUtf8_dec`).
* `partialCharsToText : PCharDecoder ⥤ ListDecoder (Option String)` fails
  exactly when some symbol is rejected (`partialCharsToText_eq_none_iff`), and
  agrees with `charsToText` on total decoders (`partialCharsToText_total`).
  `concatOpt` is a monoid homomorphism up to failure (`concatOpt_append`).
* Lax renamings only give graph extension (`concatOpt_extends_of_lax`);
  `concatOpt_lax_not_natural` shows that equality fails.
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

open CategoryTheory

variable {α β τ : Type}

theorem concatOpt_map [Monoid τ] (d : β → Option τ) (r : α → β) (l : List α) :
    concatOpt d (l.map r) = concatOpt (d ∘ r) l :=
  Proofs.Formats.TextDecoder.concatOpt_map d r l

theorem concatOpt_eq_none_iff [Monoid τ] {d : α → Option τ} {l : List α} :
    concatOpt d l = none ↔ ∃ a ∈ l, d a = none :=
  Proofs.Formats.TextDecoder.concatOpt_eq_none_iff

theorem concatOpt_some [Monoid τ] (d : α → τ) (l : List α) :
    concatOpt (fun a => some (d a)) l = some (concat d l) :=
  Proofs.Formats.TextDecoder.concatOpt_some d l

theorem concatOpt_append [Monoid τ] (d : α → Option τ) (l l' : List α) :
    concatOpt d (l ++ l') =
      (concatOpt d l).bind fun x => (concatOpt d l').map (x * ·) :=
  Proofs.Formats.TextDecoder.concatOpt_append d l l'

theorem concatOpt_extends_of_lax [Monoid τ] {d : α → Option τ} {e : β → Option τ}
    {r : α → β} (h : Extends d (e ∘ r)) :
    Extends (concatOpt d) (fun l => concatOpt e (l.map r)) :=
  Proofs.Formats.TextDecoder.concatOpt_extends_of_lax h

/-- Lax renamings do not commute with `concatOpt`: the identity renaming from
a rejecting to an accepting decoder. -/
theorem concatOpt_lax_not_natural :
    concatOpt (fun _ : Unit => (none : Option String)) [()] ≠
      concatOpt (fun _ : Unit => some "a") ([()].map id) :=
  Proofs.Formats.TextDecoder.concatOpt_lax_not_natural

theorem concat_singleton_eq_ofList (d : α → Char) (l : List α) :
    concat (fun a => String.singleton (d a)) l = String.ofList (l.map d) :=
  Proofs.Formats.TextDecoder.concat_singleton_eq_ofList d l

theorem concat_utf8Char_eq_utf8 (d : α → Char) (l : List α) :
    (concat (fun a => utf8Char (d a)) l).toList = Unicode.utf8 (String.ofList (l.map d)) :=
  Proofs.Formats.TextDecoder.concat_utf8Char_eq_utf8 d l

/-! ## Functors -/

/-- Partial sequence decoding: natural for strict renamings. -/
def concatOptFunctor (τ : Type) [Monoid τ] : Decoder (Option τ) ⥤ ListDecoder (Option τ) where
  obj X := ⟨X.Src, concatOpt X.dec⟩
  map f := ⟨f.ren, fun l => (concatOpt_map _ _ l).trans (congrArg (concatOpt · l) (funext f.comm))⟩

/-- Total character decoders to homomorphic text decoders: singleton, then concatenate. -/
def charsToText : CharDecoder ⥤ ListHomDecoder String :=
  Decoder.post String.singleton ⋙ concatHomFunctor String

/-- Total character decoders to homomorphic byte decoders: per-character UTF-8,
then concatenate. -/
def charsToUtf8 : CharDecoder ⥤ ListHomDecoder ByteString :=
  Decoder.post utf8Char ⋙ concatHomFunctor ByteString

/-- Partial character decoders to partial text decoders; rejection propagates. -/
def partialCharsToText : PCharDecoder ⥤ ListDecoder (Option String) :=
  Decoder.post (Option.map String.singleton) ⋙ concatOptFunctor String

theorem charsToText_dec (X : CharDecoder) (l : List X.Src) :
    (charsToText.obj X).obj.dec l = String.ofList (l.map X.dec) :=
  concat_singleton_eq_ofList X.dec l

theorem charsToUtf8_dec (X : CharDecoder) (l : List X.Src) :
    ((charsToUtf8.obj X).obj.dec l).toList = Unicode.utf8 (String.ofList (l.map X.dec)) :=
  concat_utf8Char_eq_utf8 X.dec l

theorem charsToText_map_ren {X Y : CharDecoder} (f : X ⟶ Y) :
    (charsToText.map f).hom.ren = f.ren := rfl

theorem partialCharsToText_map_ren {X Y : PCharDecoder} (f : X ⟶ Y) :
    (partialCharsToText.map f).ren = f.ren := rfl

theorem partialCharsToText_total (X : CharDecoder) (l : List X.Src) :
    (partialCharsToText.obj (totalToPartial.obj X)).dec l = some ((charsToText.obj X).obj.dec l) :=
  concatOpt_some (fun a => String.singleton (X.dec a)) l

theorem partialCharsToText_eq_none_iff (X : PCharDecoder) (l : List X.Src) :
    (partialCharsToText.obj X).dec l = none ↔ ∃ a ∈ l, X.dec a = none := by
  refine concatOpt_eq_none_iff.trans ?_
  simp only [Decoder.post, Function.comp, Option.map_eq_none_iff]
  exact Iff.rfl

end Silmaril.Formats.TextDecoder
