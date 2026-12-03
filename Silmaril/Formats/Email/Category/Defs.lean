module

public import Silmaril.Formats.Email.Eml.Thms
public import Silmaril.Formats.Email.Dasl.Thms
public import Mathlib.CategoryTheory.Category.Preorder

/-! # Profiles and parser morphisms

`ParserProfile` orders syntax coverage.  `raw` is the top bound because it makes
no IMF claim, and `none` is the bottom bound.  ASCII and UTF-8 are deliberately
incomparable.  The parser category keeps retained output separate from this
syntax order: a morphism carries the source bytes so that a raw CID projection
can be checked against the same source.
-/

@[expose] public section

namespace Silmaril.Formats.Email.Category

open Silmaril.Formats.Email
open Silmaril.Formats.Email.IMF
open Silmaril.Formats.Email.Dasl
open CategoryTheory

inductive ParserProfile where
  | none
  | modernAscii
  | receiveAscii
  | modernUtf8
  | receiveUtf8
  | raw
  deriving DecidableEq, Repr

namespace ParserProfile

def le : ParserProfile → ParserProfile → Prop
  | .none, _ => True
  | _, .raw => True
  | .raw, _ => False
  | .modernAscii, .modernAscii => True
  | .modernAscii, .receiveAscii => True
  | .receiveAscii, .receiveAscii => True
  | .modernUtf8, .modernUtf8 => True
  | .modernUtf8, .receiveUtf8 => True
  | .receiveUtf8, .receiveUtf8 => True
  | _, _ => False

instance : PartialOrder ParserProfile where
  le := le
  le_refl p := by cases p <;> decide
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide

def inf : ParserProfile → ParserProfile → ParserProfile
  | .none, _ | _, .none => .none
  | .raw, p | p, .raw => p
  | .modernAscii, .modernAscii => .modernAscii
  | .modernAscii, .receiveAscii | .receiveAscii, .modernAscii => .modernAscii
  | .receiveAscii, .receiveAscii => .receiveAscii
  | .modernUtf8, .modernUtf8 => .modernUtf8
  | .modernUtf8, .receiveUtf8 | .receiveUtf8, .modernUtf8 => .modernUtf8
  | .receiveUtf8, .receiveUtf8 => .receiveUtf8
  | _, _ => .none

def sup : ParserProfile → ParserProfile → ParserProfile
  | .raw, _ | _, .raw => .raw
  | .none, p | p, .none => p
  | .modernAscii, .modernAscii => .modernAscii
  | .modernAscii, .receiveAscii | .receiveAscii, .modernAscii => .receiveAscii
  | .receiveAscii, .receiveAscii => .receiveAscii
  | .modernUtf8, .modernUtf8 => .modernUtf8
  | .modernUtf8, .receiveUtf8 | .receiveUtf8, .modernUtf8 => .receiveUtf8
  | .receiveUtf8, .receiveUtf8 => .receiveUtf8
  | _, _ => .raw

instance : Lattice ParserProfile where
  inf := inf
  sup := sup
  le_inf a b c := by cases a <;> cases b <;> cases c <;> decide
  inf_le_left a b := by cases a <;> cases b <;> decide
  inf_le_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide

@[simp] theorem modernAscii_le_receiveAscii : modernAscii ≤ receiveAscii := by decide
@[simp] theorem modernUtf8_le_receiveUtf8 : modernUtf8 ≤ receiveUtf8 := by decide
@[simp] theorem modernAscii_le_raw : modernAscii ≤ raw := by decide
@[simp] theorem receiveAscii_le_raw : receiveAscii ≤ raw := by decide
@[simp] theorem modernUtf8_le_raw : modernUtf8 ≤ raw := by decide
@[simp] theorem receiveUtf8_le_raw : receiveUtf8 ≤ raw := by decide

theorem ascii_utf8_incomparable :
    ¬ modernAscii ≤ modernUtf8 ∧ ¬ modernUtf8 ≤ modernAscii := by decide

def accepts (p : ParserProfile) (source : ByteArray) : Prop :=
  match p with
  | .none => False
  | .modernAscii => Message.Accepts Wire.grammar .modern .rfc5322 source.data.toList
  | .receiveAscii => Message.Accepts Wire.grammar .receive .rfc5322 source.data.toList
  | .modernUtf8 => Message.Accepts Eml.grammar .utf8 .modern .rfc5322 source.data.toList
  | .receiveUtf8 => Message.Accepts Eml.grammar .utf8 .receive .rfc5322 source.data.toList
  | .raw => True

theorem accepts_receive {G : Message.Grammar} {e : Message.Edition}
    {source : List UInt8} (h : Message.Accepts G .modern e source) :
    Message.Accepts G .receive e source := by
  obtain ⟨reading, hreading⟩ := h
  exact ⟨reading, Message.reads_receive
    (fun _ => Wire.framed_receive) (fun _ _ => Wire.address_receive) hreading⟩

theorem accepts_mono {p q : ParserProfile} (h : p ≤ q) {source : ByteArray}
    (accepted : accepts p source) : accepts q source := by
  cases p <;> cases q <;> simp only [ParserProfile.le, accepts] at h accepted ⊢
  all_goals try contradiction
  all_goals try exact accepted
  all_goals try exact Wire.accepts_receive accepted
  all_goals try exact accepts_receive accepted

end ParserProfile

structure Parser where
  profile : ParserProfile
  parse : ByteArray → Option Object

namespace Parser

@[ext] structure Hom (P Q : Parser) where
  map : ByteArray → Object → Object
  preserves : ∀ source object, P.parse source = some object →
    Q.parse source = some (map source object)
  profile : P.profile ≤ Q.profile

instance : Category Parser where
  Hom := Hom
  id P :=
    { map := fun _ object => object
      preserves := by intro source object h; simpa
      profile := le_rfl }
  comp f g :=
    { map := fun source object => g.map source (f.map source object)
      preserves := by
        intro source object h
        exact g.preserves source (f.map source object) (f.preserves source object h)
      profile := le_trans f.profile g.profile }

@[simp] theorem id_map (P : Parser) : (𝟙 P : P ⟶ P).map = fun _ object => object := rfl

theorem comp_map {P Q R : Parser} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).map = fun source object => g.map source (f.map source object) := rfl

def raw : Parser where
  profile := .raw
  parse source := some (.bare (RawCid.ofBytes source))

def parsedCore : Parser where
  profile := .modernAscii
  parse source := (Eml.hook.mail? source).map fun mail =>
    .parsed (Parsed.project .core .preserve mail)

def parsedStructured : Parser where
  profile := .modernAscii
  parse source := (Eml.hook.mail? source).map fun mail =>
    .parsed (Parsed.project .structured .preserve mail)

def parsedRaw : Parser where
  profile := .modernAscii
  parse source := (Eml.hook.mail? source).map fun mail =>
    .parsedRaw ⟨Parsed.project .structured .preserve mail, RawCid.ofBytes source⟩

def coreToRaw : parsedCore ⟶ raw where
  map source _ := .bare (RawCid.ofBytes source)
  preserves source object h := by simp [raw]
  profile := ParserProfile.modernAscii_le_raw

def structuredToRaw : parsedStructured ⟶ raw where
  map source _ := .bare (RawCid.ofBytes source)
  preserves source object h := by simp [raw]
  profile := ParserProfile.modernAscii_le_raw

def rawPairToRaw : parsedRaw ⟶ raw where
  map source _ := .bare (RawCid.ofBytes source)
  preserves source object h := by simp [raw]
  profile := ParserProfile.modernAscii_le_raw

def rawPairToStructured : parsedRaw ⟶ parsedStructured where
  map _ object := match object with
    | .parsedRaw both => .parsed both.parsed
    | other => other
  preserves source object h := by
    cases mail : Eml.hook.mail? source with
    | none => simp [parsedRaw, parsedStructured, mail] at h
    | some mail =>
      simp [parsedRaw, parsedStructured, mail] at h
      cases h
      rfl
  profile := le_rfl

def structuredToCore : parsedStructured ⟶ parsedCore where
  map _ object := match object with
    | .parsed view => .parsed view.toCore
    | other => other
  preserves source object h := by
    cases mail : Eml.hook.mail? source with
    | none => simp [parsedStructured, parsedCore, mail] at h
    | some mail =>
      simp [parsedStructured, parsedCore, mail] at h
      cases h
      simp [Parsed.toCore_project]
  profile := le_rfl

end Parser

def parserCategoryToProfiles : Parser ⥤ (ParserProfile) where
  obj P := P.profile
  map f := CategoryTheory.homOfLE f.profile
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end Silmaril.Formats.Email.Category
