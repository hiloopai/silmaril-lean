module

public import Silmaril.Formats.Category.Parser.Monoidal.Thms
public import Mathlib.Data.Bool.Basic
public import Silmaril.Formats.Email.Eml.Thms
public import Silmaril.Formats.Email.Mime.Transfer.Thms

@[expose] public section

namespace Silmaril.Formats.Email
open CategoryTheory

/-- Independent retention of a raw link and of a parsed value, as in PR #7449. -/
@[ext] structure Retention where
  retainsRawLink : Bool
  retainsParsed : Bool
  deriving DecidableEq, Repr

namespace Retention

def none : Retention := ⟨false, false⟩
def rawLink : Retention := ⟨true, false⟩
def parsed : Retention := ⟨false, true⟩
def parsedPlusRaw : Retention := ⟨true, true⟩

instance : PartialOrder Retention where
  le p q := p.retainsRawLink ≤ q.retainsRawLink ∧ p.retainsParsed ≤ q.retainsParsed
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩

  le_antisymm _ _ h k := Retention.ext (le_antisymm h.1 k.1) (le_antisymm h.2 k.2)

instance : SemilatticeInf Retention where
  inf p q := ⟨p.retainsRawLink && q.retainsRawLink, p.retainsParsed && q.retainsParsed⟩
  inf_le_left _ _ := ⟨Bool.and_le_left _ _, Bool.and_le_left _ _⟩
  inf_le_right _ _ := ⟨Bool.and_le_right _ _, Bool.and_le_right _ _⟩
  le_inf _ _ _ h k := ⟨Bool.le_and h.1 k.1, Bool.le_and h.2 k.2⟩

instance : OrderTop Retention where
  top := parsedPlusRaw
  le_top _ := ⟨Bool.le_true _, Bool.le_true _⟩

instance : OrderBot Retention where
  bot := none
  bot_le _ := ⟨Bool.false_le _, Bool.false_le _⟩

instance (p q : Retention) : Decidable (p ≤ q) :=
  inferInstanceAs (Decidable (p.retainsRawLink ≤ q.retainsRawLink ∧ p.retainsParsed ≤ q.retainsParsed))

end Retention

abbrev Parser := Graded Retention DecoderParser

def parserGraph : Parser ⥤ Graded Retention FunRelParser := Graded.mapBase DecoderParser.toFunRel

namespace Eml

/-- The full recursive EML relation, represented on the shared byte carrier. -/
def readsRelation (q : Profile) : ByteRelationCat :=
  ⟨Interpretation, fun src v => Reads q src.toList v⟩

def readsParser (q : Profile) : RelParser := RelParser.ofByteRelation.obj (readsRelation q)

def plainDecoder : DecoderParser := ⟨ByteArray, _, Plain.parse?⟩

def mailDecoder : DecoderParser := ⟨ByteArray, _, hook.mail?⟩

def plainRelation : ByteUnambiguousRelationCat :=
  ⟨⟨_, EncRel.ofDecoder (Plain.parse? ∘ Bytes.data)⟩, EncRel.ofDecoder_functional _⟩

def mailRelation : ByteUnambiguousRelationCat :=
  ⟨⟨_, EncRel.ofDecoder (hook.mail? ∘ Bytes.data)⟩, EncRel.ofDecoder_functional _⟩

def mailParser : Parser := ⟨mailDecoder, .parsed⟩

/-- Retain acceptance and discard the mailbox value. -/
def mailAcceptance : Parser := ⟨⟨ByteArray, Unit, fun b => (hook.mail? b).map fun _ => ()⟩, .none⟩

def toMailAcceptance : mailParser ⟶ mailAcceptance :=
  ⟨⟨some, fun _ => (), fun h => congrArg (Option.map (fun _ : Dasl.Mail => ())) h⟩, by decide⟩

end Eml

namespace Mime.Transfer

def decodeRelation (r : Receiver) (k : Encoding) : FunEncCat Octets :=
  ⟨⟨Octets, Decodes r k⟩, Decodes.functional r k⟩

def decodeParser (r : Receiver) (k : Encoding) : FunRelParser :=
  (FunRelParser.ofFunEncCat Octets).obj (decodeRelation r k)

end Mime.Transfer
end Silmaril.Formats.Email
