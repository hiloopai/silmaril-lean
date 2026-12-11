module

public import Silmaril.Formats.Email.Profile.Defs

public import Silmaril.Formats.Category.Parser.Monoidal.Thms
public import Mathlib.Data.Bool.Basic
public import Silmaril.Formats.Email.Eml.Thms
public import Silmaril.Formats.Email.Mime.Transfer.Thms

@[expose] public section

namespace Silmaril.Formats.Email
open CategoryTheory

abbrev GradedParser := Graded Retention DecoderParser

def parserGraph : GradedParser ⥤ Graded Retention FunRelParser := Graded.mapBase DecoderParser.toFunRel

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

def mailParser : GradedParser := ⟨mailDecoder, .parsed⟩

/-- Retain acceptance and discard the mailbox value. -/
def mailAcceptance : GradedParser := ⟨⟨ByteArray, Unit, fun b => (hook.mail? b).map fun _ => ()⟩, .none⟩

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
