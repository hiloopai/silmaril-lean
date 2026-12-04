module

public import Silmaril.Formats.Email.Category.Defs
public import Silmaril.Formats.Category.Parser.Thms

@[expose] public section

namespace Silmaril.Formats.Email
open CategoryTheory

/-- The graded graph retains both the success square and its retention inequality. -/
def parserGraphFullyFaithful : parserGraph.FullyFaithful :=
  Graded.mapBaseFullyFaithful DecoderParser.toFunRelFullyFaithful

namespace Retention

theorem none_le_rawLink : none ≤ rawLink := by decide
theorem parsed_le_parsedPlusRaw : parsed ≤ parsedPlusRaw := by decide
theorem rawLink_not_le_parsed : ¬ rawLink ≤ parsed := by decide
theorem parsed_not_le_rawLink : ¬ parsed ≤ rawLink := by decide

end Retention

namespace Eml

def strictToReceive (q : Profile) :
    readsRelation { q with transfer := .strict } ⟶ readsRelation { q with transfer := .receive } :=
  ⟨id, fun _ _ h => strict_reads_receive h⟩

def strictToReceiveParser (q : Profile) :
    readsParser { q with transfer := .strict } ⟶ readsParser { q with transfer := .receive } :=
  RelParser.ofByteRelation.map (strictToReceive q)

theorem reads_exact_octets {q : Profile} {src : Bytes} {v : Interpretation}
    (h : (readsRelation q).rel src v) : v.message.frame.wire = src.toList := exact_octets h

theorem plainRelation_sound {src : Bytes} {r} (h : plainRelation.obj.rel src r) :
    (readsRelation {}).rel src (.plain r) := parse_sound h

theorem mailRelation_sound {src : Bytes} {m} (h : mailRelation.obj.rel src m) :
    ∃ r, (readsRelation {}).rel src (.plain r) ∧ project? r = some m := hook_sound h

end Eml
end Silmaril.Formats.Email
