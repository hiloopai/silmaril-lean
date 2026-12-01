module

public import Silmaril.Formats.Email.IMF.Message.Defs
import Silmaril.Proofs.Formats.Email.IMF.Message.Laws

/-! # Whole-message inclusions, occurrences and exact-source adapters -/

public section

namespace Silmaril.Formats.Email.IMF.Message

open FieldValues

variable {G H : Grammar} {p q : Profile} {e : Edition} {wire : Octets} {r : Reading}

theorem reads_mono (inc : Includes G H p q) (h : Reads G p e wire r) :
    Reads H q e wire r :=
  Proofs.Formats.Email.IMF.Message.reads_mono inc h

theorem reads_receive
    (hf : ∀ f, G.framed .modern f → G.framed .receive f)
    (ha : ∀ s a, G.address .modern s a → G.address .receive s a)
    (h : Reads G .modern e wire r) : Reads G .receive e wire r :=
  Proofs.Formats.Email.IMF.Message.reads_receive hf ha h

theorem reads_6854 (h : Reads G p .rfc5322 wire r) : Reads G p .rfc6854 wire r :=
  Proofs.Formats.Email.IMF.Message.reads_6854 h

theorem header_of_reads (h : Reads G p e wire r) {raw : RawField} (mem : raw ∈ r.frame.fields) :
    ∃ w, (Header.mk raw w).Valid G p e r.layout.form :=
  Proofs.Formats.Email.IMF.Message.header_of_reads h mem

theorem field_readsAt {L : Lexicon} {W V : Type} {g : Production W V} {v : V} {body : Option Octets}
    {before after : List RawField} {field : RawField}
    (h : g.Reads L p field.body v) :
    let start := field.bodyStart before
    g.ReadsAt L p (Frame.mk (before ++ field :: after) body).wire
      start (start + field.body.length) v :=
  Proofs.Formats.Email.IMF.Message.field_readsAt h

theorem modern_required (h : Reads G .modern e wire r) :
    let tags := r.frame.fields.map RawField.tag
    tags.count .date = 1 ∧ tags.count .from_ = 1 :=
  Proofs.Formats.Email.IMF.Message.modern_required h

theorem modern_regular_count (h : Reads G .modern e wire r) {t : Tag}
    (ht : t.regular) (single : t.repeatable = false) :
    (r.frame.fields.map RawField.tag).count t ≤ 1 :=
  Proofs.Formats.Email.IMF.Message.modern_regular_count h ht single

theorem simple_reads {ds fs author : Octets} {d : DateTime} {body : Option Octets}
    (hd : SurfaceOn G.lexicon .modern ds (dateTime.surface d))
    (ha : G.address .modern fs (.mailboxList author []))
    (hf : G.framed .modern (simple ds fs author d body).frame) :
    let s := simple ds fs author d body
    Reads G .modern e s.frame.wire s :=
  Proofs.Formats.Email.IMF.Message.simple_reads hd ha hf

/-- From an interpreted Date and a single-author reading, carry the very
same timestamp witness into a modern message on the supplied frame. -/
theorem simple_of_date_reads {ds fs author : Octets} {dateValue : MailDate.DateTime} {body : Option Octets}
    (hd : dateTime.Reads G.lexicon .modern ds dateValue)
    (ha : G.address .modern fs (.mailboxList author []))
    (hf : G.framed .modern ⟨[⟨"Date".toUTF8.data.toList, [], ds⟩, ⟨"From".toUTF8.data.toList, [], fs⟩], body⟩) :
    ∃ d : DateTime, d.interpret? = some dateValue ∧
      let s := simple ds fs author d body
      Reads G .modern e s.frame.wire s :=
  let ⟨d, hs, hv, hi⟩ := hd
  ⟨d, hi, simple_reads ⟨hs, hv⟩ ha hf⟩

theorem accepts_mono (inc : Includes G H p q) (h : Accepts G p e wire) :
    Accepts H q e wire :=
  let ⟨r, hr⟩ := h; ⟨r, reads_mono inc hr⟩

end Silmaril.Formats.Email.IMF.Message
