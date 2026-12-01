module

public import Silmaril.Formats.Email.IMF.Message.Defs

public section

namespace Silmaril.Proofs.Formats.Email.IMF.Message

open Silmaril.Formats.Email.IMF Silmaril.Formats.Email.IMF.FieldValues
open Silmaril.Formats.Email.IMF.Message

variable {G H : Grammar} {p q : Profile} {e : Edition} {wire : Octets} {r : Reading}

private theorem surface_mono (inc : Includes G H p q) {s src}
    (h : SurfaceOn G.lexicon p src s) : SurfaceOn H.lexicon q src s :=
  ⟨h.1, h.2.1.imp_right inc.obsolete, fun c hc => inc.lexical _ _ _ (h.2.2 c hc)⟩

private theorem body_mono (inc : Includes G H p q) {src} (k : Rule) (w : k.Witness)
    (h : k.Matches G p src w) : k.Matches H q src w := by
  cases k <;> try first | exact surface_mono inc h | exact inc.address _ _ h
  cases w <;> first | exact surface_mono inc h | exact inc.address _ _ h

private theorem header_mono (inc : Includes G H p q) {f : Form} {h : Header}
    (ok : h.Valid G p e f) : h.Valid H q e f := by
  refine ⟨ok.1, ?_, ok.2.2.1, body_mono inc _ _ ok.2.2.2⟩
  cases f with
  | current => exact ok.2.1
  | obsolete => exact ⟨inc.obsolete ok.2.1.1, ok.2.1.2⟩

theorem reads_mono (inc : Includes G H p q) (h : Reads G p e wire r) :
    Reads H q e wire r := by
  refine ⟨h.1, inc.framed _ h.2.1, ?_, fun f hf => header_mono inc (h.2.2.2 f hf)⟩
  obtain ⟨layout, body⟩ := r
  cases layout with
  | current => exact h.2.2.1
  | obsolete => exact inc.obsolete h.2.2.1

theorem reads_receive
    (hf : ∀ f, G.framed .modern f → G.framed .receive f)
    (ha : ∀ s a, G.address .modern s a → G.address .receive s a)
    (h : Reads G .modern e wire r) : Reads G .receive e wire r :=
  reads_mono ⟨fun _ => rfl, hf, fun _ _ _ x => Or.inl (x.resolve_right (by simp)), ha⟩ h

private theorem allows_6854 {f : Form} (k : Rule) (w : k.Witness)
    (ok : k.allows .rfc5322 f w) : k.allows .rfc6854 f w := by
  cases k <;> try exact ok
  all_goals cases w <;> first | exact ok | contradiction

theorem reads_6854 (h : Reads G p .rfc5322 wire r) : Reads G p .rfc6854 wire r := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro field hm
  obtain ⟨hn, hf, hw, hb⟩ := h.2.2.2 field hm
  exact ⟨hn, hf, allows_6854 _ _ hw, hb⟩

theorem header_of_reads (h : Reads G p e wire r) {raw : RawField} (mem : raw ∈ r.frame.fields) :
    ∃ w, (Header.mk raw w).Valid G p e r.layout.form := by
  obtain ⟨⟨f, w⟩, hf, rfl⟩ := List.mem_map.mp mem
  exact ⟨w, h.2.2.2 _ hf⟩

theorem field_readsAt {L : Lexicon} {W V : Type} {g : Production W V} {v : V} {body : Option Octets}
    {before after : List RawField} {field : RawField}
    (h : g.Reads L p field.body v) :
    let start := field.bodyStart before
    g.ReadsAt L p (Frame.mk (before ++ field :: after) body).wire
      start (start + field.body.length) v := by
  let lead := before.flatMap RawField.wire ++ field.name ++ field.beforeColon ++ [58]
  let tailBytes := [13, 10] ++ after.flatMap RawField.wire ++ body.elim [] (fun bs => [13, 10] ++ bs)
  have split : (Frame.mk (before ++ field :: after) body).wire = lead ++ field.body ++ tailBytes := by
    simp [Frame.wire, lead, tailBytes, List.flatMap_append, RawField.wire, List.append_assoc]
  change g.ReadsAt _ _ _ lead.length (lead.length + field.body.length) v
  rw [split]
  refine ⟨Nat.le_add_right .., by simp, ?_⟩
  simpa [List.append_assoc] using h

private theorem block_excludes {b : Block} (hb : b.valid) {t : Tag}
    (ht : t.regular) (single : t.repeatable = false) : t ∉ b.headers.map Header.tag := by
  intro hm
  obtain ⟨h, mem, rfl⟩ := List.mem_map.mp hm
  cases b with
  | trace path first more extensions =>
    simp only [Block.valid, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true,
      beq_iff_eq] at hb
    simp only [Block.headers, List.mem_append, List.mem_cons, Option.mem_toList] at mem
    rcases mem with ((hp | rfl | hm) | hx)
    · rw [hb.1.1.1 h hp] at ht; contradiction
    · rw [hb.1.1.2] at ht; contradiction
    · rw [hb.1.2 h hm] at ht; contradiction
    · rw [hb.2 h hx] at single; contradiction
  | resent xs =>
    simp only [Block.valid, Bool.and_eq_true, List.all_eq_true] at hb
    have hr := hb.1 h mem
    generalize h.tag = tag at ht hr
    cases tag <;> contradiction

private theorem count_suffix {bs : List Block} {xs : List Header} {body : Option Octets}
    (blocks : bs.all Block.valid) {t : Tag} (ht : t.regular) (single : t.repeatable = false) :
    ((Reading.mk (.current bs xs) body).frame.fields.map RawField.tag).count t =
      (xs.map Header.tag).count t := by
  have absent : t ∉ (bs.flatMap Block.headers).map Header.tag := by
    intro hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
    obtain ⟨b, hb, hf⟩ := List.mem_flatMap.mp hf
    exact block_excludes (List.all_eq_true.mp blocks b hb) ht single (List.mem_map.mpr ⟨f, hf, rfl⟩)
  change (((bs.flatMap Block.headers ++ xs).map Header.raw).map RawField.tag).count t = _
  simp only [List.map_map]
  change ((bs.flatMap Block.headers ++ xs).map Header.tag).count t = _
  rw [List.map_append, List.count_append, List.count_eq_zero.mpr absent, Nat.zero_add]

theorem modern_required (h : Reads G .modern e wire r) :
    let tags := r.frame.fields.map RawField.tag
    tags.count .date = 1 ∧ tags.count .from_ = 1 := by
  obtain ⟨l, body⟩ := r
  cases l with
  | obsolete => cases h.2.2.1
  | current bs xs =>
    obtain ⟨blocks, _, card⟩ := h.2.2.1
    dsimp only
    rw [count_suffix blocks (t := .date) rfl rfl, count_suffix blocks (t := .from_) rfl rfl]
    simp only [cardinality, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at card
    exact card.1.1

theorem modern_regular_count (h : Reads G .modern e wire r) {t : Tag}
    (ht : t.regular) (single : t.repeatable = false) :
    (r.frame.fields.map RawField.tag).count t ≤ 1 := by
  obtain ⟨l, body⟩ := r
  cases l with
  | obsolete => cases h.2.2.1
  | current bs xs =>
    obtain ⟨blocks, _, card⟩ := h.2.2.1
    rw [count_suffix blocks ht single]
    by_cases mem : t ∈ xs.map Header.tag
    · simp only [cardinality, Bool.and_eq_true, List.all_eq_true] at card
      simpa [single] using card.1.2 t mem
    · simp [List.count_eq_zero.mpr mem]

theorem simple_reads {ds fs author : Octets} {d : DateTime} {body : Option Octets}
    (hd : SurfaceOn G.lexicon .modern ds (dateTime.surface d))
    (ha : G.address .modern fs (.mailboxList author []))
    (hf : G.framed .modern (simple ds fs author d body).frame) :
    let s := simple ds fs author d body
    Reads G .modern e s.frame.wire s := by
  refine ⟨rfl, hf, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro h mem
  simp only [simple, Layout.headers, List.flatMap_nil, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨rfl, ⟨rfl, nofun⟩, rfl, hd⟩
  · exact ⟨rfl, ⟨rfl, nofun⟩, rfl, ha⟩

end Silmaril.Proofs.Formats.Email.IMF.Message
