module

public import Silmaril.Formats.JsonLines.Records.Defs
public import Silmaril.Prelude.KLBytes.Thms
import Init.Omega

/-! # Proofs: JSON Lines records (`Silmaril.Formats.JsonLines.Records.Thms`) -/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonLines.Records

open Silmaril.Formats Silmaril.Formats.JsonLines.Records

/-- A line found in `xs`: preceded by `pre`, which ends at a line boundary, and followed by LF
when it is terminated or by nothing when it is not. -/
def Good (xs : List UInt8) (l : Line) : Prop :=
  ∃ pre rest, xs = pre ++ l.content ++ rest ∧ pre.length = l.start ∧
    pre.count 0x0A = l.index ∧ (pre = [] ∨ pre.getLast? = some 0x0A) ∧ 0x0A ∉ l.content ∧
    (l.terminated = true → rest.head? = some 0x0A) ∧ (l.terminated = false → rest = [])

theorem good_linesLoop (xs : List UInt8) : ∀ (rest : List UInt8) (index start : Nat)
    (cur pre : List UInt8) (acc : List Line),
    xs = pre ++ cur.reverse ++ rest → pre.length = start → pre.count 0x0A = index →
    (pre = [] ∨ pre.getLast? = some 0x0A) → 0x0A ∉ cur → (∀ l ∈ acc, Good xs l) →
    ∀ l ∈ linesLoop rest index start cur acc, Good xs l := by
  intro rest
  induction rest with
  | nil =>
    intro index start cur pre acc hxs hlen hcount hlast hcur hacc l hl
    simp only [linesLoop, List.mem_reverse, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact ⟨pre, [], by simpa using hxs, hlen, hcount, hlast, by simpa using hcur,
        by simp, fun _ => rfl⟩
    · exact hacc l hl
  | cons b bs ih =>
    intro index start cur pre acc hxs hlen hcount hlast hcur hacc l hl
    simp only [linesLoop] at hl
    split at hl
    · rename_i hb
      have hb : b = 0x0A := by simpa using hb
      subst hb
      have hcur' : 0x0A ∉ cur.reverse := by simpa using hcur
      refine ih (index + 1) (start + cur.length + 1) [] (pre ++ cur.reverse ++ [0x0A]) _
        ?_ ?_ ?_ ?_ ?_ ?_ l hl
      · simpa using hxs
      · simp only [List.length_append, List.length_reverse, List.length_singleton]; omega
      · rw [List.count_append, List.count_append, List.count_eq_zero.mpr hcur', hcount]; simp
      · right; simp
      · simp
      · intro l' hl'
        simp only [List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact ⟨pre, 0x0A :: bs, by simpa using hxs, hlen, hcount, hlast, hcur',
            fun _ => rfl, by simp⟩
        · exact hacc l' hl'
    · rename_i hb
      refine ih index start (b :: cur) pre acc ?_ hlen hcount hlast ?_ hacc l hl
      · simpa using hxs
      · simp only [List.mem_cons, not_or]
        exact ⟨fun h => hb (by simp [← h]), hcur⟩

theorem good_of_mem_lines {t : KLBytes} {l : Line} (h : l ∈ lines t) :
    Good t.toBytes.toList l :=
  good_linesLoop _ _ 0 0 [] [] [] (by simp) rfl rfl (Or.inl rfl) (by simp) (by simp) l h

theorem lineStart?_of_mem_lines {t : KLBytes} {l : Line} (h : l ∈ lines t) :
    t.lineStart? l.index = some l.start := by
  obtain ⟨pre, rest, hxs, hlen, hcount, hlast, -, -, -⟩ := good_of_mem_lines h
  rw [KLBytes.lineStart?_eq_some, KLBytes.byteCount_eq, hxs, ← hlen, List.append_assoc,
    List.take_left]
  refine ⟨by simp, hcount, ?_⟩
  rcases hlast with rfl | hl
  · simp
  · right
    obtain ⟨p, rfl⟩ : ∃ p, pre = p ++ [0x0A] := List.getLast?_eq_some_iff.mp hl
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.append_assoc,
      List.take_left]
    rw [List.count_append] at hcount
    simp at hcount
    omega

theorem content_of_mem_lines {t : KLBytes} {l : Line} (h : l ∈ lines t) :
    ∃ hw : l.start + l.content.length ≤ t.byteCount,
      (t.slice l.start l.content.length hw).toBytes.toList = l.content := by
  obtain ⟨pre, rest, hxs, hlen, -, -, -, -, -⟩ := good_of_mem_lines h
  have hw : l.start + l.content.length ≤ t.byteCount := by
    rw [KLBytes.byteCount_eq, hxs]; simp; omega
  refine ⟨hw, ?_⟩
  rw [KLBytes.toList_slice, hxs, ← hlen, List.append_assoc, List.drop_left, List.take_left]

theorem lf_not_mem_content {t : KLBytes} {l : Line} (h : l ∈ lines t) : 0x0A ∉ l.content := by
  obtain ⟨_, _, _, _, _, _, h, _, _⟩ := good_of_mem_lines h
  exact h

theorem parseLines_error {cfg : Config} {eof : Nat} {e : Error} :
    ∀ {ls : List Line} {acc : List Record}, parseLines cfg eof ls acc = .error e →
      ∃ l ∈ ls, classify cfg eof l = .error e := by
  intro ls
  induction ls with
  | nil => intro acc h; simp [parseLines] at h
  | cons l ls ih =>
    intro acc h
    simp only [parseLines] at h
    split at h
    · rename_i e' he
      cases h
      exact ⟨l, by simp, he⟩
    · obtain ⟨l', hl', he⟩ := ih h
      exact ⟨l', by simp [hl'], he⟩
    · obtain ⟨l', hl', he⟩ := ih h
      exact ⟨l', by simp [hl'], he⟩

theorem parseLines_ok {cfg : Config} {eof : Nat} {rs : List Record} :
    ∀ {ls : List Line} {acc : List Record}, parseLines cfg eof ls acc = .ok rs →
      ∀ r ∈ rs, r ∈ acc ∨ ∃ l ∈ ls, classify cfg eof l = .ok (some r) := by
  intro ls
  induction ls with
  | nil =>
    intro acc h r hr
    simp only [parseLines, Except.ok.injEq] at h
    subst h
    exact Or.inl (by simpa using hr)
  | cons l ls ih =>
    intro acc h r hr
    simp only [parseLines] at h
    split at h
    · cases h
    · rcases ih h r hr with h' | ⟨l', hl', he⟩
      · exact Or.inl h'
      · exact Or.inr ⟨l', by simp [hl'], he⟩
    · rename_i r' hr'
      rcases ih h r hr with h' | ⟨l', hl', he⟩
      · simp only [List.mem_cons] at h'
        rcases h' with rfl | h'
        · exact Or.inr ⟨l, by simp, hr'⟩
        · exact Or.inl h'
      · exact Or.inr ⟨l', by simp [hl'], he⟩

theorem classify_error {cfg : Config} {eof : Nat} {l : Line} {e : Error}
    (h : classify cfg eof l = .error e) :
    e.line = l.index ∧ e.recordStart = l.start ∧
      (e.kind = .blankLine ∧ e.offset = l.start ∨
        e.kind = .missingFinalNewline ∧ e.offset = eof ∨
        ∃ je, e.kind = .json je ∧ e.offset = l.start + jsonOffset je ∧
          JsonDemo.parse l.content = .error je) := by
  unfold classify at h
  split at h
  · cases h
  split at h
  · cases h; simp
  split at h
  · split at h
    · cases h
    · cases h; simp
  split at h
  · cases h
  · rename_i je hje
    cases h
    simp [hje]

theorem classify_ok {cfg : Config} {eof : Nat} {l : Line} {r : Record}
    (h : classify cfg eof l = .ok (some r)) :
    r.line = l.index ∧ r.start = l.start ∧ JsonDemo.parse l.content = .ok r.value := by
  unfold classify at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · split at h <;> cases h
  split at h
  · rename_i v hv
    cases h
    simp [hv]
  · cases h

theorem parse_error_lineStart? {cfg : Config} {t : KLBytes} {e : Error}
    (h : parse cfg t = .error e) : t.lineStart? e.line = some e.recordStart := by
  obtain ⟨l, hl, he⟩ := parseLines_error h
  obtain ⟨h1, h2, -⟩ := classify_error he
  rw [h1, h2]; exact lineStart?_of_mem_lines hl

theorem parse_error_offset {cfg : Config} {t : KLBytes} {e : Error}
    (h : parse cfg t = .error e) :
    e.offset = match e.kind with
      | .json je => e.recordStart + jsonOffset je
      | .blankLine => e.recordStart
      | .missingFinalNewline => t.byteCount := by
  obtain ⟨l, -, he⟩ := parseLines_error h
  obtain ⟨-, h2, hk | hk | ⟨je, hk, ho, -⟩⟩ :=
    classify_error he
  · rw [hk.1, hk.2, h2]
  · rw [hk.1, hk.2]
  · rw [hk, ho, h2]

theorem parse_error_json {cfg : Config} {t : KLBytes} {e : Error} {je : JsonDemo.Error}
    (h : parse cfg t = .error e) (hk : e.kind = .json je) :
    ∃ len, ∃ hw : e.recordStart + len ≤ t.byteCount,
      JsonDemo.parse (t.slice e.recordStart len hw).toBytes.toList = .error je := by
  obtain ⟨l, hl, he⟩ := parseLines_error h
  obtain ⟨-, h2, hk' | hk' | ⟨je', hk', -, hp⟩⟩ :=
    classify_error he
  · rw [hk'.1] at hk; cases hk
  · rw [hk'.1] at hk; cases hk
  · rw [hk'] at hk; cases hk
    obtain ⟨hw, hc⟩ := content_of_mem_lines hl
    rw [h2]
    exact ⟨l.content.length, hw, by rw [hc, hp]⟩

theorem parse_record {cfg : Config} {t : KLBytes} {rs : List Record} {r : Record}
    (h : parse cfg t = .ok rs) (hr : r ∈ rs) :
    t.lineStart? r.line = some r.start ∧ ∃ len, ∃ hw : r.start + len ≤ t.byteCount,
      JsonDemo.parse (t.slice r.start len hw).toBytes.toList = .ok r.value := by
  rcases parseLines_ok h r hr with h' | ⟨l, hl, hc⟩
  · cases h'
  · obtain ⟨h1, h2, hp⟩ := classify_ok hc
    obtain ⟨hw, hcont⟩ := content_of_mem_lines hl
    rw [h1, h2]
    exact ⟨lineStart?_of_mem_lines hl, l.content.length, hw, by rw [hcont, hp]⟩

end Silmaril.Proofs.Formats.JsonLines.Records
