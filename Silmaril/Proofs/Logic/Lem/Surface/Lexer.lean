module

public import Silmaril.Logic.Lem.Surface.Lexer.Source.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs

public section

namespace Silmaril.Proofs.Logic.Lem.Surface.Lexer

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Lexer

@[simp] private theorem size_nil : byteSize [] = 0 := rfl

@[simp] private theorem size_app (xs ys : List Char) :
    byteSize (xs ++ ys) = byteSize xs + byteSize ys := by
  simp [byteSize, String.ofList_append]

@[simp] private theorem size_cons (c : Char) (xs : List Char) :
    byteSize (c :: xs) = c.utf8Size + byteSize xs := by
  rw [← List.singleton_append, size_app]
  simp [byteSize]

private theorem length_le_size (cs : List Char) : cs.length ≤ byteSize cs := by
  induction cs with
  | nil => simp
  | cons c cs ih => have := c.utf8Size_pos; simp only [List.length_cons, size_cons]; omega

@[simp] private theorem offset_advance (p : Position) (c : Char) :
    (advance p c).offset = p.offset + c.utf8Size := by
  unfold advance
  split <;> simp_all <;> rfl

@[simp] private theorem offset_by (p : Position) (xs : List Char) :
    (advanceBy p xs).offset = p.offset + byteSize xs := by
  induction xs generalizing p with
  | nil => simp [advanceBy]
  | cons c xs ih =>
    change (advanceBy (advance p c) xs).offset = _
    simp [ih, Nat.add_assoc]

private theorem word_spells (s : String) : Spelling (word s) s.toList := by
  have sym (x : String) : Spelling (.sym x) x.toList := by
    simpa using Spelling.sym x.toList
  unfold word
  split <;> first | apply sym | exact Spelling.bool _ | skip
  split
  · apply sym
  · simpa using Spelling.name s.toList

private def Lexeme (cs : List Char) (v : Kind × List Char × List Char) : Prop :=
  v.2.1 ≠ [] ∧ Spelling v.1 v.2.1 ∧ v.2.1 ++ v.2.2 = cs

private theorem decimal_digits (xs : List Char) (h : xs.all Char.isDigit = true) :
    digits 10 xs = xs.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0 := by
  unfold digits
  generalize 0 = a
  induction xs generalizing a with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.foldl_cons, digit, h.1, ↓reduceIte]
    exact ih h.2 _

private theorem number_spec (c : Char) (cs : List Char) (h : c.isDigit = true) :
    Lexeme (c :: cs) (number (c :: cs)) := by
  have dec : Lexeme (c :: cs) (.literal (.num (String.ofList ((c :: cs).takeWhile Char.isDigit))
      (digits 10 ((c :: cs).takeWhile Char.isDigit))),
      (c :: cs).takeWhile Char.isDigit, (c :: cs).dropWhile Char.isDigit) :=
    ⟨by simp [List.takeWhile_cons_of_pos h], .num _ _ (decimal_digits _),
      List.takeWhile_append_dropWhile⟩
  unfold number
  split <;> dsimp
  · rename_i b d ds heq
    split <;> split <;> first | exact dec | omega | skip
    all_goals
      rename_i he lt
      dsimp
      refine ⟨by simp, .num _ _ ?_, by simp [heq]⟩
      intro ha
      have hd : b.isDigit = true := (List.all_eq_true.mp ha) b (by simp)
      have hb : b.toLower = b := by
        simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
        simp only [Char.toLower, dite_eq_right (show ¬ (b.val ≥ 'A'.val ∧ b.val ≤ 'Z'.val) by
          intro hh
          exact (by decide : ¬ ('A'.val ≤ '9'.val)) (UInt32.le_trans hh.1 hd.2))]
      rw [hb] at he
      simp +decide [he] at hd
  · exact dec

private theorem charLit_close (cs : List Char) (n k) (h : charLit cs = some (n,k)) :
    cs.take k = cs.take (k-1) ++ ['\''] := by
  cases cs with
  | nil => simp [charLit] at h
  | cons c tail =>
    simp only [charLit] at h
    split at h
    · cases e : escape tail with
      | none => simp [e] at h
      | some pair =>
        obtain ⟨v, i⟩ := pair
        simp [e, guard] at h
        split at h <;> first | contradiction | simp at h
        rename_i he
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp he
        rw [← h.2, show i + 2 - 1 = i + 1 by omega]
        simp only [List.take_succ_cons, List.cons_append]
        rw [List.take_succ_eq_append_getElem hi, he]
    · simp only [guard, beq_iff_eq] at h
      split at h <;> first | contradiction | simp at h
      split at h <;> first | contradiction | simp at h
      rename_i he
      cases tail with
      | nil => simp at he
      | cons d ds => simp at he; simp [← h.2, he]

private theorem variable_text (xs : List Char) (h : xs.head?.any initial = true) :
    VariableText (xs.takeWhile continuation) := by
  cases xs with
  | nil => simp at h
  | cons c cs =>
    change initial c = true at h
    have hc : continuation c = true := by simp [continuation, h]
    exact ⟨c, _, List.takeWhile_cons_of_pos hc, h, List.all_takeWhile⟩

private theorem simple_spec (c : Char) (cs : List Char) (v) (h : simpleToken c cs = some v) :
    Lexeme (c :: cs) v := by
  unfold simpleToken at h
  split at h
  · cases h
    refine ⟨by simp, ?_, by simp⟩
    simpa only [String.toList_ofList] using word_spells (String.ofList (c :: cs.takeWhile continuation))
  split at h
  · cases h
    exact number_spec c cs ‹_›
  split at h
  · rename_i hc
    cases eq_of_beq hc
    dsimp only at h
    by_cases hn : cs.head? = some '\''
    · cases cs with
      | nil => simp at hn
      | cons d ds =>
        simp at hn
        subst d
        simp only [List.head?_cons, beq_self_eq_true, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
          guard] at h
        split at h <;> cases h
        exact ⟨by simp, .nvar (variable_text _ ‹_›), by simp⟩
    · simp only [beq_iff_eq, hn, ↓reduceIte, guard] at h
      split at h <;> cases h
      exact ⟨by simp, .tyvar (variable_text _ ‹_›), by simp⟩
  dsimp only at h
  split at h
  case' isTrue hc =>
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      cases cs with
      | nil => simp at hc
      | cons d ds =>
        obtain ⟨rfl, hd⟩ := hc
        simp at hd
        subst d
        cases h
        exact ⟨by simp, .escaped _, by simp⟩
  all_goals
    rcases cs with _ | ⟨d,ds⟩ <;> dsimp only at h
    case' cons =>
      split at h
      · cases h
        exact ⟨by simp, .sym _, rfl⟩
      split at h
      · rename_i hb
        cases h
        simp only [Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with hb | hb <;>
          have he := congrArg String.toList hb <;>
          simp only [String.toList_ofList] at he
        · change [c,d] = ['#','0'] at he
          cases he
          exact ⟨by simp, .bit false, rfl⟩
        · change [c,d] = ['#','1'] at he
          cases he
          exact ⟨by simp, .bit true, rfl⟩
      split at h
      · rename_i ha
        have he := congrArg String.toList (eq_of_beq ha)
        rw [String.toList_ofList] at he
        change [c,d] = ['#','\''] at he
        cases he
        cases e : charLit ds with
        | none => simp [e] at h
        | some pair =>
          obtain ⟨n,k⟩ := pair
          rw [e] at h
          cases h
          refine ⟨by simp, ?_, by simp⟩
          dsimp only
          rw [charLit_close ds n k e]
          exact .char _ _
    all_goals
      split at h
      · cases h
        exact ⟨by simp, .sym _, rfl⟩
      simp only [guard] at h
      split at h <;> cases h
      refine ⟨by simp, ?_, by simp⟩
      dsimp only
      split
      · exact .name _
      · exact .sym _

private def InRange (i j : Nat) (d : Diagnostic) : Prop :=
  i ≤ d.span.start.offset ∧ d.span.start.offset < d.span.stop.offset ∧ d.span.stop.offset ≤ j

/-- The suffix begins after a closing delimiter, at the offset given by
the bytes up to and including that delimiter. -/
private def Closed (p : Position) (cs delim : List Char) (q : Position) (rest : List Char) : Prop :=
  ∃ xs, cs = (xs ++ delim) ++ rest ∧ q.offset = p.offset + byteSize (xs ++ delim)

private theorem Closed.prepend {p q r cs delim rest} (h : Closed q cs delim r rest)
    (xs : List Char) (hq : q.offset = p.offset + byteSize xs) :
    Closed p (xs ++ cs) delim r rest := by
  obtain ⟨ys, rfl, hr⟩ := h
  exact ⟨xs ++ ys, by simp, by simp [hr, hq, Nat.add_assoc]⟩

private theorem directive_spec (p : Position) (cs) (q rest)
    (h : lineDirective p cs = some (q,rest)) :
    Closed (advance p '#') cs ['\n'] q rest := by
  unfold lineDirective at h
  simp only [guard] at h
  split at h <;> try contradiction
  dsimp at h
  split at h
  · rename_i rem he
    cases h
    refine ⟨cs.takeWhile (fun c => c != '\n' && c != '\r'), ?_, ?_⟩
    · simp [List.append_assoc, ← he]
    · simp [Nat.add_assoc, show '\n'.utf8Size = 1 from rfl]
  · cases h

private def CommentResult (a : Nat) (p : Position) (cs : List Char) :
    Except Diagnostic (Position × List Char) → Prop
  | .ok (q,rest) => Closed p cs ['*',')'] q rest
  | .error d => InRange a (p.offset + byteSize cs) d

private theorem CommentResult.prepend {a p q cs r} (h : CommentResult a q cs r)
    (xs : List Char) (hq : q.offset = p.offset + byteSize xs) :
    CommentResult a p (xs ++ cs) r := by
  cases r with
  | ok => exact Closed.prepend h xs hq
  | error => simpa [CommentResult, hq, Nat.add_assoc] using h

-- Track the closing delimiter even when the recursive call changes nesting depth.
private theorem comment_spec (start p : Position) (depth : Nat) (cs : List Char)
    (hs : start.offset < p.offset) :
    CommentResult start.offset p cs (comment start p depth cs) := by
  fun_induction comment start p depth cs
  · simp [CommentResult, InRange, hs]
  · rename_i ih
    exact (ih (by simp; omega)).prepend ['(', '*'] (offset_by ..)
  · exact ⟨[], rfl, offset_by ..⟩
  · rename_i ih
    exact (ih (by simp +zetaDelta; omega)).prepend ['*', ')'] (offset_by ..)
  · rename_i ih
    exact (ih (by simp; omega)).prepend [_] (by simp)

private def StringResult (a : Nat) (p : Position) (cs : List Char) :
    Except Diagnostic (Literal × Position × List Char) → Prop
  | .ok (s,q,rest) => (∃ raw text, s = .str raw text) ∧ Closed p cs ['"'] q rest
  | .error d => InRange a (p.offset + byteSize cs) d

private theorem StringResult.prepend {a p q cs r} (h : StringResult a q cs r)
    (xs : List Char) (hq : q.offset = p.offset + byteSize xs) :
    StringResult a p (xs ++ cs) r := by
  cases r with
  | ok => exact ⟨h.1, h.2.prepend xs hq⟩
  | error => simpa [StringResult, hq, Nat.add_assoc] using h

private theorem prefix_error (a : Nat) (p : Position) (c : Char) (xs cs : List Char)
    (ha : a ≤ p.offset) (hp : xs <+: cs) (message) :
    InRange a (p.offset + byteSize (c :: cs)) ⟨⟨p, advanceBy p (c :: xs)⟩, message⟩ := by
  obtain ⟨ys, rfl⟩ := hp
  have := c.utf8Size_pos
  simp [InRange, ha]
  omega

private theorem string_spec (start p : Position) (raw : String) (bytes : ByteArray)
    (n : Nat) (cs : List Char) (hs : start.offset < p.offset) (hn : cs.length ≤ n) :
    StringResult start.offset p cs (stringLit start p raw bytes n cs) := by
  fun_induction stringLit start p raw bytes n cs
  case case1 | case2 => simp [StringResult, InRange, hs]
  case case3 => exact ⟨⟨_, _, rfl⟩, [], rfl, by simp +zetaDelta⟩
  case case4 => simp +zetaDelta [StringResult, InRange]; omega
  case case5 c tail _ _ _ ih =>
    have ht := congrArg List.length (List.takeWhile_append_dropWhile (l := tail) (p := ws))
    simp only [List.length_cons, List.length_append] at hn ht
    have h := ih (by simp +zetaDelta; omega) (by omega)
    simpa using h.prepend ('\\' :: '\n' :: c :: tail.takeWhile ws) (offset_by ..)
  case case6 | case7 =>
    rename_i ih
    dsimp +zetaDelta only
    split
    · rename_i byte k he
      split
      · change InRange _ _ _
        exact prefix_error _ _ _ _ _ (Nat.le_of_lt hs) (List.take_prefix ..) _
      · have h := ih byte k (by simp; omega)
          (by simp only [List.length_drop, List.length_cons] at hn ⊢; omega)
        simpa only [List.cons_append, List.take_append_drop] using
          h.prepend ('\\' :: List.take k _) (offset_by ..)
    · change InRange _ _ _
      simp [InRange, Char.utf8Size_pos]; omega
  case case8 ih =>
    exact (ih (by simp; omega) (by simpa using hn)).prepend [_] (by simp)

private def ScanResult (acc : Array Token) (p : Position) (cs : List Char) :
    Except Diagnostic (Array Token) → Prop
  | .ok ts => ∃ us, Stream p.offset cs us ∧ ts.toList = acc.toList ++ us
  | .error d => InRange p.offset (p.offset + byteSize cs) d

private theorem ScanResult.skip {acc p q xs cs r} (h : ScanResult acc q cs r)
    (hv : Trivia xs) (hq : q.offset = p.offset + byteSize xs) :
    ScanResult acc p (xs ++ cs) r := by
  cases r with
  | ok ts =>
    obtain ⟨us, hu, he⟩ := h
    exact ⟨us, .skip hv (hq ▸ hu), he⟩
  | error =>
    simp only [ScanResult, InRange, hq, size_app] at *
    omega

private theorem ScanResult.token {acc p q g k xs cs r}
    (h : ScanResult (acc.push ⟨k, ⟨p,q⟩, g⟩) q cs r)
    (hne : xs ≠ []) (hk : Spelling k xs) (hq : q.offset = p.offset + byteSize xs) :
    ScanResult acc p (xs ++ cs) r := by
  cases r with
  | ok ts =>
    obtain ⟨us, hu, he⟩ := h
    exact ⟨⟨k, ⟨p,q⟩, g⟩ :: us, .token (t := ⟨k, ⟨p,q⟩, g⟩) hne hk hq hu, by simp [he]⟩
  | error =>
    simp only [ScanResult, InRange, hq, size_app] at *
    omega

private theorem budget {xs rest cs : List Char} {n : Nat}
    (hn : cs.length ≤ n+1) (hne : xs ≠ []) (h : xs ++ rest = cs) : rest.length ≤ n := by
  have := List.length_pos_iff.mpr hne
  rw [← h, List.length_append] at hn
  omega

-- Each recursive call loses at least one character. The string helper starts
-- on the tail with the same remaining budget as the outer scan.
private theorem scan_spec (p : Position) (g : Gap) (acc : Array Token) (n : Nat)
    (cs : List Char) (hn : cs.length ≤ n) :
    ScanResult acc p cs (scan p g acc n cs) := by
  fun_induction scan p g acc n cs
  case case1 => exact ⟨_, .eof .., Array.toList_push⟩
  case case2 => simp_all
  case case3 p g acc n cs ih =>
    have hc := comment_spec p (advanceBy p ['(','*']) 1 cs (by simp; have := '('.utf8Size_pos; omega)
    cases he : comment p (advanceBy p ['(','*']) 1 cs <;> rw [he] at hc
    · change InRange _ _ _
      simpa [CommentResult, Nat.add_assoc] using hc
    · rename_i v
      obtain ⟨q, rest⟩ := v
      obtain ⟨xs, rfl, hq⟩ := hc
      simp only [List.length_cons, List.length_append] at hn
      exact (ih q rest (by omega)).skip (.comment xs) (by simp [hq, Nat.add_assoc])
  case case4 c cs _ hw _ ih =>
    have ht : Trivia [c] := by
      simp only [ws, Bool.or_eq_true, beq_iff_eq] at hw
      rcases hw with (rfl | rfl) | rfl
      · exact .space
      · exact .tab
      · exact .lf
    exact (ih (by simpa using hn)).skip ht (by simp)
  case case5 =>
    change InRange _ _ _
    simp [InRange, Char.utf8Size_pos]
  case case6 hc q rest he _ _ _ _ _ ih =>
    cases eq_of_beq hc
    obtain ⟨xs, rfl, hq⟩ := directive_spec _ _ _ _ he
    simp only [List.length_cons, List.length_append] at hn
    exact (ih (by omega)).skip (.directive xs) (by simp [hq, Nat.add_assoc])
  case' case7 p g acc n c cs _ _ _ _ _ str simple back => dsimp +zetaDelta only
  case' case8 p g acc n c cs _ _ _ _ str simple back => dsimp +zetaDelta only
  all_goals
    split
    · rename_i hc
      cases eq_of_beq hc
      have hs := string_spec p (advance p '"') "" .empty n cs
        (by simp [Char.utf8Size_pos]) (by simpa using hn)
      cases he : stringLit p (advance p '"') "" .empty n cs <;> rw [he] at hs
      · change InRange _ _ _
        simpa [StringResult, Nat.add_assoc] using hs
      · rename_i v
        obtain ⟨s, q, rest⟩ := v
        obtain ⟨⟨raw, text, rfl⟩, xs, rfl, hq⟩ := hs
        simp only [List.length_cons, List.length_append] at hn
        exact (str (.str raw text) q rest (by omega)).token (by simp) (.str xs raw text)
          (by simp [hq, Nat.add_assoc])
    split
    · rename_i hc
      cases eq_of_beq hc
      split
      · rename_i rest he
        let ok := fun x => x != '`' && x != '\t' && x != '\n' && x != '"'
        have eq : ('`' :: cs.takeWhile ok ++ ['`']) ++ rest = '`' :: cs := by
          simp [List.append_assoc, ← he, ok]
        have h := (back rest (budget hn (by simp) eq)).token (by simp)
          (.backend (cs.takeWhile ok)) (by simp [ok, Nat.add_assoc])
        rwa [eq] at h
      · change InRange _ _ _
        exact prefix_error _ _ _ _ _ (Nat.le_refl _) (List.takeWhile_prefix _) _
    split
    · rename_i k xs rest he
      obtain ⟨hne,hk,eq⟩ := simple_spec c cs _ he
      have h := (simple k xs rest (budget hn hne eq)).token hne hk (offset_by ..)
      rwa [eq] at h
    · change InRange _ _ _
      simp [InRange, Char.utf8Size_pos]

private theorem tokenize_spec (filename source : String) :
    ScanResult #[] {file := filename} source.toList (tokenize filename source) :=
  scan_spec _ _ _ _ _ (by simpa [byteSize] using length_le_size source.toList)

theorem tokenize_stream {filename source ts} (h : tokenize filename source = .ok ts) :
    Stream 0 source.toList ts.toList := by
  have hs := tokenize_spec filename source
  rw [h] at hs
  obtain ⟨us, hu, he⟩ := hs
  simpa [he] using hu

theorem tokenize_error {filename source d} (h : tokenize filename source = .error d) :
    d.span.start.offset < d.span.stop.offset ∧ d.span.stop.offset ≤ source.utf8ByteSize := by
  have hs := tokenize_spec filename source
  rw [h] at hs
  simpa [ScanResult, InRange, byteSize] using hs

private theorem not_eof {k xs} (h : Spelling k xs) : k ≠ .eof := by
  cases h <;> intro he <;> cases he

theorem ends {i cs ts} (h : Stream i cs ts) :
    ∃ pre p g, ts = pre ++ [⟨.eof, ⟨p,p⟩, g⟩] ∧ p.offset = i + byteSize cs ∧
      ∀ t ∈ pre, t.kind ≠ .eof := by
  induction h with
  | eof p g => exact ⟨[], p, g, rfl, by simp, by simp⟩
  | skip _ _ ih => simpa [Nat.add_assoc] using ih
  | @token t xs cs ts _ hk hq _ ih =>
    obtain ⟨pre, p, g, he, ho, hn⟩ := ih
    exact ⟨t :: pre, p, g, by simp [he], by simp [ho, hq, Nat.add_assoc],
      by simpa using And.intro (not_eof hk) hn⟩

theorem length_le {i cs ts} (h : Stream i cs ts) : ts.length ≤ cs.length + 1 := by
  induction h with
  | eof => simp
  | skip _ _ ih => simp only [List.length_append]; omega
  | token hn _ _ _ ih =>
    have := List.length_pos_iff.mpr hn
    simp only [List.length_append, List.length_cons]
    omega

private theorem lower {i cs ts} (h : Stream i cs ts) :
    ∀ t ∈ ts, i ≤ t.span.start.offset := by
  induction h with
  | eof => simp
  | skip _ _ ih => intro t ht; have := ih t ht; omega
  | token _ _ hq _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.le_refl _
    · have := ih t ht; omega

theorem ordered {i cs ts} (h : Stream i cs ts) :
    ts.Pairwise (fun t u => t.span.stop.offset ≤ u.span.start.offset) := by
  induction h with
  | eof => simp
  | skip _ _ ih => exact ih
  | token _ _ _ hs ih => exact .cons (lower hs) ih

private theorem split_at {i cs ts t} (h : Stream i cs ts) (ht : t ∈ ts) (hne : t.kind ≠ .eof) :
    ∃ pre xs post, cs = pre ++ xs ++ post ∧ xs ≠ [] ∧ Spelling t.kind xs ∧
      t.span.start.offset = i + byteSize pre ∧ t.span.stop.offset = i + byteSize (pre ++ xs) := by
  induction h with
  | eof => simp_all
  | @skip _ ys _ _ _ _ ih =>
    obtain ⟨pre, xs, post, rfl, hn, hk, ha, hb⟩ := ih ht
    exact ⟨ys ++ pre, xs, post, by simp, hn, hk, by simp [ha, Nat.add_assoc],
      by simp [hb, Nat.add_assoc]⟩
  | @token u ys cs ts hn hk hq _ ih =>
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨[], ys, cs, rfl, hn, hk, by simp, hq⟩
    · obtain ⟨pre, xs, post, rfl, hn', hk', ha, hb⟩ := ih ht
      exact ⟨ys ++ pre, xs, post, by simp, hn', hk', by simp [ha, hq, Nat.add_assoc],
        by simp [hb, hq, Nat.add_assoc]⟩

theorem slice {source : String} {ts t} (h : Stream 0 source.toList ts) (ht : t ∈ ts)
    (hne : t.kind ≠ .eof) : ∃ xs, Slice source t.span xs ∧ xs ≠ [] ∧ Spelling t.kind xs := by
  obtain ⟨pre, xs, post, he, hn, hk, ha, hb⟩ := split_at h ht hne
  exact ⟨xs, ⟨pre, post, he, by simpa using ha, by simpa using hb⟩, hn, hk⟩

theorem extract {source s xs} (h : Slice source s xs) :
    source.toByteArray.extract s.start.offset s.stop.offset = (String.ofList xs).toByteArray := by
  obtain ⟨pre, post, he, ha, hb⟩ := h
  rw [← String.ofList_toList (s := source), he, ha, hb]
  simp only [byteSize, String.ofList_append, String.toByteArray_append, String.utf8ByteSize]
  rw [ByteArray.extract_append_size_left, ByteArray.extract_append_eq_right rfl]
  exact ByteArray.size_append

theorem bounds {source s xs} (h : Slice source s xs) (hn : xs ≠ []) :
    s.start.offset < s.stop.offset ∧ s.stop.offset ≤ source.utf8ByteSize := by
  obtain ⟨pre, post, he, ha, hb⟩ := h
  have := List.length_pos_iff.mpr hn
  have := length_le_size xs
  have he' : source.utf8ByteSize = byteSize (pre ++ xs ++ post) := by simp [← he, byteSize]
  simp only [ha, hb, he', size_app]
  omega

end Silmaril.Proofs.Logic.Lem.Surface.Lexer
