module

public import Silmaril.Markup.Compare.Portable.Defs
public import Silmaril.Proofs.Markup.Compare.Portable.Html

/-! # The modelled browser parser on the portable subset

`Browser.parseInput (.fragment ctx)` returns `browserNodes ts` on the source of
every `Fragment ts`, for every supported "in body" context `ctx`.

The tokenizer emits exactly `tokensList ts` followed by end of file. The tree
builder is followed through its node arena: `Good` says children have larger
ids than their parent, which makes the fuel of `State.toNodes` irrelevant and
lets a subtree be read independently of later insertions elsewhere. -/

@[expose] public section

namespace Silmaril.Proofs.Markup.Compare.Portable.Browser

open Silmaril.Markup.Compare.Portable
open Silmaril.Proofs.Markup.Compare.Portable
open Silmaril.Parse.Html.Browser
open Silmaril.Parse.Html.Browser.Tree
open Silmaril.Parse.Html.Browser.Tokenize

/-! ## Characters -/

theorem char_le {a c : Char} : a ≤ c ↔ a.toNat ≤ c.toNat := Iff.rfl

theorem tagRest_range {c : Char} (h : tagRestChar c = true) :
    (97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨
      c.toNat = 45 := by
  simp only [tagRestChar, tagStartChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, char_le] at h
  rcases h with (h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (by rw [h]; rfl))

theorem tagRestChar_facts {c : Char} (h : tagRestChar c = true) :
    isWs c = false ∧ c ≠ '/' ∧ c ≠ '>' ∧ c ≠ '\r' ∧ nameChar c = c := by
  have hr := tagRest_range h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases hw : isWs c with
    | false => rfl
    | true =>
        simp only [isWs, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with ((rfl | rfl) | rfl) | h12
        all_goals first | (revert hr; decide) | omega
  · intro e; subst e; revert hr; decide
  · intro e; subst e; revert hr; decide
  · intro e; subst e; revert hr; decide
  · have h1 : ('A' ≤ c && c ≤ 'Z') = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, char_le]
      rcases hr with h | h | h
      · right; show ¬ c.toNat ≤ 90; omega
      · left; show ¬ 65 ≤ c.toNat; omega
      · left; show ¬ 65 ≤ c.toNat; omega
    have h2 : (c.toNat == 0) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [nameChar, lowerAscii, h1, Bool.false_eq_true, ↓reduceIte, nul, h2]

theorem textChar_facts {c : Char} (h : textChar c = true) :
    c ≠ '<' ∧ c ≠ '&' ∧ c ≠ '\r' ∧ c.toNat ≠ 0 := by
  simp only [textChar, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-! ## Tokens -/

mutual
/-- The tokens of a subset tree. -/
def tokensOf : Tree → List Token
  | .text cs => cs.map .character
  | .element n cs => .startTag n [] false :: (tokensList cs ++ [.endTag n])

def tokensList : List Tree → List Token
  | [] => []
  | t :: ts => tokensOf t ++ tokensList ts
end

theorem tag_name (isEnd : Bool) :
    ∀ (l : List Char) (fuel : Nat) (acc : List Char) (rest : List Char),
    (∀ c ∈ l, tagRestChar c = true) → l.length < fuel →
    tag isEnd fuel .tagName { name := acc } (l ++ '>' :: rest) =
      .emit (({ name := l.reverse ++ acc } : TagAcc).token isEnd) rest
  | [], fuel + 1, acc, rest, _, _ => by simp [tag, isWs]
  | c :: l, fuel + 1, acc, rest, h, hf => by
      obtain ⟨hw, hs, hg, _, hn⟩ := tagRestChar_facts (h c (by simp))
      have ih := tag_name isEnd l fuel (c :: acc) rest
        (fun d hd => h d (by simp [hd])) (by simp at hf; omega)
      simp only [List.cons_append, tag, hw, hn]
      simpa [hs, hg] using ih

theorem token_start (n : String) :
    ({ name := n.toList.reverse ++ [] } : TagAcc).token false = .startTag n [] false := by
  simp [TagAcc.token, TagAcc.commit]

theorem token_end (n : String) :
    ({ name := n.toList.reverse ++ [] } : TagAcc).token true = .endTag n := by
  simp [TagAcc.token, TagAcc.commit]

theorem run_open (f : Nat) (d : Char) (r r' : List Char) (acc : List Token) (tok : Token)
    (h1 : d ≠ '!') (h2 : d ≠ '?') (h3 : d ≠ '/') (ha : isAlpha d = true)
    (ht : tag false (4 * ((d :: r).length + 1)) .tagName {} (d :: r) = .emit tok r') :
    run (f + 1) ('<' :: d :: r) acc = run f r' (tok :: acc) := by
  rw [run]
  · simp only [show ('<' == '&') = false by decide, show ('<' != '<') = false by decide,
      Bool.false_eq_true, ↓reduceIte, ha, ht]
  all_goals (intros; simp_all)

theorem run_close (f : Nat) (d : Char) (r r' : List Char) (acc : List Token) (tok : Token)
    (h1 : d ≠ '>') (ha : isAlpha d = true)
    (ht : tag true (4 * (('/' :: d :: r).length + 1)) .tagName {} (d :: r) = .emit tok r') :
    run (f + 1) ('<' :: '/' :: d :: r) acc = run f r' (tok :: acc) := by
  rw [run]
  · simp only [show ('<' == '&') = false by decide, show ('<' != '<') = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    split
    all_goals simp_all
  simp_all

theorem run_char (f : Nat) (c : Char) (r : List Char) (acc : List Token)
    (h1 : c ≠ '&') (h2 : c ≠ '<') :
    run (f + 1) (c :: r) acc = run f r (.character c :: acc) := by
  simp [run, h1, h2]

theorem run_text : ∀ (cs rest : List Char) (fuel : Nat) (acc : List Token),
    (∀ c ∈ cs, textChar c = true) → (cs ++ rest).length < fuel →
    ∃ f, rest.length < f ∧
      run fuel (cs ++ rest) acc = run f rest ((cs.map .character).reverse ++ acc)
  | [], rest, fuel, acc, _, hf => ⟨fuel, by simpa using hf, by simp⟩
  | c :: cs, rest, fuel + 1, acc, h, hf => by
      obtain ⟨hlt, hamp, _, _⟩ := textChar_facts (h c (by simp))
      obtain ⟨f, hf', e⟩ := run_text cs rest fuel (.character c :: acc)
        (fun d hd => h d (by simp [hd])) (by simp at hf ⊢; omega)
      refine ⟨f, hf', ?_⟩
      rw [List.cons_append, run_char _ _ _ _ hamp hlt, e]
      simp

theorem tagChars_first {n : String} (hn : TagChars n) :
    ∃ d ds, n.toList = d :: ds ∧ d ≠ '!' ∧ d ≠ '?' ∧ d ≠ '/' ∧ d ≠ '>' ∧
      isAlpha d = true := by
  obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil hn.ne
  have hdc := hn.start d (by simp [hd])
  simp only [tagStartChar, Bool.and_eq_true, decide_eq_true_eq] at hdc
  refine ⟨d, ds, hd, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; subst e; revert hdc; decide
  · intro e; subst e; revert hdc; decide
  · intro e; subst e; revert hdc; decide
  · intro e; subst e; revert hdc; decide
  · simp [isAlpha, hdc.1, hdc.2]

theorem run_start {n : String} (hn : TagChars n) (rest : List Char) (fuel : Nat)
    (acc : List Token) (hf : ('<' :: (n.toList ++ '>' :: rest)).length < fuel) :
    ∃ f, rest.length < f ∧
      run fuel ('<' :: (n.toList ++ '>' :: rest)) acc =
        run f rest (.startTag n [] false :: acc) := by
  obtain ⟨d, ds, hd, h1, h2, h3, _, ha⟩ := tagChars_first hn
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
  have htag := tag_name false n.toList (4 * ((n.toList ++ '>' :: rest).length + 1)) [] rest
    hn.rest (by simp; omega)
  rw [token_start] at htag
  refine ⟨f, by simp at hf; omega, ?_⟩
  rw [hd] at htag ⊢
  exact run_open f d _ rest acc _ h1 h2 h3 ha htag

theorem run_end {n : String} (hn : TagChars n) (rest : List Char) (fuel : Nat)
    (acc : List Token) (hf : ('<' :: '/' :: (n.toList ++ '>' :: rest)).length < fuel) :
    ∃ f, rest.length < f ∧
      run fuel ('<' :: '/' :: (n.toList ++ '>' :: rest)) acc = run f rest (.endTag n :: acc) := by
  obtain ⟨d, ds, hd, _, _, _, h4, ha⟩ := tagChars_first hn
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
  have htag := tag_name true n.toList (4 * (('/' :: (n.toList ++ '>' :: rest)).length + 1)) [] rest
    hn.rest (by simp; omega)
  rw [token_end] at htag
  refine ⟨f, by simp at hf; omega, ?_⟩
  rw [hd] at htag ⊢
  exact run_close f d _ rest acc _ h4 ha htag

theorem run_ok : ∀ (b : Bool) (ts : List Tree), forestOk b ts = true →
    ∀ (rest : List Char) (fuel : Nat) (acc : List Token),
    (renderList ts ++ rest).length < fuel →
    ∃ f, rest.length < f ∧
      run fuel (renderList ts ++ rest) acc = run f rest ((tokensList ts).reverse ++ acc)
  | _, [], _, rest, fuel, acc, hf =>
      ⟨fuel, by simpa [renderList] using hf, by simp [renderList, tokensList]⟩
  | b, .text cs :: ts, h, rest, fuel, acc, hf => by
      obtain ⟨_, _, hcs, hts⟩ := textChars_of_ok h
      obtain ⟨f1, hf1, e1⟩ := run_text cs (renderList ts ++ rest) fuel acc hcs
        (by simpa [renderList, render] using hf)
      obtain ⟨f2, hf2, e2⟩ := run_ok true ts hts rest f1
        ((cs.map .character).reverse ++ acc) hf1
      refine ⟨f2, hf2, ?_⟩
      simp only [renderList, render, List.append_assoc]
      rw [e1, e2]
      simp [tokensList, tokensOf]
  | b, .element n cs :: ts, h, rest, fuel, acc, hf => by
      obtain ⟨hn, hcs, hts⟩ := element_of_ok h
      have hn := tagChars_of_safe hn
      obtain ⟨f1, hf1, e1⟩ := run_start hn
        (renderList cs ++ ('<' :: '/' :: (n.toList ++ ['>'])) ++ renderList ts ++ rest) fuel acc
        (by simp [renderList, render] at hf ⊢; omega)
      obtain ⟨f2, hf2, e2⟩ := run_ok false cs hcs
        ('<' :: '/' :: (n.toList ++ ['>']) ++ renderList ts ++ rest) f1 _
        (by simpa [List.append_assoc] using hf1)
      obtain ⟨f3, hf3, e3⟩ := run_end hn (renderList ts ++ rest) f2 _
        (by simpa [List.append_assoc] using hf2)
      obtain ⟨f4, hf4, e4⟩ := run_ok false ts hts rest f3 _ hf3
      refine ⟨f4, hf4, ?_⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append] at e1 e2 e3
      simp only [renderList, render, List.append_assoc, List.cons_append, List.nil_append]
      rw [e1, e2, e3, e4]
      simp [tokensList, tokensOf]
termination_by _ ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

theorem renderList_noCR : ∀ (b : Bool) (ts : List Tree), forestOk b ts = true →
    '\r' ∉ renderList ts
  | _, [], _ => by simp [renderList]
  | b, .text cs :: ts, h => by
      obtain ⟨_, _, hcs, hts⟩ := textChars_of_ok h
      have := renderList_noCR true ts hts
      simp only [renderList, render, List.mem_append, not_or]
      exact ⟨fun hm => (textChar_facts (hcs _ hm)).2.2.1 rfl, this⟩
  | b, .element n cs :: ts, h => by
      obtain ⟨hn, hcs, hts⟩ := element_of_ok h
      have hn := tagChars_of_safe hn
      have h1 := renderList_noCR false cs hcs
      have h2 := renderList_noCR false ts hts
      have h3 : '\r' ∉ n.toList := fun hm => (tagRestChar_facts (hn.rest _ hm)).2.2.2.1 rfl
      simp [renderList, render, h1, h2, h3]
termination_by _ ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

theorem normalizeNewlines_id : ∀ (l : List Char), '\r' ∉ l → normalizeNewlines l = l
  | [], _ => by simp [normalizeNewlines]
  | c :: l, h => by
      have hc : c ≠ '\r' := fun e => h (by simp [e])
      have ih := normalizeNewlines_id l (fun hm => h (by simp [hm]))
      unfold normalizeNewlines
      split
      · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 hc
      · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 hc
      · rename_i c' rest _ _ e; simp only [List.cons.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        rw [ih]
      · simp at *

theorem tokenize_ok {ts : List Tree} (h : Fragment ts) :
    tokenize (String.ofList (renderList ts)) = tokensList ts ++ [.endOfFile] := by
  unfold tokenize
  simp only [String.toList_ofList]
  rw [normalizeNewlines_id _ (renderList_noCR false ts h)]
  obtain ⟨f, hf, e⟩ := run_ok false ts h [] (renderList ts).length.succ [] (by simp)
  simp only [List.append_nil] at e
  rw [e]
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
  simp [run]

/-! ## The node arena -/

theorem ofList_push (l : List Char) (c : Char) :
    (String.ofList l).push c = String.ofList (l ++ [c]) := by
  apply String.toList_injective; simp

theorem singleton_ofList (c : Char) : String.singleton c = String.ofList [c] := by
  apply String.toList_injective; simp

theorem slot_def (s : State) (j : Nat) : s.slot j = s.nodes.getD j emptySlot := rfl

theorem size_modify (s : State) (id : Nat) (f : Slot → Slot) :
    (s.modify id f).nodes.size = s.nodes.size := by simp [State.modify]

theorem slot_modify (s : State) (id : Nat) (f : Slot → Slot) (j : Nat) (h : id < s.nodes.size) :
    (s.modify id f).slot j = if j = id then f (s.slot id) else s.slot j := by
  simp only [slot_def, State.modify, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hj : j = id
  · subst hj; simp [Array.getElem?_eq_getElem h]
  · simp [hj, Ne.symm hj]

theorem slot_ge (s : State) (j : Nat) (h : s.nodes.size ≤ j) : s.slot j = emptySlot := by
  simp [slot_def, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

theorem create_eq (s : State) (k : Kind) :
    s.create k = (s.nodes.size, { s with nodes := s.nodes.push { kind := k } }) := rfl

theorem slot_push (s : State) (x : Slot) (j : Nat) :
    ({ s with nodes := s.nodes.push x } : State).slot j =
      if j = s.nodes.size then x else s.slot j := by
  simp only [slot_def, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  by_cases hj : j = s.nodes.size <;> simp [hj]

/-- Create a node of kind `k` and append it to `p`. -/
def createAppend (s : State) (p : Nat) (k : Kind) : State :=
  (s.create k).2.append p s.nodes.size

theorem createAppend_eq (s : State) (p : Nat) (k : Kind) :
    createAppend s p k =
      (({ s with nodes := s.nodes.push { kind := k } } : State).modify s.nodes.size
        (fun sl => { sl with parent := some p })).modify p
        (fun sl => { sl with children := sl.children ++ [s.nodes.size] }) := by
  have hd : ({ s with nodes := s.nodes.push { kind := k } } : State).detach s.nodes.size =
      { s with nodes := s.nodes.push { kind := k } } := by
    simp [State.detach, slot_push]
  simp only [createAppend, create_eq, State.append, hd]

theorem createAppend_size (s : State) (p : Nat) (k : Kind) :
    (createAppend s p k).nodes.size = s.nodes.size + 1 := by
  simp [createAppend_eq, size_modify]

theorem createAppend_slot (s : State) (p : Nat) (k : Kind) (hp : p < s.nodes.size) (j : Nat) :
    (createAppend s p k).slot j =
      if j = s.nodes.size then { kind := k, parent := some p, children := [] }
      else if j = p then { s.slot p with children := (s.slot p).children ++ [s.nodes.size] }
      else s.slot j := by
  have hne : p ≠ s.nodes.size := by omega
  rw [createAppend_eq, slot_modify _ _ _ _ (by simp [size_modify]; omega),
    slot_modify _ _ _ _ (by simp), slot_modify _ _ _ _ (by simp)]
  simp only [slot_push]
  by_cases h1 : j = s.nodes.size
  · subst h1; simp [Ne.symm hne]
  · by_cases h2 : j = p
    · subst h2; simp [hne]
    · simp [h1, h2]

theorem createAppend_fields (s : State) (p : Nat) (k : Kind) :
    (createAppend s p k).stack = s.stack ∧ (createAppend s p k).active = s.active ∧
      (createAppend s p k).mode = s.mode ∧
      (createAppend s p k).skipNewline = s.skipNewline := by
  simp [createAppend_eq, State.modify]

/-- Children have larger ids than their parent and lie in the arena. -/
def Good (s : State) : Prop :=
  ∀ i < s.nodes.size, ∀ c ∈ (s.slot i).children, i < c ∧ c < s.nodes.size

theorem good_createAppend {s : State} {p : Nat} (k : Kind) (hs : Good s) (hp : p < s.nodes.size) :
    Good (createAppend s p k) := by
  intro i hi c hc
  rw [createAppend_size] at hi ⊢
  rw [createAppend_slot _ _ _ hp] at hc
  by_cases h1 : i = s.nodes.size
  · simp [h1] at hc
  · rw [ite_eq_right h1] at hc
    by_cases h2 : i = p
    · subst h2; rw [ite_eq_left rfl] at hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · have := hs i hp c hc; omega
      · omega
    · rw [ite_eq_right h2] at hc
      have := hs i (by omega) c hc; omega

/-! ## Reading the arena -/

/-- The tree at a node, read with the parser's own fuel. -/
def read (s : State) (c : Nat) : List Node := s.toNodes s.nodes.size c

def readList (s : State) (l : List Nat) : List Node := l.flatMap (read s)

theorem toNodes_ge (s : State) : ∀ (f c : Nat), s.nodes.size ≤ c → s.toNodes f c = []
  | 0, _, _ => by simp [State.toNodes]
  | f + 1, c, h => by simp [State.toNodes, slot_ge s c h, emptySlot]

theorem toNodes_stable {s : State} (hs : Good s) :
    ∀ (f g c : Nat), s.nodes.size ≤ c + f → s.nodes.size ≤ c + g →
      s.toNodes f c = s.toNodes g c
  | f, g, c, hf, hg => by
      by_cases hc : s.nodes.size ≤ c
      · rw [toNodes_ge s f c hc, toNodes_ge s g c hc]
      · obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
        have hk : (s.slot c).children.flatMap (s.toNodes f) =
            (s.slot c).children.flatMap (s.toNodes g) := by
          apply List.flatMap_congr
          intro x hx
          have := hs c (by omega) x hx
          exact toNodes_stable hs f g x (by omega) (by omega)
        simp only [State.toNodes, hk]
termination_by f => f

theorem toNodes_congr {s s' : State} (hs : Good s) :
    ∀ (f c : Nat), c < s.nodes.size →
      (∀ j, c ≤ j → j < s.nodes.size → s'.slot j = s.slot j) →
      s'.toNodes f c = s.toNodes f c
  | 0, _, _, _ => by simp [State.toNodes]
  | f + 1, c, hc, hsame => by
      have hk : (s.slot c).children.flatMap (s'.toNodes f) =
          (s.slot c).children.flatMap (s.toNodes f) := by
        apply List.flatMap_congr
        intro x hx
        have := hs c hc x hx
        exact toNodes_congr hs f x this.2 (fun j hj hj' => hsame j (by omega) hj')
      simp only [State.toNodes, hsame c (Nat.le_refl _) hc, hk]

theorem read_congr {s s' : State} (hs : Good s) (hsize : s.nodes.size ≤ s'.nodes.size)
    {c : Nat} (hc : c < s.nodes.size)
    (hsame : ∀ j, c ≤ j → j < s.nodes.size → s'.slot j = s.slot j) :
    read s' c = read s c := by
  unfold read
  rw [toNodes_congr hs _ c hc hsame]
  exact toNodes_stable hs _ _ c (by omega) (by omega)

theorem read_element {s : State} (hs : Good s) {e : Nat} (he : e < s.nodes.size)
    {n : String} {a : List (String × String)} (hk : (s.slot e).kind = .element n a) :
    read s e = [.element n a (readList s (s.slot e).children)] := by
  obtain ⟨m, hm⟩ : ∃ m, s.nodes.size = m + 1 := ⟨s.nodes.size - 1, by omega⟩
  have hr : read s = s.toNodes (m + 1) := by funext x; simp [read, hm]
  have hk' : (s.slot e).children.flatMap (s.toNodes m) =
      (s.slot e).children.flatMap (s.toNodes (m + 1)) := by
    apply List.flatMap_congr
    intro x hx
    have := hs e he x hx
    exact toNodes_stable hs _ _ x (by omega) (by omega)
  simp only [readList, hr, State.toNodes, hk, hk']

theorem read_text {s : State} {l : Nat} (hl : l < s.nodes.size) {d : String}
    (hk : (s.slot l).kind = .text d) : read s l = [.text d] := by
  unfold read
  obtain ⟨m, hm⟩ : ∃ m, s.nodes.size = m + 1 := ⟨s.nodes.size - 1, by omega⟩
  rw [hm]
  simp [State.toNodes, hk]

theorem toNodes_nodes {s s' : State} (h : s.nodes = s'.nodes) :
    ∀ (f c : Nat), s.toNodes f c = s'.toNodes f c
  | 0, _ => by simp [State.toNodes]
  | f + 1, c => by
      have hs : ∀ j, s.slot j = s'.slot j := fun j => by simp [slot_def, h]
      have ih : s.toNodes f = s'.toNodes f := funext (toNodes_nodes h f)
      simp only [State.toNodes, hs c, ih]

/-! ## The tree builder on subset tokens -/

theorem names_of_safe {n : String} (h : SafeTag n = true) : n ∉ bodyRuleNames := by
  unfold SafeTag at h
  simp at h
  exact h.2

theorem process_start {s : State} {n : String} (h : SafeTag n = true)
    (hmode : s.mode = .inBody) (hact : s.active = []) :
    process 8 s (.startTag n [] false) = .ok (s.insert n []) := by
  have hn := names_of_safe h
  have hrec : s.reconstruct = s := by
    cases s; simp only at hact; subst hact; simp [State.reconstruct]
  simp only [bodyRuleNames, List.mem_append, List.mem_cons, headVoid, closesP, headings,
    formatting, blockEnd, rawText, tableParts, not_or, List.not_mem_nil, or_false] at hn
  simp [process, hmode, inBody, unsupportedStart, headVoid, closesP, headings, formatting,
    rawText, tableParts, hn, hrec]
  rfl

theorem process_char {s : State} {c : Char} (h : textChar c = true)
    (hmode : s.mode = .inBody) (hact : s.active = []) :
    process 8 s (.character c) = .ok (s.insertChar c) := by
  have hc := (textChar_facts h).2.2.2
  have hrec : s.reconstruct = s := by
    cases s; simp only at hact; subst hact; simp [State.reconstruct]
  simp [process, hmode, inBody, hc, hrec]
  rfl

theorem process_end {s : State} {n : String} (h : SafeTag n = true)
    (hmode : s.mode = .inBody) {e : Nat} {rest : List Nat} (hst : s.stack = e :: rest)
    (hname : s.name e = n) :
    process 8 s (.endTag n) = .ok s.pop := by
  have hn := names_of_safe h
  simp only [bodyRuleNames, List.mem_append, List.mem_cons, headVoid, closesP, headings,
    formatting, blockEnd, rawText, tableParts, not_or, List.not_mem_nil, or_false] at hn
  have hany : s.anyOtherEnd n = s.pop := by
    simp only [State.anyOtherEnd, hst, State.anyOtherEnd.go, hname, beq_self_eq_true, ite_true,
      State.generateImplied, State.popUntilId, State.pop]
    simp [hname]
  simp [process, hmode, inBody, headings, formatting, blockEnd, hn, hany]
  rfl

theorem process_eof {s : State} (hmode : s.mode = .inBody) :
    process 8 s .endOfFile = .ok s := by
  simp [process, hmode, inBody]; rfl

theorem build_cons {s s' : State} {t : Token} (ts : List Token) (hskip : s.skipNewline = false)
    (h : process 8 s t = .ok s') : build s (t :: ts) = build s' ts := by
  have e : ({ s with skipNewline := false } : State) = s := by cases s; simp_all
  simp only [build, hskip, Bool.false_and, e]
  simp [h]
  rfl

/-- The builder's state while it reads children of `p` above `rest`. -/
structure Inv (p : Nat) (rest : List Nat) (s : State) : Prop where
  stack : s.stack = p :: rest
  active : s.active = []
  mode : s.mode = .inBody
  skip : s.skipNewline = false
  good : Good s
  lt : p < s.nodes.size

/-- The last child of `p` is a text node. -/
def lastText (s : State) (p : Nat) : Bool :=
  match (s.slot p).children.getLast? with
  | some l => match (s.slot l).kind with
    | .text _ => true
    | _ => false
  | none => false

/-- The text flag after a sibling list. -/
def endFlag : Bool → List Tree → Bool
  | b, [] => b
  | _, .text _ :: ts => endFlag true ts
  | _, .element _ _ :: ts => endFlag false ts

/-- From `s` to `s'` the builder appended nodes reading as `out` to `p`, and
changed nothing else below `s`'s size. -/
structure Ext (p : Nat) (rest : List Nat) (s s' : State) (out : List Node) : Prop where
  inv : Inv p rest s'
  size : s.nodes.size ≤ s'.nodes.size
  same : ∀ j < s.nodes.size, j ≠ p → s'.slot j = s.slot j
  kind : (s'.slot p).kind = (s.slot p).kind
  new : ∃ new, (s'.slot p).children = (s.slot p).children ++ new ∧
    (∀ c ∈ new, s.nodes.size ≤ c) ∧ readList s' new = out

theorem Ext.trans {p : Nat} {rest : List Nat} {s s1 s2 : State} {o1 o2 : List Node}
    (hs : Inv p rest s) (h1 : Ext p rest s s1 o1) (h2 : Ext p rest s1 s2 o2) :
    Ext p rest s s2 (o1 ++ o2) where
  inv := h2.inv
  size := Nat.le_trans h1.size h2.size
  same j hj hjp := by rw [h2.same j (by have := h1.size; omega) hjp, h1.same j hj hjp]
  kind := by rw [h2.kind, h1.kind]
  new := by
    obtain ⟨n1, e1, b1, r1⟩ := h1.new
    obtain ⟨n2, e2, b2, r2⟩ := h2.new
    refine ⟨n1 ++ n2, by rw [e2, e1, List.append_assoc], ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact b1 c hc
      · have := b2 c hc; have := h1.size; omega
    · rw [← r1, ← r2]
      unfold readList
      rw [List.flatMap_append]
      congr 1
      apply List.flatMap_congr
      intro c hc
      have hcs := b1 c hc
      have hlt : c < s1.nodes.size := by
        have := h1.inv.good p h1.inv.lt c (by rw [e1]; simp [hc]); exact this.2
      have hp := hs.lt
      exact read_congr h1.inv.good h2.size hlt
        (fun j hj hj' => h2.same j hj' (by omega))

theorem Ext.nil {p : Nat} {rest : List Nat} {s : State} (hs : Inv p rest s) :
    Ext p rest s s [] where
  inv := hs
  size := Nat.le_refl _
  same _ _ _ := rfl
  kind := rfl
  new := ⟨[], by simp, by simp, by simp [readList]⟩

/-- Characters appended to a text node that is the last child of `p`. -/
theorem chars_into : ∀ (cs : List Char) (pre : List Char) (s : State) (p : Nat) (rest : List Nat)
    (l : Nat), Inv p rest s → (s.slot p).children.getLast? = some l → l < s.nodes.size →
    l ≠ p →
    (s.slot l).kind = .text (String.ofList pre) → (∀ c ∈ cs, textChar c = true) →
    ∀ more, ∃ s', build s (cs.map .character ++ more) = build s' more ∧ Inv p rest s' ∧
      s'.nodes.size = s.nodes.size ∧ (∀ j, j ≠ l → s'.slot j = s.slot j) ∧
      (s'.slot l).kind = .text (String.ofList (pre ++ cs)) ∧
      (s'.slot l).children = (s.slot l).children
  | [], pre, s, _, _, _, hs, _, _, _, _, _, more =>
      ⟨s, rfl, hs, rfl, fun _ _ => rfl, by simpa, rfl⟩
  | c :: cs, pre, s, p, rest, l, hs, hlast, hl, hlp, hk, hcs, more => by
      have hc := hcs c (by simp)
      let s1 := s.modify l fun sl => { sl with kind := .text ((String.ofList pre).push c) }
      have hins : s.insertChar c = s1 := by
        simp only [State.insertChar, State.current, hs.stack, List.headD_cons, hlast, hk]
        rfl
      have hstep := build_cons (cs.map .character ++ more) hs.skip
        ((process_char hc hs.mode hs.active).trans (by rw [hins]))
      have hslot : ∀ j, s1.slot j = if j = l then
          { s.slot l with kind := .text (String.ofList (pre ++ [c])) } else s.slot j := by
        intro j; simp only [s1]; rw [slot_modify _ _ _ _ hl, ofList_push]
      have hinv1 : Inv p rest s1 :=
        { stack := hs.stack, active := hs.active, mode := hs.mode, skip := hs.skip,
          good := by
            intro i hi x hx
            simp only [s1, size_modify] at hi ⊢
            rw [hslot] at hx
            split at hx
            · subst i; exact hs.good l hi x hx
            · exact hs.good i hi x hx
          lt := by simp only [s1, size_modify]; exact hs.lt }
      have hlast1 : (s1.slot p).children.getLast? = some l := by
        rw [hslot, ite_eq_right (Ne.symm hlp)]; exact hlast
      obtain ⟨s', e, hinv', hsize, hsame, hk', hch⟩ :=
        chars_into cs (pre ++ [c]) s1 p rest l hinv1
        hlast1 (by simp only [s1, size_modify]; exact hl) hlp (by rw [hslot]; simp)
        (fun d hd => hcs d (by simp [hd])) more
      refine ⟨s', ?_, hinv', ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.cons_append]; rw [hstep, e]
      · rw [hsize]; simp [s1, size_modify]
      · intro j hj; rw [hsame j hj, hslot, ite_eq_right hj]
      · rw [hk']; simp
      · rw [hch, hslot]; simp

theorem lastText_false {s : State} {p : Nat} (h : lastText s p = false) :
    ∀ l, (s.slot p).children.getLast? = some l → ∀ d, (s.slot l).kind ≠ .text d := by
  intro l hl d hk
  simp [lastText, hl, hk] at h

/-- A text item: its first character creates a node, the others extend it. -/
theorem text_item {s : State} {p : Nat} {rest : List Nat} (hs : Inv p rest s)
    (hb : lastText s p = false) {cs : List Char} (hne : cs ≠ [])
    (hcs : ∀ c ∈ cs, textChar c = true) (more : List Token) :
    ∃ s', build s (tokensOf (.text cs) ++ more) = build s' more ∧
      Ext p rest s s' [browserNode (.text cs)] ∧ lastText s' p = true := by
  obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc := hcs c (by simp)
  let l := s.nodes.size
  let s1 := createAppend s p (.text (String.singleton c))
  have hins : s.insertChar c = s1 := by
    have hnot := lastText_false hb
    simp only [State.insertChar, State.current, hs.stack, List.headD_cons]
    split
    · rename_i last hlast
      split
      · rename_i d hk; exact absurd hk (hnot last hlast d)
      · rfl
    · rfl
  have hstep := build_cons (cs'.map .character ++ more) hs.skip
    ((process_char hc hs.mode hs.active).trans (by rw [hins]))
  have hslot := createAppend_slot s p (.text (String.singleton c)) hs.lt
  have hf := createAppend_fields s p (.text (String.singleton c))
  have hplt := hs.lt
  have hinv1 : Inv p rest s1 :=
    { stack := hf.1.trans hs.stack, active := hf.2.1.trans hs.active,
      mode := hf.2.2.1.trans hs.mode, skip := hf.2.2.2.trans hs.skip,
      good := good_createAppend _ hs.good hs.lt,
      lt := by simp only [s1, createAppend_size]; omega }
  have hlast1 : (s1.slot p).children.getLast? = some l := by
    rw [hslot, ite_eq_right (by omega), ite_eq_left rfl]; simp [l]
  obtain ⟨s', e, hinv', hsize, hsame, hk', hch⟩ := chars_into cs' [c] s1 p rest l hinv1 hlast1
    (by simp only [s1, createAppend_size, l]; omega) (by simp only [l]; omega)
    (by rw [hslot, ite_eq_left rfl, singleton_ofList])
    (fun d hd => hcs d (by simp [hd])) more
  have hs1size : s1.nodes.size = s.nodes.size + 1 := createAppend_size _ _ _
  refine ⟨s', ?_, ?_, ?_⟩
  · simp only [tokensOf, List.map_cons, List.cons_append]; rw [hstep, e]
  · refine
      { inv := hinv'
        size := by omega
        same := fun j hj hjp => by
          rw [hsame j (by simp only [l]; omega), hslot, ite_eq_right (by omega), ite_eq_right hjp]
        kind := by
          rw [hsame p (by simp only [l]; omega), hslot, ite_eq_right (by omega), ite_eq_left rfl]
        new := ⟨[l], ?_, by simp [l], ?_⟩ }
    · rw [hsame p (by simp only [l]; omega), hslot, ite_eq_right (by omega), ite_eq_left rfl]
    · simp only [readList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [read_text (by omega) hk']
      simp [browserNode]
  · have hp' := hsame p (by simp only [l]; omega)
    simp only [lastText, hp', hlast1, hk']

/-- An element item, given its children. -/
theorem element_item {s : State} {p : Nat} {rest : List Nat} (hs : Inv p rest s)
    {n : String} (hn : SafeTag n = true) {cs : List Tree}
    (ih : ∀ (s : State) (p : Nat) (rest : List Nat), Inv p rest s → lastText s p = false →
      ∀ more, ∃ s', build s (tokensList cs ++ more) = build s' more ∧
        Ext p rest s s' (browserNodes cs))
    (more : List Token) :
    ∃ s', build s (tokensOf (.element n cs) ++ more) = build s' more ∧
      Ext p rest s s' [browserNode (.element n cs)] ∧ lastText s' p = false := by
  let e := s.nodes.size
  let s1 := createAppend s p (.element n [])
  let s1' : State := { s1 with stack := e :: s1.stack }
  have hplt := hs.lt
  have hins : s.insert n [] = s1' := by
    simp only [State.insert, State.insertElement, State.current, hs.stack, List.headD_cons,
      s1', s1, createAppend, create_eq, e]
  have hstep := build_cons (tokensList cs ++ [.endTag n] ++ more) hs.skip
    ((process_start hn hs.mode hs.active).trans (by rw [hins]))
  have hslot : ∀ j, s1'.slot j = _ := createAppend_slot s p (.element n []) hs.lt
  have hf := createAppend_fields s p (.element n [])
  have hsz1 : s1'.nodes.size = s.nodes.size + 1 := createAppend_size _ _ _
  have hinv1 : Inv e (p :: rest) s1' :=
    { stack := by simp only [s1']; rw [hf.1, hs.stack]
      active := hf.2.1.trans hs.active
      mode := hf.2.2.1.trans hs.mode
      skip := hf.2.2.2.trans hs.skip
      good := good_createAppend _ hs.good hs.lt
      lt := by rw [hsz1]; omega }
  have hlt1 : lastText s1' e = false := by
    simp only [lastText]; rw [hslot, ite_eq_left rfl]; rfl
  obtain ⟨s2, e2, hx2⟩ := ih s1' e (p :: rest) hinv1 hlt1 ([.endTag n] ++ more)
  have hname : s2.name e = n := by
    simp only [State.name]; rw [hx2.kind, hslot, ite_eq_left rfl]
  have hend := build_cons more hx2.inv.skip
    (process_end hn hx2.inv.mode hx2.inv.stack hname)
  let s3 := s2.pop
  have hinv3 : Inv p rest s3 :=
    { stack := by simp only [s3, State.pop, hx2.inv.stack]; rfl
      active := hx2.inv.active
      mode := hx2.inv.mode
      skip := hx2.inv.skip
      good := hx2.inv.good
      lt := by have := hx2.size; simp only [s3, State.pop]; omega }
  have hread3 : ∀ c, read s3 c = read s2 c := fun c => by
    unfold read; exact toNodes_nodes (s := s3) (s' := s2) rfl _ _
  have hslot3 : ∀ j, s3.slot j = s2.slot j := fun _ => rfl
  refine ⟨s3, ?_, ?_, ?_⟩
  · rw [show tokensOf (.element n cs) ++ more =
        .startTag n [] false :: (tokensList cs ++ [.endTag n] ++ more) by simp [tokensOf], hstep,
      List.append_assoc, e2]
    exact hend
  · have hpe : p ≠ e := by simp only [e]; omega
    refine
      { inv := hinv3
        size := by have := hx2.size; simp only [s3, State.pop]; omega
        same := fun j hj hjp => by
          rw [hslot3, hx2.same j (by omega) (by simp only [e]; omega), hslot,
            ite_eq_right (by omega), ite_eq_right hjp]
        kind := by
          rw [hslot3, hx2.same p (by omega) hpe, hslot, ite_eq_right (by omega), ite_eq_left rfl]
        new := ⟨[e], ?_, by simp [e], ?_⟩ }
    · rw [hslot3, hx2.same p (by omega) hpe, hslot, ite_eq_right (by omega), ite_eq_left rfl]
    · obtain ⟨new, hnew, _, hr⟩ := hx2.new
      have hk2 : (s2.slot e).kind = .element n [] := by rw [hx2.kind, hslot, ite_eq_left rfl]
      simp only [readList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hread3, read_element hx2.inv.good (by have := hx2.size; omega) hk2, hnew,
        hslot, ite_eq_left rfl]
      simp only [List.nil_append]
      rw [hr]
      simp [browserNode]
  · simp only [lastText]
    rw [hslot3, hx2.same p (by omega) (by simp only [e]; omega), hslot, ite_eq_right (by omega),
      ite_eq_left rfl]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
    rw [hslot3, hx2.kind, hslot, ite_eq_left rfl]

theorem forest : ∀ (b : Bool) (ts : List Tree), forestOk b ts = true →
    ∀ (s : State) (p : Nat) (rest : List Nat), Inv p rest s → lastText s p = b →
    ∀ more, ∃ s', build s (tokensList ts ++ more) = build s' more ∧
      Ext p rest s s' (browserNodes ts) ∧ lastText s' p = endFlag b ts
  | b, [], _, s, p, rest, hs, hb, more =>
      ⟨s, rfl, by simpa [browserNodes] using Ext.nil hs, by simpa [endFlag] using hb⟩
  | b, .text cs :: ts, h, s, p, rest, hs, hb, more => by
      obtain ⟨hb0, hne, hcs, hts⟩ := textChars_of_ok h
      subst hb0
      obtain ⟨s1, e1, x1, l1⟩ := text_item hs hb hne hcs (tokensList ts ++ more)
      obtain ⟨s2, e2, x2, l2⟩ := forest true ts hts s1 p rest x1.inv l1 more
      refine ⟨s2, ?_, ?_, by simpa [endFlag] using l2⟩
      · simp only [tokensList, List.append_assoc]; rw [e1, e2]
      · simpa [browserNodes] using x1.trans hs x2
  | b, .element n cs :: ts, h, s, p, rest, hs, hb, more => by
      obtain ⟨hn, hcs, hts⟩ := element_of_ok h
      obtain ⟨s1, e1, x1, l1⟩ := element_item hs hn
        (fun s p rest hs hb more => by
          obtain ⟨s', e, x, _⟩ := forest false cs hcs s p rest hs hb more
          exact ⟨s', e, x⟩) (tokensList ts ++ more)
      obtain ⟨s2, e2, x2, l2⟩ := forest false ts hts s1 p rest x1.inv l1 more
      refine ⟨s2, ?_, ?_, by simpa [endFlag] using l2⟩
      · simp only [tokensList, List.append_assoc]; rw [e1, e2]
      · simpa [browserNodes] using x1.trans hs x2
termination_by _ ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

/-! ## The fragment case -/

theorem parseInput_ok {ts : List Tree} (h : Fragment ts) {ctx : String}
    (hc : fragmentContextSupported ctx = true) :
    parseInput (.fragment ctx) (String.ofList (renderList ts)) = .parsed ⟨browserNodes ts⟩ := by
  let s0' : State := { repair := .standard, fragment := true, mode := .inBody,
                       form := if ctx == "form" then some 0 else none }
  let s0 := createAppend s0' 0 (.element "html" [])
  have hinit : Tree.initial (.fragment ctx) .standard = some { s0 with stack := [1] } := by
    simp [Tree.initial, hc, s0, s0', createAppend, create_eq]
  let t0 : State := { s0 with stack := [1] }
  have hslot : ∀ j, t0.slot j = _ := createAppend_slot s0' 0 (.element "html" []) (by simp [s0'])
  have hsize : t0.nodes.size = 2 := createAppend_size s0' 0 _
  have hinv : Inv 1 [] t0 :=
    { stack := rfl, active := rfl, mode := rfl, skip := rfl
      good := by
        have : ∀ j, s0'.slot j = emptySlot ∨ j = 0 := by
          intro j
          rcases Nat.eq_zero_or_pos j with h | h
          · exact .inr h
          · exact .inl (slot_ge _ _ (by simp [s0']; omega))
        intro i hi x hx
        rw [hsize] at hi ⊢
        rw [hslot] at hx
        have h0 : (s0'.slot 0).children = [] := rfl
        simp only [show s0'.nodes.size = 1 by simp [s0']] at hx
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp [h0] at hx; omega
        · simp at hx
      lt := by rw [hsize]; omega }
  have hlast : lastText t0 1 = false := by
    simp only [lastText]; rw [hslot]; simp [show s0'.nodes.size = 1 by simp [s0']]
  obtain ⟨s', e, x, _⟩ := forest false ts h t0 1 [] hinv hlast [.endOfFile]
  have hend := build_cons [] x.inv.skip (process_eof x.inv.mode)
  have hbuild : build t0 (tokenize (String.ofList (renderList ts))) = .ok s' := by
    rw [tokenize_ok h, e, hend]; rfl
  obtain ⟨new, hnew, _, hr⟩ := x.new
  have hc1 : (t0.slot 1).children = [] := by
    rw [hslot]; simp [show s0'.nodes.size = 1 by simp [s0']]
  simp only [parseInput, parseInputWith, hinit]
  change (match build t0 (tokenize (String.ofList (renderList ts))) with
    | .error (.unsupported r) => Outcome.unsupported r
    | .error .resourceBound => .rejected .resourceBound
    | .ok s => .parsed (Document.mk (s.childrenOf (s.stack.getLast?.getD 0)))) = _
  rw [hbuild]
  simp only [x.inv.stack, List.getLast?_singleton, Option.getD_some, State.childrenOf, hnew, hc1,
    List.nil_append]
  rw [← hr]; rfl

end Silmaril.Proofs.Markup.Compare.Portable.Browser
