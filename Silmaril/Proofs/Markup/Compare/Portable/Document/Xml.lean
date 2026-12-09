module

public import Silmaril.Markup.Compare.Portable.Document.Defs
public import Silmaril.Proofs.Markup.Compare.Portable.Html
public import Silmaril.Proofs.Markup.Compare.Portable.Agree

/-! # The XML parser on portable documents

`Silmaril.Formats.Xml.parse?` returns `xmlDocument ts` on `serializeDocument ts`
for every `Payload ts`. The raw pass is followed through the parser's state
monad; offsets recorded in raw nodes are erased (`strip`) before comparison,
since namespace processing uses them only in error reports. -/

public section

namespace Silmaril.Proofs.Markup.Compare.Portable.Document

open Silmaril.Markup.Compare.Portable
open Silmaril.Proofs.Markup.Compare.Portable
open Silmaril.Formats.Xml

/-! ## The state monad -/

theorem run_bind {α β : Type} (m : P α) (f : α → P β) (s : State) :
    (m >>= f).run s = match m.run s with
      | .ok (a, s') => (f a).run s'
      | .error e => .error e := by
  simp only [StateT.run_bind]
  cases m.run s <;> rfl

theorem run_bind_ok {α β : Type} {m : P α} {f : α → P β} {s s' : State} {a : α}
    (h : m.run s = .ok (a, s')) : (m >>= f).run s = (f a).run s' := by
  rw [run_bind, h]

@[simp] theorem except_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

theorem run_pure {α : Type} (a : α) (s : State) : (pure a : P α).run s = .ok (a, s) := rfl

theorem run_get (s : State) : (get : P State).run s = .ok (s, s) := rfl

theorem run_rest (r : List Char) (t : Nat) : rest.run ⟨r, t⟩ = .ok (r, ⟨r, t⟩) := rfl

theorem run_peek (r : List Char) (t : Nat) : peek.run ⟨r, t⟩ = .ok (r.head?, ⟨r, t⟩) := rfl

theorem run_drop (n : Nat) (r : List Char) (t : Nat) :
    (drop n).run ⟨r, t⟩ = .ok ((), ⟨r.drop n, t⟩) := rfl

theorem run_startsWith (lit : String) (r : List Char) (t : Nat) :
    (startsWith lit).run ⟨r, t⟩ = .ok (lit.toList.isPrefixOf r, ⟨r, t⟩) := rfl

theorem isPrefixOf_append (l r : List Char) : l.isPrefixOf (l ++ r) = true := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ih]

theorem run_expect (lit : String) (r : List Char) (t : Nat) :
    (expect lit).run ⟨lit.toList ++ r, t⟩ = .ok ((), ⟨r, t⟩) := by
  unfold expect
  rw [run_bind_ok (run_startsWith _ _ _)]
  simp only [isPrefixOf_append, ↓reduceIte]
  rw [run_drop]
  simp [String.length_toList]

theorem run_expect_lt (r : List Char) (t : Nat) :
    (expect "<").run ⟨'<' :: r, t⟩ = .ok ((), ⟨r, t⟩) := run_expect "<" r t

theorem run_expect_gt (r : List Char) (t : Nat) :
    (expect ">").run ⟨'>' :: r, t⟩ = .ok ((), ⟨r, t⟩) := run_expect ">" r t

theorem run_expect_close (r : List Char) (t : Nat) :
    (expect "</").run ⟨'<' :: '/' :: r, t⟩ = .ok ((), ⟨r, t⟩) := run_expect "</" r t

theorem run_skipS_none {c : Char} (hc : isS c = false) (r : List Char) (t : Nat) :
    skipS.run ⟨c :: r, t⟩ = .ok (false, ⟨c :: r, t⟩) := by
  simp [skipS, run_drop, List.takeWhile, hc]

theorem run_skipS_one {c d : Char} (hc : isS c = true) (hd : isS d = false) (r : List Char)
    (t : Nat) : skipS.run ⟨c :: d :: r, t⟩ = .ok (true, ⟨d :: r, t⟩) := by
  simp [skipS, run_drop, List.takeWhile, hc, hd]

theorem takeWhile_names (ds : List Char) (hds : ∀ c ∈ ds, isNameChar c = true) {c : Char}
    (hc : isNameChar c = false) (r : List Char) :
    (ds ++ c :: r).takeWhile isNameChar = ds := by
  induction ds with
  | nil => simp [hc]
  | cons d ds ih => simp [hds d (by simp), ih (fun e he => hds e (by simp [he]))]

theorem run_name {n : String} {d : Char} {ds : List Char} (hn : n.toList = d :: ds)
    (hd : isNameStartChar d = true) (hds : ∀ c ∈ ds, isNameChar c = true) {c : Char}
    (hc : isNameChar c = false) (r : List Char) (t : Nat) :
    name.run ⟨n.toList ++ c :: r, t⟩ = .ok (n, ⟨c :: r, t⟩) := by
  have e : String.singleton d ++ String.ofList ds = n := by
    rw [← String.ofList_toList (s := n), hn]; simp
  rw [hn]
  simp only [name, List.cons_append]
  rw [run_bind_ok (run_rest _ _)]
  simp [hd, takeWhile_names ds hds hc, e, run_drop, Nat.add_comm 1]

/-! ## Names of the subset -/

theorem tagStart_isNameStartChar {c : Char} (h : tagStartChar c = true) :
    isNameStartChar c = true := by
  simp only [tagStartChar, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [isNameStartChar, h.1, h.2]

theorem tagRest_isNameChar {c : Char} (h : tagRestChar c = true) : isNameChar c = true := by
  simp only [tagRestChar, tagStartChar, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (h | h) | h
  · simp [isNameChar, isNameStartChar, h.1, h.2]
  · simp [isNameChar, h.1, h.2]
  · subst h; decide

theorem run_tagName {n : String} (hn : TagChars n) {c : Char} (hc : isNameChar c = false)
    (r : List Char) (t : Nat) : name.run ⟨n.toList ++ c :: r, t⟩ = .ok (n, ⟨c :: r, t⟩) := by
  obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil hn.ne
  exact run_name hd (tagStart_isNameStartChar (hn.start d (by simp [hd])))
    (fun e he => tagRest_isNameChar (hn.rest e (by simp [hd, he]))) hc r t

theorem gt_not_name : isNameChar '>' = false := by decide

theorem run_attributes_close (fuel : Nat) (acc : Array (String × String)) (r : List Char)
    (t : Nat) : (attributes (fuel + 1) acc).run ⟨'>' :: r, t⟩ = .ok ((acc.toList, false), ⟨r, t⟩) := by
  simp [attributes, run_skipS_none (c := '>') (by decide)]
  rfl

/-! ## Content -/

theorem run_content_char (fuel dep : Nat) (acc : Array RawNode) (text : Array Char) {c : Char}
    (r : List Char) (t : Nat) (hc1 : c ≠ '<') (hc2 : c ≠ '&') (hc3 : isChar c = true)
    (hcd : c = ']' → ∀ r', r ≠ ']' :: '>' :: r') :
    (content (fuel + 1) dep {} acc text).run ⟨c :: r, t⟩ =
      (content fuel dep {} acc (text.push c)).run ⟨r, t⟩ := by
  rw [content, run_bind_ok (run_rest _ _)]
  split
  all_goals (rename_i heq; simp only [List.cons.injEq, reduceCtorEq] at heq)
  all_goals first
    | exact absurd heq.1 hc1
    | exact absurd heq.1 hc2
    | exact absurd heq.2 (hcd heq.1 _)
    | (obtain ⟨rfl, rfl⟩ := heq; simp [hc3, run_drop])

theorem run_content_end (fuel dep : Nat) (acc : Array RawNode) (text : Array Char)
    (R : List Char) (t : Nat) :
    (content (fuel + 1) dep {} acc text).run ⟨'<' :: '/' :: R, t⟩ =
      .ok ((flushText acc text).toList, ⟨'<' :: '/' :: R, t⟩) := by
  rw [content, run_bind_ok (run_rest _ _)]
  rfl

theorem run_content_open (fuel dep : Nat) (acc : Array RawNode) (text : Array Char) {d : Char}
    (r : List Char) (t : Nat) (h1 : d ≠ '/') (h2 : d ≠ '!') (h3 : d ≠ '?') :
    (content (fuel + 1) dep {} acc text).run ⟨'<' :: d :: r, t⟩ =
      (element fuel (dep + 1) {} >>= fun e =>
        content fuel dep {} ((flushText acc text).push e) #[]).run ⟨'<' :: d :: r, t⟩ := by
  rw [content, run_bind_ok (run_rest _ _)]
  split
  all_goals (rename_i heq; simp only [List.cons.injEq, reduceCtorEq] at heq)
  all_goals first
    | exact absurd heq.2.1 h1
    | exact absurd heq.2.1 h2
    | exact absurd heq.2.1 h3
    | rfl
    | exact absurd heq.1 (by decide)
    | (obtain ⟨rfl, rfl⟩ := heq; contradiction)

theorem run_element {n : String} (hn : TagChars n) (cs : List Tree) (g dep : Nat)
    (hdep : dep < 256) (R : List Char) (t : Nat) (kids : List RawNode)
    (hkids : (content g dep {} #[] #[]).run
      ⟨renderList cs ++ '<' :: '/' :: (n.toList ++ '>' :: R), t⟩ =
        .ok (kids, ⟨'<' :: '/' :: (n.toList ++ '>' :: R), t⟩)) :
    ∃ off, (element (g + 1) dep {}).run ⟨render (.element n cs) ++ R, t⟩ =
      .ok (.element off n [] kids, ⟨R, t⟩) := by
  refine ⟨t - (render (.element n cs) ++ R).length, ?_⟩
  have e : render (.element n cs) ++ R =
      '<' :: (n.toList ++ '>' ::
        (renderList cs ++ '<' :: '/' :: (n.toList ++ '>' :: R))) := by
    simp [render]
  have hd : ¬ (dep ≥ ({} : Limits).maxDepth) := by simp; omega
  rw [e]
  simp [element, hd, run_expect_lt, run_tagName hn gt_not_name, run_attributes_close, hkids,
    run_expect_close, run_expect_gt, run_skipS_none (c := '>') (by decide)]

/-! ## Raw trees without offsets -/

mutual
/-- Erase the offsets of a raw tree. -/
def strip : RawNode → RawNode
  | .element _ n a cs => .element 0 n a (stripList cs)
  | n => n

def stripList : List RawNode → List RawNode
  | [] => []
  | n :: ns => strip n :: stripList ns
end

mutual
/-- The raw tree of a payload tree, with offsets erased. -/
def rawOf : Tree → RawNode
  | .text cs => .text (String.ofList cs)
  | .element n cs => .element 0 n [] (rawList cs)

def rawList : List Tree → List RawNode
  | [] => []
  | t :: ts => rawOf t :: rawList ts
end

/-! ## Facts about the payload subset -/

theorem docText_facts {c : Char} (h : docTextChar c = true) :
    c ≠ '<' ∧ c ≠ '&' ∧ c ≠ '>' ∧ isChar c = true ∧ textChar c = true := by
  simp only [docTextChar, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have := textChar_ne_lt h.1.1
  refine ⟨this, ?_, h.1.2, h.2, h.1.1⟩
  intro e; subst e; simp [textChar] at h

theorem docText_of_ok {b : Bool} {cs : List Char} {ts : List Tree}
    (h : docForestOk b (.text cs :: ts) = true) :
    b = false ∧ cs ≠ [] ∧ (∀ c ∈ cs, docTextChar c = true) ∧ docForestOk true ts = true := by
  simp only [docForestOk, docItemOk, Tree.isText, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem docElement_of_ok {b : Bool} {n : String} {cs ts : List Tree}
    (h : docForestOk b (.element n cs :: ts) = true) :
    DocTag n = true ∧ docForestOk false cs = true ∧ docForestOk false ts = true := by
  simp only [docForestOk, docItemOk, Tree.isText, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem safeTag_of_doc {n : String} (h : DocTag n = true) : SafeTag n = true := by
  simp only [DocTag, Bool.and_eq_true] at h; exact h.1

theorem depth_text (cs : List Char) (ts : List Tree) : depth (.text cs :: ts) = depth ts := by
  simp [depth, depthOf]

theorem depth_element (n : String) (cs ts : List Tree) :
    depth (.element n cs :: ts) = max (depth cs + 1) (depth ts) := by
  simp [depth, depthOf]

/-- After a payload sibling list comes `<` and a character other than `>`. -/
theorem renderList_next {b : Bool} {ts : List Tree} (h : docForestOk b ts = true)
    (hb : b = true) (R : List Char) :
    ∃ d r, renderList ts ++ '<' :: '/' :: R = '<' :: d :: r ∧ d ≠ '>' := by
  match ts, h with
  | [], _ => exact ⟨'/', R, rfl, by decide⟩
  | .text _ :: _, h => subst hb; simp [docForestOk, docItemOk] at h
  | .element n cs :: ts, h =>
      obtain ⟨hn, _, _⟩ := docElement_of_ok h
      have hn' := tagChars_of_safe (safeTag_of_doc hn)
      obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil hn'.ne
      refine ⟨d, ds ++ '>' :: (renderList cs ++ '<' :: '/' :: (n.toList ++ ['>'])) ++
        renderList ts ++ '<' :: '/' :: R, ?_, ?_⟩
      · simp [renderList, render_element_eq, hd]
      · intro e; subst e
        have := hn'.start '>' (by simp [hd]); simp [tagStartChar] at this

/-- Text characters accumulate in the pending text. -/
theorem content_chars : ∀ (cs X : List Char) (fuel dep : Nat) (acc : Array RawNode)
    (text : Array Char) (t : Nat), (∀ c ∈ cs, docTextChar c = true) →
    (∃ d r, X = '<' :: d :: r ∧ d ≠ '>') → cs.length ≤ fuel →
    (content fuel dep {} acc text).run ⟨cs ++ X, t⟩ =
      (content (fuel - cs.length) dep {} acc (text ++ cs.toArray)).run ⟨X, t⟩
  | [], _, fuel, _, _, text, _, _, _, _ => by simp
  | c :: cs, X, fuel, dep, acc, text, t, h, hX, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
      obtain ⟨h1, h2, _, h3, _⟩ := docText_facts (h c (by simp))
      obtain ⟨d, r, rfl, hd⟩ := hX
      have hcd : c = ']' → ∀ r', cs ++ '<' :: d :: r ≠ ']' :: '>' :: r' := by
        intro _ r' e
        match cs, e with
        | [], e => simp at e
        | [x], e => simp at e
        | x :: y :: _, e =>
            simp only [List.cons_append, List.cons.injEq] at e
            exact (docText_facts (h y (by simp))).2.2.1 e.2.1
      rw [List.cons_append, run_content_char f dep acc text _ t h1 h2 h3 hcd]
      rw [content_chars cs ('<' :: d :: r) f dep acc (text.push c) t
        (fun e he => h e (by simp [he])) ⟨d, r, rfl, hd⟩ (by simp at hf; omega)]
      simp [Nat.add_sub_add_right]

theorem flushText_empty (acc : Array RawNode) : flushText acc #[] = acc := by
  simp [flushText]

theorem flushText_chars (acc : Array RawNode) {cs : List Char} (hcs : cs ≠ []) :
    flushText acc (#[] ++ cs.toArray) = acc.push (.text (String.ofList cs)) := by
  simp [flushText, hcs]

/-- `content` reads a payload sibling list up to the following end tag. -/
theorem content_ok : ∀ (b : Bool) (ts : List Tree), docForestOk b ts = true →
    ∀ (fuel dep : Nat) (acc : Array RawNode) (text : Array Char) (R : List Char) (t : Nat),
    (b = false → text = #[]) → (renderList ts).length < fuel → dep + depth ts < 256 →
    ∃ raws, (content fuel dep {} acc text).run ⟨renderList ts ++ '<' :: '/' :: R, t⟩ =
        .ok ((flushText acc text).toList ++ raws, ⟨'<' :: '/' :: R, t⟩) ∧
      stripList raws = rawList ts
  | _, [], _, fuel, dep, acc, text, R, t, _, hf, _ => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [renderList] at hf; omega⟩
      exact ⟨[], by simp [renderList, run_content_end], rfl⟩
  | b, .text cs :: ts, h, fuel, dep, acc, text, R, t, htext, hf, hdep => by
      obtain ⟨hb, hne, hcs, hts⟩ := docText_of_ok h
      have ht := htext hb
      subst ht
      have hlen : (renderList (.text cs :: ts)).length = cs.length + (renderList ts).length := by
        simp [renderList, render]
      have hc := content_chars cs (renderList ts ++ '<' :: '/' :: R) fuel dep acc #[] t hcs
        (renderList_next hts rfl R) (by omega)
      obtain ⟨raws, e, hs⟩ := content_ok true ts hts (fuel - cs.length) dep acc (#[] ++ cs.toArray)
        R t (by simp) (by omega) (by rw [depth_text] at hdep; exact hdep)
      refine ⟨.text (String.ofList cs) :: raws, ?_, ?_⟩
      · simp only [renderList, render, List.append_assoc]
        rw [hc, e, flushText_chars acc hne, flushText_empty]
        simp
      · simp [stripList, strip, rawList, rawOf, hs]
  | b, .element n cs :: ts, h, fuel, dep, acc, text, R, t, _, hf, hdep => by
      obtain ⟨hn, hcs, hts⟩ := docElement_of_ok h
      have hn' := tagChars_of_safe (safeTag_of_doc hn)
      have hl := length_render_element n cs
      have hlen : (renderList (.element n cs :: ts)).length =
          (render (.element n cs)).length + (renderList ts).length := by simp [renderList]
      rw [depth_element] at hdep
      obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by omega⟩
      obtain ⟨kids, ek, hk⟩ := content_ok false cs hcs g (dep + 1) #[] #[]
        (n.toList ++ '>' :: (renderList ts ++ '<' :: '/' :: R)) t (fun _ => rfl) (by omega)
        (by omega)
      simp only [flushText_empty, Array.toList_empty, List.nil_append] at ek
      obtain ⟨off, eel⟩ := run_element hn' cs g (dep + 1) (by omega)
        (renderList ts ++ '<' :: '/' :: R) t kids ek
      obtain ⟨raws, e, hs⟩ := content_ok false ts hts (g + 1) dep
        ((flushText acc text).push (.element off n [] kids)) #[] R t (fun _ => rfl) (by omega)
        (by omega)
      obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil hn'.ne
      have hdc := hn'.start d (by simp [hd])
      have h1 : d ≠ '/' := by intro e; subst e; simp [tagStartChar] at hdc
      have h2 : d ≠ '!' := by intro e; subst e; simp [tagStartChar] at hdc
      have h3 : d ≠ '?' := by intro e; subst e; simp [tagStartChar] at hdc
      refine ⟨.element off n [] kids :: raws, ?_, ?_⟩
      · have er : renderList (.element n cs :: ts) ++ '<' :: '/' :: R =
            render (.element n cs) ++ (renderList ts ++ '<' :: '/' :: R) := by
          simp [renderList]
        have er2 : render (.element n cs) ++ (renderList ts ++ '<' :: '/' :: R) =
            '<' :: d :: (ds ++ '>' :: (renderList cs ++ '<' :: '/' :: (n.toList ++ ['>'])) ++
              (renderList ts ++ '<' :: '/' :: R)) := by
          simp [render_element_eq, hd]
        rw [er, er2, run_content_open _ _ _ _ _ _ h1 h2 h3, ← er2, run_bind_ok eel, e,
          flushText_empty]
        simp
      · simp [stripList, strip, rawList, rawOf, hk, hs]
termination_by _ ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

/-! ## The root element -/

theorem run_attValueGo (q : Char) : ∀ (v : List Char) (fuel : Nat) (acc : Array Char)
    (r : List Char) (t : Nat),
    (∀ c ∈ v, c ≠ q ∧ c ≠ '<' ∧ c ≠ '&' ∧ isChar c = true ∧ isS c = false) → v.length < fuel →
    (attValueGo q fuel acc).run ⟨v ++ q :: r, t⟩ =
      .ok (String.ofList (acc.toList ++ v), ⟨r, t⟩)
  | [], fuel + 1, acc, r, t, _, _ => by simp [attValueGo, run_peek, run_drop]
  | c :: v, fuel + 1, acc, r, t, h, hf => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h c (by simp)
      have ih := run_attValueGo q v fuel (acc.push c) r t (fun d hd => h d (by simp [hd]))
        (by simp at hf; omega)
      simp [attValueGo, run_peek, run_drop, h1, h2, h3, h4, h5, ih]

theorem ns_chars : ∀ c ∈ Silmaril.Formats.Xhtml.xhtmlNamespace.toList,
    c ≠ '"' ∧ c ≠ '<' ∧ c ≠ '&' ∧ isChar c = true ∧ isS c = false := by
  decide

theorem run_attributes_xmlns (fuel : Nat) (X : List Char) (t : Nat)
    (ht : Silmaril.Formats.Xhtml.xhtmlNamespace.length ≤ t) :
    (attributes (fuel + 2) #[]).run
      ⟨' ' :: ("xmlns".toList ++ '=' :: '"' ::
        (Silmaril.Formats.Xhtml.xhtmlNamespace.toList ++ '"' :: '>' :: X)), t⟩ =
      .ok (([("xmlns", Silmaril.Formats.Xhtml.xhtmlNamespace)], false), ⟨X, t⟩) := by
  have hname := run_name (n := "xmlns") (d := 'x') (ds := "mlns".toList) rfl (by decide)
    (by decide) (c := '=') (by decide)
    ('"' :: (Silmaril.Formats.Xhtml.xhtmlNamespace.toList ++ '"' :: '>' :: X)) t
  have hval := run_attValueGo '"' Silmaril.Formats.Xhtml.xhtmlNamespace.toList (t + 1) #[]
    ('>' :: X) t ns_chars (by simp [String.length_toList] at ht ⊢; omega)
  have ex : "xmlns".toList = ['x', 'm', 'l', 'n', 's'] := rfl
  rw [ex] at hname ⊢
  simp only [List.cons_append, List.nil_append] at hname ⊢
  rw [attributes, run_bind_ok (run_skipS_one (c := ' ') (d := 'x') (by decide) (by decide) _ t)]
  have heq := run_expect "=" ('"' :: (Silmaril.Formats.Xhtml.xhtmlNamespace.toList ++ '"' :: '>' :: X)) t
  simp only [show "=".toList = ['='] from rfl, List.cons_append, List.nil_append] at heq
  simp [run_startsWith, hname, eq, run_skipS_none (c := '=') (by decide),
    run_skipS_none (c := '"') (by decide), heq, attValue, run_peek, run_drop, hval,
    run_attributes_close]

theorem tagChars_head : TagChars "head" := ⟨by decide, by decide, by decide⟩
theorem tagChars_body : TagChars "body" := ⟨by decide, by decide, by decide⟩
theorem tagChars_html : TagChars "html" := ⟨by decide, by decide, by decide⟩

/-- The children of the root: `head` and `body` with the payload. -/
theorem run_html_content {ts : List Tree} (h : Payload ts) (g : Nat)
    (hg : (renderList ts).length + 20 < g) (R : List Char) (t : Nat) :
    ∃ o1 o2 kids, (content (g + 1) 0 {} #[] #[]).run
        ⟨render (.element "head" []) ++ (render (.element "body" ts) ++
          '<' :: '/' :: ("html".toList ++ '>' :: R)), t⟩ =
      .ok ([.element o1 "head" [] [], .element o2 "body" [] kids],
        ⟨'<' :: '/' :: ("html".toList ++ '>' :: R), t⟩) ∧ stripList kids = rawList ts := by
  obtain ⟨hok, hd⟩ := h
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
  have hhead_kids := run_content_end (g + 1) 1 #[] #[]
    ("head".toList ++ '>' :: (render (.element "body" ts) ++
      '<' :: '/' :: ("html".toList ++ '>' :: R))) t
  obtain ⟨o1, ehead⟩ := run_element tagChars_head [] (g + 2) 1 (by decide)
    (render (.element "body" ts) ++ '<' :: '/' :: ("html".toList ++ '>' :: R)) t []
    (by simpa [renderList, flushText] using hhead_kids)
  obtain ⟨kids, ekids, hk⟩ := content_ok false ts hok (g + 1) 1 #[] #[]
    ("body".toList ++ '>' :: ('<' :: '/' :: ("html".toList ++ '>' :: R))) t (fun _ => rfl)
    (by omega) (by simp [maxPayloadDepth] at hd; omega)
  simp only [flushText_empty, Array.toList_empty, List.nil_append] at ekids
  obtain ⟨o2, ebody⟩ := run_element tagChars_body ts (g + 1) 1 (by decide)
    ('<' :: '/' :: ("html".toList ++ '>' :: R)) t kids ekids
  refine ⟨o1, o2, kids, ?_, hk⟩
  have e1 : render (.element "head" []) ++ (render (.element "body" ts) ++
      '<' :: '/' :: ("html".toList ++ '>' :: R)) =
      '<' :: 'h' :: ("ead".toList ++ '>' :: ('<' :: '/' :: ("head".toList ++ ['>']))
        ++ (render (.element "body" ts) ++ '<' :: '/' :: ("html".toList ++ '>' :: R))) := by
    simp [render_element_eq, renderList]
  have e2 : render (.element "body" ts) ++ '<' :: '/' :: ("html".toList ++ '>' :: R) =
      '<' :: 'b' :: ("ody".toList ++ '>' :: (renderList ts ++ '<' :: '/' :: ("body".toList ++ ['>']))
        ++ '<' :: '/' :: ("html".toList ++ '>' :: R)) := by
    simp [render_element_eq]
  rw [e1, run_content_open _ _ _ _ _ _ (by decide) (by decide) (by decide), ← e1,
    run_bind_ok ehead, e2, run_content_open _ _ _ _ _ _ (by decide) (by decide) (by decide), ← e2,
    run_bind_ok ebody, run_content_end]
  simp [flushText]

theorem documentSource_eq (ts : List Tree) (R : List Char) :
    documentSource ts ++ R =
      '<' :: ("html".toList ++ ' ' :: ("xmlns".toList ++ '=' :: '"' ::
        (Silmaril.Formats.Xhtml.xhtmlNamespace.toList ++ '"' :: '>' ::
          (render (.element "head" []) ++ (render (.element "body" ts) ++
            '<' :: '/' :: ("html".toList ++ '>' :: R)))))) := by
  simp [documentSource, documentOpen, documentClose, render_element_eq, renderList,
    Silmaril.Formats.Xhtml.xhtmlNamespace]

theorem run_root {ts : List Tree} (h : Payload ts) (g : Nat)
    (hg : (renderList ts).length + 30 < g) (R : List Char) (t : Nat)
    (ht : Silmaril.Formats.Xhtml.xhtmlNamespace.length + 1 ≤ t) :
    ∃ off o1 o2 kids, (element (g + 1) 0 {}).run ⟨documentSource ts ++ R, t⟩ =
      .ok (.element off "html" [("xmlns", Silmaril.Formats.Xhtml.xhtmlNamespace)]
        [.element o1 "head" [] [], .element o2 "body" [] kids], ⟨R, t⟩) ∧
      stripList kids = rawList ts := by
  obtain ⟨o1, o2, kids, ec, hk⟩ := run_html_content h (g - 1) (by omega) R t
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hhtml := run_name (n := "html") (d := 'h') (ds := "tml".toList) rfl (by decide) (by decide)
    (c := ' ') (by decide)
    ("xmlns".toList ++ '=' :: '"' :: (Silmaril.Formats.Xhtml.xhtmlNamespace.toList ++ '"' :: '>' ::
      (render (.element "head" []) ++ (render (.element "body" ts) ++
        '<' :: '/' :: ("html".toList ++ '>' :: R))))) (t' + 1)
  have hattr := run_attributes_xmlns t'
    (render (.element "head" []) ++ (render (.element "body" ts) ++
      '<' :: '/' :: ("html".toList ++ '>' :: R))) (t' + 1) (by omega)
  have hend := run_name (n := "html") (d := 'h') (ds := "tml".toList) rfl (by decide) (by decide)
    (c := '>') (by decide) R (t' + 1)
  refine ⟨(t' + 1) - (documentSource ts ++ R).length, o1, o2, kids, ?_, hk⟩
  rw [show g' + 2 - 1 + 1 = g' + 2 by omega] at ec
  rw [documentSource_eq]
  have s1 : "html".toList = ['h', 't', 'm', 'l'] := rfl
  have s2 : "xmlns".toList = ['x', 'm', 'l', 'n', 's'] := rfl
  simp only [s1, s2, List.cons_append, List.nil_append] at hhtml hattr hend ec ⊢
  simp [element, run_expect_lt, hhtml, hattr, ec, run_expect_close, hend, run_expect_gt,
    run_skipS_none (c := '>') (by decide)]

theorem run_miscs_tag (fuel : Nat) (acc : Array RawNode) (r : List Char) (t : Nat) :
    (miscs (fuel + 1) acc).run ⟨'<' :: 'h' :: r, t⟩ = .ok (acc.toList, ⟨'<' :: 'h' :: r, t⟩) := by
  simp [miscs, misc?, run_startsWith, run_skipS_none (c := '<') (by decide)]
  rfl

theorem run_miscs_nil (fuel : Nat) (acc : Array RawNode) (t : Nat) :
    (miscs (fuel + 1) acc).run ⟨[], t⟩ = .ok (acc.toList, ⟨[], t⟩) := by
  simp [miscs, misc?, run_startsWith, skipS, run_drop]
  rfl

theorem documentSource_cons (ts : List Tree) : ∃ r, documentSource ts = '<' :: 'h' :: r :=
  ⟨_, by simpa using documentSource_eq ts []⟩

theorem length_documentSource (ts : List Tree) :
    (documentSource ts).length = (renderList ts).length + 76 := by
  have h1 : documentOpen.toList.length = 62 := by decide
  have h2 : documentClose.toList.length = 14 := by decide
  simp only [documentSource, List.length_append, h1, h2]; omega

/-- The raw pass reads a portable document. -/
theorem run_document {ts : List Tree} (h : Payload ts) :
    ∃ off o1 o2 kids, ∃ (raw : RawDocument),
      (document {}).run ⟨documentSource ts, (documentSource ts).length⟩ =
        .ok (raw, ⟨[], (documentSource ts).length⟩) ∧
      raw.xmlDecl = none ∧ raw.doctype = none ∧ raw.prolog = [] ∧ raw.epilog = [] ∧
      raw.root = .element off "html" [("xmlns", Silmaril.Formats.Xhtml.xhtmlNamespace)]
        [.element o1 "head" [] [], .element o2 "body" [] kids] ∧
      stripList kids = rawList ts := by
  have hlen := length_documentSource ts
  obtain ⟨off, o1, o2, kids, eroot, hk⟩ := run_root h (documentSource ts).length (by omega) []
    (documentSource ts).length
    (by have : Silmaril.Formats.Xhtml.xhtmlNamespace.length = 28 := by decide
        omega)
  refine ⟨off, o1, o2, kids, ⟨none, none, [], _, []⟩, ?_, rfl, rfl, rfl, rfl, rfl, hk⟩
  obtain ⟨r, hr⟩ := documentSource_cons ts
  simp only [List.append_nil] at eroot
  rw [hr] at eroot ⊢
  simp only [List.length_cons] at eroot ⊢
  simp [document, run_rest, run_startsWith, run_miscs_tag, eroot, run_miscs_nil]
  rfl

/-! ## Namespace processing -/

/-- The default namespace in force below the root. -/
def payloadScope : Scope := [(none, Silmaril.Formats.Xhtml.xhtmlNamespace)] ++ initialScope

theorem takeWhile_noColon (l : List Char) (h : ∀ c ∈ l, c ≠ ':') :
    l.takeWhile (· != ':') = l := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [h c (by simp), ih (fun d hd => h d (by simp [hd]))]

theorem dropWhile_noColon (l : List Char) (h : ∀ c ∈ l, c ≠ ':') :
    l.dropWhile (· != ':') = [] := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [h c (by simp), ih (fun d hd => h d (by simp [hd]))]

theorem qname?_tag {n : String} (hn : TagChars n) : qname? n = some ⟨none, n⟩ := by
  obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil hn.ne
  have hcolon : ∀ c ∈ n.toList, c ≠ ':' := by
    intro c hc e; subst e; have := hn.rest ':' hc; simp [tagRestChar, tagStartChar] at this
  have hname : isNCName n.toList = true := by
    simp only [isNCName, isName, hd, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨tagStart_isNameStartChar (hn.start d (by simp [hd])), ?_⟩, ?_⟩
    · simp only [List.all_eq_true]
      exact fun e he => tagRest_isNameChar (hn.rest e (by simp [hd, he]))
    · rw [← hd]
      cases hc : n.toList.contains ':' with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hc) (fun hm => hcolon _ hm rfl)
  simp [qname?, takeWhile_noColon _ hcolon, dropWhile_noColon _ hcolon, hname]

theorem resolve_elem {n : String} (hq : qname? n = some ⟨none, n⟩) (fuel off : Nat)
    (kids : List RawNode) (out : List Node)
    (hk : resolveChildren fuel payloadScope kids = .ok out) :
    resolveElement (fuel + 1) payloadScope (.element off n [] kids) =
      .ok (some (.mk ⟨none, n⟩ ⟨some Silmaril.Formats.Xhtml.xhtmlNamespace, n⟩ [] [] out)) := by
  simp [resolveElement, namespaceDecls, hq, payloadScope, lookupPrefix, initialScope,
    Silmaril.Formats.Xhtml.xhtmlNamespace]
  exact hk

theorem strip_text {r : RawNode} {v : String} (h : strip r = .text v) : r = .text v := by
  cases r <;> simp_all [strip]

theorem strip_element {r : RawNode} {n : String} {cs : List RawNode}
    (h : strip r = .element 0 n [] cs) :
    ∃ off kids, r = .element off n [] kids ∧ stripList kids = cs := by
  cases r with
  | element off n' a kids =>
      simp only [strip, RawNode.element.injEq] at h
      obtain ⟨_, rfl, rfl, rfl⟩ := h
      exact ⟨off, kids, rfl, rfl⟩
  | _ => simp [strip] at h

theorem stripList_cons {raws : List RawNode} {t : Tree} {ts : List Tree}
    (h : stripList raws = rawList (t :: ts)) :
    ∃ r rs, raws = r :: rs ∧ strip r = rawOf t ∧ stripList rs = rawList ts := by
  cases raws with
  | nil => simp [stripList, rawList] at h
  | cons r rs =>
      simp only [stripList, rawList, List.cons.injEq] at h
      exact ⟨r, rs, rfl, h.1, h.2⟩

/-- Namespace processing of the payload below the root. -/
theorem resolve_payload : ∀ (b : Bool) (ts : List Tree), docForestOk b ts = true →
    ∀ (raws : List RawNode) (fuel : Nat), stripList raws = rawList ts →
    (renderList ts).length < fuel →
    resolveChildren fuel payloadScope raws = .ok (xmlNodes ts)
  | _, [], _, raws, fuel, hs, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [renderList] at hf; omega⟩
      cases raws with
      | nil => simp [resolveChildren, xmlNodes]; rfl
      | cons => simp [stripList, rawList] at hs
  | b, .text cs :: ts, h, raws, fuel, hs, hf => by
      obtain ⟨_, hne, _, hts⟩ := docText_of_ok h
      obtain ⟨r, rs, rfl, hr, hrs⟩ := stripList_cons hs
      have hr := strip_text hr
      subst hr
      have hlen : 1 ≤ cs.length := by
        cases cs with
        | nil => exact absurd rfl hne
        | cons => simp
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [renderList, render] at hf; omega⟩
      have ih := resolve_payload true ts hts rs f hrs (by simp [renderList, render] at hf; omega)
      simp [resolveChildren, ih, xmlNodes, xmlNode]
  | b, .element n cs :: ts, h, raws, fuel, hs, hf => by
      obtain ⟨hn, hcs, hts⟩ := docElement_of_ok h
      have hn' := tagChars_of_safe (safeTag_of_doc hn)
      obtain ⟨r, rs, rfl, hr, hrs⟩ := stripList_cons hs
      obtain ⟨off, kids, rfl, hk⟩ := strip_element hr
      have hl := length_render_element n cs
      have hlen : (renderList (.element n cs :: ts)).length =
          (render (.element n cs)).length + (renderList ts).length := by simp [renderList]
      obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 2 := ⟨fuel - 2, by omega⟩
      have hkids := resolve_payload false cs hcs kids g hk (by omega)
      have helem := resolve_elem (qname?_tag hn') g off kids _ hkids
      have ih := resolve_payload false ts hts rs (g + 1) hrs (by omega)
      simp [resolveChildren, helem, ih, xmlNodes, xmlNode]
termination_by _ ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

theorem resolve_root {ts : List Tree} (h : Payload ts) (fuel off o1 o2 : Nat)
    (kids : List RawNode) (hk : stripList kids = rawList ts)
    (hf : (renderList ts).length + 10 < fuel) :
    resolveElement fuel initialScope
      (.element off "html" [("xmlns", Silmaril.Formats.Xhtml.xhtmlNamespace)]
        [.element o1 "head" [] [], .element o2 "body" [] kids]) = .ok (some (xmlDocument ts).root) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 5 := ⟨fuel - 5, by omega⟩
  have hbody := resolve_elem (qname?_tag tagChars_body) (f + 1) o2 kids _
    (resolve_payload false ts h.1 kids (f + 1) hk (by omega))
  have hhead := resolve_elem (qname?_tag tagChars_head) (f + 2) o1 [] []
    (by simp [resolveChildren]; rfl)
  have hhtml := qname?_tag tagChars_html
  have hns : namespaceDecls off [("xmlns", Silmaril.Formats.Xhtml.xhtmlNamespace)] =
      .ok ([⟨none, Silmaril.Formats.Xhtml.xhtmlNamespace⟩], []) := by
    simp [namespaceDecls, Silmaril.Formats.Xhtml.xhtmlNamespace, xmlNamespace, xmlnsNamespace]
    rfl
  simp only [payloadScope, initialScope, List.singleton_append,
    Silmaril.Formats.Xhtml.xhtmlNamespace] at hhead hbody
  simp only [resolveElement, hns, hhtml]
  simp [lookupPrefix, initialScope, Silmaril.Formats.Xhtml.xhtmlNamespace,
    resolveChildren, xmlDocument, hhead, hbody]
  rfl

/-! ## Bytes

The bytes start with `<h`: no byte order mark and no XML declaration, so they
are decoded as UTF-8; the source has no carriage return, so line-end
normalization is the identity. -/

theorem toList_data (b : ByteArray) : b.toList = b.data.toList := by
  simp [ByteArray.toList, byteArray_toList_loop]
theorem documentSource_head (ts : List Tree) :
    documentSource ts = '<' :: 'h' :: (documentSource ts).drop 2 := by
  simp only [documentSource, documentOpen]; rfl

theorem serializeDocument_head (ts : List Tree) :
    serializeDocument ts = 60 :: 104 :: (String.ofList ((documentSource ts).drop 2)).toUTF8.toList := by
  simp only [serializeDocument]
  rw [documentSource_head]
  simp [String.toUTF8, toList_data]
  rfl

theorem decode_serializeDocument (ts : List Tree) :
    decode (serializeDocument ts) = .ok (documentSource ts) := by
  have hd : declaredEncoding? (serializeDocument ts) = none := by
    rw [serializeDocument_head]; simp [declaredEncoding?, latin1Chars]
  have hu : String.fromUTF8? (ByteArray.mk (serializeDocument ts).toArray) =
      some (String.ofList (documentSource ts)) := by
    have : ByteArray.mk (serializeDocument ts).toArray = (String.ofList (documentSource ts)).toUTF8 := by
      apply ByteArray.ext; simp [serializeDocument, toList_data]
    rw [this, fromUTF8?_toUTF8]
  have hh := serializeDocument_head ts
  unfold decode
  rw [hd]
  generalize serializeDocument ts = B at hh hu
  subst hh
  simp at hu ⊢
  simp [hu]

theorem normalizeLineEnds_id : ∀ cs : List Char, '\r' ∉ cs → normalizeLineEnds cs = cs
  | [], _ => by simp [normalizeLineEnds]
  | c :: cs, h => by
      have hc : c ≠ '\r' := fun e => h (e ▸ List.mem_cons_self)
      have ih := normalizeLineEnds_id cs (fun m => h (List.mem_cons_of_mem _ m))
      rw [normalizeLineEnds.eq_def]
      split <;> simp_all

theorem tagChar_ne_cr {n : String} (hn : TagChars n) : '\r' ∉ n.toList := fun m => by
  have := hn.rest _ m; revert this; decide

theorem renderList_no_cr : ∀ (b : Bool) (ts : List Tree), docForestOk b ts = true →
    '\r' ∉ renderList ts
  | _, [], _ => by simp [renderList]
  | b, .text cs :: ts, h => by
      obtain ⟨_, _, hcs, hts⟩ := docText_of_ok h
      have ih := renderList_no_cr true ts hts
      simp only [renderList, render, List.mem_append, not_or]
      refine ⟨fun m => ?_, ih⟩
      have := (docText_facts (hcs _ m)).2.2.2.2; revert this; decide
  | b, .element n cs :: ts, h => by
      obtain ⟨hn, hcs, hts⟩ := docElement_of_ok h
      have hn' := tagChar_ne_cr (tagChars_of_safe (safeTag_of_doc hn))
      have ih1 := renderList_no_cr false cs hcs
      have ih2 := renderList_no_cr false ts hts
      simp only [renderList, render_element_eq, List.mem_append, List.mem_cons, not_or]
      simp_all
termination_by _ ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

theorem documentSource_no_cr {ts : List Tree} (h : Payload ts) : '\r' ∉ documentSource ts := by
  have := renderList_no_cr false ts h.1
  simp only [documentSource, List.mem_append, not_or]
  exact ⟨⟨by decide, this⟩, by decide⟩

theorem parseChars_documentSource {ts : List Tree} (h : Payload ts) :
    parseChars (documentSource ts) = .ok (xmlDocument ts) := by
  obtain ⟨off, o1, o2, kids, raw, hrun, h1, h2, h3, h4, hroot, hk⟩ := run_document h
  have hlen := length_documentSource ts
  have hr := resolve_root h (2 * (documentSource ts).length + 2) off o1 o2 kids hk (by omega)
  unfold parseChars
  simp only [hrun, except_bind_ok, hroot, hr]
  simp only [h1, h2, h3, h4, List.map_nil]
  rfl

theorem parse?_serializeDocument {ts : List Tree} (h : Payload ts) :
    Silmaril.Formats.Xml.parse? (serializeDocument ts) = some (xmlDocument ts) := by
  simp only [parse?, parseWithError, decode_serializeDocument, except_bind_ok,
    normalizeLineEnds_id _ (documentSource_no_cr h), parseChars_documentSource h]
  rfl

end Silmaril.Proofs.Markup.Compare.Portable.Document
