module

public import Silmaril.Markup.Compare.Portable.Defs

/-! # The bounded HTML parser on the portable subset

`Silmaril.Parse.Html.parse?` returns `htmlNodes ts` on `serialize ts` for every
`Fragment ts`. The proof follows the parser's fuel: `renderList ts` is shorter
than the fuel `document?` supplies. -/

public section

namespace Silmaril.Proofs.Markup.Compare.Portable

open Silmaril.Markup.Compare.Portable
open Silmaril.Parse.Html
open Silmaril.Parse.Html.Internal

theorem textChar_ne_lt {c : Char} (h : textChar c = true) : c ≠ '<' := by
  intro e; subst e; simp [textChar] at h

theorem tagStartChar_isNameStart {c : Char} (h : tagStartChar c = true) :
    isNameStart c = true := by
  simp only [tagStartChar, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [isNameStart, isAsciiLetter, h.1, h.2]

theorem tagRestChar_isNameRest {c : Char} (h : tagRestChar c = true) :
    isNameRest c = true := by
  simp only [tagRestChar, tagStartChar, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (h | h) | h
  · simp [isNameRest, isAsciiLetter, h.1, h.2]
  · simp [isNameRest, h.1, h.2]
  · subst h; decide

/-- The characters of a subset tag name. -/
structure TagChars (name : String) : Prop where
  ne : name.toList ≠ []
  start : ∀ c, name.toList.head? = some c → tagStartChar c = true
  rest : ∀ c ∈ name.toList, tagRestChar c = true

theorem tagChars_of_safe {name : String} (h : SafeTag name = true) : TagChars name := by
  unfold SafeTag at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h, _⟩ := h
  split at h
  · rename_i c cs hl
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨by simp [hl], by simp [hl, h.1], ?_⟩
    intro d hd
    rw [hl] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · simp [tagRestChar, h.1]
    · exact h.2 d hd
  · simp at h

theorem takeWhile_name (l : List Char) (hl : ∀ c ∈ l, tagRestChar c = true)
    (rest : List Char) :
    (l ++ '>' :: rest).takeWhile isNameRest = l := by
  induction l with
  | nil => simp [isNameRest, isAsciiLetter]
  | cons c cs ih =>
      have hc := tagRestChar_isNameRest (hl c (by simp))
      simp [hc, ih (fun d hd => hl d (by simp [hd]))]

theorem name?_tag {name : String} (h : TagChars name) (rest : List Char) :
    name? (name.toList ++ '>' :: rest) = some (name, '>' :: rest) := by
  unfold name?
  rw [takeWhile_name _ h.rest]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil h.ne
  have hc := tagStartChar_isNameStart (h.start c (by simp [hcs]))
  have hb : (name.toList.isEmpty || !isNameStart name.toList.head!) = false := by
    simp [hcs, hc]
  simp only [hb, Bool.false_eq_true, ↓reduceIte, String.ofList_toList, List.drop_left]

theorem closing?_tag {name : String} (h : TagChars name) (rest : List Char) :
    closing? name ('<' :: '/' :: (name.toList ++ '>' :: rest)) = some rest := by
  simp [closing?, name?_tag h, skipSpace, isSpace]

theorem attributes?_open (fuel : Nat) (rest : List Char) :
    attributes? (fuel + 1) ('>' :: rest) = some ([], .open, rest) := by
  simp [attributes?, skipSpace, isSpace]

/-- An element whose children are already parsed. -/
theorem node?_element {name : String} (h : TagChars name) (cs : List Tree)
    (fuel : Nat) (rest : List Char)
    (hch : children? (fuel + 1) (renderList cs ++ '<' :: '/' :: (name.toList ++ '>' :: rest)) =
      some (htmlNodes cs, '<' :: '/' :: (name.toList ++ '>' :: rest))) :
    node? (fuel + 2) (render (.element name cs) ++ rest) =
      some (htmlNode (.element name cs), rest) := by
  have e : render (.element name cs) ++ rest =
      '<' :: (name.toList ++ '>' ::
        (renderList cs ++ '<' :: '/' :: (name.toList ++ '>' :: rest))) := by
    simp [render]
  rw [e]
  simp only [node?]
  rw [name?_tag h]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [attributes?_open]
  simp only [Option.bind_some]
  rw [hch]
  simp only [Option.bind_some]
  rw [closing?_tag h]
  simp [htmlNode]

theorem render_element_eq (n : String) (cs : List Tree) :
    render (.element n cs) =
      '<' :: (n.toList ++ '>' :: (renderList cs ++ '<' :: '/' :: (n.toList ++ ['>']))) := by
  simp [render]

theorem render_element_cons {n : String} (hn : TagChars n) (cs : List Tree) :
    ∃ d r, render (.element n cs) = '<' :: d :: r ∧ d ≠ '/' := by
  obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil hn.ne
  refine ⟨d, _, by rw [render_element_eq, hd]; rfl, ?_⟩
  intro e; subst e
  have := hn.start '/' (by simp [hd]); simp [tagStartChar] at this

theorem children?_step (f : Nat) (input : List Char) (hne : input ≠ [])
    (hns : ∀ r, input ≠ '<' :: '/' :: r) :
    children? (f + 1) input = (node? f input).bind fun x =>
      (children? f x.2).bind fun y => some (x.1 :: y.1, y.2) := by
  rw [children?]
  · rfl
  all_goals (intros; simp_all)

theorem renderList_head {b : Bool} {ts : List Tree} (h : forestOk b ts = true)
    (hb : b = true) : ts = [] ∨ ∃ r, renderList ts = '<' :: r := by
  match ts, h with
  | [], _ => exact .inl rfl
  | .text _ :: _, h => subst hb; simp [forestOk, itemOk] at h
  | .element n cs :: ts, _ =>
      exact .inr ⟨_, by rw [renderList, render_element_eq]; rfl⟩

theorem takeWhile_text (cs rest : List Char) (hcs : ∀ c ∈ cs, textChar c = true)
    (hrest : rest = [] ∨ ∃ r, rest = '<' :: r) :
    (cs ++ rest).takeWhile (· != '<') = cs := by
  induction cs with
  | nil => rcases hrest with rfl | ⟨r, rfl⟩ <;> simp
  | cons c cs ih =>
      have hc := textChar_ne_lt (hcs c (by simp))
      simp [hc, ih (fun d hd => hcs d (by simp [hd]))]

/-- A text node followed by markup or the end of input. -/
theorem node?_text (cs rest : List Char) (fuel : Nat) (hne : cs ≠ [])
    (hcs : ∀ c ∈ cs, textChar c = true) (hrest : rest = [] ∨ ∃ r, rest = '<' :: r) :
    node? (fuel + 1) (cs ++ rest) = some (htmlNode (.text cs), rest) := by
  obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc := textChar_ne_lt (hcs c (by simp))
  have ht := takeWhile_text (c :: cs') rest hcs hrest
  simp only [List.cons_append] at ht ⊢
  rw [node?]
  · simp only [ht]
    simp [htmlNode]
  · intro r e; simp only [List.cons.injEq] at e; exact hc e.1

theorem textChars_of_ok {b : Bool} {cs : List Char} {ts : List Tree}
    (h : forestOk b (.text cs :: ts) = true) :
    b = false ∧ cs ≠ [] ∧ (∀ c ∈ cs, textChar c = true) ∧ forestOk true ts = true := by
  simp only [forestOk, itemOk, Tree.isText, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem element_of_ok {b : Bool} {n : String} {cs ts : List Tree}
    (h : forestOk b (.element n cs :: ts) = true) :
    SafeTag n = true ∧ forestOk false cs = true ∧ forestOk false ts = true := by
  simp only [forestOk, itemOk, Tree.isText, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem length_render_element (n : String) (cs : List Tree) :
    (render (.element n cs)).length = (renderList cs).length + 2 * n.toList.length + 5 := by
  simp [render]; omega

theorem render_ne_nil {b : Bool} {t : Tree} {ts : List Tree} (h : forestOk b (t :: ts) = true) :
    1 ≤ (render t).length := by
  match t, h with
  | .text cs, h =>
      have := (textChars_of_ok h).2.1
      cases cs with
      | nil => exact absurd rfl this
      | cons => simp [render]
  | .element n cs, _ => rw [length_render_element]; omega

/-- `children?` reads a subset sibling list up to the following end tag. -/
theorem children?_ok : ∀ (b : Bool) (ts : List Tree), forestOk b ts = true →
    ∀ (fuel : Nat) (rest : List Char), (renderList ts).length < fuel →
    children? fuel (renderList ts ++ '<' :: '/' :: rest) =
      some (htmlNodes ts, '<' :: '/' :: rest)
  | _, [], _, fuel, rest, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [renderList] at hf; omega⟩
      simp [children?, renderList, htmlNodes]
  | b, .text cs :: ts, h, fuel, rest, hf => by
      obtain ⟨_, hne, hcs, hts⟩ := textChars_of_ok h
      have hlen := render_ne_nil h
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hstop : renderList ts ++ '<' :: '/' :: rest = [] ∨
          ∃ r, renderList ts ++ '<' :: '/' :: rest = '<' :: r := by
        rcases renderList_head hts rfl with rfl | ⟨r, hr⟩
        · exact .inr ⟨_, rfl⟩
        · exact .inr ⟨_, by rw [hr]; rfl⟩
      obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne
      have hc := textChar_ne_lt (hcs c (by simp))
      have hrec := children?_ok true ts hts f rest (by simp [renderList, render] at hf ⊢; omega)
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 :=
        ⟨f - 1, by simp [renderList, render] at hf; omega⟩
      have hn := node?_text (c :: cs') (renderList ts ++ '<' :: '/' :: rest) g hne hcs hstop
      simp only [renderList, render, List.append_assoc, List.cons_append] at hn ⊢
      rw [children?_step _ _ (by simp) (fun r e => by simp at e; exact hc e.1), hn]
      simp [hrec, htmlNodes]
  | b, .element n cs :: ts, h, fuel, rest, hf => by
      obtain ⟨hn, hcs, hts⟩ := element_of_ok h
      have hn := tagChars_of_safe hn
      have hl := length_render_element n cs
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [renderList] at hf; omega⟩
      have hrl : (renderList (.element n cs :: ts)).length =
          (render (.element n cs)).length + (renderList ts).length := by simp [renderList]
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
      have hch := children?_ok false cs hcs (g + 1)
        (n.toList ++ '>' :: (renderList ts ++ '<' :: '/' :: rest)) (by omega)
      have hnode := node?_element hn cs g (renderList ts ++ '<' :: '/' :: rest) hch
      have hrec := children?_ok false ts hts (g + 2) rest (by omega)
      have e : renderList (.element n cs :: ts) ++ '<' :: '/' :: rest =
          render (.element n cs) ++ (renderList ts ++ '<' :: '/' :: rest) := by
        simp [renderList]
      rw [e]
      obtain ⟨d, r, hr, hd⟩ := render_element_cons hn cs
      rw [children?_step _ _ (by simp [hr]) (fun r' e => by simp [hr] at e; exact hd e.1), hnode]
      simp [hrec, htmlNodes]
termination_by _ ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

/-- The document loop of `document?` reads a whole subset fragment. -/
theorem loop_ok : ∀ (b : Bool) (ts : List Tree), forestOk b ts = true →
    ∀ (fuel : Nat), (renderList ts).length < fuel →
    document?.loop fuel (renderList ts) = some (htmlNodes ts)
  | _, [], _, fuel, hf => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp [renderList] at hf; omega⟩
      simp [document?.loop, renderList, htmlNodes]
  | b, .text cs :: ts, h, fuel, hf => by
      obtain ⟨_, hne, hcs, hts⟩ := textChars_of_ok h
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hstop : renderList ts = [] ∨ ∃ r, renderList ts = '<' :: r := by
        rcases renderList_head hts rfl with rfl | ⟨r, hr⟩
        · exact .inl rfl
        · exact .inr ⟨_, hr⟩
      obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne
      have hrec := loop_ok true ts hts f (by simp [renderList, render] at hf ⊢; omega)
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 :=
        ⟨f - 1, by simp [renderList, render] at hf; omega⟩
      have hn := node?_text (c :: cs') (renderList ts) g hne hcs hstop
      simp only [renderList, render, List.cons_append] at hn ⊢
      simp [document?.loop, hn, hrec, htmlNodes]
  | b, .element n cs :: ts, h, fuel, hf => by
      obtain ⟨hn, hcs, hts⟩ := element_of_ok h
      have hn := tagChars_of_safe hn
      have hl := length_render_element n cs
      have hrl : (renderList (.element n cs :: ts)).length =
          (render (.element n cs)).length + (renderList ts).length := by simp [renderList]
      obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 3 := ⟨fuel - 3, by omega⟩
      have hch := children?_ok false cs hcs (g + 1)
        (n.toList ++ '>' :: renderList ts) (by omega)
      have hnode := node?_element hn cs g (renderList ts) hch
      have hrec := loop_ok false ts hts (g + 2) (by omega)
      have e : renderList (.element n cs :: ts) = render (.element n cs) ++ renderList ts := rfl
      rw [e]
      obtain ⟨d, r, hr, _⟩ := render_element_cons hn cs
      rw [hr] at hnode ⊢
      simp only [List.cons_append] at hnode ⊢
      simp [document?.loop, hnode, hrec, htmlNodes]
termination_by _ ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

theorem document?_ok {ts : List Tree} (h : Fragment ts) :
    document? (renderList ts) = some ⟨htmlNodes ts⟩ := by
  simp [document?, loop_ok false ts h _ (Nat.lt_succ_self _)]

end Silmaril.Proofs.Markup.Compare.Portable
