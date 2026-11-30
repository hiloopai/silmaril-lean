module

public import Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Parser

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar
open Silmaril.Languages.Rust.Grammar.Parser

private theorem punct_some {ch : Char} {trees : List TokenTree} {eof : Nat}
    {span : Span} {after : Cursor} (h : punct ch ⟨trees, eof⟩ = some (span, after)) :
    ∃ spacing suffix, trees = .leaf span (.punct ch spacing) :: suffix ∧ after = ⟨suffix, eof⟩ := by
  cases trees with
  | nil => simp [punct] at h
  | cons first suffix =>
    cases first with
    | group => simp [punct] at h
    | leaf start token =>
      cases token with
      | word | decimal | literal => simp [punct] at h
      | punct found spacing =>
        by_cases hc : found = ch
        · subst found
          simp [punct] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨spacing, suffix, rfl, rfl⟩
        · simp [punct, hc] at h

private theorem identifier_sound {trees : List TokenTree} {eof : Nat} {name : Ident}
    {after : Cursor} (h : identifier ⟨trees, eof⟩ = .ok (name, after)) :
    ∃ span spelling suffix, trees = .leaf span (.word spelling) :: suffix ∧
      after = ⟨suffix, eof⟩ ∧ FnTypeParamIdent span spelling name := by
  cases trees with
  | nil => simp [identifier] at h
  | cons first suffix =>
    cases first with
    | group => simp [identifier] at h
    | leaf span token =>
      cases token with
      | punct | decimal | literal => simp [identifier] at h
      | word spelling =>
        cases raw : rawIdentText spelling with
        | none =>
          simp only [identifier, raw, Option.isSome_none, Option.getD_none, Bool.false_eq_true,
            ite_false] at h
          split at h
          · contradiction
          · rename_i valid
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
            simp [Bool.or_eq_true] at valid
            exact ⟨span, spelling, suffix, rfl, rfl,
              .plain raw valid.1.1 valid.1.2 valid.2⟩
        | some text =>
          simp only [identifier, raw, Option.isSome_some, Option.getD_some, ite_true] at h
          split at h
          · contradiction
          · rename_i valid
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
            simp [Bool.or_eq_true] at valid
            exact ⟨span, spelling, suffix, rfl, rfl,
              .raw raw valid.1.1 valid.1.2 valid.2⟩

private theorem identifier_complete {span : Span} {spelling : String} {name : Ident}
    (h : FnTypeParamIdent span spelling name) (eof : Nat) (rest : List TokenTree) :
    identifier ⟨.leaf span (.word spelling) :: rest, eof⟩ = .ok (name, ⟨rest, eof⟩) := by
  cases h <;> rename_i raw nonempty notUnderscore allowed <;>
    simp [identifier, raw, nonempty, notUnderscore, allowed]

private theorem distinctNames_iff (names : List Ident) :
    distinctNames names = .ok () ↔ (names.map Ident.text).Nodup := by
  let step : Ident → List String → Except Diagnostic (ForInStep (List String)) :=
    fun name seen => if seen.contains name.text then
      .error (diagnostic .expected name.span "duplicate parameter name")
      else .ok (.yield (name.text :: seen))
  have loop (names : List Ident) (seen : List String) :
      (forIn names seen step >>= fun _ => pure ()) = .ok () ↔
        (names.map Ident.text).Nodup ∧ ∀ text ∈ names.map Ident.text, text ∉ seen := by
    induction names generalizing seen with
    | nil => simp [bind, Except.bind, pure, Except.pure]
    | cons name names ih =>
      rw [List.forIn_cons]
      by_cases seenName : name.text ∈ seen
      · simp [step, seenName, bind, Except.bind]
      · have check : step name seen = .ok (.yield (name.text :: seen)) := by simp [step, seenName]
        simp only [check, bind, Except.bind]
        change (forIn names (name.text :: seen) step >>= fun _ => pure ()) = .ok () ↔ _
        rw [ih]
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
        constructor
        · rintro ⟨unique, fresh⟩
          refine ⟨⟨fun h => (fresh _ h).1 rfl, unique⟩, ?_⟩
          rintro text (rfl | h)
          · exact seenName
          · exact (fresh _ h).2
        · rintro ⟨⟨freshName, unique⟩, fresh⟩
          exact ⟨unique, fun text h => ⟨fun eq => freshName (eq ▸ h), fresh _ (Or.inr h)⟩⟩
  change (forIn names [] step >>= fun _ => pure ()) = .ok () ↔ _
  simpa using loop names []

private abbrev parseNames := commaList (fun c => (punct '>' c).isSome) ", or >" identifier

private theorem parseNames_sound {fuel eof endByte : Nat} {trees rest : List TokenTree}
    {names : List Ident} {closeSpan : Span} {spacing : Spacing}
    (h : parseNames fuel ⟨trees, eof⟩ =
      .ok (names, ⟨.leaf closeSpan (.punct '>' spacing) :: rest, endByte⟩)) :
    FnTypeParamList trees names rest := by
  induction fuel generalizing trees names with
  | zero => simp [parseNames, commaList] at h
  | succ fuel ih =>
    simp only [parseNames, commaList] at h
    split at h
    · have eq := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨rfl, eq⟩ := eq
      cases eq
      exact .close
    · cases item : identifier ⟨trees, eof⟩ with
      | error d => simp [item, bind, Except.bind] at h
      | ok result =>
        obtain ⟨name, after⟩ := result
        obtain ⟨span, spelling, suffix, rfl, rfl, valid⟩ := identifier_sound item
        simp only [item, bind, Except.bind] at h
        split at h
        · have eq := Prod.mk.inj (Except.ok.inj h)
          obtain ⟨rfl, eq⟩ := eq
          cases eq
          exact .last valid
        · cases comma : punct ',' ⟨suffix, eof⟩ with
          | none => simp [comma, require] at h
          | some result =>
            obtain ⟨commaSpan, afterComma⟩ := result
            obtain ⟨commaSpacing, tail, rfl, rfl⟩ := punct_some comma
            simp only [comma, require] at h
            cases next : parseNames fuel ⟨tail, eof⟩ with
            | error d =>
              unfold parseNames at next
              simp [next] at h
            | ok result =>
              obtain ⟨tailNames, closing⟩ := result
              unfold parseNames at next
              rw [next] at h
              have eq := Prod.mk.inj (Except.ok.inj h)
              obtain ⟨rfl, rfl⟩ := eq
              exact .comma valid (ih next)

private theorem parseNames_complete {trees rest : List TokenTree} {names : List Ident}
    (h : FnTypeParamList trees names rest) (eof fuel : Nat) (enough : names.length < fuel) :
    ∃ span spacing, parseNames fuel ⟨trees, eof⟩ =
      .ok (names, ⟨.leaf span (.punct '>' spacing) :: rest, eof⟩) := by
  induction h generalizing fuel with
  | @close span spacing rest =>
    cases fuel with
    | zero => simp at enough
    | succ fuel => exact ⟨span, spacing, by simp [parseNames, commaList, punct, pure, Except.pure]⟩
  | @last span closeSpan spacing spelling name rest valid =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      exact ⟨closeSpan, spacing, by
        simp [parseNames, commaList, punct, identifier_complete valid, bind, Except.bind,
          pure, Except.pure]⟩
  | @comma span commaSpan spacing spelling name trees rest names valid tail ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      obtain ⟨closeSpan, closeSpacing, parsed⟩ := ih fuel (by simpa using enough)
      have wordNotClose : punct '>'
          ⟨.leaf span (.word spelling) :: .leaf commaSpan (.punct ',' spacing) :: trees, eof⟩ =
          none := rfl
      have commaNotClose : punct '>' ⟨.leaf commaSpan (.punct ',' spacing) :: trees, eof⟩ =
          none := rfl
      have comma : punct ',' ⟨.leaf commaSpan (.punct ',' spacing) :: trees, eof⟩ =
          some (commaSpan, ⟨trees, eof⟩) := rfl
      unfold parseNames at parsed
      exact ⟨closeSpan, closeSpacing, by
        simp [parseNames, commaList, wordNotClose, commaNotClose, comma, identifier_complete valid,
          require, bind, Except.bind, pure, Except.pure, parsed]⟩

private theorem requirePunct_cons (ch : Char) (span : Span) (spacing : Spacing)
    (trees : List TokenTree) (eof : Nat) :
    requirePunct ch ⟨.leaf span (.punct ch spacing) :: trees, eof⟩ = .ok (span, ⟨trees, eof⟩) := by
  simp [requirePunct, require, punct]

private theorem angleList_sound {fuel eof : Nat} {openSpan closeSpan : Span} {spacing : Spacing}
    {trees : List TokenTree} {names : List Ident} {after : Cursor}
    (h : angleList identifier fuel ⟨.leaf openSpan (.punct '<' spacing) :: trees, eof⟩ =
      .ok (names, closeSpan, after)) : FnTypeParamList trees names after.trees := by
  change (do
    let (_, start) ← requirePunct '<' ⟨.leaf openSpan (.punct '<' spacing) :: trees, eof⟩
    let (items, closing) ← parseNames fuel start
    let (span, rest) ← requirePunct '>' closing
    pure (items, span, rest)) = _ at h
  simp only [requirePunct_cons, bind, Except.bind] at h
  cases parsed : parseNames fuel ⟨trees, eof⟩ with
  | error d => simp [parsed] at h
  | ok result =>
    obtain ⟨items, ⟨closing, endByte⟩⟩ := result
    simp only [parsed] at h
    cases close : punct '>' ⟨closing, endByte⟩ with
    | none => simp [requirePunct, require, close] at h
    | some result =>
      obtain ⟨span, rest⟩ := result
      obtain ⟨closeSpacing, suffix, rfl, rfl⟩ := punct_some close
      simp [requirePunct, require, close, pure, Except.pure] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact parseNames_sound parsed

private theorem angleList_complete {openSpan : Span} {spacing : Spacing}
    {trees rest : List TokenTree} {names : List Ident} (h : FnTypeParamList trees names rest)
    (eof fuel : Nat) (enough : names.length < fuel) :
    ∃ closeSpan, angleList identifier fuel ⟨.leaf openSpan (.punct '<' spacing) :: trees, eof⟩ =
      .ok (names, closeSpan, ⟨rest, eof⟩) := by
  obtain ⟨closeSpan, closeSpacing, parsed⟩ := parseNames_complete h eof fuel enough
  refine ⟨closeSpan, ?_⟩
  change (do
    let (_, start) ← requirePunct '<' ⟨.leaf openSpan (.punct '<' spacing) :: trees, eof⟩
    let (items, closing) ← parseNames fuel start
    let (span, after) ← requirePunct '>' closing
    pure (items, span, after)) = _
  simp [requirePunct_cons, bind, Except.bind, parsed, pure, Except.pure]

public theorem parseFnTypeParams_sound {fuel eof : Nat} {trees rest : List TokenTree}
    {names : List Ident} (h : parseFnTypeParams fuel eof trees = .ok (names, rest)) :
    FnTypeParams trees names rest := by
  cases opening : punct '<' ⟨trees, eof⟩ with
  | none =>
    simp [parseFnTypeParams, fnTypeParams, opening, distinctNames, bind, Except.bind, pure,
      Except.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .omitted (by rintro span spacing suffix rfl; simp [punct] at opening)
  | some result =>
    obtain ⟨span, after⟩ := result
    obtain ⟨spacing, body, rfl, rfl⟩ := punct_some opening
    simp only [parseFnTypeParams, fnTypeParams, opening, Option.isSome_some, ite_true] at h
    cases parsed : angleList identifier fuel ⟨.leaf span (.punct '<' spacing) :: body, eof⟩ with
    | error d => simp [parsed, Except.map, bind, Except.bind] at h
    | ok result =>
      obtain ⟨items, closeSpan, after⟩ := result
      cases unique : distinctNames items with
      | error d => simp [parsed, unique, Except.map, bind, Except.bind] at h
      | ok checked =>
        cases checked
        simp [parsed, unique, Except.map, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .present (angleList_sound parsed) ((distinctNames_iff _).mp unique)

public theorem parseFnTypeParams_complete {fuel eof : Nat} {trees rest : List TokenTree}
    {names : List Ident} (h : FnTypeParams trees names rest) (enough : names.length < fuel) :
    parseFnTypeParams fuel eof trees = .ok (names, rest) := by
  cases h with
  | @omitted trees noOpen =>
    have opening : punct '<' ⟨trees, eof⟩ = none := by
      cases hp : punct '<' ⟨trees, eof⟩ with
      | none => rfl
      | some result =>
        obtain ⟨span, after⟩ := result
        obtain ⟨spacing, suffix, eq, _⟩ := punct_some hp
        exact (noOpen span spacing suffix eq).elim
    simp [parseFnTypeParams, fnTypeParams, opening, distinctNames, bind, Except.bind, pure,
      Except.pure]
  | @present span spacing trees rest names body unique =>
    have openAngle : punct '<' ⟨.leaf span (.punct '<' spacing) :: trees, eof⟩ =
        some (span, ⟨trees, eof⟩) := by simp [punct]
    obtain ⟨closeSpan, parsed⟩ := angleList_complete (openSpan := span) (spacing := spacing)
      body eof fuel enough
    simp [parseFnTypeParams, fnTypeParams, openAngle, parsed, (distinctNames_iff _).mpr unique,
      Except.map, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Languages.Rust.Grammar
