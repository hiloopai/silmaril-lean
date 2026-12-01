module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Lifetime.Parser
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Lifetime.Parser
public import Silmaril.Languages.Rust.Grammar.ItemSequence

public section

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust
open Silmaril.Languages.Rust.Grammar

private theorem takeLifetimePunct_iff {ch : Char} {trees rest : List TokenTree} {span : Span} :
    takeLifetimePunct ch trees = some (span, rest) ↔
      ∃ spacing, trees = .leaf span (.punct ch spacing) :: rest := by
  constructor
  · intro h
    unfold takeLifetimePunct at h
    split at h
    · rename_i foundSpan actual spacing suffix
      split at h
      · rename_i same
        have eq : actual = ch := by simpa using same
        subst actual
        cases h
        exact ⟨spacing, rfl⟩
      · contradiction
    · contradiction
  · rintro ⟨spacing, rfl⟩
    simp [takeLifetimePunct]

private theorem takeLifetimePunct_none {ch : Char} {trees : List TokenTree} :
    takeLifetimePunct ch trees = none ↔ foreignLifetimeStops [ch] trees = false := by
  unfold takeLifetimePunct
  split <;> simp_all [foreignLifetimeStops]

private theorem parseForeignLifetime_iff {binder : Bool} {eofByte : Nat} {trees rest : List TokenTree}
    {name : ForeignLifetime} :
    parseForeignLifetime binder eofByte trees = .ok (name, rest) ↔
      ForeignLifetimePrefix binder trees name rest := by
  constructor
  · intro h
    unfold parseForeignLifetime at h
    split at h
    · rename_i apostrophe span spelling suffix
      by_cases admitted : foreignLifetimeName binder spelling = true
      · simp [admitted, pure, Except.pure] at h
        rcases h with ⟨rfl, rfl⟩
        exact .lifetime admitted
      · simp [admitted, bind, Except.bind, pure, Except.pure] at h
    · contradiction
  · rintro ⟨admitted⟩
    simp [parseForeignLifetime, admitted, pure, Except.pure]

private theorem parseForeignLifetimeList_sound {α : Type}
    {entry : List TokenTree → α → List TokenTree → Prop} {stops : List Char} {separator : Char}
    {eofByte : Nat} {endName : String} {parse : List TokenTree → Except Diagnostic (α × List TokenTree)}
    (entrySound : ∀ {input value suffix}, parse input = .ok (value, suffix) → entry input value suffix)
    {fuel : Nat} {trees rest : List TokenTree} {values : List (ForeignLifetimeEntry α)}
    (h : parseForeignLifetimeList eofByte stops separator endName parse fuel trees = .ok (values, rest)) :
    ForeignLifetimeList entry stops separator fuel trees values rest := by
  induction fuel generalizing trees rest values with
  | zero => contradiction
  | succ fuel ih =>
    rw [parseForeignLifetimeList] at h
    cases atStop : foreignLifetimeStops stops trees
    · simp only [atStop, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      cases parsed : parse trees with
      | error => simp [parsed] at h
      | ok result =>
        obtain ⟨value, suffix⟩ := result
        simp only [parsed] at h
        cases punct : takeLifetimePunct separator suffix with
        | none =>
          simp only [punct] at h
          split at h
          · rename_i terminal
            cases h
            exact .last atStop (entrySound parsed) terminal (takeLifetimePunct_none.mp punct)
          · contradiction
        | some result =>
          obtain ⟨span, afterSeparator⟩ := result
          simp only [punct] at h
          obtain ⟨spacing, rfl⟩ := takeLifetimePunct_iff.mp punct
          cases parsedTail : parseForeignLifetimeList eofByte stops separator endName parse fuel afterSeparator with
          | error => simp [parsedTail] at h
          | ok result =>
            obtain ⟨entries, tail⟩ := result
            simp only [parsedTail, pure, Except.pure] at h
            cases h
            exact .separated atStop (entrySound parsed) (ih parsedTail)
    · simp only [atStop, ↓reduceIte, pure, Except.pure] at h
      cases h
      exact .stop atStop

private theorem parseForeignLifetimeList_complete {α : Type}
    {entry : List TokenTree → α → List TokenTree → Prop} {stops : List Char} {separator : Char}
    {eofByte : Nat} {endName : String} {parse : List TokenTree → Except Diagnostic (α × List TokenTree)}
    (entryComplete : ∀ {input value suffix}, entry input value suffix → parse input = .ok (value, suffix))
    {fuel : Nat} {trees rest : List TokenTree} {values : List (ForeignLifetimeEntry α)}
    (h : ForeignLifetimeList entry stops separator fuel trees values rest) :
    parseForeignLifetimeList eofByte stops separator endName parse fuel trees = .ok (values, rest) := by
  induction h with
  | stop atStop => simp [parseForeignLifetimeList, atStop, pure, Except.pure]
  | last more head atStop noSeparator =>
    simp [parseForeignLifetimeList, more, entryComplete head, atStop, takeLifetimePunct_none.mpr noSeparator,
      bind, Except.bind, pure, Except.pure]
  | separated more head _ ih =>
    simp [parseForeignLifetimeList, more, entryComplete head, takeLifetimePunct, ih,
      bind, Except.bind, pure, Except.pure]

private theorem parseForeignLifetimeBounds_iff {eofByte : Nat} {stops : List Char}
    {trees rest : List TokenTree} {bounds : ForeignLifetimeBounds} :
    parseForeignLifetimeBounds eofByte stops trees = .ok (bounds, rest) ↔
      ForeignLifetimeBoundsPrefix stops trees bounds rest := by
  constructor
  · intro h
    unfold parseForeignLifetimeBounds at h
    split at h
    · rename_i colon spacing input
      simp only [bind, Except.bind] at h
      cases parsed : parseForeignLifetimeList eofByte stops '+' "+ or end of lifetime bounds"
          (parseForeignLifetime false eofByte) (input.length + 1) input with
      | error => simp [parsed] at h
      | ok result =>
        obtain ⟨entries, suffix⟩ := result
        simp only [parsed, pure, Except.pure] at h
        cases h
        exact .bounds (parseForeignLifetimeList_sound parseForeignLifetime_iff.mp parsed)
    · contradiction
  · rintro ⟨list⟩
    have parsed := parseForeignLifetimeList_complete (eofByte := eofByte)
      (fun h => (parseForeignLifetime_iff (eofByte := eofByte)).mpr h) list
      (endName := "+ or end of lifetime bounds")
    simp [parseForeignLifetimeBounds, parsed,
      bind, Except.bind, pure, Except.pure]

private theorem parseForeignLifetimeParam_iff {eofByte : Nat} {trees rest : List TokenTree}
    {value : ForeignLifetimeParam} :
    parseForeignLifetimeParam eofByte trees = .ok (value, rest) ↔
      ForeignLifetimeParamPrefix (fun eof trees attrs suffix =>
        ItemSequence.parseOuterAttrs eof trees = .ok (attrs, suffix)) eofByte trees value rest := by
  constructor
  · intro h
    unfold parseForeignLifetimeParam at h
    cases decorated : ItemSequence.parseOuterAttrs eofByte trees with
    | error => simp [decorated, bind, Except.bind] at h
    | ok result =>
      obtain ⟨attrs, input⟩ := result
      simp only [decorated, bind, Except.bind] at h
      cases named : parseForeignLifetime true eofByte input with
      | error => simp [named] at h
      | ok result =>
        obtain ⟨name, afterName⟩ := result
        simp only [named] at h
        cases colon : foreignLifetimeStops [':'] afterName
        · simp only [colon, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h
          cases h
          exact .unbounded decorated (parseForeignLifetime_iff.mp named) colon
        · simp only [colon, ↓reduceIte] at h
          cases bounded : parseForeignLifetimeBounds eofByte [',', '>'] afterName with
          | error => simp [bounded] at h
          | ok result =>
            obtain ⟨bounds, suffix⟩ := result
            simp only [bounded, pure, Except.pure] at h
            cases h
            exact .bounded decorated (parseForeignLifetime_iff.mp named) (parseForeignLifetimeBounds_iff.mp bounded)
  · intro h
    cases h with
    | unbounded decorated named colon =>
      simp [parseForeignLifetimeParam, decorated, parseForeignLifetime_iff.mpr named, colon,
        bind, Except.bind, pure, Except.pure]
    | bounded decorated named bounded =>
      rename_i input afterName attrs name bounds
      have colon : foreignLifetimeStops [':'] afterName = true := by
        cases bounded
        simp [foreignLifetimeStops]
      simp [parseForeignLifetimeParam, decorated, parseForeignLifetime_iff.mpr named, colon,
        parseForeignLifetimeBounds_iff.mpr bounded, bind, Except.bind, pure, Except.pure]

theorem parseForeignLifetimeParamsPrefix_iff {eofByte : Nat} {trees rest : List TokenTree}
    {params : Option ForeignLifetimeParams} :
    parseForeignLifetimeParamsPrefix eofByte trees = .ok (params, rest) ↔
      ForeignLifetimeParamsPrefix (fun eof trees attrs suffix =>
        ItemSequence.parseOuterAttrs eof trees = .ok (attrs, suffix)) eofByte trees params rest := by
  constructor
  · intro h
    unfold parseForeignLifetimeParamsPrefix at h
    split at h
    · rename_i openAngle openSpacing input
      simp only [bind, Except.bind] at h
      cases parsed : parseForeignLifetimeList eofByte ['>'] ',' ", or >"
          (parseForeignLifetimeParam eofByte) (input.length + 1) input with
      | error => simp [parsed] at h
      | ok result =>
        obtain ⟨entries, suffix⟩ := result
        simp only [parsed] at h
        split at h
        · cases h
          exact .written (parseForeignLifetimeList_sound parseForeignLifetimeParam_iff.mp parsed)
        · contradiction
    · rename_i omitted
      cases h
      apply ForeignLifetimeParamsPrefix.omitted
      cases trees with
      | nil => rfl
      | cons first rest =>
        cases first with
        | group => rfl
        | leaf span leaf =>
          cases leaf <;> try rfl
          case punct ch spacing =>
            by_cases eq : ch = '<'
            · subst ch
              exact False.elim (omitted span spacing rest rfl)
            · simp [foreignLifetimeStops, eq]
  · intro h
    cases h with
    | omitted noAngle =>
      unfold parseForeignLifetimeParamsPrefix
      split
      · simp [foreignLifetimeStops] at noAngle
      · rfl
    | written list =>
      have parsed := parseForeignLifetimeList_complete (eofByte := eofByte)
        (fun h => (parseForeignLifetimeParam_iff (eofByte := eofByte)).mpr h) list
        (endName := ", or >")
      simp [parseForeignLifetimeParamsPrefix, parsed,
        bind, Except.bind, pure, Except.pure]

private theorem parseForeignLifetimePredicate_iff {eofByte : Nat} {trees rest : List TokenTree}
    {predicate : ForeignLifetimePredicate} :
    parseForeignLifetimePredicate eofByte trees = .ok (predicate, rest) ↔
      ForeignLifetimePredicatePrefix trees predicate rest := by
  constructor
  · intro h
    unfold parseForeignLifetimePredicate at h
    cases named : parseForeignLifetime false eofByte trees with
    | error => simp [named, bind, Except.bind] at h
    | ok result =>
      obtain ⟨name, afterName⟩ := result
      simp only [named, bind, Except.bind] at h
      cases bounded : parseForeignLifetimeBounds eofByte [',', ';'] afterName with
      | error => simp [bounded] at h
      | ok result =>
        obtain ⟨bounds, suffix⟩ := result
        simp only [bounded, pure, Except.pure] at h
        cases h
        exact .predicate (parseForeignLifetime_iff.mp named) (parseForeignLifetimeBounds_iff.mp bounded)
  · rintro ⟨named, bounded⟩
    simp [parseForeignLifetimePredicate, parseForeignLifetime_iff.mpr named, parseForeignLifetimeBounds_iff.mpr bounded,
      bind, Except.bind, pure, Except.pure]

private theorem foreignLifetimeList_stop {α : Type}
    {entry : List TokenTree → α → List TokenTree → Prop} {stops : List Char} {separator : Char}
    {fuel : Nat} {trees rest : List TokenTree} {values : List (ForeignLifetimeEntry α)}
    (h : ForeignLifetimeList entry stops separator fuel trees values rest) :
    foreignLifetimeStops stops rest = true := by
  induction h with
  | stop atStop => exact atStop
  | last _ _ atStop _ => exact atStop
  | separated _ _ _ ih => exact ih

theorem parseForeignLifetimeWherePrefix_iff {eofByte : Nat} {trees rest : List TokenTree}
    {predicates : Option ForeignLifetimeWhere} :
    parseForeignLifetimeWherePrefix eofByte trees = .ok (predicates, rest) ↔
      ForeignLifetimeWherePrefix trees predicates rest := by
  constructor
  · intro h
    unfold parseForeignLifetimeWherePrefix at h
    split at h
    · rename_i whereSpan input
      simp only [bind, Except.bind] at h
      cases parsed : parseForeignLifetimeList eofByte [';'] ',' ", or ;"
          (parseForeignLifetimePredicate eofByte) (input.length + 1) input with
      | error => simp [parsed] at h
      | ok result =>
        obtain ⟨entries, suffix⟩ := result
        simp only [parsed, pure, Except.pure] at h
        cases h
        have list := parseForeignLifetimeList_sound parseForeignLifetimePredicate_iff.mp parsed
        have terminal := foreignLifetimeList_stop list
        unfold foreignLifetimeStops at terminal
        split at terminal
        · rename_i semi ch spacing rest
          have eq : ch = ';' := by simpa using terminal
          subst ch
          exact .written list
        · contradiction
    · rename_i omitted
      cases h
      exact .omitted (by intro span rest eq; exact omitted span rest eq)
  · intro h
    cases h with
    | omitted noWhere =>
      unfold parseForeignLifetimeWherePrefix
      split
      · exact False.elim (noWhere _ _ rfl)
      · rfl
    | written list =>
      have parsed := parseForeignLifetimeList_complete (eofByte := eofByte)
        (fun h => (parseForeignLifetimePredicate_iff (eofByte := eofByte)).mpr h) list
        (endName := ", or ;")
      simp [parseForeignLifetimeWherePrefix, parsed,
        bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Languages.Rust.Grammar
