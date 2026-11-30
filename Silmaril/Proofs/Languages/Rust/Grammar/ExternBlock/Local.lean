module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Local.Defs
import all Silmaril.Languages.Rust.Grammar.ExternBlock
import Silmaril.Languages.Rust.Grammar.ExternBlock.Thms
import all Silmaril.Languages.Rust.Grammar.Parser

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust Silmaril.Languages.Rust.Grammar
open Silmaril.Languages.Rust.Grammar.Parser

private theorem localExternAttrs_sound {eofByte : Nat} {trees input : List TokenTree}
    {attrs : List Attribute} (h : localExternAttrs eofByte trees = .ok (attrs, input)) :
    LocalExternDecoration eofByte trees attrs input := by
  unfold localExternAttrs at h
  split at h
  · exact .decorated h
  · rename_i trees noHash
    cases h
    exact .bare noHash

private theorem localExternAttrs_complete {eofByte : Nat} {trees input : List TokenTree}
    {attrs : List Attribute} (h : LocalExternDecoration eofByte trees attrs input) :
    localExternAttrs eofByte trees = .ok (attrs, input) := by
  cases h with
  | bare noHash =>
    unfold localExternAttrs
    split
    · exact (noHash _ _ _ rfl).elim
    · rfl
  | decorated written => exact written

private theorem localExternStmtPrefix_sound {fuel eofByte : Nat} {trees rest : List TokenTree}
    {stmt : Stmt} (h : localExternStmtPrefix fuel eofByte trees = .ok (some (stmt, rest))) :
    LocalExternStmtPrefix eofByte fuel trees stmt rest := by
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    simp only [localExternStmtPrefix] at h
    cases parsedAttrs : localExternAttrs eofByte trees with
    | error => simp [parsedAttrs] at h
    | ok result =>
      obtain ⟨attrs, input⟩ := result
      simp only [parsedAttrs] at h
      cases parsed : parseExternBlockPrefixWith externMemberParsers eofByte input with
      | error => split at h <;> simp [parsed, bind, Except.bind] at h
      | ok result =>
        obtain ⟨block, suffix⟩ := result
        split at h
        · simp only [parsed, bind, Except.bind, pure, Except.pure] at h
          cases h
          exact .externBlock (localExternAttrs_sound parsedAttrs)
            (parseExternBlockPrefix_sound parsed)
        · simp at h

private theorem localExternStmtPrefix_complete {fuel eofByte : Nat} {trees rest : List TokenTree}
    {stmt : Stmt} (h : LocalExternStmtPrefix eofByte fuel trees stmt rest) :
    localExternStmtPrefix fuel eofByte trees = .ok (some (stmt, rest)) := by
  cases h with
  | externBlock decoration written =>
    have parsed := parseExternBlockPrefix_complete (eofByte := eofByte) written
    unfold parseExternBlockPrefix at parsed
    cases written
    simp [localExternStmtPrefix, localExternAttrs_complete decoration, parsed,
      bind, Except.bind, pure, Except.pure]

public theorem localExternStmtPrefix_iff {fuel eofByte : Nat} {trees rest : List TokenTree}
    {stmt : Stmt} :
    localExternStmtPrefix fuel eofByte trees = .ok (some (stmt, rest)) ↔
      LocalExternStmtPrefix eofByte fuel trees stmt rest :=
  ⟨localExternStmtPrefix_sound, localExternStmtPrefix_complete⟩

private theorem localExternBodyHead {fuel eofByte : Nat} {trees rest : List TokenTree}
    {stmt : Stmt} (h : LocalExternStmtPrefix eofByte fuel trees stmt rest) :
    trees.isEmpty = false ∧ punct ';' ⟨trees, eofByte⟩ = none ∧
      word "let" ⟨trees, eofByte⟩ = none := by
  cases h with
  | externBlock decoration written =>
    cases decoration with
    | bare _ => cases written <;> exact ⟨rfl, rfl, rfl⟩
    | decorated _ => exact ⟨rfl, rfl, rfl⟩

private theorem blockPrefixWithFuel_brace (fuel eofByte : Nat) (openSpan closeSpan : Span)
    (children suffix : List TokenTree) :
    blockPrefixWithFuel (fuel + 1) eofByte (.group .brace openSpan closeSpan children :: suffix) =
      (parseBlockContents fuel ⟨children, closeSpan.startByte⟩).map fun (stmts, tail) =>
        (.mk ⟨openSpan.startByte, closeSpan.endByte⟩ stmts tail, suffix) := by
  rw [blockPrefixWithFuel, parseBlock]
  cases parsed : parseBlockContents fuel ⟨children, closeSpan.startByte⟩ <;>
    simp [bracedBlock, groupTokens, require, parsed, bind, Except.bind, pure, Except.pure, Except.map]

public theorem blockPrefixWithFuel_of_localExtern {fuel eofByte : Nat}
    {openSpan closeSpan : Span} {children rest suffix : List TokenTree} {stmt : Stmt}
    {stmts : List Stmt} {tail : Option Expr}
    (written : LocalExternStmtPrefix closeSpan.startByte (fuel + 1) children stmt rest)
    (continuation :
      blockPrefixWithFuel (fuel + 1) eofByte (.group .brace openSpan closeSpan rest :: suffix) =
        .ok (.mk ⟨openSpan.startByte, closeSpan.endByte⟩ stmts tail, suffix)) :
    blockPrefixWithFuel (fuel + 2) eofByte (.group .brace openSpan closeSpan children :: suffix) =
      .ok (.mk ⟨openSpan.startByte, closeSpan.endByte⟩ (stmt :: stmts) tail, suffix) := by
  rw [blockPrefixWithFuel_brace] at continuation
  have next : parseBlockContents fuel ⟨rest, closeSpan.startByte⟩ = .ok (stmts, tail) := by
    cases parsed : parseBlockContents fuel ⟨rest, closeSpan.startByte⟩ with
    | error => simp [parsed, Except.map] at continuation
    | ok result =>
      obtain ⟨stmtList, value⟩ := result
      simp [parsed, Except.map] at continuation
      rcases continuation with ⟨rfl, rfl⟩
      rfl
  rw [blockPrefixWithFuel_brace, parseBlockContents]
  obtain ⟨nonempty, noSemi, noLet⟩ := localExternBodyHead written
  simp [nonempty, noSemi, noLet, localExternStmtPrefix_complete written, next,
    bind, Except.bind, pure, Except.pure, Except.map]

end Silmaril.Proofs.Languages.Rust.Grammar
