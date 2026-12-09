-- Generated from ACL2 8.7's guards for tests/logic/acl2/guard-samples.lsp.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.Guards.Upstream.Source

open Translated

def addFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def addGuard : Raw := .ite
    (.call ⟨"ACL2", "ACL2-NUMBERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"ACL2", "ACL2-NUMBERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "Y"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
def addBody : Raw := .call ⟨"ACL2", "BINARY-+"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩,
      .var ⟨"ACL2", "Y"⟩])
/-- ACL2 records verified guards (`:COMMON-LISP-COMPLIANT`). -/
def addCompliant : Bool := true
/-- ACL2's guard-conjecture clauses after `:limited` simplification. -/
def addClauses : List (List Raw) := []

def condFormals : List Name := [⟨"ACL2", "X"⟩]
def condGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)
def condBody : Raw := .ite
    (.call ⟨"ACL2", "ACL2-NUMBERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"ACL2", "BINARY-+"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1))]))
    (.quote (.integer (0)))
/-- ACL2 records verified guards (`:COMMON-LISP-COMPLIANT`). -/
def condCompliant : Bool := true
/-- ACL2's guard-conjecture clauses after `:limited` simplification. -/
def condClauses : List (List Raw) := []

def boundFormals : List Name := [⟨"ACL2", "X"⟩]
def boundGuard : Raw := .call ⟨"ACL2", "ACL2-NUMBERP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
def boundBody : Raw := .lambda [⟨"ACL2", "Z"⟩]
    (.call ⟨"ACL2", "BINARY-+"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "Z"⟩,
        .var ⟨"ACL2", "Z"⟩]))
    (RawArgs.ofList [
      .call ⟨"ACL2", "BINARY-+"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩,
          .quote (.integer (1))])])
/-- ACL2 records verified guards (`:COMMON-LISP-COMPLIANT`). -/
def boundCompliant : Bool := true
/-- ACL2's guard-conjecture clauses after `:limited` simplification. -/
def boundClauses : List (List Raw) := [[(.call ⟨"COMMON-LISP", "NOT"⟩
      (RawArgs.ofList [
        .call ⟨"ACL2", "ACL2-NUMBERP"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩])])), (.lambda [⟨"ACL2", "Z"⟩]
      (.call ⟨"ACL2", "ACL2-NUMBERP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "Z"⟩]))
      (RawArgs.ofList [
        .call ⟨"ACL2", "BINARY-+"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩,
            .quote (.integer (1))])]))]]

def listFormals : List Name := [⟨"ACL2", "X"⟩]
def listGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)
def listBody : Raw := .ite
    (.call ⟨"COMMON-LISP", "CONSP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"COMMON-LISP", "CAR"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
/-- ACL2 records verified guards (`:COMMON-LISP-COMPLIANT`). -/
def listCompliant : Bool := true
/-- ACL2's guard-conjecture clauses after `:limited` simplification. -/
def listClauses : List (List Raw) := []

def badFormals : List Name := [⟨"ACL2", "X"⟩]
def badGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)
def badBody : Raw := .call ⟨"ACL2", "BINARY-+"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩,
      .quote (.integer (1))])
/-- ACL2 records verified guards (`:COMMON-LISP-COMPLIANT`). -/
def badCompliant : Bool := false
/-- ACL2's guard-conjecture clauses after `:limited` simplification. -/
def badClauses : List (List Raw) := [[(.call ⟨"ACL2", "ACL2-NUMBERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))]]

def binaryAddGuardFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def binaryAddGuard : Raw := .ite
    (.call ⟨"ACL2", "ACL2-NUMBERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"ACL2", "ACL2-NUMBERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "Y"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))

def consGuardFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def consGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

def equalGuardFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def equalGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

def numberpGuardFormals : List Name := [⟨"ACL2", "X"⟩]
def numberpGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

def conspGuardFormals : List Name := [⟨"ACL2", "X"⟩]
def conspGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

def carGuardFormals : List Name := [⟨"ACL2", "X"⟩]
def carGuard : Raw := .ite
    (.call ⟨"COMMON-LISP", "CONSP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "T"⟩))
    (.call ⟨"COMMON-LISP", "EQUAL"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)]))

def notGuardFormals : List Name := [⟨"ACL2", "P"⟩]
def notGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

end Silmaril.Logic.ACL2.Translated.Guards.Upstream.Source
