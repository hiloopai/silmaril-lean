-- Generated from ACL2 8.7's mbe export for tests/logic/acl2/mbe-samples.lsp.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.Mbe.Upstream.Source

open Translated

def mbeCarFormals : List Name := [⟨"ACL2", "X"⟩]
def mbeCarGuard : Raw := .ite
    (.call ⟨"COMMON-LISP", "CONSP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "T"⟩))
    (.call ⟨"COMMON-LISP", "EQUAL"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)]))
def mbeCarBody : Raw := .call ⟨"ACL2", "RETURN-LAST"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"ACL2", "MBE1-RAW"⟩),
      .call ⟨"COMMON-LISP", "CAR"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩]),
      .ite
        (.call ⟨"COMMON-LISP", "CONSP"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]))
        (.call ⟨"COMMON-LISP", "CAR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]))
        (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))])
/-- ACL2's `remove-guard-holders` of the body: the `:logic` code. -/
def mbeCarLogic : Raw := .ite
    (.call ⟨"COMMON-LISP", "CONSP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"COMMON-LISP", "CAR"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
/-- ACL2 records verified guards (`:COMMON-LISP-COMPLIANT`). -/
def mbeCarCompliant : Bool := true
/-- ACL2's guard-conjecture clauses after `:limited` simplification. -/
def mbeCarClauses : List (List Raw) := [[(.call ⟨"COMMON-LISP", "NOT"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "EQUAL"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩,
            .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])), (.call ⟨"COMMON-LISP", "EQUAL"⟩
      (RawArgs.ofList [
        .ite
          (.call ⟨"COMMON-LISP", "CONSP"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "X"⟩]))
          (.call ⟨"COMMON-LISP", "CAR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "X"⟩]))
          (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)),
        .call ⟨"COMMON-LISP", "CAR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩])]))]]

def mbeFixFormals : List Name := [⟨"ACL2", "X"⟩]
def mbeFixGuard : Raw := .call ⟨"COMMON-LISP", "INTEGERP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
def mbeFixBody : Raw := .call ⟨"ACL2", "RETURN-LAST"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"ACL2", "MBE1-RAW"⟩),
      .var ⟨"ACL2", "X"⟩,
      .call ⟨"ACL2", "IFIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])
/-- ACL2's `remove-guard-holders` of the body: the `:logic` code. -/
def mbeFixLogic : Raw := .call ⟨"ACL2", "IFIX"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
/-- ACL2 records verified guards (`:COMMON-LISP-COMPLIANT`). -/
def mbeFixCompliant : Bool := true
/-- ACL2's guard-conjecture clauses after `:limited` simplification. -/
def mbeFixClauses : List (List Raw) := [[(.call ⟨"COMMON-LISP", "NOT"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "INTEGERP"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩])])), (.call ⟨"COMMON-LISP", "EQUAL"⟩
      (RawArgs.ofList [
        .call ⟨"ACL2", "IFIX"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]),
        .var ⟨"ACL2", "X"⟩]))]]

def mbeLogicFormals : List Name := [⟨"ACL2", "X"⟩]
def mbeLogicGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)
def mbeLogicBody : Raw := .call ⟨"ACL2", "RETURN-LAST"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"ACL2", "MBE1-RAW"⟩),
      .ite
        (.call ⟨"COMMON-LISP", "CONSP"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]))
        (.call ⟨"COMMON-LISP", "CAR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]))
        (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)),
      .call ⟨"COMMON-LISP", "CAR"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])
/-- ACL2's `remove-guard-holders` of the body: the `:logic` code. -/
def mbeLogicLogic : Raw := .call ⟨"COMMON-LISP", "CAR"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
/-- ACL2 records verified guards (`:COMMON-LISP-COMPLIANT`). -/
def mbeLogicCompliant : Bool := true
/-- ACL2's guard-conjecture clauses after `:limited` simplification. -/
def mbeLogicClauses : List (List Raw) := [[(.call ⟨"COMMON-LISP", "EQUAL"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "CAR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]),
        .ite
          (.call ⟨"COMMON-LISP", "CONSP"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "X"⟩]))
          (.call ⟨"COMMON-LISP", "CAR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "X"⟩]))
          (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))]))]]

def mbeBadFormals : List Name := [⟨"ACL2", "X"⟩]
def mbeBadGuard : Raw := .call ⟨"ACL2", "ACL2-NUMBERP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
def mbeBadBody : Raw := .call ⟨"ACL2", "RETURN-LAST"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"ACL2", "MBE1-RAW"⟩),
      .call ⟨"ACL2", "BINARY-+"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩,
          .quote (.integer (2))]),
      .call ⟨"ACL2", "BINARY-+"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩,
          .quote (.integer (1))])])
/-- ACL2's `remove-guard-holders` of the body: the `:logic` code. -/
def mbeBadLogic : Raw := .call ⟨"ACL2", "BINARY-+"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩,
      .quote (.integer (1))])
/-- ACL2 records verified guards (`:COMMON-LISP-COMPLIANT`). -/
def mbeBadCompliant : Bool := false
/-- ACL2's guard-conjecture clauses after `:limited` simplification. -/
def mbeBadClauses : List (List Raw) := [[(.call ⟨"COMMON-LISP", "NOT"⟩
      (RawArgs.ofList [
        .call ⟨"ACL2", "ACL2-NUMBERP"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩])])), (.call ⟨"COMMON-LISP", "EQUAL"⟩
      (RawArgs.ofList [
        .call ⟨"ACL2", "BINARY-+"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩,
            .quote (.integer (1))]),
        .call ⟨"ACL2", "BINARY-+"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩,
            .quote (.integer (2))])]))]]

def returnLastGuardFormals : List Name := [⟨"ACL2", "FN"⟩, ⟨"ACL2", "EAGER-ARG"⟩, ⟨"ACL2", "LAST-ARG"⟩]
def returnLastGuard : Raw := .ite
    (.call ⟨"COMMON-LISP", "EQUAL"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "FN"⟩,
        .quote (.symbol ⟨"ACL2", "MBE1-RAW"⟩)]))
    (.call ⟨"COMMON-LISP", "EQUAL"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "LAST-ARG"⟩,
        .var ⟨"ACL2", "EAGER-ARG"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "T"⟩))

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

def conspGuardFormals : List Name := [⟨"ACL2", "X"⟩]
def conspGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

def equalGuardFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def equalGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

def integerpGuardFormals : List Name := [⟨"ACL2", "X"⟩]
def integerpGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

def ifixGuardFormals : List Name := [⟨"ACL2", "X"⟩]
def ifixGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

def numberpGuardFormals : List Name := [⟨"ACL2", "X"⟩]
def numberpGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

def binaryAddGuardFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def binaryAddGuard : Raw := .ite
    (.call ⟨"ACL2", "ACL2-NUMBERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"ACL2", "ACL2-NUMBERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "Y"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))

def notGuardFormals : List Name := [⟨"ACL2", "P"⟩]
def notGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

def returnLastDefinitionFormals : List Name := [⟨"ACL2", "FN"⟩, ⟨"ACL2", "EAGER-ARG"⟩, ⟨"ACL2", "LAST-ARG"⟩]
def returnLastDefinition : Raw := .var ⟨"ACL2", "LAST-ARG"⟩

def ifixDefinitionFormals : List Name := [⟨"ACL2", "X"⟩]
def ifixDefinition : Raw := .ite
    (.call ⟨"COMMON-LISP", "INTEGERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.var ⟨"ACL2", "X"⟩)
    (.quote (.integer (0)))

end Silmaril.Logic.ACL2.Translated.Mbe.Upstream.Source
