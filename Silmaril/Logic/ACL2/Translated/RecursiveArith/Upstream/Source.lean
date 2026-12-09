-- Generated from ACL2 8.7's export of tests/logic/acl2/recursion-count-samples.lsp.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.RecursiveArith.Upstream.Source

open Translated

def countFormals : List Name := [⟨"ACL2", "X"⟩]
def countMeasure : Raw := .call ⟨"ACL2", "ACL2-COUNT"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
def countGuard : Raw := .call ⟨"ACL2", "TRUE-LISTP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
def countBody : Raw := .ite
    (.call ⟨"COMMON-LISP", "ENDP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.quote (.integer (0)))
    (.call ⟨"ACL2", "BINARY-+"⟩
      (RawArgs.ofList [
        .quote (.integer (1)),
        .call ⟨"ACL2", "SIL-COUNT"⟩
          (RawArgs.ofList [
            .call ⟨"COMMON-LISP", "CDR"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "X"⟩])])]))
def countCompliant : Bool := true
/-- ACL2's guard conjecture after :limited simplification: each clause is a disjunction. -/
def countObligations : List (List Raw) := [[.call ⟨"COMMON-LISP", "NOT"⟩
    (RawArgs.ofList [
      .call ⟨"ACL2", "TRUE-LISTP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])]), .call ⟨"COMMON-LISP", "CONSP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩]), .call ⟨"COMMON-LISP", "EQ"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩,
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])],
    [.call ⟨"COMMON-LISP", "NOT"⟩
    (RawArgs.ofList [
      .call ⟨"ACL2", "TRUE-LISTP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])]), .call ⟨"COMMON-LISP", "ENDP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩]), .call ⟨"COMMON-LISP", "CONSP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩]), .call ⟨"COMMON-LISP", "EQUAL"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩,
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])],
    [.call ⟨"COMMON-LISP", "NOT"⟩
    (RawArgs.ofList [
      .call ⟨"ACL2", "TRUE-LISTP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])]), .call ⟨"COMMON-LISP", "ENDP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩]), .call ⟨"ACL2", "TRUE-LISTP"⟩
    (RawArgs.ofList [
      .call ⟨"COMMON-LISP", "CDR"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])],
    [.call ⟨"COMMON-LISP", "NOT"⟩
    (RawArgs.ofList [
      .call ⟨"ACL2", "TRUE-LISTP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])]), .call ⟨"COMMON-LISP", "ENDP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩]), .call ⟨"ACL2", "ACL2-NUMBERP"⟩
    (RawArgs.ofList [
      .call ⟨"ACL2", "SIL-COUNT"⟩
        (RawArgs.ofList [
          .call ⟨"COMMON-LISP", "CDR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "X"⟩])])])]]

/-- ACL2 rejected this definition, so it has no ACL2 translation. The generator quotes its
integers and writes its binary `+` as BINARY-+; every other form is already translated. -/
def stuckFormals : List Name := [⟨"ACL2", "X"⟩]
def stuckBody : Raw := .ite
    (.call ⟨"COMMON-LISP", "ENDP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.quote (.integer (0)))
    (.call ⟨"ACL2", "BINARY-+"⟩
      (RawArgs.ofList [
        .quote (.integer (1)),
        .call ⟨"ACL2", "SIL-COUNT-STUCK"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩])]))
def stuckAdmitted : Bool := false

/-- ACL2 rejected this definition, so it has no ACL2 translation. The generator quotes its
integers and writes its binary `+` as BINARY-+; every other form is already translated. -/
def nestedFormals : List Name := [⟨"ACL2", "X"⟩]
def nestedBody : Raw := .ite
    (.call ⟨"COMMON-LISP", "ENDP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.quote (.integer (0)))
    (.call ⟨"ACL2", "BINARY-+"⟩
      (RawArgs.ofList [
        .quote (.integer (1)),
        .call ⟨"ACL2", "SIL-COUNT-NESTED"⟩
          (RawArgs.ofList [
            .call ⟨"ACL2", "SIL-COUNT-NESTED"⟩
              (RawArgs.ofList [
                .call ⟨"COMMON-LISP", "CDR"⟩
                  (RawArgs.ofList [
                    .var ⟨"ACL2", "X"⟩])])])]))
def nestedAdmitted : Bool := false

def endpGuardFormals : List Name := [⟨"ACL2", "X"⟩]
def endpGuard : Raw := .ite
    (.call ⟨"COMMON-LISP", "CONSP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"COMMON-LISP", "CONSP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"COMMON-LISP", "EQ"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)]))
def endpBody : Raw := .call ⟨"COMMON-LISP", "ATOM"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])

def cdrGuardFormals : List Name := [⟨"ACL2", "X"⟩]
def cdrGuard : Raw := .ite
    (.call ⟨"COMMON-LISP", "CONSP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "T"⟩))
    (.call ⟨"COMMON-LISP", "EQUAL"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)]))

def trueListpGuardFormals : List Name := [⟨"ACL2", "X"⟩]
def trueListpGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)
def trueListpBody : Raw := .ite
    (.call ⟨"COMMON-LISP", "CONSP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"ACL2", "TRUE-LISTP"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "CDR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩])]))
    (.call ⟨"COMMON-LISP", "EQ"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)]))

def binaryAddGuardFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def binaryAddGuard : Raw := .ite
    (.call ⟨"ACL2", "ACL2-NUMBERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"ACL2", "ACL2-NUMBERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "Y"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))

def numberpGuardFormals : List Name := [⟨"ACL2", "X"⟩]
def numberpGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

end Silmaril.Logic.ACL2.Translated.RecursiveArith.Upstream.Source
