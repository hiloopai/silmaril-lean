-- Generated from ACL2 8.7's export of tests/logic/acl2/recursion-mutual-samples.lsp.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Source

open Translated

def evensFormals : List Name := [⟨"ACL2", "X"⟩]
def evensMeasure : Raw := .call ⟨"ACL2", "ACL2-COUNT"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
def evensGuard : Raw := .call ⟨"ACL2", "TRUE-LISTP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
def evensBody : Raw := .ite
    (.call ⟨"COMMON-LISP", "ENDP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "CAR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]),
        .call ⟨"ACL2", "SIL-ODDS"⟩
          (RawArgs.ofList [
            .call ⟨"COMMON-LISP", "CDR"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "X"⟩])])]))
def evensCompliant : Bool := true
/-- ACL2's guard conjecture after :limited simplification: each clause is a disjunction. -/
def evensObligations : List (List Raw) := [[.call ⟨"COMMON-LISP", "NOT"⟩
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
          .var ⟨"ACL2", "X"⟩])])]]

def oddsFormals : List Name := [⟨"ACL2", "X"⟩]
def oddsMeasure : Raw := .call ⟨"ACL2", "ACL2-COUNT"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
def oddsGuard : Raw := .call ⟨"ACL2", "TRUE-LISTP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
def oddsBody : Raw := .ite
    (.call ⟨"COMMON-LISP", "ENDP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
    (.call ⟨"ACL2", "SIL-EVENS"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "CDR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩])]))
def oddsCompliant : Bool := true
/-- ACL2's guard conjecture after :limited simplification: each clause is a disjunction. -/
def oddsObligations : List (List Raw) := [[.call ⟨"COMMON-LISP", "NOT"⟩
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
          .var ⟨"ACL2", "X"⟩])])]]

/-- ACL2 rejected this clique, so it has no ACL2 translation. The generator quotes its bare
NIL; every other form is already translated syntax. -/
def evensStuckFormals : List Name := [⟨"ACL2", "X"⟩]
def evensStuckBody : Raw := .ite
    (.call ⟨"COMMON-LISP", "ENDP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "CAR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]),
        .call ⟨"ACL2", "SIL-ODDS-STUCK"⟩
          (RawArgs.ofList [
            .call ⟨"COMMON-LISP", "CDR"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "X"⟩])])]))
def evensStuckAdmitted : Bool := false

/-- ACL2 rejected this clique, so it has no ACL2 translation. The generator quotes its bare
NIL; every other form is already translated syntax. -/
def oddsStuckFormals : List Name := [⟨"ACL2", "X"⟩]
def oddsStuckBody : Raw := .ite
    (.call ⟨"COMMON-LISP", "ENDP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
    (.call ⟨"ACL2", "SIL-EVENS-STUCK"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
def oddsStuckAdmitted : Bool := false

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

def listpGuardFormals : List Name := [⟨"ACL2", "X"⟩]
def listpGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)
def listpBody : Raw := .ite
    (.call ⟨"COMMON-LISP", "CONSP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"COMMON-LISP", "CONSP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"COMMON-LISP", "EQUAL"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)]))

end Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Source
