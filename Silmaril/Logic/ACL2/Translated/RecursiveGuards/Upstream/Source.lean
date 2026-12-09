-- Generated from ACL2 8.7's export of tests/logic/acl2/recursion-guard-samples.lsp.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.RecursiveGuards.Upstream.Source

open Translated

def copyFormals : List Name := [⟨"ACL2", "X"⟩]
def copyMeasure : Raw := .call ⟨"ACL2", "ACL2-COUNT"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
def copyGuard : Raw := .call ⟨"ACL2", "TRUE-LISTP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
def copyBody : Raw := .ite
    (.call ⟨"COMMON-LISP", "ENDP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "CAR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]),
        .call ⟨"ACL2", "SIL-COPY"⟩
          (RawArgs.ofList [
            .call ⟨"COMMON-LISP", "CDR"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "X"⟩])])]))
def copyCompliant : Bool := true
/-- ACL2's guard conjecture after :limited simplification: each clause is a disjunction. -/
def copyObligations : List (List Raw) := [[.call ⟨"COMMON-LISP", "NOT"⟩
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

def weakFormals : List Name := [⟨"ACL2", "X"⟩]
def weakMeasure : Raw := .call ⟨"ACL2", "ACL2-COUNT"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
def weakGuard : Raw := .call ⟨"COMMON-LISP", "LISTP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])
def weakBody : Raw := .ite
    (.call ⟨"COMMON-LISP", "ENDP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "CAR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]),
        .call ⟨"ACL2", "SIL-COPY-WEAK"⟩
          (RawArgs.ofList [
            .call ⟨"COMMON-LISP", "CDR"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "X"⟩])])]))
def weakCompliant : Bool := false
/-- ACL2's guard conjecture after :limited simplification: each clause is a disjunction. -/
def weakObligations : List (List Raw) := [[.call ⟨"COMMON-LISP", "NOT"⟩
    (RawArgs.ofList [
      .call ⟨"COMMON-LISP", "LISTP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])]), .call ⟨"COMMON-LISP", "ENDP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩]), .call ⟨"COMMON-LISP", "LISTP"⟩
    (RawArgs.ofList [
      .call ⟨"COMMON-LISP", "CDR"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])]]

/-- ACL2 ran (verify-guards sil-copy-weak); afterwards SIL-COPY-WEAK is still :ideal. -/
def weakVerifiedAfterAttempt : Bool := false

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

end Silmaril.Logic.ACL2.Translated.RecursiveGuards.Upstream.Source
