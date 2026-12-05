-- Generated from ACL2 8.7's export of tests/logic/acl2/stobj-mv-samples.lsp.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.StobjFlow.Mv.Upstream.Source

open Translated

def toyScalarFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def toyScalarStobjsIn : List (Option Name) := [some ⟨"ACL2", "SIL-TOY"⟩]
def toyScalarStobjOut : Option Name := none
def toyScalarGuard : Raw := .call ⟨"ACL2", "SIL-TOYP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "SIL-TOY"⟩])

def updateToyScalarFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"ACL2", "SIL-TOY"⟩]
def updateToyScalarStobjsIn : List (Option Name) := [none, some ⟨"ACL2", "SIL-TOY"⟩]
def updateToyScalarStobjOut : Option Name := some ⟨"ACL2", "SIL-TOY"⟩
def updateToyScalarGuard : Raw := .ite
    (.call ⟨"COMMON-LISP", "INTEGERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "V"⟩]))
    (.call ⟨"ACL2", "SIL-TOYP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "SIL-TOY"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))

def silToypFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def silToypStobjsIn : List (Option Name) := [some ⟨"ACL2", "SIL-TOY"⟩]
def silToypStobjOut : Option Name := none
def silToypGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

def peekBumpBody : Raw := .lambda [⟨"ACL2", "V"⟩, ⟨"ACL2", "SIL-TOY"⟩]
    (.lambda [⟨"ACL2", "SIL-TOY"⟩, ⟨"ACL2", "V"⟩]
      (.call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "V"⟩,
          .call ⟨"COMMON-LISP", "CONS"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "SIL-TOY"⟩,
              .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]))
      (RawArgs.ofList [
        .call ⟨"ACL2", "UPDATE-TOY-SCALAR"⟩
          (RawArgs.ofList [
            .call ⟨"ACL2", "BINARY-+"⟩
              (RawArgs.ofList [
                .quote (.integer (1)),
                .var ⟨"ACL2", "V"⟩]),
            .var ⟨"ACL2", "SIL-TOY"⟩]),
        .var ⟨"ACL2", "V"⟩]))
    (RawArgs.ofList [
      .call ⟨"ACL2", "TOY-SCALAR"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "SIL-TOY"⟩]),
      .var ⟨"ACL2", "SIL-TOY"⟩])
def peekBumpCompliant : Bool := true
def peekBumpFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def peekBumpStobjsIn : List (Option Name) := [some ⟨"ACL2", "SIL-TOY"⟩]
def peekBumpStobjsOut : List (Option Name) := [none, some ⟨"ACL2", "SIL-TOY"⟩]
def peekBumpGuard : Raw := .call ⟨"ACL2", "SIL-TOYP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "SIL-TOY"⟩])

def resetBody : Raw := .ite
    (.call ⟨"COMMON-LISP", "EQUAL"⟩
      (RawArgs.ofList [
        .call ⟨"ACL2", "TOY-SCALAR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "SIL-TOY"⟩]),
        .quote (.integer (0))]))
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
        .call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "SIL-TOY"⟩,
            .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]))
    (.lambda [⟨"ACL2", "SIL-TOY"⟩]
      (.call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .quote (.symbol ⟨"COMMON-LISP", "T"⟩),
          .call ⟨"COMMON-LISP", "CONS"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "SIL-TOY"⟩,
              .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]))
      (RawArgs.ofList [
        .call ⟨"ACL2", "UPDATE-TOY-SCALAR"⟩
          (RawArgs.ofList [
            .quote (.integer (0)),
            .var ⟨"ACL2", "SIL-TOY"⟩])]))
def resetCompliant : Bool := true
def resetFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def resetStobjsIn : List (Option Name) := [some ⟨"ACL2", "SIL-TOY"⟩]
def resetStobjsOut : List (Option Name) := [none, some ⟨"ACL2", "SIL-TOY"⟩]
def resetGuard : Raw := .call ⟨"ACL2", "SIL-TOYP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "SIL-TOY"⟩])

/-- ACL2 rejected this event, so it has no ACL2 translation. The generator translates
its MV forms to ACL2's CONS lists; every other form is already translated syntax. -/
def twiceFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def twiceBody : Raw := .call ⟨"COMMON-LISP", "CONS"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "SIL-TOY"⟩,
      .call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "SIL-TOY"⟩,
          .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])
def twiceAdmitted : Bool := false

/-- ACL2 rejected this event, so it has no ACL2 translation. The generator translates
its MV forms to ACL2's CONS lists; every other form is already translated syntax. -/
def mixedFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def mixedBody : Raw := .ite
    (.call ⟨"COMMON-LISP", "EQUAL"⟩
      (RawArgs.ofList [
        .call ⟨"ACL2", "TOY-SCALAR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "SIL-TOY"⟩]),
        .quote (.integer (0))]))
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .quote (.integer (0)),
        .call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "SIL-TOY"⟩,
            .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]))
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "SIL-TOY"⟩,
        .call ⟨"COMMON-LISP", "CONS"⟩
          (RawArgs.ofList [
            .quote (.integer (0)),
            .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])]))
def mixedAdmitted : Bool := false

/-- ACL2 rejected this event, so it has no ACL2 translation. The generator translates
its MV forms to ACL2's CONS lists; every other form is already translated syntax. -/
def listedFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def listedBody : Raw := .call ⟨"COMMON-LISP", "CONS"⟩
    (RawArgs.ofList [
      .call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "SIL-TOY"⟩,
          .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)]),
      .call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "SIL-TOY"⟩,
          .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])
def listedAdmitted : Bool := false

def binaryAddGuardFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def binaryAddGuard : Raw := .ite
    (.call ⟨"ACL2", "ACL2-NUMBERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"ACL2", "ACL2-NUMBERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "Y"⟩]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))

def integerpGuardFormals : List Name := [⟨"ACL2", "X"⟩]
def integerpGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

def consGuardFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def consGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

def equalGuardFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def equalGuard : Raw := .quote (.symbol ⟨"COMMON-LISP", "T"⟩)

end Silmaril.Logic.ACL2.Translated.StobjFlow.Mv.Upstream.Source
