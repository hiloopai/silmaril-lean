-- Generated from ACL2 8.7's export of tests/logic/acl2/stobj-flow-samples.lsp.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.StobjFlow.Upstream.Source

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

def bumpBody : Raw := .call ⟨"ACL2", "UPDATE-TOY-SCALAR"⟩
    (RawArgs.ofList [
      .call ⟨"ACL2", "BINARY-+"⟩
        (RawArgs.ofList [
          .quote (.integer (1)),
          .call ⟨"ACL2", "TOY-SCALAR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "SIL-TOY"⟩])]),
      .var ⟨"ACL2", "SIL-TOY"⟩])
def bumpCompliant : Bool := true
def bumpFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def bumpStobjsIn : List (Option Name) := [some ⟨"ACL2", "SIL-TOY"⟩]
def bumpStobjOut : Option Name := some ⟨"ACL2", "SIL-TOY"⟩
def bumpGuard : Raw := .call ⟨"ACL2", "SIL-TOYP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "SIL-TOY"⟩])

def rebindBody : Raw := .lambda [⟨"ACL2", "SIL-TOY"⟩]
    (.call ⟨"ACL2", "UPDATE-TOY-SCALAR"⟩
      (RawArgs.ofList [
        .quote (.integer (2)),
        .var ⟨"ACL2", "SIL-TOY"⟩]))
    (RawArgs.ofList [
      .call ⟨"ACL2", "UPDATE-TOY-SCALAR"⟩
        (RawArgs.ofList [
          .quote (.integer (1)),
          .var ⟨"ACL2", "SIL-TOY"⟩])])
def rebindCompliant : Bool := true
def rebindFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def rebindStobjsIn : List (Option Name) := [some ⟨"ACL2", "SIL-TOY"⟩]
def rebindStobjOut : Option Name := some ⟨"ACL2", "SIL-TOY"⟩
def rebindGuard : Raw := .call ⟨"ACL2", "SIL-TOYP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "SIL-TOY"⟩])

def offGuardBody : Raw := .call ⟨"ACL2", "UPDATE-TOY-SCALAR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"ACL2", "SIL-TOY"⟩])
def offGuardCompliant : Bool := false
def offGuardFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def offGuardStobjsIn : List (Option Name) := [some ⟨"ACL2", "SIL-TOY"⟩]
def offGuardStobjOut : Option Name := some ⟨"ACL2", "SIL-TOY"⟩
def offGuardGuard : Raw := .call ⟨"ACL2", "SIL-TOYP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "SIL-TOY"⟩])

/-- ACL2 rejected this event, so it has no ACL2 translation. The generator translates
its one-binding LET to a lambda; every other form is already translated syntax. -/
def loseFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def loseBody : Raw := .call ⟨"ACL2", "TOY-SCALAR"⟩
    (RawArgs.ofList [
      .call ⟨"ACL2", "UPDATE-TOY-SCALAR"⟩
        (RawArgs.ofList [
          .quote (.integer (1)),
          .var ⟨"ACL2", "SIL-TOY"⟩])])
def loseAdmitted : Bool := false

/-- ACL2 rejected this event, so it has no ACL2 translation. The generator translates
its one-binding LET to a lambda; every other form is already translated syntax. -/
def fakeFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def fakeBody : Raw := .lambda [⟨"ACL2", "SIL-TOY"⟩]
    (.call ⟨"ACL2", "UPDATE-TOY-SCALAR"⟩
      (RawArgs.ofList [
        .quote (.integer (1)),
        .var ⟨"ACL2", "SIL-TOY"⟩]))
    (RawArgs.ofList [
      .quote (.cons (.integer (1)) (.cons (.cons (.integer (2)) (.cons (.integer (3)) (.cons (.integer (4)) (.symbol ⟨"COMMON-LISP", "NIL"⟩)))) (.symbol ⟨"COMMON-LISP", "NIL"⟩)))])
def fakeAdmitted : Bool := false

/-- ACL2 rejected this event, so it has no ACL2 translation. The generator translates
its one-binding LET to a lambda; every other form is already translated syntax. -/
def wrapFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def wrapBody : Raw := .call ⟨"COMMON-LISP", "CONS"⟩
    (RawArgs.ofList [
      .call ⟨"ACL2", "UPDATE-TOY-SCALAR"⟩
        (RawArgs.ofList [
          .quote (.integer (1)),
          .var ⟨"ACL2", "SIL-TOY"⟩]),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])
def wrapAdmitted : Bool := false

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

end Silmaril.Logic.ACL2.Translated.StobjFlow.Upstream.Source
