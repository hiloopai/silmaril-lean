-- Generated from ACL2 8.7's export of tests/logic/acl2/stobj-mvlet-samples.lsp.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.StobjFlow.MvLet.Upstream.Source

open Translated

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

def peekRestoreBody : Raw := .lambda [⟨"ACL2", "MV"⟩]
    (.lambda [⟨"ACL2", "OLD"⟩, ⟨"ACL2", "SIL-TOY"⟩]
      (.lambda [⟨"ACL2", "SIL-TOY"⟩]
        (.var ⟨"ACL2", "SIL-TOY"⟩)
        (RawArgs.ofList [
          .call ⟨"ACL2", "UPDATE-TOY-SCALAR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "OLD"⟩,
              .var ⟨"ACL2", "SIL-TOY"⟩])]))
      (RawArgs.ofList [
        .call ⟨"ACL2", "MV-NTH"⟩
          (RawArgs.ofList [
            .quote (.integer (0)),
            .var ⟨"ACL2", "MV"⟩]),
        .call ⟨"ACL2", "MV-NTH"⟩
          (RawArgs.ofList [
            .quote (.integer (1)),
            .var ⟨"ACL2", "MV"⟩])]))
    (RawArgs.ofList [
      .call ⟨"ACL2", "SIL-TOY-PEEK-BUMP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "SIL-TOY"⟩])])
def peekRestoreCompliant : Bool := true
def peekRestoreFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def peekRestoreStobjsIn : List (Option Name) := [some ⟨"ACL2", "SIL-TOY"⟩]
def peekRestoreStobjsOut : List (Option Name) := [some ⟨"ACL2", "SIL-TOY"⟩]
def peekRestoreGuard : Raw := .call ⟨"ACL2", "SIL-TOYP"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "SIL-TOY"⟩])

/-- ACL2 rejected this event, so it has no ACL2 translation. The generator translates its
closed LET or MV-LET as ACL2 translated the admitted caller; every other form is already
translated syntax. -/
def keepFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def keepBody : Raw := .lambda [⟨"ACL2", "MV"⟩]
    (.lambda [⟨"ACL2", "OLD"⟩, ⟨"ACL2", "NEW"⟩]
      (.call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "OLD"⟩,
          .var ⟨"ACL2", "NEW"⟩]))
      (RawArgs.ofList [
        .call ⟨"ACL2", "MV-NTH"⟩
          (RawArgs.ofList [
            .quote (.integer (0)),
            .var ⟨"ACL2", "MV"⟩]),
        .call ⟨"ACL2", "MV-NTH"⟩
          (RawArgs.ofList [
            .quote (.integer (1)),
            .var ⟨"ACL2", "MV"⟩])]))
    (RawArgs.ofList [
      .call ⟨"ACL2", "SIL-TOY-PEEK-BUMP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "SIL-TOY"⟩])])
def keepAdmitted : Bool := false

/-- ACL2 rejected this event, so it has no ACL2 translation. The generator translates its
closed LET or MV-LET as ACL2 translated the admitted caller; every other form is already
translated syntax. -/
def dropFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def dropBody : Raw := .lambda [⟨"ACL2", "MV"⟩]
    (.lambda [⟨"ACL2", "OLD"⟩, ⟨"ACL2", "SIL-TOY"⟩]
      (.call ⟨"ACL2", "BINARY-+"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "OLD"⟩,
          .call ⟨"ACL2", "TOY-SCALAR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "SIL-TOY"⟩])]))
      (RawArgs.ofList [
        .call ⟨"ACL2", "MV-NTH"⟩
          (RawArgs.ofList [
            .quote (.integer (0)),
            .var ⟨"ACL2", "MV"⟩]),
        .call ⟨"ACL2", "MV-NTH"⟩
          (RawArgs.ofList [
            .quote (.integer (1)),
            .var ⟨"ACL2", "MV"⟩])]))
    (RawArgs.ofList [
      .call ⟨"ACL2", "SIL-TOY-PEEK-BUMP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "SIL-TOY"⟩])])
def dropAdmitted : Bool := false

/-- ACL2 rejected this event, so it has no ACL2 translation. The generator translates its
closed LET or MV-LET as ACL2 translated the admitted caller; every other form is already
translated syntax. -/
def wholeFormals : List Name := [⟨"ACL2", "SIL-TOY"⟩]
def wholeBody : Raw := .lambda [⟨"ACL2", "BOTH"⟩]
    (.var ⟨"ACL2", "BOTH"⟩)
    (RawArgs.ofList [
      .call ⟨"ACL2", "SIL-TOY-PEEK-BUMP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "SIL-TOY"⟩])])
def wholeAdmitted : Bool := false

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

def mvNthGuardFormals : List Name := [⟨"ACL2", "N"⟩, ⟨"ACL2", "L"⟩]
def mvNthGuard : Raw := .ite
    (.call ⟨"COMMON-LISP", "INTEGERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "N"⟩]))
    (.call ⟨"COMMON-LISP", "NOT"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "<"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "N"⟩,
            .quote (.integer (0))])]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))

end Silmaril.Logic.ACL2.Translated.StobjFlow.MvLet.Upstream.Source
