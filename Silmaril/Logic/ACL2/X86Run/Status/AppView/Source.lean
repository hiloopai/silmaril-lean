-- Generated from the pinned APP-VIEW, x86-status and x86-order exports.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.AppView.Source

open Translated

def appViewName : Name := ⟨"X86ISA", "APP-VIEW"⟩
def appViewFormals : List Name := [⟨"X86ISA", "X86"⟩]
def appView : Raw :=
  .call ⟨"X86ISA", "APP-VIEW$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def appViewAName : Name := ⟨"X86ISA", "APP-VIEW$A"⟩
def appViewAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def appViewA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "APP-VIEW"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def xrName : Name := ⟨"X86ISA", "XR"⟩
def xrFormals : List Name := [⟨"RSTOBJ2", "FLD"⟩, ⟨"RSTOBJ2", "INDEX"⟩, ⟨"X86ISA", "X86$A"⟩]
def xr : Raw :=
  .call ⟨"X86ISA", "X86REC-GET"⟩
    (RawArgs.ofList [
      .call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .var ⟨"RSTOBJ2", "FLD"⟩,
          .var ⟨"RSTOBJ2", "INDEX"⟩]),
      .var ⟨"X86ISA", "X86$A"⟩])

def getName : Name := ⟨"X86ISA", "X86REC-GET"⟩
def getFormals : List Name := [⟨"ACL2", "K"⟩, ⟨"ACL2", "R"⟩]
def get : Raw :=
  .call ⟨"X86ISA", "X86REC-GET1"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "K"⟩,
      .call ⟨"COMMON-LISP", "CAR"⟩
        (RawArgs.ofList [
          .call ⟨"X86ISA", "X86REC-TO-MTR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "R"⟩])])])

def get1Name : Name := ⟨"X86ISA", "X86REC-GET1"⟩
def get1Formals : List Name := [⟨"ACL2", "K"⟩, ⟨"ACL2", "R"⟩]
def get1 : Raw :=
  .ite
    (.ite
      (.call ⟨"COMMON-LISP", "ENDP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "R"⟩]))
      (.call ⟨"COMMON-LISP", "ENDP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "R"⟩]))
      (.call ⟨"ACL2", "<<"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "K"⟩,
          .call ⟨"COMMON-LISP", "CAR"⟩
            (RawArgs.ofList [
              .call ⟨"COMMON-LISP", "CAR"⟩
                (RawArgs.ofList [
                  .var ⟨"ACL2", "R"⟩])])])))
    (.call ⟨"X86ISA", "X86-ELEM-DEFAULT-TOP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "K"⟩]))
    (.ite
      (.call ⟨"COMMON-LISP", "EQUAL"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "K"⟩,
          .call ⟨"COMMON-LISP", "CAR"⟩
            (RawArgs.ofList [
              .call ⟨"COMMON-LISP", "CAR"⟩
                (RawArgs.ofList [
                  .var ⟨"ACL2", "R"⟩])])]))
      (.call ⟨"COMMON-LISP", "CDR"⟩
        (RawArgs.ofList [
          .call ⟨"COMMON-LISP", "CAR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "R"⟩])]))
      (.call ⟨"X86ISA", "X86REC-GET1"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "K"⟩,
          .call ⟨"COMMON-LISP", "CDR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "R"⟩])])))

def toMtrName : Name := ⟨"X86ISA", "X86REC-TO-MTR"⟩
def toMtrFormals : List Name := [⟨"ACL2", "X"⟩]
def toMtr : Raw :=
  .ite
    (.call ⟨"X86ISA", "X86REC-P"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.var ⟨"ACL2", "X"⟩)
    (.call ⟨"COMMON-LISP", "CONS"⟩
      (RawArgs.ofList [
        .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
        .var ⟨"ACL2", "X"⟩]))

def recPName : Name := ⟨"X86ISA", "X86REC-P"⟩
def recPFormals : List Name := [⟨"ACL2", "X"⟩]
def recP : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "CONSP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.ite
      (.call ⟨"X86ISA", "X86REC-P1"⟩
        (RawArgs.ofList [
          .call ⟨"COMMON-LISP", "CAR"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "X"⟩])]))
      (.ite
        (.call ⟨"COMMON-LISP", "CAR"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]))
        (.call ⟨"COMMON-LISP", "NOT"⟩
          (RawArgs.ofList [
            .call ⟨"X86ISA", "X86REC-P"⟩
              (RawArgs.ofList [
                .call ⟨"COMMON-LISP", "CDR"⟩
                  (RawArgs.ofList [
                    .var ⟨"ACL2", "X"⟩])])]))
        (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
      (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))

def recP1Name : Name := ⟨"X86ISA", "X86REC-P1"⟩
def recP1Formals : List Name := [⟨"ACL2", "X"⟩]
def recP1 : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "NULL"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.call ⟨"COMMON-LISP", "NULL"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.ite
      (.call ⟨"COMMON-LISP", "CONSP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩]))
      (.ite
        (.call ⟨"COMMON-LISP", "CONSP"⟩
          (RawArgs.ofList [
            .call ⟨"COMMON-LISP", "CAR"⟩
              (RawArgs.ofList [
                .var ⟨"ACL2", "X"⟩])]))
        (.ite
          (.call ⟨"X86ISA", "X86REC-P1"⟩
            (RawArgs.ofList [
              .call ⟨"COMMON-LISP", "CDR"⟩
                (RawArgs.ofList [
                  .var ⟨"ACL2", "X"⟩])]))
          (.ite
            (.call ⟨"X86ISA", "X86-ELEM-P-TOP"⟩
              (RawArgs.ofList [
                .call ⟨"COMMON-LISP", "CAR"⟩
                  (RawArgs.ofList [
                    .call ⟨"COMMON-LISP", "CAR"⟩
                      (RawArgs.ofList [
                        .var ⟨"ACL2", "X"⟩])]),
                .call ⟨"COMMON-LISP", "CDR"⟩
                  (RawArgs.ofList [
                    .call ⟨"COMMON-LISP", "CAR"⟩
                      (RawArgs.ofList [
                        .var ⟨"ACL2", "X"⟩])])]))
            (.ite
              (.call ⟨"COMMON-LISP", "NOT"⟩
                (RawArgs.ofList [
                  .call ⟨"COMMON-LISP", "EQUAL"⟩
                    (RawArgs.ofList [
                      .call ⟨"COMMON-LISP", "CDR"⟩
                        (RawArgs.ofList [
                          .call ⟨"COMMON-LISP", "CAR"⟩
                            (RawArgs.ofList [
                              .var ⟨"ACL2", "X"⟩])]),
                      .call ⟨"X86ISA", "X86-ELEM-DEFAULT-TOP"⟩
                        (RawArgs.ofList [
                          .call ⟨"COMMON-LISP", "CAR"⟩
                            (RawArgs.ofList [
                              .call ⟨"COMMON-LISP", "CAR"⟩
                                (RawArgs.ofList [
                                  .var ⟨"ACL2", "X"⟩])])])])]))
              (.ite
                (.call ⟨"COMMON-LISP", "NULL"⟩
                  (RawArgs.ofList [
                    .call ⟨"COMMON-LISP", "CDR"⟩
                      (RawArgs.ofList [
                        .var ⟨"ACL2", "X"⟩])]))
                (.call ⟨"COMMON-LISP", "NULL"⟩
                  (RawArgs.ofList [
                    .call ⟨"COMMON-LISP", "CDR"⟩
                      (RawArgs.ofList [
                        .var ⟨"ACL2", "X"⟩])]))
                (.call ⟨"ACL2", "<<"⟩
                  (RawArgs.ofList [
                    .call ⟨"COMMON-LISP", "CAR"⟩
                      (RawArgs.ofList [
                        .call ⟨"COMMON-LISP", "CAR"⟩
                          (RawArgs.ofList [
                            .var ⟨"ACL2", "X"⟩])]),
                    .call ⟨"COMMON-LISP", "CAR"⟩
                      (RawArgs.ofList [
                        .call ⟨"COMMON-LISP", "CAR"⟩
                          (RawArgs.ofList [
                            .call ⟨"COMMON-LISP", "CDR"⟩
                              (RawArgs.ofList [
                                .var ⟨"ACL2", "X"⟩])])])])))
              (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
            (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
          (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
        (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
      (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))

def elemDefaultTopName : Name := ⟨"X86ISA", "X86-ELEM-DEFAULT-TOP"⟩
def elemDefaultTopFormals : List Name := [⟨"RSTOBJ2", "KEY"⟩]
def elemDefaultTop : Raw :=
  .call ⟨"X86ISA", "X86-ELEM-DEFAULT"⟩
    (RawArgs.ofList [
      .call ⟨"COMMON-LISP", "CAR"⟩
        (RawArgs.ofList [
          .var ⟨"RSTOBJ2", "KEY"⟩])])

def elemPTopName : Name := ⟨"X86ISA", "X86-ELEM-P-TOP"⟩
def elemPTopFormals : List Name := [⟨"RSTOBJ2", "KEY"⟩, ⟨"ACL2", "X"⟩]
def elemPTop : Raw :=
  .call ⟨"X86ISA", "X86-ELEM-P"⟩
    (RawArgs.ofList [
      .call ⟨"COMMON-LISP", "CAR"⟩
        (RawArgs.ofList [
          .var ⟨"RSTOBJ2", "KEY"⟩]),
      .var ⟨"ACL2", "X"⟩])

def boolFixName : Name := ⟨"ACL2", "BOOL-FIX$INLINE"⟩
def boolFixFormals : List Name := [⟨"ACL2", "X"⟩]
def boolFix : Raw :=
  .ite
    (.var ⟨"ACL2", "X"⟩)
    (.quote (.symbol ⟨"COMMON-LISP", "T"⟩))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))

def ttyBufferPName : Name := ⟨"X86ISA", "TTY-BUFFERP"⟩
def ttyBufferPFormals : List Name := [⟨"ACL2", "X"⟩]
def ttyBufferP : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"ACL2", "X"⟩]
    (.ite
      (.call ⟨"COMMON-LISP", "NULL"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩]))
      (.call ⟨"COMMON-LISP", "NULL"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩]))
      (.ite
        (.call ⟨"COMMON-LISP", "CONSP"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]))
        (.ite
          (.call ⟨"ACL2", "UNSIGNED-BYTE-P"⟩
            (RawArgs.ofList [
              .quote (.integer (8)),
              .call ⟨"COMMON-LISP", "CAR"⟩
                (RawArgs.ofList [
                  .var ⟨"ACL2", "X"⟩])]))
          (.call ⟨"X86ISA", "TTY-BUFFERP"⟩
            (RawArgs.ofList [
              .call ⟨"COMMON-LISP", "CDR"⟩
                (RawArgs.ofList [
                  .var ⟨"ACL2", "X"⟩])]))
          (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
        (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "TTY-BUFFERP"⟩),
      .var ⟨"ACL2", "X"⟩])

def endpName : Name := ⟨"COMMON-LISP", "ENDP"⟩
def endpFormals : List Name := [⟨"ACL2", "X"⟩]
def endp : Raw :=
  .call ⟨"COMMON-LISP", "ATOM"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])

def beforeName : Name := ⟨"ACL2", "<<"⟩
def beforeFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"ACL2", "Y"⟩]
def before : Raw :=
  .ite
    (.call ⟨"ACL2", "LEXORDER"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .var ⟨"ACL2", "Y"⟩]))
    (.call ⟨"COMMON-LISP", "NOT"⟩
      (RawArgs.ofList [
        .call ⟨"COMMON-LISP", "EQUAL"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩,
            .var ⟨"ACL2", "Y"⟩])]))
    (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))

end Silmaril.Logic.ACL2.X86Run.Status.AppView.Source
