-- Generated from the pinned logical peripheral physical-write fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Source

open Standard Translated

def write64Name : Name := ⟨"X86ISA", "WM-LOW-64"⟩
def write64Formals : List Name := [⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "VAL"⟩, ⟨"X86ISA", "X86"⟩]
def write64 : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "VAL"⟩, ⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "X86"⟩]
    (.ite
      (.call ⟨"COMMON-LISP", "NOT"⟩
        (RawArgs.ofList [
          .call ⟨"X86ISA", "APP-VIEW"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "X86"⟩])]))
      (.lambda [⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "VAL"⟩]
        (.lambda [⟨"X86ISA", "DWORD0"⟩, ⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "VAL"⟩]
          (.lambda [⟨"X86ISA", "DWORD1"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "DWORD0"⟩, ⟨"X86ISA", "ADDR"⟩]
            (.lambda [⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "DWORD1"⟩, ⟨"X86ISA", "ADDR"⟩]
              (.call ⟨"X86ISA", "WM-LOW-32$INLINE"⟩
                (RawArgs.ofList [
                  .call ⟨"ACL2", "BINARY-+"⟩
                    (RawArgs.ofList [
                      .quote (.integer (4)),
                      .var ⟨"X86ISA", "ADDR"⟩]),
                  .var ⟨"X86ISA", "DWORD1"⟩,
                  .var ⟨"X86ISA", "X86"⟩]))
              (RawArgs.ofList [
                .call ⟨"X86ISA", "WM-LOW-32$INLINE"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "ADDR"⟩,
                    .var ⟨"X86ISA", "DWORD0"⟩,
                    .var ⟨"X86ISA", "X86"⟩]),
                .var ⟨"X86ISA", "DWORD1"⟩,
                .var ⟨"X86ISA", "ADDR"⟩]))
            (RawArgs.ofList [
              .call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "VAL"⟩,
                  .quote (.integer (32)),
                  .quote (.integer (32))]),
              .var ⟨"X86ISA", "X86"⟩,
              .var ⟨"X86ISA", "DWORD0"⟩,
              .var ⟨"X86ISA", "ADDR"⟩]))
          (RawArgs.ofList [
            .call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "VAL"⟩,
                .quote (.integer (32)),
                .quote (.integer (0))]),
            .var ⟨"X86ISA", "ADDR"⟩,
            .var ⟨"X86ISA", "X86"⟩,
            .var ⟨"X86ISA", "VAL"⟩]))
        (RawArgs.ofList [
          .call ⟨"ACL2", "IFIX"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "ADDR"⟩]),
          .var ⟨"X86ISA", "X86"⟩,
          .var ⟨"X86ISA", "VAL"⟩]))
      (.var ⟨"X86ISA", "X86"⟩))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "WM-LOW-64"⟩),
      .var ⟨"X86ISA", "VAL"⟩,
      .var ⟨"X86ISA", "ADDR"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def write32Name : Name := ⟨"X86ISA", "WM-LOW-32$INLINE"⟩
def write32Formals : List Name := [⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "VAL"⟩, ⟨"X86ISA", "X86"⟩]
def write32 : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "NOT"⟩
      (RawArgs.ofList [
        .call ⟨"X86ISA", "APP-VIEW"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "X86"⟩])]))
    (.lambda [⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "VAL"⟩]
      (.lambda [⟨"X86ISA", "BYTE0"⟩, ⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "VAL"⟩]
        (.lambda [⟨"X86ISA", "BYTE1"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "BYTE0"⟩, ⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "VAL"⟩]
          (.lambda [⟨"X86ISA", "BYTE2"⟩, ⟨"X86ISA", "ADDR"⟩, ⟨"X86ISA", "BYTE0"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "BYTE1"⟩, ⟨"X86ISA", "VAL"⟩]
            (.lambda [⟨"X86ISA", "BYTE3"⟩, ⟨"X86ISA", "BYTE1"⟩, ⟨"X86ISA", "BYTE2"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "BYTE0"⟩, ⟨"X86ISA", "ADDR"⟩]
              (.lambda [⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "BYTE2"⟩, ⟨"X86ISA", "BYTE3"⟩, ⟨"X86ISA", "BYTE1"⟩, ⟨"X86ISA", "ADDR"⟩]
                (.lambda [⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "BYTE3"⟩, ⟨"X86ISA", "BYTE2"⟩, ⟨"X86ISA", "ADDR"⟩]
                  (.lambda [⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "BYTE3"⟩, ⟨"X86ISA", "ADDR"⟩]
                    (.call ⟨"X86ISA", "!MEMI"⟩
                      (RawArgs.ofList [
                        .call ⟨"ACL2", "BINARY-+"⟩
                          (RawArgs.ofList [
                            .quote (.integer (3)),
                            .var ⟨"X86ISA", "ADDR"⟩]),
                        .var ⟨"X86ISA", "BYTE3"⟩,
                        .var ⟨"X86ISA", "X86"⟩]))
                    (RawArgs.ofList [
                      .call ⟨"X86ISA", "!MEMI"⟩
                        (RawArgs.ofList [
                          .call ⟨"ACL2", "BINARY-+"⟩
                            (RawArgs.ofList [
                              .quote (.integer (2)),
                              .var ⟨"X86ISA", "ADDR"⟩]),
                          .var ⟨"X86ISA", "BYTE2"⟩,
                          .var ⟨"X86ISA", "X86"⟩]),
                      .var ⟨"X86ISA", "BYTE3"⟩,
                      .var ⟨"X86ISA", "ADDR"⟩]))
                  (RawArgs.ofList [
                    .call ⟨"X86ISA", "!MEMI"⟩
                      (RawArgs.ofList [
                        .call ⟨"ACL2", "BINARY-+"⟩
                          (RawArgs.ofList [
                            .quote (.integer (1)),
                            .var ⟨"X86ISA", "ADDR"⟩]),
                        .var ⟨"X86ISA", "BYTE1"⟩,
                        .var ⟨"X86ISA", "X86"⟩]),
                    .var ⟨"X86ISA", "BYTE3"⟩,
                    .var ⟨"X86ISA", "BYTE2"⟩,
                    .var ⟨"X86ISA", "ADDR"⟩]))
                (RawArgs.ofList [
                  .call ⟨"X86ISA", "!MEMI"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "ADDR"⟩,
                      .var ⟨"X86ISA", "BYTE0"⟩,
                      .var ⟨"X86ISA", "X86"⟩]),
                  .var ⟨"X86ISA", "BYTE2"⟩,
                  .var ⟨"X86ISA", "BYTE3"⟩,
                  .var ⟨"X86ISA", "BYTE1"⟩,
                  .var ⟨"X86ISA", "ADDR"⟩]))
              (RawArgs.ofList [
                .call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "VAL"⟩,
                    .quote (.integer (8)),
                    .quote (.integer (24))]),
                .var ⟨"X86ISA", "BYTE1"⟩,
                .var ⟨"X86ISA", "BYTE2"⟩,
                .var ⟨"X86ISA", "X86"⟩,
                .var ⟨"X86ISA", "BYTE0"⟩,
                .var ⟨"X86ISA", "ADDR"⟩]))
            (RawArgs.ofList [
              .call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "VAL"⟩,
                  .quote (.integer (8)),
                  .quote (.integer (16))]),
              .var ⟨"X86ISA", "ADDR"⟩,
              .var ⟨"X86ISA", "BYTE0"⟩,
              .var ⟨"X86ISA", "X86"⟩,
              .var ⟨"X86ISA", "BYTE1"⟩,
              .var ⟨"X86ISA", "VAL"⟩]))
          (RawArgs.ofList [
            .call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "VAL"⟩,
                .quote (.integer (8)),
                .quote (.integer (8))]),
            .var ⟨"X86ISA", "X86"⟩,
            .var ⟨"X86ISA", "BYTE0"⟩,
            .var ⟨"X86ISA", "ADDR"⟩,
            .var ⟨"X86ISA", "VAL"⟩]))
        (RawArgs.ofList [
          .call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "VAL"⟩,
              .quote (.integer (8)),
              .quote (.integer (0))]),
          .var ⟨"X86ISA", "ADDR"⟩,
          .var ⟨"X86ISA", "X86"⟩,
          .var ⟨"X86ISA", "VAL"⟩]))
      (RawArgs.ofList [
        .call ⟨"ACL2", "IFIX"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "ADDR"⟩]),
        .var ⟨"X86ISA", "X86"⟩,
        .var ⟨"X86ISA", "VAL"⟩]))
    (.var ⟨"X86ISA", "X86"⟩)

def byteName : Name := ⟨"X86ISA", "!MEMI"⟩
def byteFormals : List Name := [⟨"ACL2", "I"⟩, ⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86"⟩]
def byte : Raw :=
  .call ⟨"X86ISA", "!MEMI$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "I"⟩,
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def byteAName : Name := ⟨"X86ISA", "!MEMI$A"⟩
def byteAFormals : List Name := [⟨"RSTOBJ2", "IDX"⟩, ⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86$A"⟩]
def byteA : Raw :=
  .call ⟨"X86ISA", "XW"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "MEM"⟩),
      .var ⟨"RSTOBJ2", "IDX"⟩,
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def selectName : Name := ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
def selectFormals : List Name := [⟨"ACL2", "X"⟩, ⟨"BITOPS", "WIDTH"⟩, ⟨"BITOPS", "LOW"⟩]
def select : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .var ⟨"BITOPS", "WIDTH"⟩,
      .call ⟨"ACL2", "LOGTAIL$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"BITOPS", "LOW"⟩,
          .var ⟨"ACL2", "X"⟩])])

def ifixName : Name := ⟨"ACL2", "IFIX"⟩
def ifixFormals : List Name := [⟨"ACL2", "X"⟩]
def ifix : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "INTEGERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.var ⟨"ACL2", "X"⟩)
    (.quote (.integer (0)))

def fixFormals : List Name := [⟨"ACL2", "X"⟩]
def fixCase : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (8)),
      .call ⟨"ACL2", "IFIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def peripheralsFormals : List Name := [⟨"X86ISA", "X86"⟩]
def peripherals : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "X86"⟩]
    (.ite
      (.call ⟨"X86ISA", "APP-VIEW"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "X86"⟩]))
      (.var ⟨"X86ISA", "X86"⟩)
      (.lambda [⟨"X86ISA", "TIME-STAMP-COUNTER"⟩, ⟨"X86ISA", "X86"⟩]
        (.lambda [⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩]
          (.lambda [⟨"X86ISA", "X86"⟩]
            (.lambda [⟨"X86ISA", "LAST-CLOCK-EVENT"⟩, ⟨"X86ISA", "X86"⟩]
              (.lambda [⟨"X86ISA", "X86"⟩]
                (.lambda [⟨"X86ISA", "X86"⟩]
                  (.lambda [⟨"X86ISA", "TTY-WRITE-BYTE-VALID"⟩, ⟨"X86ISA", "X86"⟩]
                    (.ite
                      (.var ⟨"X86ISA", "TTY-WRITE-BYTE-VALID"⟩)
                      (.var ⟨"X86ISA", "X86"⟩)
                      (.lambda [⟨"ACL2", "MV"⟩]
                        (.lambda [⟨"X86ISA", "TTY-INPUT"⟩, ⟨"X86ISA", "X86"⟩]
                          (.ite
                            (.call ⟨"COMMON-LISP", "EQUAL"⟩
                              (RawArgs.ofList [
                                .var ⟨"X86ISA", "TTY-INPUT"⟩,
                                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)]))
                            (.var ⟨"X86ISA", "X86"⟩)
                            (.lambda [⟨"X86ISA", "X86"⟩]
                              (.call ⟨"X86ISA", "!MEMI"⟩
                                (RawArgs.ofList [
                                  .quote (.integer (1019)),
                                  .quote (.integer (1)),
                                  .var ⟨"X86ISA", "X86"⟩]))
                              (RawArgs.ofList [
                                .call ⟨"X86ISA", "!MEMI"⟩
                                  (RawArgs.ofList [
                                    .quote (.integer (1018)),
                                    .var ⟨"X86ISA", "TTY-INPUT"⟩,
                                    .var ⟨"X86ISA", "X86"⟩])])))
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
                          .call ⟨"X86ISA", "READ-TTY"⟩
                            (RawArgs.ofList [
                              .var ⟨"X86ISA", "X86"⟩])])))
                    (RawArgs.ofList [
                      .call ⟨"COMMON-LISP", "NOT"⟩
                        (RawArgs.ofList [
                          .call ⟨"COMMON-LISP", "EQUAL"⟩
                            (RawArgs.ofList [
                              .call ⟨"X86ISA", "MEMI"⟩
                                (RawArgs.ofList [
                                  .quote (.integer (1019)),
                                  .var ⟨"X86ISA", "X86"⟩]),
                              .quote (.integer (0))])]),
                      .var ⟨"X86ISA", "X86"⟩]))
                  (RawArgs.ofList [
                    .lambda [⟨"X86ISA", "TTY-BYTE-VALID"⟩, ⟨"X86ISA", "X86"⟩]
                      (.ite
                        (.call ⟨"COMMON-LISP", "NOT"⟩
                          (RawArgs.ofList [
                            .var ⟨"X86ISA", "TTY-BYTE-VALID"⟩]))
                        (.var ⟨"X86ISA", "X86"⟩)
                        (.lambda [⟨"X86ISA", "TTY-OUTPUT-BYTE"⟩, ⟨"X86ISA", "X86"⟩]
                          (.lambda [⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "TTY-OUTPUT-BYTE"⟩]
                            (.call ⟨"X86ISA", "WRITE-TTY"⟩
                              (RawArgs.ofList [
                                .var ⟨"X86ISA", "TTY-OUTPUT-BYTE"⟩,
                                .var ⟨"X86ISA", "X86"⟩]))
                            (RawArgs.ofList [
                              .call ⟨"X86ISA", "!MEMI"⟩
                                (RawArgs.ofList [
                                  .quote (.integer (1017)),
                                  .quote (.integer (0)),
                                  .var ⟨"X86ISA", "X86"⟩]),
                              .var ⟨"X86ISA", "TTY-OUTPUT-BYTE"⟩]))
                          (RawArgs.ofList [
                            .call ⟨"X86ISA", "MEMI"⟩
                              (RawArgs.ofList [
                                .quote (.integer (1016)),
                                .var ⟨"X86ISA", "X86"⟩]),
                            .var ⟨"X86ISA", "X86"⟩])))
                      (RawArgs.ofList [
                        .call ⟨"COMMON-LISP", "NOT"⟩
                          (RawArgs.ofList [
                            .call ⟨"COMMON-LISP", "EQUAL"⟩
                              (RawArgs.ofList [
                                .call ⟨"X86ISA", "MEMI"⟩
                                  (RawArgs.ofList [
                                    .quote (.integer (1017)),
                                    .var ⟨"X86ISA", "X86"⟩]),
                                .quote (.integer (0))])]),
                        .var ⟨"X86ISA", "X86"⟩])]))
                (RawArgs.ofList [
                  .ite
                    (.ite
                      (.call ⟨"COMMON-LISP", "<"⟩
                        (RawArgs.ofList [
                          .quote (.integer (100000)),
                          .var ⟨"X86ISA", "LAST-CLOCK-EVENT"⟩]))
                      (.ite
                        (.call ⟨"COMMON-LISP", "EQUAL"⟩
                          (RawArgs.ofList [
                            .call ⟨"X86ISA", "RFLAGSBITS->INTF$INLINE"⟩
                              (RawArgs.ofList [
                                .call ⟨"X86ISA", "RFLAGS"⟩
                                  (RawArgs.ofList [
                                    .var ⟨"X86ISA", "X86"⟩])]),
                            .quote (.integer (1))]))
                        (.ite
                          (.call ⟨"COMMON-LISP", "NOT"⟩
                            (RawArgs.ofList [
                              .call ⟨"X86ISA", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩
                                (RawArgs.ofList [
                                  .var ⟨"X86ISA", "X86"⟩])]))
                          (.ite
                            (.call ⟨"COMMON-LISP", "NOT"⟩
                              (RawArgs.ofList [
                                .call ⟨"COMMON-LISP", "EQUAL"⟩
                                  (RawArgs.ofList [
                                    .call ⟨"X86ISA", "MEMI"⟩
                                      (RawArgs.ofList [
                                        .quote (.integer (264)),
                                        .var ⟨"X86ISA", "X86"⟩]),
                                    .quote (.integer (0))])]))
                            (.call ⟨"COMMON-LISP", "NOT"⟩
                              (RawArgs.ofList [
                                .call ⟨"X86ISA", "FAULT"⟩
                                  (RawArgs.ofList [
                                    .var ⟨"X86ISA", "X86"⟩])]))
                            (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
                          (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
                        (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
                      (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
                    (.lambda [⟨"X86ISA", "X86"⟩]
                      (.call ⟨"X86ISA", "!FAULT"⟩
                        (RawArgs.ofList [
                          .call ⟨"COMMON-LISP", "CONS"⟩
                            (RawArgs.ofList [
                              .quote (.cons (.symbol ⟨"KEYWORD", "INTERRUPT"⟩) (.cons (.integer (32)) (.symbol ⟨"COMMON-LISP", "NIL"⟩))),
                              .call ⟨"X86ISA", "FAULT"⟩
                                (RawArgs.ofList [
                                  .var ⟨"X86ISA", "X86"⟩])]),
                          .var ⟨"X86ISA", "X86"⟩]))
                      (RawArgs.ofList [
                        .call ⟨"X86ISA", "!LAST-CLOCK-EVENT"⟩
                          (RawArgs.ofList [
                            .quote (.integer (0)),
                            .var ⟨"X86ISA", "X86"⟩])]))
                    (.call ⟨"X86ISA", "!LAST-CLOCK-EVENT"⟩
                      (RawArgs.ofList [
                        .call ⟨"ACL2", "BINARY-+"⟩
                          (RawArgs.ofList [
                            .quote (.integer (1)),
                            .var ⟨"X86ISA", "LAST-CLOCK-EVENT"⟩]),
                        .var ⟨"X86ISA", "X86"⟩]))]))
              (RawArgs.ofList [
                .call ⟨"X86ISA", "LAST-CLOCK-EVENT"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "X86"⟩]),
                .var ⟨"X86ISA", "X86"⟩]))
            (RawArgs.ofList [
              .ite
                (.call ⟨"X86ISA", "APP-VIEW"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "X86"⟩]))
                (.var ⟨"X86ISA", "X86"⟩)
                (.call ⟨"X86ISA", "WM-LOW-64"⟩
                  (RawArgs.ofList [
                    .quote (.integer (256)),
                    .var ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩,
                    .var ⟨"X86ISA", "X86"⟩]))]))
          (RawArgs.ofList [
            .call ⟨"X86ISA", "!TIME-STAMP-COUNTER"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩,
                .var ⟨"X86ISA", "X86"⟩]),
            .var ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩]))
        (RawArgs.ofList [
          .call ⟨"X86ISA", "N64$INLINE"⟩
            (RawArgs.ofList [
              .call ⟨"ACL2", "BINARY-+"⟩
                (RawArgs.ofList [
                  .quote (.integer (1)),
                  .call ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "X86"⟩])])]),
          .var ⟨"X86ISA", "X86"⟩])))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "X86-EXEC-PERIPHERALS"⟩),
      .var ⟨"X86ISA", "X86"⟩])

def physicalPhase : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "X86"⟩]
    (.ite
      (.call ⟨"X86ISA", "APP-VIEW"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "X86"⟩]))
      (.var ⟨"X86ISA", "X86"⟩)
      (.lambda [⟨"X86ISA", "TIME-STAMP-COUNTER"⟩, ⟨"X86ISA", "X86"⟩]
        (.lambda [⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩]
          (.lambda [⟨"X86ISA", "X86"⟩]
            (.var ⟨"X86ISA", "X86"⟩)
            (RawArgs.ofList [
              .ite
                (.call ⟨"X86ISA", "APP-VIEW"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "X86"⟩]))
                (.var ⟨"X86ISA", "X86"⟩)
                (.call ⟨"X86ISA", "WM-LOW-64"⟩
                  (RawArgs.ofList [
                    .quote (.integer (256)),
                    .var ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩,
                    .var ⟨"X86ISA", "X86"⟩]))]))
          (RawArgs.ofList [
            .call ⟨"X86ISA", "!TIME-STAMP-COUNTER"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩,
                .var ⟨"X86ISA", "X86"⟩]),
            .var ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩]))
        (RawArgs.ofList [
          .call ⟨"X86ISA", "N64$INLINE"⟩
            (RawArgs.ofList [
              .call ⟨"ACL2", "BINARY-+"⟩
                (RawArgs.ofList [
                  .quote (.integer (1)),
                  .call ⟨"X86ISA", "TIME-STAMP-COUNTER"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "X86"⟩])])]),
          .var ⟨"X86ISA", "X86"⟩])))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "X86-EXEC-PERIPHERALS"⟩),
      .var ⟨"X86ISA", "X86"⟩])

def writeObservations : List (Object × Object × Object × Object × Object) := [
  (Object.integer (256), Object.integer (72623859790382856), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (8)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (257))) (Object.integer (7)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (258))) (Object.integer (6)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (259))) (Object.integer (5))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (8)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (257))) (Object.integer (7)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (258))) (Object.integer (6)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (259))) (Object.integer (5)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (260))) (Object.integer (4)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (261))) (Object.integer (3)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (262))) (Object.integer (2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (263))) (Object.integer (1))]]),
  (Object.integer (256), Object.integer (72623859790382856), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (72623859790382855))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (8)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (257))) (Object.integer (7)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (258))) (Object.integer (6)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (259))) (Object.integer (5)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (72623859790382855))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (8)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (257))) (Object.integer (7)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (258))) (Object.integer (6)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (259))) (Object.integer (5)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (260))) (Object.integer (4)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (261))) (Object.integer (3)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (262))) (Object.integer (2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (263))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (72623859790382855))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))),
  (Object.integer (256), Object.integer (0), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (9))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]),
  (Object.integer (-1), Object.integer (-1), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (-1))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (0))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (1))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (2))) (Object.integer (255))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (-1))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (0))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (1))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (2))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (3))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (4))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (5))) (Object.integer (255)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (6))) (Object.integer (255))]]),
  (Object.rational (Rat.divInt (3) 2), Object.rational (Rat.divInt (3) 2), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (255), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (0))) (Object.integer (255))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (0))) (Object.integer (255))]]),
  (Object.integer (0), Object.ofParts (Rat.ofInt (7)) (Rat.ofInt (1)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]),
  (Object.integer (256), Object.integer (17), Object.nil, Object.nil, Object.nil),
  (Object.integer (256), Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))),
  (Object.integer (256), Object.integer (17), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]) (Object.integer (0))]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]) (Object.integer (0))]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]) (Object.integer (0))]])]

def byteObservations : List (Object × Object × Object × Object) := [
  (Object.integer (256), Object.integer (-1), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (255))]]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (257), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)))) (Object.integer (1))]]),
  (Object.nil, Object.rational (Rat.divInt (3) 2), Object.nil, Object.nil),
  (Object.integer (-3), Object.integer (186), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (-3))) (Object.integer (186))]]),
  (Object.integer (256), Object.integer (0), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (9))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]),
  (Object.integer (256), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))),
  (Object.integer (256), Object.integer (256), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (72623859790382855))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (72623859790382855))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))))]

def phaseObservations : List (Object × Object × Object × Object) := [
  (Object.nil, Object.truth, Object.truth, Object.nil),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.truth, Object.truth, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.nil, Object.nil, Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]]),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (72623859790382855))]], Object.nil, Object.nil, Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (8)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (257))) (Object.integer (7)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (258))) (Object.integer (6)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (259))) (Object.integer (5)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (260))) (Object.integer (4)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (261))) (Object.integer (3)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (262))) (Object.integer (2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (263))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (72623859790382856))]]),
  (Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (72623859790382855))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.nil, Object.nil, Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (8)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (257))) (Object.integer (7)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (258))) (Object.integer (6)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (259))) (Object.integer (5)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (260))) (Object.integer (4)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (261))) (Object.integer (3)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (262))) (Object.integer (2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (263))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (72623859790382856))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (18446744073709551615))]], Object.nil, Object.nil, Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (9))]], Object.nil, Object.nil, Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]]),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (-1))]], Object.truth, Object.truth, Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (-1))]]),
  (Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]) (Object.integer (0))]], Object.truth, Object.truth, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]) (Object.integer (0))]])]

end Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Source
