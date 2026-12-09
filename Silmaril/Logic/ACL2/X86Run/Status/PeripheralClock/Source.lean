-- Generated from the pinned logical peripheral clock fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Source

open Standard Translated

def readCountName : Name := ⟨"X86ISA", "LAST-CLOCK-EVENT"⟩
def readCountFormals : List Name := [⟨"X86ISA", "X86"⟩]
def readCount : Raw :=
  .call ⟨"X86ISA", "LAST-CLOCK-EVENT$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def readCountAName : Name := ⟨"X86ISA", "LAST-CLOCK-EVENT$A"⟩
def readCountAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def readCountA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def writeCountName : Name := ⟨"X86ISA", "!LAST-CLOCK-EVENT"⟩
def writeCountFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86"⟩]
def writeCount : Raw :=
  .call ⟨"X86ISA", "!LAST-CLOCK-EVENT$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def writeCountAName : Name := ⟨"X86ISA", "!LAST-CLOCK-EVENT$A"⟩
def writeCountAFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86$A"⟩]
def writeCountA : Raw :=
  .call ⟨"X86ISA", "XW"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def readFlagsName : Name := ⟨"X86ISA", "RFLAGS"⟩
def readFlagsFormals : List Name := [⟨"X86ISA", "X86"⟩]
def readFlags : Raw :=
  .call ⟨"X86ISA", "RFLAGS$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def readFlagsAName : Name := ⟨"X86ISA", "RFLAGS$A"⟩
def readFlagsAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def readFlagsA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "RFLAGS"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def readByteName : Name := ⟨"X86ISA", "MEMI"⟩
def readByteFormals : List Name := [⟨"ACL2", "I"⟩, ⟨"X86ISA", "X86"⟩]
def readByte : Raw :=
  .call ⟨"X86ISA", "MEMI$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "I"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def readByteAName : Name := ⟨"X86ISA", "MEMI$A"⟩
def readByteAFormals : List Name := [⟨"RSTOBJ2", "IDX"⟩, ⟨"X86ISA", "X86$A"⟩]
def readByteA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "MEM"⟩),
      .var ⟨"RSTOBJ2", "IDX"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def writeFaultName : Name := ⟨"X86ISA", "!FAULT"⟩
def writeFaultFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86"⟩]
def writeFault : Raw :=
  .call ⟨"X86ISA", "!FAULT$A"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def writeFaultAName : Name := ⟨"X86ISA", "!FAULT$A"⟩
def writeFaultAFormals : List Name := [⟨"ACL2", "V"⟩, ⟨"X86ISA", "X86$A"⟩]
def writeFaultA : Raw :=
  .call ⟨"X86ISA", "XW"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "FAULT"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"ACL2", "V"⟩,
      .var ⟨"X86ISA", "X86$A"⟩])

def interruptFlagName : Name := ⟨"X86ISA", "RFLAGSBITS->INTF$INLINE"⟩
def interruptFlagFormals : List Name := [⟨"ACL2", "X"⟩]
def interruptFlag : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (9))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "RFLAGSBITS-FIX$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def fixFlagsName : Name := ⟨"X86ISA", "RFLAGSBITS-FIX$INLINE"⟩
def fixFlagsFormals : List Name := [⟨"ACL2", "X"⟩]
def fixFlags : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (32)),
      .var ⟨"ACL2", "X"⟩])

def countFixFormals : List Name := [⟨"ACL2", "X"⟩]
def countFix : Raw :=
  .call ⟨"ACL2", "NFIX"⟩
    (RawArgs.ofList [
      .var ⟨"ACL2", "X"⟩])

def faultFixFormals : List Name := [⟨"ACL2", "X"⟩]
def faultFix : Raw :=
  .var ⟨"ACL2", "X"⟩

def stateFormals : List Name := [⟨"X86ISA", "X86"⟩]
def transition : Raw :=
  .lambda [⟨"X86ISA", "LAST-CLOCK-EVENT"⟩, ⟨"X86ISA", "X86"⟩]
    (.lambda [⟨"X86ISA", "X86"⟩]
      (.var ⟨"X86ISA", "X86"⟩)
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
      .var ⟨"X86ISA", "X86"⟩])

def phase : Raw :=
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
                (.var ⟨"X86ISA", "X86"⟩)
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

def phaseObservations : List (Object × Object × Object) := [
  (Object.nil, Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (1))]], Object.nil),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (1))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide)), Object.integer (32)]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide)), Object.integer (32)]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]]),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.rational (Rat.divInt (3) 2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (1))], Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.rational (Rat.divInt (3) 2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.rational (Rat.divInt (3) 2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]]),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100000)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]]),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (99999)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100000)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100000)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]]),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100002)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100002)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]]),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100002)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100002)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]]),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100002)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INHIBIT-INTERRUPTS-ONE-INSTRUCTION"⟩).get (by decide))]) (Object.truth), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100002)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]]),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.integer (0)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.integer (0)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100002)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.integer (0)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100002)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]]),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PENDING"⟩).get (by decide))], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PENDING"⟩).get (by decide))], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100002)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PENDING"⟩).get (by decide))], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100002)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]]),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (-1))]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (1))], Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (-1))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (-1))]]),
  (Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide)), Object.integer (32)]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide)), Object.integer (32)]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))),
  (Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (18446744073709551616)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (18446744073709551617)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (18446744073709551617)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (256))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))]) (Object.integer (1))]])]

def flagObservations : List (Object × Object) := [
  (Object.integer (0), Object.integer (0)),
  (Object.integer (512), Object.integer (1)),
  (Object.integer (1024), Object.integer (0)),
  (Object.integer (-1), Object.integer (1)),
  (Object.integer (4294967808), Object.integer (1)),
  (Object.nil, Object.integer (0)),
  (Object.rational (Rat.divInt (1025) 2), Object.integer (0)),
  (Object.ofParts (Rat.ofInt (512)) (Rat.ofInt (1)), Object.integer (0)),
  (Object.cons (Object.integer (512)) (Object.integer (0)), Object.integer (0))]

def writeObservations : List (Object × Object × Object × Object) := [
  (Object.integer (0), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.integer (0)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]]),
  (Object.integer (-1), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.integer (-1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]]),
  (Object.rational (Rat.divInt (3) 2), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.rational (Rat.divInt (3) 2)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (100001)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.rational (Rat.divInt (3) 2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.rational (Rat.divInt (3) 2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)))], Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.rational (Rat.divInt (3) 2)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (17))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))), Object.cons (Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.integer (17))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)))),
  (Object.nil, Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PENDING"⟩).get (by decide))), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PENDING"⟩).get (by decide))), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]], Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]]),
  (Object.integer (0), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]], Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide))]) (Object.integer (0)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "LAST-CLOCK-EVENT"⟩).get (by decide))]) (Object.integer (1)), Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MEM"⟩).get (by decide))) (Object.integer (264))) (Object.integer (1)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (514))]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))))]

end Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Source
