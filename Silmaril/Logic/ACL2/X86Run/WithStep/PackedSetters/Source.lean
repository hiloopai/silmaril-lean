-- Generated from the pinned logical packed prefix setter fixture.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters.Source

open Standard Translated

def evexByte0Name : Name := ⟨"X86ISA", "!EVEX-PREFIXES->BYTE0$INLINE"⟩
def evexByte0Formals : List Name := [⟨"X86ISA", "BYTE0"⟩, ⟨"ACL2", "X"⟩]
def evexByte0 : Raw :=
  .lambda [⟨"X86ISA", "BYTE0"⟩, ⟨"ACL2", "X"⟩]
    (.lambda [⟨"ACL2", "X"⟩, ⟨"X86ISA", "BYTE0"⟩]
      (.call ⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "BYTE0"⟩,
          .var ⟨"ACL2", "X"⟩,
          .quote (.integer (8)),
          .quote (.integer (0))]))
      (RawArgs.ofList [
        .call ⟨"X86ISA", "EVEX-PREFIXES-FIX$INLINE"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]),
        .var ⟨"X86ISA", "BYTE0"⟩]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "8BITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "BYTE0"⟩]),
      .var ⟨"ACL2", "X"⟩])

def evexByte1Name : Name := ⟨"X86ISA", "!EVEX-PREFIXES->BYTE1$INLINE"⟩
def evexByte1Formals : List Name := [⟨"X86ISA", "BYTE1"⟩, ⟨"ACL2", "X"⟩]
def evexByte1 : Raw :=
  .lambda [⟨"X86ISA", "BYTE1"⟩, ⟨"ACL2", "X"⟩]
    (.lambda [⟨"ACL2", "X"⟩, ⟨"X86ISA", "BYTE1"⟩]
      (.call ⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "BYTE1"⟩,
          .var ⟨"ACL2", "X"⟩,
          .quote (.integer (8)),
          .quote (.integer (8))]))
      (RawArgs.ofList [
        .call ⟨"X86ISA", "EVEX-PREFIXES-FIX$INLINE"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]),
        .var ⟨"X86ISA", "BYTE1"⟩]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "8BITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "BYTE1"⟩]),
      .var ⟨"ACL2", "X"⟩])

def vexByte0Name : Name := ⟨"X86ISA", "!VEX-PREFIXES->BYTE0$INLINE"⟩
def vexByte0Formals : List Name := [⟨"X86ISA", "BYTE0"⟩, ⟨"ACL2", "X"⟩]
def vexByte0 : Raw :=
  .lambda [⟨"X86ISA", "BYTE0"⟩, ⟨"ACL2", "X"⟩]
    (.lambda [⟨"ACL2", "X"⟩, ⟨"X86ISA", "BYTE0"⟩]
      (.call ⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "BYTE0"⟩,
          .var ⟨"ACL2", "X"⟩,
          .quote (.integer (8)),
          .quote (.integer (0))]))
      (RawArgs.ofList [
        .call ⟨"X86ISA", "VEX-PREFIXES-FIX$INLINE"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]),
        .var ⟨"X86ISA", "BYTE0"⟩]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "8BITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "BYTE0"⟩]),
      .var ⟨"ACL2", "X"⟩])

def vexByte1Name : Name := ⟨"X86ISA", "!VEX-PREFIXES->BYTE1$INLINE"⟩
def vexByte1Formals : List Name := [⟨"X86ISA", "BYTE1"⟩, ⟨"ACL2", "X"⟩]
def vexByte1 : Raw :=
  .lambda [⟨"X86ISA", "BYTE1"⟩, ⟨"ACL2", "X"⟩]
    (.lambda [⟨"ACL2", "X"⟩, ⟨"X86ISA", "BYTE1"⟩]
      (.call ⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "BYTE1"⟩,
          .var ⟨"ACL2", "X"⟩,
          .quote (.integer (8)),
          .quote (.integer (8))]))
      (RawArgs.ofList [
        .call ⟨"X86ISA", "VEX-PREFIXES-FIX$INLINE"⟩
          (RawArgs.ofList [
            .var ⟨"ACL2", "X"⟩]),
        .var ⟨"X86ISA", "BYTE1"⟩]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "8BITS-FIX"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "BYTE1"⟩]),
      .var ⟨"ACL2", "X"⟩])

def byteFixName : Name := ⟨"X86ISA", "8BITS-FIX"⟩
def byteFixFormals : List Name := [⟨"ACL2", "X"⟩]
def byteFix : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (8)),
      .var ⟨"ACL2", "X"⟩])

def evexFixName : Name := ⟨"X86ISA", "EVEX-PREFIXES-FIX$INLINE"⟩
def evexFixFormals : List Name := [⟨"ACL2", "X"⟩]
def evexFix : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (32)),
      .var ⟨"ACL2", "X"⟩])

def vexFixName : Name := ⟨"X86ISA", "VEX-PREFIXES-FIX$INLINE"⟩
def vexFixFormals : List Name := [⟨"ACL2", "X"⟩]
def vexFix : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (24)),
      .var ⟨"ACL2", "X"⟩])

def partInstallName : Name := ⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩
def partInstallFormals : List Name := [⟨"BITOPS", "VAL"⟩, ⟨"ACL2", "X"⟩, ⟨"BITOPS", "WIDTH"⟩, ⟨"BITOPS", "LOW"⟩]
def partInstall : Raw :=
  .lambda [⟨"ACL2", "X"⟩, ⟨"BITOPS", "WIDTH"⟩, ⟨"BITOPS", "LOW"⟩, ⟨"BITOPS", "VAL"⟩]
    (.lambda [⟨"BITOPS", "VAL"⟩, ⟨"BITOPS", "LOW"⟩, ⟨"ACL2", "X"⟩, ⟨"BITOPS", "WIDTH"⟩]
      (.lambda [⟨"BITOPS", "WIDTH"⟩, ⟨"BITOPS", "VAL"⟩, ⟨"ACL2", "X"⟩, ⟨"BITOPS", "LOW"⟩]
        (.lambda [⟨"BITOPS", "LOW"⟩, ⟨"ACL2", "X"⟩, ⟨"BITOPS", "VAL"⟩, ⟨"BITOPS", "WIDTH"⟩]
          (.lambda [⟨"BITOPS", "VAL"⟩, ⟨"ACL2", "X"⟩, ⟨"BITOPS", "LOW"⟩, ⟨"BITOPS", "WIDTH"⟩]
            (.lambda [⟨"BITOPS", "MASK"⟩, ⟨"BITOPS", "VAL"⟩, ⟨"BITOPS", "LOW"⟩, ⟨"ACL2", "X"⟩]
              (.call ⟨"ACL2", "BINARY-LOGIOR"⟩
                (RawArgs.ofList [
                  .call ⟨"ACL2", "BINARY-LOGAND"⟩
                    (RawArgs.ofList [
                      .var ⟨"ACL2", "X"⟩,
                      .call ⟨"COMMON-LISP", "LOGNOT"⟩
                        (RawArgs.ofList [
                          .call ⟨"COMMON-LISP", "ASH"⟩
                            (RawArgs.ofList [
                              .var ⟨"BITOPS", "MASK"⟩,
                              .var ⟨"BITOPS", "LOW"⟩])])]),
                  .call ⟨"COMMON-LISP", "ASH"⟩
                    (RawArgs.ofList [
                      .var ⟨"BITOPS", "VAL"⟩,
                      .var ⟨"BITOPS", "LOW"⟩])]))
              (RawArgs.ofList [
                .call ⟨"ACL2", "LOGMASK$INLINE"⟩
                  (RawArgs.ofList [
                    .var ⟨"BITOPS", "WIDTH"⟩]),
                .var ⟨"BITOPS", "VAL"⟩,
                .var ⟨"BITOPS", "LOW"⟩,
                .var ⟨"ACL2", "X"⟩]))
            (RawArgs.ofList [
              .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
                (RawArgs.ofList [
                  .var ⟨"BITOPS", "WIDTH"⟩,
                  .var ⟨"BITOPS", "VAL"⟩]),
              .var ⟨"ACL2", "X"⟩,
              .var ⟨"BITOPS", "LOW"⟩,
              .var ⟨"BITOPS", "WIDTH"⟩]))
          (RawArgs.ofList [
            .call ⟨"ACL2", "NFIX"⟩
              (RawArgs.ofList [
                .var ⟨"BITOPS", "LOW"⟩]),
            .var ⟨"ACL2", "X"⟩,
            .var ⟨"BITOPS", "VAL"⟩,
            .var ⟨"BITOPS", "WIDTH"⟩]))
        (RawArgs.ofList [
          .call ⟨"ACL2", "NFIX"⟩
            (RawArgs.ofList [
              .var ⟨"BITOPS", "WIDTH"⟩]),
          .var ⟨"BITOPS", "VAL"⟩,
          .var ⟨"ACL2", "X"⟩,
          .var ⟨"BITOPS", "LOW"⟩]))
      (RawArgs.ofList [
        .call ⟨"ACL2", "IFIX"⟩
          (RawArgs.ofList [
            .var ⟨"BITOPS", "VAL"⟩]),
        .var ⟨"BITOPS", "LOW"⟩,
        .var ⟨"ACL2", "X"⟩,
        .var ⟨"BITOPS", "WIDTH"⟩]))
    (RawArgs.ofList [
      .call ⟨"ACL2", "IFIX"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩]),
      .var ⟨"BITOPS", "WIDTH"⟩,
      .var ⟨"BITOPS", "LOW"⟩,
      .var ⟨"BITOPS", "VAL"⟩])

def logmaskName : Name := ⟨"ACL2", "LOGMASK$INLINE"⟩
def logmaskFormals : List Name := [⟨"ACL2", "SIZE"⟩]
def logmask : Raw :=
  .call ⟨"ACL2", "BINARY-+"⟩
    (RawArgs.ofList [
      .quote (.integer (-1)),
      .call ⟨"ACL2", "EXPT2$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "SIZE"⟩])])

def ifixName : Name := ⟨"ACL2", "IFIX"⟩
def ifixFormals : List Name := [⟨"ACL2", "X"⟩]
def ifix : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "INTEGERP"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩]))
    (.var ⟨"ACL2", "X"⟩)
    (.quote (.integer (0)))

def nfixName : Name := ⟨"ACL2", "NFIX"⟩
def nfixFormals : List Name := [⟨"ACL2", "X"⟩]
def nfix : Raw :=
  .ite
    (.ite
      (.call ⟨"COMMON-LISP", "INTEGERP"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩]))
      (.call ⟨"COMMON-LISP", "NOT"⟩
        (RawArgs.ofList [
          .call ⟨"COMMON-LISP", "<"⟩
            (RawArgs.ofList [
              .var ⟨"ACL2", "X"⟩,
              .quote (.integer (0))])]))
      (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
    (.var ⟨"ACL2", "X"⟩)
    (.quote (.integer (0)))

def observations : List (Object × Object × Object × Object × Object × Object) := [
  (Object.integer (171), Object.integer (305419896), Object.integer (305419947), Object.integer (305441656), Object.integer (3430059), Object.integer (3451768)),
  (Object.integer (0), Object.integer (4294967295), Object.integer (4294967040), Object.integer (4294902015), Object.integer (16776960), Object.integer (16711935)),
  (Object.integer (255), Object.integer (0), Object.integer (255), Object.integer (65280), Object.integer (255), Object.integer (65280)),
  (Object.integer (256), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0)),
  (Object.integer (-1), Object.integer (-1), Object.integer (4294967295), Object.integer (4294967295), Object.integer (16777215), Object.integer (16777215)),
  (Object.integer (427), Object.integer (4886718345), Object.integer (591751083), Object.integer (591768457), Object.integer (4548523), Object.integer (4565897)),
  (Object.integer (-258), Object.integer (-3), Object.integer (4294967294), Object.integer (4294967037), Object.integer (16777214), Object.integer (16776957)),
  (Object.rational (Rat.divInt (1) 2), Object.integer (305419896), Object.integer (305419776), Object.integer (305397880), Object.integer (3429888), Object.integer (3407992)),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (305419896), Object.integer (305419776), Object.integer (305397880), Object.integer (3429888), Object.integer (3407992)),
  (Object.cons (Object.integer (1)) (Object.integer (2)), Object.integer (305419896), Object.integer (305419776), Object.integer (305397880), Object.integer (3429888), Object.integer (3407992)),
  (Object.integer (4), Object.nil, Object.integer (4), Object.integer (1024), Object.integer (4), Object.integer (1024)),
  (Object.integer (4), Object.rational (Rat.divInt (3) 2), Object.integer (4), Object.integer (1024), Object.integer (4), Object.integer (1024)),
  (Object.integer (4), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (4), Object.integer (1024), Object.integer (4), Object.integer (1024)),
  (Object.integer (4), Object.cons (Object.integer (1)) (Object.integer (2)), Object.integer (4), Object.integer (1024), Object.integer (4), Object.integer (1024))]

def installObservations : List (Object × Object × Object × Object × Object) := [
  (Object.integer (5), Object.integer (17), Object.integer (3), Object.integer (2), Object.integer (21)),
  (Object.integer (-1), Object.integer (-1), Object.integer (8), Object.integer (8), Object.integer (-1)),
  (Object.integer (0), Object.integer (-1), Object.integer (8), Object.integer (8), Object.integer (-65281)),
  (Object.integer (255), Object.integer (17), Object.integer (0), Object.integer (2), Object.integer (17)),
  (Object.integer (255), Object.integer (17), Object.integer (-1), Object.integer (2), Object.integer (17)),
  (Object.integer (255), Object.integer (17), Object.rational (Rat.divInt (1) 2), Object.integer (2), Object.integer (17)),
  (Object.integer (255), Object.integer (17), Object.integer (3), Object.integer (-2), Object.integer (23)),
  (Object.integer (255), Object.integer (17), Object.integer (3), Object.rational (Rat.divInt (1) 2), Object.integer (23)),
  (Object.integer (255), Object.integer (17), Object.integer (3), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (23)),
  (Object.rational (Rat.divInt (1) 2), Object.integer (-1), Object.integer (5), Object.integer (2), Object.integer (-125)),
  (Object.integer (7), Object.rational (Rat.divInt (1) 2), Object.integer (5), Object.integer (2), Object.integer (28)),
  (Object.integer (-255), Object.integer (1), Object.integer (3), Object.integer (130), Object.integer (1361129467683753853853498429727072845825))]

end Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters.Source
