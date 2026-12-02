-- Generated from the pinned address and flag inputs to the translation key.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Source

open Standard Translated

def rflagsFormals : List Name := [⟨"X86ISA", "X86"⟩]
def rflags : Raw :=
  .call ⟨"X86ISA", "RFLAGS$A"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "X86"⟩])

def rflagsAFormals : List Name := [⟨"X86ISA", "X86$A"⟩]
def rflagsA : Raw :=
  .call ⟨"X86ISA", "XR"⟩
    (RawArgs.ofList [
      .quote (.symbol ⟨"KEYWORD", "RFLAGS"⟩),
      .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
      .var ⟨"X86ISA", "X86$A"⟩])

def rflagsFixFormals : List Name := [⟨"ACL2", "X"⟩]
def rflagsFix : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (32)),
      .var ⟨"ACL2", "X"⟩])

def acBitFormals : List Name := [⟨"ACL2", "X"⟩]
def acBit : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (18))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "RFLAGSBITS-FIX$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def nxeBitFormals : List Name := [⟨"ACL2", "X"⟩]
def nxeBit : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (1)),
        .quote (.integer (11))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "IA32_EFERBITS-FIX$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def addressFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩]
def address : Raw :=
  .call ⟨"ACL2", "LOGEXT"⟩
    (RawArgs.ofList [
      .quote (.integer (48)),
      .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
        (RawArgs.ofList [
          .quote (.integer (48)),
          .var ⟨"X86ISA", "LIN-ADDR"⟩])])

def eferFormals : List Name := [⟨"X86ISA", "X86"⟩]
def efer : Raw :=
  .call ⟨"X86ISA", "N12$INLINE"⟩
    (RawArgs.ofList [
      .call ⟨"X86ISA", "MSRI"⟩
        (RawArgs.ofList [
          .quote (.integer (0)),
          .var ⟨"X86ISA", "X86"⟩])])

def acFormals : List Name := [⟨"X86ISA", "X86"⟩]
def ac : Raw :=
  .call ⟨"X86ISA", "RFLAGSBITS->AC$INLINE"⟩
    (RawArgs.ofList [
      .call ⟨"X86ISA", "RFLAGS"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "X86"⟩])])

def nxeFormals : List Name := [⟨"X86ISA", "IA32-EFER"⟩]
def nxe : Raw :=
  .call ⟨"X86ISA", "IA32_EFERBITS->NXE$INLINE"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "IA32-EFER"⟩])

def vpnFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩]
def vpn : Raw :=
  .call ⟨"ACL2", "LOGTAIL$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (12)),
      .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
        (RawArgs.ofList [
          .quote (.integer (48)),
          .var ⟨"X86ISA", "LIN-ADDR"⟩])])

def observations : List (Object × Object × Object × Object × Object × Object × Object × Object) := [
  (Object.integer (17), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.integer (17), Object.integer (0), Object.integer (0), Object.integer (0), Object.ofList [Object.nil, Object.integer (17), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]]]),
  (Object.integer (17), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (262146)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.integer (17), Object.integer (1), Object.integer (0), Object.integer (0), Object.ofList [Object.nil, Object.integer (12305), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (262146)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]]]),
  (Object.integer (17), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (2048)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.integer (17), Object.integer (0), Object.integer (1), Object.integer (0), Object.ofList [Object.nil, Object.integer (20497), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (2048)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]]]),
  (Object.integer (8209), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (2048)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (262146)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.integer (8209), Object.integer (1), Object.integer (1), Object.integer (2), Object.ofList [Object.nil, Object.integer (28689), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (2048)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (262146)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]]]),
  (Object.integer (281474976718865), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (2048)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (262146)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.integer (8209), Object.integer (1), Object.integer (1), Object.integer (2), Object.ofList [Object.nil, Object.integer (28689), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (2048)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (262146)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]]]),
  (Object.integer (140737488355327), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (2048)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (262146)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.integer (140737488355327), Object.integer (1), Object.integer (1), Object.integer (34359738367), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide))),
  (Object.integer (140737488355328), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (2048)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (262146)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]], Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "MISS"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.integer (-140737488355328), Object.integer (1), Object.integer (1), Object.integer (34359738368), Object.cons (Object.symbol ((Symbol.ofName? ⟨"ACL2", "MISS"⟩).get (by decide))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))),
  (Object.integer (-1), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (2048)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (262146)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.integer (-1), Object.integer (1), Object.integer (1), Object.integer (68719476735), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide))),
  (Object.rational (Rat.divInt (1) 2), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (262146)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (0), Object.ofList [Object.nil, Object.integer (12288), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.integer (262146)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]]]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "ADDRESS"⟩).get (by decide)), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (2048)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.integer (0), Object.integer (0), Object.integer (1), Object.integer (0), Object.ofList [Object.nil, Object.integer (20480), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (2048)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]]]),
  (Object.integer (17), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.integer (17), Object.integer (0), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide))),
  (Object.integer (17), Object.ofList [Object.ofList [Object.cons (Object.cons (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MSR"⟩).get (by decide))) (Object.integer (0))) (Object.integer (2048)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))]) (Object.rational (Rat.divInt (1) 2)), Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide))]) (Object.cons (Object.cons (Object.integer (1)) (Object.integer (0))) (Object.cons (Object.cons (Object.integer (9)) (Object.integer (3))) (Object.cons (Object.cons (Object.integer (17)) (Object.integer (5))) (Object.cons (Object.cons (Object.integer (2073)) (Object.integer (7))) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TLB"⟩).get (by decide)))))))]], Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)), Object.integer (17), Object.integer (0), Object.integer (0), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "MISS"⟩).get (by decide)))]

def selectFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "X86"⟩, ⟨"ACL2", "C3-CACHE-MISS-RESULT"⟩]

def checkedBinderName : Name := ⟨"ACL2", "C3-CHECKED-CACHE-KEY-BINDER"⟩

def select : Raw :=
  let remaining := [.var ⟨"X86ISA", "WP"⟩, .var ⟨"X86ISA", "SMEP"⟩, .var ⟨"X86ISA", "SMAP"⟩]
  let supervisor := Raw.var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩
  let access := Raw.var ⟨"X86ISA", "R-W-X"⟩
  let cpl := Raw.var ⟨"X86ISA", "CPL"⟩
  let state := Raw.var ⟨"X86ISA", "X86"⟩
  let miss := Raw.var ⟨"ACL2", "C3-CACHE-MISS-RESULT"⟩
  let readNxe := Raw.lambda nxeFormals nxe (RawArgs.ofList [efer])
  .lambda selectFormals
    (.call checkedBinderName
      (RawArgs.ofList ([.var ⟨"X86ISA", "LIN-ADDR"⟩] ++ remaining ++
        [ac, readNxe, supervisor, access, cpl, vpn, state, miss])))
    (RawArgs.ofList ([address] ++ remaining ++ [supervisor, access, cpl, state, miss]))

end Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Source
