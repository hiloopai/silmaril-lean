-- Generated from the pinned logical no-TLB walk boundary.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary.Source

open Standard Translated

def dispatchFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "X86"⟩]
def dispatch : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "X86"⟩]
    (.ite
      (.call ⟨"COMMON-LISP", "NOT"⟩
        (RawArgs.ofList [
          .call ⟨"X86ISA", "APP-VIEW"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "X86"⟩])]))
      (.lambda [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "R-W-X"⟩]
        (.lambda [⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "X86"⟩]
          (.lambda [⟨"X86ISA", "CR3"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "X86"⟩]
            (.lambda [⟨"X86ISA", "PML4-TABLE-BASE-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "LIN-ADDR"⟩]
              (.lambda [⟨"ACL2", "MV"⟩]
                (.lambda [⟨"X86ISA", "FLG"⟩, ⟨"X86ISA", "PHYS-ADDR"⟩, ⟨"X86ISA", "X86"⟩]
                  (.ite
                    (.var ⟨"X86ISA", "FLG"⟩)
                    (.call ⟨"COMMON-LISP", "CONS"⟩
                      (RawArgs.ofList [
                        .quote (.symbol ⟨"COMMON-LISP", "T"⟩),
                        .call ⟨"COMMON-LISP", "CONS"⟩
                          (RawArgs.ofList [
                            .quote (.integer (0)),
                            .call ⟨"COMMON-LISP", "CONS"⟩
                              (RawArgs.ofList [
                                .var ⟨"X86ISA", "X86"⟩,
                                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
                    (.call ⟨"COMMON-LISP", "CONS"⟩
                      (RawArgs.ofList [
                        .var ⟨"X86ISA", "FLG"⟩,
                        .call ⟨"COMMON-LISP", "CONS"⟩
                          (RawArgs.ofList [
                            .var ⟨"X86ISA", "PHYS-ADDR"⟩,
                            .call ⟨"COMMON-LISP", "CONS"⟩
                              (RawArgs.ofList [
                                .var ⟨"X86ISA", "X86"⟩,
                                .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])])))
                  (RawArgs.ofList [
                    .call ⟨"ACL2", "MV-NTH"⟩
                      (RawArgs.ofList [
                        .quote (.integer (0)),
                        .var ⟨"ACL2", "MV"⟩]),
                    .call ⟨"ACL2", "MV-NTH"⟩
                      (RawArgs.ofList [
                        .quote (.integer (1)),
                        .var ⟨"ACL2", "MV"⟩]),
                    .call ⟨"ACL2", "MV-NTH"⟩
                      (RawArgs.ofList [
                        .quote (.integer (2)),
                        .var ⟨"ACL2", "MV"⟩])]))
                (RawArgs.ofList [
                  .call ⟨"X86ISA", "IA32E-LA-TO-PA-PML4-TABLE"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "LIN-ADDR"⟩,
                      .var ⟨"X86ISA", "PML4-TABLE-BASE-ADDR"⟩,
                      .var ⟨"X86ISA", "WP"⟩,
                      .var ⟨"X86ISA", "SMEP"⟩,
                      .var ⟨"X86ISA", "SMAP"⟩,
                      .var ⟨"X86ISA", "AC"⟩,
                      .var ⟨"X86ISA", "NXE"⟩,
                      .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
                      .var ⟨"X86ISA", "R-W-X"⟩,
                      .var ⟨"X86ISA", "CPL"⟩,
                      .var ⟨"X86ISA", "X86"⟩])]))
              (RawArgs.ofList [
                .call ⟨"COMMON-LISP", "ASH"⟩
                  (RawArgs.ofList [
                    .call ⟨"X86ISA", "CR3BITS->PDB$INLINE"⟩
                      (RawArgs.ofList [
                        .var ⟨"X86ISA", "CR3"⟩]),
                    .quote (.integer (12))]),
                .var ⟨"X86ISA", "X86"⟩,
                .var ⟨"X86ISA", "CPL"⟩,
                .var ⟨"X86ISA", "R-W-X"⟩,
                .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
                .var ⟨"X86ISA", "NXE"⟩,
                .var ⟨"X86ISA", "AC"⟩,
                .var ⟨"X86ISA", "SMAP"⟩,
                .var ⟨"X86ISA", "SMEP"⟩,
                .var ⟨"X86ISA", "WP"⟩,
                .var ⟨"X86ISA", "LIN-ADDR"⟩]))
            (RawArgs.ofList [
              .call ⟨"X86ISA", "CTRI"⟩
                (RawArgs.ofList [
                  .quote (.integer (3)),
                  .var ⟨"X86ISA", "X86"⟩]),
              .var ⟨"X86ISA", "LIN-ADDR"⟩,
              .var ⟨"X86ISA", "WP"⟩,
              .var ⟨"X86ISA", "SMEP"⟩,
              .var ⟨"X86ISA", "SMAP"⟩,
              .var ⟨"X86ISA", "AC"⟩,
              .var ⟨"X86ISA", "NXE"⟩,
              .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
              .var ⟨"X86ISA", "R-W-X"⟩,
              .var ⟨"X86ISA", "CPL"⟩,
              .var ⟨"X86ISA", "X86"⟩]))
          (RawArgs.ofList [
            .ite
              (.call ⟨"ACL2", "MEMBER-EQUAL"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "R-W-X"⟩,
                  .quote (.cons (.symbol ⟨"KEYWORD", "R"⟩) (.cons (.symbol ⟨"KEYWORD", "W"⟩) (.cons (.symbol ⟨"KEYWORD", "X"⟩) (.symbol ⟨"COMMON-LISP", "NIL"⟩))))]))
              (.var ⟨"X86ISA", "R-W-X"⟩)
              (.quote (.symbol ⟨"KEYWORD", "R"⟩)),
            .var ⟨"X86ISA", "CPL"⟩,
            .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
            .var ⟨"X86ISA", "NXE"⟩,
            .var ⟨"X86ISA", "AC"⟩,
            .var ⟨"X86ISA", "SMAP"⟩,
            .var ⟨"X86ISA", "SMEP"⟩,
            .var ⟨"X86ISA", "WP"⟩,
            .var ⟨"X86ISA", "LIN-ADDR"⟩,
            .var ⟨"X86ISA", "X86"⟩]))
        (RawArgs.ofList [
          .call ⟨"ACL2", "LOGEXT"⟩
            (RawArgs.ofList [
              .quote (.integer (48)),
              .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
                (RawArgs.ofList [
                  .quote (.integer (48)),
                  .var ⟨"X86ISA", "LIN-ADDR"⟩])]),
          .var ⟨"X86ISA", "X86"⟩,
          .var ⟨"X86ISA", "WP"⟩,
          .var ⟨"X86ISA", "SMEP"⟩,
          .var ⟨"X86ISA", "SMAP"⟩,
          .var ⟨"X86ISA", "AC"⟩,
          .var ⟨"X86ISA", "NXE"⟩,
          .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
          .var ⟨"X86ISA", "CPL"⟩,
          .var ⟨"X86ISA", "R-W-X"⟩]))
      (.call ⟨"COMMON-LISP", "CONS"⟩
        (RawArgs.ofList [
          .quote (.symbol ⟨"COMMON-LISP", "T"⟩),
          .call ⟨"COMMON-LISP", "CONS"⟩
            (RawArgs.ofList [
              .quote (.integer (0)),
              .call ⟨"COMMON-LISP", "CONS"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "X86"⟩,
                  .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])])))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "IA32E-LA-TO-PA-WITHOUT-TLB-INTERNAL"⟩),
      .var ⟨"X86ISA", "R-W-X"⟩,
      .var ⟨"X86ISA", "CPL"⟩,
      .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
      .var ⟨"X86ISA", "NXE"⟩,
      .var ⟨"X86ISA", "AC"⟩,
      .var ⟨"X86ISA", "SMAP"⟩,
      .var ⟨"X86ISA", "SMEP"⟩,
      .var ⟨"X86ISA", "WP"⟩,
      .var ⟨"X86ISA", "LIN-ADDR"⟩,
      .var ⟨"X86ISA", "X86"⟩])

def pdbFormals : List Name := [⟨"ACL2", "X"⟩]
def pdb : Raw :=
  .lambda [⟨"ACL2", "X"⟩]
    (.call ⟨"BITOPS", "PART-SELECT-WIDTH-LOW$INLINE"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "X"⟩,
        .quote (.integer (40)),
        .quote (.integer (12))]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "CR3BITS-FIX$INLINE"⟩
        (RawArgs.ofList [
          .var ⟨"ACL2", "X"⟩])])

def cr3FixFormals : List Name := [⟨"ACL2", "X"⟩]
def cr3Fix : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (64)),
      .var ⟨"ACL2", "X"⟩])

def observations : List (Object × Object × Object × Object × Object × Object × Object × Object × Object × Object × Object × Object × Object × Object × Object) := [
  (Object.integer (9), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (3), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))], Object.integer (1250999896491), Object.nil, Object.integer (1), Object.ofList [Object.nil, Object.integer (1), Object.ofList [Object.integer (9), Object.integer (1250999894016), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (3), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]]),
  (Object.integer (140737488355328), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.integer (3), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))], Object.integer (-1), Object.nil, Object.integer (3), Object.ofList [Object.nil, Object.integer (3), Object.ofList [Object.integer (-140737488355328), Object.integer (4503599627366400), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.integer (3), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]]),
  (Object.integer (281474976710663), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.integer (3), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))], Object.integer (18446744073709551615), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide)), Object.integer (19), Object.ofList [Object.truth, Object.integer (0), Object.ofList [Object.integer (7), Object.integer (4503599627366400), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.integer (3), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]]),
  (Object.rational (Rat.divInt (3) 2), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "UNKNOWN"⟩).get (by decide)), Object.integer (3), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.nil, Object.rational (Rat.divInt (3) 2), Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)), Object.ofList [Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "VALUE"⟩).get (by decide)), Object.ofList [Object.integer (0), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (3), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]]),
  (Object.integer (-1), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"ACL2", "R"⟩).get (by decide)), Object.integer (3), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.nil, Object.integer (4096), Object.integer (0), Object.integer (55), Object.ofList [Object.truth, Object.integer (0), Object.ofList [Object.integer (-1), Object.integer (4096), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (3), Object.cons (Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide)))]]),
  (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BARE"⟩).get (by decide)), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))], Object.integer (3), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]], Object.nil, Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.nil, Object.nil, Object.ofList [Object.nil, Object.nil, Object.ofList [Object.integer (0), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (3), Object.ofList [Object.ofList [Object.ofList [Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]]]]]]),
  (Object.integer (1), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide)), Object.integer (3), Object.nil, Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))], Object.integer (4096), Object.nil, Object.integer (1), Object.ofList [Object.truth, Object.integer (0), Object.nil]),
  (Object.integer (1), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.integer (3), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "R"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))], Object.integer (-1), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "FAULT"⟩).get (by decide)), Object.integer (11), Object.ofList [Object.truth, Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide))]),
  (Object.integer (1), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.integer (3), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]) (Object.integer (0))]], Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "W"⟩).get (by decide)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "X"⟩).get (by decide))], Object.integer (0), Object.nil, Object.integer (7), Object.ofList [Object.truth, Object.integer (0), Object.ofList [Object.ofList [Object.cons (Object.ofList [Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "APP-VIEW"⟩).get (by decide))]) (Object.integer (0))]]])]

end Silmaril.Logic.ACL2.X86Run.WithStep.NoTlbWalkBoundary.Source
