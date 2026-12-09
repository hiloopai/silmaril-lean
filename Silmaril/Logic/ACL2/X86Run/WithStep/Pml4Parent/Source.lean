-- Generated from the pinned complete ACL2 8.7 PML4 parent.
module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Source

open Translated

def outerScope : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "BASE-ADDR"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "X86"⟩]
def outerFormals : List Name := [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "BASE-ADDR"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "X86"⟩]
def outerActuals : RawArgs := RawArgs.ofList [
  .quote (.symbol ⟨"X86ISA", "IA32E-LA-TO-PA-PML4-TABLE"⟩),
  .var ⟨"X86ISA", "BASE-ADDR"⟩,
  .var ⟨"X86ISA", "CPL"⟩,
  .var ⟨"X86ISA", "R-W-X"⟩,
  .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
  .var ⟨"X86ISA", "NXE"⟩,
  .var ⟨"X86ISA", "AC"⟩,
  .var ⟨"X86ISA", "SMAP"⟩,
  .var ⟨"X86ISA", "SMEP"⟩,
  .var ⟨"X86ISA", "WP"⟩,
  .var ⟨"X86ISA", "LIN-ADDR"⟩,
  .var ⟨"X86ISA", "X86"⟩]

def linearScope : List Name := [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "BASE-ADDR"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "X86"⟩]
def linearFormals : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "BASE-ADDR"⟩]
def linearActuals : RawArgs := RawArgs.ofList [
  .call ⟨"ACL2", "LOGEXT"⟩
    (RawArgs.ofList [
      .quote (.integer (48)),
      .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
        (RawArgs.ofList [
          .quote (.integer (48)),
          .var ⟨"X86ISA", "LIN-ADDR"⟩])]),
  .var ⟨"X86ISA", "WP"⟩,
  .var ⟨"X86ISA", "SMEP"⟩,
  .var ⟨"X86ISA", "SMAP"⟩,
  .var ⟨"X86ISA", "AC"⟩,
  .var ⟨"X86ISA", "NXE"⟩,
  .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
  .var ⟨"X86ISA", "R-W-X"⟩,
  .var ⟨"X86ISA", "CPL"⟩,
  .var ⟨"X86ISA", "X86"⟩,
  .var ⟨"X86ISA", "BASE-ADDR"⟩]

def baseScope : List Name := [⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "BASE-ADDR"⟩]
def baseFormals : List Name := [⟨"X86ISA", "BASE-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "LIN-ADDR"⟩]
def baseActuals : RawArgs := RawArgs.ofList [
  .call ⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (0)),
      .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
        (RawArgs.ofList [
          .quote (.integer (52)),
          .var ⟨"X86ISA", "BASE-ADDR"⟩]),
      .quote (.integer (12)),
      .quote (.integer (0))]),
  .var ⟨"X86ISA", "X86"⟩,
  .var ⟨"X86ISA", "CPL"⟩,
  .var ⟨"X86ISA", "R-W-X"⟩,
  .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
  .var ⟨"X86ISA", "NXE"⟩,
  .var ⟨"X86ISA", "AC"⟩,
  .var ⟨"X86ISA", "SMAP"⟩,
  .var ⟨"X86ISA", "SMEP"⟩,
  .var ⟨"X86ISA", "WP"⟩,
  .var ⟨"X86ISA", "LIN-ADDR"⟩]

def addressScope : List Name := [⟨"X86ISA", "BASE-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "LIN-ADDR"⟩]
def addressFormals : List Name := [⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "X86"⟩]
def addressActuals : RawArgs := RawArgs.ofList [
  .call ⟨"X86ISA", "PML4-TABLE-ENTRY-ADDR$INLINE"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "LIN-ADDR"⟩,
      .var ⟨"X86ISA", "BASE-ADDR"⟩]),
  .var ⟨"X86ISA", "LIN-ADDR"⟩,
  .var ⟨"X86ISA", "WP"⟩,
  .var ⟨"X86ISA", "SMEP"⟩,
  .var ⟨"X86ISA", "SMAP"⟩,
  .var ⟨"X86ISA", "AC"⟩,
  .var ⟨"X86ISA", "NXE"⟩,
  .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
  .var ⟨"X86ISA", "R-W-X"⟩,
  .var ⟨"X86ISA", "CPL"⟩,
  .var ⟨"X86ISA", "X86"⟩]

def entryScope : List Name := [⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "X86"⟩]
def entryFormals : List Name := [⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "LIN-ADDR"⟩]
def entryActuals : RawArgs := RawArgs.ofList [
  .call ⟨"X86ISA", "RM-LOW-64"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
      .var ⟨"X86ISA", "X86"⟩]),
  .var ⟨"X86ISA", "X86"⟩,
  .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
  .var ⟨"X86ISA", "CPL"⟩,
  .var ⟨"X86ISA", "R-W-X"⟩,
  .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
  .var ⟨"X86ISA", "NXE"⟩,
  .var ⟨"X86ISA", "AC"⟩,
  .var ⟨"X86ISA", "SMAP"⟩,
  .var ⟨"X86ISA", "SMEP"⟩,
  .var ⟨"X86ISA", "WP"⟩,
  .var ⟨"X86ISA", "LIN-ADDR"⟩]

def remainderScope : List Name := [⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "LIN-ADDR"⟩]
def remainder : Raw := .lambda [⟨"X86ISA", "U/S-ALL"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "ENTRY"⟩]
    (.lambda [⟨"X86ISA", "R/W-ALL"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "U/S-ALL"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "ENTRY"⟩]
      (.lambda [⟨"X86ISA", "X/D-ALL"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "U/S-ALL"⟩, ⟨"X86ISA", "R/W-ALL"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "X86"⟩]
        (.lambda [⟨"X86ISA", "MARKING-VIEW?"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "X/D-ALL"⟩, ⟨"X86ISA", "R/W-ALL"⟩, ⟨"X86ISA", "U/S-ALL"⟩, ⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "LIN-ADDR"⟩]
          (.lambda [⟨"ACL2", "MV"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "U/S-ALL"⟩, ⟨"X86ISA", "R/W-ALL"⟩, ⟨"X86ISA", "X/D-ALL"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩]
            (.lambda [⟨"X86ISA", "FAULT-FLG"⟩, ⟨"X86ISA", "VAL"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "LIN-ADDR"⟩, ⟨"X86ISA", "U/S-ALL"⟩, ⟨"X86ISA", "R/W-ALL"⟩, ⟨"X86ISA", "X/D-ALL"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩]
              (.ite
                (.var ⟨"X86ISA", "FAULT-FLG"⟩)
                (.lambda [⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "VAL"⟩]
                  (.call ⟨"COMMON-LISP", "CONS"⟩
                    (RawArgs.ofList [
                      .quote (.symbol ⟨"X86ISA", "PAGE-FAULT"⟩),
                      .call ⟨"COMMON-LISP", "CONS"⟩
                        (RawArgs.ofList [
                          .var ⟨"X86ISA", "VAL"⟩,
                          .call ⟨"COMMON-LISP", "CONS"⟩
                            (RawArgs.ofList [
                              .var ⟨"X86ISA", "X86"⟩,
                              .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
                  (RawArgs.ofList [
                    .ite
                      (.ite
                        (.var ⟨"X86ISA", "MARKING-VIEW?"⟩)
                        (.call ⟨"COMMON-LISP", "EQUAL"⟩
                          (RawArgs.ofList [
                            .call ⟨"X86ISA", "PAGE-PRESENT"⟩
                              (RawArgs.ofList [
                                .var ⟨"X86ISA", "ENTRY"⟩]),
                            .quote (.integer (1))]))
                        (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)))
                      (.lambda [⟨"X86ISA", "ACCESSED"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩]
                        (.ite
                          (.call ⟨"COMMON-LISP", "EQUAL"⟩
                            (RawArgs.ofList [
                              .var ⟨"X86ISA", "ACCESSED"⟩,
                              .quote (.integer (0))]))
                          (.call ⟨"X86ISA", "WM-LOW-64"⟩
                            (RawArgs.ofList [
                              .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
                              .call ⟨"X86ISA", "SET-ACCESSED-BIT"⟩
                                (RawArgs.ofList [
                                  .var ⟨"X86ISA", "ENTRY"⟩]),
                              .var ⟨"X86ISA", "X86"⟩]))
                          (.var ⟨"X86ISA", "X86"⟩))
                        (RawArgs.ofList [
                          .call ⟨"X86ISA", "ACCESSED-BIT"⟩
                            (RawArgs.ofList [
                              .var ⟨"X86ISA", "ENTRY"⟩]),
                          .var ⟨"X86ISA", "X86"⟩,
                          .var ⟨"X86ISA", "ENTRY"⟩,
                          .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩]))
                      (.var ⟨"X86ISA", "X86"⟩),
                    .var ⟨"X86ISA", "VAL"⟩]))
                (.lambda [⟨"X86ISA", "PAGE-DIR-PTR-TABLE-BASE-ADDR"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "X/D-ALL"⟩, ⟨"X86ISA", "R/W-ALL"⟩, ⟨"X86ISA", "U/S-ALL"⟩, ⟨"X86ISA", "LIN-ADDR"⟩]
                  (.lambda [⟨"ACL2", "MV"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩]
                    (.lambda [⟨"X86ISA", "FLAG"⟩, ⟨"ACL2", "(THE (UNSIGNED-BYTE 52) P-ADDR)"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩]
                      (.lambda [⟨"X86ISA", "P-ADDR"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩, ⟨"X86ISA", "FLAG"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩]
                        (.lambda [⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "FLAG"⟩, ⟨"X86ISA", "P-ADDR"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "MARKING-VIEW?"⟩]
                          (.lambda [⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "P-ADDR"⟩, ⟨"X86ISA", "FLAG"⟩]
                            (.ite
                              (.var ⟨"X86ISA", "FLAG"⟩)
                              (.call ⟨"COMMON-LISP", "CONS"⟩
                                (RawArgs.ofList [
                                  .var ⟨"X86ISA", "FLAG"⟩,
                                  .call ⟨"COMMON-LISP", "CONS"⟩
                                    (RawArgs.ofList [
                                      .quote (.integer (0)),
                                      .call ⟨"COMMON-LISP", "CONS"⟩
                                        (RawArgs.ofList [
                                          .var ⟨"X86ISA", "X86"⟩,
                                          .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])]))
                              (.call ⟨"COMMON-LISP", "CONS"⟩
                                (RawArgs.ofList [
                                  .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩),
                                  .call ⟨"COMMON-LISP", "CONS"⟩
                                    (RawArgs.ofList [
                                      .var ⟨"X86ISA", "P-ADDR"⟩,
                                      .call ⟨"COMMON-LISP", "CONS"⟩
                                        (RawArgs.ofList [
                                          .var ⟨"X86ISA", "X86"⟩,
                                          .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)])])])))
                            (RawArgs.ofList [
                              .ite
                                (.var ⟨"X86ISA", "MARKING-VIEW?"⟩)
                                (.lambda [⟨"X86ISA", "ACCESSED"⟩, ⟨"X86ISA", "X86"⟩, ⟨"X86ISA", "ENTRY"⟩, ⟨"X86ISA", "P-ENTRY-ADDR"⟩]
                                  (.ite
                                    (.call ⟨"COMMON-LISP", "EQUAL"⟩
                                      (RawArgs.ofList [
                                        .var ⟨"X86ISA", "ACCESSED"⟩,
                                        .quote (.integer (0))]))
                                    (.call ⟨"X86ISA", "WM-LOW-64"⟩
                                      (RawArgs.ofList [
                                        .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
                                        .call ⟨"X86ISA", "SET-ACCESSED-BIT"⟩
                                          (RawArgs.ofList [
                                            .var ⟨"X86ISA", "ENTRY"⟩]),
                                        .var ⟨"X86ISA", "X86"⟩]))
                                    (.var ⟨"X86ISA", "X86"⟩))
                                  (RawArgs.ofList [
                                    .call ⟨"X86ISA", "ACCESSED-BIT"⟩
                                      (RawArgs.ofList [
                                        .var ⟨"X86ISA", "ENTRY"⟩]),
                                    .var ⟨"X86ISA", "X86"⟩,
                                    .var ⟨"X86ISA", "ENTRY"⟩,
                                    .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩]))
                                (.var ⟨"X86ISA", "X86"⟩),
                              .var ⟨"X86ISA", "P-ADDR"⟩,
                              .var ⟨"X86ISA", "FLAG"⟩]))
                          (RawArgs.ofList [
                            .call ⟨"X86ISA", "RM-LOW-64"⟩
                              (RawArgs.ofList [
                                .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
                                .var ⟨"X86ISA", "X86"⟩]),
                            .var ⟨"X86ISA", "FLAG"⟩,
                            .var ⟨"X86ISA", "P-ADDR"⟩,
                            .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
                            .var ⟨"X86ISA", "X86"⟩,
                            .var ⟨"X86ISA", "MARKING-VIEW?"⟩]))
                        (RawArgs.ofList [
                          .var ⟨"ACL2", "(THE (UNSIGNED-BYTE 52) P-ADDR)"⟩,
                          .var ⟨"X86ISA", "MARKING-VIEW?"⟩,
                          .var ⟨"X86ISA", "FLAG"⟩,
                          .var ⟨"X86ISA", "X86"⟩,
                          .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩]))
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
                            .var ⟨"ACL2", "MV"⟩]),
                        .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
                        .var ⟨"X86ISA", "MARKING-VIEW?"⟩]))
                    (RawArgs.ofList [
                      .call ⟨"X86ISA", "IA32E-LA-TO-PA-PAGE-DIR-PTR-TABLE"⟩
                        (RawArgs.ofList [
                          .var ⟨"X86ISA", "LIN-ADDR"⟩,
                          .var ⟨"X86ISA", "PAGE-DIR-PTR-TABLE-BASE-ADDR"⟩,
                          .var ⟨"X86ISA", "U/S-ALL"⟩,
                          .var ⟨"X86ISA", "R/W-ALL"⟩,
                          .var ⟨"X86ISA", "X/D-ALL"⟩,
                          .var ⟨"X86ISA", "WP"⟩,
                          .var ⟨"X86ISA", "SMEP"⟩,
                          .var ⟨"X86ISA", "SMAP"⟩,
                          .var ⟨"X86ISA", "AC"⟩,
                          .var ⟨"X86ISA", "NXE"⟩,
                          .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
                          .var ⟨"X86ISA", "R-W-X"⟩,
                          .var ⟨"X86ISA", "CPL"⟩,
                          .var ⟨"X86ISA", "X86"⟩]),
                      .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
                      .var ⟨"X86ISA", "MARKING-VIEW?"⟩]))
                  (RawArgs.ofList [
                    .call ⟨"COMMON-LISP", "ASH"⟩
                      (RawArgs.ofList [
                        .call ⟨"X86ISA", "IA32E-PML4EBITS->PDPT$INLINE"⟩
                          (RawArgs.ofList [
                            .var ⟨"X86ISA", "ENTRY"⟩]),
                        .quote (.integer (12))]),
                    .var ⟨"X86ISA", "MARKING-VIEW?"⟩,
                    .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
                    .var ⟨"X86ISA", "X86"⟩,
                    .var ⟨"X86ISA", "CPL"⟩,
                    .var ⟨"X86ISA", "R-W-X"⟩,
                    .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
                    .var ⟨"X86ISA", "NXE"⟩,
                    .var ⟨"X86ISA", "AC"⟩,
                    .var ⟨"X86ISA", "SMAP"⟩,
                    .var ⟨"X86ISA", "SMEP"⟩,
                    .var ⟨"X86ISA", "WP"⟩,
                    .var ⟨"X86ISA", "X/D-ALL"⟩,
                    .var ⟨"X86ISA", "R/W-ALL"⟩,
                    .var ⟨"X86ISA", "U/S-ALL"⟩,
                    .var ⟨"X86ISA", "LIN-ADDR"⟩])))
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
                    .var ⟨"ACL2", "MV"⟩]),
                .var ⟨"X86ISA", "LIN-ADDR"⟩,
                .var ⟨"X86ISA", "U/S-ALL"⟩,
                .var ⟨"X86ISA", "R/W-ALL"⟩,
                .var ⟨"X86ISA", "X/D-ALL"⟩,
                .var ⟨"X86ISA", "WP"⟩,
                .var ⟨"X86ISA", "SMEP"⟩,
                .var ⟨"X86ISA", "SMAP"⟩,
                .var ⟨"X86ISA", "AC"⟩,
                .var ⟨"X86ISA", "NXE"⟩,
                .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
                .var ⟨"X86ISA", "R-W-X"⟩,
                .var ⟨"X86ISA", "CPL"⟩,
                .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
                .var ⟨"X86ISA", "ENTRY"⟩,
                .var ⟨"X86ISA", "MARKING-VIEW?"⟩]))
            (RawArgs.ofList [
              .call ⟨"X86ISA", "PAGING-ENTRY-NO-PAGE-FAULT-P"⟩
                (RawArgs.ofList [
                  .quote (.integer (3)),
                  .var ⟨"X86ISA", "LIN-ADDR"⟩,
                  .var ⟨"X86ISA", "ENTRY"⟩,
                  .var ⟨"X86ISA", "U/S-ALL"⟩,
                  .var ⟨"X86ISA", "R/W-ALL"⟩,
                  .var ⟨"X86ISA", "X/D-ALL"⟩,
                  .var ⟨"X86ISA", "WP"⟩,
                  .var ⟨"X86ISA", "SMEP"⟩,
                  .var ⟨"X86ISA", "SMAP"⟩,
                  .var ⟨"X86ISA", "AC"⟩,
                  .var ⟨"X86ISA", "NXE"⟩,
                  .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
                  .var ⟨"X86ISA", "R-W-X"⟩,
                  .var ⟨"X86ISA", "CPL"⟩,
                  .var ⟨"X86ISA", "X86"⟩]),
              .var ⟨"X86ISA", "LIN-ADDR"⟩,
              .var ⟨"X86ISA", "U/S-ALL"⟩,
              .var ⟨"X86ISA", "R/W-ALL"⟩,
              .var ⟨"X86ISA", "X/D-ALL"⟩,
              .var ⟨"X86ISA", "WP"⟩,
              .var ⟨"X86ISA", "SMEP"⟩,
              .var ⟨"X86ISA", "SMAP"⟩,
              .var ⟨"X86ISA", "AC"⟩,
              .var ⟨"X86ISA", "NXE"⟩,
              .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
              .var ⟨"X86ISA", "R-W-X"⟩,
              .var ⟨"X86ISA", "CPL"⟩,
              .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
              .var ⟨"X86ISA", "ENTRY"⟩,
              .var ⟨"X86ISA", "MARKING-VIEW?"⟩]))
          (RawArgs.ofList [
            .call ⟨"X86ISA", "MARKING-VIEW"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "X86"⟩]),
            .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
            .var ⟨"X86ISA", "X86"⟩,
            .var ⟨"X86ISA", "CPL"⟩,
            .var ⟨"X86ISA", "R-W-X"⟩,
            .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
            .var ⟨"X86ISA", "NXE"⟩,
            .var ⟨"X86ISA", "AC"⟩,
            .var ⟨"X86ISA", "SMAP"⟩,
            .var ⟨"X86ISA", "SMEP"⟩,
            .var ⟨"X86ISA", "WP"⟩,
            .var ⟨"X86ISA", "X/D-ALL"⟩,
            .var ⟨"X86ISA", "R/W-ALL"⟩,
            .var ⟨"X86ISA", "U/S-ALL"⟩,
            .var ⟨"X86ISA", "ENTRY"⟩,
            .var ⟨"X86ISA", "LIN-ADDR"⟩]))
        (RawArgs.ofList [
          .call ⟨"X86ISA", "PAGE-EXECUTE-DISABLE"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "ENTRY"⟩]),
          .var ⟨"X86ISA", "LIN-ADDR"⟩,
          .var ⟨"X86ISA", "ENTRY"⟩,
          .var ⟨"X86ISA", "U/S-ALL"⟩,
          .var ⟨"X86ISA", "R/W-ALL"⟩,
          .var ⟨"X86ISA", "WP"⟩,
          .var ⟨"X86ISA", "SMEP"⟩,
          .var ⟨"X86ISA", "SMAP"⟩,
          .var ⟨"X86ISA", "AC"⟩,
          .var ⟨"X86ISA", "NXE"⟩,
          .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
          .var ⟨"X86ISA", "R-W-X"⟩,
          .var ⟨"X86ISA", "CPL"⟩,
          .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
          .var ⟨"X86ISA", "X86"⟩]))
      (RawArgs.ofList [
        .call ⟨"X86ISA", "PAGE-READ-WRITE"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "ENTRY"⟩]),
        .var ⟨"X86ISA", "X86"⟩,
        .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
        .var ⟨"X86ISA", "CPL"⟩,
        .var ⟨"X86ISA", "R-W-X"⟩,
        .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
        .var ⟨"X86ISA", "NXE"⟩,
        .var ⟨"X86ISA", "AC"⟩,
        .var ⟨"X86ISA", "SMAP"⟩,
        .var ⟨"X86ISA", "SMEP"⟩,
        .var ⟨"X86ISA", "WP"⟩,
        .var ⟨"X86ISA", "U/S-ALL"⟩,
        .var ⟨"X86ISA", "LIN-ADDR"⟩,
        .var ⟨"X86ISA", "ENTRY"⟩]))
    (RawArgs.ofList [
      .call ⟨"X86ISA", "PAGE-USER-SUPERVISOR"⟩
        (RawArgs.ofList [
          .var ⟨"X86ISA", "ENTRY"⟩]),
      .var ⟨"X86ISA", "LIN-ADDR"⟩,
      .var ⟨"X86ISA", "WP"⟩,
      .var ⟨"X86ISA", "SMEP"⟩,
      .var ⟨"X86ISA", "SMAP"⟩,
      .var ⟨"X86ISA", "AC"⟩,
      .var ⟨"X86ISA", "NXE"⟩,
      .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
      .var ⟨"X86ISA", "R-W-X"⟩,
      .var ⟨"X86ISA", "CPL"⟩,
      .var ⟨"X86ISA", "P-ENTRY-ADDR"⟩,
      .var ⟨"X86ISA", "X86"⟩,
      .var ⟨"X86ISA", "ENTRY"⟩])

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Source
