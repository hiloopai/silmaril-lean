-- Generated from the pinned TLB key constructor fixture.
module

public import Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Defs
public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Source

open Standard Translated

def fastFormals : List Name := [⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "VPN"⟩]
def fast : Raw :=
  .call ⟨"X86ISA", "TLB-KEY"⟩
    (RawArgs.ofList [
      .var ⟨"X86ISA", "WP"⟩,
      .var ⟨"X86ISA", "SMEP"⟩,
      .var ⟨"X86ISA", "SMAP"⟩,
      .var ⟨"X86ISA", "AC"⟩,
      .var ⟨"X86ISA", "NXE"⟩,
      .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
      .var ⟨"X86ISA", "R-W-X"⟩,
      .var ⟨"X86ISA", "CPL"⟩,
      .var ⟨"X86ISA", "VPN"⟩])

def keyFormals : List Name := [⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "VPN"⟩]
def key : Raw :=
  .lambda [⟨"ACL2", "__FUNCTION__"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "VPN"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "WP"⟩]
    (.lambda [⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "VPN"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMEP"⟩]
      (.lambda [⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "VPN"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "SMAP"⟩]
        (.lambda [⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "VPN"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "AC"⟩]
          (.lambda [⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "VPN"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "NXE"⟩]
            (.lambda [⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "VPN"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩]
              (.lambda [⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "VPN"⟩, ⟨"X86ISA", "R-W-X"⟩]
                (.lambda [⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "VPN"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "CPL"⟩]
                  (.lambda [⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "WP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "VPN"⟩]
                    (.lambda [⟨"X86ISA", "VPN"⟩, ⟨"X86ISA", "CPL"⟩, ⟨"X86ISA", "R-W-X"⟩, ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩, ⟨"X86ISA", "NXE"⟩, ⟨"X86ISA", "AC"⟩, ⟨"X86ISA", "SMAP"⟩, ⟨"X86ISA", "SMEP"⟩, ⟨"X86ISA", "WP"⟩]
                      (.call ⟨"ACL2", "LOGAPP"⟩
                        (RawArgs.ofList [
                          .quote (.integer (1)),
                          .var ⟨"X86ISA", "WP"⟩,
                          .call ⟨"ACL2", "LOGAPP"⟩
                            (RawArgs.ofList [
                              .quote (.integer (1)),
                              .var ⟨"X86ISA", "SMEP"⟩,
                              .call ⟨"ACL2", "LOGAPP"⟩
                                (RawArgs.ofList [
                                  .quote (.integer (1)),
                                  .var ⟨"X86ISA", "SMAP"⟩,
                                  .call ⟨"ACL2", "LOGAPP"⟩
                                    (RawArgs.ofList [
                                      .quote (.integer (1)),
                                      .var ⟨"X86ISA", "AC"⟩,
                                      .call ⟨"ACL2", "LOGAPP"⟩
                                        (RawArgs.ofList [
                                          .quote (.integer (1)),
                                          .var ⟨"X86ISA", "NXE"⟩,
                                          .call ⟨"ACL2", "LOGAPP"⟩
                                            (RawArgs.ofList [
                                              .quote (.integer (1)),
                                              .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
                                              .call ⟨"ACL2", "LOGAPP"⟩
                                                (RawArgs.ofList [
                                                  .quote (.integer (2)),
                                                  .var ⟨"X86ISA", "R-W-X"⟩,
                                                  .call ⟨"ACL2", "LOGAPP"⟩
                                                    (RawArgs.ofList [
                                                      .quote (.integer (2)),
                                                      .var ⟨"X86ISA", "CPL"⟩,
                                                      .var ⟨"X86ISA", "VPN"⟩])])])])])])])]))
                      (RawArgs.ofList [
                        .call ⟨"X86ISA", "36BITS-FIX"⟩
                          (RawArgs.ofList [
                            .var ⟨"X86ISA", "VPN"⟩]),
                        .var ⟨"X86ISA", "CPL"⟩,
                        .var ⟨"X86ISA", "R-W-X"⟩,
                        .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
                        .var ⟨"X86ISA", "NXE"⟩,
                        .var ⟨"X86ISA", "AC"⟩,
                        .var ⟨"X86ISA", "SMAP"⟩,
                        .var ⟨"X86ISA", "SMEP"⟩,
                        .var ⟨"X86ISA", "WP"⟩]))
                    (RawArgs.ofList [
                      .call ⟨"X86ISA", "2BITS-FIX"⟩
                        (RawArgs.ofList [
                          .var ⟨"X86ISA", "CPL"⟩]),
                      .var ⟨"X86ISA", "WP"⟩,
                      .var ⟨"X86ISA", "SMEP"⟩,
                      .var ⟨"X86ISA", "SMAP"⟩,
                      .var ⟨"X86ISA", "AC"⟩,
                      .var ⟨"X86ISA", "NXE"⟩,
                      .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
                      .var ⟨"X86ISA", "R-W-X"⟩,
                      .var ⟨"X86ISA", "VPN"⟩]))
                  (RawArgs.ofList [
                    .call ⟨"X86ISA", "2BITS-FIX"⟩
                      (RawArgs.ofList [
                        .var ⟨"X86ISA", "R-W-X"⟩]),
                    .var ⟨"X86ISA", "VPN"⟩,
                    .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
                    .var ⟨"X86ISA", "NXE"⟩,
                    .var ⟨"X86ISA", "AC"⟩,
                    .var ⟨"X86ISA", "SMAP"⟩,
                    .var ⟨"X86ISA", "SMEP"⟩,
                    .var ⟨"X86ISA", "WP"⟩,
                    .var ⟨"X86ISA", "CPL"⟩]))
                (RawArgs.ofList [
                  .call ⟨"ACL2", "BFIX$INLINE"⟩
                    (RawArgs.ofList [
                      .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩]),
                  .var ⟨"X86ISA", "CPL"⟩,
                  .var ⟨"X86ISA", "WP"⟩,
                  .var ⟨"X86ISA", "SMEP"⟩,
                  .var ⟨"X86ISA", "SMAP"⟩,
                  .var ⟨"X86ISA", "AC"⟩,
                  .var ⟨"X86ISA", "NXE"⟩,
                  .var ⟨"X86ISA", "VPN"⟩,
                  .var ⟨"X86ISA", "R-W-X"⟩]))
              (RawArgs.ofList [
                .call ⟨"ACL2", "BFIX$INLINE"⟩
                  (RawArgs.ofList [
                    .var ⟨"X86ISA", "NXE"⟩]),
                .var ⟨"X86ISA", "R-W-X"⟩,
                .var ⟨"X86ISA", "VPN"⟩,
                .var ⟨"X86ISA", "AC"⟩,
                .var ⟨"X86ISA", "SMAP"⟩,
                .var ⟨"X86ISA", "SMEP"⟩,
                .var ⟨"X86ISA", "WP"⟩,
                .var ⟨"X86ISA", "CPL"⟩,
                .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩]))
            (RawArgs.ofList [
              .call ⟨"ACL2", "BFIX$INLINE"⟩
                (RawArgs.ofList [
                  .var ⟨"X86ISA", "AC"⟩]),
              .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
              .var ⟨"X86ISA", "CPL"⟩,
              .var ⟨"X86ISA", "WP"⟩,
              .var ⟨"X86ISA", "SMEP"⟩,
              .var ⟨"X86ISA", "SMAP"⟩,
              .var ⟨"X86ISA", "VPN"⟩,
              .var ⟨"X86ISA", "R-W-X"⟩,
              .var ⟨"X86ISA", "NXE"⟩]))
          (RawArgs.ofList [
            .call ⟨"ACL2", "BFIX$INLINE"⟩
              (RawArgs.ofList [
                .var ⟨"X86ISA", "SMAP"⟩]),
            .var ⟨"X86ISA", "NXE"⟩,
            .var ⟨"X86ISA", "R-W-X"⟩,
            .var ⟨"X86ISA", "VPN"⟩,
            .var ⟨"X86ISA", "SMEP"⟩,
            .var ⟨"X86ISA", "WP"⟩,
            .var ⟨"X86ISA", "CPL"⟩,
            .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
            .var ⟨"X86ISA", "AC"⟩]))
        (RawArgs.ofList [
          .call ⟨"ACL2", "BFIX$INLINE"⟩
            (RawArgs.ofList [
              .var ⟨"X86ISA", "SMEP"⟩]),
          .var ⟨"X86ISA", "AC"⟩,
          .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
          .var ⟨"X86ISA", "CPL"⟩,
          .var ⟨"X86ISA", "WP"⟩,
          .var ⟨"X86ISA", "VPN"⟩,
          .var ⟨"X86ISA", "R-W-X"⟩,
          .var ⟨"X86ISA", "NXE"⟩,
          .var ⟨"X86ISA", "SMAP"⟩]))
      (RawArgs.ofList [
        .call ⟨"ACL2", "BFIX$INLINE"⟩
          (RawArgs.ofList [
            .var ⟨"X86ISA", "WP"⟩]),
        .var ⟨"X86ISA", "SMAP"⟩,
        .var ⟨"X86ISA", "NXE"⟩,
        .var ⟨"X86ISA", "R-W-X"⟩,
        .var ⟨"X86ISA", "VPN"⟩,
        .var ⟨"X86ISA", "CPL"⟩,
        .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
        .var ⟨"X86ISA", "AC"⟩,
        .var ⟨"X86ISA", "SMEP"⟩]))
    (RawArgs.ofList [
      .quote (.symbol ⟨"X86ISA", "TLB-KEY"⟩),
      .var ⟨"X86ISA", "SMEP"⟩,
      .var ⟨"X86ISA", "AC"⟩,
      .var ⟨"X86ISA", "IMPLICIT-SUPERVISOR-ACCESS"⟩,
      .var ⟨"X86ISA", "CPL"⟩,
      .var ⟨"X86ISA", "VPN"⟩,
      .var ⟨"X86ISA", "R-W-X"⟩,
      .var ⟨"X86ISA", "NXE"⟩,
      .var ⟨"X86ISA", "SMAP"⟩,
      .var ⟨"X86ISA", "WP"⟩])

def bitFixFormals : List Name := [⟨"ACL2", "B"⟩]
def bitFix : Raw :=
  .ite
    (.call ⟨"COMMON-LISP", "EQL"⟩
      (RawArgs.ofList [
        .var ⟨"ACL2", "B"⟩,
        .quote (.integer (1))]))
    (.quote (.integer (1)))
    (.quote (.integer (0)))

def twoBitFixFormals : List Name := [⟨"ACL2", "X"⟩]
def twoBitFix : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (2)),
      .var ⟨"ACL2", "X"⟩])

def vpnFixFormals : List Name := [⟨"ACL2", "X"⟩]
def vpnFix : Raw :=
  .call ⟨"ACL2", "LOGHEAD$INLINE"⟩
    (RawArgs.ofList [
      .quote (.integer (36)),
      .var ⟨"ACL2", "X"⟩])

def observations : List (Fields × Object × Object) := [
  (⟨Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0)⟩, Object.integer (0), Object.integer (0)),
  (⟨Object.integer (1), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0)⟩, Object.integer (1), Object.integer (1)),
  (⟨Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0)⟩, Object.integer (2), Object.integer (2)),
  (⟨Object.integer (0), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0)⟩, Object.integer (4), Object.integer (4)),
  (⟨Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0)⟩, Object.integer (8), Object.integer (8)),
  (⟨Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0)⟩, Object.integer (16), Object.integer (16)),
  (⟨Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (0), Object.integer (0)⟩, Object.integer (32), Object.integer (32)),
  (⟨Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (0)⟩, Object.integer (64), Object.integer (64)),
  (⟨Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (1), Object.integer (0)⟩, Object.integer (256), Object.integer (256)),
  (⟨Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (0), Object.integer (1)⟩, Object.integer (1024), Object.integer (1024)),
  (⟨Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (1), Object.integer (2), Object.integer (3), Object.integer (68719476735)⟩, Object.integer (70368744177599), Object.integer (70368744177599)),
  (⟨Object.integer (-1), Object.integer (2), Object.nil, Object.truth, Object.rational (Rat.divInt (1) 2), Object.cons (Object.integer (1)) (Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "TAIL"⟩).get (by decide))), Object.integer (-1), Object.integer (-1), Object.integer (-1)⟩, Object.integer (70368744177600), Object.integer (70368744177600)),
  (⟨Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (1), Object.integer (0), Object.integer (5), Object.integer (6), Object.integer (68719476737)⟩, Object.integer (1621), Object.integer (1621)),
  (⟨Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "BAD"⟩).get (by decide)), Object.integer (-1), Object.integer (2), Object.integer (1), Object.integer (1), Object.integer (0), Object.rational (Rat.divInt (1) 2), Object.cons (Object.integer (2)) (Object.integer (3)), Object.symbol ((Symbol.ofName? ⟨"KEYWORD", "PAGE"⟩).get (by decide))⟩, Object.integer (24), Object.integer (24))]

end Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Source
