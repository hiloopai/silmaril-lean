module

public import Silmaril.Logic.Milawa.Level3.Schema.Defs

/-! Source-derived dispatcher data and fixed-shape recipes. -/

public section

namespace Silmaril.Milawa.Level5

def dispatcher : List (String × List String) :=
  [
    ("RW.EQTRACE-BLDR", ["X", "ATBL"]),
    ("RW.EQTRACE-CONTRADICTION-BLDR", ["X", "ATBL"]),
    ("CLAUSE.UPDATE-CLAUSE-BLDR", ["X"]),
    ("CLAUSE.UPDATE-CLAUSE-IFF-BLDR", ["X"]),
    ("CLAUSE.DISJOINED-UPDATE-CLAUSE-BLDR", ["X"]),
    ("BUILD.LAMBDA-PEQUAL-BY-ARGS", ["X", "ATBL"]),
    ("BUILD.DISJOINED-LAMBDA-PEQUAL-BY-ARGS", ["X", "ATBL"]),
    ("CLAUSE.AUX-SPLIT-NEGATIVE-1-BLDR", ["X", "ATBL"]),
    ("CLAUSE.AUX-SPLIT-NEGATIVE-2-BLDR", ["X", "ATBL"]),
    ("RW.IFF-IMPLIES-EQUAL-IF-SPECIALCASE-NIL-BLDR", ["X", "ATBL"]),
    ("RW.IFF-IMPLIES-IFF-IF-SPECIALCASE-NIL-BLDR", ["X", "ATBL"]),
    ("RW.IFF-IMPLIES-EQUAL-IF-SPECIALCASE-T-BLDR", ["X", "ATBL"]),
    ("RW.IFF-IMPLIES-IFF-IF-SPECIALCASE-T-BLDR", ["X", "ATBL"]),
    ("RW.DISJOINED-IFF-IMPLIES-EQUAL-IF-SPECIALCASE-NIL-BLDR", ["X", "ATBL"]),
    ("RW.DISJOINED-IFF-IMPLIES-IFF-IF-SPECIALCASE-NIL-BLDR", ["X", "ATBL"]),
    ("RW.DISJOINED-IFF-IMPLIES-EQUAL-IF-SPECIALCASE-T-BLDR", ["X", "ATBL"]),
    ("RW.DISJOINED-IFF-IMPLIES-IFF-IF-SPECIALCASE-T-BLDR", ["X", "ATBL"]),
    ("RW.IFF-IMPLIES-EQUAL-IF-BLDR", ["X", "ATBL"]),
    ("RW.IFF-IMPLIES-IFF-IF-BLDR", ["X", "ATBL"]),
    ("RW.EQUAL-OF-IF-X-Y-Y-BLDR", ["X", "ATBL"]),
    ("RW.IFF-OF-IF-X-Y-Y-BLDR", ["X", "ATBL"]),
    ("RW.DISJOINED-IFF-IMPLIES-EQUAL-IF-BLDR", ["X", "ATBL"]),
    ("RW.DISJOINED-IFF-IMPLIES-IFF-IF-BLDR", ["X", "ATBL"]),
    ("RW.DISJOINED-EQUAL-OF-IF-X-Y-Y-BLDR", ["X", "ATBL"]),
    ("RW.DISJOINED-IFF-OF-IF-X-Y-Y-BLDR", ["X", "ATBL"])
  ]

def generatedSchemas : List Level3.Schema :=
  [
  ⟨"CLAUSE.AUX-SPLIT-NEGATIVE-1-BLDR-LEMMA-1", (.or (.or (.hole "P") (.hole "Q")) (.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL")))))),
    [(.or (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.or (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL"))))) (.hole "P"))) (.hole "Q")), (.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.or (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL"))))) (.hole "P"))) (.hole "Q"))], [], [], [],
    [
      ⟨(.or (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.or (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL"))))) (.hole "P"))) (.hole "Q")), .reuse 0⟩,
      ⟨(.or (.or (.hole "P") (.hole "Q")) (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL"))))))), .step "CLAUSE.AUX-SPLIT-TWIDDLE2" [2] none⟩,
      ⟨(.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.or (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL"))))) (.hole "P"))) (.hole "Q")), .reuse 1⟩,
      ⟨(.or (.or (.hole "P") (.hole "Q")) (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL"))))))), .step "CLAUSE.AUX-SPLIT-TWIDDLE2" [4] none⟩,
      ⟨(.or (.or (.hole "P") (.hole "Q")) (.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL")))))), .step "CLAUSE.DISJOINED-AUX-SPLIT-NEGATIVE-BLDR" [3, 5] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-SPLIT-NEGATIVE-1-BLDR-LEMMA-2", (.or (.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")),
    [(.or (.or (.hole "P") (.hole "Q")) (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL")))))), (.equal (.hole "T1") (.call "NOT" [(.hole "A")]))], [], [], [],
    [
      ⟨(.or (.or (.hole "P") (.hole "Q")) (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL")))))), .reuse 0⟩,
      ⟨(.equal (.hole "T1") (.call "NOT" [(.hole "A")])), .reuse 1⟩,
      ⟨(.or (.or (.hole "P") (.hole "Q")) (.equal (.hole "T1") (.call "NOT" [(.hole "A")]))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.or (.hole "P") (.hole "Q")) (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-SUBSTITUTE-INTO-NOT-PEQUAL" [2, 4] none⟩,
      ⟨(.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.or (.hole "P") (.hole "Q"))), .step "BUILD.COMMUTE-OR" [5] none⟩,
      ⟨(.or (.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")), .step "BUILD.ASSOCIATIVITY" [6] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-SPLIT-NEGATIVE-1-BLDR", (.or (.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")),
    [(.or (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.or (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL"))))) (.hole "P"))) (.hole "Q")), (.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.or (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL"))))) (.hole "P"))) (.hole "Q")), (.equal (.hole "T1") (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]))], [], [], [],
    [
      ⟨(.or (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.or (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL"))))) (.hole "P"))) (.hole "Q")), .reuse 0⟩,
      ⟨(.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.or (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL"))))) (.hole "P"))) (.hole "Q")), .reuse 1⟩,
      ⟨(.or (.or (.hole "P") (.hole "Q")) (.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL")))))), .step "CLAUSE.AUX-SPLIT-NEGATIVE-1-BLDR-LEMMA-1" [3, 4] none⟩,
      ⟨(.equal (.hole "T1") (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])])), .reuse 2⟩,
      ⟨(.or (.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")), .step "CLAUSE.AUX-SPLIT-NEGATIVE-1-BLDR-LEMMA-2" [5, 6] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-SPLIT-NEGATIVE-2-BLDR-LEMMA-1", (.or (.hole "P") (.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL")))))),
    [(.or (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL")))))) (.hole "P")), (.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL")))))) (.hole "P"))], [], [], [],
    [
      ⟨(.or (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL")))))) (.hole "P")), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.COMMUTE-OR" [2] none⟩,
      ⟨(.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL")))))) (.hole "P")), .reuse 1⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.COMMUTE-OR" [4] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL")))))), .step "CLAUSE.DISJOINED-AUX-SPLIT-NEGATIVE-BLDR" [3, 5] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-SPLIT-NEGATIVE-2-BLDR-LEMMA-2", (.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "P")),
    [(.equal (.hole "T1") (.call "NOT" [(.hole "A")])), (.or (.hole "P") (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))))], [], [], [],
    [
      ⟨(.equal (.hole "T1") (.call "NOT" [(.hole "A")])), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.hole "T1") (.call "NOT" [(.hole "A")]))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL")))))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-SUBSTITUTE-INTO-NOT-PEQUAL" [4, 3] none⟩,
      ⟨(.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "P")), .step "BUILD.COMMUTE-OR" [5] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-SPLIT-NEGATIVE-2-BLDR", (.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "P")),
    [(.or (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL")))))) (.hole "P")), (.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL")))))) (.hole "P")), (.equal (.hole "T1") (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]))], [], [], [],
    [
      ⟨(.or (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL")))))) (.hole "P")), .reuse 0⟩,
      ⟨(.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL")))))) (.hole "P")), .reuse 1⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL")))))), .step "CLAUSE.AUX-SPLIT-NEGATIVE-2-BLDR-LEMMA-1" [3, 4] none⟩,
      ⟨(.equal (.hole "T1") (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])])), .reuse 2⟩,
      ⟨(.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "P")), .step "CLAUSE.AUX-SPLIT-NEGATIVE-2-BLDR-LEMMA-2" [6, 5] none⟩
    ]⟩,
  ⟨"RW.TWO-MODUS-PONENS", (.hole "C"),
    [(.hole "A"), (.hole "B"), (.or (.neg (.hole "A")) (.or (.neg (.hole "B")) (.hole "C")))], [], [], [],
    [
      ⟨(.or (.neg (.hole "A")) (.or (.neg (.hole "B")) (.hole "C"))), .reuse 2⟩,
      ⟨(.hole "A"), .reuse 0⟩,
      ⟨(.or (.neg (.hole "B")) (.hole "C")), .step "BUILD.MODUS-PONENS" [4, 3] none⟩,
      ⟨(.hole "B"), .reuse 1⟩,
      ⟨(.hole "C"), .step "BUILD.MODUS-PONENS" [6, 5] none⟩
    ]⟩,
  ⟨"RW.IFF-IMPLIES-EQUAL-IF-SPECIALCASE-NIL-BLDR", (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "C2")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "IFF" [(.hole "A1"), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T")))), (.equal (.call "EQUAL" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T"))))], [(.hole "B1")], [], [],
    [
      ⟨(.equal (.call "IFF" [(.hole "A1"), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T")))), .reuse 1⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "EQUAL" [(.literal (.var "Z1")), (.literal (.var "Z2"))]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y1")), (.literal (.var "Z1"))]), (.literal (.var "Z2"))]) (.literal (.quote (.symbol "T")))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "EQUAL" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "C2")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.INSTANTIATION" [4] (some [("X1", (.hole "A1")), ("Y1", (.hole "B1")), ("Z1", (.hole "C1")), ("Z2", (.hole "C2"))])⟩,
      ⟨(.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "C2")]) (.literal (.quote (.symbol "T")))), .step "RW.TWO-MODUS-PONENS" [2, 3, 5] none⟩
    ]⟩,
  ⟨"RW.IFF-IMPLIES-IFF-IF-SPECIALCASE-NIL-BLDR", (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "C2")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "IFF" [(.hole "A1"), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T")))), (.equal (.call "IFF" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T"))))], [(.hole "B1")], [], [],
    [
      ⟨(.equal (.call "IFF" [(.hole "A1"), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.equal (.call "IFF" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T")))), .reuse 1⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "IFF" [(.literal (.var "Z1")), (.literal (.var "Z2"))]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y1")), (.literal (.var "Z1"))]), (.literal (.var "Z2"))]) (.literal (.quote (.symbol "T")))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "IFF" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "C2")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.INSTANTIATION" [4] (some [("X1", (.hole "A1")), ("Y1", (.hole "B1")), ("Z1", (.hole "C1")), ("Z2", (.hole "C2"))])⟩,
      ⟨(.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "C2")]) (.literal (.quote (.symbol "T")))), .step "RW.TWO-MODUS-PONENS" [2, 3, 5] none⟩
    ]⟩,
  ⟨"RW.MP-MP2-MP", (.hole "D"),
    [(.hole "A"), (.neg (.hole "B")), (.hole "C"), (.or (.neg (.hole "A")) (.or (.hole "B") (.or (.neg (.hole "C")) (.hole "D"))))], [], [], [],
    [
      ⟨(.or (.neg (.hole "A")) (.or (.hole "B") (.or (.neg (.hole "C")) (.hole "D")))), .reuse 3⟩,
      ⟨(.hole "A"), .reuse 0⟩,
      ⟨(.or (.hole "B") (.or (.neg (.hole "C")) (.hole "D"))), .step "BUILD.MODUS-PONENS" [5, 4] none⟩,
      ⟨(.neg (.hole "B")), .reuse 1⟩,
      ⟨(.or (.neg (.hole "C")) (.hole "D")), .step "BUILD.MODUS-PONENS-2" [7, 6] none⟩,
      ⟨(.hole "C"), .reuse 2⟩,
      ⟨(.hole "D"), .step "BUILD.MODUS-PONENS" [9, 8] none⟩
    ]⟩,
  ⟨"RW.IFF-IMPLIES-EQUAL-IF-SPECIALCASE-T-BLDR", (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "B2")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T")))), (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))), (.equal (.call "EQUAL" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T"))))], [(.hole "C1")], [], [],
    [
      ⟨(.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))), .reuse 1⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T")))), .reuse 2⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.var "X2"))]) (.literal (.quote (.symbol "T"))))) (.or (.equal (.literal (.var "X2")) (.literal (.quote (.symbol "NIL")))) (.or (.neg (.equal (.call "EQUAL" [(.literal (.var "Y1")), (.literal (.var "Y2"))]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y1")), (.literal (.var "Z1"))]), (.literal (.var "Y2"))]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))) (.or (.equal (.hole "A2") (.literal (.quote (.symbol "NIL")))) (.or (.neg (.equal (.call "EQUAL" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "B2")]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.INSTANTIATION" [6] (some [("X1", (.hole "A1")), ("X2", (.hole "A2")), ("Y1", (.hole "B1")), ("Y2", (.hole "B2")), ("Z1", (.hole "C1"))])⟩,
      ⟨(.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "B2")]) (.literal (.quote (.symbol "T")))), .step "RW.MP-MP2-MP" [3, 4, 5, 7] none⟩
    ]⟩,
  ⟨"RW.IFF-IMPLIES-IFF-IF-SPECIALCASE-T-BLDR", (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "B2")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T")))), (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))), (.equal (.call "IFF" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T"))))], [(.hole "C1")], [], [],
    [
      ⟨(.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))), .reuse 1⟩,
      ⟨(.equal (.call "IFF" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T")))), .reuse 2⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.var "X2"))]) (.literal (.quote (.symbol "T"))))) (.or (.equal (.literal (.var "X2")) (.literal (.quote (.symbol "NIL")))) (.or (.neg (.equal (.call "IFF" [(.literal (.var "Y1")), (.literal (.var "Y2"))]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y1")), (.literal (.var "Z1"))]), (.literal (.var "Y2"))]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))) (.or (.equal (.hole "A2") (.literal (.quote (.symbol "NIL")))) (.or (.neg (.equal (.call "IFF" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "B2")]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.INSTANTIATION" [6] (some [("X1", (.hole "A1")), ("X2", (.hole "A2")), ("Y1", (.hole "B1")), ("Y2", (.hole "B2")), ("Z1", (.hole "C1"))])⟩,
      ⟨(.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "B2")]) (.literal (.quote (.symbol "T")))), .step "RW.MP-MP2-MP" [3, 4, 5, 7] none⟩
    ]⟩,
  ⟨"RW.TWO-DISJOINED-MODUS-PONENS", (.or (.hole "P") (.hole "C")),
    [(.or (.hole "P") (.hole "A")), (.or (.hole "P") (.hole "B")), (.or (.neg (.hole "A")) (.or (.neg (.hole "B")) (.hole "C")))], [], [], [],
    [
      ⟨(.or (.neg (.hole "A")) (.or (.neg (.hole "B")) (.hole "C"))), .reuse 2⟩,
      ⟨(.or (.hole "P") (.or (.neg (.hole "A")) (.or (.neg (.hole "B")) (.hole "C")))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.hole "A")), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.hole "B")) (.hole "C"))), .step "BUILD.DISJOINED-MODUS-PONENS" [5, 4] none⟩,
      ⟨(.or (.hole "P") (.hole "B")), .reuse 1⟩,
      ⟨(.or (.hole "P") (.hole "C")), .step "BUILD.DISJOINED-MODUS-PONENS" [7, 6] none⟩
    ]⟩,
  ⟨"RW.DISJOINED-IFF-IMPLIES-EQUAL-IF-SPECIALCASE-NIL-BLDR", (.or (.hole "P") (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "C2")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T"))))), (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T")))))], [(.hole "B1")], [], [],
    [
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T"))))), .reuse 1⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "EQUAL" [(.literal (.var "Z1")), (.literal (.var "Z2"))]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y1")), (.literal (.var "Z1"))]), (.literal (.var "Z2"))]) (.literal (.quote (.symbol "T")))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "EQUAL" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "C2")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.INSTANTIATION" [4] (some [("X1", (.hole "A1")), ("Y1", (.hole "B1")), ("Z1", (.hole "C1")), ("Z2", (.hole "C2"))])⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "C2")]) (.literal (.quote (.symbol "T"))))), .step "RW.TWO-DISJOINED-MODUS-PONENS" [2, 3, 5] none⟩
    ]⟩,
  ⟨"RW.DISJOINED-IFF-IMPLIES-IFF-IF-SPECIALCASE-NIL-BLDR", (.or (.hole "P") (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "C2")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T"))))), (.or (.hole "P") (.equal (.call "IFF" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T")))))], [(.hole "B1")], [], [],
    [
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T"))))), .reuse 1⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "IFF" [(.literal (.var "Z1")), (.literal (.var "Z2"))]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y1")), (.literal (.var "Z1"))]), (.literal (.var "Z2"))]) (.literal (.quote (.symbol "T")))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.literal (.quote (.symbol "NIL")))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "IFF" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "C2")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.INSTANTIATION" [4] (some [("X1", (.hole "A1")), ("Y1", (.hole "B1")), ("Z1", (.hole "C1")), ("Z2", (.hole "C2"))])⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "C2")]) (.literal (.quote (.symbol "T"))))), .step "RW.TWO-DISJOINED-MODUS-PONENS" [2, 3, 5] none⟩
    ]⟩,
  ⟨"RW.DISJOINED-MP-MP2-MP", (.or (.hole "P") (.hole "D")),
    [(.or (.hole "P") (.hole "A")), (.or (.hole "P") (.neg (.hole "B"))), (.or (.hole "P") (.hole "C")), (.or (.neg (.hole "A")) (.or (.hole "B") (.or (.neg (.hole "C")) (.hole "D"))))], [], [], [],
    [
      ⟨(.or (.neg (.hole "A")) (.or (.hole "B") (.or (.neg (.hole "C")) (.hole "D")))), .reuse 3⟩,
      ⟨(.or (.hole "P") (.or (.neg (.hole "A")) (.or (.hole "B") (.or (.neg (.hole "C")) (.hole "D"))))), .step "BUILD.EXPANSION" [4] none⟩,
      ⟨(.or (.hole "P") (.hole "A")), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.hole "B") (.or (.neg (.hole "C")) (.hole "D")))), .step "BUILD.DISJOINED-MODUS-PONENS" [6, 5] none⟩,
      ⟨(.or (.hole "P") (.neg (.hole "B"))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.or (.neg (.hole "C")) (.hole "D"))), .step "BUILD.DISJOINED-MODUS-PONENS-2" [8, 7] none⟩,
      ⟨(.or (.hole "P") (.hole "C")), .reuse 2⟩,
      ⟨(.or (.hole "P") (.hole "D")), .step "BUILD.DISJOINED-MODUS-PONENS" [10, 9] none⟩
    ]⟩,
  ⟨"RW.DISJOINED-IFF-IMPLIES-EQUAL-IF-SPECIALCASE-T-BLDR", (.or (.hole "P") (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "B2")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))), (.or (.hole "P") (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL")))))), (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T")))))], [(.hole "C1")], [], [],
    [
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL")))))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T"))))), .reuse 2⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.var "X2"))]) (.literal (.quote (.symbol "T"))))) (.or (.equal (.literal (.var "X2")) (.literal (.quote (.symbol "NIL")))) (.or (.neg (.equal (.call "EQUAL" [(.literal (.var "Y1")), (.literal (.var "Y2"))]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y1")), (.literal (.var "Z1"))]), (.literal (.var "Y2"))]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))) (.or (.equal (.hole "A2") (.literal (.quote (.symbol "NIL")))) (.or (.neg (.equal (.call "EQUAL" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "B2")]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.INSTANTIATION" [6] (some [("X1", (.hole "A1")), ("X2", (.hole "A2")), ("Y1", (.hole "B1")), ("Y2", (.hole "B2")), ("Z1", (.hole "C1"))])⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "B2")]) (.literal (.quote (.symbol "T"))))), .step "RW.DISJOINED-MP-MP2-MP" [3, 4, 5, 7] none⟩
    ]⟩,
  ⟨"RW.DISJOINED-IFF-IMPLIES-IFF-IF-SPECIALCASE-T-BLDR", (.or (.hole "P") (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "B2")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))), (.or (.hole "P") (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL")))))), (.or (.hole "P") (.equal (.call "IFF" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T")))))], [(.hole "C1")], [], [],
    [
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL")))))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T"))))), .reuse 2⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.var "X2"))]) (.literal (.quote (.symbol "T"))))) (.or (.equal (.literal (.var "X2")) (.literal (.quote (.symbol "NIL")))) (.or (.neg (.equal (.call "IFF" [(.literal (.var "Y1")), (.literal (.var "Y2"))]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y1")), (.literal (.var "Z1"))]), (.literal (.var "Y2"))]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))) (.or (.equal (.hole "A2") (.literal (.quote (.symbol "NIL")))) (.or (.neg (.equal (.call "IFF" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "B2")]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.INSTANTIATION" [6] (some [("X1", (.hole "A1")), ("X2", (.hole "A2")), ("Y1", (.hole "B1")), ("Y2", (.hole "B2")), ("Z1", (.hole "C1"))])⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.hole "B2")]) (.literal (.quote (.symbol "T"))))), .step "RW.DISJOINED-MP-MP2-MP" [3, 4, 5, 7] none⟩
    ]⟩,
  ⟨"RW.THREE-MODUS-PONENS", (.hole "D"),
    [(.hole "A"), (.hole "B"), (.hole "C"), (.or (.neg (.hole "A")) (.or (.neg (.hole "B")) (.or (.neg (.hole "C")) (.hole "D"))))], [], [], [],
    [
      ⟨(.or (.neg (.hole "A")) (.or (.neg (.hole "B")) (.or (.neg (.hole "C")) (.hole "D")))), .reuse 3⟩,
      ⟨(.hole "A"), .reuse 0⟩,
      ⟨(.or (.neg (.hole "B")) (.or (.neg (.hole "C")) (.hole "D"))), .step "BUILD.MODUS-PONENS" [5, 4] none⟩,
      ⟨(.hole "B"), .reuse 1⟩,
      ⟨(.or (.neg (.hole "C")) (.hole "D")), .step "BUILD.MODUS-PONENS" [7, 6] none⟩,
      ⟨(.hole "C"), .reuse 2⟩,
      ⟨(.hole "D"), .step "BUILD.MODUS-PONENS" [9, 8] none⟩
    ]⟩,
  ⟨"RW.IFF-IMPLIES-EQUAL-IF-BLDR", (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.call "IF" [(.hole "A2"), (.hole "B2"), (.hole "C2")])]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T")))), (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T"))))), (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T"))))), .reuse 1⟩,
      ⟨(.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T"))))), .reuse 2⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.var "X2"))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.literal (.var "X2"))]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.literal (.var "Y1")), (.literal (.var "Y2"))]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.literal (.var "X2")) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.literal (.var "Z1")), (.literal (.var "Z2"))]) (.literal (.quote (.symbol "T")))))) (.equal (.call "EQUAL" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y1")), (.literal (.var "Z1"))]), (.call "IF" [(.literal (.var "X2")), (.literal (.var "Y2")), (.literal (.var "Z2"))])]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T")))))) (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.call "IF" [(.hole "A2"), (.hole "B2"), (.hole "C2")])]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.INSTANTIATION" [6] (some [("X1", (.hole "A1")), ("X2", (.hole "A2")), ("Y1", (.hole "B1")), ("Y2", (.hole "B2")), ("Z1", (.hole "C1")), ("Z2", (.hole "C2"))])⟩,
      ⟨(.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.call "IF" [(.hole "A2"), (.hole "B2"), (.hole "C2")])]) (.literal (.quote (.symbol "T")))), .step "RW.THREE-MODUS-PONENS" [3, 4, 5, 7] none⟩
    ]⟩,
  ⟨"RW.IFF-IMPLIES-IFF-IF-BLDR", (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.call "IF" [(.hole "A2"), (.hole "B2"), (.hole "C2")])]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T")))), (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T"))))), (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T"))))), .reuse 1⟩,
      ⟨(.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T"))))), .reuse 2⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.var "X2"))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.literal (.var "X2"))]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.literal (.var "Y1")), (.literal (.var "Y2"))]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.literal (.var "X2")) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.literal (.var "Z1")), (.literal (.var "Z2"))]) (.literal (.quote (.symbol "T")))))) (.equal (.call "IFF" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y1")), (.literal (.var "Z1"))]), (.call "IF" [(.literal (.var "X2")), (.literal (.var "Y2")), (.literal (.var "Z2"))])]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T")))))) (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.call "IF" [(.hole "A2"), (.hole "B2"), (.hole "C2")])]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.INSTANTIATION" [6] (some [("X1", (.hole "A1")), ("X2", (.hole "A2")), ("Y1", (.hole "B1")), ("Y2", (.hole "B2")), ("Z1", (.hole "C1")), ("Z2", (.hole "C2"))])⟩,
      ⟨(.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.call "IF" [(.hole "A2"), (.hole "B2"), (.hole "C2")])]) (.literal (.quote (.symbol "T")))), .step "RW.THREE-MODUS-PONENS" [3, 4, 5, 7] none⟩
    ]⟩,
  ⟨"RW.EQUAL-OF-IF-X-Y-Y-BLDR", (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C")]), (.hole "D")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T")))), (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "B"), (.hole "D")]) (.literal (.quote (.symbol "T"))))), (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "C"), (.hole "D")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "B"), (.hole "D")]) (.literal (.quote (.symbol "T"))))), .reuse 1⟩,
      ⟨(.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "C"), (.hole "D")]) (.literal (.quote (.symbol "T"))))), .reuse 2⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.var "X2"))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.literal (.var "X2"))]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.literal (.var "Y")), (.literal (.var "W"))]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.literal (.var "X2")) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.literal (.var "Z")), (.literal (.var "W"))]) (.literal (.quote (.symbol "T")))))) (.equal (.call "EQUAL" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y")), (.literal (.var "Z"))]), (.literal (.var "W"))]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "B"), (.hole "D")]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "C"), (.hole "D")]) (.literal (.quote (.symbol "T")))))) (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C")]), (.hole "D")]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.INSTANTIATION" [6] (some [("X1", (.hole "A1")), ("X2", (.hole "A2")), ("Y", (.hole "B")), ("Z", (.hole "C")), ("W", (.hole "D"))])⟩,
      ⟨(.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C")]), (.hole "D")]) (.literal (.quote (.symbol "T")))), .step "RW.THREE-MODUS-PONENS" [3, 4, 5, 7] none⟩
    ]⟩,
  ⟨"RW.IFF-OF-IF-X-Y-Y-BLDR", (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C")]), (.hole "D")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T")))), (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "B"), (.hole "D")]) (.literal (.quote (.symbol "T"))))), (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "C"), (.hole "D")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "B"), (.hole "D")]) (.literal (.quote (.symbol "T"))))), .reuse 1⟩,
      ⟨(.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "C"), (.hole "D")]) (.literal (.quote (.symbol "T"))))), .reuse 2⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.var "X2"))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.literal (.var "X2"))]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.literal (.var "Y")), (.literal (.var "W"))]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.literal (.var "X2")) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.literal (.var "Z")), (.literal (.var "W"))]) (.literal (.quote (.symbol "T")))))) (.equal (.call "IFF" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y")), (.literal (.var "Z"))]), (.literal (.var "W"))]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "B"), (.hole "D")]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "C"), (.hole "D")]) (.literal (.quote (.symbol "T")))))) (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C")]), (.hole "D")]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.INSTANTIATION" [6] (some [("X1", (.hole "A1")), ("X2", (.hole "A2")), ("Y", (.hole "B")), ("Z", (.hole "C")), ("W", (.hole "D"))])⟩,
      ⟨(.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C")]), (.hole "D")]) (.literal (.quote (.symbol "T")))), .step "RW.THREE-MODUS-PONENS" [3, 4, 5, 7] none⟩
    ]⟩,
  ⟨"RW.THREE-DISJOINED-MODUS-PONENS", (.or (.hole "P") (.hole "D")),
    [(.or (.hole "P") (.hole "A")), (.or (.hole "P") (.hole "B")), (.or (.hole "P") (.hole "C")), (.or (.neg (.hole "A")) (.or (.neg (.hole "B")) (.or (.neg (.hole "C")) (.hole "D"))))], [], [], [],
    [
      ⟨(.or (.neg (.hole "A")) (.or (.neg (.hole "B")) (.or (.neg (.hole "C")) (.hole "D")))), .reuse 3⟩,
      ⟨(.or (.hole "P") (.or (.neg (.hole "A")) (.or (.neg (.hole "B")) (.or (.neg (.hole "C")) (.hole "D"))))), .step "BUILD.EXPANSION" [4] none⟩,
      ⟨(.or (.hole "P") (.hole "A")), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.hole "B")) (.or (.neg (.hole "C")) (.hole "D")))), .step "BUILD.DISJOINED-MODUS-PONENS" [6, 5] none⟩,
      ⟨(.or (.hole "P") (.hole "B")), .reuse 1⟩,
      ⟨(.or (.hole "P") (.or (.neg (.hole "C")) (.hole "D"))), .step "BUILD.DISJOINED-MODUS-PONENS" [8, 7] none⟩,
      ⟨(.or (.hole "P") (.hole "C")), .reuse 2⟩,
      ⟨(.or (.hole "P") (.hole "D")), .step "BUILD.DISJOINED-MODUS-PONENS" [10, 9] none⟩
    ]⟩,
  ⟨"RW.DISJOINED-IFF-IMPLIES-EQUAL-IF-BLDR", (.or (.hole "P") (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.call "IF" [(.hole "A2"), (.hole "B2"), (.hole "C2")])]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))), (.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T")))))), (.or (.hole "P") (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T"))))))], [], [], [],
    [
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T")))))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T")))))), .reuse 2⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.var "X2"))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.literal (.var "X2"))]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.literal (.var "Y1")), (.literal (.var "Y2"))]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.literal (.var "X2")) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.literal (.var "Z1")), (.literal (.var "Z2"))]) (.literal (.quote (.symbol "T")))))) (.equal (.call "EQUAL" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y1")), (.literal (.var "Z1"))]), (.call "IF" [(.literal (.var "X2")), (.literal (.var "Y2")), (.literal (.var "Z2"))])]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T")))))) (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.call "IF" [(.hole "A2"), (.hole "B2"), (.hole "C2")])]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.INSTANTIATION" [6] (some [("X1", (.hole "A1")), ("X2", (.hole "A2")), ("Y1", (.hole "B1")), ("Y2", (.hole "B2")), ("Z1", (.hole "C1")), ("Z2", (.hole "C2"))])⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.call "IF" [(.hole "A2"), (.hole "B2"), (.hole "C2")])]) (.literal (.quote (.symbol "T"))))), .step "RW.THREE-DISJOINED-MODUS-PONENS" [3, 4, 5, 7] none⟩
    ]⟩,
  ⟨"RW.DISJOINED-IFF-IMPLIES-IFF-IF-BLDR", (.or (.hole "P") (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.call "IF" [(.hole "A2"), (.hole "B2"), (.hole "C2")])]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))), (.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T")))))), (.or (.hole "P") (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T"))))))], [], [], [],
    [
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T")))))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T")))))), .reuse 2⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.var "X2"))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.literal (.var "X2"))]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.literal (.var "Y1")), (.literal (.var "Y2"))]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.literal (.var "X2")) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.literal (.var "Z1")), (.literal (.var "Z2"))]) (.literal (.quote (.symbol "T")))))) (.equal (.call "IFF" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y1")), (.literal (.var "Z1"))]), (.call "IF" [(.literal (.var "X2")), (.literal (.var "Y2")), (.literal (.var "Z2"))])]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "B1"), (.hole "B2")]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "T")))))) (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.call "IF" [(.hole "A2"), (.hole "B2"), (.hole "C2")])]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.INSTANTIATION" [6] (some [("X1", (.hole "A1")), ("X2", (.hole "A2")), ("Y1", (.hole "B1")), ("Y2", (.hole "B2")), ("Z1", (.hole "C1")), ("Z2", (.hole "C2"))])⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C1")]), (.call "IF" [(.hole "A2"), (.hole "B2"), (.hole "C2")])]) (.literal (.quote (.symbol "T"))))), .step "RW.THREE-DISJOINED-MODUS-PONENS" [3, 4, 5, 7] none⟩
    ]⟩,
  ⟨"RW.DISJOINED-EQUAL-OF-IF-X-Y-Y-BLDR", (.or (.hole "P") (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C")]), (.hole "D")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))), (.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "B"), (.hole "D")]) (.literal (.quote (.symbol "T")))))), (.or (.hole "P") (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "C"), (.hole "D")]) (.literal (.quote (.symbol "T"))))))], [], [], [],
    [
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "B"), (.hole "D")]) (.literal (.quote (.symbol "T")))))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "C"), (.hole "D")]) (.literal (.quote (.symbol "T")))))), .reuse 2⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.var "X2"))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.literal (.var "X2"))]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.literal (.var "Y")), (.literal (.var "W"))]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.literal (.var "X2")) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.literal (.var "Z")), (.literal (.var "W"))]) (.literal (.quote (.symbol "T")))))) (.equal (.call "EQUAL" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y")), (.literal (.var "Z"))]), (.literal (.var "W"))]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "B"), (.hole "D")]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "EQUAL" [(.hole "C"), (.hole "D")]) (.literal (.quote (.symbol "T")))))) (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C")]), (.hole "D")]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.INSTANTIATION" [6] (some [("X1", (.hole "A1")), ("X2", (.hole "A2")), ("Y", (.hole "B")), ("Z", (.hole "C")), ("W", (.hole "D"))])⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C")]), (.hole "D")]) (.literal (.quote (.symbol "T"))))), .step "RW.THREE-DISJOINED-MODUS-PONENS" [3, 4, 5, 7] none⟩
    ]⟩,
  ⟨"RW.DISJOINED-IFF-OF-IF-X-Y-Y-BLDR", (.or (.hole "P") (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C")]), (.hole "D")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))), (.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "B"), (.hole "D")]) (.literal (.quote (.symbol "T")))))), (.or (.hole "P") (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "C"), (.hole "D")]) (.literal (.quote (.symbol "T"))))))], [], [], [],
    [
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "B"), (.hole "D")]) (.literal (.quote (.symbol "T")))))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "C"), (.hole "D")]) (.literal (.quote (.symbol "T")))))), .reuse 2⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X1")), (.literal (.var "X2"))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.literal (.var "X2"))]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.literal (.var "Y")), (.literal (.var "W"))]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.literal (.var "X2")) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.literal (.var "Z")), (.literal (.var "W"))]) (.literal (.quote (.symbol "T")))))) (.equal (.call "IFF" [(.call "IF" [(.literal (.var "X1")), (.literal (.var "Y")), (.literal (.var "Z"))]), (.literal (.var "W"))]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A1"), (.hole "A2")]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.or (.neg (.equal (.call "NOT" [(.hole "A2")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "B"), (.hole "D")]) (.literal (.quote (.symbol "T")))))) (.or (.neg (.or (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "C"), (.hole "D")]) (.literal (.quote (.symbol "T")))))) (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C")]), (.hole "D")]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.INSTANTIATION" [6] (some [("X1", (.hole "A1")), ("X2", (.hole "A2")), ("Y", (.hole "B")), ("Z", (.hole "C")), ("W", (.hole "D"))])⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C")]), (.hole "D")]) (.literal (.quote (.symbol "T"))))), .step "RW.THREE-DISJOINED-MODUS-PONENS" [3, 4, 5, 7] none⟩
    ]⟩
  ]

end Silmaril.Milawa.Level5
