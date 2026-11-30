module

public import Silmaril.Logic.Milawa.Level3.Schema.Defs

/-! Source-derived dispatcher and fixed-shape recipes from `tools/milawa/generate_level4.py`. -/

public section

namespace Silmaril.Milawa.Level4

def dispatcher : List (String × List String) :=
  [
    ("CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR", ["X", "ATBL"]),
    ("CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR", ["X", "ATBL"]),
    ("CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR", ["X", "ATBL"]),
    ("CLAUSE.STANDARDIZE-DOUBLE-NEGATIVE-TERM-BLDR", ["X", "ATBL"]),
    ("CLAUSE.AUX-SPLIT-DOUBLE-NEGATE-LEMMA1-BLDR", ["X", "ATBL"]),
    ("CLAUSE.AUX-SPLIT-DOUBLE-NEGATE-LEMMA2-BLDR", ["X", "ATBL"]),
    ("CLAUSE.AUX-SPLIT-POSITIVE-BLDR", ["X", "ATBL"]),
    ("CLAUSE.AUX-SPLIT-POSITIVE-1-BLDR", ["X", "ATBL"]),
    ("CLAUSE.AUX-SPLIT-POSITIVE-2-BLDR", ["X", "ATBL"]),
    ("CLAUSE.AUX-SPLIT-NEGATIVE-BLDR", ["X", "ATBL"]),
    ("CLAUSE.DISJOINED-AUX-SPLIT-NEGATIVE-BLDR", ["X", "ATBL"]),
    ("CLAUSE.AUX-SPLIT-DEFAULT-1-BLDR", ["X", "ATBL"]),
    ("CLAUSE.AUX-SPLIT-DEFAULT-2-BLDR", ["X", "ATBL"]),
    ("CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE", ["X"]),
    ("CLAUSE.CASES-LEMMA1-BLDR", ["X", "ATBL"]),
    ("CLAUSE.DISJOINED-CASES-LEMMA1-BLDR", ["X", "ATBL"]),
    ("CLAUSE.AUX-UPDATE-CLAUSE-LEMMA1-BLDR", ["X", "ATBL"]),
    ("CLAUSE.AUX-UPDATE-CLAUSE-LEMMA2-BLDR", ["X", "ATBL"]),
    ("CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA1-BLDR", ["X", "ATBL"]),
    ("CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA2-BLDR", ["X", "ATBL"]),
    ("RW.CCSTEP-LEMMA-1", ["X", "ATBL"]),
    ("RW.CCSTEP-LEMMA-2", ["X", "ATBL"]),
    ("RW.CCSTEP-LEMMA-3", ["X", "ATBL"]),
    ("RW.CCSTEP-LEMMA-4", ["X", "ATBL"]),
    ("CLAUSE.OBVIOUS-TERM-BLDR", ["X", "ATBL"]),
    ("EVAL-LEMMA-1-BLDR", ["X", "ATBL"]),
    ("EVAL-LEMMA-2-BLDR", ["X", "ATBL"]),
    ("RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA1", ["X", "THMS", "ATBL"]),
    ("RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA2", ["X", "THMS", "ATBL"]),
    ("CLAUSE.FACTOR-BLDR-LEMMA-1", ["X", "ATBL"]),
    ("CLAUSE.FACTOR-BLDR-LEMMA-2", ["X", "ATBL"]),
    ("BUILD.EQUAL-BY-ARGS", ["X", "ATBL"]),
    ("BUILD.DISJOINED-EQUAL-BY-ARGS", ["X", "ATBL"]),
    ("CLAUSE.PROVE-ARBITRARY-FORMULA-FROM-ITS-CLAUSE", ["X"])
  ]

def generatedSchemas : List Level3.Schema :=
  [
  ⟨"CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR", (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))),
    [(.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))), (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))], [], [], [],
    [
      ⟨(.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))), .reuse 0⟩,
      ⟨(.equal (.call "IFF" [(.hole "B"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T")))), .step "BUILD.IFF-T-FROM-NOT-PEQUAL-NIL" [2] none⟩,
      ⟨(.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .reuse 1⟩,
      ⟨(.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T")))), .step "BUILD.TRANSITIVITY-OF-IFF" [4, 3] none⟩,
      ⟨(.neg (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.NOT-NIL-FROM-T" [5] none⟩,
      ⟨(.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))), .step "BUILD.NOT-PEQUAL-NIL-FROM-IFF-T" [6] none⟩
    ]⟩,
  ⟨"CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR", (.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))),
    [(.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), (.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "B"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.DISJOINED-IFF-T-FROM-NOT-PEQUAL-NIL" [2] none⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.DISJOINED-TRANSITIVITY-OF-IFF" [4, 3] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-NOT-NIL-FROM-T" [5] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-NOT-PEQUAL-NIL-FROM-IFF-T" [6] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-SPLIT-DOUBLE-NEGATE-LEMMA1-BLDR", (.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")),
    [(.or (.or (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")), (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))], [], [], [],
    [
      ⟨(.or (.or (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")), .reuse 0⟩,
      ⟨(.or (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))) (.or (.hole "P") (.hole "Q"))), .step "BUILD.RIGHT-ASSOCIATIVITY" [2] none⟩,
      ⟨(.or (.or (.hole "P") (.hole "Q")) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.COMMUTE-OR" [3] none⟩,
      ⟨(.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .reuse 1⟩,
      ⟨(.or (.or (.hole "P") (.hole "Q")) (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.EXPANSION" [5] none⟩,
      ⟨(.or (.or (.hole "P") (.hole "Q")) (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .step "CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR" [4, 6] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.or (.hole "P") (.hole "Q"))), .step "BUILD.COMMUTE-OR" [7] none⟩,
      ⟨(.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")), .step "BUILD.ASSOCIATIVITY" [8] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-SPLIT-DOUBLE-NEGATE-LEMMA2-BLDR", (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")),
    [(.or (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))) (.hole "P")), (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))) (.hole "P")), .reuse 0⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.COMMUTE-OR" [2] none⟩,
      ⟨(.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.EXPANSION" [4] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .step "CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR" [3, 5] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")), .step "BUILD.COMMUTE-OR" [6] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-SPLIT-POSITIVE-BLDR", (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL"))))),
    [(.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL"))))))], [], [], [],
    [
      ⟨(.or (.neg (.or (.neg (.equal (.call "NOT" [(.literal (.var "X"))]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.literal (.var "Y")) (.literal (.quote (.symbol "NIL"))))))) (.or (.neg (.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.literal (.var "Z")) (.literal (.quote (.symbol "NIL"))))))) (.neg (.equal (.call "IF" [(.literal (.var "X")), (.literal (.var "Y")), (.literal (.var "Z"))]) (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))))) (.or (.neg (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL"))))))) (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), .reuse 0⟩,
      ⟨(.or (.neg (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL"))))))) (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.MODUS-PONENS" [4, 3] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL")))))), .reuse 1⟩,
      ⟨(.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.MODUS-PONENS" [6, 5] none⟩
    ]⟩,
  ⟨"CLAUSE.DISJOINED-AUX-SPLIT-POSITIVE-BLDR", (.or (.hole "P") (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL")))))),
    [(.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))))), (.or (.hole "P") (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL")))))))], [], [], [],
    [
      ⟨(.or (.neg (.or (.neg (.equal (.call "NOT" [(.literal (.var "X"))]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.literal (.var "Y")) (.literal (.quote (.symbol "NIL"))))))) (.or (.neg (.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.literal (.var "Z")) (.literal (.quote (.symbol "NIL"))))))) (.neg (.equal (.call "IF" [(.literal (.var "X")), (.literal (.var "Y")), (.literal (.var "Z"))]) (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))))) (.or (.neg (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL"))))))) (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))))) (.or (.neg (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL"))))))) (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL")))))))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL"))))))) (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.DISJOINED-MODUS-PONENS" [5, 4] none⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL"))))))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-MODUS-PONENS" [7, 6] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-SPLIT-POSITIVE-1-BLDR", (.or (.or (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")),
    [(.or (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.or (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))) (.hole "P"))) (.hole "Q")), (.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.or (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL"))))) (.hole "P"))) (.hole "Q"))], [], [], [],
    [
      ⟨(.or (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.or (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))) (.hole "P"))) (.hole "Q")), .reuse 0⟩,
      ⟨(.or (.or (.hole "P") (.hole "Q")) (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))))), .step "CLAUSE.AUX-SPLIT-TWIDDLE2" [2] none⟩,
      ⟨(.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.or (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL"))))) (.hole "P"))) (.hole "Q")), .reuse 1⟩,
      ⟨(.or (.or (.hole "P") (.hole "Q")) (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL"))))))), .step "CLAUSE.AUX-SPLIT-TWIDDLE2" [4] none⟩,
      ⟨(.or (.or (.hole "P") (.hole "Q")) (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL")))))), .step "CLAUSE.DISJOINED-AUX-SPLIT-POSITIVE-BLDR" [3, 5] none⟩,
      ⟨(.or (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL"))))) (.or (.hole "P") (.hole "Q"))), .step "BUILD.COMMUTE-OR" [6] none⟩,
      ⟨(.or (.or (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")), .step "BUILD.ASSOCIATIVITY" [7] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-SPLIT-POSITIVE-2-BLDR", (.or (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL"))))) (.hole "P")),
    [(.or (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))) (.hole "P")), (.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL")))))) (.hole "P"))], [], [], [],
    [
      ⟨(.or (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))) (.hole "P")), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.COMMUTE-OR" [2] none⟩,
      ⟨(.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL")))))) (.hole "P")), .reuse 1⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "C") (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.COMMUTE-OR" [4] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL")))))), .step "CLAUSE.DISJOINED-AUX-SPLIT-POSITIVE-BLDR" [3, 5] none⟩,
      ⟨(.or (.neg (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "NIL"))))) (.hole "P")), .step "BUILD.COMMUTE-OR" [6] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-SPLIT-NEGATIVE-BLDR", (.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL"))))),
    [(.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL")))))), (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL"))))))], [], [], [],
    [
      ⟨(.or (.neg (.or (.neg (.equal (.call "NOT" [(.literal (.var "X"))]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL"))))))) (.or (.neg (.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.literal (.var "Z"))]) (.literal (.quote (.symbol "NIL"))))))) (.neg (.equal (.call "NOT" [(.call "IF" [(.literal (.var "X")), (.literal (.var "Y")), (.literal (.var "Z"))])]) (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL"))))))) (.or (.neg (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL"))))))) (.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL")))))), .reuse 0⟩,
      ⟨(.or (.neg (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL"))))))) (.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.MODUS-PONENS" [4, 3] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL")))))), .reuse 1⟩,
      ⟨(.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.MODUS-PONENS" [6, 5] none⟩
    ]⟩,
  ⟨"CLAUSE.DISJOINED-AUX-SPLIT-NEGATIVE-BLDR", (.or (.hole "P") (.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL")))))),
    [(.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL"))))))), (.or (.hole "P") (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL")))))))], [], [], [],
    [
      ⟨(.or (.neg (.or (.neg (.equal (.call "NOT" [(.literal (.var "X"))]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL"))))))) (.or (.neg (.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.literal (.var "Z"))]) (.literal (.quote (.symbol "NIL"))))))) (.neg (.equal (.call "NOT" [(.call "IF" [(.literal (.var "X")), (.literal (.var "Y")), (.literal (.var "Z"))])]) (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL"))))))) (.or (.neg (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL"))))))) (.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL"))))))) (.or (.neg (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL"))))))) (.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL")))))))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "B")]) (.literal (.quote (.symbol "NIL"))))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL"))))))) (.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.DISJOINED-MODUS-PONENS" [5, 4] none⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "C")]) (.literal (.quote (.symbol "NIL"))))))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "NOT" [(.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")])]) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-MODUS-PONENS" [7, 6] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-SPLIT-DEFAULT-1-BLDR", (.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")),
    [(.or (.hole "P") (.or (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))) (.hole "Q"))), (.equal (.hole "A") (.hole "B"))], [], [], [],
    [
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))) (.hole "Q"))), .reuse 0⟩,
      ⟨(.or (.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))) (.hole "Q")), .step "BUILD.ASSOCIATIVITY" [2] none⟩,
      ⟨(.or (.hole "Q") (.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.COMMUTE-OR" [3] none⟩,
      ⟨(.or (.or (.hole "Q") (.hole "P")) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.ASSOCIATIVITY" [4] none⟩,
      ⟨(.equal (.hole "A") (.hole "B")), .reuse 1⟩,
      ⟨(.or (.or (.hole "Q") (.hole "P")) (.equal (.hole "A") (.hole "B"))), .step "BUILD.EXPANSION" [6] none⟩,
      ⟨(.or (.or (.hole "Q") (.hole "P")) (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-SUBSTITUTE-INTO-NOT-PEQUAL" [5, 7] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.or (.hole "Q") (.hole "P"))), .step "BUILD.COMMUTE-OR" [8] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.or (.hole "P") (.hole "Q"))), .step "BUILD.DISJOINED-COMMUTE-OR" [9] none⟩,
      ⟨(.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")), .step "BUILD.ASSOCIATIVITY" [10] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-SPLIT-DEFAULT-2-BLDR", (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")),
    [(.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), (.equal (.hole "A") (.hole "B"))], [], [], [],
    [
      ⟨(.equal (.hole "A") (.hole "B")), .reuse 1⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A") (.hole "B"))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-SUBSTITUTE-INTO-NOT-PEQUAL" [4, 3] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")), .step "BUILD.COMMUTE-OR" [5] none⟩
    ]⟩,
  ⟨"CLAUSE.CASES-LEMMA1-BLDR", (.equal (.hole "A") (.call "IF" [(.hole "X"), (.hole "B"), (.hole "C")])),
    [(.or (.equal (.hole "X") (.literal (.quote (.symbol "NIL")))) (.equal (.hole "A") (.hole "B"))), (.or (.neg (.equal (.hole "X") (.literal (.quote (.symbol "NIL"))))) (.equal (.hole "A") (.hole "C")))], [], [], [],
    [
      ⟨(.or (.neg (.or (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL")))) (.equal (.literal (.var "A")) (.literal (.var "Y"))))) (.or (.neg (.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.equal (.literal (.var "A")) (.literal (.var "Z"))))) (.equal (.literal (.var "A")) (.call "IF" [(.literal (.var "X")), (.literal (.var "Y")), (.literal (.var "Z"))])))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.or (.equal (.hole "X") (.literal (.quote (.symbol "NIL")))) (.equal (.hole "A") (.hole "B")))) (.or (.neg (.or (.neg (.equal (.hole "X") (.literal (.quote (.symbol "NIL"))))) (.equal (.hole "A") (.hole "C")))) (.equal (.hole "A") (.call "IF" [(.hole "X"), (.hole "B"), (.hole "C")])))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "X")), ("A", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.or (.equal (.hole "X") (.literal (.quote (.symbol "NIL")))) (.equal (.hole "A") (.hole "B"))), .reuse 0⟩,
      ⟨(.or (.neg (.or (.neg (.equal (.hole "X") (.literal (.quote (.symbol "NIL"))))) (.equal (.hole "A") (.hole "C")))) (.equal (.hole "A") (.call "IF" [(.hole "X"), (.hole "B"), (.hole "C")]))), .step "BUILD.MODUS-PONENS" [4, 3] none⟩,
      ⟨(.or (.neg (.equal (.hole "X") (.literal (.quote (.symbol "NIL"))))) (.equal (.hole "A") (.hole "C"))), .reuse 1⟩,
      ⟨(.equal (.hole "A") (.call "IF" [(.hole "X"), (.hole "B"), (.hole "C")])), .step "BUILD.MODUS-PONENS" [6, 5] none⟩
    ]⟩,
  ⟨"CLAUSE.DISJOINED-CASES-LEMMA1-BLDR", (.or (.hole "P") (.equal (.hole "A") (.call "IF" [(.hole "X"), (.hole "B"), (.hole "C")]))),
    [(.or (.hole "P") (.or (.equal (.hole "X") (.literal (.quote (.symbol "NIL")))) (.equal (.hole "A") (.hole "B")))), (.or (.hole "P") (.or (.neg (.equal (.hole "X") (.literal (.quote (.symbol "NIL"))))) (.equal (.hole "A") (.hole "C"))))], [], [], [],
    [
      ⟨(.or (.neg (.or (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL")))) (.equal (.literal (.var "A")) (.literal (.var "Y"))))) (.or (.neg (.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.equal (.literal (.var "A")) (.literal (.var "Z"))))) (.equal (.literal (.var "A")) (.call "IF" [(.literal (.var "X")), (.literal (.var "Y")), (.literal (.var "Z"))])))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.or (.equal (.hole "X") (.literal (.quote (.symbol "NIL")))) (.equal (.hole "A") (.hole "B")))) (.or (.neg (.or (.neg (.equal (.hole "X") (.literal (.quote (.symbol "NIL"))))) (.equal (.hole "A") (.hole "C")))) (.equal (.hole "A") (.call "IF" [(.hole "X"), (.hole "B"), (.hole "C")])))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "X")), ("A", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.or (.equal (.hole "X") (.literal (.quote (.symbol "NIL")))) (.equal (.hole "A") (.hole "B")))) (.or (.neg (.or (.neg (.equal (.hole "X") (.literal (.quote (.symbol "NIL"))))) (.equal (.hole "A") (.hole "C")))) (.equal (.hole "A") (.call "IF" [(.hole "X"), (.hole "B"), (.hole "C")]))))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.or (.equal (.hole "X") (.literal (.quote (.symbol "NIL")))) (.equal (.hole "A") (.hole "B")))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.or (.neg (.equal (.hole "X") (.literal (.quote (.symbol "NIL"))))) (.equal (.hole "A") (.hole "C")))) (.equal (.hole "A") (.call "IF" [(.hole "X"), (.hole "B"), (.hole "C")])))), .step "BUILD.DISJOINED-MODUS-PONENS" [5, 4] none⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "X") (.literal (.quote (.symbol "NIL"))))) (.equal (.hole "A") (.hole "C")))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A") (.call "IF" [(.hole "X"), (.hole "B"), (.hole "C")]))), .step "BUILD.DISJOINED-MODUS-PONENS" [7, 6] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-UPDATE-CLAUSE-LEMMA1-BLDR", (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")),
    [(.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), (.equal (.hole "A") (.hole "B"))], [], [], [],
    [
      ⟨(.equal (.hole "A") (.hole "B")), .reuse 1⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A") (.hole "B"))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-SUBSTITUTE-INTO-NOT-PEQUAL" [4, 3] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")), .step "BUILD.COMMUTE-OR" [5] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-UPDATE-CLAUSE-LEMMA2-BLDR", (.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")),
    [(.or (.hole "P") (.or (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))) (.hole "Q"))), (.equal (.hole "A") (.hole "B"))], [], [], [],
    [
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))) (.hole "Q"))), .reuse 0⟩,
      ⟨(.or (.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))) (.hole "Q")), .step "BUILD.ASSOCIATIVITY" [2] none⟩,
      ⟨(.or (.hole "Q") (.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.COMMUTE-OR" [3] none⟩,
      ⟨(.or (.or (.hole "Q") (.hole "P")) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.ASSOCIATIVITY" [4] none⟩,
      ⟨(.equal (.hole "A") (.hole "B")), .reuse 1⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.or (.hole "Q") (.hole "P"))), .step "CLAUSE.AUX-UPDATE-CLAUSE-LEMMA1-BLDR" [5, 6] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.or (.hole "P") (.hole "Q"))), .step "BUILD.DISJOINED-COMMUTE-OR" [7] none⟩,
      ⟨(.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")), .step "BUILD.ASSOCIATIVITY" [8] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA1-BLDR", (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")),
    [(.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))], [], [], [],
    [
      ⟨(.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .step "CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR" [4, 3] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")), .step "BUILD.COMMUTE-OR" [5] none⟩
    ]⟩,
  ⟨"CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA2-BLDR", (.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")),
    [(.or (.hole "P") (.or (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))) (.hole "Q"))), (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))], [], [], [],
    [
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))) (.hole "Q"))), .reuse 0⟩,
      ⟨(.or (.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))) (.hole "Q")), .step "BUILD.ASSOCIATIVITY" [2] none⟩,
      ⟨(.or (.hole "Q") (.or (.hole "P") (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.COMMUTE-OR" [3] none⟩,
      ⟨(.or (.or (.hole "Q") (.hole "P")) (.neg (.equal (.hole "B") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.ASSOCIATIVITY" [4] none⟩,
      ⟨(.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .reuse 1⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.or (.hole "Q") (.hole "P"))), .step "CLAUSE.AUX-UPDATE-CLAUSE-IFF-LEMMA1-BLDR" [5, 6] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.or (.hole "P") (.hole "Q"))), .step "BUILD.DISJOINED-COMMUTE-OR" [7] none⟩,
      ⟨(.or (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.hole "P")) (.hole "Q")), .step "BUILD.ASSOCIATIVITY" [8] none⟩
    ]⟩,
  ⟨"RW.CCSTEP-LEMMA-1", (.or (.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "L")) (.hole "R")),
    [(.or (.hole "L") (.or (.neg (.equal (.hole "T2") (.literal (.quote (.symbol "NIL"))))) (.hole "R"))), (.or (.or (.hole "L") (.hole "R")) (.equal (.call "IFF" [(.hole "T1"), (.hole "T2")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.or (.hole "L") (.or (.neg (.equal (.hole "T2") (.literal (.quote (.symbol "NIL"))))) (.hole "R"))), .reuse 0⟩,
      ⟨(.or (.hole "L") (.or (.hole "R") (.neg (.equal (.hole "T2") (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.DISJOINED-COMMUTE-OR" [2] none⟩,
      ⟨(.or (.or (.hole "L") (.hole "R")) (.neg (.equal (.hole "T2") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.ASSOCIATIVITY" [3] none⟩,
      ⟨(.or (.or (.hole "L") (.hole "R")) (.equal (.call "IFF" [(.hole "T1"), (.hole "T2")]) (.literal (.quote (.symbol "T"))))), .reuse 1⟩,
      ⟨(.or (.or (.hole "L") (.hole "R")) (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL")))))), .step "CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR" [4, 5] none⟩,
      ⟨(.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.or (.hole "L") (.hole "R"))), .step "BUILD.COMMUTE-OR" [6] none⟩,
      ⟨(.or (.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "L")) (.hole "R")), .step "BUILD.ASSOCIATIVITY" [7] none⟩
    ]⟩,
  ⟨"RW.CCSTEP-LEMMA-2", (.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "L")),
    [(.or (.hole "L") (.neg (.equal (.hole "T2") (.literal (.quote (.symbol "NIL")))))), (.or (.hole "L") (.equal (.call "IFF" [(.hole "T1"), (.hole "T2")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.or (.hole "L") (.neg (.equal (.hole "T2") (.literal (.quote (.symbol "NIL")))))), .reuse 0⟩,
      ⟨(.or (.hole "L") (.equal (.call "IFF" [(.hole "T1"), (.hole "T2")]) (.literal (.quote (.symbol "T"))))), .reuse 1⟩,
      ⟨(.or (.hole "L") (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL")))))), .step "CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR" [2, 3] none⟩,
      ⟨(.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "L")), .step "BUILD.COMMUTE-OR" [4] none⟩
    ]⟩,
  ⟨"RW.CCSTEP-LEMMA-3", (.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "R")),
    [(.or (.neg (.equal (.hole "T2") (.literal (.quote (.symbol "NIL"))))) (.hole "R")), (.or (.hole "R") (.equal (.call "IFF" [(.hole "T1"), (.hole "T2")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.hole "T2") (.literal (.quote (.symbol "NIL"))))) (.hole "R")), .reuse 0⟩,
      ⟨(.or (.hole "R") (.neg (.equal (.hole "T2") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.COMMUTE-OR" [2] none⟩,
      ⟨(.or (.hole "R") (.equal (.call "IFF" [(.hole "T1"), (.hole "T2")]) (.literal (.quote (.symbol "T"))))), .reuse 1⟩,
      ⟨(.or (.hole "R") (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL")))))), .step "CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR" [3, 4] none⟩,
      ⟨(.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "R")), .step "BUILD.COMMUTE-OR" [5] none⟩
    ]⟩,
  ⟨"RW.CCSTEP-LEMMA-4", (.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "P")),
    [(.neg (.equal (.hole "T2") (.literal (.quote (.symbol "NIL"))))), (.or (.hole "P") (.equal (.call "IFF" [(.hole "T1"), (.hole "T2")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.neg (.equal (.hole "T2") (.literal (.quote (.symbol "NIL"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "T2") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "T1"), (.hole "T2")]) (.literal (.quote (.symbol "T"))))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL")))))), .step "CLAUSE.DISJOINED-SUBSTITUTE-IFF-INTO-LITERAL-BLDR" [3, 4] none⟩,
      ⟨(.or (.neg (.equal (.hole "T1") (.literal (.quote (.symbol "NIL"))))) (.hole "P")), .step "BUILD.COMMUTE-OR" [5] none⟩
    ]⟩,
  ⟨"EVAL-LEMMA-1-BLDR", (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "B2")),
    [(.equal (.hole "A") (.hole "A2")), (.equal (.hole "B") (.hole "B2"))], [(.hole "C")], [], [(.constant (.hole "A2")), (.nonNilConstant (.hole "A2"))],
    [
      ⟨(.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))), .step "BUILD.NOT-PEQUAL-CONSTANTS" [] none⟩,
      ⟨(.equal (.hole "A") (.hole "A2")), .reuse 0⟩,
      ⟨(.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))), .step "BUILD.SUBSTITUTE-INTO-NOT-PEQUAL" [2, 3] none⟩,
      ⟨(.or (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL")))) (.equal (.call "IF" [(.literal (.var "X")), (.literal (.var "Y")), (.literal (.var "Z"))]) (.literal (.var "Y")))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.or (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))) (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "B"))), .step "BUILD.INSTANTIATION" [5] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "B")), .step "BUILD.MODUS-PONENS-2" [4, 6] none⟩,
      ⟨(.equal (.hole "B") (.hole "B2")), .reuse 1⟩,
      ⟨(.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "B2")), .step "BUILD.TRANSITIVITY-OF-PEQUAL" [7, 8] none⟩
    ]⟩,
  ⟨"EVAL-LEMMA-2-BLDR", (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "C2")),
    [(.equal (.hole "A") (.literal (.quote (.symbol "NIL")))), (.equal (.hole "C") (.hole "C2"))], [(.hole "B")], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IF" [(.literal (.var "X")), (.literal (.var "Y")), (.literal (.var "Z"))]) (.literal (.var "Z")))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "C"))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.equal (.hole "A") (.literal (.quote (.symbol "NIL")))), .reuse 0⟩,
      ⟨(.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "C")), .step "BUILD.MODUS-PONENS" [4, 3] none⟩,
      ⟨(.equal (.hole "C") (.hole "C2")), .reuse 1⟩,
      ⟨(.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "C2")), .step "BUILD.TRANSITIVITY-OF-PEQUAL" [5, 6] none⟩
    ]⟩,
  ⟨"CLAUSE.FACTOR-BLDR-LEMMA-1", (.or (.hole "P") (.equal (.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C")]) (.hole "B2"))),
    [(.or (.hole "P") (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL")))))), (.or (.hole "P") (.equal (.hole "A1") (.hole "A2"))), (.or (.hole "P") (.equal (.hole "B1") (.hole "B2")))], [(.hole "C")], [], [],
    [
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A2") (.literal (.quote (.symbol "NIL")))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A1") (.hole "A2"))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A1") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-SUBSTITUTE-INTO-NOT-PEQUAL" [3, 4] none⟩,
      ⟨(.or (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL")))) (.equal (.call "IF" [(.literal (.var "X")), (.literal (.var "Y")), (.literal (.var "Z"))]) (.literal (.var "Y")))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.or (.equal (.hole "A1") (.literal (.quote (.symbol "NIL")))) (.equal (.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C")]) (.hole "B1"))), .step "BUILD.INSTANTIATION" [6] (some [("X", (.hole "A1")), ("Y", (.hole "B1")), ("Z", (.hole "C"))])⟩,
      ⟨(.or (.hole "P") (.or (.equal (.hole "A1") (.literal (.quote (.symbol "NIL")))) (.equal (.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C")]) (.hole "B1")))), .step "BUILD.EXPANSION" [7] none⟩,
      ⟨(.or (.hole "P") (.equal (.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C")]) (.hole "B1"))), .step "BUILD.DISJOINED-MODUS-PONENS-2" [5, 8] none⟩,
      ⟨(.or (.hole "P") (.equal (.hole "B1") (.hole "B2"))), .reuse 2⟩,
      ⟨(.or (.hole "P") (.equal (.call "IF" [(.hole "A1"), (.hole "B1"), (.hole "C")]) (.hole "B2"))), .step "BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL" [9, 10] none⟩
    ]⟩,
  ⟨"CLAUSE.FACTOR-BLDR-LEMMA-2", (.or (.hole "P") (.equal (.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C1")]) (.hole "C2"))),
    [(.or (.hole "P") (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))), (.or (.hole "P") (.equal (.hole "A1") (.hole "A2"))), (.or (.hole "P") (.equal (.hole "C1") (.hole "C2")))], [(.hole "B")], [], [],
    [
      ⟨(.or (.hole "P") (.equal (.hole "A2") (.literal (.quote (.symbol "NIL"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A1") (.hole "A2"))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A1") (.literal (.quote (.symbol "NIL"))))), .step "BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL" [4, 3] none⟩,
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IF" [(.literal (.var "X")), (.literal (.var "Y")), (.literal (.var "Z"))]) (.literal (.var "Z")))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A1") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C1")]) (.hole "C1"))), .step "BUILD.INSTANTIATION" [6] (some [("X", (.hole "A1")), ("Y", (.hole "B")), ("Z", (.hole "C1"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A1") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C1")]) (.hole "C1")))), .step "BUILD.EXPANSION" [7] none⟩,
      ⟨(.or (.hole "P") (.equal (.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C1")]) (.hole "C1"))), .step "BUILD.DISJOINED-MODUS-PONENS" [5, 8] none⟩,
      ⟨(.or (.hole "P") (.equal (.hole "C1") (.hole "C2"))), .reuse 2⟩,
      ⟨(.or (.hole "P") (.equal (.call "IF" [(.hole "A1"), (.hole "B"), (.hole "C1")]) (.hole "C2"))), .step "BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL" [9, 10] none⟩
    ]⟩
  ]

end Silmaril.Milawa.Level4
