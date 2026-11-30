module

public import Silmaril.Logic.Milawa.Level3.Schema.Defs

/-!
Fixed-shape recipes compiled from pinned defderiv source by
`tools/milawa/generate_level3.py`. The DAG checker validates the resulting steps.
-/

public section

namespace Silmaril.Milawa.Level3

def generatedSchemas : List Schema :=
 [
  ⟨"CLAUSE.AUX-DISJOINED-UPDATE-CLAUSE-TWIDDLE", (.or (.hole "P") (.or (.or (.hole "S") (.hole "Q")) (.hole "R"))),
    [(.or (.hole "R") (.or (.or (.hole "P") (.hole "Q")) (.hole "S")))], [], [], [],
    [
      ⟨(.or (.hole "R") (.or (.or (.hole "P") (.hole "Q")) (.hole "S"))), .reuse 0⟩,
      ⟨(.or (.hole "R") (.or (.hole "P") (.or (.hole "Q") (.hole "S")))), .step "BUILD.DISJOINED-RIGHT-ASSOCIATIVITY" [1] none⟩,
      ⟨(.or (.or (.hole "R") (.hole "P")) (.or (.hole "Q") (.hole "S"))), .step "BUILD.ASSOCIATIVITY" [2] none⟩,
      ⟨(.or (.or (.hole "R") (.hole "P")) (.or (.hole "S") (.hole "Q"))), .step "BUILD.DISJOINED-COMMUTE-OR" [3] none⟩,
      ⟨(.or (.or (.hole "S") (.hole "Q")) (.or (.hole "R") (.hole "P"))), .step "BUILD.COMMUTE-OR" [4] none⟩,
      ⟨(.or (.or (.or (.hole "S") (.hole "Q")) (.hole "R")) (.hole "P")), .step "BUILD.ASSOCIATIVITY" [5] none⟩,
      ⟨(.or (.hole "P") (.or (.or (.hole "S") (.hole "Q")) (.hole "R"))), .step "BUILD.COMMUTE-OR" [6] none⟩
    ]⟩,
  ⟨"BUILD.REFLEXIVITY", (.equal (.hole "A") (.hole "A")),
    [], [(.hole "A")], [], [],
    [
      ⟨(.equal (.literal (.var "X")) (.literal (.var "X"))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.equal (.hole "A") (.hole "A")), .step "BUILD.INSTANTIATION" [0] (some [("X", (.hole "A"))])⟩
    ]⟩,
  ⟨"BUILD.COMMUTE-PEQUAL", (.equal (.hole "B") (.hole "A")),
    [(.equal (.hole "A") (.hole "B"))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.var "Y")))) (.equal (.literal (.var "Y")) (.literal (.var "X")))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.hole "B"))) (.equal (.hole "B") (.hole "A"))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.equal (.hole "A") (.hole "B")), .reuse 0⟩,
      ⟨(.equal (.hole "B") (.hole "A")), .step "BUILD.MODUS-PONENS" [3, 2] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-COMMUTE-PEQUAL", (.or (.hole "P") (.equal (.hole "B") (.hole "A"))),
    [(.or (.hole "P") (.equal (.hole "A") (.hole "B")))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.var "Y")))) (.equal (.literal (.var "Y")) (.literal (.var "X")))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.hole "B"))) (.equal (.hole "B") (.hole "A"))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A") (.hole "B"))) (.equal (.hole "B") (.hole "A")))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A") (.hole "B"))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.hole "B") (.hole "A"))), .step "BUILD.DISJOINED-MODUS-PONENS" [4, 3] none⟩
    ]⟩,
  ⟨"BUILD.COMMUTE-NOT-PEQUAL", (.neg (.equal (.hole "B") (.hole "A"))),
    [(.neg (.equal (.hole "A") (.hole "B")))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.var "Y")))) (.equal (.literal (.var "Y")) (.literal (.var "X")))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.equal (.literal (.var "Y")) (.literal (.var "X"))) (.neg (.equal (.literal (.var "X")) (.literal (.var "Y"))))), .step "BUILD.COMMUTE-OR" [1] none⟩,
      ⟨(.or (.equal (.hole "A") (.hole "B")) (.neg (.equal (.hole "B") (.hole "A")))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "B")), ("Y", (.hole "A"))])⟩,
      ⟨(.neg (.equal (.hole "A") (.hole "B"))), .reuse 0⟩,
      ⟨(.neg (.equal (.hole "B") (.hole "A"))), .step "BUILD.MODUS-PONENS-2" [4, 3] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-COMMUTE-NOT-PEQUAL", (.or (.hole "P") (.neg (.equal (.hole "B") (.hole "A")))),
    [(.or (.hole "P") (.neg (.equal (.hole "A") (.hole "B"))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.var "Y")))) (.equal (.literal (.var "Y")) (.literal (.var "X")))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.equal (.literal (.var "Y")) (.literal (.var "X"))) (.neg (.equal (.literal (.var "X")) (.literal (.var "Y"))))), .step "BUILD.COMMUTE-OR" [1] none⟩,
      ⟨(.or (.equal (.hole "A") (.hole "B")) (.neg (.equal (.hole "B") (.hole "A")))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "B")), ("Y", (.hole "A"))])⟩,
      ⟨(.or (.hole "P") (.or (.equal (.hole "A") (.hole "B")) (.neg (.equal (.hole "B") (.hole "A"))))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A") (.hole "B")))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "B") (.hole "A")))), .step "BUILD.DISJOINED-MODUS-PONENS-2" [5, 4] none⟩
    ]⟩,
  ⟨"BUILD.SUBSTITUTE-INTO-NOT-PEQUAL", (.neg (.equal (.hole "C") (.hole "B"))),
    [(.neg (.equal (.hole "A") (.hole "B"))), (.equal (.hole "C") (.hole "A"))], [], [], [],
    [
      ⟨(.or (.equal (.literal (.var "X")) (.literal (.var "Y"))) (.or (.neg (.equal (.literal (.var "Z")) (.literal (.var "X")))) (.neg (.equal (.literal (.var "Z")) (.literal (.var "Y")))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.equal (.hole "A") (.hole "B")) (.or (.neg (.equal (.hole "C") (.hole "A"))) (.neg (.equal (.hole "C") (.hole "B"))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.neg (.equal (.hole "A") (.hole "B"))), .reuse 0⟩,
      ⟨(.or (.neg (.equal (.hole "C") (.hole "A"))) (.neg (.equal (.hole "C") (.hole "B")))), .step "BUILD.MODUS-PONENS-2" [4, 3] none⟩,
      ⟨(.equal (.hole "C") (.hole "A")), .reuse 1⟩,
      ⟨(.neg (.equal (.hole "C") (.hole "B"))), .step "BUILD.MODUS-PONENS" [6, 5] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-SUBSTITUTE-INTO-NOT-PEQUAL-LEMMA-1", (.or (.hole "P") (.or (.neg (.equal (.hole "C") (.hole "A"))) (.neg (.equal (.hole "C") (.hole "B"))))),
    [(.or (.hole "P") (.neg (.equal (.hole "A") (.hole "B"))))], [(.hole "C")], [], [],
    [
      ⟨(.or (.equal (.literal (.var "X")) (.literal (.var "Y"))) (.or (.neg (.equal (.literal (.var "Z")) (.literal (.var "X")))) (.neg (.equal (.literal (.var "Z")) (.literal (.var "Y")))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.equal (.hole "A") (.hole "B")) (.or (.neg (.equal (.hole "C") (.hole "A"))) (.neg (.equal (.hole "C") (.hole "B"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.or (.hole "P") (.or (.equal (.hole "A") (.hole "B")) (.or (.neg (.equal (.hole "C") (.hole "A"))) (.neg (.equal (.hole "C") (.hole "B")))))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A") (.hole "B")))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "C") (.hole "A"))) (.neg (.equal (.hole "C") (.hole "B"))))), .step "BUILD.DISJOINED-MODUS-PONENS-2" [4, 3] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-SUBSTITUTE-INTO-NOT-PEQUAL", (.or (.hole "P") (.neg (.equal (.hole "C") (.hole "B")))),
    [(.or (.hole "P") (.neg (.equal (.hole "A") (.hole "B")))), (.or (.hole "P") (.equal (.hole "C") (.hole "A")))], [], [], [],
    [
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "C") (.hole "A"))) (.neg (.equal (.hole "C") (.hole "B"))))), .step "BUILD.DISJOINED-SUBSTITUTE-INTO-NOT-PEQUAL-LEMMA-1" [0] none⟩,
      ⟨(.or (.hole "P") (.equal (.hole "C") (.hole "A"))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "C") (.hole "B")))), .step "BUILD.DISJOINED-MODUS-PONENS" [3, 2] none⟩
    ]⟩,
  ⟨"BUILD.TRANSITIVITY-OF-PEQUAL", (.equal (.hole "A") (.hole "C")),
    [(.equal (.hole "A") (.hole "B")), (.equal (.hole "B") (.hole "C"))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.var "Y")))) (.or (.neg (.equal (.literal (.var "Y")) (.literal (.var "Z")))) (.equal (.literal (.var "X")) (.literal (.var "Z"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.hole "B"))) (.or (.neg (.equal (.hole "B") (.hole "C"))) (.equal (.hole "A") (.hole "C")))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.equal (.hole "A") (.hole "B")), .reuse 0⟩,
      ⟨(.or (.neg (.equal (.hole "B") (.hole "C"))) (.equal (.hole "A") (.hole "C"))), .step "BUILD.MODUS-PONENS" [4, 3] none⟩,
      ⟨(.equal (.hole "B") (.hole "C")), .reuse 1⟩,
      ⟨(.equal (.hole "A") (.hole "C")), .step "BUILD.MODUS-PONENS" [6, 5] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL-LEMMA-1", (.or (.hole "P") (.equal (.hole "A") (.hole "C"))),
    [(.or (.hole "P") (.equal (.hole "A") (.hole "B"))), (.or (.hole "P") (.equal (.hole "B") (.hole "C")))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.var "Y")))) (.or (.neg (.equal (.literal (.var "Y")) (.literal (.var "Z")))) (.equal (.literal (.var "X")) (.literal (.var "Z"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.hole "B"))) (.or (.neg (.equal (.hole "B") (.hole "C"))) (.equal (.hole "A") (.hole "C")))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A") (.hole "B"))) (.or (.neg (.equal (.hole "B") (.hole "C"))) (.equal (.hole "A") (.hole "C"))))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A") (.hole "B"))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "B") (.hole "C"))) (.equal (.hole "A") (.hole "C")))), .step "BUILD.DISJOINED-MODUS-PONENS" [5, 4] none⟩,
      ⟨(.or (.hole "P") (.equal (.hole "B") (.hole "C"))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A") (.hole "C"))), .step "BUILD.DISJOINED-MODUS-PONENS" [7, 6] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL", (.or (.hole "P") (.equal (.hole "A") (.hole "C"))),
    [(.or (.hole "P") (.equal (.hole "A") (.hole "B"))), (.or (.hole "P") (.equal (.hole "B") (.hole "C")))], [], [], [],
    [
      ⟨(.or (.hole "P") (.equal (.hole "A") (.hole "C"))), .step "BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL-LEMMA-1" [0, 1] none⟩
    ]⟩,
  ⟨"BUILD.NOT-NIL-FROM-T", (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))),
    [(.equal (.hole "A") (.literal (.quote (.symbol "T"))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "T"))))) (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "T"))))) (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A"))])⟩,
      ⟨(.equal (.hole "A") (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))), .step "BUILD.MODUS-PONENS" [3, 2] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-NOT-NIL-FROM-T", (.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))),
    [(.or (.hole "P") (.equal (.hole "A") (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "T"))))) (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "T"))))) (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "T"))))) (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A") (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-MODUS-PONENS" [4, 3] none⟩
    ]⟩,
  ⟨"BUILD.NOT-T-FROM-NIL", (.neg (.equal (.hole "A") (.literal (.quote (.symbol "T"))))),
    [(.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "T"))))) (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "T")))))), .step "BUILD.COMMUTE-OR" [1] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "A") (.literal (.quote (.symbol "T")))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A"))])⟩,
      ⟨(.equal (.hole "A") (.literal (.quote (.symbol "NIL")))), .reuse 0⟩,
      ⟨(.neg (.equal (.hole "A") (.literal (.quote (.symbol "T"))))), .step "BUILD.MODUS-PONENS" [4, 3] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-NOT-T-FROM-NIL", (.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "T")))))),
    [(.or (.hole "P") (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "T"))))) (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "T")))))), .step "BUILD.COMMUTE-OR" [1] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "A") (.literal (.quote (.symbol "T")))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.hole "A") (.literal (.quote (.symbol "T"))))))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "T")))))), .step "BUILD.DISJOINED-MODUS-PONENS" [5, 4] none⟩
    ]⟩,
  ⟨"BUILD.EQUAL-REFLEXIVITY", (.equal (.call "EQUAL" [(.hole "A"), (.hole "A")]) (.literal (.quote (.symbol "T")))),
    [], [(.hole "A")], [], [],
    [
      ⟨(.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "X"))]) (.literal (.quote (.symbol "T")))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "A"), (.hole "A")]) (.literal (.quote (.symbol "T")))), .step "BUILD.INSTANTIATION" [0] (some [("X", (.hole "A"))])⟩
    ]⟩,
  ⟨"BUILD.EQUAL-T-FROM-NOT-NIL", (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))),
    [(.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))))], [], [], [],
    [
      ⟨(.or (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL")))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))) (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))), .reuse 0⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .step "BUILD.MODUS-PONENS-2" [3, 2] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-EQUAL-T-FROM-NOT-NIL", (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))))], [], [], [],
    [
      ⟨(.or (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL")))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))) (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.or (.hole "P") (.or (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))) (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.DISJOINED-MODUS-PONENS-2" [4, 3] none⟩
    ]⟩,
  ⟨"BUILD.EQUAL-NIL-FROM-NOT-T", (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))),
    [(.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.or (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL")))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T")))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.COMMUTE-OR" [1] none⟩,
      ⟨(.or (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))) (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))), .step "BUILD.MODUS-PONENS-2" [4, 3] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-EQUAL-NIL-FROM-NOT-T", (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))),
    [(.or (.hole "P") (.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))))], [], [], [],
    [
      ⟨(.or (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL")))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T")))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.COMMUTE-OR" [1] none⟩,
      ⟨(.or (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))) (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.or (.hole "P") (.or (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))) (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.DISJOINED-MODUS-PONENS-2" [5, 4] none⟩
    ]⟩,
  ⟨"BUILD.PEQUAL-FROM-EQUAL", (.equal (.hole "A") (.hole "B")),
    [(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))], [], [], [],
    [
      ⟨(.or (.equal (.literal (.var "X")) (.literal (.var "Y"))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.or (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL")))) (.equal (.literal (.var "X")) (.literal (.var "Y")))), .step "BUILD.COMMUTE-OR" [1] none⟩,
      ⟨(.or (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))) (.equal (.hole "A") (.hole "B"))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.NOT-NIL-FROM-T" [4] none⟩,
      ⟨(.equal (.hole "A") (.hole "B")), .step "BUILD.MODUS-PONENS-2" [5, 3] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-PEQUAL-FROM-EQUAL", (.or (.hole "P") (.equal (.hole "A") (.hole "B"))),
    [(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.or (.equal (.literal (.var "X")) (.literal (.var "Y"))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.or (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL")))) (.equal (.literal (.var "X")) (.literal (.var "Y")))), .step "BUILD.COMMUTE-OR" [1] none⟩,
      ⟨(.or (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))) (.equal (.hole "A") (.hole "B"))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.or (.hole "P") (.or (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))) (.equal (.hole "A") (.hole "B")))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-NOT-NIL-FROM-T" [5] none⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A") (.hole "B"))), .step "BUILD.DISJOINED-MODUS-PONENS-2" [6, 4] none⟩
    ]⟩,
  ⟨"BUILD.NOT-EQUAL-FROM-NOT-PEQUAL", (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))),
    [(.neg (.equal (.hole "A") (.hole "B")))], [], [], [],
    [
      ⟨(.or (.equal (.literal (.var "X")) (.literal (.var "Y"))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.or (.equal (.hole "A") (.hole "B")) (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.neg (.equal (.hole "A") (.hole "B"))), .reuse 0⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))), .step "BUILD.MODUS-PONENS-2" [3, 2] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-NOT-EQUAL-FROM-NOT-PEQUAL", (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))),
    [(.or (.hole "P") (.neg (.equal (.hole "A") (.hole "B"))))], [], [], [],
    [
      ⟨(.or (.equal (.literal (.var "X")) (.literal (.var "Y"))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.or (.equal (.hole "A") (.hole "B")) (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.or (.hole "P") (.or (.equal (.hole "A") (.hole "B")) (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A") (.hole "B")))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.DISJOINED-MODUS-PONENS-2" [4, 3] none⟩
    ]⟩,
  ⟨"BUILD.COMMUTE-EQUAL", (.equal (.call "EQUAL" [(.hole "B"), (.hole "A")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))], [], [], [],
    [
      ⟨(.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.call "EQUAL" [(.literal (.var "Y")), (.literal (.var "X"))])), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "B"), (.hole "A")]) (.call "EQUAL" [(.hole "A"), (.hole "B")])), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "B")), ("Y", (.hole "A"))])⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "B"), (.hole "A")]) (.literal (.quote (.symbol "T")))), .step "BUILD.TRANSITIVITY-OF-PEQUAL" [2, 3] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-COMMUTE-EQUAL", (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "B"), (.hole "A")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.call "EQUAL" [(.literal (.var "Y")), (.literal (.var "X"))])), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "B"), (.hole "A")]) (.call "EQUAL" [(.hole "A"), (.hole "B")])), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "B")), ("Y", (.hole "A"))])⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "B"), (.hole "A")]) (.call "EQUAL" [(.hole "A"), (.hole "B")]))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "B"), (.hole "A")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL" [3, 4] none⟩
    ]⟩,
  ⟨"BUILD.EQUAL-FROM-PEQUAL", (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.hole "A") (.hole "B"))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.var "Y")))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.hole "B"))) (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.equal (.hole "A") (.hole "B")), .reuse 0⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .step "BUILD.MODUS-PONENS" [3, 2] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-EQUAL-FROM-PEQUAL", (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.hole "A") (.hole "B")))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.var "Y")))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.hole "B"))) (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A") (.hole "B"))) (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A") (.hole "B"))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.DISJOINED-MODUS-PONENS" [4, 3] none⟩
    ]⟩,
  ⟨"BUILD.NOT-PEQUAL-FROM-NOT-EQUAL", (.neg (.equal (.hole "A") (.hole "B"))),
    [(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.var "Y")))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.or (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T")))) (.neg (.equal (.literal (.var "X")) (.literal (.var "Y"))))), .step "BUILD.COMMUTE-OR" [1] none⟩,
      ⟨(.or (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))) (.neg (.equal (.hole "A") (.hole "B")))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))), .reuse 0⟩,
      ⟨(.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.NOT-T-FROM-NIL" [4] none⟩,
      ⟨(.neg (.equal (.hole "A") (.hole "B"))), .step "BUILD.MODUS-PONENS-2" [5, 3] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-NOT-PEQUAL-FROM-NOT-EQUAL", (.or (.hole "P") (.neg (.equal (.hole "A") (.hole "B")))),
    [(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.var "Y")))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.or (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T")))) (.neg (.equal (.literal (.var "X")) (.literal (.var "Y"))))), .step "BUILD.COMMUTE-OR" [1] none⟩,
      ⟨(.or (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))) (.neg (.equal (.hole "A") (.hole "B")))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.or (.hole "P") (.or (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))) (.neg (.equal (.hole "A") (.hole "B"))))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.DISJOINED-NOT-T-FROM-NIL" [5] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A") (.hole "B")))), .step "BUILD.DISJOINED-MODUS-PONENS-2" [6, 4] none⟩
    ]⟩,
  ⟨"BUILD.TRANSITIVITY-OF-EQUAL", (.equal (.call "EQUAL" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), (.equal (.call "EQUAL" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "EQUAL" [(.literal (.var "Y")), (.literal (.var "Z"))]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Z"))]) (.literal (.quote (.symbol "T")))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "EQUAL" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.or (.neg (.equal (.call "EQUAL" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.MODUS-PONENS" [4, 3] none⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T")))), .reuse 1⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T")))), .step "BUILD.MODUS-PONENS" [6, 5] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-TRANSITIVITY-OF-EQUAL", (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "EQUAL" [(.literal (.var "Y")), (.literal (.var "Z"))]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Z"))]) (.literal (.quote (.symbol "T")))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "EQUAL" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "EQUAL" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.call "EQUAL" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "EQUAL" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.DISJOINED-MODUS-PONENS" [5, 4] none⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.DISJOINED-MODUS-PONENS" [7, 6] none⟩
    ]⟩,
  ⟨"BUILD.NOT-PEQUAL-CONSTANTS", (.neg (.equal (.hole "C1") (.hole "C2"))),
    [], [(.hole "C1"), (.hole "C2")], [], [(.constant (.hole "C1")), (.constant (.hole "C2")), (.distinct (.hole "C1") (.hole "C2"))],
    [
      ⟨(.equal (.call "EQUAL" [(.hole "C1"), (.hole "C2")]) (.literal (.quote (.symbol "NIL")))), .step "BUILD.BASE-EVAL" [] none⟩,
      ⟨(.neg (.equal (.hole "C1") (.hole "C2"))), .step "BUILD.NOT-PEQUAL-FROM-NOT-EQUAL" [0] none⟩
    ]⟩,
  ⟨"BUILD.IF-WHEN-NOT-NIL", (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "B")),
    [(.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))], [(.hole "B"), (.hole "C")], [], [],
    [
      ⟨(.or (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL")))) (.equal (.call "IF" [(.literal (.var "X")), (.literal (.var "Y")), (.literal (.var "Z"))]) (.literal (.var "Y")))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.or (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))) (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "B"))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))), .reuse 0⟩,
      ⟨(.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "B")), .step "BUILD.MODUS-PONENS-2" [3, 2] none⟩
    ]⟩,
  ⟨"BUILD.IF-WHEN-NIL", (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "C")),
    [(.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))], [(.hole "B"), (.hole "C")], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IF" [(.literal (.var "X")), (.literal (.var "Y")), (.literal (.var "Z"))]) (.literal (.var "Z")))), .step "BUILD.AXIOM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "C"))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.equal (.hole "A") (.literal (.quote (.symbol "NIL")))), .reuse 0⟩,
      ⟨(.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "C")), .step "BUILD.MODUS-PONENS" [3, 2] none⟩
    ]⟩,
  ⟨"BUILD.IFF-T-FROM-NOT-PEQUAL-NIL", (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T")))),
    [(.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))], [], [], [],
    [
      ⟨(.or (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL")))) (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))) (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A"))])⟩,
      ⟨(.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))), .reuse 0⟩,
      ⟨(.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T")))), .step "BUILD.MODUS-PONENS-2" [3, 2] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-IFF-T-FROM-NOT-PEQUAL-NIL", (.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))))], [], [], [],
    [
      ⟨(.or (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL")))) (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))) (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A"))])⟩,
      ⟨(.or (.hole "P") (.or (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))) (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T")))))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.DISJOINED-MODUS-PONENS-2" [4, 3] none⟩
    ]⟩,
  ⟨"BUILD.NOT-PEQUAL-NIL-FROM-IFF-T", (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))),
    [(.neg (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "NIL")))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A"))])⟩,
      ⟨(.or (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "NIL")))) (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.COMMUTE-OR" [2] none⟩,
      ⟨(.neg (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "NIL"))))), .reuse 0⟩,
      ⟨(.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))), .step "BUILD.MODUS-PONENS-2" [4, 3] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-NOT-PEQUAL-NIL-FROM-IFF-T", (.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))),
    [(.or (.hole "P") (.neg (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "NIL"))))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A"))])⟩,
      ⟨(.or (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "NIL")))) (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.COMMUTE-OR" [2] none⟩,
      ⟨(.or (.hole "P") (.or (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "NIL")))) (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "NIL")))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-MODUS-PONENS-2" [5, 4] none⟩
    ]⟩,
  ⟨"BUILD.IFF-T-FROM-NOT-NIL", (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))),
    [(.neg (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))))], [], [], [],
    [
      ⟨(.or (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL")))) (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))) (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.neg (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))), .reuse 0⟩,
      ⟨(.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .step "BUILD.MODUS-PONENS-2" [3, 2] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-IFF-T-FROM-NOT-NIL", (.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.neg (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))))], [], [], [],
    [
      ⟨(.or (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "NIL")))) (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))) (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.or (.hole "P") (.or (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))) (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.DISJOINED-MODUS-PONENS-2" [4, 3] none⟩
    ]⟩,
  ⟨"BUILD.IFF-REFLEXIVITY", (.equal (.call "IFF" [(.hole "A"), (.hole "A")]) (.literal (.quote (.symbol "T")))),
    [], [(.hole "A")], [], [],
    [
      ⟨(.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "X"))]) (.literal (.quote (.symbol "T")))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.equal (.call "IFF" [(.hole "A"), (.hole "A")]) (.literal (.quote (.symbol "T")))), .step "BUILD.INSTANTIATION" [0] (some [("X", (.hole "A"))])⟩
    ]⟩,
  ⟨"BUILD.COMMUTE-IFF", (.equal (.call "IFF" [(.hole "B"), (.hole "A")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))], [], [], [],
    [
      ⟨(.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "Y"))]) (.call "IFF" [(.literal (.var "Y")), (.literal (.var "X"))])), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.equal (.call "IFF" [(.hole "B"), (.hole "A")]) (.call "IFF" [(.hole "A"), (.hole "B")])), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "B")), ("Y", (.hole "A"))])⟩,
      ⟨(.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.equal (.call "IFF" [(.hole "B"), (.hole "A")]) (.literal (.quote (.symbol "T")))), .step "BUILD.TRANSITIVITY-OF-PEQUAL" [2, 3] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-COMMUTE-IFF", (.or (.hole "P") (.equal (.call "IFF" [(.hole "B"), (.hole "A")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "Y"))]) (.call "IFF" [(.literal (.var "Y")), (.literal (.var "X"))])), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.equal (.call "IFF" [(.hole "B"), (.hole "A")]) (.call "IFF" [(.hole "A"), (.hole "B")])), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "B")), ("Y", (.hole "A"))])⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "B"), (.hole "A")]) (.call "IFF" [(.hole "A"), (.hole "B")]))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "B"), (.hole "A")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL" [3, 4] none⟩
    ]⟩,
  ⟨"BUILD.TRANSITIVITY-OF-IFF", (.equal (.call "IFF" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), (.equal (.call "IFF" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "IFF" [(.literal (.var "Y")), (.literal (.var "Z"))]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "Z"))]) (.literal (.quote (.symbol "T")))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "IFF" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.MODUS-PONENS" [4, 3] none⟩,
      ⟨(.equal (.call "IFF" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T")))), .reuse 1⟩,
      ⟨(.equal (.call "IFF" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T")))), .step "BUILD.MODUS-PONENS" [6, 5] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-TRANSITIVITY-OF-IFF", (.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), (.or (.hole "P") (.equal (.call "IFF" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "IFF" [(.literal (.var "Y")), (.literal (.var "Z"))]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "Z"))]) (.literal (.quote (.symbol "T")))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "IFF" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A")), ("Y", (.hole "B")), ("Z", (.hole "C"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))) (.or (.neg (.equal (.call "IFF" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T"))))))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.call "IFF" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.DISJOINED-MODUS-PONENS" [5, 4] none⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))), .reuse 1⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.DISJOINED-MODUS-PONENS" [7, 6] none⟩
    ]⟩,
  ⟨"BUILD.IFF-FROM-PEQUAL", (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.hole "A") (.hole "B"))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.var "Y")))) (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.hole "B"))) (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.equal (.hole "A") (.hole "B")), .reuse 0⟩,
      ⟨(.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .step "BUILD.MODUS-PONENS" [3, 2] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-IFF-FROM-PEQUAL", (.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.hole "A") (.hole "B")))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.var "Y")))) (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.hole "B"))) (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A") (.hole "B"))) (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A") (.hole "B"))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.DISJOINED-MODUS-PONENS" [4, 3] none⟩
    ]⟩,
  ⟨"BUILD.IFF-FROM-EQUAL", (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .reuse 0⟩,
      ⟨(.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), .step "BUILD.MODUS-PONENS" [3, 2] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-IFF-FROM-EQUAL", (.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.call "EQUAL" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.var "Y"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A")), ("Y", (.hole "B"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))) (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), .step "BUILD.DISJOINED-MODUS-PONENS" [4, 3] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-NEGATIVE-LIT-FROM-PEQUAL-NIL", (.or (.hole "P") (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL")))))),
    [(.or (.hole "P") (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "NOT" [(.literal (.var "X"))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.literal (.var "X"))]) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-NOT-NIL-FROM-T" [1] none⟩,
      ⟨(.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))) (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL")))))), .step "BUILD.DISJOINED-MODUS-PONENS" [5, 4] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-PEQUAL-NIL-FROM-NEGATIVE-LIT", (.or (.hole "P") (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))),
    [(.or (.hole "P") (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))))], [], [], [],
    [
      ⟨(.or (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL")))) (.equal (.call "NOT" [(.literal (.var "X"))]) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.equal (.call "NOT" [(.literal (.var "X"))]) (.literal (.quote (.symbol "NIL")))) (.equal (.literal (.var "X")) (.literal (.quote (.symbol "NIL"))))), .step "BUILD.COMMUTE-OR" [1] none⟩,
      ⟨(.or (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL")))) (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))), .step "BUILD.INSTANTIATION" [2] (some [("X", (.hole "A"))])⟩,
      ⟨(.or (.hole "P") (.or (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL")))) (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))), .step "BUILD.EXPANSION" [3] none⟩,
      ⟨(.or (.hole "P") (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL")))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))), .step "BUILD.DISJOINED-MODUS-PONENS-2" [5, 4] none⟩
    ]⟩,
  ⟨"BUILD.DISJOINED-IFF-WHEN-NOT-NIL", (.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL")))))], [], [], [],
    [
      ⟨(.or (.neg (.equal (.call "NOT" [(.literal (.var "X"))]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.literal (.var "X")), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.THEOREM" [] none⟩,
      ⟨(.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.INSTANTIATION" [1] (some [("X", (.hole "A"))])⟩,
      ⟨(.or (.hole "P") (.or (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))) (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T")))))), .step "BUILD.EXPANSION" [2] none⟩,
      ⟨(.or (.hole "P") (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))), .reuse 0⟩,
      ⟨(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T"))))), .step "BUILD.DISJOINED-MODUS-PONENS" [4, 3] none⟩
    ]⟩
 ]

end Silmaril.Milawa.Level3
