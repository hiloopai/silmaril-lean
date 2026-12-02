module

public import Silmaril.Logic.Milawa.Level3.Fixed.Defs

/-! Fixed guards and recipes from the pinned Level 3 source books. -/

@[expose] public section

namespace Silmaril.Milawa.Level3.Fixed

def clause_aux_disjoined_update_clause_twiddle : Schema :=
  ⟨"CLAUSE.AUX-DISJOINED-UPDATE-CLAUSE-TWIDDLE", (.or (.hole "P") (.or (.or (.hole "S") (.hole "Q")) (.hole "R"))),
    [(.or (.hole "R") (.or (.or (.hole "P") (.hole "Q")) (.hole "S")))], [], [], []⟩

def build_reflexivity : Schema :=
  ⟨"BUILD.REFLEXIVITY", (.equal (.hole "A") (.hole "A")),
    [], [(.hole "A")], [], []⟩

def build_commute_pequal : Schema :=
  ⟨"BUILD.COMMUTE-PEQUAL", (.equal (.hole "B") (.hole "A")),
    [(.equal (.hole "A") (.hole "B"))], [], [], []⟩

def build_disjoined_commute_pequal : Schema :=
  ⟨"BUILD.DISJOINED-COMMUTE-PEQUAL", (.or (.hole "P") (.equal (.hole "B") (.hole "A"))),
    [(.or (.hole "P") (.equal (.hole "A") (.hole "B")))], [], [], []⟩

def build_commute_not_pequal : Schema :=
  ⟨"BUILD.COMMUTE-NOT-PEQUAL", (.neg (.equal (.hole "B") (.hole "A"))),
    [(.neg (.equal (.hole "A") (.hole "B")))], [], [], []⟩

def build_disjoined_commute_not_pequal : Schema :=
  ⟨"BUILD.DISJOINED-COMMUTE-NOT-PEQUAL", (.or (.hole "P") (.neg (.equal (.hole "B") (.hole "A")))),
    [(.or (.hole "P") (.neg (.equal (.hole "A") (.hole "B"))))], [], [], []⟩

def build_substitute_into_not_pequal : Schema :=
  ⟨"BUILD.SUBSTITUTE-INTO-NOT-PEQUAL", (.neg (.equal (.hole "C") (.hole "B"))),
    [(.neg (.equal (.hole "A") (.hole "B"))), (.equal (.hole "C") (.hole "A"))], [], [], []⟩

def build_disjoined_substitute_into_not_pequal_lemma_1 : Schema :=
  ⟨"BUILD.DISJOINED-SUBSTITUTE-INTO-NOT-PEQUAL-LEMMA-1", (.or (.hole "P") (.or (.neg (.equal (.hole "C") (.hole
    "A"))) (.neg (.equal (.hole "C") (.hole "B"))))),
    [(.or (.hole "P") (.neg (.equal (.hole "A") (.hole "B"))))], [(.hole "C")], [], []⟩

def build_disjoined_substitute_into_not_pequal : Schema :=
  ⟨"BUILD.DISJOINED-SUBSTITUTE-INTO-NOT-PEQUAL", (.or (.hole "P") (.neg (.equal (.hole "C") (.hole "B")))),
    [(.or (.hole "P") (.neg (.equal (.hole "A") (.hole "B")))), (.or (.hole "P") (.equal (.hole "C") (.hole "A")))],
      [], [], []⟩

def build_transitivity_of_pequal : Schema :=
  ⟨"BUILD.TRANSITIVITY-OF-PEQUAL", (.equal (.hole "A") (.hole "C")),
    [(.equal (.hole "A") (.hole "B")), (.equal (.hole "B") (.hole "C"))], [], [], []⟩

def build_disjoined_transitivity_of_pequal_lemma_1 : Schema :=
  ⟨"BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL-LEMMA-1", (.or (.hole "P") (.equal (.hole "A") (.hole "C"))),
    [(.or (.hole "P") (.equal (.hole "A") (.hole "B"))), (.or (.hole "P") (.equal (.hole "B") (.hole "C")))], [],
      [], []⟩

def build_disjoined_transitivity_of_pequal : Schema :=
  ⟨"BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL", (.or (.hole "P") (.equal (.hole "A") (.hole "C"))),
    [(.or (.hole "P") (.equal (.hole "A") (.hole "B"))), (.or (.hole "P") (.equal (.hole "B") (.hole "C")))], [],
      [], []⟩

def build_not_nil_from_t : Schema :=
  ⟨"BUILD.NOT-NIL-FROM-T", (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))),
    [(.equal (.hole "A") (.literal (.quote (.symbol "T"))))], [], [], []⟩

def build_disjoined_not_nil_from_t : Schema :=
  ⟨"BUILD.DISJOINED-NOT-NIL-FROM-T", (.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol
    "NIL")))))),
    [(.or (.hole "P") (.equal (.hole "A") (.literal (.quote (.symbol "T")))))], [], [], []⟩

def build_not_t_from_nil : Schema :=
  ⟨"BUILD.NOT-T-FROM-NIL", (.neg (.equal (.hole "A") (.literal (.quote (.symbol "T"))))),
    [(.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))], [], [], []⟩

def build_disjoined_not_t_from_nil : Schema :=
  ⟨"BUILD.DISJOINED-NOT-T-FROM-NIL", (.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol
    "T")))))),
    [(.or (.hole "P") (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))], [], [], []⟩

def build_equal_reflexivity : Schema :=
  ⟨"BUILD.EQUAL-REFLEXIVITY", (.equal (.call "EQUAL" [(.hole "A"), (.hole "A")]) (.literal (.quote (.symbol "T")))),
    [], [(.hole "A")], [], []⟩

def build_equal_t_from_not_nil : Schema :=
  ⟨"BUILD.EQUAL-T-FROM-NOT-NIL", (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol
    "T")))),
    [(.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))))], [], [], []⟩

def build_disjoined_equal_t_from_not_nil : Schema :=
  ⟨"BUILD.DISJOINED-EQUAL-T-FROM-NOT-NIL", (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")])
    (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol
      "NIL"))))))], [], [], []⟩

def build_equal_nil_from_not_t : Schema :=
  ⟨"BUILD.EQUAL-NIL-FROM-NOT-T", (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol
    "NIL")))),
    [(.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))], [], [], []⟩

def build_disjoined_equal_nil_from_not_t : Schema :=
  ⟨"BUILD.DISJOINED-EQUAL-NIL-FROM-NOT-T", (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")])
    (.literal (.quote (.symbol "NIL"))))),
    [(.or (.hole "P") (.neg (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol
      "T"))))))], [], [], []⟩

def build_pequal_from_equal : Schema :=
  ⟨"BUILD.PEQUAL-FROM-EQUAL", (.equal (.hole "A") (.hole "B")),
    [(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))], [], [], []⟩

def build_disjoined_pequal_from_equal : Schema :=
  ⟨"BUILD.DISJOINED-PEQUAL-FROM-EQUAL", (.or (.hole "P") (.equal (.hole "A") (.hole "B"))),
    [(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))], [],
      [], []⟩

def build_not_equal_from_not_pequal : Schema :=
  ⟨"BUILD.NOT-EQUAL-FROM-NOT-PEQUAL", (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol
    "NIL")))),
    [(.neg (.equal (.hole "A") (.hole "B")))], [], [], []⟩

def build_disjoined_not_equal_from_not_pequal : Schema :=
  ⟨"BUILD.DISJOINED-NOT-EQUAL-FROM-NOT-PEQUAL", (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")])
    (.literal (.quote (.symbol "NIL"))))),
    [(.or (.hole "P") (.neg (.equal (.hole "A") (.hole "B"))))], [], [], []⟩

def build_commute_equal : Schema :=
  ⟨"BUILD.COMMUTE-EQUAL", (.equal (.call "EQUAL" [(.hole "B"), (.hole "A")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))], [], [], []⟩

def build_disjoined_commute_equal : Schema :=
  ⟨"BUILD.DISJOINED-COMMUTE-EQUAL", (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "B"), (.hole "A")]) (.literal
    (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))], [],
      [], []⟩

def build_equal_from_pequal : Schema :=
  ⟨"BUILD.EQUAL-FROM-PEQUAL", (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.hole "A") (.hole "B"))], [], [], []⟩

def build_disjoined_equal_from_pequal : Schema :=
  ⟨"BUILD.DISJOINED-EQUAL-FROM-PEQUAL", (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")])
    (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.hole "A") (.hole "B")))], [], [], []⟩

def build_not_pequal_from_not_equal : Schema :=
  ⟨"BUILD.NOT-PEQUAL-FROM-NOT-EQUAL", (.neg (.equal (.hole "A") (.hole "B"))),
    [(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL"))))], [], [], []⟩

def build_disjoined_not_pequal_from_not_equal : Schema :=
  ⟨"BUILD.DISJOINED-NOT-PEQUAL-FROM-NOT-EQUAL", (.or (.hole "P") (.neg (.equal (.hole "A") (.hole "B")))),
    [(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))))], [],
      [], []⟩

def build_transitivity_of_equal : Schema :=
  ⟨"BUILD.TRANSITIVITY-OF-EQUAL", (.equal (.call "EQUAL" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol
    "T")))),
    [(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), (.equal (.call "EQUAL"
      [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))], [], [], []⟩

def build_disjoined_transitivity_of_equal : Schema :=
  ⟨"BUILD.DISJOINED-TRANSITIVITY-OF-EQUAL", (.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "C")])
    (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), (.or
      (.hole "P") (.equal (.call "EQUAL" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T")))))], [], [],
      []⟩

def build_not_pequal_constants : Schema :=
  ⟨"BUILD.NOT-PEQUAL-CONSTANTS", (.neg (.equal (.hole "C1") (.hole "C2"))),
    [], [(.hole "C1"), (.hole "C2")], [], [(.constant (.hole "C1")), (.constant (.hole "C2")), (.distinct (.hole
      "C1") (.hole "C2"))]⟩

def build_if_when_not_nil : Schema :=
  ⟨"BUILD.IF-WHEN-NOT-NIL", (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "B")),
    [(.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))], [(.hole "B"), (.hole "C")], [], []⟩

def build_if_when_nil : Schema :=
  ⟨"BUILD.IF-WHEN-NIL", (.equal (.call "IF" [(.hole "A"), (.hole "B"), (.hole "C")]) (.hole "C")),
    [(.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))], [(.hole "B"), (.hole "C")], [], []⟩

def build_iff_t_from_not_pequal_nil : Schema :=
  ⟨"BUILD.IFF-T-FROM-NOT-PEQUAL-NIL", (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))])
    (.literal (.quote (.symbol "T")))),
    [(.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))], [], [], []⟩

def build_disjoined_iff_t_from_not_pequal_nil : Schema :=
  ⟨"BUILD.DISJOINED-IFF-T-FROM-NOT-PEQUAL-NIL", (.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.literal
    (.quote (.symbol "T")))]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))))], [], [], []⟩

def build_not_pequal_nil_from_iff_t : Schema :=
  ⟨"BUILD.NOT-PEQUAL-NIL-FROM-IFF-T", (.neg (.equal (.hole "A") (.literal (.quote (.symbol "NIL"))))),
    [(.neg (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote (.symbol
      "NIL")))))], [], [], []⟩

def build_disjoined_not_pequal_nil_from_iff_t : Schema :=
  ⟨"BUILD.DISJOINED-NOT-PEQUAL-NIL-FROM-IFF-T", (.or (.hole "P") (.neg (.equal (.hole "A") (.literal (.quote
    (.symbol "NIL")))))),
    [(.or (.hole "P") (.neg (.equal (.call "IFF" [(.hole "A"), (.literal (.quote (.symbol "T")))]) (.literal (.quote
      (.symbol "NIL"))))))], [], [], []⟩

def build_iff_t_from_not_nil : Schema :=
  ⟨"BUILD.IFF-T-FROM-NOT-NIL", (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))),
    [(.neg (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "NIL")))))], [], [], []⟩

def build_disjoined_iff_t_from_not_nil : Schema :=
  ⟨"BUILD.DISJOINED-IFF-T-FROM-NOT-NIL", (.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal
    (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.neg (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol
      "NIL"))))))], [], [], []⟩

def build_iff_reflexivity : Schema :=
  ⟨"BUILD.IFF-REFLEXIVITY", (.equal (.call "IFF" [(.hole "A"), (.hole "A")]) (.literal (.quote (.symbol "T")))),
    [], [(.hole "A")], [], []⟩

def build_commute_iff : Schema :=
  ⟨"BUILD.COMMUTE-IFF", (.equal (.call "IFF" [(.hole "B"), (.hole "A")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))], [], [], []⟩

def build_disjoined_commute_iff : Schema :=
  ⟨"BUILD.DISJOINED-COMMUTE-IFF", (.or (.hole "P") (.equal (.call "IFF" [(.hole "B"), (.hole "A")]) (.literal
    (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))], [], [],
      []⟩

def build_transitivity_of_iff : Schema :=
  ⟨"BUILD.TRANSITIVITY-OF-IFF", (.equal (.call "IFF" [(.hole "A"), (.hole "C")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))), (.equal (.call "IFF"
      [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T"))))], [], [], []⟩

def build_disjoined_transitivity_of_iff : Schema :=
  ⟨"BUILD.DISJOINED-TRANSITIVITY-OF-IFF", (.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "C")])
    (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))), (.or
      (.hole "P") (.equal (.call "IFF" [(.hole "B"), (.hole "C")]) (.literal (.quote (.symbol "T")))))], [], [], []⟩

def build_iff_from_pequal : Schema :=
  ⟨"BUILD.IFF-FROM-PEQUAL", (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.hole "A") (.hole "B"))], [], [], []⟩

def build_disjoined_iff_from_pequal : Schema :=
  ⟨"BUILD.DISJOINED-IFF-FROM-PEQUAL", (.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal
    (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.hole "A") (.hole "B")))], [], [], []⟩

def build_iff_from_equal : Schema :=
  ⟨"BUILD.IFF-FROM-EQUAL", (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))),
    [(.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T"))))], [], [], []⟩

def build_disjoined_iff_from_equal : Schema :=
  ⟨"BUILD.DISJOINED-IFF-FROM-EQUAL", (.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.hole "B")]) (.literal
    (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "EQUAL" [(.hole "A"), (.hole "B")]) (.literal (.quote (.symbol "T")))))], [],
      [], []⟩

def build_disjoined_negative_lit_from_pequal_nil : Schema :=
  ⟨"BUILD.DISJOINED-NEGATIVE-LIT-FROM-PEQUAL-NIL", (.or (.hole "P") (.neg (.equal (.call "NOT" [(.hole "A")])
    (.literal (.quote (.symbol "NIL")))))),
    [(.or (.hole "P") (.equal (.hole "A") (.literal (.quote (.symbol "NIL")))))], [], [], []⟩

def build_disjoined_pequal_nil_from_negative_lit : Schema :=
  ⟨"BUILD.DISJOINED-PEQUAL-NIL-FROM-NEGATIVE-LIT", (.or (.hole "P") (.equal (.hole "A") (.literal (.quote (.symbol
    "NIL"))))),
    [(.or (.hole "P") (.neg (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL"))))))], [], [], []⟩

def build_disjoined_iff_when_not_nil : Schema :=
  ⟨"BUILD.DISJOINED-IFF-WHEN-NOT-NIL", (.or (.hole "P") (.equal (.call "IFF" [(.hole "A"), (.literal (.quote
    (.symbol "T")))]) (.literal (.quote (.symbol "T"))))),
    [(.or (.hole "P") (.equal (.call "NOT" [(.hole "A")]) (.literal (.quote (.symbol "NIL")))))], [], [], []⟩

def schemas : List Schema :=
  [clause_aux_disjoined_update_clause_twiddle,
   build_reflexivity,
   build_commute_pequal,
   build_disjoined_commute_pequal,
   build_commute_not_pequal,
   build_disjoined_commute_not_pequal,
   build_substitute_into_not_pequal,
   build_disjoined_substitute_into_not_pequal_lemma_1,
   build_disjoined_substitute_into_not_pequal,
   build_transitivity_of_pequal,
   build_disjoined_transitivity_of_pequal_lemma_1,
   build_disjoined_transitivity_of_pequal,
   build_not_nil_from_t,
   build_disjoined_not_nil_from_t,
   build_not_t_from_nil,
   build_disjoined_not_t_from_nil,
   build_equal_reflexivity,
   build_equal_t_from_not_nil,
   build_disjoined_equal_t_from_not_nil,
   build_equal_nil_from_not_t,
   build_disjoined_equal_nil_from_not_t,
   build_pequal_from_equal,
   build_disjoined_pequal_from_equal,
   build_not_equal_from_not_pequal,
   build_disjoined_not_equal_from_not_pequal,
   build_commute_equal,
   build_disjoined_commute_equal,
   build_equal_from_pequal,
   build_disjoined_equal_from_pequal,
   build_not_pequal_from_not_equal,
   build_disjoined_not_pequal_from_not_equal,
   build_transitivity_of_equal,
   build_disjoined_transitivity_of_equal,
   build_not_pequal_constants,
   build_if_when_not_nil,
   build_if_when_nil,
   build_iff_t_from_not_pequal_nil,
   build_disjoined_iff_t_from_not_pequal_nil,
   build_not_pequal_nil_from_iff_t,
   build_disjoined_not_pequal_nil_from_iff_t,
   build_iff_t_from_not_nil,
   build_disjoined_iff_t_from_not_nil,
   build_iff_reflexivity,
   build_commute_iff,
   build_disjoined_commute_iff,
   build_transitivity_of_iff,
   build_disjoined_transitivity_of_iff,
   build_iff_from_pequal,
   build_disjoined_iff_from_pequal,
   build_iff_from_equal,
   build_disjoined_iff_from_equal,
   build_disjoined_negative_lit_from_pequal_nil,
   build_disjoined_pequal_nil_from_negative_lit,
   build_disjoined_iff_when_not_nil]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem schemas_bound : schemas.all Schema.bound = true := by decide

end Silmaril.Milawa.Level3.Fixed
