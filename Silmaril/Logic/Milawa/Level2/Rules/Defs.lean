module

public import Silmaril.Logic.Milawa.Level2.Defs

/-!
# Pinned Level 2 propositional recipes

The declarations follow the named builders in ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. The five primitive recipe steps lower
to Level 1. The other functions compose those steps using the named source
derivation, including helper derivations that have no dispatcher entries.
-/

public section

namespace Silmaril.Milawa.Level2

local prefix:75 "∼" => Pattern.neg
local infixr:55 " ⋎ " => Pattern.disj

-- ACL2/build/prop.lisp:42, build.commute-or.
private def buildCommuteOr (a b : Pattern) (x : Recipe) : Recipe :=
  let line2 := Recipe.step .schema (∼a ⋎ a) []
  Recipe.step .cut (b ⋎ a) [x, line2]

-- ACL2/build/prop.lisp:49, build.right-expansion.
private def buildRightExpansion (a b : Pattern) (x : Recipe) : Recipe :=
  let line2 := Recipe.step .expansion (b ⋎ a) [x]
  buildCommuteOr b a line2

-- ACL2/build/prop.lisp:57, build.modus-ponens.
private def buildModusPonens (a b : Pattern) (x y : Recipe) : Recipe :=
  let line2 := buildRightExpansion a b x
  let line4 := Recipe.step .cut (b ⋎ b) [line2, y]
  Recipe.step .contraction (b) [line4]

-- ACL2/build/prop.lisp:67, build.modus-ponens-2.
private def buildModusPonens2 (a b : Pattern) (x y : Recipe) : Recipe :=
  let line2 := buildRightExpansion (∼a) b x
  let line4 := Recipe.step .cut (b ⋎ b) [y, line2]
  Recipe.step .contraction (b) [line4]

-- ACL2/build/prop.lisp:77, build.right-associativity.
private def buildRightAssociativity (a b c : Pattern) (x : Recipe) : Recipe :=
  let line2 := buildCommuteOr (a ⋎ b) c x
  let line3 := Recipe.step .associativity ((c ⋎ a) ⋎ b) [line2]
  let line4 := buildCommuteOr (c ⋎ a) b line3
  let line5 := Recipe.step .associativity ((b ⋎ c) ⋎ a) [line4]
  buildCommuteOr (b ⋎ c) a line5

-- ACL2/build/prop.lisp:87, build.disjoined-left-expansion.
private def buildDisjoinedLeftExpansion (a b p : Pattern) (x : Recipe) : Recipe :=
  let line2 := buildCommuteOr p a x
  let line3 := Recipe.step .expansion (b ⋎ a ⋎ p) [line2]
  let line4 := Recipe.step .associativity ((b ⋎ a) ⋎ p) [line3]
  buildCommuteOr (b ⋎ a) p line4

-- ACL2/build/prop.lisp:97, build.disjoined-right-expansion.
private def buildDisjoinedRightExpansion (a b p : Pattern) (x : Recipe) : Recipe :=
  let line2 := Recipe.step .expansion (b ⋎ p ⋎ a) [x]
  let line3 := Recipe.step .associativity ((b ⋎ p) ⋎ a) [line2]
  let line4 := buildCommuteOr (b ⋎ p) a line3
  let line5 := Recipe.step .associativity ((a ⋎ b) ⋎ p) [line4]
  buildCommuteOr (a ⋎ b) p line5

-- ACL2/build/prop.lisp:108, build.disjoined-contraction.
private def buildDisjoinedContraction (a p : Pattern) (x : Recipe) : Recipe :=
  let line2 := Recipe.step .associativity ((p ⋎ a) ⋎ a) [x]
  let line3 := buildCommuteOr (p ⋎ a) a line2
  let line4 := Recipe.step .expansion (p ⋎ a ⋎ p ⋎ a) [line3]
  let line5 := Recipe.step .associativity ((p ⋎ a) ⋎ p ⋎ a) [line4]
  Recipe.step .contraction (p ⋎ a) [line5]

-- ACL2/build/prop.lisp:118, build.cancel-neg-neg.
private def buildCancelNegNeg (a : Pattern) (x : Recipe) : Recipe :=
  let line2 := Recipe.step .schema (∼a ⋎ a) []
  buildModusPonens2 (∼a) a x line2

-- ACL2/build/prop.lisp:125, build.insert-neg-neg.
private def buildInsertNegNeg (a : Pattern) (x : Recipe) : Recipe :=
  let line1 := Recipe.step .schema (∼(∼a) ⋎ ∼a) []
  let line2 := buildCommuteOr (∼(∼a)) (∼a) line1
  buildModusPonens a (∼(∼a)) x line2

-- ACL2/build/prop.lisp:133, build.lhs-insert-neg-neg.
private def buildLhsInsertNegNeg (a b : Pattern) (x : Recipe) : Recipe :=
  let line1 := Recipe.step .schema (∼(∼a) ⋎ ∼a) []
  let line2 := buildCommuteOr (∼(∼a)) (∼a) line1
  let line4 := Recipe.step .cut (b ⋎ ∼(∼a)) [x, line2]
  buildCommuteOr b (∼(∼a)) line4

-- ACL2/build/prop.lisp:149, build.merge-negatives.
private def buildMergeNegatives (a b : Pattern) (x y : Recipe) : Recipe :=
  let line1 := Recipe.step .schema (∼(a ⋎ b) ⋎ a ⋎ b) []
  let line2 := Recipe.step .associativity ((∼(a ⋎ b) ⋎ a) ⋎ b) [line1]
  let line3 := buildCommuteOr (∼(a ⋎ b) ⋎ a) b line2
  let line5 := buildModusPonens2 b (∼(a ⋎ b) ⋎ a) y line3
  let line6 := buildCommuteOr (∼(a ⋎ b)) a line5
  buildModusPonens2 a (∼(a ⋎ b)) x line6

-- ACL2/build/prop.lisp:162, build.merge-implications-lemma-1.
private def buildMergeImplicationsLemma1 (a b c : Pattern) (x : Recipe) : Recipe :=
  let line1 := Recipe.step .schema (∼(a ⋎ b) ⋎ a ⋎ b) []
  let line2 := Recipe.step .associativity ((∼(a ⋎ b) ⋎ a) ⋎ b) [line1]
  let line3 := buildCommuteOr (∼(a ⋎ b) ⋎ a) b line2
  let line5 := Recipe.step .cut ((∼(a ⋎ b) ⋎ a) ⋎ c) [line3, x]
  let line6 := buildCommuteOr (∼(a ⋎ b) ⋎ a) c line5
  let line7 := Recipe.step .associativity ((c ⋎ ∼(a ⋎ b)) ⋎ a) [line6]
  buildCommuteOr (c ⋎ ∼(a ⋎ b)) a line7

-- ACL2/build/prop.lisp:175, build.merge-implications-lemma-2.
private def buildMergeImplicationsLemma2 (_a c d : Pattern) (x y : Recipe) : Recipe :=
  let line3 := Recipe.step .cut ((c ⋎ d) ⋎ c) [x, y]
  let line4 := buildCommuteOr (c ⋎ d) c line3
  let line5 := Recipe.step .associativity ((c ⋎ c) ⋎ d) [line4]
  let line6 := buildCommuteOr (c ⋎ c) d line5
  buildDisjoinedContraction c d line6

-- ACL2/build/prop.lisp:187, build.merge-implications.
private def buildMergeImplications (a b c : Pattern) (x y : Recipe) : Recipe :=
  let line2 := buildMergeImplicationsLemma1 a b c y
  buildMergeImplicationsLemma2 a c (∼(a ⋎ b)) line2 x

-- ACL2/build/prop.lisp:197, build.disjoined-commute-or-lemma-1.
private def buildDisjoinedCommuteOrLemma1 (a b p : Pattern) (x : Recipe) : Recipe :=
  let line2 := Recipe.step .associativity ((p ⋎ a) ⋎ b) [x]
  let line3 := Recipe.step .expansion (a ⋎ (p ⋎ a) ⋎ b) [line2]
  let line4 := Recipe.step .associativity ((a ⋎ p ⋎ a) ⋎ b) [line3]
  let line5 := buildCommuteOr (a ⋎ p ⋎ a) b line4
  let line6 := Recipe.step .associativity ((b ⋎ a) ⋎ p ⋎ a) [line5]
  let line7 := Recipe.step .associativity (((b ⋎ a) ⋎ p) ⋎ a) [line6]
  buildCommuteOr ((b ⋎ a) ⋎ p) a line7

-- ACL2/build/prop.lisp:209, build.disjoined-commute-or.
private def buildDisjoinedCommuteOr (a b p : Pattern) (x : Recipe) : Recipe :=
  let line2 := buildDisjoinedCommuteOrLemma1 a b p x
  let line3 := Recipe.step .expansion (b ⋎ a ⋎ (b ⋎ a) ⋎ p) [line2]
  let line4 := Recipe.step .associativity ((b ⋎ a) ⋎ (b ⋎ a) ⋎ p) [line3]
  let line5 := Recipe.step .associativity (((b ⋎ a) ⋎ b ⋎ a) ⋎ p) [line4]
  let line6 := buildCommuteOr ((b ⋎ a) ⋎ b ⋎ a) p line5
  buildDisjoinedContraction (b ⋎ a) p line6

-- ACL2/build/prop.lisp:221, build.disjoined-assoc-lemma-1a.
private def buildDisjoinedAssocLemma1A (a b c d p : Pattern) (x : Recipe) : Recipe :=
  let line2 := Recipe.step .associativity ((p ⋎ a) ⋎ d) [x]
  let line3 := buildCommuteOr (p ⋎ a) d line2
  let line4 := Recipe.step .expansion (c ⋎ d ⋎ p ⋎ a) [line3]
  let line5 := Recipe.step .associativity ((c ⋎ d) ⋎ p ⋎ a) [line4]
  let line6 := Recipe.step .associativity (((c ⋎ d) ⋎ p) ⋎ a) [line5]
  let line7 := Recipe.step .expansion (b ⋎ ((c ⋎ d) ⋎ p) ⋎ a) [line6]
  let line8 := Recipe.step .associativity ((b ⋎ (c ⋎ d) ⋎ p) ⋎ a) [line7]
  buildCommuteOr (b ⋎ (c ⋎ d) ⋎ p) a line8

-- ACL2/build/prop.lisp:236, build.disjoined-assoc-lemma-1.
private def buildDisjoinedAssocLemma1 (a b c d : Pattern) : Recipe :=
  let line1 := Recipe.step .schema (∼(a ⋎ d) ⋎ a ⋎ d) []
  let line2 := buildDisjoinedAssocLemma1A a b c d (∼(a ⋎ d)) line1
  let line3 := Recipe.step .associativity ((a ⋎ b) ⋎ (c ⋎ d) ⋎ ∼(a ⋎ d)) [line2]
  let line4 := Recipe.step .associativity (((a ⋎ b) ⋎ c ⋎ d) ⋎ ∼(a ⋎ d)) [line3]
  buildCommuteOr ((a ⋎ b) ⋎ c ⋎ d) (∼(a ⋎ d)) line4

-- ACL2/build/prop.lisp:248, build.disjoined-assoc-lemma-2a.
private def buildDisjoinedAssocLemma2A (a b c d p : Pattern) (x : Recipe) : Recipe :=
  let line2 := Recipe.step .associativity ((p ⋎ b) ⋎ c) [x]
  let line3 := Recipe.step .expansion (d ⋎ (p ⋎ b) ⋎ c) [line2]
  let line4 := Recipe.step .associativity ((d ⋎ p ⋎ b) ⋎ c) [line3]
  let line5 := buildCommuteOr (d ⋎ p ⋎ b) c line4
  let line6 := Recipe.step .associativity ((c ⋎ d) ⋎ p ⋎ b) [line5]
  let line7 := Recipe.step .associativity (((c ⋎ d) ⋎ p) ⋎ b) [line6]
  let line8 := buildCommuteOr ((c ⋎ d) ⋎ p) b line7
  Recipe.step .expansion (a ⋎ b ⋎ (c ⋎ d) ⋎ p) [line8]

-- ACL2/build/prop.lisp:263, build.disjoined-assoc-lemma-2.
private def buildDisjoinedAssocLemma2 (a b c d : Pattern) : Recipe :=
  let line1 := Recipe.step .schema (∼(b ⋎ c) ⋎ b ⋎ c) []
  let line2 := buildDisjoinedAssocLemma2A a b c d (∼(b ⋎ c)) line1
  let line3 := Recipe.step .associativity ((a ⋎ b) ⋎ (c ⋎ d) ⋎ ∼(b ⋎ c)) [line2]
  let line4 := Recipe.step .associativity (((a ⋎ b) ⋎ c ⋎ d) ⋎ ∼(b ⋎ c)) [line3]
  buildCommuteOr ((a ⋎ b) ⋎ c ⋎ d) (∼(b ⋎ c)) line4

-- ACL2/build/prop.lisp:275, build.disjoined-assoc-lemma-3a.
private def buildDisjoinedAssocLemma3A (a b c d : Pattern) : Recipe :=
  let line1 := buildDisjoinedAssocLemma1 a b c d
  let line2 := buildDisjoinedAssocLemma2 a b c d
  buildMergeImplications (a ⋎ d) (b ⋎ c) ((a ⋎ b) ⋎ c ⋎ d) line1 line2

-- ACL2/build/prop.lisp:285, build.disjoined-assoc-lemma-3.
private def buildDisjoinedAssocLemma3 (a b c d : Pattern) (x : Recipe) : Recipe :=
  let line1 := buildDisjoinedAssocLemma3A a b c d
  buildModusPonens ((a ⋎ d) ⋎ b ⋎ c) ((a ⋎ b) ⋎ c ⋎ d) x line1

-- ACL2/build/prop.lisp:292, build.disjoined-right-associativity.
private def buildDisjoinedRightAssociativity (a b c p : Pattern) (x : Recipe) : Recipe :=
  let line2 := buildDisjoinedCommuteOr (a ⋎ b) c p x
  let line3 := Recipe.step .associativity ((p ⋎ c) ⋎ a ⋎ b) [line2]
  let line4 := buildDisjoinedAssocLemma3 p a b c line3
  buildRightAssociativity p a (b ⋎ c) line4

-- ACL2/build/prop.lisp:302, build.disjoined-assoc-lemma-4.
private def buildDisjoinedAssocLemma4 (a b c p : Pattern) (x : Recipe) : Recipe :=
  let line2 := buildDisjoinedCommuteOr b c (p ⋎ a) x
  let line3 := buildDisjoinedAssocLemma3 p c b a line2
  buildDisjoinedCommuteOr b a (p ⋎ c) line3

-- ACL2/build/prop.lisp:310, build.disjoined-associativity.
private def buildDisjoinedAssociativity (a b c p : Pattern) (x : Recipe) : Recipe :=
  let line2 := Recipe.step .associativity ((p ⋎ a) ⋎ b ⋎ c) [x]
  let line3 := buildDisjoinedAssocLemma4 a b c p line2
  let line4 := buildRightAssociativity p c (a ⋎ b) line3
  buildDisjoinedCommuteOr c (a ⋎ b) p line4

-- ACL2/build/prop.lisp:319, build.disjoined-cut-lemma-1.
private def buildDisjoinedCutLemma1 (a b c p : Pattern) (x y : Recipe) : Recipe :=
  let line2 := buildCommuteOr p (a ⋎ b) x
  let line3 := buildRightAssociativity a b p line2
  let line5 := buildCommuteOr p (∼a ⋎ c) y
  let line6 := buildRightAssociativity (∼a) c p line5
  Recipe.step .cut ((b ⋎ p) ⋎ c ⋎ p) [line3, line6]

-- ACL2/build/prop.lisp:331, build.disjoined-cut-lemma-2.
private def buildDisjoinedCutLemma2 (a b c p : Pattern) (x y : Recipe) : Recipe :=
  let line3 := buildDisjoinedCutLemma1 a b c p x y
  buildDisjoinedAssocLemma3 b c p p line3

-- ACL2/build/prop.lisp:341, build.disjoined-cut.
private def buildDisjoinedCut (a b c p : Pattern) (x y : Recipe) : Recipe :=
  let line3 := buildDisjoinedCutLemma2 a b c p x y
  let line4 := buildDisjoinedContraction p (b ⋎ c) line3
  buildCommuteOr (b ⋎ c) p line4

-- ACL2/build/prop.lisp:351, build.disjoined-modus-ponens.
private def buildDisjoinedModusPonens (a b p : Pattern) (x y : Recipe) : Recipe :=
  let line2 := Recipe.step .expansion (b ⋎ p ⋎ a) [x]
  let line3 := Recipe.step .associativity ((b ⋎ p) ⋎ a) [line2]
  let line4 := buildCommuteOr (b ⋎ p) a line3
  let line6 := Recipe.step .associativity ((p ⋎ ∼a) ⋎ b) [y]
  let line7 := buildCommuteOr (p ⋎ ∼a) b line6
  let line8 := Recipe.step .associativity ((b ⋎ p) ⋎ ∼a) [line7]
  let line9 := buildCommuteOr (b ⋎ p) (∼a) line8
  let line10 := Recipe.step .cut ((b ⋎ p) ⋎ b ⋎ p) [line4, line9]
  let line11 := Recipe.step .contraction (b ⋎ p) [line10]
  buildCommuteOr b p line11

-- ACL2/build/prop.lisp:368, build.disjoined-modus-ponens-2.
private def buildDisjoinedModusPonens2 (a b p : Pattern) (x y : Recipe) : Recipe :=
  let line2 := Recipe.step .associativity ((p ⋎ a) ⋎ b) [y]
  let line3 := buildCommuteOr (p ⋎ a) b line2
  let line4 := Recipe.step .associativity ((b ⋎ p) ⋎ a) [line3]
  let line5 := buildCommuteOr (b ⋎ p) a line4
  let line7 := Recipe.step .expansion (b ⋎ p ⋎ ∼a) [x]
  let line8 := Recipe.step .associativity ((b ⋎ p) ⋎ ∼a) [line7]
  let line9 := buildCommuteOr (b ⋎ p) (∼a) line8
  let line10 := Recipe.step .cut ((b ⋎ p) ⋎ b ⋎ p) [line5, line9]
  let line11 := Recipe.step .contraction (b ⋎ p) [line10]
  buildCommuteOr b p line11

-- ACL2/clauses/prop.lisp:40, build.lhs-commute-or-then-rassoc.
private def buildLhsCommuteOrThenRassoc (a b c : Pattern) (x : Recipe) : Recipe :=
  let line2 := buildCommuteOr (a ⋎ b) c x
  let line3 := Recipe.step .associativity ((c ⋎ a) ⋎ b) [line2]
  let line4 := buildCommuteOr (c ⋎ a) b line3
  buildDisjoinedCommuteOr c a b line4

-- ACL2/rewrite/prop.lisp:40, rw.crewrite-twiddle-bldr.
private def rwCrewriteTwiddleBldr (a b c : Pattern) (x : Recipe) : Recipe :=
  let line2 := buildCommuteOr (a ⋎ b) c x
  let line3 := Recipe.step .associativity ((c ⋎ a) ⋎ b) [line2]
  let line4 := buildCommuteOr (c ⋎ a) b line3
  buildDisjoinedCommuteOr c a b line4

-- ACL2/rewrite/prop.lisp:50, rw.crewrite-twiddle2-lemma.
private def rwCrewriteTwiddle2Lemma (a b c d : Pattern) (x : Recipe) : Recipe :=
  let line2 := buildCommuteOr ((a ⋎ b) ⋎ c) d x
  let line3 := Recipe.step .associativity ((d ⋎ a ⋎ b) ⋎ c) [line2]
  let line4 := buildCommuteOr (d ⋎ a ⋎ b) c line3
  let line5 := Recipe.step .associativity ((c ⋎ d) ⋎ a ⋎ b) [line4]
  let line6 := Recipe.step .associativity (((c ⋎ d) ⋎ a) ⋎ b) [line5]
  buildCommuteOr ((c ⋎ d) ⋎ a) b line6

-- ACL2/rewrite/prop.lisp:62, rw.crewrite-twiddle2-bldr.
private def rwCrewriteTwiddle2Bldr (a b c d : Pattern) (x : Recipe) : Recipe :=
  let line2 := rwCrewriteTwiddle2Lemma a b c d x
  let line3 := buildDisjoinedRightAssociativity c d a b line2
  let line4 := Recipe.step .associativity ((b ⋎ c) ⋎ d ⋎ a) [line3]
  buildDisjoinedCommuteOr d a (b ⋎ c) line4

-- ACL2/clauses/prop.lisp:72, clause.aux-split-twiddle-lemma-1.
private def clauseAuxSplitTwiddleLemma1 (a b c : Pattern) (x : Recipe) : Recipe :=
  let line2 := buildCommuteOr (a ⋎ c) (b ⋎ c) x
  let line3 := Recipe.step .expansion (a ⋎ (b ⋎ c) ⋎ a ⋎ c) [line2]
  let line4 := Recipe.step .associativity ((a ⋎ b ⋎ c) ⋎ a ⋎ c) [line3]
  let line5 := Recipe.step .associativity (((a ⋎ b ⋎ c) ⋎ a) ⋎ c) [line4]
  let line6 := buildCommuteOr ((a ⋎ b ⋎ c) ⋎ a) c line5
  let line7 := Recipe.step .expansion (b ⋎ c ⋎ (a ⋎ b ⋎ c) ⋎ a) [line6]
  let line8 := Recipe.step .associativity ((b ⋎ c) ⋎ (a ⋎ b ⋎ c) ⋎ a) [line7]
  Recipe.step .associativity (((b ⋎ c) ⋎ a ⋎ b ⋎ c) ⋎ a) [line8]

-- ACL2/clauses/prop.lisp:86, clause.aux-split-twiddle.
private def clauseAuxSplitTwiddle (a b c : Pattern) (x : Recipe) : Recipe :=
  let line2 := clauseAuxSplitTwiddleLemma1 a b c x
  let line3 := buildCommuteOr ((b ⋎ c) ⋎ a ⋎ b ⋎ c) a line2
  let line4 := Recipe.step .associativity ((a ⋎ b ⋎ c) ⋎ a ⋎ b ⋎ c) [line3]
  Recipe.step .contraction (a ⋎ b ⋎ c) [line4]

-- ACL2/clauses/prop.lisp:96, clause.aux-split-twiddle2-lemma-1a.
private def clauseAuxSplitTwiddle2Lemma1A (a b c p q : Pattern) (x : Recipe) : Recipe :=
  let line2 := Recipe.step .expansion (p ⋎ q ⋎ a ⋎ c) [x]
  let line3 := Recipe.step .associativity ((p ⋎ q) ⋎ a ⋎ c) [line2]
  let line4 := buildCommuteOr (p ⋎ q) (a ⋎ c) line3
  let line5 := buildRightAssociativity a c (p ⋎ q) line4
  buildDisjoinedLeftExpansion (c ⋎ p ⋎ q) b a line5

-- ACL2/clauses/prop.lisp:109, clause.aux-split-twiddle2-lemma-1.
private def clauseAuxSplitTwiddle2Lemma1 (a b c p q : Pattern) (x : Recipe) : Recipe :=
  let line2 := clauseAuxSplitTwiddle2Lemma1A a b c p q x
  let line3 := Recipe.step .associativity ((a ⋎ b) ⋎ c ⋎ p ⋎ q) [line2]
  let line4 := Recipe.step .associativity (((a ⋎ b) ⋎ c) ⋎ p ⋎ q) [line3]
  let line5 := buildCommuteOr ((a ⋎ b) ⋎ c) (p ⋎ q) line4
  Recipe.step .associativity (((p ⋎ q) ⋎ a ⋎ b) ⋎ c) [line5]

-- ACL2/clauses/prop.lisp:122, clause.aux-split-twiddle2-lemma-2a.
private def clauseAuxSplitTwiddle2Lemma2A (a b c p q : Pattern) (x : Recipe) : Recipe :=
  let line2 := Recipe.step .associativity ((c ⋎ b) ⋎ p) [x]
  let line3 := Recipe.step .expansion (q ⋎ (c ⋎ b) ⋎ p) [line2]
  let line4 := Recipe.step .associativity ((q ⋎ c ⋎ b) ⋎ p) [line3]
  let line5 := buildCommuteOr (q ⋎ c ⋎ b) p line4
  let line6 := Recipe.step .associativity ((p ⋎ q) ⋎ c ⋎ b) [line5]
  let line7 := Recipe.step .associativity (((p ⋎ q) ⋎ c) ⋎ b) [line6]
  let line8 := buildCommuteOr ((p ⋎ q) ⋎ c) b line7
  Recipe.step .expansion (a ⋎ b ⋎ (p ⋎ q) ⋎ c) [line8]

-- ACL2/clauses/prop.lisp:138, clause.aux-split-twiddle2-lemma-2.
private def clauseAuxSplitTwiddle2Lemma2 (a b c p q : Pattern) (x : Recipe) : Recipe :=
  let line2 := clauseAuxSplitTwiddle2Lemma2A a b c p q x
  let line3 := Recipe.step .associativity ((a ⋎ b) ⋎ (p ⋎ q) ⋎ c) [line2]
  let line4 := Recipe.step .associativity (((a ⋎ b) ⋎ p ⋎ q) ⋎ c) [line3]
  let line5 := buildCommuteOr ((a ⋎ b) ⋎ p ⋎ q) c line4
  buildDisjoinedCommuteOr (a ⋎ b) (p ⋎ q) c line5

-- ACL2/clauses/prop.lisp:151, clause.aux-split-twiddle2.
private def clauseAuxSplitTwiddle2 (a b p q : Pattern) (x : Recipe) : Recipe :=
  let line2 := buildCommuteOr (a ⋎ b ⋎ p) q x
  let line3 := clauseAuxSplitTwiddle2Lemma1 a b (b ⋎ p) p q line2
  let line4 := clauseAuxSplitTwiddle2Lemma2 a b ((p ⋎ q) ⋎ a ⋎ b) p q line3
  Recipe.step .contraction ((p ⋎ q) ⋎ a ⋎ b) [line4]

-- ACL2/clauses/prop.lisp:62, clause.aux-split-default-3-bldr.
private def clauseAuxSplitDefault3Bldr (a p q : Pattern) (x : Recipe) : Recipe :=
  let line2 := buildDisjoinedCommuteOr a q p x
  let line3 := Recipe.step .associativity ((p ⋎ q) ⋎ a) [line2]
  let line4 := buildCommuteOr (p ⋎ q) a line3
  Recipe.step .associativity ((a ⋎ p) ⋎ q) [line4]

-- ACL2/clauses/prop.lisp:50, clause.aux-limsplit-cutoff-step-bldr.
private def clauseAuxLimsplitCutoffStepBldr (a p q : Pattern) (x : Recipe) : Recipe :=
  let line2 := buildCommuteOr (a ⋎ p) q x
  let line3 := Recipe.step .associativity ((q ⋎ a) ⋎ p) [line2]
  let line4 := buildCommuteOr (q ⋎ a) p line3
  buildDisjoinedCommuteOr q a p line4

/-- The 26 new dispatcher entries, in pinned source order. -/
def rules : List Rule :=
  let a := Pattern.var 0
  let b := Pattern.var 1
  let c := Pattern.var 2
  let d := Pattern.var 3
  let p := Pattern.var 4
  let q := Pattern.var 5
  [⟨"BUILD.COMMUTE-OR", (b ⋎ a), [a ⋎ b], [],
    buildCommuteOr a b (.input 0)⟩,
   ⟨"BUILD.RIGHT-EXPANSION", (a ⋎ b), [a], [1],
    buildRightExpansion a b (.input 0)⟩,
   ⟨"BUILD.MODUS-PONENS", b, [a, ∼a ⋎ b], [],
    buildModusPonens a b (.input 0) (.input 1)⟩,
   ⟨"BUILD.MODUS-PONENS-2", b, [∼a, a ⋎ b], [],
    buildModusPonens2 a b (.input 0) (.input 1)⟩,
   ⟨"BUILD.RIGHT-ASSOCIATIVITY", (a ⋎ b ⋎ c), [(a ⋎ b) ⋎ c], [],
    buildRightAssociativity a b c (.input 0)⟩,
   ⟨"BUILD.DISJOINED-LEFT-EXPANSION", (p ⋎ b ⋎ a), [p ⋎ a], [1],
    buildDisjoinedLeftExpansion a b p (.input 0)⟩,
   ⟨"BUILD.DISJOINED-RIGHT-EXPANSION", (p ⋎ a ⋎ b), [p ⋎ a], [1],
    buildDisjoinedRightExpansion a b p (.input 0)⟩,
   ⟨"BUILD.DISJOINED-CONTRACTION", (p ⋎ a), [p ⋎ a ⋎ a], [],
    buildDisjoinedContraction a p (.input 0)⟩,
   ⟨"BUILD.CANCEL-NEG-NEG", a, [∼(∼a)], [],
    buildCancelNegNeg a (.input 0)⟩,
   ⟨"BUILD.INSERT-NEG-NEG", (∼(∼a)), [a], [],
    buildInsertNegNeg a (.input 0)⟩,
   ⟨"BUILD.LHS-INSERT-NEG-NEG", (∼(∼a) ⋎ b), [a ⋎ b], [],
    buildLhsInsertNegNeg a b (.input 0)⟩,
   ⟨"BUILD.MERGE-NEGATIVES", (∼(a ⋎ b)), [∼a, ∼b], [],
    buildMergeNegatives a b (.input 0) (.input 1)⟩,
   ⟨"BUILD.MERGE-IMPLICATIONS", (∼(a ⋎ b) ⋎ c), [∼a ⋎ c, ∼b ⋎ c], [],
    buildMergeImplications a b c (.input 0) (.input 1)⟩,
   ⟨"BUILD.DISJOINED-COMMUTE-OR", (p ⋎ b ⋎ a), [p ⋎ a ⋎ b], [],
    buildDisjoinedCommuteOr a b p (.input 0)⟩,
   ⟨"BUILD.DISJOINED-RIGHT-ASSOCIATIVITY", (p ⋎ a ⋎ b ⋎ c), [p ⋎ (a ⋎ b) ⋎ c], [],
    buildDisjoinedRightAssociativity a b c p (.input 0)⟩,
   ⟨"BUILD.DISJOINED-ASSOCIATIVITY", (p ⋎ (a ⋎ b) ⋎ c), [p ⋎ a ⋎ b ⋎ c], [],
    buildDisjoinedAssociativity a b c p (.input 0)⟩,
   ⟨"BUILD.DISJOINED-CUT", (p ⋎ b ⋎ c), [p ⋎ a ⋎ b, p ⋎ ∼a ⋎ c], [],
    buildDisjoinedCut a b c p (.input 0) (.input 1)⟩,
   ⟨"BUILD.DISJOINED-MODUS-PONENS", (p ⋎ b), [p ⋎ a, p ⋎ ∼a ⋎ b], [],
    buildDisjoinedModusPonens a b p (.input 0) (.input 1)⟩,
   ⟨"BUILD.DISJOINED-MODUS-PONENS-2", (p ⋎ b), [p ⋎ ∼a, p ⋎ a ⋎ b], [],
    buildDisjoinedModusPonens2 a b p (.input 0) (.input 1)⟩,
   ⟨"BUILD.LHS-COMMUTE-OR-THEN-RASSOC", (b ⋎ a ⋎ c), [(a ⋎ b) ⋎ c], [],
    buildLhsCommuteOrThenRassoc a b c (.input 0)⟩,
   ⟨"RW.CREWRITE-TWIDDLE-BLDR", (b ⋎ a ⋎ c), [(a ⋎ b) ⋎ c], [],
    rwCrewriteTwiddleBldr a b c (.input 0)⟩,
   ⟨"RW.CREWRITE-TWIDDLE2-BLDR", ((b ⋎ c) ⋎ a ⋎ d), [((a ⋎ b) ⋎ c) ⋎ d], [],
    rwCrewriteTwiddle2Bldr a b c d (.input 0)⟩,
   ⟨"CLAUSE.AUX-SPLIT-TWIDDLE", (a ⋎ b ⋎ c), [(a ⋎ c) ⋎ b ⋎ c], [],
    clauseAuxSplitTwiddle a b c (.input 0)⟩,
   ⟨"CLAUSE.AUX-SPLIT-TWIDDLE2", ((p ⋎ q) ⋎ a ⋎ b), [(a ⋎ b ⋎ p) ⋎ q], [],
    clauseAuxSplitTwiddle2 a b p q (.input 0)⟩,
   ⟨"CLAUSE.AUX-SPLIT-DEFAULT-3-BLDR", ((a ⋎ p) ⋎ q), [p ⋎ a ⋎ q], [],
    clauseAuxSplitDefault3Bldr a p q (.input 0)⟩,
   ⟨"CLAUSE.AUX-LIMSPLIT-CUTOFF-STEP-BLDR", (p ⋎ a ⋎ q), [(a ⋎ p) ⋎ q], [],
    clauseAuxLimsplitCutoffStepBldr a p q (.input 0)⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem rules_certified : rules.all Rule.certified = true := by decide

@[expose] def ruleFor (tag : String) : Option Rule :=
  rules.find? (fun rule => rule.name == tag)

/-- The guard data of a dispatcher entry, independent of its recipe. -/
abbrev Shape := String × Pattern × List Pattern × List Nat

@[expose] def Rule.shape (r : Rule) : Shape := (r.name, r.result, r.premises, r.supplied)


theorem shape_commute_or :
    (ruleFor "BUILD.COMMUTE-OR").map Rule.shape =
      some ("BUILD.COMMUTE-OR", (.disj (.var 1) (.var 0)),
        [(.disj (.var 0) (.var 1))], []) := by decide

theorem shape_disjoined_commute_or :
    (ruleFor "BUILD.DISJOINED-COMMUTE-OR").map Rule.shape =
      some ("BUILD.DISJOINED-COMMUTE-OR", (.disj (.var 4) (.disj (.var 1) (.var 0))),
        [(.disj (.var 4) (.disj (.var 0) (.var 1)))], []) := by decide

theorem shape_disjoined_left_expansion :
    (ruleFor "BUILD.DISJOINED-LEFT-EXPANSION").map Rule.shape =
      some ("BUILD.DISJOINED-LEFT-EXPANSION", (.disj (.var 4) (.disj (.var 1) (.var 0))),
        [(.disj (.var 4) (.var 0))], [1]) := by decide

theorem shape_disjoined_modus_ponens :
    (ruleFor "BUILD.DISJOINED-MODUS-PONENS").map Rule.shape =
      some ("BUILD.DISJOINED-MODUS-PONENS", (.disj (.var 4) (.var 1)),
        [(.disj (.var 4) (.var 0)), (.disj (.var 4) (.disj (.neg (.var 0)) (.var 1)))], []) := by decide

theorem shape_disjoined_modus_ponens_2 :
    (ruleFor "BUILD.DISJOINED-MODUS-PONENS-2").map Rule.shape =
      some ("BUILD.DISJOINED-MODUS-PONENS-2", (.disj (.var 4) (.var 1)),
        [(.disj (.var 4) (.neg (.var 0))), (.disj (.var 4) (.disj (.var 0) (.var 1)))], []) := by decide

theorem shape_disjoined_right_associativity :
    (ruleFor "BUILD.DISJOINED-RIGHT-ASSOCIATIVITY").map Rule.shape =
      some ("BUILD.DISJOINED-RIGHT-ASSOCIATIVITY", (.disj (.var 4) (.disj (.var 0) (.disj (.var 1) (.var 2)))),
        [(.disj (.var 4) (.disj (.disj (.var 0) (.var 1)) (.var 2)))], []) := by decide

theorem shape_disjoined_right_expansion :
    (ruleFor "BUILD.DISJOINED-RIGHT-EXPANSION").map Rule.shape =
      some ("BUILD.DISJOINED-RIGHT-EXPANSION", (.disj (.var 4) (.disj (.var 0) (.var 1))),
        [(.disj (.var 4) (.var 0))], [1]) := by decide

theorem shape_merge_implications :
    (ruleFor "BUILD.MERGE-IMPLICATIONS").map Rule.shape =
      some ("BUILD.MERGE-IMPLICATIONS", (.disj (.neg (.disj (.var 0) (.var 1))) (.var 2)),
        [(.disj (.neg (.var 0)) (.var 2)), (.disj (.neg (.var 1)) (.var 2))], []) := by decide

theorem shape_modus_ponens :
    (ruleFor "BUILD.MODUS-PONENS").map Rule.shape =
      some ("BUILD.MODUS-PONENS", (.var 1),
        [(.var 0), (.disj (.neg (.var 0)) (.var 1))], []) := by decide

theorem shape_modus_ponens_2 :
    (ruleFor "BUILD.MODUS-PONENS-2").map Rule.shape =
      some ("BUILD.MODUS-PONENS-2", (.var 1),
        [(.neg (.var 0)), (.disj (.var 0) (.var 1))], []) := by decide

end Silmaril.Milawa.Level2
