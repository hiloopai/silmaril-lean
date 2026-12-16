module

public import Silmaril.SSA.IndexedKrishnaswami.Program

/-!
# Comparing indexed tree and flat SSA by provable region equality

Neel Krishnaswami's strictification and erasure theorems supply the
surjectivity step. The quotient here is coarser than identical expansion.
-/

@[expose] public section

namespace SSA.Indexed

open CategoryTheory Silmaril.SSA.CalculusInstitution Silmaril.SSA.IndexedProducts
open Silmaril.Logic.Institution

variable {d : Dialect} {S : Sig} {Γ J : Ctx S}

/-- Strictify and erase. The source's choice of a dominance derivation
for the erased program makes this direction noncomputable. -/
noncomputable def Region.flat (r : Region d S Γ J) : Flat d S Γ J :=
  Flat.quote d r.expand.strict.erase

theorem Region.flat_region (r : Region d S Γ J) : Rgn.Eqv r.flat.region.expand r.expand := by
  change Rgn.Eqv (Region.quote d (programToRegion.term (j := (Γ, J)) r.flat.expand)).expand _
  rw [Region.expand_quote, Region.flat, Flat.expand_quote]
  exact (Rgn.Eqv.of_eq r.expand.strict.reg_erase).trans r.expand.strict_eqv

/-- This compares the behavior of the two graphs using their own trees.
It makes no assertion that the graphs, names or trees are identical. -/
theorem Flat.region_flat (p : Flat d S Γ J) :
    Rgn.Eqv p.region.flat.region.expand p.region.expand :=
  p.region.flat_region

namespace Provable

/-- Equality derivable in λ_lab after compiling a lexical region. -/
def regionSetoid (S : Sig) (Γ J : Ctx S) : Setoid (Rgn S Γ J) :=
  ⟨Rgn.Eqv, Rgn.Eqv.refl, Rgn.Eqv.symm, Rgn.Eqv.trans⟩

abbrev Meaning (S : Sig) (Γ J : Ctx S) := Quotient (regionSetoid S Γ J)

def tree (t : Region d S Γ J) : Meaning S Γ J := Quotient.mk _ t.expand

def graph (p : Flat d S Γ J) : Meaning S Γ J := tree p.region

theorem graph_flat (r : Region d S Γ J) : graph r.flat = tree r :=
  Quotient.sound r.flat_region

theorem graph_eq_iff (p q : Flat d S Γ J) :
    graph p = graph q ↔ Rgn.Eqv (p.der.reg p.expand.prog) (q.der.reg q.expand.prog) := by
  unfold graph tree
  rw [Flat.expand_region, Flat.expand_region]
  exact Quotient.eq

abbrev language : Language Sig where
  Judgment := regions.Judgment
  Term {S} j := Meaning S j.1 j.2

universe w v u i

/-- The evaluator descends by the source soundness theorem. Every
interpretation in each background and every signature map is retained. -/
def fragment : Freyd.Fragment.{w,v,u,w} language where
  Den := Freyd.lexical.Den
  eval W S I j := Quotient.lift (Freyd.lexical.eval W (S := S) I (j := j))
    (fun _ _ h => I.sound_lab h)

noncomputable def treeSplit (d : Dialect) : Split (Region d S Γ J) (Meaning S Γ J) where
  expand := tree
  quote m := Region.quote d m.out
  expand_quote m := by rw [tree, Region.expand_quote, Quotient.out_eq]

noncomputable def graphSplit (d : Dialect) : Split (Flat d S Γ J) (Meaning S Γ J) where
  expand := graph
  quote m := ((treeSplit d).quote m).flat
  expand_quote m := (graph_flat _).trans ((treeSplit d).expand_quote m)

noncomputable def trees (d : Dialect) : TermPresentation language where
  Raw {S} j := Region d S j.1 j.2
  split _ := treeSplit d

noncomputable def programs (d : Dialect) : TermPresentation language where
  Raw {S} j := Flat d S j.1 j.2
  split _ := graphSplit d

variable (d : Dialect) {H : Type i} (b : H → World.{w,v,u})

/-- An actual isomorphism of room functors over raw signatures. In
particular it gives inverse sentence maps, not just equivalent validity. -/
noncomputable def nestingIso :
    institution d (programs d) (fragment.inFamily b) ≅
      institution d (trees d) (fragment.inFamily b) :=
  expansionIso d _ _ ≪≫ (expansionIso d _ _).symm

private theorem compare_class {A B T : Type} (s : Split A T) (t : Split B T)
    (x : A) (y : B) (h : s.expand x = t.expand y) :
    (s.compare t) (s.classOf x) = t.classOf y :=
  (congrArg t.equiv.symm h).trans (t.equiv.symm_apply_apply (t.classOf y))

/-- On each operand the comparison computes to the checked nesting. -/
theorem compare_graph (p : Flat d S Γ J) :
    ((graphSplit d).compare (treeSplit d)) ((graphSplit d).classOf p) =
      (treeSplit d).classOf p.region :=
  compare_class (graphSplit d) (treeSplit d) p p.region rfl

theorem compare_tree (r : Region d S Γ J) :
    ((treeSplit d).compare (graphSplit d)) ((treeSplit d).classOf r) =
      (graphSplit d).classOf r.flat :=
  compare_class (treeSplit d) (graphSplit d) r r.flat (graph_flat r).symm

/-- The quotient evaluator agrees with ordinary program semantics before
compiling the outer vocabulary link. -/
theorem eval_graph (W : World.{w,v,u}) (I : Interp S W.K) (p : Flat d S Γ J) :
    fragment.eval W I (j := (Γ, J)) (graph p) =
      Freyd.program.eval W I (j := (Γ, J)) p.expand :=
  congrArg (fun r : Rgn S Γ J => I.interpL r.tr) p.expand_region

end Provable
end SSA.Indexed
