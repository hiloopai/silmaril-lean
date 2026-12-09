module

public import Silmaril.Formats.JsonQuery.Interpreter.Defs
import Silmaril.Proofs.Formats.JsonQuery.Interpreter

/-!
# Theorems for `Silmaril.Formats.JsonQuery.Interpreter`

Public theorem header for the relational lattice of JSON path-query interpreters.
Proofs live in `Silmaril.Proofs.Formats.JsonQuery.Interpreter`.

Covers:
1. **Complete lattice laws for `RelInterp B Q O`**: pointwise `sSup`, `sInf`,
   `iSup`, `iInf`, bottom/top, and closure properties of `Functional` and `Total`.
2. **Partial deterministic embedding**: `PartialInterp.graphEmb : PartialInterp B Q O ↪o RelInterp B Q O`
   reflects and preserves the extension order, and its image is exactly `RelInterp.Functional`.
3. **Total deterministic embedding**: `TotalInterp.toPartial` and `TotalInterp.graph`,
   exact image characterization (`Functional ∧ Total`), antichain / maximality laws.
4. **Meets and compatible joins**: binary (`meet`, `meetClassical`, `SemilatticeInf`)
   and nonempty arbitrary (`sInfPartial`) meets; binary (`orElse`) and arbitrary
   pairwise-compatible (`sSupPartial`) joins; and the complete lattice of restrictions
   `Set.Iic f`.
5. **Conflicts**: conflicting deterministic partial interpreters have no common
   deterministic upper bound (`not_exists_ub_of_conflict`), while their relational
   union `f.graph ⊔ g.graph` exists in `RelInterp B Q O` and is non-functional
   (`relSup_nonfunctional_of_conflict`).
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.Interpreter

universe u v w

variable {B : Type u} {Q : Type v} {O : Type w}

/-! ## 1. Complete lattice laws for `RelInterp` -/

namespace RelInterp

@[simp] theorem sSup_apply (S : Set (RelInterp B Q O)) (b : B) (q : Q) (o : O) :
    (sSup S) b q o ↔ ∃ R ∈ S, R b q o :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.sSup_apply S b q o

@[simp] theorem sInf_apply (S : Set (RelInterp B Q O)) (b : B) (q : Q) (o : O) :
    (sInf S) b q o ↔ ∀ R ∈ S, R b q o :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.sInf_apply S b q o

@[simp] theorem iSup_apply {ι : Sort*} (R : ι → RelInterp B Q O) (b : B) (q : Q) (o : O) :
    (⨆ i, R i) b q o ↔ ∃ i, R i b q o :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.iSup_apply R b q o

@[simp] theorem iInf_apply {ι : Sort*} (R : ι → RelInterp B Q O) (b : B) (q : Q) (o : O) :
    (⨅ i, R i) b q o ↔ ∀ i, R i b q o :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.iInf_apply R b q o

theorem functional_bot : (⊥ : RelInterp B Q O).Functional :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.functional_bot

theorem functional_anti {R S : RelInterp B Q O} (hle : R ≤ S) (hS : S.Functional) :
    R.Functional :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.functional_anti hle hS

theorem functional_inf {R S : RelInterp B Q O} (hR : R.Functional) :
    (R ⊓ S).Functional :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.functional_inf hR

theorem functional_sInf {S : Set (RelInterp B Q O)} {R : RelInterp B Q O}
    (hR : R ∈ S) (hF : R.Functional) : (sInf S).Functional :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.functional_sInf hR hF

theorem functional_sup_iff {R S : RelInterp B Q O} :
    (R ⊔ S).Functional ↔ R.Functional ∧ S.Functional ∧ R.Compatible S :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.functional_sup_iff

theorem functional_sSup_iff {S : Set (RelInterp B Q O)} :
    (sSup S).Functional ↔ ∀ R ∈ S, ∀ T ∈ S, R.Compatible T :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.functional_sSup_iff

theorem total_top [Nonempty O] : (⊤ : RelInterp B Q O).Total :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.total_top

theorem total_mono {R S : RelInterp B Q O} (hle : R ≤ S) (hR : R.Total) :
    S.Total :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.total_mono hle hR

theorem total_sup_left {R S : RelInterp B Q O} (hR : R.Total) : (R ⊔ S).Total :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.total_sup_left hR

theorem total_sSup {S : Set (RelInterp B Q O)} {R : RelInterp B Q O}
    (hR : R ∈ S) (hT : R.Total) : (sSup S).Total :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.total_sSup hR hT

end RelInterp

/-! ## 2. Partial deterministic interpreter embedding and order reflection -/

namespace PartialInterp

theorem graph_bot : (⊥ : PartialInterp B Q O).graph = ⊥ :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.graph_bot

theorem graph_functional (f : PartialInterp B Q O) : f.graph.Functional :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.graph_functional f

/-- Order preservation and reflection: `f.graph ≤ g.graph ↔ f ≤ g` (`Extends f.run g.run`). -/
theorem graph_le_graph {f g : PartialInterp B Q O} : f.graph ≤ g.graph ↔ f ≤ g :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.graph_le_graph

theorem graph_injective : Function.Injective (graph (B := B) (Q := Q) (O := O)) :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.graph_injective

/-- Order-reflecting embedding of deterministic partial interpreters into the complete
lattice of relational interpreters. -/
def graphEmb : PartialInterp B Q O ↪o RelInterp B Q O where
  toFun := graph
  inj' := graph_injective
  map_rel_iff' := graph_le_graph

@[simp] theorem graphEmb_apply (f : PartialInterp B Q O) : graphEmb f = f.graph := rfl

theorem ofFunctional_graph (f : PartialInterp B Q O) : ofFunctional f.graph = f :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.ofFunctional_graph f

theorem graph_ofFunctional {R : RelInterp B Q O} (hR : R.Functional) :
    (ofFunctional R).graph = R :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.graph_ofFunctional hR

/-- The relational interpreters that arise as graphs of deterministic partial interpreters
are exactly the `Functional` ones. -/
theorem functional_iff_exists_graph {R : RelInterp B Q O} :
    R.Functional ↔ ∃ f : PartialInterp B Q O, f.graph = R :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.functional_iff_exists_graph

/-! ## 3. Meets and compatible joins for `PartialInterp` -/

theorem graph_meet [DecidableEq O] (f g : PartialInterp B Q O) :
    (f.meet g).graph = f.graph ⊓ g.graph :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.graph_meet f g

theorem meet_isGLB [DecidableEq O] (f g : PartialInterp B Q O) :
    IsGLB {f, g} (f.meet g) :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.meet_isGLB f g

/-- Partial interpreters with decidable observation equality form a `SemilatticeInf`
whose meet is computable agreement (`meet`). -/
instance instSemilatticeInf [DecidableEq O] : SemilatticeInf (PartialInterp B Q O) where
  inf := meet
  inf_le_left f g := (meet_isGLB f g).1 (Set.mem_insert f {g})
  inf_le_right f g := (meet_isGLB f g).1 (Set.mem_insert_of_mem f rfl)
  le_inf f g h hfg hfh :=
    (meet_isGLB g h).2 (by rintro x (rfl | rfl) <;> assumption)

@[simp] theorem inf_eq_meet [DecidableEq O] (f g : PartialInterp B Q O) :
    f ⊓ g = f.meet g :=
  rfl

theorem graph_meetClassical (f g : PartialInterp B Q O) :
    (f.meetClassical g).graph = f.graph ⊓ g.graph :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.graph_meetClassical f g

theorem meetClassical_isGLB (f g : PartialInterp B Q O) :
    IsGLB {f, g} (f.meetClassical g) :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.meetClassical_isGLB f g

theorem functional_sInf_graphs {S : Set (PartialInterp B Q O)} (hS : S.Nonempty) :
    (sInf (graph '' S)).Functional :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.functional_sInf_graphs hS

theorem graph_sInfPartial {S : Set (PartialInterp B Q O)} (hS : S.Nonempty) :
    (sInfPartial S).graph = sInf (graph '' S) :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.graph_sInfPartial hS

theorem sInfPartial_isGLB {S : Set (PartialInterp B Q O)} (hS : S.Nonempty) :
    IsGLB S (sInfPartial S) :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.sInfPartial_isGLB hS

theorem functional_sup_graph_iff {f g : PartialInterp B Q O} :
    (f.graph ⊔ g.graph).Functional ↔ f.Compatible g :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.functional_sup_graph_iff

theorem graph_orElse_of_compatible {f g : PartialInterp B Q O} (h : f.Compatible g) :
    (f.orElse g).graph = f.graph ⊔ g.graph :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.graph_orElse_of_compatible h

/-- Compatible partial interpreters have a least common extension `f.orElse g`. -/
theorem orElse_isLUB {f g : PartialInterp B Q O} (h : f.Compatible g) :
    IsLUB {f, g} (f.orElse g) :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.orElse_isLUB h

theorem compatible_of_le {f g u : PartialInterp B Q O} (hf : f ≤ u) (hg : g ≤ u) :
    f.Compatible g :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.compatible_of_le hf hg

theorem functional_sSup_graphs_iff {S : Set (PartialInterp B Q O)} :
    (sSup (graph '' S)).Functional ↔ PairwiseCompatible S :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.functional_sSup_graphs_iff

theorem graph_sSupPartial_of_compatible {S : Set (PartialInterp B Q O)}
    (h : PairwiseCompatible S) :
    (sSupPartial S).graph = sSup (graph '' S) :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.graph_sSupPartial_of_compatible h

/-- Any pairwise-compatible family of partial interpreters has a least common extension
`sSupPartial S`. -/
theorem sSupPartial_isLUB {S : Set (PartialInterp B Q O)} (h : PairwiseCompatible S) :
    IsLUB S (sSupPartial S) :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.sSupPartial_isLUB h

theorem restrict_le (f : PartialInterp B Q O) (P : B → Q → Prop) : f.restrict P ≤ f :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.restrict_le f P

theorem ofFunctional_mem_iic (f : PartialInterp B Q O) (R : Set.Iic f.graph) :
    ofFunctional R.1 ≤ f :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.ofFunctional_mem_iic f R

theorem graph_ofFunctional_iic (f : PartialInterp B Q O) (R : Set.Iic f.graph) :
    (ofFunctional R.1).graph = R.1 :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.graph_ofFunctional_iic f R

/-- Restrictions of a fixed partial interpreter `f` are order-isomorphic to relational
interpreters below `f.graph`. -/
noncomputable def iicEquivGraph (f : PartialInterp B Q O) :
    Set.Iic f ≃o Set.Iic f.graph where
  toFun g := ⟨g.1.graph, g.2⟩
  invFun R := ⟨ofFunctional R.1, ofFunctional_mem_iic f R⟩
  left_inv g := Subtype.ext (ofFunctional_graph g.1)
  right_inv R := Subtype.ext (graph_ofFunctional_iic f R)
  map_rel_iff' := Iff.rfl

/-- The restrictions `Set.Iic f` of any fixed partial interpreter `f` form a complete
lattice (transported from `Set.Iic f.graph`). -/
noncomputable instance instCompleteLatticeIic (f : PartialInterp B Q O) :
    CompleteLattice (Set.Iic f) :=
  (iicEquivGraph f).symm.toGaloisInsertion.liftCompleteLattice

/-! ## 4. Maximality and conflicts -/

theorem isMax_of_isTotal {f : PartialInterp B Q O} (htot : f.IsTotal) : IsMax f :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.isMax_of_isTotal htot

theorem isTotal_of_isMax [Nonempty O] {f : PartialInterp B Q O} (hmax : IsMax f) :
    f.IsTotal :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.isTotal_of_isMax hmax

/-- Two deterministic partial interpreters that assign distinct observations to the same
`(b, q)` have no common deterministic partial upper bound. -/
theorem not_exists_ub_of_conflict {f g : PartialInterp B Q O} {b : B} {q : Q} {o₁ o₂ : O}
    (hf : f.run b q = some o₁) (hg : g.run b q = some o₂) (hne : o₁ ≠ o₂) :
    ¬ ∃ u : PartialInterp B Q O, f ≤ u ∧ g ≤ u :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.not_exists_ub_of_conflict hf hg hne

/-- In contrast, the union `f.graph ⊔ g.graph` always exists in `RelInterp B Q O`,
bounds both graphs, relates `(b, q)` to both `o₁` and `o₂`, and is non-functional. -/
theorem relSup_nonfunctional_of_conflict {f g : PartialInterp B Q O} {b : B} {q : Q} {o₁ o₂ : O}
    (hf : f.run b q = some o₁) (hg : g.run b q = some o₂) (hne : o₁ ≠ o₂) :
    f.graph ≤ f.graph ⊔ g.graph ∧
    g.graph ≤ f.graph ⊔ g.graph ∧
    (f.graph ⊔ g.graph) b q o₁ ∧
    (f.graph ⊔ g.graph) b q o₂ ∧
    ¬ (f.graph ⊔ g.graph).Functional :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.relSup_nonfunctional_of_conflict hf hg hne

theorem not_exists_top {b : B} {q : Q} {o₁ o₂ : O} (hne : o₁ ≠ o₂) :
    ¬ ∃ u : PartialInterp B Q O, ∀ f : PartialInterp B Q O, f ≤ u :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.not_exists_top (b := b) (q := q) hne

end PartialInterp

/-! ## 5. Total deterministic interpreter embedding -/

namespace TotalInterp

theorem graph_eq_toPartial_graph (f : TotalInterp B Q O) :
    f.graph = f.toPartial.graph :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.total_graph_eq_toPartial_graph f

theorem toPartial_injective :
    Function.Injective (toPartial (B := B) (Q := Q) (O := O)) :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.toPartial_injective

theorem graph_injective :
    Function.Injective (graph (B := B) (Q := Q) (O := O)) :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.total_graph_injective

theorem graph_functional (f : TotalInterp B Q O) : f.graph.Functional :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.total_graph_functional f

theorem graph_total (f : TotalInterp B Q O) : f.graph.Total :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.total_graph_total f

/-- The relational interpreters that arise as graphs of total deterministic interpreters
are exactly those that are both `Functional` and `Total`. -/
theorem functional_total_iff_exists_graph {R : RelInterp B Q O} :
    (R.Functional ∧ R.Total) ↔ ∃ f : TotalInterp B Q O, f.graph = R :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.functional_total_iff_exists_total_graph

theorem graph_le_iff_eq {f g : TotalInterp B Q O} : f.graph ≤ g.graph ↔ f = g :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.total_graph_le_iff_eq

theorem toPartial_le_iff_eq {f g : TotalInterp B Q O} : f.toPartial ≤ g.toPartial ↔ f = g :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.total_toPartial_le_iff_eq

theorem graph_le_partial_iff {f : TotalInterp B Q O} {g : PartialInterp B Q O} :
    f.graph ≤ g.graph ↔ g = f.toPartial :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.total_graph_le_partial_iff

theorem toPartial_isMax (f : TotalInterp B Q O) : IsMax f.toPartial :=
  Silmaril.Proofs.Formats.JsonQuery.Interpreter.toPartial_isMax f

end TotalInterp

end Silmaril.Formats.JsonQuery.Interpreter
