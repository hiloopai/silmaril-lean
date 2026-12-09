module

public import Silmaril.Formats.TextDecoder.Partial.Defs
import Silmaril.Proofs.Formats.TextDecoder.Partial

/-!
# Laws of the graph-extension order

* **Deterministic embedding.** `graphEmb : PDec σ α ↪o EncRel σ α` is an order
  embedding into the complete lattice of relations; its image is exactly the
  functional relations (`functional_iff_exists_graph`, with inverse
  `ofFunctional`).
* **Lattice of restrictions.** For a fixed decoder `d`, the restrictions
  `Set.Iic d` form a complete lattice: they are order-isomorphic both to the
  relations below `graph d` (`iicEquivGraph`) and to the subsets of `dom d`
  (`iicEquivDom`, so the lattice is even a Boolean algebra).  Every restriction
  is `restrict d S` for some `S` (`extends_iff_eq_restrict`).
* **No global join.** Decoders that decode one input to different values have
  no common extension (`not_exists_ub_of_conflict`); with two distinct values
  there is no greatest decoder (`not_exists_top`).  In the relation lattice the
  join `graph d ⊔ graph e` exists but is functional exactly when `d` and `e` are
  `Compatible` (`functional_sup_graph_iff`), and then `orElse d e` is the least
  common extension (`orElse_isLUB`).  Meets always exist (`meet_isGLB`).
* **Total decoders are maximal** (`isMax_of_isTotal`), and conversely when `α`
  is inhabited (`isTotal_of_isMax`).
* Representations: `InjOnDom d` is `EncRel.Deterministic (graph d)` and holds
  iff every covered value has a unique representation (`injOnDom_iff_uniqueRep`).
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

variable {σ α : Type}

/-! ## Graphs -/

theorem graph_le_graph {d e : σ → Option α} : graph d ≤ graph e ↔ Extends d e := Iff.rfl

theorem ofFunctional_graph (d : σ → Option α) : ofFunctional (graph d) = d :=
  Proofs.Formats.TextDecoder.ofFunctional_graph d

/-- The relations that are graphs of decoders are exactly the functional ones. -/
theorem functional_iff_exists_graph {E : EncRel σ α} :
    E.Functional ↔ ∃ d : σ → Option α, graph d = E :=
  Proofs.Formats.TextDecoder.functional_iff_exists_graph

theorem graph_ofFunctional {E : EncRel σ α} (hE : E.Functional) : graph (ofFunctional E) = E :=
  Proofs.Formats.TextDecoder.graph_ofFunctional hE

theorem graph_injective : Function.Injective (fun d : PDec σ α => graph d.run) :=
  Proofs.Formats.TextDecoder.graph_injective

/-- The deterministic embedding of decoders into the complete lattice of relations. -/
def graphEmb : PDec σ α ↪o EncRel σ α where
  toFun d := graph d.run
  inj' := graph_injective
  map_rel_iff' := Iff.rfl

@[simp] theorem graphEmb_apply (d : PDec σ α) : graphEmb d = graph d.run := rfl

/-- The relational join of two graphs is again a graph iff the decoders are compatible. -/
theorem functional_sup_graph_iff {d e : σ → Option α} :
    (graph d ⊔ graph e).Functional ↔ Compatible d e :=
  Proofs.Formats.TextDecoder.functional_sup_graph_iff

/-! ## Representations and coverage -/

theorem injOnDom_iff_deterministic {d : σ → Option α} :
    InjOnDom d ↔ (graph d).Deterministic := Iff.rfl

theorem injOnDom_iff_uniqueRep {d : σ → Option α} :
    InjOnDom d ↔ ∀ a ∈ covered d, UniqueRep d a :=
  Proofs.Formats.TextDecoder.injOnDom_iff_uniqueRep

theorem uniqueRep_iff_reps_eq {d : σ → Option α} {a : α} :
    UniqueRep d a ↔ ∃ s, reps d a = {s} :=
  Proofs.Formats.TextDecoder.uniqueRep_iff_reps_eq

theorem covered_mono {d e : σ → Option α} (h : Extends d e) : covered d ⊆ covered e :=
  Proofs.Formats.TextDecoder.covered_mono h

theorem dom_mono {d e : σ → Option α} (h : Extends d e) : dom d ⊆ dom e :=
  Proofs.Formats.TextDecoder.dom_mono h

/-! ## The lattice of restrictions of a fixed decoder -/

theorem restrict_extends (d : σ → Option α) (S : Set σ) : Extends (restrict d S) d :=
  Proofs.Formats.TextDecoder.restrict_extends d S

theorem restrict_dom_of_extends {d e : σ → Option α} (h : Extends e d) :
    restrict d (dom e) = e :=
  Proofs.Formats.TextDecoder.restrict_dom_of_extends h

/-- The restrictions of `d` are exactly its cuts `restrict d S`. -/
theorem extends_iff_eq_restrict {d e : σ → Option α} :
    Extends e d ↔ ∃ S : Set σ, e = restrict d S :=
  Proofs.Formats.TextDecoder.extends_iff_eq_restrict

theorem ofFunctional_mem_iic (d : PDec σ α) (E : Set.Iic (graph d.run)) :
    PDec.of (ofFunctional E.1) ≤ d :=
  Proofs.Formats.TextDecoder.ofFunctional_mem_iic d E

theorem graph_ofFunctional_iic (d : PDec σ α) (E : Set.Iic (graph d.run)) :
    graph (ofFunctional E.1) = E.1 :=
  Proofs.Formats.TextDecoder.graph_ofFunctional_iic d E

theorem iicDom_left_inv (d : PDec σ α) (e : Set.Iic d) :
    PDec.of (restrict d.run (Subtype.val '' {x : dom d.run | x.1 ∈ dom e.1.run})) = e.1 :=
  Proofs.Formats.TextDecoder.iicDom_left_inv d e

theorem iicDom_right_inv (d : PDec σ α) (S : Set (dom d.run)) :
    {x : dom d.run | x.1 ∈ dom (restrict d.run (Subtype.val '' S))} = S :=
  Proofs.Formats.TextDecoder.iicDom_right_inv d S

theorem iicDom_le_iff (d : PDec σ α) (e f : Set.Iic d) :
    {x : dom d.run | x.1 ∈ dom e.1.run} ≤ {x : dom d.run | x.1 ∈ dom f.1.run} ↔ e ≤ f :=
  Proofs.Formats.TextDecoder.iicDom_le_iff d e f

/-- Restrictions of `d` are the relations below its graph. -/
noncomputable def iicEquivGraph (d : PDec σ α) : Set.Iic d ≃o Set.Iic (graph d.run) where
  toFun e := ⟨graph e.1.run, e.2⟩
  invFun E := ⟨PDec.of (ofFunctional E.1), ofFunctional_mem_iic d E⟩
  left_inv e := Subtype.ext (ofFunctional_graph e.1.run)
  right_inv E := Subtype.ext (graph_ofFunctional_iic d E)
  map_rel_iff' := Iff.rfl

/-- Restrictions of `d` are the subsets of its domain. -/
noncomputable def iicEquivDom (d : PDec σ α) : Set.Iic d ≃o Set (dom d.run) where
  toFun e := {x | x.1 ∈ dom e.1.run}
  invFun S := ⟨PDec.of (restrict d.run (Subtype.val '' S)), restrict_extends _ _⟩
  left_inv e := Subtype.ext (iicDom_left_inv d e)
  right_inv S := iicDom_right_inv d S
  map_rel_iff' := iicDom_le_iff d _ _

/-- The restrictions of a fixed decoder form a complete lattice (transported
from the relations below its graph; the order is graph extension). -/
noncomputable instance (d : PDec σ α) : CompleteLattice (Set.Iic d) :=
  (iicEquivGraph d).symm.toGaloisInsertion.liftCompleteLattice

/-! ## Joins, conflicts and maximality -/

theorem compatible_of_le {d e u : PDec σ α} (hd : d ≤ u) (he : e ≤ u) :
    Compatible d.run e.run :=
  Proofs.Formats.TextDecoder.compatible_of_le hd he

/-- Compatible decoders have a least common extension: try one, then the other. -/
theorem orElse_isLUB {d e : PDec σ α} (h : Compatible d.run e.run) :
    IsLUB {d, e} (PDec.of (orElse d.run e.run)) :=
  Proofs.Formats.TextDecoder.orElse_isLUB h

/-- Any two decoders have a greatest common restriction: where both agree. -/
theorem meet_isGLB [DecidableEq α] {d e : PDec σ α} :
    IsGLB {d, e} (PDec.of (meet d.run e.run)) :=
  Proofs.Formats.TextDecoder.meet_isGLB

/-- **The global join fails on conflicts**: two decoders that decode one input
to different values have no common extension. -/
theorem not_exists_ub_of_conflict {d e : PDec σ α} {s : σ} {a b : α}
    (ha : d.run s = some a) (hb : e.run s = some b) (hab : a ≠ b) :
    ¬ ∃ u : PDec σ α, d ≤ u ∧ e ≤ u :=
  Proofs.Formats.TextDecoder.not_exists_ub_of_conflict ha hb hab

/-- With an input and two distinct values there is no greatest decoder. -/
theorem not_exists_top {s : σ} {a b : α} (hab : a ≠ b) : ¬ ∃ u : PDec σ α, ∀ d, d ≤ u :=
  Proofs.Formats.TextDecoder.not_exists_top (s := s) hab

/-- Total decoders are maximal in the extension order. -/
theorem isMax_of_isTotal {d : PDec σ α} (h : IsTotal d.run) : IsMax d :=
  Proofs.Formats.TextDecoder.isMax_of_isTotal h

/-- Maximal decoders are total (when there is a value to extend with). -/
theorem isTotal_of_isMax [Nonempty α] {d : PDec σ α} (h : IsMax d) : IsTotal d.run :=
  Proofs.Formats.TextDecoder.isTotal_of_isMax h

end Silmaril.Formats.TextDecoder
