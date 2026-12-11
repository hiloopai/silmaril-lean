module

public import Silmaril.Logic.Lem.Datatype.Adapter.Observation.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Records
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Selection

/-! # Interpreting linked record expressions and selections -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

variable {P : Prepared} {r q : Rules} {v : World} {ns : Namespace} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {e : Surface.ExprNode} {t : Term v.frag Γ a}

/-- A visible value prefix blocks ordinary and numeric global lookup as well
as constructor lookup. A local prefix already shadows all three. -/
theorem Selection.excludesGlobal {p} (h : Selection ns ls (.ident p)) :
    p.rest ≠ [] ∧ (ls.finIdxOf? p.root.val = none →
      (∀ k, ¬ns.Resolves (components p) k) ∧ ctorKey ns p = none) :=
  Proofs.unqualified h

theorem Projects.resolved {p k} (free : ls.finIdxOf? p.root.val = none)
    (path : ns.Resolves (components p) k) : Projects.Terminal ns ls (.ident p) := by
  intro _ split
  cases split with
  | value h => exact ((Selection.path h).excludesGlobal.2 free).1 _ path

/-- Discharge the ordinary-name premise of `Shape.Grouping.global_iff`
and `Shape.Of.global_instance` at any resolved ordinary symbol. -/
theorem IndexedName.excluded {p key entry} (path : ns.Resolves (components p) key)
    (found : v.lookup key = some entry) : ∀ id, ¬IndexedName v ns p id :=
  Proofs.ordinary path found

/-- For a free, sized constructor, expression grouping and the ordered
pattern domains are equivalent. This includes partially applied arrows. -/
theorem IndexedName.grouping_iff {p id} {δ : Shape.Locals Γ} {k : Ty ps.length}
    (idx : IndexedName v ns p id) (free : ls.finIdxOf? p.root.val = none) (amb : ¬TupleShape.clear k) :
    Shape.Grouping v ns ps ls Γ δ (.ident p) k ↔
      Pattern.Linker.Keys.Domains v ns p (resultType k) (argumentTypes k) :=
  Proofs.indexed_key idx free amb

/-- Any two complete decompositions end at the same operand and field. -/
theorem Projects.unique_terminal {ns ls e x y}
    (l : Relation.ReflTransGen (Projects ns ls) e x) (lx : Projects.Terminal ns ls x)
    (r : Relation.ReflTransGen (Projects ns ls) e y) (ry : Projects.Terminal ns ls y) : x = y :=
  Proofs.unique_terminal l lx r ry

/-- At the same terminal operand and label used by field evaluation,
an ambiguous key comes exactly from the original grouped selector. -/
theorem Projects.grouping_iff {src p} {δ : Shape.Locals Γ} {k : Ty ps.length}
    (splits : Relation.ReflTransGen (Projects ns ls) e (.field src p))
    (last : Projects.Terminal ns ls (.field src p)) (amb : ¬TupleShape.clear k) :
    Shape.Grouping v ns ps ls Γ δ e k ↔
      ∃ u, Shape.Grouping v ns ps ls Γ δ src.val u ∧ Pattern.Linker.Keys.Selects ns p u k :=
  Proofs.projection_iff splits last amb

theorem Prepared.governsRecords (P : Prepared) (target : Surface.Target) :
    GovernsRecords P (P.rules target) :=
  fun _ _ _ _ _ _ _ _ _ => ⟨id, fun _ => id⟩

theorem GovernsRecords.patterns (p : Pattern.Linker.Profile) (target : Surface.Target) (D : TypeModel) :
    GovernsRecords P (Pattern.Linker.rulesWith p target D) :=
  Proofs.patternRecords p target D

theorem GovernsRecords.union (l : GovernsRecords P r) (h : GovernsRecords P q)
    (eq : r.target = q.target) : GovernsRecords P (r.union q eq) :=
  Proofs.unionRecords l h eq

/-- Recover constructor or update semantics for the actual final term.
No hypothesis about a particular checker or emitted term is required. -/
theorem GovernsRecords.record (g : GovernsRecords P r) (hr : v.rules = some r)
    {old fs} (h : Lowers v ns ps ls Γ (.record old fs) a t.erase) :
    RecordValue P v ns old fs t :=
  Proofs.recordValue g hr h

/-- Explicit fields and paths with a visible value prefix project the named
slot from a recursively justified child in the same designated runtime. -/
theorem GovernsRecords.select (g : GovernsRecords P r) (hr : v.rules = some r)
    (form : Selection ns ls e) (h : Lowers v ns ps ls Γ e a t.erase) :
    FieldValue P v ns e t :=
  Proofs.fieldValue g hr form h

variable {fs : Fields} {R : Record P v.types ps.length} {base : Option (Child v.frag Γ R.branch.self)}
  (xs : Inputs R ns fs base)

/-- Every assignment in source order contributes its own checked right-hand side. -/
theorem Inputs.written (sub : Runtime.Lowered v ns ps xs.children) (k : Fin fs.length) :
    letI := v.types
    ∃ (j : R.branch.Slot) (rhs : Term v.frag Γ (R.branch.arg j)),
      fieldKey ns (fs.get k).1 = some (R.key j) ∧
      Lowers v ns ps ls Γ (fs.get k).2.val (R.branch.arg j) rhs.erase ∧
      ∀ δ ρ, (xs.slots j).meaning v.runtime δ ρ = rhs.eval v.runtime δ ρ :=
  Proofs.written xs sub k

/-- An absent label requires an old record and retains its projected value. -/
theorem Inputs.unwritten (sub : Runtime.Lowered v ns ps xs.children) (j : R.branch.Slot)
    (absent : ∀ k : Fin fs.length, fieldKey ns (fs.get k).1 ≠ some (R.key j)) :
    letI := v.types
    ∃ old, base = some old ∧ Lowers v ns ps ls Γ old.1.val R.branch.self old.2.erase ∧
      ∀ δ ρ, (xs.slots j).meaning v.runtime δ ρ = R.branch.project δ (old.2.eval v.runtime δ ρ) j :=
  Proofs.unwritten xs sub j absent

end Silmaril.Logic.Lem.Datatype.Adapter
