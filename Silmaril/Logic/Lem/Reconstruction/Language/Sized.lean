module

public import Silmaril.Logic.Lem.Reconstruction.Language.Scopes
public import Silmaril.Logic.Lem.Shallow.Sized.History.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Scope

/-! # Justifying the domain of a size-indexed logical claim -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Sized
open Core Elaboration
open Numeric (Assignment Constraint Satisfies)

variable {g : Store} {ns : Namespace} {kind : Surface.ClaimKind} {e : Surface.Expr}

/-- Rigid modes and competing ordinary or dictionary-passing heads
cannot justify narrowing this claim via a plain call. -/
def Plain (g : Store) (key : Key) (profile : Numeric.FamilyProfile) : Prop :=
  key ∉ g.rigidModes ∧ g.values.lookup key = none ∧ (Qualified.inventory g).context.qualified.lookup key = none ∧
  (Qualified.inventory g).context.methods.lookup key = none ∧
  ∃ q, (Numeric.Class.signatures g.numeric).lookup key = some q ∧ q.needs = [] ∧ q.plain.profile = profile

/-- An unshadowed call in the matrix, reached without crossing a binder.
Its mandatory argument ascription determines the instantiation even
before any constraints are assumed. -/
structure Call (g : Store) {src : Surface.ExprNode} (m : Shallow.Sized.Matrix ns src) where
  path : Surface.Path
  annotation : Surface.Ty
  occurs : ∃ fuel, (path, annotation) ∈ Shallow.Sized.Conditional.calls fuel m.body.val
  free : path.root.val ∉ m.locals.map Prod.fst
  key : Key
  resolves : ns.Resolves (components path) key
  plain : Numeric.Adapter.Constrained.marked ns key = false ∧ Classes.Adapter.reserved ns (.ident path) = false
  available : ns.unavailableAt key = none
  profile : Numeric.FamilyProfile
  known : Plain g key profile
  domain : Numeric.Ty profile.arity profile.lengths
  arrow : ∃ b, profile.scheme.body = .arr domain b
  observed : m.params.Ty
  written : Numeric.Source.TypeIn ns m.params annotation.val observed
  inst : Numeric.Adapter.Determined ⟨[], profile.scheme.body⟩ [] domain observed

variable {src : Surface.ExprNode} {m : Shallow.Sized.Matrix ns src}

def Call.constraints (x : Call g m) : List (Constraint m.params.sizes.length) :=
  x.profile.scheme.ranges.map (·.subst x.inst.sizes)

def Call.Possible (x : Call g m) (ν : Assignment m.params.sizes.length) : Prop :=
  ∃ μ τ, Satisfies x.profile.scheme.ranges μ ∧ (x.domain.erase μ).subst τ = x.observed.erase ν

/-- Specialize the fixed lexical matrix *before* imposing any ranges. -/
def demandAt (m : Shallow.Sized.Matrix ns src) (ν : Assignment m.params.sizes.length) : Demand :=
  {params := m.params.types, locals := m.locals.map Prod.fst
   ctx := Numeric.Source.Meaning.context (s := Shallow.Sized.signature _) ν m.locals
   type := .bool, sizes := m.params.sizes.zip (List.ofFn ν)}

def Typable (g : Store) (m : Shallow.Sized.Matrix ns src) (ν : Assignment m.params.sizes.length) : Prop :=
  (demandAt m ν).Judges g ns m.body.val

def Observed (g : Store) (m : Shallow.Sized.Matrix ns src) (rs : List (Constraint m.params.sizes.length)) : Prop :=
  ∃ calls : List (Call g m), rs = calls.flatMap Call.constraints

theorem Observed.empty {rs} (h : Observed {} m rs) : rs = [] := by
  obtain ⟨_ | ⟨x, _⟩, rfl⟩ := h
  · rfl
  · obtain ⟨_, found, _⟩ := x.known.2.2.2.2; cases found

/-- Excluding a width requires ruling out *every* derivation there,
without reference to goal truth, realization or a chosen lowering. -/
def Necessary (g : Store) (m : Shallow.Sized.Matrix ns src) (rs : List (Constraint m.params.sizes.length)) : Prop :=
  ∀ ν, Typable g m ν → Satisfies rs ν

/-- The closure fixes the original matrix and its ordered type, size
and universal parameters. Both routes require an inhabited domain.
`Judges` checks the Boolean matrix at every assignment in it. -/
structure Schema (g : Store) (ns : Namespace) (kind : Surface.ClaimKind) (e : Surface.Expr) where
  logical : kind ≠ .assertion
  closure : Shallow.Sized.Matrix ns e.val
  ranges : List (Constraint closure.params.sizes.length)
  justified : Observed g closure ranges ∨ Necessary g closure ranges
  populated : ∃ ν, Satisfies ranges ν

namespace Schema

def all (h : kind ≠ .assertion) (m : Shallow.Sized.Matrix ns e.val) : Schema g ns kind e :=
  ⟨h, m, [], .inl ⟨[], rfl⟩, fun _ => 0, Shallow.Sized.unrestricted _⟩

/-- Use a proof about all scoped derivations instead of collecting
constraints from named calls. `Judges` is still required. -/
def ofTyping (h : kind ≠ .assertion) (m : Shallow.Sized.Matrix ns e.val)
    (ranges : List (Constraint m.params.sizes.length)) (necessary : Necessary g m ranges)
    (populated : ∃ ν, Satisfies ranges ν) : Schema g ns kind e :=
  ⟨h, m, ranges, .inr necessary, populated⟩

variable (s : Schema g ns kind e)

include s in
theorem indexed (key : Key) : Shallow.Sized.History.indexed (.claim key ns kind e) = true := by
  have h := s.closure.closes.sized
  rw [s.closure.closes.params] at h
  simpa [Shallow.Sized.History.indexed] using h

abbrev Index := {ν // Satisfies s.ranges ν}

def demand (i : s.Index) : Demand := demandAt s.closure i.val

def matrix (_ : s.Index) : Surface.ExprNode := s.closure.body.val

def Judges : Prop := ∀ i, (s.demand i).Judges g ns (s.matrix i)

theorem typable_iff (h : Necessary g s.closure s.ranges) (ok : s.Judges) (ν) :
    Typable g s.closure ν ↔ Satisfies s.ranges ν :=
  ⟨h ν, fun hv => ok ⟨ν, hv⟩⟩

theorem exists_typable (ok : s.Judges) : ∃ ν, Typable g s.closure ν :=
  let ⟨ν, hv⟩ := s.populated
  ⟨ν, ok ⟨ν, hv⟩⟩

abbrev Terms := ∀ i, (s.demand i).Term g ns (s.matrix i)

theorem judges_iff : s.Judges ↔ Nonempty s.Terms :=
  ⟨fun h => ⟨fun i => Classical.choice (Demand.judges_iff.mp (h i))⟩,
   fun ⟨ts⟩ i => Demand.judges_iff.mpr ⟨ts i⟩⟩

/-- Independent truth of the chosen source trees, before lowering. -/
def Holds {D : TypeModel} (ts : s.Terms) (I : Inputs D) (A : Valuation D g) : Prop :=
  ∀ i δ ρ, Demand.denote (ts i).val I A δ ρ = true

end Schema
end Silmaril.Logic.Lem.Reconstruction.Language.Sized
