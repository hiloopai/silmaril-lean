module

public import Silmaril.Logic.Lem.Reconstruction.Language.Scopes
public import Silmaril.Logic.Lem.Shallow.Sized.History.Defs
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Scope

/-! # Logical claims at every size admitted by their written calls -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Sized
open Core Elaboration
open Numeric (Assignment Constraint Satisfies)

variable {g : Store} {ns : Namespace} {kind : Surface.ClaimKind} {e : Surface.Expr}

/-- A competing ordinary or dictionary-passing head cannot justify
narrowing the domain of this claim. -/
def Plain (g : Store) (key : Key) (profile : Numeric.FamilyProfile) : Prop :=
  g.values.lookup key = none ∧ (Qualified.inventory g).context.qualified.lookup key = none ∧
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

/-- Closure retains the original matrix and determines its ordered type,
length and universal parameters. With no observations every width is
required. A constrained schema cannot silently drop every grounding. -/
structure Schema (g : Store) (ns : Namespace) (kind : Surface.ClaimKind) (e : Surface.Expr) where
  logical : kind ≠ .assertion
  closure : Shallow.Sized.Matrix ns e.val
  ranges : List (Constraint closure.params.sizes.length)
  justified : ∃ calls : List (Call g closure), ranges = calls.flatMap Call.constraints
  populated : ∃ ν, Satisfies ranges ν

namespace Schema

def all (h : kind ≠ .assertion) (m : Shallow.Sized.Matrix ns e.val) : Schema g ns kind e :=
  ⟨h, m, [], ⟨[], rfl⟩, fun _ => 0, Shallow.Sized.unrestricted _⟩

variable (s : Schema g ns kind e)

include s in
theorem indexed (key : Key) : Shallow.Sized.History.indexed (.claim key ns kind e) = true := by
  have h := s.closure.closes.sized
  rw [s.closure.closes.params] at h
  simpa [Shallow.Sized.History.indexed] using h

abbrev Index := {ν // Satisfies s.ranges ν}

def demand (i : s.Index) : Demand :=
  {params := s.closure.params.types, locals := s.closure.locals.map Prod.fst
   ctx := Numeric.Source.Meaning.context (s := Shallow.Sized.signature _) i.val s.closure.locals
   type := .bool, sizes := s.closure.params.sizes.zip (List.ofFn i.val)}

def matrix (_ : s.Index) : Surface.ExprNode := s.closure.body.val

def Judges : Prop := ∀ i, (s.demand i).Judges g ns (s.matrix i)

abbrev Terms := ∀ i, (s.demand i).Term g ns (s.matrix i)

theorem judges_iff : s.Judges ↔ Nonempty s.Terms :=
  ⟨fun h => ⟨fun i => Classical.choice (Demand.judges_iff.mp (h i))⟩,
   fun ⟨ts⟩ i => Demand.judges_iff.mpr ⟨ts i⟩⟩

/-- Independent truth of the chosen source trees, before lowering. -/
def Holds {D : TypeModel} (ts : s.Terms) (I : Inputs D) (A : Valuation D g) : Prop :=
  ∀ i δ ρ, Demand.denote (ts i).val I A δ ρ = true

end Schema
end Silmaril.Logic.Lem.Reconstruction.Language.Sized
