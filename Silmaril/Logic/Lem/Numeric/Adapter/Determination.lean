module

public import Silmaril.Logic.Lem.Numeric.Adapter.Match
public import Silmaril.Logic.Lem.TupleShape.Defs
import Silmaril.Proofs.Logic.Lem.Numeric.Determination

/-! # Determining a family instance from observed operands and results -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter
variable {m l n k : Nat}

/-- Tuple boundaries depend on the shape of the type, independently of
the values of its nominal length slots. -/
theorem clear_erase (a : Ty n k) (u v : Assignment k) :
    TupleShape.clear (a.erase u) = TupleShape.clear (a.erase v) :=
  TupleShape.Symbolic.clear_erase a u v

/-- The sizes and ordinary substitutions are determined even if the
carrier does not determine the grouping of a tuple. -/
def Match.Unique {s : Scheme m l} {cs : List (Constraint k)} {obs : Observations m l n k}
    (u : Match s cs obs) : Prop :=
  ∀ ν, Satisfies cs ν → ∀ μ τ, (∀ e ∈ obs, (e.1.erase μ).subst τ = e.2.erase ν) →
    μ = (fun i => (u.sizes i).eval ν) ∧ τ = (fun i => (u.types i).erase ν)

/-- Uniqueness including all source tuple boundaries. -/
structure Match.Determines {s : Scheme m l} {cs : List (Constraint k)} {obs : Observations m l n k}
    (u : Match s cs obs) : Prop where
  unique : u.Unique
  clear : ∀ ν, TupleShape.clear ((s.body.subst u.types u.sizes).erase ν)

theorem Match.unique_observations {s : Scheme m l} {cs : List (Constraint k)} {obs : Observations m l n k}
    (u : Match s cs obs) (sizes : (Solver.solve? cs (collectAll obs).sizes).isSome)
    (types : ∀ i, i ∈ (collectAll obs).types.map Prod.fst)
    (ν : Assignment k) (ok : Satisfies cs ν) (μ : Assignment l) (τ : Fin m → Core.Ty n)
    (h : ∀ e ∈ obs, (e.1.erase μ).subst τ = e.2.erase ν) :
    μ = (fun i => (u.sizes i).eval ν) ∧ τ = (fun i => (u.types i).erase ν) :=
  Proofs.determined μ τ ν sizes types ok h (u.agrees ν ok)

/-- Independent pivots and type coverage may come from different operands
or the expected result. Agreement still requires *all* observations. -/
def byPivots? (s : Scheme m l) (cs : List (Constraint k)) (obs : Observations m l n k)
    (sp : Surface.Span) : Option {u : Match s cs obs // u.Unique} := do
  let slots := collectAll obs
  match eq : Solver.solve? cs slots.sizes with
  | none => none
  | some σ =>
    if all : ∀ i, i ∈ slots.types.map Prod.fst then do
      let u ← (checkMatch s cs obs slots σ sp).toOption
      return ⟨u, u.unique_observations (Option.isSome_iff_exists.mpr ⟨σ, eq⟩) all⟩
    else none

def determineBy? (s : Scheme m l) (cs : List (Constraint k)) (obs : Observations m l n k)
    (sp : Surface.Span) : Option {u : Match s cs obs // u.Determines} := do
  let ⟨u, unique⟩ ← byPivots? s cs obs sp
  if clear : TupleShape.clear ((s.body.subst u.types u.sizes).erase (fun _ => 0)) then
    return ⟨u, unique, fun ν => (clear_erase _ ν (fun _ => 0)).trans clear⟩
  else none

/-- Specialize the inversion argument to a single observed type. -/
theorem Match.unique_result {s : Scheme m l} {cs : List (Constraint k)} {a : Ty m l} {b : Ty n k}
    (u : Match s cs [(a, b)]) (sizes : (Solver.solve? cs (collect a b).sizes).isSome)
    (types : ∀ i, i ∈ (collect a b).types.map Prod.fst)
    (ν : Assignment k) (ok : Satisfies cs ν) (μ : Assignment l) (τ : Fin m → Core.Ty n)
    (h : (a.erase μ).subst τ = b.erase ν) :
    μ = (fun i => (u.sizes i).eval ν) ∧ τ = (fun i => (u.types i).erase ν) :=
  u.unique_observations sizes types ν ok μ τ (by simpa using h)

/-- All Core substitutions with the observed result agree, even those
whose lengths are not given by polynomials. The complete instantiated
arrow also determines its source tuple boundaries. -/
structure Determined (s : Scheme m l) (cs : List (Constraint k)) (a : Ty m l) (b : Ty n k)
    extends Match s cs [(a, b)] where
  unique : ∀ ν, Satisfies cs ν → ∀ μ τ, (a.erase μ).subst τ = b.erase ν →
    μ = (fun i => (sizes i).eval ν) ∧ τ = (fun i => (types i).erase ν)
  clear : ∀ ν, TupleShape.clear ((s.body.subst types sizes).erase ν)

/-- Missing domains may be proposed only using independent pivots.
Range propagation and heuristic renaming can find a match without
establishing uniqueness. -/
def determine? (s : Scheme m l) (cs : List (Constraint k)) (a : Ty m l) (b : Ty n k)
    (sp : Surface.Span) : Option (Determined s cs a b) := do
  let ⟨u, h⟩ ← determineBy? s cs [(a, b)] sp
  return ⟨u, fun ν ok μ τ eq => h.unique ν ok μ τ (by simpa using eq), h.clear⟩

end Silmaril.Logic.Lem.Numeric.Adapter
