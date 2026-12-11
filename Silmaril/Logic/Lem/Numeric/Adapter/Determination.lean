module

public import Silmaril.Logic.Lem.Numeric.Adapter.Match
public import Silmaril.Logic.Lem.TupleShape.Defs
import Silmaril.Proofs.Logic.Lem.Numeric.Determination

/-! # Determining a family instance from a result type alone -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter
variable {m l n k : Nat}

/-- Tuple boundaries depend on the shape of the type, independently of
the values of its nominal length slots. -/
theorem clear_erase (a : Ty n k) (u v : Assignment k) :
    TupleShape.clear (a.erase u) = TupleShape.clear (a.erase v) :=
  Proofs.clear_erase a u v

/-- Invert the nominal heads and all nested arguments. Independent
pivots and coverage make the observed specialization injective. -/
theorem Match.unique_result {s : Scheme m l} {cs : List (Constraint k)} {a : Ty m l} {b : Ty n k}
    (u : Match s cs [(a, b)]) (sizes : (Solver.solve? cs (collect a b).sizes).isSome)
    (types : ∀ i, i ∈ (collect a b).types.map Prod.fst)
    (ν : Assignment k) (ok : Satisfies cs ν) (μ : Assignment l) (τ : Fin m → Core.Ty n)
    (h : (a.erase μ).subst τ = b.erase ν) :
    μ = (fun i => (u.sizes i).eval ν) ∧ τ = (fun i => (u.types i).erase ν) :=
  Proofs.determined μ τ ν sizes types ok h (u.agrees ν ok (a, b) (.head _))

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
  let slots := collect a b
  match eq : Solver.solve? cs slots.sizes with
  | none => none
  | some σ =>
    if all : ∀ i, i ∈ slots.types.map Prod.fst then do
      let u ← (checkMatch s cs [(a, b)] slots σ sp).toOption
      if clear : TupleShape.clear ((s.body.subst u.types u.sizes).erase (fun _ => 0)) then
        return ⟨u, u.unique_result (Option.isSome_iff_exists.mpr ⟨σ, eq⟩) all,
          fun ν => (clear_erase _ ν (fun _ => 0)).trans clear⟩
      else none
    else none

end Silmaril.Logic.Lem.Numeric.Adapter
