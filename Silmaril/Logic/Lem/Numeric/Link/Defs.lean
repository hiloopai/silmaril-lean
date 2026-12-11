module

public import Silmaril.Logic.Lem.Numeric.Link.Family
public import Silmaril.Logic.Lem.Numeric.Expression.Defs
public import Silmaril.Logic.Lem.Numeric.Solver.Thms
public import Silmaril.Logic.Lem.Elaboration.World.Defs

/-! # Type-preserving Core references and definition batches for numeric declarations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric

open Core (Fragment Hom NumExpr Ref)

variable {F : Fragment} {k l n m d : Nat}

abbrev Scheme.Body (s : Scheme n k) (F : Fragment) :=
  Expr F s.ranges (fun _ => Fin.elim0) s.body

/-- An ordinary nonrecursive Core batch. No enumeration or freshness assumption. -/
def Scheme.definitions (s : Scheme n k) (D : Hom Core.Data.fragment F) (V : Hom Vector.fragment F)
    (body : s.Body F) : Core.Definitions F s.fragment
  | _, .mk ν ok => body.lower D V ν ok

/-- One concrete specialization for a caller such as `Elaboration.World.extend`. -/
def Scheme.body? (s : Scheme n k) (D : Hom Core.Data.fragment F) (V : Hom Vector.fragment F)
    (body : s.Body F) (ν : Assignment k) : Option (Σ t, Elaboration.Body F t) :=
  if ok : Satisfies s.ranges ν then some ⟨⟨n, s.body.erase ν⟩, body.lower D V ν ok⟩
  else none

/-- Recover the inclusion at a complete profile. Matching only the
arrow at one assignment would lose phantom indices and constraints. -/
def Family.atProfile (u : Family F) (q : FamilyProfile) :
    Option {f : Hom q.scheme.fragment F // u = ⟨_, _, q.scheme, f⟩} :=
  if h : u.profile = q then
    let f := cast (congrArg (fun p : FamilyProfile => Hom p.scheme.fragment F) h) u.hom
    some ⟨f, by cases u; cases h; rfl⟩
  else none

/-- A reference supplied by name resolution, with a checked instance at every admitted size. -/
structure Global (F : Fragment) (n : Nat) (cs : List (Constraint k)) where
  type : Ty n k
  atSize : ∀ ν, Satisfies cs ν → {r : Ref F n // r.type = type.erase ν}

variable {cs : List (Constraint k)}

/-- Import an ordinary resolved constant at symbolic type arguments. -/
def Global.ofEntry (e : Elaboration.Entry F) (τ : Fin e.1.arity → Ty n k) : Global F n cs :=
  ⟨Ty.ofCore τ e.1.body, fun ν _ =>
    ⟨⟨e.1, e.2, fun i => (τ i).erase ν⟩, (Ty.erase_ofCore e.1.body τ ν).symm⟩⟩

def Global.expr (g : Global F n cs) {Γ : Context n k d} : Expr F cs Γ g.type :=
  .leaf fun ν ok => let r := g.atSize ν ok; r.val.term r.property

/-- Reference an admitted instance at symbolic arguments. -/
def Family.global (p : Family F) (τ : Fin p.arity → Ty n k) (σ : Fin p.lengths → NumExpr k)
    (ok : ∀ ν, Satisfies cs ν → Satisfies p.scheme.ranges (fun i => (σ i).eval ν)) : Global F n cs :=
  ⟨p.scheme.body.subst τ σ, fun ν hv =>
    ⟨⟨_, p.symbol _ (ok ν hv), fun i => (τ i).erase ν⟩, (p.scheme.body.erase_subst τ σ ν).symm⟩⟩

/-- The linker supplies the scheme-preserving inclusion and both substitutions.
Discharge *all* of the callee's ranges in the caller's numeric context. -/
def Scheme.use? (s : Scheme m l) (f : Hom s.fragment F) (cs : List (Constraint k))
    (τ : Fin m → Ty n k) (σ : Fin l → NumExpr k) : Option (Global F n cs) :=
  if valid : (s.subst σ).ranges.all (Solver.proves cs) then
    some (Family.global ⟨m, l, s, f⟩ τ σ (Solver.instance_sound s σ valid))
  else none

end Silmaril.Logic.Lem.Numeric
