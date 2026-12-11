module

public import Mathlib.Logic.Equiv.Defs
public import Silmaril.Logic.Lem.Numeric.Adapter.Batch
public import Silmaril.Logic.Lem.Shallow.Defs

/-! # Native values at a constrained rank-one Lem scheme -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric
open Core (TypeModel TyEnv Fragment Model NumExpr)
variable {n k m l : Nat} {T : TypeModel} {F : Fragment}

/-- Use the original pointed carrier. Even a parameter absent from
the erased type is part of the function's domain. -/
abbrev Scheme.Values (s : Scheme n k) (T : TypeModel) :=
  (ν : Assignment k) → Satisfies s.ranges ν → (δ : TyEnv n) → (@Ty.denote _ _ T ν δ s.body).carrier

/-- There are precisely as many Core symbols as admitted assignments.
Transport only along the interpretation law for numeric erasure. -/
def Scheme.valuesEquiv (s : Scheme n k) (T : TypeModel) : @Model T s.fragment ≃ s.Values T :=
  letI := T
  { toFun := fun M ν ok δ => cast (congrArg HOL.Pointed.carrier (s.body.denote_erase ν δ)) (M _ (.mk ν ok) δ)
    invFun := fun v _ c => match c with
      | .mk ν ok => fun δ => cast (congrArg HOL.Pointed.carrier (s.body.denote_erase ν δ).symm) (v ν ok δ)
    left_inv := by intro M; funext a c δ; cases c; simp
    right_inv := by intro v; funext ν ok δ; simp }

def Family.denote (f : Family F) (M : @Model T F) : f.scheme.Values T :=
  letI := T
  f.scheme.valuesEquiv T (M.reduct f.hom)

/-- Direct vector positions and lexical evaluation of the symbolic body. -/
def Scheme.denote (s : Scheme n k) (M : @Model (Vector.types T) F) (e : s.Body F) :
    s.Values (Vector.types T) :=
  s.valuesEquiv _ (Adapter.meaning M s e)

/-- Pull back an entire family along symbolic type and size arguments.
The caller's constraints must entail every callee constraint. -/
def Scheme.Values.pull {s : Scheme n k} (v : s.Values T)
    {cs : List (Constraint l)} (τ : Fin n → Ty m l) (σ : Fin k → NumExpr l)
    (valid : ∀ ν, Satisfies cs ν → Satisfies s.ranges (fun j => (σ j).eval ν)) :
    (Scheme.mk cs (s.body.subst τ σ)).Values T :=
  letI := T
  fun ν ok δ => cast (congrArg HOL.Pointed.carrier (s.body.denote_subst τ σ ν δ).symm)
    (v _ (valid ν ok) (fun j => (τ j).denote ν δ))

end Silmaril.Logic.Lem.Numeric

namespace Silmaril.Logic.Lem.Shallow
open Elaboration Numeric
variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File}

/-- A public spelling at the complete profile, including all ranges
and the dictionary prefix of a qualified family. -/
structure FamilyValue (b : Build t reg w fs) (path : Key) (p : FamilyProfile) where
  key : Key
  resolves : (publicNames b.exports).Resolves path key
  hom : Core.Hom p.scheme.fragment b.world.frag
  found : b.world.familyAt key = some ⟨p.arity, p.lengths, p.scheme, hom⟩

def family? (b : Build t reg w fs) (path : Key) (p : FamilyProfile) :
    Option (FamilyValue b path p) := do
  let k ← ((publicNames b.exports).resolve default path).toOption
  match h : b.world.familyAt k.val with
  | none => none
  | some f =>
    if eq : f.profile = p then
      some (eq ▸ (⟨k.val, k.property, f.hom, h⟩ : FamilyValue b path f.profile))
    else none

variable {b : Build t reg w fs} {path : Key} {p : FamilyProfile}

def FamilyValue.family (v : FamilyValue b path p) : Family b.world.frag :=
  ⟨p.arity, p.lengths, p.scheme, v.hom⟩

/-- Allow clients to interpret nominal heads in the designated model
or any provably equal presentation of it. -/
def FamilyValue.atModel (v : FamilyValue b path p) {T : Core.TypeModel} (h : b.world.types = T) :
    p.scheme.Values T :=
  v.family.denote (b.world.runtimeAt h)

def FamilyValue.apply (v : FamilyValue b path p) : p.scheme.Values w.types :=
  v.atModel b.files.extension.types_eq

end Silmaril.Logic.Lem.Shallow
