module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Numeric.Adapter.Defs

/-! # Rank-one Lem signatures with class and length constraints -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained
open Elaboration (Namespace Key Check reject)
open Classes (Requirement Qualified)

variable {n k : Nat} {F : Core.Fragment}

def arrows : List (Requirement n) → Ty n k → Ty n k
  | [], a => a
  | p :: ps, a => .arr (Ty.ofCore .param p.goal.dict) (arrows ps a)

theorem erase_rigid (a : Core.Ty n) (ν : Assignment k) :
    (Ty.ofCore .param a).erase ν = a :=
  (Ty.erase_ofCore a .param ν).trans (Core.Ty.subst_id a)

theorem erase_arrows (ps : List (Requirement n)) (a : Ty n k) (ν : Assignment k) :
    (arrows ps a).erase ν = Core.Ty.arrows (fun i => (ps.get i).goal.dict) (a.erase ν) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg₂ Core.Ty.arr (erase_rigid p.goal.dict ν) ih

structure Signature where
  plain : Source.Signature
  needs : List (Requirement plain.params.types.length)
  deriving DecidableEq

namespace Signature

def lower (q : Signature) : Source.Signature :=
  ⟨q.plain.params, q.plain.scheme.ranges, arrows q.needs q.plain.scheme.body⟩

def inputs (q : Signature) : Elaboration.FamilyInputs :=
  ⟨q.plain.profile, q.needs.map fun p => Ty.ofCore .param p.goal.dict⟩

private theorem prefix_arrows (ps : List (Requirement n)) (a : Ty n k) :
    (ps.map fun p => Ty.ofCore .param p.goal.dict).foldr Ty.arr a = arrows ps a := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (Ty.arr (Ty.ofCore .param p.goal.dict)) ih

theorem inputs_lower (q : Signature) : q.inputs.lower = q.lower.profile :=
  congrArg (fun body => FamilyProfile.mk _ _ ⟨q.plain.scheme.ranges, body⟩) (prefix_arrows q.needs _)

def instanceAt (q : Signature) (ν : Assignment q.plain.params.sizes.length) : Qualified :=
  ⟨⟨_, q.plain.scheme.body.erase ν⟩, q.needs⟩

theorem erase_lower (q : Signature) (ν : Assignment q.plain.params.sizes.length) :
    (⟨_, q.lower.scheme.body.erase ν⟩ : Core.Scheme) = (q.instanceAt ν).lower :=
  congrArg (Core.Scheme.mk _) (erase_arrows q.needs _ ν)

def Specifies (q : Signature) (ns : Namespace) (lookup : Classes.Source.Lookup) (s : Surface.Scheme) : Prop :=
  Source.SpecifiesIn ns (Classes.Source.withoutClasses s) q.plain ∧
  Classes.Source.Constraints lookup q.plain.params.types (Classes.Source.predicates s) q.needs ∧
  ∀ ν, (q.instanceAt ν).Valid

end Signature

def signature (ns : Namespace) (lookup : Classes.Source.Lookup) (fuel : Nat) (s : Surface.Scheme) :
    Check {q : Signature // q.Specifies ns lookup s} := do
  let ⟨a, ha⟩ ← Source.signatureIn ns fuel (Classes.Source.withoutClasses s)
  let ⟨ps, hp⟩ ← Classes.Source.constraints lookup a.params.types (Classes.Source.predicates s)
  let q := Signature.mk a ps
  if h : (q.instanceAt (fun _ => 0)).Valid then return ⟨q, ha, hp, fun _ => h⟩
  else reject s.body.span "duplicate constraint or explicit use of an inline class"

/-- The log freezes class identities, including interfaces with identical dictionary types. -/
abbrev Table := List (Key × Signature)

def family (q : Signature) (f : Core.Hom q.lower.scheme.fragment F) : Family F :=
  ⟨_, _, q.lower.scheme, f⟩

def symbol (q : Signature) (f : Core.Hom q.lower.scheme.fragment F)
    (ν : Assignment q.plain.params.sizes.length) (ok : Satisfies q.plain.scheme.ranges ν) :
    F.Const (q.instanceAt ν).lower :=
  q.erase_lower ν ▸ f _ (.mk ν ok)

private theorem cast_symbol {D : Core.TypeModel} (M : @Core.Model D F) {a b : Core.Ty n}
    (h : a = b) (c : F.Const ⟨n, a⟩) (δ : Core.TyEnv n) :
    M ⟨n, b⟩ (congrArg (Core.Scheme.mk n) h ▸ c) δ = (h ▸ M _ c δ : Core.Val δ b) := by
  cases h; rfl

/-- Viewing the lowered family symbol at a qualified scheme changes
only the type of its dictionary prefix. -/
theorem symbol_eval {D : Core.TypeModel} (M : @Core.Model D F) (q : Signature)
    (f : Core.Hom q.lower.scheme.fragment F) (ν : Assignment q.plain.params.sizes.length)
    (ok : Satisfies q.plain.scheme.ranges ν) (δ : Core.TyEnv q.plain.params.types.length) :
    letI := D
    M _ (symbol q f ν ok) δ =
      Eq.ndrec (motive := Core.Val δ) (M _ (f _ (.mk ν ok)) δ) (erase_arrows q.needs q.plain.scheme.body ν) :=
  cast_symbol M (erase_arrows q.needs q.plain.scheme.body ν) (f _ (.mk ν ok)) δ

def recover (q : Signature) (a : Family F) :
    Option {f : Core.Hom q.lower.scheme.fragment F // a = family q f} :=
  if h : a.profile = q.lower.profile then
    let f := cast (congrArg (fun p : FamilyProfile => Core.Hom p.scheme.fragment F) h) a.hom
    some ⟨f, by cases a; cases h; rfl⟩
  else none

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained
