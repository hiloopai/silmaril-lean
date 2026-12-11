module

public import Silmaril.Logic.Lem.Datatype.Adapter.Instance.Signature

/-! # Operations on a specialized datatype in an enclosing model -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core

structure Focus (D : TypeModel) (n : Nat) where
  header : Header
  group : Group header
  law : Interpretation group D
  index : header.Index
  tag : group.Tag index
  sizes : Sizes (law.head index).numArity
  args : Fin (law.head index).arity → Ty n

namespace Focus
variable {D : TypeModel} {n d : Nat} (b : Focus D n)

abbrev Slot := b.group.Slot b.index b.tag
abbrev self := (b.law.self b.index b.sizes).subst b.args
abbrev fields := b.law.fields b.index b.sizes b.tag
abbrev arg (j : b.Slot) := (b.fields j).subst b.args
abbrev params (δ : TyEnv n) : TyEnv (b.law.head b.index).arity := fun j => (b.args j).denote δ

theorem self_carrier (δ : TyEnv n) :
    Val δ b.self = Val (b.params δ) (b.law.self b.index b.sizes) :=
  congrArg HOL.Pointed.carrier ((b.law.self b.index b.sizes).denote_subst b.args δ)

/-- Shallow interpretation through the tree isomorphism, independent of Core code. -/
def build (δ : TyEnv n) (xs : Curried.Args δ b.arg) : Val δ b.self :=
  cast (b.self_carrier δ).symm <| b.law.make b.index b.sizes (b.params δ) b.tag (fun j =>
    cast (congrArg HOL.Pointed.carrier ((b.fields j).denote_subst b.args δ)) (xs j))

def project (δ : TyEnv n) (x : Val δ b.self) (j : b.Slot) : Val δ (b.arg j) :=
  cast (congrArg HOL.Pointed.carrier ((b.fields j).denote_subst b.args δ)).symm
    (b.law.select b.index b.sizes (b.params δ) b.tag (cast (b.self_carrier δ) x) j)

variable {F : Fragment} {M : @Model D F} (f : Pattern.Includes M b.law.model)
  {Γ : Ctx n d}

abbrev Op := Method (b.law.self b.index b.sizes) b.fields

def useOp {a} (o : b.Op a) : Term F Γ (a.subst b.args) :=
  .global ⟨_, f.hom _ (b.law.symbol b.index b.sizes b.tag o), b.args⟩

def intro : Term F Γ (Ty.arrows b.arg b.self) :=
  Ty.subst_arrows b.fields _ b.args ▸ b.useOp f .ctor

def get (x : Term F Γ b.self) (j : b.Slot) : Term F Γ (b.arg j) :=
  .app (b.useOp f (.get j)) x

end Focus

structure Branch (D : TypeModel) (n : Nat) where
  header : Header
  group : Group header
  law : group.Realizes D
  index : header.Index
  tag : group.Tag index
  sizes : Sizes header.lengths
  args : Fin header.params → Ty n

def Branch.focus {D n} (b : Branch D n) : Focus D n :=
  ⟨b.header, b.group, .regular b.law, b.index, b.tag, b.sizes, b.args⟩

namespace Branch
variable {D : TypeModel} {n d : Nat} (b : Branch D n)

abbrev Slot := b.group.Slot b.index b.tag
abbrev self := (b.header.self b.sizes b.index).subst b.args
abbrev fields := b.group.args b.sizes b.index b.tag
abbrev arg (j : b.Slot) := (b.fields j).subst b.args
abbrev params (δ : TyEnv n) : TyEnv b.header.params := fun j => (b.args j).denote δ

/-- Shallow interpretation through the tree isomorphism, independent of Core code. -/
def build (δ : TyEnv n) (xs : Curried.Args δ b.arg) : Val δ b.self :=
  b.focus.build δ xs

def project (δ : TyEnv n) (x : Val δ b.self) (j : b.Slot) : Val δ (b.arg j) :=
  b.focus.project δ x j

variable {F : Fragment} {M : @Model D F} (f : Pattern.Includes M b.law.model)
  {Γ : Ctx n d}

def intro : Term F Γ (Ty.arrows b.arg b.self) :=
  Ty.subst_arrows b.fields _ b.args ▸ Group.useOp f b.sizes b.index b.tag b.args .ctor

def get (x : Term F Γ b.self) (j : b.Slot) : Term F Γ (b.arg j) :=
  .app (Group.useOp f b.sizes b.index b.tag b.args (.get j)) x

end Branch
end Silmaril.Logic.Lem.Datatype.Adapter
