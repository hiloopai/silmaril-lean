module

public import Silmaril.Logic.Lem.Datatype.Patterns.Thms

/-! # Operations on a specialized datatype in an enclosing model -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core

structure Branch (D : TypeModel) (n : Nat) where
  header : Header
  group : Group header
  law : group.Realizes D
  index : header.Index
  tag : group.Tag index
  sizes : Sizes header.lengths
  args : Fin header.params → Ty n

namespace Branch
variable {D : TypeModel} {n d : Nat} (b : Branch D n)

abbrev Slot := b.group.Slot b.index b.tag
abbrev self := (b.header.self b.sizes b.index).subst b.args
abbrev fields := b.group.args b.sizes b.index b.tag
abbrev arg (j : b.Slot) := (b.fields j).subst b.args
abbrev params (δ : TyEnv n) : TyEnv b.header.params := fun j => (b.args j).denote δ

theorem self_carrier (δ : TyEnv n) :
    Val δ b.self = Val (b.params δ) (b.header.self b.sizes b.index) :=
  congrArg HOL.Pointed.carrier ((b.header.self b.sizes b.index).denote_subst b.args δ)

/-- Shallow interpretation through the tree isomorphism, independent of Core code. -/
def build (δ : TyEnv n) (xs : Curried.Args δ b.arg) : Val δ b.self :=
  cast (b.self_carrier δ).symm <| b.law.make b.sizes (b.params δ) b.index b.tag (fun j =>
    cast (congrArg HOL.Pointed.carrier ((b.fields j).denote_subst b.args δ)) (xs j))

def project (δ : TyEnv n) (x : Val δ b.self) (j : b.Slot) : Val δ (b.arg j) :=
  cast (congrArg HOL.Pointed.carrier ((b.fields j).denote_subst b.args δ)).symm
    (b.law.select b.sizes (b.params δ) b.index b.tag (cast (b.self_carrier δ) x) j)

variable {F : Fragment} {M : @Model D F} (f : Pattern.Includes M b.law.model)
  {Γ : Ctx n d}

def intro : Term F Γ (Ty.arrows b.arg b.self) :=
  Ty.subst_arrows b.fields _ b.args ▸ Group.useOp f b.sizes b.index b.tag b.args .ctor

def get (x : Term F Γ b.self) (j : b.Slot) : Term F Γ (b.arg j) :=
  .app (Group.useOp f b.sizes b.index b.tag b.args (.get j)) x

end Branch
end Silmaril.Logic.Lem.Datatype.Adapter
