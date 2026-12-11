module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Certificate
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Datatype

/-! # Agreement between Map.lookup and the declared Maybe group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
open Core Elaboration Literals
open Structural Datatype Standard.VerifiedTargets.Emitted
open Indreln.Source.Adapter (maybeTy maybeHead Results)

/-- The carrier comes from the actual allocated group, not an
independently chosen bijection with Option. -/
def Allocated {t} (p : Standard.Prepared t) : Prop :=
  ∀ g, findGroup p.groups Maybe.schema = some g → ∃ u, p.results? = some (Maybe.results g.property u)

def unreserved (fs : List Surface.File) {t} (profile : Standard.Profile t) : Bool :=
  decide (maybeHead ∉ Standard.fixed ++ (Standard.widthHeads ⟨Standard.wordSize fs, profile.words?⟩ ++
    Standard.reservedHeads fs))

variable {w : World} (i : Input w)

structure Options where
  old : List TypeCtor
  layout : (Maybe.group old).Realizes (types i.base)
  exported : Standard.Variant.Exported w (Maybe.schema old)
  ops : @Pattern.Includes (types i.base) _ _ i.model layout.model
  no : Ctor w (Maybe.schema old) (0 : Fin 1) (0 : Fin 2) "Nothing"
  yes : Ctor w (Maybe.schema old) (0 : Fin 1) (1 : Fin 2) "Just"
  codec : ∃ u, i.codec = some (Maybe.results layout u)

variable {i} (o : Options i) {n d} {Γ : Ctx n d} (a : Ty n)

theorem anchor_eq : Datatype.Adapter.anchor (k := 0) = Fin.elim0 := Subsingleton.elim _ _

def nothing : Term w.frag Γ (maybeTy a) :=
  (Ref.mk _ o.no.val (fun _ => a)).term (congrArg (fun s => Ty.named maybeHead s (fun _ => a)) anchor_eq)

def just : Term w.frag Γ (.arr a (maybeTy a)) :=
  (Ref.mk _ o.yes.val (fun _ => a)).term
    (congrArg (fun s => Ty.arr a (Ty.named maybeHead s (fun _ => a))) anchor_eq)

def isJust : Term w.frag Γ (.arr (maybeTy a) .bool) :=
  letI := types i.base
  Group.useOp o.ops Fin.elim0 (0 : Fin 1) (1 : Fin 2) (fun _ => a) .test

def payload : Term w.frag Γ (.arr (maybeTy a) a) :=
  letI := types i.base
  Group.useOp o.ops Fin.elim0 (0 : Fin 1) (1 : Fin 2) (fun _ => a) .select

def pack (δ : TyEnv n) : Option (@Val _ (types i.base) δ a) ≃ @Val _ (types i.base) δ (maybeTy a) :=
  letI := types i.base
  (Maybe.view o.layout (fun _ => a.denote δ)).symm

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
