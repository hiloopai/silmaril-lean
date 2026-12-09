module

public import Silmaril.Machine.MemInterface.Partial.Thms
public import Silmaril.Machine.MemInterface.Relational.Thms
public import Mathlib.Order.Hom.Basic

/-!
# From partial to relational adapters

Retain both observation predicates and their support law. Only the two
single-valuedness proofs are forgotten. In particular, a request survives
even if its reply graph is empty.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface

open CategoryTheory

universe uCmd uReply vCmd vReply wCmd wReply

namespace Interface.PartialHom

variable {A : Interface.{uCmd, uReply}} {B : Interface.{vCmd, vReply}}
variable {C : Interface.{wCmd, wReply}}

/-- The supported relation underlying a partial adapter. -/
def toRel (f : PartialHom A B) : RelHom A B where
  request := f.request
  reply := f.reply
  support := f.support

@[simp] theorem toRel_identity (A : Interface) : (identity A).toRel = RelHom.id A := rfl

/-- Both compositions witness the same middle command and, for replies,
the same middle reply at that command. -/
@[simp] theorem toRel_comp (f : PartialHom A B) (g : PartialHom B C) :
    (f.comp g).toRel = f.toRel.comp g.toRel := rfl

@[simp] theorem toRel_le_toRel (f g : PartialHom A B) : f.toRel ≤ g.toRel ↔ f ≤ g := Iff.rfl

/-- Inclusion in both graphs is preserved and reflected. -/
def toRelEmbedding (A : Interface.{uCmd, uReply}) (B : Interface.{vCmd, vReply}) :
    PartialHom A B ↪o RelHom A B :=
  OrderEmbedding.ofMapLEIff toRel toRel_le_toRel

end Interface.PartialHom

namespace RelInterface

/-- Change the category tag, keeping the underlying interface and both graphs. -/
def partialGraph : Interface.Partial.{uCmd, uReply} ⥤ RelInterface.{uCmd, uReply} where
  obj X := RelInterface.ofInterface X.toInterface
  map := Interface.PartialHom.toRel
  map_id X := Interface.PartialHom.toRel_identity X.toInterface
  map_comp := Interface.PartialHom.toRel_comp

end RelInterface

end Silmaril.Machine.MemInterface
