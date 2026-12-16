module

public import Silmaril.Prelude.ByteStruct.Thms
import Silmaril.Prelude.ByteStruct.Derive

/-! A public record can use the generator without re-exporting it. -/

@[expose] public section
namespace Silmaril.ByteStruct.PrivateImport

@[c_struct]
structure Entry where
  tag : UInt8

example : (treeOf Entry).layout = Entry.defaultLayout.field := HasLayoutTree.layout_eq

example {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar] :
    (treeIn abi Entry).layout = (Entry.layout abi).field := HasLayoutTreeIn.layout_eq

@[c_struct]
structure Box (T : Type) where
  item : T

inductive Future
instance : CLayout.HasType Future := ⟨.leaf .unsignedInt⟩

@[c_struct]
structure Late (T : Type) where
  o : Future
  t : T

@[c_struct c_typedef="OpaqueCode"]
structure Sealed where
  private mk ::
  item : UInt8

structure PreNamed (T : Type) where
  item : T

abbrev preNamedKey (T : Type) : ValueFamily.Descriptor (PreNamed T) "field" := .mk

instance (T : Type) [Inhabited T] : HasCName (preNamedKey T) :=
  ⟨.struct (.named "original") none⟩

/-- error: 'Silmaril.ByteStruct.PrivateImport.PreNamed.FieldFamily' already has a HasCName -/
#guard_msgs in
attribute [c_struct c_typedef="Replacement"] PreNamed

attribute [c_struct] PreNamed

end Silmaril.ByteStruct.PrivateImport
