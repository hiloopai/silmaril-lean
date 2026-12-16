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

end Silmaril.ByteStruct.PrivateImport
