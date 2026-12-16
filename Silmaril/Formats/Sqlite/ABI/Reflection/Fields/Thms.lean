module

public import Silmaril.Formats.Sqlite.ABI.Reflection.Fields.Defs
public import Silmaril.Prelude.CReflect.Thms
import Silmaril.Proofs.Formats.Sqlite.ABI.Reflection.Full

/-! # Typed and pointer metadata agree with the selected tree -/

public section
namespace Silmaril.SqliteABI.Reflection

variable {A K : Type} (abi : A) [ABI.Aligned abi Atom]
variable [Declaration K] (x : K) [r : Reflected x]

instance : PointerMeta.FullIn abi (Object x) Atom := Proofs.SqliteReflection.fullIn abi x

instance : PointerMeta.Full (Object x) Atom :=
  Proofs.SqliteReflection.fullIn sysv x

/-- The equality preserves all nested names as well as leaf identities and storage. -/
theorem tree_eq : treeIn abi (Object x) = r.members.tree r.kind r.label (ABI.field abi) :=
  r.eq _

theorem member_eq (i : Fin (membersOf x).count) :
    (group x (ABI.field abi)).member i = (((membersOf x).field i).provider abi).tree := rfl

theorem placement_field :
    (group x (ABI.field abi)).placement.field = layoutIn abi (Object x) :=
  congrArg LayoutTree.Tree.layout (tree_eq abi x).symm

theorem default_binding :
    CReflect.bindingOf (Object x) = CReflect.bindingIn sysv (Object x) := rfl

end Silmaril.SqliteABI.Reflection
