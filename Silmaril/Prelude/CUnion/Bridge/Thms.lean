module

public import Silmaril.Prelude.CUnion.Bridge.Defs

/-! # Reconstruction and the byte policy of a chosen constructor -/

public section
namespace Silmaril.CUnion.Arms

variable {T : Type} {n : Nat} {variant : T → Fin n} (a : Arms variant)

variable {inner : CLayout.Layout n} (p : a.Policies inner) (i : Fin n) (v : a.Fields i)

@[simp] theorem valid_put (b : ByteArray) :
    (a.active p).valid (a.put i v) b ↔ (p i).valid v b :=
  Iff.of_eq (congrArg (fun z : Sigma a.Fields => (p z.1).valid z.2 b) (a.get_put i v))

@[simp] theorem meaningful_put (k : Nat) :
    (a.active p).meaningful (a.put i v) k = (p i).meaningful v k :=
  congrArg (fun z : Sigma a.Fields => (p z.1).meaningful z.2 k) (a.get_put i v)

@[simp] theorem encode_put (s : ∀ j, LayoutRep.Selector (p j)) :
    (a.selector p s).encode (a.put i v) = (s i).encode v :=
  congrArg (fun z => (s z.1).encode z.2) (a.get_put i v)

end Silmaril.CUnion.Arms
