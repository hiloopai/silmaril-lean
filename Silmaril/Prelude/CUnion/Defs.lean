module

public import Silmaril.Prelude.LayoutTree.Named.Defs
public import Silmaril.Prelude.CReflect.Typed
public import Silmaril.Prelude.CName.Defs
public import Silmaril.Prelude.PointerMeta.Shape
public import Silmaril.Prelude.ValueFamily.Slots
public import Silmaril.Prelude.ValueFamily.Thms
public import Silmaril.Prelude.ValueFamily.Metadata
public import Silmaril.Prelude.ValueFamily.StoredTags

/-! # C union declarations

An arm can itself be an array, struct or union. A tagged declaration
adds a separate leading member in an enclosing struct.
-/

@[expose] public section
namespace Silmaril.CUnion

variable {ι A : Type} {n : Nat}

def payload (arms : Fin n → CLayout.Ty ι) : CLayout.Record ι n :=
  ⟨.union, false, arms⟩

def tagged (tag : CLayout.Ty ι) (arms : Fin n → CLayout.Ty ι) : CLayout.Record ι 2 :=
  ⟨.struct, false, [tag, (payload arms).ty].get⟩

end Silmaril.CUnion

namespace Silmaril.CUnion
variable {T : Type} {n : Nat} {variant : T → Fin n}

/-- A lossless decomposition indexed by the declaration's existing arm projection.
The second law also certifies that reconstruction selects the requested arm. -/
structure Arms (variant : T → Fin n) where
  Fields : Fin n → Type
  get : (x : T) → Fields (variant x)
  put : (i : Fin n) → Fields i → T
  put_get : ∀ x, put (variant x) (get x) = x
  get_put : ∀ i args, Sigma.mk (variant (put i args)) (get (put i args)) =
    (⟨i, args⟩ : Sigma Fields)

/-- Ordered source fields of one constructor, projected from its typed payload. -/
structure ArmMembers (P : Type) where
  slots : CReflect.Slots
  get : P → (j : slots.Index) → slots.type j

namespace Arms

variable (a : Arms variant)

abbrev shape (names : Fin n → String) (ms : (i : Fin n) → ArmMembers (a.Fields i)) :
    CReflect.Shape :=
  .union (.ofFin n names a.Fields) (fun i => (ms i).slots)

def split (x : T) : Sigma a.Fields := ⟨variant x, a.get x⟩

/-- Project typed fields at a statically selected index, when it is active. -/
def get? (i : Fin n) (x : T) : Option (a.Fields i) :=
  let arg := a.split x
  if h : arg.1 = i then some (h ▸ arg.2) else none

end Arms
end Silmaril.CUnion
