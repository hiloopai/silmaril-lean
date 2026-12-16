module

public import Silmaril.Prelude.LayoutTree.Named.Defs
public import Silmaril.Prelude.CReflect.Typed
public import Silmaril.Prelude.PointerMeta.Shape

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

/-- The order of constructors determines indices. Numeric codes can be sparse. -/
structure Tags (κ : Type) (n : Nat) where
  value : Fin n → κ
  injective : Function.Injective value

def Tags.ofList {κ : Type} (xs : List κ) (h : xs.Nodup) : Tags κ xs.length :=
  ⟨xs.get, fun _ _ eq => Fin.ext (h.getElem_inj.mp eq)⟩

def Tags.index? {κ : Type} [DecidableEq κ] (t : Tags κ n) (code : κ) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (t.value i = code)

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
