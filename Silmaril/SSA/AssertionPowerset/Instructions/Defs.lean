module

public import Silmaril.SSA.AssertionPowerset.Exact.Thms
public import Silmaril.SSA.AssertionPowerset.Heap.Thms

/-! # Krishnaswami's four instructions and specifications (§1.1, §6.2) -/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Heap

variable {L V X Y : Type} [DecidableEq L]

/-- The expected contents of a read are a ghost. Running it ignores this field. -/
inductive Op (L V : Type) : Type → Type 1
  | read (l : L) (ghost : V) : Op L V V
  | write (l : L) (v : V) : Op L V Unit
  | alloc (v : V) : Op L V L
  | free (l : L) : Op L V Unit

def Op.run : Op L V X → Beh (Heap L V) X
  | .read l _ => Heap.read l
  | .write l v => Heap.write l v
  | .alloc v => Heap.alloc v
  | .free l => Heap.free l

def Op.pre : Op L V X → Set (Heap L V)
  | .read l v => {cell l v}
  | .write l _ | .free l => Set.range (cell l)
  | .alloc _ => {empty}

def Op.post : Op L V X → Post (Heap L V) X
  | .read l v => fun x => {h | x = v ∧ h = cell l v}
  | .write l v => fun _ => {cell l v}
  | .alloc v => fun l => {cell l v}
  | .free _ => fun _ => {empty}

def Op.allocates : Op L V X → Bool
  | .alloc _ => true
  | _ => false

def Op.frees : Op L V X → Bool
  | .free _ => true
  | _ => false

def Op.Independent (f : Op L V X) (g : Op L V Y) : Prop :=
  (f.frees = false ∨ g.allocates = false) ∧ (g.frees = false ∨ f.allocates = false)

/-- The address escapes, but its cell has already been freed. -/
noncomputable def temporary (v : V) : Beh (Heap L V) L :=
  seq (alloc v) fun l => seq (free l) fun _ => ret l

end Silmaril.SSA.AssertionPowerset.Heap
