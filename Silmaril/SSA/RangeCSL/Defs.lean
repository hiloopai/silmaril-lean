module

public import Silmaril.SSA.Krishnaswami.Thread.Tok.Thms
public import Silmaril.SSA.Krishnaswami.Run.Frame.Thms

/-! # Fractional byte ranges in Neel Krishnaswami's separation algebra

Resolved addresses and payloads carry no nominal names. See [README](README.md).
-/

@[expose] public section

namespace Silmaril.SSA.RangeCSL

open _root_.SSA SepAlg

/-- Positive read permission. A writer needs the entire share. -/
abbrev Share := {q : ℚ // 0 < q ∧ q ≤ 1}

def whole : Share := ⟨1, one_pos, le_refl 1⟩

/-- Use the agreement and share addition of the source cell algebra.
Byte assertions never set the held flag. -/
def byte {V : Type} (q : Share) (v : V) : LCell V :=
  ⟨q.val, false, v, q.property.1, q.property.2⟩

/-- A resource may describe part of a total machine memory. -/
@[ext] structure Heap (V : Type) where
  get : Nat → Option (LCell V)

variable {V : Type}

instance : SepAlg (Heap V) where
  Join a b w := ∀ x, OJoin (a.get x) (b.get x) (w.get x)
  emp := ⟨fun _ => none⟩
  join_comm h x := OJoin.comm (h x)
  join_assoc h k := by
    choose f hf hg using fun x => OJoin.assoc (h x) (k x)
    exact ⟨⟨f⟩, hf, hg⟩
  join_emp h x := OJoin.none_right (h.get x)
  join_func h k := Heap.ext (funext fun x => OJoin.func (h x) (k x))
  join_cancel h k := Heap.ext (funext fun x => OJoin.cancel (h x) (k x))

instance {A : Type} : NomSepAlg A (Heap V) where
  toNominal := Nom.Nominal.discrete A (Heap V)
  toSepAlg := inferInstance
  join_smul _ _ _ _ h := h

/-- Half-open interval. Address addition never wraps. -/
abbrev In (d n x : Nat) := d ≤ x ∧ x < d + n

/-- Exact interval, indexed by absolute address so subslices reuse the same view. -/
def slice (q : Share) (d n : Nat) (v : Nat → V) : Heap V :=
  ⟨fun x => if In d n x then some (byte q (v x)) else none⟩

def owns (q : Share) (d n : Nat) (v : Nat → V) : Set (Heap V) :=
  {slice q d n v}

/-- Reference expansion into a separating conjunction of singleton bytes. -/
def points (q : Share) (d : Nat) (v : Nat → V) : Nat → Set (Heap V)
  | 0 => {emp}
  | n + 1 => star (points q d v n) (owns q (d + n) 1 v)

/-- Ambient ownership permits additional cells and nonuniform shares. -/
def Reads (h : Heap V) (d n : Nat) : Prop :=
  ∀ x, In d n x → ∃ a, h.get x = some a

def Writes (h : Heap V) (d n : Nat) : Prop :=
  ∀ x, In d n x → ∃ v, h.get x = some (byte whole v)

/-- Agreement with a machine view only constrains owned cells. -/
def Agrees (h : Heap V) (v : Nat → V) : Prop :=
  ∀ x a, h.get x = some a → a.fml = v x

/-- Replace the destination of a validated write. -/
def patch (h : Heap V) (d n : Nat) (v : Nat → V) : Heap V :=
  ⟨fun x => if In d n x then some (byte whole (v x)) else h.get x⟩

end Silmaril.SSA.RangeCSL
