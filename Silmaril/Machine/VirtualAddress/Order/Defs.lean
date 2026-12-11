module

public import Silmaril.Machine.VirtualAddress.Thms
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Sum.Order

/-! # Finite unsigned chains of virtual addresses -/

@[expose] public section

namespace Silmaril.Machine.VirtualAddress.Address

variable {w v : Width} {p q : Part} {e d : Endpoints}

/-- The disjoint halves, with the low tag on the left. -/
def halvesEquiv (w : Width) (e : Endpoints) : Address w .both e ≃ Halves w e where
  toFun := split
  invFun := join
  left_inv := join_split
  right_inv := split_join

instance : LinearOrder (Address w p e) where
  le := (· ≤ ·)
  lt := (· < ·)
  __ := LinearOrder.lift' (fun x => x.raw.toNat) (fun _ _ h => ext (UInt64.toNat_inj.mp h))

noncomputable instance : Fintype (Address w p e) :=
  Fintype.ofInjective (fun x => x.raw.toFin)
    (fun _ _ h => ext (UInt64.toNat_inj.mp (congrArg Fin.val h)))

/-- Inclusion of any subchain that preserves the word. -/
def embedding (f : Address w p e → Address v q d) (hf : ∀ x, (f x).raw = x.raw) :
    Address w p e ↪o Address v q d :=
  OrderEmbedding.ofMapLEIff f (by
    intro x y
    change (f x).raw ≤ (f y).raw ↔ x.raw ≤ y.raw
    rw [hf, hf])

def widenEmbedding (h : w.halfSize ≤ v.halfSize) : Address w p e ↪o Address v p e :=
  embedding (widen h) (raw_widen h)

def interiorEmbedding : Address w p .interior ↪o Address w p .full :=
  embedding toFull raw_toFull

/-- The first and last words depend on both the half and the endpoint policy. -/
def firstWord (w : Width) (p : Part) (e : Endpoints) : UInt64 :=
  match p with
  | .high => UInt64.ofNat (2 ^ 64 - w.halfSize)
  | _ => if e = .full then 0 else 1

def lastWord (w : Width) (p : Part) (e : Endpoints) : UInt64 :=
  match p with
  | .low => UInt64.ofNat (w.halfSize - 1)
  | _ => if e = .full then -1 else -2

def first (w : Width) (p : Part) (e : Endpoints) : Address w p e :=
  ⟨firstWord w p e, by cases w <;> cases p <;> cases e <;> decide +kernel,
    by cases w <;> cases p <;> cases e <;> decide +kernel⟩

def last (w : Width) (p : Part) (e : Endpoints) : Address w p e :=
  ⟨lastWord w p e, by cases w <;> cases p <;> cases e <;> decide +kernel,
    by cases w <;> cases p <;> cases e <;> decide +kernel⟩

end Silmaril.Machine.VirtualAddress.Address
