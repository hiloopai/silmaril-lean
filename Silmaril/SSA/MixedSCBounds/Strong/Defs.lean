module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Chain.Thms

/-! The lower comparison in Neel Krishnaswami's *ssa-v2*,
notes/concurrent/ra/cas.md §2.1. Use the standard heap machine
unchanged for its own operations and for atomic allocation. -/

noncomputable section
@[expose] public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A fault or a single result, with no private names. -/
def emit {Y : Type} [Nominal 𝔸 Y] (x : Option Y) : Option (Set (Res 𝔸 Y)) :=
  x.map (fun y => {Res.mk ∅ y})

def compareSwap (l : 𝔸) (w u : Val 𝔸) (h : Heap 𝔸) :
    Option ((Val 𝔸 ⊕ PUnit.{1}) × Heap 𝔸) :=
  (h.val l).map fun b => if b = w then (.inr .unit, h.set l u) else (.inl b, h)

def exchange (l : 𝔸) (u : Val 𝔸) (h : Heap 𝔸) : Option (Val 𝔸 × Heap 𝔸) :=
  (h.val l).map fun b => (b, h.set l u)

def strongStep : (k : Std.SEOpD16 ⊕ Atomic.Op) → Ref.TyDen (Std.base 𝔸) (Atomic.sig.esrc k) → Heap 𝔸 →
    Option (Set (Res 𝔸 (Ref.TyDen (Std.base 𝔸) (Atomic.sig.etrg k) × Heap 𝔸)))
  | .inl k, a, h => Std.stepD16 k a h
  | .inr .allocAt, a, h => Std.stepD16 .alloc a h
  | .inr .cas, (l, w, u), h => emit (compareSwap l w u h)
  | .inr .xchg, (l, u), h => emit (exchange l u h)
  | .inr .unshare, l, h => Std.stepD16 (𝔸 := 𝔸) .read l h

variable (𝔸) in
/-- Strong CAS compares only with the current heap value. -/
def strong : Machine 𝔸 (Atomic.asig 𝔸) (Heap 𝔸) where
  step a := strongStep a.kind a.arg

end Silmaril.SSA.MixedSCBounds
