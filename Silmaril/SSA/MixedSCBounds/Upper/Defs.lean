module

public import Silmaril.SSA.MixedSCBounds.History.Thms

/-! The independent view-free SC♭ machine of Neel Krishnaswami's
*ssa-v2*, cas.md §2.1. Only failed CAS may use older values. -/

noncomputable section
@[expose] public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

def access {R : Type} [Nominal 𝔸 R] (l : 𝔸) (m : Logs 𝔸) (f : Trail 𝔸 → Set (R × Logs 𝔸)) :
    Option (Set (Res 𝔸 (R × Logs 𝔸))) :=
  (m.val l).map fun c => Res.mk ∅ '' f c.val

def allocate (v : Val 𝔸) (m : Logs 𝔸) : Set (Res 𝔸 (𝔸 × Logs 𝔸)) :=
  {o | ∃ l, l ∉ supp (𝔸 := 𝔸) m ∧ l ∉ supp (𝔸 := 𝔸) v ∧ o = Res.mk {l} (l, m.insert l ⟨Trail.one v⟩)}

def compareLog (l : 𝔸) (w u : Val 𝔸) (m : Logs 𝔸) (r : Trail 𝔸) :
    Set ((Val 𝔸 ⊕ PUnit.{1}) × Logs 𝔸) :=
  {p | (∃ v ∈ r.values, v ≠ w ∧ p = (.inl v, m)) ∨
    (r.last = w ∧ p = (.inr .unit, m.insert l ⟨r.push u⟩))}

def flatStep : (k : Std.SEOpD16 ⊕ Atomic.Op) → Ref.TyDen (Std.base 𝔸) (Atomic.sig.esrc k) → Logs 𝔸 →
    Option (Set (Res 𝔸 (Ref.TyDen (Std.base 𝔸) (Atomic.sig.etrg k) × Logs 𝔸)))
  | .inl .read, l, m => access l m fun r => {(r.last, m)}
  | .inl .write, (l, v), m => access l m fun _ => {(.unit, m.insert l ⟨Trail.one v⟩)}
  | .inl .alloc, v, m => some (allocate v m)
  | .inl .free, l, m => access l m fun _ => {(.unit, m.erase l)}
  | .inl .flip, _, m => some {o | ∃ b, o = Res.mk ∅ (b, m)}
  | .inr .allocAt, v, m => some (allocate v m)
  | .inr .cas, (l, w, u), m => access l m (compareLog l w u m)
  | .inr .xchg, (l, u), m => access l m fun r => {(r.last, m.insert l ⟨r.push u⟩)}
  | .inr .unshare, l, m => access l m fun r => {(r.last, m.insert l ⟨Trail.one r.last⟩)}

variable (𝔸) in
def flat : Machine 𝔸 (Atomic.asig 𝔸) (Logs 𝔸) where
  step a := flatStep a.kind a.arg

end Silmaril.SSA.MixedSCBounds
