module

public import Silmaril.Wasm.Wax.Full.Render.Guarded
import all Silmaril.Proofs.Wasm.Wax.Full.Render.Guarded

public section

namespace Silmaril.Wasm.Wax.Full.Render.Guarded

open Silmaril.Proofs.Wasm.Wax.Full.Render.Guarded (bodySpec body_eq_spec)

theorem body_nil (ns : List String) (ds : Nat → Nat) :
    body? ns ds [] = some ⟨[], 0, 0⟩ := by
  rw [body_eq_spec, bodySpec]

/-- One forward step, independent of the collector's accumulator. -/
theorem body_cons (ns : List String) (ds : Nat → Nat) (i : Instr Loc) (is : List (Instr Loc)) :
    body? ns ds (i :: is) = (do
      let first ← match frame? i with
        | none => atom? ns ds i
        | some (name, bs) => (body? (name.toList ++ ns) (shift ds name) bs).map (enclose ns.length name)
      return first.then_ (← body? ns ds is)) := by
  rw [body_eq_spec, bodySpec]
  simp only [← body_eq_spec]
  cases frame? i <;> rfl

/-- Induct over siblings and the bodies of recognized frames. -/
theorem body?.induct (motive : List String → (Nat → Nat) → List (Instr Loc) → Prop)
    (nil : ∀ ns ds, motive ns ds [])
    (atom : ∀ ns ds i is, frame? i = none → motive ns ds is → motive ns ds (i :: is))
    (frame : ∀ ns ds i is name bs, frame? i = some (name, bs) →
      motive ns ds is → motive (name.toList ++ ns) (shift ds name) bs → motive ns ds (i :: is))
    (ns : List String) (ds : Nat → Nat) (bs : List (Instr Loc)) : motive ns ds bs :=
  bodySpec.induct motive nil atom frame ns ds bs

/-- The builder agrees with the compositional printer on every body and suffix,
including rejection, local allocations and the maximum branch depth. -/
theorem buildRoot_eq (name : Option String) (bs : List (Instr Loc)) (rest : List String) :
    buildRoot? name bs rest = (body? name.toList (fun i => 2 + 3 * i) bs).map
      (fun b => { b with words := (enclose 0 name b).words ++ rest }) :=
  Proofs.Wasm.Wax.Full.Render.Guarded.buildRoot_eq name bs rest

end Silmaril.Wasm.Wax.Full.Render.Guarded
