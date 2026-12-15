module

public import Silmaril.Wasm.Wax.Full.Render.Guarded
import all Silmaril.Wasm.Wax.Full.Render.Guarded

namespace Silmaril.Proofs.Wasm.Wax.Full.Render.Guarded

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Render.Guarded

/-- Forward composition, used only for the proof of the body equations. -/
private noncomputable def bodySpec (ns : List String) (depth : Nat → Nat) : List (Instr Loc) → Option Text
  | [] => some ⟨[], 0, 0⟩
  | i :: is => do
    let first ← match _e : frame? i with
      | none => atom? ns depth i
      | some (name, bs) => (bodySpec (name.toList ++ ns) (shift depth name) bs).map (enclose ns.length name)
    return first.then_ (← bodySpec ns depth is)
termination_by is => sizeOf is
decreasing_by
  · simp_wf; omega
  · have := smaller _e; simp_wf; omega

private theorem push_then (a b c : Text) :
    push (push a b) c = push a (b.then_ c) := by
  simp [push, Text.then_, Nat.add_assoc, Nat.max_assoc]

private theorem collect_eq (ns : List String) (ds : Nat → Nat) (bs : List (Instr Loc)) (acc : Text) :
    collect? ns ds acc bs = (bodySpec ns ds bs).map (push acc) := by
  induction ns, ds, bs using bodySpec.induct generalizing acc
  · simp [collect?, bodySpec, push]
  · rename_i ns ds i is e ih
    rw [collect?, bodySpec, e]
    simp only [ih]
    cases atom? ns ds i <;> cases bodySpec ns ds is <;> simp [push_then]
  · rename_i ns ds i is name bs e rest inner
    rw [collect?, bodySpec, e]
    simp only [inner, rest]
    cases bodySpec (name.toList ++ ns) (shift ds name) bs <;>
      cases bodySpec ns ds is <;> simp [push, Text.then_, enclose, Nat.add_assoc, Nat.max_assoc]

private theorem body_eq_spec (ns : List String) (ds : Nat → Nat) (bs : List (Instr Loc)) :
    body? ns ds bs = bodySpec ns ds bs := by
  unfold body?
  rw [collect_eq]
  cases bodySpec ns ds bs <;> simp [push]

public theorem buildRoot_eq (name : Option String) (bs : List (Instr Loc)) (rest : List String) :
    buildRoot? name bs rest = (body? name.toList (fun i => 2 + 3 * i) bs).map
      (fun b => { b with words := (enclose 0 name b).words ++ rest }) := by
  unfold buildRoot?
  simp only [collect_eq, ← body_eq_spec]
  cases body? name.toList (fun i => 2 + 3 * i) bs <;>
    simp [push, enclose]

end Silmaril.Proofs.Wasm.Wax.Full.Render.Guarded
