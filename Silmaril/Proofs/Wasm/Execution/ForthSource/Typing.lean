module

public import Silmaril.Wasm.Execution.ForthSource.Spec

/-! # Retaining dictionary calls in the shared finite stack typing -/

namespace Silmaril.Wasm.Execution.ForthSource.Proofs

open Silmaril.Calculi.Forth

private abbrev shape (n : Nat) := List.replicate n ()

private theorem profile {op : Op} {p : Concrete.Prim} {i j : Nat}
    (hp : op.source = .prim p) (hd : op.next i = some j) :
    stackSpec.prim p ⟨shape i, shape j⟩ := by
  intro xs h
  simp only [shape, List.length_replicate] at h ⊢
  subst i
  refine ⟨((Variants.Signed.apply p xs).toOption).getD [], ?_⟩
  rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> cases op <;> cases hp <;> cases hd <;>
    exact ⟨rfl, fun _ => rfl⟩

private theorem typed_op (src : Source) (op : Op) {i j : Nat}
    (hd : op.next i = some j) :
    Nonempty (Typed.Finite stackSpec src.dict [op.source] (shape i) (shape j)) := by
  cases hw : op.source with
  | prim p =>
    exact ⟨.prim ⟨⟨_, _⟩, profile hw hd, [], (List.append_nil _).symm, (List.append_nil _).symm⟩⟩
  | lit v =>
    cases op <;> cases hw
    cases hd
    exact ⟨.lit _⟩
  | call | branch => cases op <;> cases hw

/-- Each pending continuation is typed starting at the preceding body's output. -/
private inductive Chain (src : Source) : List Body → Typed.Shape Unit → Prop where
  | done : Chain src [] [()]
  | more {ws ks i j} : Typed.Finite stackSpec src.dict ws i j → Chain src ks j →
      Chain src (ws :: ks) i

private theorem typed_chain {src : Source} {ws : Body} {ks : List Body} {p : Program}
    (e : Expands src ws ks p) {i : Nat} (ok : check p.ops i = .ok ()) :
    Chain src (ws :: ks) (shape i) := by
  induction e generalizing i with
  | halt =>
    have : i = 1 := by simp [check] at ok; grind
    subst i
    exact .more .skip .done
  | ret e ih => exact .more .skip (ih ok)
  | call hd e ih =>
    cases ih ok with
    | more body callers =>
      cases callers with
      | more ws ks => exact .more (.seq (.call hd body) ws) ks
  | @emit op ws ks p _ ih =>
    simp only [Program.emit, check] at ok
    split at ok
    · cases ok
    cases hd : op.next i with
    | none => simp [hd] at ok
    | some j =>
      obtain ⟨first⟩ := typed_op src op hd
      cases ih (i := j) (by simpa [hd] using ok) with
      | more ws ks => exact .more (.seq first ws) ks

public theorem finite {parsed : Concrete.Program} {p : Program} (h : Certificate parsed p) :
    let src := Variants.Signed.compile 32 parsed
    Nonempty (Typed.Finite stackSpec src.dict src.main [()] [()]) := by
  cases typed_chain h.expansion h.shape with
  | more main rest => cases rest; exact ⟨main⟩

end Silmaril.Wasm.Execution.ForthSource.Proofs
