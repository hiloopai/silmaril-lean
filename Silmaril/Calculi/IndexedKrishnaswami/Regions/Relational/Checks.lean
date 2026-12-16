module

import Silmaril.Calculi.IndexedKrishnaswami.Regions.Relational.Thms

/-! # Native SSA clients of the relational comparison -/

namespace SSA.Indexed.MLIR.Regions.Relational.Checks

open CategoryTheory
open Silmaril.MLIR.Institution (Assignment Model)
open Silmaril.SSA.CalculusInstitution.Freyd (program)
open Boundary (dialect law invoke identity toggle)

-- Equal in this model, although the two blocks differ as trees.
private def twice := law (invoke (invoke identity))

example :
    program.eval world (interp (standard toggle)) (j := (ports twice.context, ports twice.results))
      (MLIR.graph mixed (lower twice.lhs)).expand =
    program.eval world (interp (standard toggle)) (j := (ports twice.context, ports twice.results))
      (MLIR.graph allIndexed (lower twice.rhs)).expand :=
  (graph_agree mixed allIndexed toggle twice).mpr Boundary.toggle_twice

example : Provable.graph (MLIR.graph mixed (lower twice.lhs)) ≠
    Provable.graph (MLIR.graph allIndexed (lower twice.rhs)) := by
  intro h
  have hf := congrFun ((graph_eq_iff mixed twice.lhs allIndexed twice.rhs).mp h) (0 : Fin 1)
  cases hf

noncomputable example :
    (Form.ordinary .mixed).institution ≅ (Presentation.binary .lambdaSSA).institution :=
  Form.toNative _ _

noncomputable example :
    (Form.label .unaryBinary).observableInstitution ≅ Observable.nativeInstitution (.spelling .indexed) :=
  Form.observableNative _ _

noncomputable example :
    (Form.ordinary .indexed).observableInstitution ≅
      Observable.nativeInstitution (.extrinsic .lambdaSSA .unaryBinary) :=
  Form.observableNative _ _

-- Every ambient import is admissible, including ones that identify symbols.
example {T : Vocabulary} (f : dialect ⟶ T) (M : Model T) (h : M.reduct f = toggle) :
    (Linked.semantics.room _).Sat (Linked.model M) ⟨_, nativeSignatures.map f, Linked.compile twice⟩ := by
  rw [Linked.satisfaction, Silmaril.MLIR.Institution.satisfaction, h]
  exact Boundary.toggle_twice

-- Repeated, dropped and reordered fields. Includes empty outputs and arbitrarily many results.
example {S : Vocabulary} (b : Form) (M : Model S) {n m : Nat}
    (Γ : Fin n → S.Ty) (ρ : Fin m → Fin n) (x : Assignment M.carrier Γ) :
    b.Returns M (b.blocks (Γ := Γ) (Δ := Γ ∘ ρ) (fun i => .var (ρ i))) x (fun i => x (ρ i)) :=
  (b.returns_blocks M _ _ _).mpr rfl

namespace Constants

-- An operation with no operands invokes a zero-parameter region that yields
-- two different constants. The outer input packet is also empty.
private abbrev zero : Fin 0 → Unit := Fin.elim0
private abbrev pair : Fin 2 → Unit := fun _ => ()
private abbrev constProfile : Silmaril.MLIR.Institution.Profile
    (⟨0, 1, ⟨0, Fin.elim0⟩⟩ : Silmaril.MLIR.Institution.OpArity true) Unit :=
  ⟨zero, fun _ => (), fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
private abbrev callProfile : Silmaril.MLIR.Institution.Profile
    (⟨0, 2, ⟨1, fun _ => ⟨0, 2⟩⟩⟩ : Silmaril.MLIR.Institution.OpArity true) Unit :=
  ⟨zero, pair, fun _ => zero, fun _ => pair⟩

private inductive Op : {a : Silmaril.MLIR.Institution.OpArity true} →
    Silmaril.MLIR.Institution.Profile a Unit → Type
  | lit (n : Nat) : Op constProfile
  | call : Op callProfile

private def S : Vocabulary := ⟨Unit, Op⟩

private def model : Model S where
  carrier _ := Nat
  op
    | .lit n, _, _ => fun _ => n
    | .call, _, bodies => bodies 0 (fun i => Fin.elim0 i)

private def body : Silmaril.MLIR.Institution.Block S zero pair :=
  fun i => .app (S := S) (Op.lit i.val) (fun k => Fin.elim0 k) (fun r => Fin.elim0 r) 0

private def call : Silmaril.MLIR.Institution.Block S zero pair :=
  fun i => .app (S := S) Op.call (fun k => Fin.elim0 k) (fun _ => body) i

example (b : Form) : b.Returns model (b.blocks call) (fun i => Fin.elim0 i) (fun i => i.val) :=
  (b.returns_blocks model call _ _).mpr rfl

end Constants
end SSA.Indexed.MLIR.Regions.Relational.Checks
