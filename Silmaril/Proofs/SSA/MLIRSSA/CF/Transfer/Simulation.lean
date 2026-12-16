module

public import Silmaril.SSA.MLIRSSA.CF.Transfer.Defs

public section

namespace Silmaril.Proofs.MLIRSSA.CF.Transfer

open Silmaril.MLIRSSA.CF Silmaril.MLIRSSA.CF.Transfer
open MLIR.Arith (Env Width)
open MLIR.CF (Frame)
open MLIR.Pure (OpSignature Eval)

universe u v

variable {D : List (List Width)} {I R Γ : List Width} {O P : OpSignature}

private theorem allLabels_iff (D : List (List Width)) (test : ∀ {A}, Label D A → Bool) :
    allLabels D test = true ↔ ∀ {A} (l : Label D A), test l = true := by
  induction D with
  | nil => exact ⟨(fun _ _ l => nomatch l), fun _ => rfl⟩
  | cons A D ih =>
    rw [allLabels, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hh, ht⟩ _ (_ | l)
      · exact hh
      · exact ht l
    · exact fun h => ⟨h .head, fun l => h (.tail l)⟩

theorem check_iff {V : Type v} [DecidableEq V] (a b : Table D I V) :
    check a b = true ↔ a = b := by
  simp only [check, Bool.and_eq_true, allLabels_iff, Validation.inputs_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨he, hn⟩
    exact congrArg₂ Table.mk (funext he) (funext fun _ => funext fun l => funext (hn l))
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ _ => rfl⟩

variable {B : List Width → List Width → Type u}

theorem ordered_basic (g : MLIR.CF.Ordered.Cfg B (Label D) I R) (ev : ∀ {A K}, B A K → Env A → Id (Env K))
    (h : MLIR.CF.Cfg O (Label D) I R) (ew : Eval O) (cert : ordered g ev = basic h ew)
    (n : Nat) (x : Env I) : g.run ev n x = h.run ew n x := by
  open MLIR.CF.Ordered in
  apply Eq.trans _ (runBlock_id h ew x n h.entry x)
  exact runBlock_eq (B := fun A => Block B (Label D) A R) (C := fun A => MLIR.CF.Block O (Label D) A R)
    (M := Id) g.block h.block (Block.eval ev) (execute ew) x
    (fun fr => congrArg (fun t => t.next fr.label (fr.args.append x)) cert)
    n g.entry h.entry x x (congrArg (fun t => t.entry x) cert)

open MLIR.CF.SwitchAssert (Cfg Block Outcome)

theorem switch_runBlock (g : Cfg O (Label D) I R) (ev : Eval O)
    (h : Cfg P (Label D) I R) (ew : Eval P) (cert : switches g ev = switches h ew)
    (n : Nat) (x : Env I) (a : Block O (Label D) R Γ) (b : Block P (Label D) R Γ) (y : Env Γ)
    (hab : a.eval ev y = b.eval ew y) : g.runBlock ev x n a y = h.runBlock ew x n b y := by
  induction n generalizing Γ with
  | zero => rfl
  | succ k ih =>
    rw [Cfg.runBlock, Cfg.runBlock, hab]
    cases b.eval ew y with
    | none => rfl
    | some transfer =>
      cases transfer with
      | inr _ => rfl
      | inl fr =>
        exact ih _ _ _ (congrArg (fun t => t.next fr.label (fr.args.append x)) cert)

end Silmaril.Proofs.MLIRSSA.CF.Transfer
