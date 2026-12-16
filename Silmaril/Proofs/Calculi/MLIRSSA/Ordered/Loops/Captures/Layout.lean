module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Defs

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs

open Silmaril.MLIR
open Silmaril.MLIR.Arith (Width Var)
open Silmaril.SSA.RVSDG (Port Origin)
open Silmaril.SSA.RVSDG.OrderedRuntime.Structured (newestIndex newestPort)
open Silmaril.SSA.RVSDG.NestedTheta.ExplicitRuntime.Splice (weaken olderIndex olderPort)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {g : Scope Empty} {Γ Δ : List Width}

theorem unpack_pack (x : Arith.Env Γ) : unpack M Γ (pack M x) = x := by
  induction x with
  | nil => rfl
  | cons v xs ih => exact congrArg (Arith.Env.cons v) ih

theorem pack_unpack (x : Data M (row Γ)) : pack M (unpack M Γ x) = x := by
  induction Γ with
  | nil => cases x; rfl
  | cons w Γ ih =>
    cases x with
    | cons v xs => exact congrArg (Silmaril.SSA.RVSDG.Tuple.cons v) (ih xs)

private theorem get_pack {w} (x : Arith.Env Γ) (i : Var Γ w) :
    (pack M x).get (Layout.port i) = ⟨(x.get i).toFin⟩ := by
  induction i with
  | here => cases x; rfl
  | there i ih => cases x; exact ih _

private theorem newest {b t} (e : Env M g) (y : Data M b) (p : Port b t) :
    ((e.snoc y).get (newestIndex b g)).get (newestPort p g) = y.get p := by
  induction g with
  | nil => rfl
  | cons a g ih => exact ih e.2

private theorem old {t b} (e : Env M g) (y : Data M b) (i : Fin g.length) (p : Port g[i] t) :
    ((e.snoc y).get (olderIndex b g i)).get (olderPort b g i p) = (e.get i).get p := by
  induction g with
  | nil => exact i.elim0
  | cons a g ih =>
    revert p
    refine Fin.cases (fun _ => rfl) (fun j p => ih e.2 j p) i

@[expose] def look {w : Width} (v : Origin [] g (slot w)) (e : Env M g) : ULift.{0} (Fin (2 ^ w.val)) :=
  (Silmaril.SSA.RVSDG.Wires.read (.cons v .nil) .nil e).get .head

private theorem look_older {w : Width} (v : Origin [] g (slot w)) (e : Env M g)
    (y : Data M (row Δ)) : look M (weaken (row Δ) v) (e.snoc y) = look M v e := by
  cases v with
  | arg p => cases p
  | output i p => exact old M e y i p

/-- Repeated references may alias. Every variable retains its bits. -/
@[expose] def Fits (ρ : Layout g Γ) (e : Env M g) (x : Arith.Env Γ) : Prop :=
  ∀ {w} (v : Var Γ w), look M (ρ v) e = ⟨(x.get v).toFin⟩

namespace Fits

theorem first (x : Arith.Env Γ) : Fits M (Layout.first Γ) (input M x) x :=
  fun v => get_pack M x v

theorem last (e : Env M g) (x : Arith.Env Γ) :
    Fits M (Layout.last g Γ) (e.snoc (pack M x)) x :=
  fun v => (newest M e (pack M x) (Layout.port v)).trans (get_pack M x v)

variable {M} {ρ : Layout g Γ} {e : Env M g} {x : Arith.Env Γ}

theorem older (h : Fits M ρ e x) (y : Data M (row Δ)) : Fits M (Layout.older ρ Δ) (e.snoc y) x :=
  fun v => (look_older M (ρ v) e y).trans (h v)

theorem push {w : Width} (h : Fits M ρ e x) (v : BitVec w.val) :
    Fits M (Layout.push ρ w) (e.snoc (pack M (.cons (w := w) v .nil))) (.cons v x) := by
  intro _ i
  cases i with
  | here => exact last M e (.cons (w := w) v .nil) .here
  | there j => exact h.older _ j

theorem pick (h : Fits M ρ e x) (o : Pure.Operands Γ Δ) :
    (Layout.pick ρ o).read .nil e = pack M (o.eval x) := by
  induction o with
  | nil => rfl
  | cons i is ih => exact congrArg₂ Silmaril.SSA.RVSDG.Tuple.cons (h i) ih

theorem all (h : Fits M ρ e x) : (Layout.all ρ).read .nil e = pack M x := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    exact congrArg₂ Silmaril.SSA.RVSDG.Tuple.cons (h .here) (ih (fun v => h (.there v)))

theorem select (h : Fits M ρ e x) (o : Pure.Operands Γ Δ) :
    Fits M (Layout.select ρ o) e (o.eval x) := by
  induction o with
  | nil => intro _ i; cases i
  | cons j is ih =>
    intro _ i
    cases i with
    | here => exact h j
    | there v => exact ih v

variable {y : Arith.Env Δ}

theorem append {σ : Layout g Δ} (h : Fits M ρ e x) (k : Fits M σ e y) :
    Fits M (Layout.append ρ σ) e (x.append y) := by
  induction x with
  | nil => exact k
  | cons a xs ih =>
    intro w i
    cases i with
    | here => exact h .here
    | there v => exact ih (fun j => h (.there j)) v

theorem suffix {θ : Layout g (Γ ++ Δ)} (h : Fits M θ e (x.append y)) :
    Fits M (Layout.suffix Γ θ) e y := by
  induction x with
  | nil => exact h
  | cons a xs ih => exact ih (fun j => h (.there j))

theorem front {θ : Layout g (Γ ++ Δ)} (h : Fits M θ e (x.append y)) :
    Fits M (Layout.front Γ θ) e x := by
  induction x with
  | nil => intro _ i; cases i
  | cons a xs ih =>
    intro w i
    cases i with
    | here => exact h .here
    | there v => exact ih (fun j => h (.there j)) v

end Fits
end Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs
