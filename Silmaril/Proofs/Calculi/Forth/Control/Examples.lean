module

public import Silmaril.Calculi.Forth.Control.Examples.Defs
public import Silmaril.Calculi.ForspControlCategory.Ports.Thms
public import Silmaril.Calculi.Forth.Control.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Thms

/-! # The native countdown and its external port bound -/

public section
namespace Silmaril.Calculi.Forth.Control.Examples.Proofs

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend InstrDeterministic)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Follow)
open ForspControlCategory (Bounded)
local notation "Eval" => Isotope.LambdaSSA.Semantics.Region.Eval

private theorem counts (env : Env Nat) (n s : Nat) :
    Follow polls env blocks 0 (.atom n) s 1 (.pair (.atom 0) (env 0)) (s + n + 1) := by
  induction n generalizing s with
  | zero =>
    have block : Eval polls (extend env (.atom 0)) (blocks 0) s 2 (.pair (.atom 0) (env 0)) (s + 1) :=
      .case_inl (va := .unit) (.op .var rfl) (.br (.pair .var .var))
    exact .step (by decide) block (.exit (by decide))
  | succ n ih =>
    have block : Eval polls (extend env (.atom (n + 1))) (blocks 0) s 0 (.atom n) (s + 1) :=
      .case_inr (va := .atom n) (.op .var rfl) (.br .var)
    rw [show s + (n + 1) + 1 = s + 1 + n + 1 by omega]
    exact .step (by decide) block (ih (s + 1))

theorem native (n s : Nat) :
    Eval polls (extend readInput (.atom n)) countdown s 1 (.pair (.atom 0) (.atom n)) (s + n + 1) :=
  .cfg (.br .var) (counts _ n s)

theorem deterministic : InstrDeterministic polls :=
  fun _ _ _ _ _ _ _ h k => Prod.mk.inj (Option.some.inj (h.symm.trans k))

variable {α W : Type} {input : Env α} {instr : Instr α Unit W}

private theorem external {k l m : Nat} {bs : Fin m → Region Unit} {x y s t}
    (h : Follow instr input bs k x s l y t) (arity : m = 1)
    (shape : ∀ i, bs i = blocks 0) (first : k = 0 ∨ k = 2) : l = 1 := by
  induction h using Follow.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | br | let₁ | let₂ | case_inl | case_inr | cfg => trivial
  | exit outside => omega
  | step _ block _ _ ih =>
    apply ih arity shape
    rw [shape] at block
    cases block with
    | case_inl _ h | case_inr _ h => cases h; simp

theorem bounded_countdown : Bounded input instr (fun _ : Fin 1 => countdown) 2 := by
  intro i x s k y t h
  cases h with
  | cfg start tail =>
    cases start
    rw [external tail rfl (fun _ => rfl) (.inl rfl)]
    decide

theorem bounded_finish : Bounded input instr finish 1 := by
  intro i x s k y t h
  unfold finish at h
  split at h <;> cases h <;> decide

theorem countdown_exact {rel : Spec Nat Unit Nat} (h : Exact rel readInput polls)
    (n s : Nat) (xs : List (Cell Nat)) (out : Store Nat Nat) :
    Effects.Exec rules rel (.start (entry countdown) (.val (.atom n) :: xs) s) (.ok out) ↔
      out = ⟨.jump 1 (.pair (.atom 0) (.atom n)) :: xs, s + n + 1⟩ := by
  rw [entry_iff h]
  constructor
  · rintro ⟨k, y, t, ev, eq⟩
    obtain ⟨rfl, rfl, rfl⟩ := ev.deterministic deterministic (native n s)
    exact eq
  · exact fun eq => ⟨_, _, _, native n s, eq⟩

end Silmaril.Calculi.Forth.Control.Examples.Proofs
