module

public import Silmaril.SSA.MLIRSSA.CF.Validation.Defs
import Silmaril.SSA.MLIR.CF.SwitchAssert.Thms
import Silmaril.SSA.MLIR.CF.SwitchAssert.Denotation.Thms

public section

namespace Silmaril.Proofs.MLIRSSA.CF.Validation

open Silmaril.MLIRSSA.CF.Validation
open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature Eval)
open MLIR.CF (Cfg)

theorem below_iff (test : Nat → Bool) (n : Nat) :
    allBelow test n = true ↔ ∀ k < n, test k = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, ht⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact ht k hk
      · exact h
    · exact fun h => ⟨h n (by omega), fun k hk => h k (by omega)⟩

theorem inputs_iff (I : List Width) (test : Env I → Bool) :
    allInputs I test = true ↔ ∀ x, test x = true := by
  induction I with
  | nil => exact ⟨fun h x => by cases x; exact h, fun h => h .nil⟩
  | cons w I ih =>
    simp only [allInputs, below_iff, ih]
    constructor
    · intro h x
      cases x with | cons v vs =>
        simpa [BitVec.ofNat_toNat] using h v.toNat v.isLt vs
    · exact fun h _ _ vs => h (.cons _ vs)

variable {O P : OpSignature} {L K : List Width → Type} {I R : List Width}

theorem equal_iff (x y : Env R) : equal x y = true ↔ x = y := by
  induction x with
  | nil => cases y; simp [equal]
  | cons _ _ ih =>
    cases y
    simp only [equal, Bool.and_eq_true, decide_eq_true_eq, ih, Env.cons.injEq]

variable (g : Cfg O L I R) (ev : Eval O) (h : Cfg P K I R) (ew : Eval P) (n m : Nat)

theorem check_iff :
    check g ev h ew n m = true ↔ ∀ x, ∃ y, g.run ev n x = some y ∧ h.run ew m x = some y := by
  unfold check
  rw [inputs_iff]
  apply forall_congr'
  intro x
  cases g.run ev n x <;> cases h.run ew m x <;> simp [equal_iff]
  exact eq_comm

private theorem unique {x : Env I} {a b : Env R} {i j : Nat}
    (ha : g.run ev i x = some a) (hb : g.run ev j x = some b) : a = b := by
  open MLIR.CF.SwitchAssert in
  have lift {z : Env R} {k : Nat} (hz : g.run ev k x = some z) :
      Outcome.returned z ∈ (Cfg.embed g).denotePart ev x :=
    (Cfg.mem_denotePart_iff _ _ _ _).2 ⟨k, by rw [Cfg.embed_run, hz]; rfl⟩
  exact MLIR.CF.SwitchAssert.Outcome.returned.inj (Part.mem_unique (lift ha) (lift hb))

theorem sound (cert : check g ev h ew n m = true) (x : Env I) (y : Env R) :
    (∃ k, g.run ev k x = some y) ↔ (∃ k, h.run ew k x = some y) := by
  obtain ⟨v, hg, hh⟩ := (check_iff g ev h ew n m).1 cert x
  constructor
  · rintro ⟨_, hy⟩
    exact ⟨m, (unique g ev hg hy) ▸ hh⟩
  · rintro ⟨_, hy⟩
    exact ⟨n, (unique h ew hh hy) ▸ hg⟩

end Silmaril.Proofs.MLIRSSA.CF.Validation
