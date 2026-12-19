module

public import Silmaril.SSA.SchedulerRecords.Exchange.Cells.Defs
public import Silmaril.SSA.SchedulerRecords.Exchange.Thms
public import Silmaril.SSA.BasePreservation.Escape.Defs
import Silmaril.Proofs.SSA.SchedulerRecords.Matching
import Silmaril.Proofs.SSA.SchedulerRecords.Types
import Silmaril.SSA.TypedCompleteness.Existing.Thms
import Silmaril.SSA.RuleCorrespondence.Heap

/-! Independent examples for Neel Krishnaswami's *ssa-v2* base equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Exchange.Cells.Proofs
open Ref SSA.Std ReturningRecords.Scheduler Nom SepAlg
open Silmaril.SSA.AssertionCompleteness (realize)
open TypedCompleteness.Existing BasePreservation.Escape RuleCorrespondence
local notation "I" => model ℕ
local notation "H" => Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)
variable {m n : ℕ} {γ : (model ℕ).env [Loc, Loc]} {w : Heap ℕ}

theorem sample (m n : ℕ) : heap m n ∈ (cells m n).sat (((), 9), 6) := by
  refine ⟨Heap.single 6 (.num m), Heap.single 9 (.num n), ?_, ?_, ?_, rfl⟩
  · dsimp only [pt, num]
    simp only [Model.val]
    rfl
  · dsimp only [pt, num]
    simp only [Model.val]
    rfl
  · change Disjoint {6} ({9} : Finset ℕ)
    exact Finset.disjoint_singleton.mpr (by decide)

theorem finite (read : Bool) : existing (tail read) := by
  cases read <;> dsimp [existing, tail, mixed, Silmaril.SSA.AssertionCompleteness.fragment] <;> simp

private def value (m n : ℕ) (read : Bool) : Reply → Reply → ℕ
  | .inl _, .inl _ => 2
  | .inr _, .inr _ => 3
  | .inl _, .inr _ => if read then m else 0
  | .inr _, .inl _ => if read then n else 1

private theorem get {x : ℕ} (hx : w.val x = some (Val.num n)) :
    (model ℕ).M.Exits ((model ℕ).act .read x) w ∅ (Val.num n) w := by
  have h : (mach ℕ).step ⟨.read, x⟩ w = some {Res.mk ∅ (Val.num n, w)} := by
    rw [SSA.Std.step_read, hx]
    rfl
  exact Machine.exits_op_iff.mpr ⟨_, h, Set.mem_singleton _, Finset.empty_subset _,
    Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩

private theorem run (read : Bool) (a b : Reply) (hw : w ∈ (cells m n).sat γ) :
    (model ℕ).M.Exits ((realize I (tail read)).den ((γ, a), b)) w ∅ (Val.num (value m n read a b)) w := by
  obtain ⟨_, _, h, k, j⟩ := hw
  dsimp only [pt, num] at h k
  simp only [Model.val, Set.mem_ofPred_eq] at h k
  subst_vars
  have first := Heap.join_val j (single_val_self _ _)
  have second := Heap.join_val (join_comm j) (single_val_self _ _)
  cases read <;> cases a <;> cases b <;>
    dsimp [tail, mixed, num, value, realize, RTm.den] <;>
    simp only [Model.val, Model.var, Tree.bind_ret] <;>
    first
    | exact .ret _ _
    | apply get first
    | apply get second

private theorem typed (m n : ℕ) (read : Bool) :
    TypReg exits.wk.wk.wk (realize I (tail read)) (cells m n).wk.wk := by
  have h : Proven (.reg .tot (exits.wk.wk.wk.set .one) (realize I (tail read)) (cells m n).wk.wk Fx.detNb) :=
    total_of_returns (finite read) (fun ⟨⟨_, a⟩, b⟩ _ hw => ⟨_, _, run read a b hw, trivial⟩)
  exact (SchedulerRecords.Proofs.sound h).typ

private noncomputable def outcome (n : ℕ) (w : Heap ℕ) : Res ℕ ((model ℕ).lab Exit × Heap ℕ) :=
  Res.mk ∅ (Val.num n, w)

private theorem decode (h : outcome m w = outcome n w) : m = n :=
  Val.num.inj (Prod.mk.inj (Res.eq_of_mk_eq_mk_empty h).1).1

private theorem exact_run (read : Bool) (a b : Reply) (hw : w ∈ (cells m n).sat γ) :
    (model ℕ).M.OutIs ((realize I (tail read)).den ((γ, a), b)) w {outcome (value m n read a b) w} := by
  obtain ⟨o, _, one⟩ := Exchange.Proofs.single (finite read) (typed m n read) (γ := ((γ, a), b)) hw
  have ex := run read a b hw
  have eq : outcome (value m n read a b) w = o := (one.2.2 _).mp ⟨_, _, _, ex, rfl⟩
  rw [eq]
  exact one

private theorem corresponding (hw : w ∈ (cells m n).sat γ) (a b c d : Reply) :
    (model ℕ).M.out ((realize I (tail true)).den ((γ, a), b)) w =
      (model ℕ).M.out ((realize I (tail false)).den ((γ, c), d)) w ↔
    value m n true a b = value m n false c d := by
  have x := exact_run true a b hw
  have y := exact_run false c d hw
  constructor
  · intro h
    have z := y.of_out_eq h
    exact decode ((z.2.2 _).mp ((x.2.2 _).mpr rfl))
  · intro h
    rw [h] at x
    exact x.out_eq y

theorem counts : Counts ((cells 0 1).or (cells 1 0)) (tail true) (tail false) := by
  intro γ w hw a b c d o x y
  have eq {m n : ℕ} (h : w ∈ (cells m n).sat γ) : value m n true a b = value m n false c d :=
    decode (Eq.trans ((exact_run true a b h).2.2 o |>.mp x).symm ((exact_run false c d h).2.2 o |>.mp y))
  rcases hw with h | h <;> have e := eq h <;> cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩ | cases e

theorem side (flip : Bool) (φ : Fx) :
    H (.eqLab exits (term true) (term false) (record (if flip then 1 else 0) (if flip then 0 else 1) φ)) := by
  apply Der.congLam
  refine glue (finite true) (finite false) (typed _ _ true) (typed _ _ false) ?_
  intro γ w hw
  cases flip
  · left
    intro a b
    apply (corresponding hw a b a b).mpr
    cases a <;> cases b <;> rfl
  · right
    intro a b
    rw [Exchange.Proofs.exchanged]
    apply (corresponding hw a b b a).mpr
    cases a <;> cases b <;> rfl

theorem neither :
    ¬ Aligned (tail true) (tail false) (((), 9), 6) (heap 1 0) ∧
    ¬ Aligned (tail true) ((tail false).ren Ren.swap) (((), 9), 6) (heap 0 1) := by
  let f : Reply := .inl ()
  let t : Reply := .inr ()
  constructor
  · intro h
    exact Nat.one_ne_zero ((corresponding (sample 1 0) f t f t).mp (h f t))
  · intro h
    have e := h f t
    rw [Exchange.Proofs.exchanged] at e
    exact Nat.zero_ne_one ((corresponding (sample 0 1) f t t f).mp e)

theorem total (m n : ℕ) (read : Bool) : Proven (.lab .tot exits (term read) (record m n .none)) :=
  Der.lam (Exchange.Proofs.total (finite read) (typed m n read))

theorem reject (φ : Fx) : ¬ H (.eqLab exits (term true) (term false) (record 0 0 φ)) := by
  intro h
  have hw := sample 0 0
  let γ : (model ℕ).env [Loc, Loc] := (((), 9), 6)
  let w := heap 0 0
  let o := outcome 1 w
  have e := base_sound h
  have safe := (e.1.typ ((), 9) 6 w hw _ w (join_emp w)).1
  have same := ((Machine.out_eq_iff.mp (e.2.2 ((), 9) 6 w hw _ w (join_emp w))).2 safe).1 o
  have z : (model ℕ).M.ExitsTo ((queries (tail false)).den γ) w o :=
    (results _ _ _ _).mpr ⟨.inr (), .inl (), _, _, _, run false (.inr ()) (.inl ()) hw, rfl⟩
  obtain ⟨a, b, hx⟩ := (results (tail true) γ w o).mp (same.mpr z)
  have impossible := decode (((exact_run true a b hw).2.2 o).mp hx)
  cases a <;> cases b <;> cases impossible

end SSA.SchedulerRecords.Exchange.Cells.Proofs
