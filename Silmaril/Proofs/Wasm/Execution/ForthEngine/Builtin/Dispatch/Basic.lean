module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Defs
public import Silmaril.Wasm.Execution.Core.Properties

/-! Interval splits and lifting a chosen leaf through the enclosing Core labels. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Proofs

private theorem height (depth lo count : Nat) : (split depth lo count).height ≤ depth := by
  induction depth generalizing lo count with
  | zero => exact Nat.zero_le _
  | succ depth ih =>
    simp only [split]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (max_le (ih _ _) (ih _ _))

theorem plan_height (n : Nat) : (plan n).height ≤ n.log2 + 1 :=
  height _ _ _

private theorem select_split (id : BitVec 32) (depth lo count : Nat)
    (below : lo ≤ id.toNat) (nonempty : 0 < count) (enough : count ≤ 2 ^ depth)
    (fits : lo + count ≤ 2 ^ 32) :
    (split depth lo count).select id = min id.toNat (lo + count - 1) := by
  induction depth generalizing lo count with
  | zero =>
    simp only [split, Tree.select]
    omega
  | succ depth ih =>
    rw [split]
    split
    · simp only [Tree.select]
      omega
    · rw [Nat.pow_succ] at enough
      have pivot : lo + count / 2 < 2 ^ 32 := by omega
      simp only [Tree.select, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pivot]
      split
      · rw [ih lo (count / 2) below (by omega) (by omega) (by omega)]
        omega
      · rw [ih (lo + count / 2) (count - count / 2) (by omega) (by omega) (by omega) (by omega)]
        omega

theorem plan_select (id : BitVec 32) {n : Nat} (bound : n < 2 ^ 32) :
    (plan n).select id = min id.toNat n := by
  unfold plan
  rw [select_split id _ _ _ (Nat.zero_le _) (Nat.zero_lt_succ _) Nat.lt_log2_self (by omega)]
  simp

theorem plan_height_u32 {n : Nat} (bound : n < 2 ^ 32) : (plan n).height ≤ 32 := by
  apply (plan_height n).trans
  by_cases hz : n = 0
  · simp [hz]
  · exact (Nat.log2_lt hz).mpr bound

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}
  {selector fallback : Expr} {arms : List Expr} {id : BitVec 32} {r : Result}

private theorem unlabel : Step P host ⟨t, g, [.label 1 [] r.toAdmin]⟩ ⟨t, g, r.toAdmin⟩ := by
  cases r with
  | values => exact .labelVals
  | trap => exact .trapLabel
  | throw => exact .throwRefLabel

private theorem block {body : Expr}
    (run : Steps P host ⟨s, f, expression body⟩ ⟨t, g, r.toAdmin⟩) :
    Steps P host ⟨s, f, [.plain (.block (.value (.num (.int .i32))) body)]⟩
      ⟨t, g, r.toAdmin⟩ :=
  .head (.block (vs := []) (t₁ := []) (t₂ := [.i32]) rfl rfl) (run.label.tail unlabel)

private theorem tree_steps {body : Nat → Expr}
    (read : Steps P host ⟨s, f, expression selector⟩ ⟨s, f, vals [.i32 id]⟩)
    (tree : Tree)
    (run : Steps P host ⟨s, f, expression (body (tree.select id))⟩ ⟨t, g, r.toAdmin⟩) :
    Steps P host ⟨s, f, expression (tree.emit selector body)⟩ ⟨t, g, r.toAdmin⟩ := by
  induction tree with
  | leaf => exact run
  | branch cut left right il ir =>
    let br := Instr.if_ (.value (.num (.int .i32))) (left.emit selector body) (right.emit selector body)
    let cmp : Expr := [.intConst .i32 cut, .intRelOp .i32 (.lt .unsigned), br]
    have pre := read.ctxtInstrs (vs := []) (rest := expression cmp)
    change Steps P host ⟨s, f, expression (selector ++ cmp)⟩ _
    rw [show expression (selector ++ cmp) = expression selector ++ expression cmp from List.map_append]
    have rel : Step P host
        ⟨s, f, [constI32 id, constI32 cut, .plain (.intRelOp .i32 (.lt .unsigned))]⟩
        ⟨s, f, [constI32 (bool32 (decide (id.toNat < cut.toNat)))]⟩ :=
      .numeric .intRelOp
    apply (pre.trans (rel.steps.ctxtInstrs (vs := []) (rest := [.plain br]))).trans
    by_cases below : id.toNat < cut.toNat
    · rw [Tree.select, ite_eq_left below] at run
      exact .head (.ifTrue (by simp [bool32, below])) (block (il run))
    · rw [Tree.select, ite_eq_right below] at run
      rw [show bool32 (decide (id.toNat < cut.toNat)) = 0 by simp [bool32, below]]
      exact .head .ifFalse (block (ir run))

theorem steps (bound : arms.length < 2 ^ 32)
    (read : Steps P host ⟨s, f, expression selector⟩ ⟨s, f, vals [.i32 id]⟩)
    (run : Steps P host ⟨s, f, expression (arms[id.toNat]?.getD fallback)⟩ ⟨t, g, r.toAdmin⟩) :
    Steps P host ⟨s, f, expression (emit selector arms fallback)⟩ ⟨t, g, r.toAdmin⟩ := by
  apply tree_steps read (plan arms.length)
  simp only [plan_select id bound, List.getElem?_toArray]
  by_cases outside : arms.length ≤ id.toNat
  · rw [min_eq_right outside, List.getElem?_eq_none (Nat.le_refl _)]
    rwa [List.getElem?_eq_none outside] at run
  · rwa [min_eq_left (by omega)]

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Proofs
