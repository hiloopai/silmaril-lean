module

public import Silmaril.SSA.LoopConversion.Range.Defs
public import Silmaril.SSA.LoopConversion.Flush.Thms

/-! Count distinct outcomes by the number in the updated cell. -/

public section
namespace SSA.Designated.SC.Std.PrivateStore.RangeProofs
open _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Designated.Ref
open Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {M : LTyR (thr A).parts [] loc}

private abbrev addr : Tm sigD16 .pure [.base .loc] (.base .loc) := .var .z

private theorem update (hm : HasCell M) (j : ℕ) :
    Flush.Updates (ξ := Comp.all9BA []) addr (numTD16 j) M numeric := by
  intro γ x q hq
  unfold Flush.address Flush.value addr
  lg_simp
  rw [val_var_z, val_numT]
  exact ⟨hm γ x q hq, j, by simp [Heap.set_val]⟩

theorem properties (hm : HasCell M) (n : ℕ) :
    CValidLabT numeric (putUpTo n) M ∧ Labels.Private (putUpTo (A := A) n) ∧
      Labels.ForwardBackup (PoolOrders.SC.Std.poolEq A) M numeric (putUpTo n) := by
  have v (j : ℕ) : CValidLabT numeric (put j) M :=
    Flush.total (ξ := Comp.all9BA []) (U := .base .loc) addr (numTD16 j) (update hm j)
  have b (j : ℕ) : Labels.ForwardBackup (PoolOrders.SC.Std.poolEq A) M numeric (put j) :=
    Flush.forwardBackup (ξ := Comp.all9BA []) (U := .base .loc) addr (numTD16 j) (update hm j)
  induction n with
  | zero => exact ⟨v 0, put_private 0, b 0⟩
  | succ n ih =>
    exact ⟨Labels.choose_total ih.1 (v (n + 1)), Labels.choose_private ih.2.1 (put_private (n + 1)),
      ih.2.2.choose not_blocked (b (n + 1))⟩

theorem exits (n : ℕ) (γ : (model A).env []) (l y : A) (w v : Heap A) (own : l ∈ w.dom) :
    (model A).Mt.Exits (Labels.base (putUpTo n) γ l) w ∅ y v ↔
      y = l ∧ ∃ i ≤ n, v = w.set l (.num i) := by
  induction n with
  | zero =>
    rw [putUpTo, put_base, Store.write_exit own]
    simp
  | succ n ih =>
    rw [putUpTo, Labels.choose_exits, ih, put_base, Store.write_exit own]
    constructor
    · rintro (⟨rfl, i, hi, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, i, Nat.le_succ_of_le hi, rfl⟩
      · exact ⟨rfl, n + 1, le_rfl, rfl⟩
    · rintro ⟨hy, i, hi, hv⟩
      rcases Nat.lt_or_eq_of_le hi with less | rfl
      · exact .inl ⟨hy, i, Nat.le_of_lt_succ less, hv⟩
      · exact .inr ⟨hy, hv⟩

theorem one_iff (n : ℕ) (γ : (model A).env []) (l : A) (w : Heap A) (own : l ∈ w.dom) :
    (model A).Mt.OneOut (Labels.base (putUpTo n) γ l) w ↔ n = 0 := by
  constructor
  · intro one
    have hit (i : ℕ) (hi : i ≤ n) := (exits n γ l l w _ own).mpr ⟨rfl, i, hi, rfl⟩
    have h := (Res.eq_of_mk_eq_mk_empty (one.exits_eq (hit n le_rfl) (hit 0 (Nat.zero_le n)))).1
    have hv := congrArg (fun z : A × Heap A => z.2.val l) h
    simpa [Heap.set_val] using hv
  · rintro rfl
    rw [putUpTo, put_base]
    exact Store.write_one own

end
end SSA.Designated.SC.Std.PrivateStore.RangeProofs
