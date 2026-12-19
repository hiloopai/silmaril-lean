module

public import Silmaril.SSA.WriteExcursion.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

/-! # Two distinct zero cells and a changing write in Neel Krishnaswami's SSA

Independent clients of the original concurrent table.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md). -/

public section
noncomputable section

namespace SSA.WriteExcursion.Client

open Ref SSA.Std HavocDerivations Nom
open scoped ProdAlg

local notation "I" => model ℕ
local notation "T" => thr ℕ
local notation "D" => CDer (specs ℕ) (eff ℕ) (ax ℕ)

abbrev Γ : Ctx sig := [.base .loc]
abbrev Δ : Ctx sig := [.base .loc, .base .loc]
abbrev l : Key Γ := .var .z
abbrev x : Key Δ := .var (.s .z)
abbrev y : Key Δ := .var .z
abbrev h (i : ℕ) := Heap.single i (.num 0)
abbrev initial (i j : ℕ) := (h i).set j (.num 0)
abbrev changed (i j : ℕ) := (initial i j).set j (.num 1)

/-- The allocation has a genuine step producing exactly the two-zero input. -/
theorem allocate {i j : ℕ} (hne : i ≠ j) :
    (I).Mt.Step (Tree.op (allocA (.num 0))) (h i) {j} (Tree.ret j) (initial i j) := by
  refine step_alloc_iff.mpr ⟨rfl, ?_, ?_, rfl⟩
  · simpa only [h, Heap.supp_single, Val.supp_num, Finset.mem_insert, Finset.notMem_empty,
      or_false] using hne.symm
  · rw [Val.supp_num]
    exact Finset.notMem_empty _

/-- Independent of allocation, every pair of distinct inputs inhabits the exact test. -/
theorem input_exists {i j : ℕ} (hne : i ≠ j) :
    stPart T (initial i j) ∈ (start x y (numT 0) (numT 0)).sat (((), i), j) := by
  have n : j ∉ (h i).dom := by
    rw [Heap.single_dom, Finset.mem_singleton]
    exact hne.symm
  have e : SepAlg.Join (h i) (h j) (initial i j) :=
    SepAlg.join_comm (Heap.join_set (SepAlg.join_comm (SepAlg.join_emp (h i))) n (.num 0))
  rw [start, ← liftA_star]
  refine ⟨⟨h i, h j, ?_, ?_, e⟩, rfl, rfl⟩
  · simp only [mem_pt, x, Std.val_var_s, Std.val_var_z, val_numT, h]
  · simp only [mem_pt, y, Std.val_var_z, val_numT, h]

/-- The written word really changes while the other word stays zero. -/
theorem update {i j : ℕ} (hne : i ≠ j) :
    (I).Mt.Step (Tree.op (writeA j (.num 1))) (initial i j) ∅ (Tree.ret PUnit.unit) (changed i j) ∧
      (initial i j).val j = some (.num 0) ∧ (changed i j).val j = some (.num 1) ∧
      (changed i j).val i = some (.num 0) ∧ changed i j ≠ initial i j := by
  have old : (initial i j).val j = some (.num 0) := by rw [Heap.set_val, ite_eq_left rfl]
  have newWord : (changed i j).val j = some (.num 1) := by rw [Heap.set_val, ite_eq_left rfl]
  refine ⟨step_write_iff.mpr ⟨?_, rfl, rfl⟩, old, newWord, ?_, ?_⟩
  · rw [Heap.set_dom]
    exact Finset.mem_insert_self _ _
  · rw [Heap.set_val, ite_eq_right hne, Heap.set_val, ite_eq_right hne, single_val_self]
  · intro eq
    rw [eq, old] at newWord
    cases newWord

/-- The caller receives the new address, still owning its updated cell. -/
abbrev output : LTyR (thr ℕ).parts Γ (.arr (.base .loc)) :=
  .arr _ (known x y (numT 1)) .none

abbrev publish : CTm T (.unit :: Δ) (.arr (.base .loc)) .reg := .app .stoup (.var (.s .z))

theorem publish_type :
    D (.reg .part output.wk.wk publish
      (input (ptAny l).wk (pt (.var .z) (numT 1).wk) ((Assn.emp : CAssn T Γ).wk)).wk Fx.none) := by
  rw [input, show (Assn.emp : CAssn T Γ).wk (A := Ty.base SBase.loc) = .emp from rfl, star_emp]
  refine SSA.Std.CDer.exit .part (.var (.s .z)) (Fx.le_refl _) ?_
  rintro ⟨⟨γ, j⟩, z⟩ a h
  rw [Std.val_var_s, Std.val_var_z]
  change a ∈ (known x y (numT 1)).sat (γ, j)
  change a ∈ ((liftA T (ptAny l).wk).star (liftA T (pt y (numT 1).wk))).sat (γ, j) at h
  have addr : (ptAny (𝔸 := ℕ) l).wk = ptAny x := Assn.ext fun δ => Set.ext fun p => by
    change p ∈ (ptAny l).sat δ.1 ↔ _
    rw [mem_ptAny, mem_ptAny, x, Std.val_var_s]
  have contents : (pt (𝔸 := ℕ) y (numT 1).wk) = pt y (numT 1) :=
    Assn.ext fun ⟨δ, u⟩ => Set.ext fun p => by rw [mem_pt, mem_pt, Model.val_wk', val_numT, val_numT]
  rw [addr, contents] at h
  exact h

theorem publish_changed (b : Bool) (p : Placement) :
    D (.eqReg b output
      (.op SEOp.alloc (numT 0) (p.region (ptAny l).wk .write (.pair y (numT 1).wk) publish))
      (.op SEOp.alloc (numT 0)
        (Placement.after.region (ptAny l).wk .write (.pair y (numT 1).wk) publish))
      (liftA T (ptAny l))) := by
  have eq := fresh (b := b) (L := output) (F := .emp) p (entails_refl _) (numT 0) (numT 1) publish_type
  rwa [star_emp] at eq

/-- No pre-owned exchange is assumed for the semantic comparison. -/
theorem semantic :
    PoolEqAt (visit (A := ℕ) x y (numT 0) (numT 1) done) (reset x done) (known x y (numT 0)) :=
  pools _ _ _ _

/-- The syntactic test itself is the entire remaining hypothesis, at the same flag. -/
theorem criterion (b : Bool) :
    D (.eqReg b (retTy (owned x y)) (visit x y (numT 0) (numT 1) done)
      (reset x done) (start x y (numT 0) (numT 0))) ↔
    ∀ (C : Ctx sig) (i j : Key C),
      Exchange ℕ b i j (numT 0) (numT 1) ∧ Exchange ℕ b i j (numT 1) (numT 0) :=
  binary_iff

/-- These histories both start at y ↦ 0 and finish at y ↦ 2.
Only the word present at their last reset is in dispute. -/
abbrev first : History Δ :=
  .store (numT 1) (.havoc (.store (numT 0) (.havoc (.store (numT 2) .stop))))

abbrev second : History Δ :=
  .havoc (.store (numT 1) (.havoc (.store (numT 2) .stop)))

theorem classify (b : Bool) :
    D (.eqReg b (retTy (owned x y)) (first.run x y done) (second.run x y done)
      (start x y (numT 0) (numT 0))) ↔
    Test ℕ b x y (numT 0) (numT 0) (numT 1) :=
  (History.compare_iff (v := numT 0) (w := numT 1) (z := numT 2) rfl rfl (numT 0)).trans
    (test_iff (numT 0)).symm

/-- This shorter history agrees with first at the last reset.
The first, genuine change and the intervening reset both disappear. -/
abbrev short : History Δ := .havoc (.store (numT 2) .stop)

theorem erase_first (b : Bool) {k : sig.LTy} {L : LTyR (thr ℕ).parts Δ k}
    {s : CTm T Δ k .reg} {ε : Fx} (t : D (.reg .part L s (known x y (numT 2)) ε)) :
    D (.eqReg b L (first.run x y s) (short.run x y s) (known x y (numT 0))) :=
  History.compare rfl rfl (Exchange.refl (numT 0)) t

theorem history_typed :
    D (.reg .part (retTy (known x y (numT 2))) (second.run x y done)
      (known x y (numT 0)) Fx.none) :=
  History.typed (ε := Fx.none) second _ (SSA.Std.CDer.exit .part .unit (Fx.le_refl _) (fun _ _ a => a))

/-- For the direct 0 → 1 comparison, the full observer state may
include both the heap and history carried across the refill. -/
theorem cannot_separate {X : Type} (O : Observer Δ X) (b : Bool)
    (ok : O.Respects ℕ b x y (numT 0) (numT 0))
    (stay₀ : ∀ q, O.havoc (numT 0) q q) (stay₁ : ∀ q, O.havoc (numT 1) q q) :
    O.sees (.havoc (.store (numT 1) .stop)) (numT 0) ↔
      O.sees (.store (numT 1) (.havoc .stop)) (numT 0) :=
  Observer.agrees (z := numT 1) ok rfl rfl stay₀ stay₁

/-- An observer accepting the restoring program alone must lose all
ways to finish with a write of zero at a reachable state. -/
theorem loss_after_restore {X : Type} (O : Observer Δ X) (b : Bool)
    (ok : O.Respects ℕ b x y (numT 0) (numT 0))
    (yes : O.sees (.store (numT 1) (.havoc (.store (numT 0) .stop))) (numT 0))
    (no : ¬ O.sees (.havoc .stop) (numT 0)) :
    O.Loses (numT 0) (numT 1) (numT 0) (numT 0) :=
  Observer.loses_of_separates ok rfl rfl yes no

end SSA.WriteExcursion.Client
