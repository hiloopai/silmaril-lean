module

public import Silmaril.Proofs.SSA.TypedCompleteness.Reserve.Sequence

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Reserve.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Core.Proofs (R)

abbrev Run (r : R N Γ A) (γ : (model N).env Γ) (w : Heap N) (B : Finset N)
    (a : (model N).ty A) (u : Heap N) :=
  ¬ (model N).M.Faults (r.den γ) w ∧ (model N).M.Exits (r.den γ) w B a u

variable {γ : (model N).env Γ} {w q u : Heap N} {B C : Finset N}
  {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)} {b : (model N).ty (sig.etrg f)}
  {a : (model N).ty A} {r : R N (sig.etrg f :: Γ) A}

theorem step_run (hf : f ≠ .ch)
    (he : (model N).M.Exits ((model N).act f ((model N).val v γ)) w B b q)
    (hd : Disjoint B (supp γ)) (h : Run r (γ, b) q C a u) :
    Run (.op f v r) γ w (B ∪ C) a u :=
  ⟨Core.Proofs.safe_op hf he hd h.1, he.bind (funSupports_cont r γ id (fun _ _ => rfl)) hd h.2⟩

theorem last_run (hf : f ≠ .ch)
    (he : (model N).M.Exits ((model N).act f ((model N).val v γ)) w B b q)
    (hd : Disjoint B (supp γ)) (y : Tm sig .pure (sig.etrg f :: Γ) A) :
    Run (.op f v (.app .stoup y)) γ w B ((model N).val y (γ, b)) q := by
  have h : Run (.app .stoup y) (γ, b) q ∅ ((model N).val y (γ, b)) q :=
    ⟨(model N).M.not_faults_ret, .ret _ _⟩
  simpa only [Finset.union_empty] using step_run hf he hd h

theorem zero_val (γ : (model N).env Γ) : (model N).val zero γ = Val.num 0 := by
  simp only [zero, Model.val]
  rfl

theorem val_wk {K : sig.Ty} (v : Tm sig .pure Γ A) (γ : (model N).env Γ) (b : (model N).ty K) :
    (model N).val (v.wk (B := K)) (γ, b) = (model N).val v γ := by
  rw [Tm.wk, Model.val_ren, Model.renEnv_wk]

-- Two concrete safe runs suffice to compare the entire outcomes.
theorem compare_runs {r s : R N Γ A} {d n e m : ℕ} (hr : Block A d n r) (hs : Block A e m s)
    (h : Run r γ w B a u) (h' : Run s γ w C a u) (eq : Res.mk B (a, u) = Res.mk C (a, u)) :
    ¬ (model N).M.Faults (r.den γ) w ∧ (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w := by
  have hx := Core.single hr h.1 h.2
  rw [eq] at hx
  exact ⟨h.1, hx.out_eq (Core.single hs h'.1 h'.2)⟩

-- Execute a nonallocating action in the presence of one extra cell.
theorem extend_atom {z : (model N).ty (sig.esrc f)} (hf : f ≠ .ch) (ha : f ≠ .alloc)
    (he : (model N).M.Exits ((model N).act f z) w ∅ b q) {x : N}
    (hw : x ∉ w.dom) (hq : x ∉ q.dom) (y : Val N) :
    (model N).M.Exits ((model N).act f z) (w.set x y) ∅ b (q.set x y) := by
  have hj := Heap.join_single hw y
  obtain ⟨O, hs, hm, hb, _⟩ := Machine.exits_op_iff.mp he
  have hn : (mach N).step ⟨f, z⟩ w ≠ none := by
    change (mach N).step ⟨f, z⟩ w = some O at hs
    rw [hs]
    exact Option.some_ne_none _
  cases f with
  | ch => exact (hf rfl).elim
  | alloc => exact (ha rfl).elim
  | read =>
    change N at z
    obtain ⟨v, hv⟩ := SSA.Std.read_ne_none hn
    obtain ⟨_, rfl, rfl⟩ := SSA.Std.read_mem hv hs hm hb
    exact Existing.Proofs.act_exits (by rw [SSA.Std.step_read, Heap.join_val hj hv]; rfl)
  | write =>
    obtain ⟨l, v⟩ := z
    have hh := SSA.Std.write_ne_none hn
    obtain ⟨_, rfl⟩ := SSA.Std.write_mem hh hs hm hb
    rw [Heap.set_comm w (show l ≠ x from fun e => hw (e ▸ hh))]
    exact Existing.Proofs.act_exits (by rw [SSA.Std.step_write, Heap.set_dom, ite_eq_left (Finset.mem_insert_of_mem hh)]; rfl)
  | free =>
    change N at z
    have hh := SSA.Std.free_ne_none hn
    obtain ⟨_, rfl⟩ := SSA.Std.free_mem hh hs hm hb
    rw [join_func (Heap.join_single hq y) (Heap.join_erase hj hh)]
    exact Existing.Proofs.act_exits (by rw [SSA.Std.step_free, Heap.set_dom, ite_eq_left (Finset.mem_insert_of_mem hh)]; rfl)

end SSA.TypedCompleteness.Reserve.Proofs
