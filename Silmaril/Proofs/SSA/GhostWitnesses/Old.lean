module

public import Silmaril.SSA.GhostWitnesses.Old.Defs
import Silmaril.SSA.Krishnaswami.Par.GhostAlong.Thms

/-! New counterexample for the old reading of inhale discussed by
Neel Krishnaswami in theory §0.2. The pinned definitions are unchanged. -/

public section

namespace SSA.GhostWitnesses.Old.Proofs

open Nom SepAlg Machine
open scoped Pointwise

theorem equivariant : machine.Equivariant := by
  rintro π ⟨_ | _, ⟨⟩⟩ w
  · change some (exposed (π • w)) = some ((π • ·) '' exposed w)
    apply congrArg some
    ext o
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨_, ⟨π⁻¹ • x, rfl⟩, ?_⟩
      simp only [Res.smul_mk, Finset.map_empty, Prod.smul_mk, smul_inv_smul]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨π • x, ?_⟩
      simp only [Res.smul_mk, Finset.map_empty, Prod.smul_mk]
  · exact congrArg some (newSet_equivariant π w).symm

private theorem support (b : Bool) : supp (𝔸 := ℕ) (action b) = ∅ :=
  Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)

private theorem supported (b : Bool) :
    Supports (↑(∅ : Finset ℕ) : Set ℕ) (Tree.op (action b) : Tree sig.R ℕ) :=
  Tree.supports_op (fun _ _ => rfl)

theorem invents : ¬ machine.NoInvent := by
  intro h
  have e := h (action false) emp (exposed emp) rfl _ ⟨0, rfl⟩
  simp only [Res.supp_mk, supp_prod, supp_name, Finset.sdiff_empty, support,
    NomSepAlg.supp_emp, Finset.union_empty] at e
  exact Finset.notMem_empty _ (e (Finset.mem_singleton_self _))

private theorem step_new {w : Heap ℕ} {l : ℕ} (h : l ∉ supp (𝔸 := ℕ) w) :
    machine.Exits fresh w {l} l w := by
  apply exits_op_iff.mpr
  refine ⟨newSet w, rfl, ⟨l, h, rfl⟩, ?_, ?_, Finset.disjoint_singleton_left.mpr h⟩
  · rw [supp_prod, supp_name]
    exact Finset.subset_union_left
  · rw [support]; simp

variable {X : Type} [Nominal ℕ X]

private theorem no_fault (t : Tree sig.R X) (w : Heap ℕ) : ¬ machine.Faults t w := by
  rintro ⟨_, _, ⟨_ | _, _⟩, _, _, _, h⟩ <;> cases h

private theorem discard_at (x : X) (w : Heap ℕ) :
    machine.OutIs (discard x) w {Res.mk ∅ (x, w)} := by
  refine ⟨no_fault _ _, not_diverges_op_bind equivariant (fun _ _ => not_diverges_ret _) _, ?_⟩
  intro o
  constructor
  · rintro ⟨B, y, v, h, rfl⟩
    obtain ⟨D, l, z, E, y', v', e, e', dis, eq⟩ := h.of_bind equivariant (supported true) (supp x)
    obtain ⟨O, step, mem, sub, _, d⟩ := exits_op_iff.mp e
    have k : newSet w = O := Option.some.inj step
    rw [← k] at mem
    obtain ⟨rfl, _, _⟩ := newSet_mk mem sub d
    obtain ⟨rfl, rfl, rfl⟩ := (exits_ret_iff machine).mp e'
    simp only [Finset.union_empty] at eq dis
    refine eq.trans (Res.mk_eq_empty ?_)
    rw [supp_prod, Finset.disjoint_union_right]
    exact ⟨dis, d⟩
  · rintro rfl
    obtain ⟨l, hl⟩ := (supp (𝔸 := ℕ) (x, w)).exists_notMem
    rw [supp_prod, Finset.mem_union, not_or] at hl
    have hx : FunSupports (↑(supp (𝔸 := ℕ) x) : Set ℕ) (fun _ : ℕ => (Tree.ret x : Tree sig.R X)) :=
      fun π hf _ => by rw [Tree.smul_ret, smul_eq_of_fixes_supp hf]
    have e := (step_new hl.2).bind hx (Finset.disjoint_singleton_left.mpr hl.1) (.ret x w)
    rw [Finset.union_empty] at e
    refine ⟨_, x, w, e, (Res.mk_eq_empty ?_).symm⟩
    rw [Finset.disjoint_singleton_left, supp_prod, Finset.mem_union, not_or]
    exact hl

/-- Discarding a fresh name works in isolation even on the older reading. -/
theorem discard_eq (x : X) : machine.Agree (discard x) (Tree.ret x) Set.univ := by
  exact fun _ _ _ w _ => (discard_at x w).out_eq (outIs_ret _ _)

private def hidden : Res ℕ (ℕ × Heap ℕ) := Res.mk {0} (0, emp)

private theorem absent : hidden ∉ exposed emp := by
  rintro ⟨x, h⟩
  have d := (Res.eq_of_mk_eq_mk_empty h.symm).2
  rw [supp_prod, supp_name, NomSepAlg.supp_emp, Finset.union_empty] at d
  exact Finset.disjoint_left.mp d (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)

private theorem generate : machine.Exits fresh emp {0} 0 emp := by
  apply step_new
  rw [NomSepAlg.supp_emp]
  simp

private theorem present : machine.ExitsTo (fresh.bind fun _ => anyName) emp hidden := by
  have a : machine.Exits anyName emp ∅ 0 emp :=
    exits_op_iff.mpr ⟨exposed emp, rfl, ⟨0, rfl⟩, Finset.empty_subset _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩
  have e := generate.bind (d := fun _ => anyName)
    (fun π h _ => supported false π h) (Finset.disjoint_empty_right _) a
  rw [Finset.union_empty] at e
  exact ⟨_, _, _, e, rfl⟩

private theorem distinguishes {t s : Tree sig.R ℕ} (p : machine.ExitsTo t emp hidden)
    (q : ∀ o, machine.ExitsTo s emp o → o ∈ exposed emp) : machine.out t emp ≠ machine.out s emp := by
  intro e
  exact absent (q _ ((((out_eq_iff.mp e).2 (no_fault t emp)).1 hidden).mp p))

private theorem old_only (o : Res ℕ (ℕ × Heap ℕ)) (h : machine.ExitsTo anyName emp o) :
    o ∈ exposed emp := by
  exact ((outIs_op (a := action false) (O := exposed emp) rfl).2.2 _).mp h

/-- An unrestricted location witness is distinct from a private fresh name. -/
theorem new_ne_inhale : machine.out fresh emp ≠ machine.out anyName emp := by
  exact distinguishes ⟨_, _, _, generate, rfl⟩ old_only

/-- Equal prefixes cease to agree after one and the same equivariant continuation. -/
theorem bind_fails :
    machine.out ((discard ()).bind fun _ => anyName) emp ≠
      machine.out ((Tree.ret ()).bind fun _ => anyName) emp := by
  simp only [discard, Tree.bind_assoc, Tree.ret_bind]
  exact distinguishes present old_only

/-- Exchanging new and the old inhale fails even when the new result is discarded. -/
theorem exchange_fails :
    machine.out (fresh.bind fun _ => anyName) emp ≠ machine.out (anyName.bind discard) emp := by
  apply distinguishes present
  rintro o ⟨B, y, v, e, rfl⟩
  obtain ⟨D, l, z, E, y', v', a, b, _, h⟩ := e.of_bind equivariant (supported false) ∅
  obtain ⟨x, hx⟩ := old_only _ ⟨D, l, z, a, rfl⟩
  obtain ⟨eq, dis⟩ := Res.eq_of_mk_eq_mk_empty hx.symm
  have hz : z = emp := congrArg Prod.snd eq
  obtain ⟨_, _, _, sub, _⟩ := exits_op_iff.mp a
  have empty : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun _ i => Finset.disjoint_left.mp dis i (sub i)
  subst z
  rw [empty, Finset.empty_union] at h
  have result := ((discard_at l emp).2.2 _).mp ⟨E, y', v', b, rfl⟩
  exact ⟨l, (h.trans result).symm⟩

end SSA.GhostWitnesses.Old.Proofs
