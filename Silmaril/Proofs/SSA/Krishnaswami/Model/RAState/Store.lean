module

public import Silmaril.SSA.Krishnaswami.Model.RAState.Hist.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAState.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.RA

open Nom SepAlg

namespace Store

variable {𝔸 𝕍 : Type}

theorem proof_ext_val {h h' : Store 𝔸 𝕍} (e : h.val = h'.val) : h = h' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  have e' : f = f' := e
  subst e'
  rfl

@[local simp] theorem proof_empty_val (a : 𝔸) : (empty : Store 𝔸 𝕍).val a = none := rfl

variable [DecidableEq 𝔸]

theorem proof_union_val (h g : Store 𝔸 𝕍) (a : 𝔸) : (union h g).val a = (h.val a).or (g.val a) := rfl

theorem proof_union_comm {h g : Store 𝔸 𝕍} (hd : ∀ a, h.val a = none ∨ g.val a = none) :
    union h g = union g h := by
  refine proof_ext_val (funext fun a => ?_)
  rw [proof_union_val, proof_union_val]
  rcases hd a with e | e
  · rw [e]
    cases g.val a <;> rfl
  · rw [e]
    cases h.val a <;> rfl

theorem proof_put_val (w : Store 𝔸 𝕍) (a : 𝔸) (o : Option (Cell 𝔸 𝕍)) (x : 𝔸) :
    (w.put a o).val x = if x = a then o else w.val x := rfl

@[local simp] theorem proof_put_val_self (w : Store 𝔸 𝕍) (a : 𝔸) (o : Option (Cell 𝔸 𝕍)) :
    (w.put a o).val a = o := ifp rfl

theorem proof_put_val_ne (w : Store 𝔸 𝕍) {a x : 𝔸} (o : Option (Cell 𝔸 𝕍)) (h : x ≠ a) :
    (w.put a o).val x = w.val x := ifn h

variable [Nominal 𝔸 𝕍]

omit [DecidableEq 𝔸] in
@[local simp] theorem proof_smul_val (π : FinPerm 𝔸) (w : Store 𝔸 𝕍) (a : 𝔸) :
    (π • w).val a = π • w.val (π⁻¹ a) := rfl

theorem proof_smul_union (π : FinPerm 𝔸) (h g : Store 𝔸 𝕍) :
    π • union h g = union (π • h) (π • g) := by
  refine proof_ext_val (funext fun a => ?_)
  show π • ((h.val (π⁻¹ a)).or (g.val (π⁻¹ a))) = (π • h.val (π⁻¹ a)).or (π • g.val (π⁻¹ a))
  cases h.val (π⁻¹ a) <;> rfl

theorem proof_smul_put (π : FinPerm 𝔸) (w : Store 𝔸 𝕍) (a : 𝔸) (o : Option (Cell 𝔸 𝕍)) :
    π • w.put a o = (π • w).put (π a) (π • o) := by
  refine proof_ext_val (funext fun x => ?_)
  rw [proof_smul_val, proof_put_val, proof_put_val, proof_smul_val]
  by_cases e : x = π a
  · rw [ifp e, ifp (by rw [e, FinPerm.inv_apply_self])]
  · rw [ifn e, ifn fun e' => e (by rw [← e', FinPerm.apply_inv_self])]

theorem proof_exists_supports (w : Store 𝔸 𝕍) :
    ∃ s : Finset 𝔸, ∀ π : FinPerm 𝔸, (∀ a ∈ (↑s : Set 𝔸), π a = a) → π • w = w := by
  classical
  obtain ⟨s, hs⟩ := w.fin
  refine ⟨s ∪ s.biUnion fun a => Classical.choose (Nominal.exists_supports (𝔸 := 𝔸) (w.val a)),
    fun π hπ => proof_ext_val (funext fun a => ?_)⟩
  have hπs : ∀ a ∈ s, π a = a := fun a ha =>
    hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ ha))
  rw [proof_smul_val]
  by_cases ha : a ∈ s
  · rw [inv_fix (hπs a ha)]
    exact Classical.choose_spec (Nominal.exists_supports (𝔸 := 𝔸) (w.val a)) π fun n hn =>
      hπ n (Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_coe.1 hn⟩)))
  · have h1 : w.val a = none := by
      by_contra h
      exact ha (hs a h)
    have h2 : w.val (π⁻¹ a) = none := by
      by_contra h
      exact inv_not_mem hπs ha (hs _ h)
    rw [h1, h2]
    rfl

omit [Nominal 𝔸 𝕍] in
theorem proof_union_assoc (a b c : Store 𝔸 𝕍) : union (union a b) c = union a (union b c) := by
  refine proof_ext_val (funext fun x => ?_)
  show ((a.val x).or (b.val x)).or (c.val x) = (a.val x).or ((b.val x).or (c.val x))
  cases a.val x <;> rfl

omit [Nominal 𝔸 𝕍] in
theorem proof_join_assoc : ∀ {a b c ab abc : Store 𝔸 𝕍},
    IsJoin a b ab → IsJoin ab c abc → ∃ bc, IsJoin b c bc ∧ IsJoin a bc abc := by
  rintro a b c ab abc ⟨hd, rfl⟩ ⟨hd', rfl⟩
  refine ⟨union b c, ⟨fun x => ?_, rfl⟩, fun x => ?_, proof_union_assoc a b c⟩
  · have h2 := hd' x
    rw [proof_union_val] at h2
    revert h2
    cases a.val x <;> cases b.val x <;> cases c.val x <;> simp
  · have h1 := hd x
    have h2 := hd' x
    rw [proof_union_val] at h2 ⊢
    revert h1 h2
    cases a.val x <;> cases b.val x <;> cases c.val x <;> simp

omit [Nominal 𝔸 𝕍] in
theorem proof_join_cancel : ∀ {h h' g w : Store 𝔸 𝕍},
    IsJoin h g w → IsJoin h' g w → h = h' := by
  rintro h h' g w ⟨hd, rfl⟩ ⟨hd', e⟩
  refine proof_ext_val (funext fun a => ?_)
  have ea : (h.val a).or (g.val a) = (h'.val a).or (g.val a) := congrFun (congrArg val e) a
  have h1 := hd a
  have h2 := hd' a
  revert ea h1 h2
  cases h.val a <;> cases h'.val a <;> cases g.val a <;> simp

theorem proof_join_smul : ∀ (π : FinPerm 𝔸) {h g w : Store 𝔸 𝕍},
    IsJoin h g w → IsJoin (π • h) (π • g) (π • w) := by
  rintro π h g w ⟨hd, rfl⟩
  refine ⟨fun a => ?_, proof_smul_union π h g⟩
  rcases hd (π⁻¹ a) with e | e
  · left
    rw [proof_smul_val, e]
    rfl
  · right
    rw [proof_smul_val, e]
    rfl

end Store

end SSA.RA
