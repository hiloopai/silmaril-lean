module

public import Silmaril.SSA.Krishnaswami.Model.InhalePar.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Model.InhalePar.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/InhalePar.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.InhalePar

open Nom SepAlg Heap

open GhostHeap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `Q` is precise: the value of `k` says which heap. -/
theorem havocFam_determinate {k l : 𝔸} (hkl : k ≠ l) : (havocFam k l).Determinate :=
  proof_havocFam_determinate hkl

/-- Beside `[l ↦ 5]`, the only heap of `Q` is `[k ↦ 0]`. -/
theorem inhale_start {k l : 𝔸} (hkl : k ≠ l) {p wp : Heap 𝔸} (hp : p ∈ (havocFam k l).sat ())
    (hj : Join (single l (Val.num 5)) p wp) : wp = hStart k l :=
  proof_inhale_start hkl hp hj

/-- par 6.1, before `free l`: from `[l ↦ 5]`, which is `[k ↦ 0, l ↦ 5]` after the `exhale`, the
`inhale` can add only `[k ↦ 0]`. -/
theorem inhale_before {k l : 𝔸} (hkl : k ≠ l) :
    inhaleSet (A := Unit) (havocFam k l) (single l (Val.num 5)) =
      {Res.mk ∅ ((), hStart k l)} :=
  proof_inhale_before hkl

/-- par 6.1, after `free l`: from the heap with no cell, the `inhale` can add `[k ↦ 0]` or
`[l ↦ 0, k ↦ 1]`. -/
theorem inhale_after (k l : 𝔸) :
    inhaleSet (A := Unit) (havocFam k l) (emp : Heap 𝔸) =
      {Res.mk ∅ ((), single k (Val.num 0)), Res.mk ∅ ((), hTwo k l)} :=
  proof_inhale_after k l

/-! ## 6.1: the sequence and the pool -/

/-- `havoc Q` leaves `[k ↦ 0, l ↦ 5]` as it is. -/
theorem exits_havocT {k l : 𝔸} (hkl : k ≠ l) {B : Finset 𝔸} {z : Unit} {w' : Heap 𝔸}
    (h : (HM 𝔸).Exits (havocT k l) (hStart k l) B z w') : w' = hStart k l :=
  proof_exits_havocT hkl h

/-- par 6.1, the sequential image: `havoc Q` and then `free l` exits in `[k ↦ 0]` only. -/
theorem seq_exit {k l : 𝔸} (hkl : k ≠ l) {D D' B₂ B₁ : Finset 𝔸} {x y : Unit} {w₂ w' : Heap 𝔸}
    (h₂ : (HM 𝔸).ExitsD D (havocT k l) (hStart k l) B₂ y w₂)
    (h₁ : (HM 𝔸).ExitsD D' (freeT l) w₂ B₁ x w') : w' = single k (Val.num 0) :=
  proof_seq_exit hkl h₂ h₁

/-- par 6.1, the pool: `exhale Q`, then `free l`, then `inhale Q`.  It exits in
`[l ↦ 0, k ↦ 1]`. -/
theorem pool_exit {k l : 𝔸} (hkl : k ≠ l) (D : Finset 𝔸) :
    (HM 𝔸).PExits D (freeT l) (havocT k l) (hStart k l) ∅ () () (hTwo k l) :=
  proof_pool_exit hkl D

/-- par 6.1: the pool of `free l` and `havoc Q` has an exit that the sequence, `havoc Q` and then
`free l`, does not have.  So the conclusion of `pExits_iff_seq` fails for a thread that
inhales. -/
theorem par_seq_fails {k l : 𝔸} (hkl : k ≠ l) (D : Finset 𝔸) :
    (HM 𝔸).PExits D (freeT l) (havocT k l) (hStart k l) ∅ () () (hTwo k l) ∧
      ¬ ∃ B₂ B₁ w₂, (HM 𝔸).ExitsD D (havocT k l) (hStart k l) B₂ () w₂ ∧
        (HM 𝔸).ExitsD (D ∪ B₂) (freeT l) w₂ B₁ () (hTwo k l) :=
  ⟨pool_exit hkl D, fun ⟨_, _, _, h₂, h₁⟩ => hTwo_ne hkl (seq_exit hkl h₂ h₁)⟩

theorem bothFam_determinate (l m : 𝔸) : (bothFam l m).Determinate :=
  proof_bothFam_determinate l m

/-- `l ↦ 0 ∗ m ↦ 0` has a heap beside `w` exactly when `l` and `m` are free in `w`. -/
theorem bothFam_join {l m : 𝔸} {w : Heap 𝔸} :
    (∃ p wp, p ∈ (bothFam l m).sat () ∧ Join w p wp) ↔ l ∉ w.dom ∧ m ∉ w.dom :=
  proof_bothFam_join

/-- `c₁'` exits, with the state as it was, exactly from the states in which `l` and `m` are
free. -/
theorem exits_c1' {l m : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {z : Unit} :
    (HM 𝔸).Exits (c1' l m) w B z w' ↔ (l ∉ w.dom ∧ m ∉ w.dom) ∧ B = ∅ ∧ w' = w :=
  proof_exits_c1'

theorem not_faults_c1' (l m : 𝔸) (w : Heap 𝔸) : ¬ (HM 𝔸).Faults (c1' l m) w :=
  proof_not_faults_c1' l m w

theorem not_diverges_c1' (l m : 𝔸) (w : Heap 𝔸) : ¬ (HM 𝔸).Diverges (c1' l m) w :=
  proof_not_diverges_c1' l m w

/-- par 6.3: `c₁` and `c₁'` have the same `out` from every state. -/
theorem c1_out (l m : 𝔸) (w : Heap 𝔸) : (HM 𝔸).out (c1 l m) w = (HM 𝔸).out (c1' l m) w :=
  proof_c1_out l m w

/-- par 6.3: `c₁ ≈ c₁'` on `emp`. -/
theorem c1_agree (l m : 𝔸) : (HM 𝔸).Agree (c1 l m) (c1' l m) {emp} :=
  fun _ _ _ w _ => c1_out l m w

/-- `c₁'` takes no step from a state in which `l` or `m` is taken. -/
theorem c1'_no_step {l m : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {c' : Tree (GS 𝔸).R Unit}
    (h : l ∈ w.dom ∨ m ∈ w.dom) : ¬ (HM 𝔸).Step (c1' l m) w B c' w' :=
  proof_c1'_no_step h

/-- par 6.3: the pool of `c₁'` and `c₂` has no exit from `[l ↦ 0] · u`.  `l` is taken until
`c₂` gives it up, and `m` is taken from the step before that. -/
theorem pool_c1'_c2 {l m : 𝔸} (hlm : l ≠ m) (u : Heap 𝔸) (D B : Finset 𝔸) (x y : Unit)
    (w' : Heap 𝔸) :
    ¬ (HM 𝔸).PExits D (c1' l m) (c2 l m) (u.set l (Val.num 0)) B x y w' :=
  proof_pool_c1'_c2 hlm u D B x y w'

/-- par 6.3, the sequence with `c₁` or `c₁'` first: neither exits from `[l ↦ 0] · u`. -/
theorem seq_no_exit_first {l m : 𝔸} (u : Heap 𝔸) (B : Finset 𝔸) (z : Unit) (w' : Heap 𝔸) :
    ¬ (HM 𝔸).Exits (c1 l m) (u.set l (Val.num 0)) B z w' ∧
      ¬ (HM 𝔸).Exits (c1' l m) (u.set l (Val.num 0)) B z w' :=
  ⟨fun h => (exits_c1.1 h).1.1 (Finset.mem_insert_self _ _),
    fun h => (exits_c1'.1 h).1.1 (Finset.mem_insert_self _ _)⟩

/-- par 6.3, the sequence with `c₂` first: after `c₂`, neither `c₁` nor `c₁'` exits. -/
theorem seq_no_exit_second {l m : 𝔸} (hlm : l ≠ m) {u : Heap 𝔸} (hl : l ∉ u.dom)
    (hm : m ∉ u.dom) {B₂ : Finset 𝔸} {y : Unit} {w₂ : Heap 𝔸}
    (h : (HM 𝔸).Exits (c2 l m) (u.set l (Val.num 0)) B₂ y w₂) (B : Finset 𝔸) (z : Unit)
    (w' : Heap 𝔸) :
    ¬ (HM 𝔸).Exits (c1 l m) w₂ B z w' ∧ ¬ (HM 𝔸).Exits (c1' l m) w₂ B z w' := by
  obtain rfl := exits_c2 hlm hl hm h
  exact ⟨fun h => (exits_c1.1 h).1.2 (Finset.mem_insert_self _ _),
    fun h => (exits_c1'.1 h).1.2 (Finset.mem_insert_self _ _)⟩

/-- par 6.3: `c₁ ≈ c₁'` on `emp`, and beside `c₂` one has an exit and the other has none.  So
agreement in every fixed frame is not kept by `par` when both threads inhale. -/
theorem par_not_congr {l m : 𝔸} (hlm : l ≠ m) {u : Heap 𝔸} (hl : l ∉ u.dom) (hm : m ∉ u.dom)
    (D : Finset 𝔸) :
    (HM 𝔸).Agree (c1 l m) (c1' l m) {emp} ∧
      (HM 𝔸).PExits D (c1 l m) (c2 l m) (u.set l (Val.num 0)) ∅ () ()
        (u.set m (Val.num 0)) ∧
      ∀ B x y w', ¬ (HM 𝔸).PExits D (c1' l m) (c2 l m) (u.set l (Val.num 0)) B x y w' :=
  ⟨c1_agree l m, pool_c1_c2 hlm hl hm D, fun B x y w' => pool_c1'_c2 hlm u D B x y w'⟩

end SSA.InhalePar
