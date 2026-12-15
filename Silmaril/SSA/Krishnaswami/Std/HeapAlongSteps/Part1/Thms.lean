module

public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Std.HeapAlongSteps.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/HeapAlongSteps.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## Heaps -/

omit [Infinite 𝔸] in
/-- Writing what a cell holds changes nothing. -/
theorem set_eq_self {h : Heap 𝔸} {l : 𝔸} {v : Val 𝔸} (e : h.val l = some v) : h.set l v = h :=
  proof_set_eq_self e

omit [Infinite 𝔸] in
theorem set_set (h : Heap 𝔸) (l : 𝔸) (v v' : Val 𝔸) : (h.set l v).set l v' = h.set l v' :=
  proof_set_set h l v v'

omit [Infinite 𝔸] in
theorem erase_set_eq (h : Heap 𝔸) (l : 𝔸) (v : Val 𝔸) : (h.set l v).erase l = h.erase l :=
  proof_erase_set_eq h l v

omit [Infinite 𝔸] in
theorem set_erase {w : Heap 𝔸} {l : 𝔸} {v : Val 𝔸} (e : w.val l = some v) :
    (w.erase l).set l v = w :=
  proof_set_erase e

omit [Infinite 𝔸] in
/-- A heap that has the cell `l` is the rest and the cell. -/
theorem join_erase_single {w : Heap 𝔸} {l : 𝔸} {v : Val 𝔸} (e : w.val l = some v) :
    Join (w.erase l) (Heap.single l v) w :=
  proof_join_erase_single e

omit [Infinite 𝔸] in
/-- What is joined with one cell. -/
theorem of_join_single {w₀ w : Heap 𝔸} {l : 𝔸} {v : Val 𝔸}
    (hj : Join w₀ (Heap.single l v) w) :
    w.val l = some v ∧ l ∉ w₀.dom ∧ w = w₀.set l v ∧ w₀ = w.erase l :=
  proof_of_join_single hj

omit [Infinite 𝔸] in
/-- A heap with fewer cells has more room. -/
theorem room_of_dom_subset {h h₂ : Heap 𝔸} (hd : h₂.dom ⊆ h.dom) (g : Heap 𝔸) :
    (∃ w, Join h g w) → ∃ w, Join h₂ g w := fun ⟨_, hj⟩ =>
  ⟨_, Heap.join_iff.2 ⟨(Heap.join_iff.1 hj).1.mono_left hd, rfl⟩⟩

omit [Infinite 𝔸] in
/-- A cell of the whole that is not of the part is of the frame. -/
theorem mem_dom_right {h g w : Heap 𝔸} (hj : Join h g w) {l : 𝔸} (hl : l ∈ w.dom)
    (hlh : l ∉ h.dom) : l ∈ g.dom := by
  rw [Heap.join_dom hj, Finset.mem_union] at hl
  exact hl.resolve_left hlh

omit [Infinite 𝔸] in
theorem not_mem_dom_right {h g w : Heap 𝔸} (hj : Join h g w) {l : 𝔸} (hl : l ∉ w.dom) :
    l ∉ g.dom := fun hin => hl (by
  rw [Heap.join_dom hj]
  exact Finset.mem_union_right _ hin)

omit [Infinite 𝔸] in
theorem not_mem_dom_left {h g w : Heap 𝔸} (hj : Join h g w) {l : 𝔸} (hl : l ∉ w.dom) :
    l ∉ h.dom := fun hin => hl (SSA.mem_dom_left hj hin)

/-! ## The machine of threads -/

theorem mt_equivariant : (model 𝔸).Mt.Equivariant := Ref.Model.mt_equivariant equivariant

theorem mt_noInvent : (model 𝔸).Mt.NoInvent := Ref.Model.mt_noInvent noInvent Heap.w1

/-- The step of an action of the model, in the machine of threads. -/
theorem mt_step (f : SEOp) (v : (asig 𝔸).Arg f) (w : Heap 𝔸) :
    (model 𝔸).Mt.step ⟨.inl f, v⟩ w = (mach 𝔸).step ⟨f, v⟩ w :=
  proof_mt_step f v w

theorem supp_readA (l : 𝔸) : supp (𝔸 := 𝔸) (readA l) = {l} := by
  rw [ActSig.supp_act]
  exact supp_name l

theorem supp_freeA (l : 𝔸) : supp (𝔸 := 𝔸) (freeA l) = {l} := by
  rw [ActSig.supp_act]
  exact supp_name l

theorem supp_allocA (v : Val 𝔸) : supp (𝔸 := 𝔸) (allocA v) = supp v :=
  proof_supp_allocA v

theorem supp_writeA (l : 𝔸) (v : Val 𝔸) : supp (𝔸 := 𝔸) (writeA l v) = {l} ∪ supp v := by
  rw [ActSig.supp_act]
  exact (supp_prod l v).trans (by rw [supp_name])

/-! ## The steps of the heap actions -/

theorem step_read_iff {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : Val 𝔸} :
    (model 𝔸).Mt.Step (Tree.op (readA l)) w B (Tree.ret x) w' ↔
      w.val l = some x ∧ B = ∅ ∧ w' = w :=
  proof_step_read_iff

theorem step_write_iff {l : 𝔸} {v : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit} :
    (model 𝔸).Mt.Step (Tree.op (writeA l v)) w B (Tree.ret x) w' ↔
      l ∈ w.dom ∧ B = ∅ ∧ w' = w.set l v :=
  proof_step_write_iff

theorem step_alloc_iff {v : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : 𝔸} :
    (model 𝔸).Mt.Step (Tree.op (allocA v)) w B (Tree.ret x) w' ↔
      B = {x} ∧ x ∉ supp w ∧ x ∉ supp v ∧ w' = w.set x v :=
  proof_step_alloc_iff

theorem step_free_iff {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit} :
    (model 𝔸).Mt.Step (Tree.op (freeA l)) w B (Tree.ret x) w' ↔
      l ∈ w.dom ∧ B = ∅ ∧ w' = w.erase l :=
  proof_step_free_iff

omit [Infinite 𝔸] in
theorem smul_ptAny_set {π : FinPerm 𝔸} {l : 𝔸} (hl : π l = l) :
    π • {h : Heap 𝔸 | ∃ v, h = Heap.single l v} = {h | ∃ v, h = Heap.single l v} :=
  proof_smul_ptAny_set hl

/-- `l ↦ −`, at the type `1`. -/
def ptAnyF (l : 𝔸) : Fam 𝔸 ((model 𝔸).ty .unit) (Heap 𝔸) where
  sat _ := {h | ∃ v, h = Heap.single l v}
  fs := ⟨{l}, fun π hπ _ => smul_ptAny_set (hπ l (by simp))⟩

theorem smul_ptF (π : FinPerm 𝔸) (l : 𝔸) (v : Val 𝔸) : π • ptF l v = ptF (π l) (π • v) :=
  proof_smul_ptF π l v

theorem supp_ptF (l : 𝔸) (v : Val 𝔸) : supp (𝔸 := 𝔸) (ptF l v) ⊆ insert l (supp v) :=
  supp_subset fun π hπ => by
    rw [smul_ptF, hπ l (Finset.mem_insert_self _ _),
      smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_insert_of_mem ha)]

theorem supp_ptValF (l : 𝔸) : supp (𝔸 := 𝔸) (ptValF l) ⊆ {l} :=
  proof_supp_ptValF l

/-- The names of the cell are names of the family. -/
theorem supp_single_subset (l : 𝔸) (v : Val 𝔸) :
    supp (𝔸 := 𝔸) (Heap.single l v) ⊆ supp (ptF l v) :=
  proof_supp_single_subset l v

theorem ptAnyF_determinate (l : 𝔸) : (ptAnyF l).Determinate := by
  rintro w w₁ p₁ w₂ p₂ a₁ a₂ hj₁ hj₂ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
  exact ⟨rfl, (of_join_single hj₁).2.2.2.trans (of_join_single hj₂).2.2.2.symm⟩

theorem ptValF_functional (l : 𝔸) : (ptValF l).Functional :=
  proof_ptValF_functional l

/-! ## The steps of the ghost operations at one cell -/

theorem step_new_iff {w w' : Heap 𝔸} {B : Finset 𝔸} {x : 𝔸} :
    (model 𝔸).Mt.Step (Tree.op (newA' 𝔸)) w B (Tree.ret x) w' ↔
      B = {x} ∧ x ∉ supp w ∧ w' = w :=
  proof_step_new_iff

theorem step_inhale_pt_iff {l : 𝔸} {v : Val 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit} :
    (model 𝔸).Mt.Step (Tree.op (inhaleA .unit (ptF l v))) w B (Tree.ret x) w' ↔
      Join w (Heap.single l v) w' ∧ B = ∅ :=
  proof_step_inhale_pt_iff

theorem step_observe_ptVal_iff {l : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {x : Val 𝔸} :
    (model 𝔸).Mt.Step (Tree.op (observeA (.base .val) (ptValF l))) w B (Tree.ret x) w' ↔
      w.val l = some x ∧ B = ∅ ∧ w' = w :=
  proof_step_observe_ptVal_iff

end Std

end SSA
