module

public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.HeapMachine.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/HeapMachine.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸]

namespace Heap

theorem smul_set (π : FinPerm 𝔸) (h : Heap 𝔸) (l : 𝔸) (v : Val 𝔸) :
    π • h.set l v = (π • h).set (π l) (π • v) :=
  proof_smul_set π h l v

@[simp] theorem erase_dom (h : Heap 𝔸) (l : 𝔸) : (h.erase l).dom = h.dom.erase l :=
  proof_erase_dom h l

theorem erase_val (h : Heap 𝔸) (l : 𝔸) (a : 𝔸) :
    (h.erase l).val a = if a = l then none else h.val a :=
  proof_erase_val h l a

theorem smul_erase (π : FinPerm 𝔸) (h : Heap 𝔸) (l : 𝔸) :
    π • h.erase l = (π • h).erase (π l) :=
  proof_smul_erase π h l

theorem union_val (h g : Heap 𝔸) (a : 𝔸) : (union h g).val a = (h.val a).or (g.val a) :=
  proof_union_val h g a

@[simp] theorem union_dom (h g : Heap 𝔸) : (union h g).dom = h.dom ∪ g.dom :=
  proof_union_dom h g

theorem union_val_left {h : Heap 𝔸} {a : 𝔸} {v : Val 𝔸} (e : h.val a = some v) (g : Heap 𝔸) :
    (union h g).val a = some v :=
  proof_union_val_left e g

theorem set_union (h g : Heap 𝔸) (l : 𝔸) (v : Val 𝔸) :
    (union h g).set l v = union (h.set l v) g :=
  proof_set_union h g l v

theorem join_set {h g w : Heap 𝔸} (hj : Join h g w) {b : 𝔸} (hb : b ∉ g.dom) (v : Val 𝔸) :
    Join (h.set b v) g (w.set b v) :=
  proof_join_set hj hb v

theorem join_val {h g w : Heap 𝔸} (hj : Join h g w) {l : 𝔸} {v : Val 𝔸} (e : h.val l = some v) :
    w.val l = some v :=
  proof_join_val hj e

theorem join_dom {h g w : Heap 𝔸} (hj : Join h g w) : w.dom = h.dom ∪ g.dom :=
  proof_join_dom hj

theorem not_mem_right {h g w : Heap 𝔸} (hj : Join h g w) {l : 𝔸} (hl : l ∈ h.dom) : l ∉ g.dom :=
  proof_not_mem_right hj hl

theorem join_erase {h g w : Heap 𝔸} (hj : Join h g w) {l : 𝔸} (hl : l ∈ h.dom) :
    Join (h.erase l) g (w.erase l) :=
  proof_join_erase hj hl

theorem single_val (l : 𝔸) (v : Val 𝔸) (a : 𝔸) :
    (single l v).val a = if a = l then some v else none :=
  proof_single_val l v a

@[simp] theorem single_dom (l : 𝔸) (v : Val 𝔸) : (single l v).dom = {l} :=
  proof_single_dom l v

theorem erase_set {h : Heap 𝔸} {l : 𝔸} (hl : l ∉ h.dom) (v : Val 𝔸) : (h.set l v).erase l = h :=
  proof_erase_set hl v

theorem set_comm (h : Heap 𝔸) {l m : 𝔸} (hlm : l ≠ m) (v v' : Val 𝔸) :
    (h.set l v).set m v' = (h.set m v').set l v :=
  proof_set_comm h hlm v v'

omit [DecidableEq 𝔸] in
theorem smul_empty (π : FinPerm 𝔸) : π • (Heap.empty : Heap 𝔸) = Heap.empty :=
  ext_val (funext fun _ => rfl)

theorem smul_single (π : FinPerm 𝔸) (l : 𝔸) (v : Val 𝔸) :
    π • single l v = single (π l) (π • v) := by
  unfold single
  rw [smul_set, smul_empty]

/-- A cell that is new to a heap is a part of the heap with it. -/
theorem join_single {h : Heap 𝔸} {l : 𝔸} (hl : l ∉ h.dom) (v : Val 𝔸) :
    Join h (single l v) (h.set l v) :=
  proof_join_single hl v

variable [Infinite 𝔸]

theorem supp_single (l : 𝔸) (v : Val 𝔸) :
    supp (𝔸 := 𝔸) (single l v) = insert l (supp v) :=
  proof_supp_single l v

/-- The names of a heap with a cell that is new to it. -/
theorem supp_set_fresh {h : Heap 𝔸} {l : 𝔸} (hl : l ∉ h.dom) (v : Val 𝔸) :
    supp (𝔸 := 𝔸) (h.set l v) = supp h ∪ insert l (supp v) :=
  proof_supp_set_fresh hl v

theorem supp_set_subset (h : Heap 𝔸) (l : 𝔸) (v : Val 𝔸) :
    supp (𝔸 := 𝔸) (h.set l v) ⊆ insert l (supp h ∪ supp v) :=
  proof_supp_set_subset h l v

theorem supp_erase_subset (h : Heap 𝔸) (l : 𝔸) : supp (𝔸 := 𝔸) (h.erase l) ⊆ supp h :=
  proof_supp_erase_subset h l

end Heap

open Heap

variable [Infinite 𝔸]

/-! ## Names -/

theorem supp_tick (v : Tick) : supp (𝔸 := 𝔸) v = ∅ :=
  proof_supp_tick v

theorem supp_bool (v : Bool) : supp (𝔸 := 𝔸) v = ∅ :=
  proof_supp_bool v

/-! ## The steps -/

theorem step_read (l : 𝔸) (w : Heap 𝔸) :
    (heapMachine 𝔸).step ⟨HKind.read, l⟩ w =
      (w.val l).map fun v => ({Res.mk ∅ (v, w)} : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))) :=
  proof_step_read l w

theorem step_write (l : 𝔸) (v : Val 𝔸) (w : Heap 𝔸) :
    (heapMachine 𝔸).step ⟨HKind.write, (l, v)⟩ w =
      if l ∈ w.dom then some ({Res.mk ∅ (Tick.tick, w.set l v)} : Set (Res 𝔸 (Tick × Heap 𝔸)))
      else none :=
  proof_step_write l v w

theorem step_alloc (v : Val 𝔸) (w : Heap 𝔸) :
    (heapMachine 𝔸).step ⟨HKind.alloc, v⟩ w =
      some ({o | ∃ l, l ∉ supp (𝔸 := 𝔸) w ∧ l ∉ supp (𝔸 := 𝔸) v ∧
        o = Res.mk {l} (l, w.set l v)} : Set (Res 𝔸 (𝔸 × Heap 𝔸))) :=
  proof_step_alloc v w

theorem step_free (l : 𝔸) (w : Heap 𝔸) :
    (heapMachine 𝔸).step ⟨HKind.free, l⟩ w =
      if l ∈ w.dom then some ({Res.mk ∅ (Tick.tick, w.erase l)} : Set (Res 𝔸 (Tick × Heap 𝔸)))
      else none :=
  proof_step_free l w

theorem step_ch (t : Tick) (w : Heap 𝔸) :
    (heapMachine 𝔸).step ⟨HKind.ch, t⟩ w =
      some ({o | o = Res.mk ∅ (true, w) ∨ o = Res.mk ∅ (false, w)} :
        Set (Res 𝔸 (Bool × Heap 𝔸))) :=
  proof_step_ch t w

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem smul_mem_dom {π : FinPerm 𝔸} {l : 𝔸} {w : Heap 𝔸} : π l ∈ (π • w).dom ↔ l ∈ w.dom :=
  proof_smul_mem_dom

/-- The machine on heaps is equivariant. -/
theorem heap_equivariant : (heapMachine 𝔸).Equivariant :=
  proof_heap_equivariant

/-- The machine on heaps invents no name: (I8). -/
theorem heap_noInvent : (heapMachine 𝔸).NoInvent :=
  proof_heap_noInvent

/-! ## Every action is local: (I9) -/

theorem read_ne_none {l : 𝔸} {h : Heap 𝔸} (h0 : (heapMachine 𝔸).step ⟨HKind.read, l⟩ h ≠ none) :
    ∃ v, h.val l = some v :=
  proof_read_ne_none h0

theorem read_mem {l : 𝔸} {w w' : Heap 𝔸} {v b : Val 𝔸} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))} (e : w.val l = some v)
    (hstep : (heapMachine 𝔸).step ⟨HKind.read, l⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ b = v ∧ w' = w :=
  proof_read_mem e hstep hmem hsub

theorem localAct_read (l : 𝔸) : (heapMachine 𝔸).LocalAct ⟨HKind.read, l⟩ :=
  proof_localAct_read l

theorem write_ne_none {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸}
    (h0 : (heapMachine 𝔸).step ⟨HKind.write, (l, v)⟩ h ≠ none) : l ∈ h.dom :=
  proof_write_ne_none h0

theorem write_mem {l : 𝔸} {w w' : Heap 𝔸} {v : Val 𝔸} {b : Tick} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (Tick × Heap 𝔸))} (hl : l ∈ w.dom)
    (hstep : (heapMachine 𝔸).step ⟨HKind.write, (l, v)⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ b = Tick.tick ∧ w' = w.set l v :=
  proof_write_mem hl hstep hmem hsub

omit [Infinite 𝔸] in
theorem mem_dom_left {h g w : Heap 𝔸} (hj : Join h g w) {l : 𝔸} (hl : l ∈ h.dom) : l ∈ w.dom :=
  proof_mem_dom_left hj hl

theorem localAct_write (l : 𝔸) (v : Val 𝔸) : (heapMachine 𝔸).LocalAct ⟨HKind.write, (l, v)⟩ :=
  proof_localAct_write l v

/-- What an outcome of `alloc` is: the name is new to the heap and to the value. -/
theorem alloc_mem {w w' : Heap 𝔸} {v : Val 𝔸} {b : 𝔸} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (𝔸 × Heap 𝔸))}
    (hstep : (heapMachine 𝔸).step ⟨HKind.alloc, v⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) (hdv : Disjoint B (supp v)) (hdw : Disjoint B (supp w)) :
    B = {b} ∧ b ∉ supp w ∧ b ∉ supp v ∧ w' = w.set b v :=
  proof_alloc_mem hstep hmem hsub hdv hdw

theorem supp_alloc (v : Val 𝔸) :
    supp (𝔸 := 𝔸) (⟨HKind.alloc, v⟩ : (heapSig 𝔸).Act) = supp v :=
  proof_supp_alloc v

theorem localAct_alloc (v : Val 𝔸) : (heapMachine 𝔸).LocalAct ⟨HKind.alloc, v⟩ :=
  proof_localAct_alloc v

theorem free_ne_none {l : 𝔸} {h : Heap 𝔸}
    (h0 : (heapMachine 𝔸).step ⟨HKind.free, l⟩ h ≠ none) : l ∈ h.dom :=
  proof_free_ne_none h0

theorem free_mem {l : 𝔸} {w w' : Heap 𝔸} {b : Tick} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (Tick × Heap 𝔸))} (hl : l ∈ w.dom)
    (hstep : (heapMachine 𝔸).step ⟨HKind.free, l⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ b = Tick.tick ∧ w' = w.erase l :=
  proof_free_mem hl hstep hmem hsub

theorem localAct_free (l : 𝔸) : (heapMachine 𝔸).LocalAct ⟨HKind.free, l⟩ :=
  proof_localAct_free l

/-- Every action of the machine on heaps is local: (I9). -/
theorem heap_localAct : ∀ a : (heapSig 𝔸).Act, (heapMachine 𝔸).LocalAct a :=
  proof_heap_localAct

/-- The rule of `par` for the machine on heaps: no hypothesis is left on the machine. -/
theorem heap_par {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {c₁ : Tree (heapSig 𝔸).R X}
    {c₂ : Tree (heapSig 𝔸).R Y} {P₁ P₂ : Set (Heap 𝔸)} {Q₁ : Set (X × Heap 𝔸)}
    {Q₂ : Set (Y × Heap 𝔸)} (t₁ : (heapMachine 𝔸).Thread (fun _ => True) c₁ P₁ Q₁)
    (t₂ : (heapMachine 𝔸).Thread (fun _ => True) c₂ P₂ Q₂) :
    (heapMachine 𝔸).Thread (fun _ => True) (heapSched.inter c₁ c₂) (star P₁ P₂)
      (Machine.parPost 𝔸 Q₁ Q₂) :=
  Machine.Thread.inter heapSched heap_equivariant Heap.w1
    (fun a _ => (heap_localAct a).persAct) trivial t₁ t₂

/-! ## With ghost steps -/

section Ghost

variable {Srt : Type} {El : Srt → Type} [∀ s, Nominal 𝔸 (El s)]

/-- The rule of `par` for the machine on heaps with ghost steps.  The actions of a thread are
those of a typed term, and the choice. -/
theorem heap_par_ghost {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {c₁ : Tree (ghostSig 𝔸 (heapSig 𝔸) El (Heap 𝔸)).R X}
    {c₂ : Tree (ghostSig 𝔸 (heapSig 𝔸) El (Heap 𝔸)).R Y} {P₁ P₂ : Set (Heap 𝔸)}
    {Q₁ : Set (X × Heap 𝔸)} {Q₂ : Set (Y × Heap 𝔸)}
    (t₁ : ((heapMachine 𝔸).withGhost El).Thread
      (fun a => Machine.GAct El (heapMachine 𝔸) a ∨ a = (heapSched.ghost El).ch) c₁ P₁ Q₁)
    (t₂ : ((heapMachine 𝔸).withGhost El).Thread
      (fun a => Machine.GAct El (heapMachine 𝔸) a ∨ a = (heapSched.ghost El).ch) c₂ P₂ Q₂) :
    ((heapMachine 𝔸).withGhost El).Thread
      (fun a => Machine.GAct El (heapMachine 𝔸) a ∨ a = (heapSched.ghost El).ch)
      ((heapSched.ghost El).inter c₁ c₂) (star P₁ P₂) (Machine.parPost 𝔸 Q₁ Q₂) :=
  Machine.Thread.inter (heapSched.ghost El) (Machine.withGhost_equivariant heap_equivariant)
    Heap.w1
    (fun a h => (heapSched.ghost El).ghost_persAct Heap.w1 a h) (Or.inr rfl) t₁ t₂

end Ghost

theorem supp_unit (u : Unit) : supp (𝔸 := 𝔸) u = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun _ _ => rfl)

/-- The assertion `l ↦ n`, as a family at the sort with one element. -/
def ptFam (l : 𝔸) (n : ℕ) : Fam 𝔸 Unit (Heap 𝔸) where
  sat := fun _ => {Heap.single l (Val.num n)}
  fs := ⟨{l}, fun π hπ _ => by
    show π • ({Heap.single l (Val.num n)} : Set (Heap 𝔸)) = {Heap.single l (Val.num n)}
    rw [Set.smul_set_singleton, Heap.smul_single, hπ l (by simp)]
    rfl⟩

end SSA
