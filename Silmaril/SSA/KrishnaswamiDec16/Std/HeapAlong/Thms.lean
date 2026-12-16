module

public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlong.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Std.HeapAlong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/HeapAlong.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## `read` and `write-same` -/

/-- `read` (`equations.md` 4.7), along frames: a read of a cell whose contents are known is the
contents. -/
theorem agreeNom_readD16 {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸} (hv : h.val l = some v)
    (n : Finset 𝔸) :
    (modelD16 𝔸).Mt.AgreeNom n ((modelD16 𝔸).act SEOpD16.read l) (Tree.ret v) h :=
  proof_agreeNom_readD16 hv n

/-- `write-same` (`equations.md` 4.7), along frames: a write of what the cell holds does
nothing. -/
theorem agreeNom_write_sameD16 {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸} (hv : h.val l = some v)
    (n : Finset 𝔸) :
    (modelD16 𝔸).Mt.AgreeNom n ((modelD16 𝔸).act SEOpD16.write (l, v)) (Tree.ret PUnit.unit) h :=
  proof_agreeNom_write_sameD16 hv n

/-! ## `alloc-free` -/

/-- An `alloc` and then a `free` of the cell returns. -/
theorem returns_alloc_freeD16 (v : Val 𝔸) (h : Heap 𝔸) :
    (modelD16 𝔸).Mt.Returns h PUnit.unit 2
      (Tree.bind (allocTD16 v) fun x : 𝔸 =>
        Tree.bind (freeTD16 x) fun _ => Tree.ret PUnit.unit) h :=
  proof_returns_alloc_freeD16 v h

/-- `alloc-free` (`equations.md` 4.7), along frames: a cell that is allocated and freed at once
was never there. -/
theorem agreeNom_alloc_freeD16 {v : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hh : supp h ⊆ n) :
    (modelD16 𝔸).Mt.AgreeNom n
      (Tree.bind ((modelD16 𝔸).act SEOpD16.alloc v) fun x => (modelD16 𝔸).act SEOpD16.free x)
      (Tree.ret PUnit.unit) h :=
  proof_agreeNom_alloc_freeD16 hh

/-! ## `write-write` -/

/-- `write-write` (`equations.md` 4.7), along frames, from a part that has the cell: of two
writes to a cell the first is lost. -/
theorem agreeNom_write_writeD16 {l : 𝔸} {v v' : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸}
    (hl : l ∈ h.dom) (hh : supp h ⊆ n) (hv' : supp v' ⊆ n) :
    (modelD16 𝔸).Mt.AgreeNom n
      (Tree.bind ((modelD16 𝔸).act SEOpD16.write (l, v)) fun _ => (modelD16 𝔸).act SEOpD16.write (l, v'))
      ((modelD16 𝔸).act SEOpD16.write (l, v')) h :=
  proof_agreeNom_write_writeD16 hl hh hv'

/-! ## `write-free` -/

variable {X : Type} [Nominal 𝔸 X]

/-- From a part without the cell, `free(l)` has no step beside a frame: it refines every
tree. -/
theorem refNom_free_stuckD16 {l : 𝔸} {h : Heap 𝔸} {n : Finset 𝔸} (hl : l ∉ h.dom) (hln : l ∈ n)
    (hh : supp h ⊆ n) (k : PUnit → (modelD16 𝔸).T X) (c' : (modelD16 𝔸).T X) :
    (modelD16 𝔸).Mt.RefNom n (Tree.bind (freeTD16 l) k) c' h :=
  proof_refNom_free_stuckD16 hl hln hh k c'

/-- From a part without the cell, a step of `write(l, v)` beside a frame is a write of what the
frame holds: it leaves the part as it is. -/
theorem write_stayD16 {l : 𝔸} {v : Val 𝔸} {h g w w' h' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit}
    (hl : l ∉ h.dom) (hj : Join h g w)
    (hs : (modelD16 𝔸).Mt.Step (Tree.op (writeAD16 l v)) w B (Tree.ret x) w') (hj' : Join h' g w') :
    B = ∅ ∧ h' = h :=
  proof_write_stayD16 hl hj hs hj'

/-- `write-free` (`equations.md` 4.7), along frames: a write to a cell that is freed is lost. -/
theorem agreeNom_write_freeD16 {l : 𝔸} {v : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hln : l ∈ n)
    (hv : supp v ⊆ n) (hh : supp h ⊆ n) :
    (modelD16 𝔸).Mt.AgreeNom n
      (Tree.bind ((modelD16 𝔸).act SEOpD16.write (l, v)) fun _ => (modelD16 𝔸).act SEOpD16.free l)
      ((modelD16 𝔸).act SEOpD16.free l) h :=
  proof_agreeNom_write_freeD16 hln hv hh

/-! ## `alloc-write` -/

/-- `alloc-write` (`equations.md` 4.7), along frames: a write to a new cell is an allocation
with the value written. -/
theorem agreeNom_alloc_writeD16 {v v' : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hv : supp v ⊆ n)
    (hv' : supp v' ⊆ n) (hh : supp h ⊆ n) :
    (modelD16 𝔸).Mt.AgreeNom n
      (Tree.bind ((modelD16 𝔸).act SEOpD16.alloc v) fun x =>
        Tree.bind ((modelD16 𝔸).act SEOpD16.write (x, v')) fun _ => Tree.ret x)
      ((modelD16 𝔸).act SEOpD16.alloc v') h :=
  proof_agreeNom_alloc_writeD16 hv hv' hh

/-! ## The supports of the trees -/

theorem supports_writeTD16 {l : 𝔸} {v : Val 𝔸} {n : Finset 𝔸} (hl : l ∈ n) (hv : supp v ⊆ n) :
    Supports (↑n : Set 𝔸) (writeTD16 l v) :=
  Tree.supports_op ((supp_supports _).mono (Finset.coe_subset.2 (supp_writeA_subsetD16 hl hv)))

theorem supports_freeTD16 {l : 𝔸} {n : Finset 𝔸} (hl : l ∈ n) :
    Supports (↑n : Set 𝔸) (freeTD16 l) :=
  Tree.supports_op ((supp_supports _).mono (Finset.coe_subset.2 (supp_freeA_subsetD16 hl)))

/-! ## `commute` -/

theorem read_nonemptyD16 {l : 𝔸} {w : Heap 𝔸} {O : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))}
    (h : (machD16 𝔸).step ⟨SEOpD16.read, l⟩ w = some O) : O.Nonempty :=
  proof_read_nonemptyD16 h

theorem write_nonemptyD16 {l : 𝔸} {v : Val 𝔸} {w : Heap 𝔸} {O : Set (Res 𝔸 (PUnit × Heap 𝔸))}
    (h : (machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ w = some O) : O.Nonempty :=
  proof_write_nonemptyD16 h

theorem alloc_nonemptyD16 {v : Val 𝔸} {w : Heap 𝔸} {O : Set (Res 𝔸 (𝔸 × Heap 𝔸))}
    (h : (machD16 𝔸).step ⟨SEOpD16.alloc, v⟩ w = some O) : O.Nonempty :=
  proof_alloc_nonemptyD16 h

theorem free_nonemptyD16 {l : 𝔸} {w : Heap 𝔸} {O : Set (Res 𝔸 (PUnit × Heap 𝔸))}
    (h : (machD16 𝔸).step ⟨SEOpD16.free, l⟩ w = some O) : O.Nonempty :=
  proof_free_nonemptyD16 h

theorem flip_nonempty {t : PUnit} {w : Heap 𝔸} {O : Set (Res 𝔸 ((PUnit ⊕ PUnit) × Heap 𝔸))}
    (h : (machD16 𝔸).step ⟨SEOpD16.flip, t⟩ w = some O) : O.Nonempty :=
  proof_flip_nonempty h

/-- An action of the standard model is never blocked: where it does not fault it has an
outcome. -/
theorem step_nonemptyD16 (a : (asigD16 𝔸).Act) {w : Heap 𝔸}
    {O : Set (Res 𝔸 ((asigD16 𝔸).Ret a.kind × Heap 𝔸))} (h : (machD16 𝔸).step a w = some O) :
    O.Nonempty :=
  proof_step_nonemptyD16 a h

theorem read_ne_none_ofD16 {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸} (hv : h.val l = some v) :
    (machD16 𝔸).step ⟨SEOpD16.read, l⟩ h ≠ none := by
  rw [step_readD16, hv]
  exact Option.some_ne_none _

theorem write_ne_none_ofD16 {l : 𝔸} {h : Heap 𝔸} (hl : l ∈ h.dom) (v : Val 𝔸) :
    (machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ h ≠ none := by
  rw [step_writeD16, ite_eq_left hl]
  exact Option.some_ne_none _

theorem alloc_ne_noneD16 (v : Val 𝔸) (h : Heap 𝔸) : (machD16 𝔸).step ⟨SEOpD16.alloc, v⟩ h ≠ none := by
  rw [step_allocD16]
  exact Option.some_ne_none _

theorem free_ne_none_ofD16 {l : 𝔸} {h : Heap 𝔸} (hl : l ∈ h.dom) :
    (machD16 𝔸).step ⟨SEOpD16.free, l⟩ h ≠ none := by
  rw [step_freeD16, ite_eq_left hl]
  exact Option.some_ne_none _

/-- `commute` (`equations.md` 4.7, and `commute-local` of 4.12), along frames, for two actions of
the standard model: from a part that has two separate parts, from each of which one of the
actions does not fault, they can be done in either order.  It is the instance of
`agreeNom_commute_local`: every action of the standard model is local and is never blocked. -/
theorem agreeNom_commuteD16 {Z : Type} [Nominal 𝔸 Z] (a b : (asigD16 𝔸).Act)
    {f : (asigD16 𝔸).R a → (asigD16 𝔸).R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {n : Finset 𝔸}
    {h h_a h_b hab r : Heap 𝔸} (hsa : supp a ⊆ n) (hsb : supp b ⊆ n) (hh : supp h ⊆ n)
    (h0a : (machD16 𝔸).step a h_a ≠ none) (h0b : (machD16 𝔸).step b h_b ≠ none)
    (jab : Join h_a h_b hab) (jr : Join hab r h) :
    (modelD16 𝔸).Mt.AgreeNom n
      (Tree.bind ((modelD16 𝔸).act a.kind a.arg) fun x =>
        Tree.bind ((modelD16 𝔸).act b.kind b.arg) fun y => Tree.ret (f x y))
      (Tree.bind ((modelD16 𝔸).act b.kind b.arg) fun y =>
        Tree.bind ((modelD16 𝔸).act a.kind a.arg) fun x => Tree.ret (f x y)) h :=
  proof_agreeNom_commuteD16 a b hf hsa hsb hh h0a h0b jab jr

end Std

end SSA
