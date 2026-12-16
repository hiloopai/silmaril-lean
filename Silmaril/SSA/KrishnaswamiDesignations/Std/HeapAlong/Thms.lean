module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlong.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Std.HeapAlong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/HeapAlong.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## `read` and `write-same` -/

/-- `read` (`equations.md` 4.7), along frames: a read of a cell whose contents are known is the
contents. -/
theorem agreeNom_read {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸} (hv : h.val l = some v)
    (n : Finset 𝔸) :
    (model 𝔸).Mt.AgreeNom n ((model 𝔸).act SEOpD16.read l) (Tree.ret v) h :=
  proof_agreeNom_read hv n

/-- `write-same` (`equations.md` 4.7), along frames: a write of what the cell holds does
nothing. -/
theorem agreeNom_write_same {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸} (hv : h.val l = some v)
    (n : Finset 𝔸) :
    (model 𝔸).Mt.AgreeNom n ((model 𝔸).act SEOpD16.write (l, v)) (Tree.ret PUnit.unit) h :=
  proof_agreeNom_write_same hv n

/-! ## `alloc-free` -/

/-- An `alloc` and then a `free` of the cell returns. -/
theorem returns_alloc_free (v : Val 𝔸) (h : Heap 𝔸) :
    (model 𝔸).Mt.Returns h PUnit.unit 2
      (Tree.bind (allocT v) fun x : 𝔸 =>
        Tree.bind (freeT x) fun _ => Tree.ret PUnit.unit) h :=
  proof_returns_alloc_free v h

/-- `alloc-free` (`equations.md` 4.7), along frames: a cell that is allocated and freed at once
was never there. -/
theorem agreeNom_alloc_free {v : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hh : supp h ⊆ n) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).act SEOpD16.alloc v) fun x => (model 𝔸).act SEOpD16.free x)
      (Tree.ret PUnit.unit) h :=
  proof_agreeNom_alloc_free hh

/-! ## `write-write` -/

/-- `write-write` (`equations.md` 4.7), along frames, from a part that has the cell: of two
writes to a cell the first is lost. -/
theorem agreeNom_write_write {l : 𝔸} {v v' : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸}
    (hl : l ∈ h.dom) (hh : supp h ⊆ n) (hv' : supp v' ⊆ n) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).act SEOpD16.write (l, v)) fun _ => (model 𝔸).act SEOpD16.write (l, v'))
      ((model 𝔸).act SEOpD16.write (l, v')) h :=
  proof_agreeNom_write_write hl hh hv'

/-! ## `write-free` -/

variable {X : Type} [Nominal 𝔸 X]

/-- From a part without the cell, `free(l)` has no step beside a frame: it refines every
tree. -/
theorem refNom_free_stuck {l : 𝔸} {h : Heap 𝔸} {n : Finset 𝔸} (hl : l ∉ h.dom) (hln : l ∈ n)
    (hh : supp h ⊆ n) (k : PUnit → (model 𝔸).T X) (c' : (model 𝔸).T X) :
    (model 𝔸).Mt.RefNom n (Tree.bind (freeT l) k) c' h :=
  proof_refNom_free_stuck hl hln hh k c'

/-- From a part without the cell, a step of `write(l, v)` beside a frame is a write of what the
frame holds: it leaves the part as it is. -/
theorem write_stay {l : 𝔸} {v : Val 𝔸} {h g w w' h' : Heap 𝔸} {B : Finset 𝔸} {x : PUnit}
    (hl : l ∉ h.dom) (hj : Join h g w)
    (hs : (model 𝔸).Mt.Step (Tree.op (writeA l v)) w B (Tree.ret x) w') (hj' : Join h' g w') :
    B = ∅ ∧ h' = h :=
  proof_write_stay hl hj hs hj'

/-- `write-free` (`equations.md` 4.7), along frames: a write to a cell that is freed is lost. -/
theorem agreeNom_write_free {l : 𝔸} {v : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hln : l ∈ n)
    (hv : supp v ⊆ n) (hh : supp h ⊆ n) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).act SEOpD16.write (l, v)) fun _ => (model 𝔸).act SEOpD16.free l)
      ((model 𝔸).act SEOpD16.free l) h :=
  proof_agreeNom_write_free hln hv hh

/-! ## `alloc-write` -/

/-- `alloc-write` (`equations.md` 4.7), along frames: a write to a new cell is an allocation
with the value written. -/
theorem agreeNom_alloc_write {v v' : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hv : supp v ⊆ n)
    (hv' : supp v' ⊆ n) (hh : supp h ⊆ n) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).act SEOpD16.alloc v) fun x =>
        Tree.bind ((model 𝔸).act SEOpD16.write (x, v')) fun _ => Tree.ret x)
      ((model 𝔸).act SEOpD16.alloc v') h :=
  proof_agreeNom_alloc_write hv hv' hh

/-! ## The supports of the trees -/

theorem supports_writeT {l : 𝔸} {v : Val 𝔸} {n : Finset 𝔸} (hl : l ∈ n) (hv : supp v ⊆ n) :
    Supports (↑n : Set 𝔸) (writeT l v) :=
  Tree.supports_op ((supp_supports _).mono (Finset.coe_subset.2 (supp_writeA_subset hl hv)))

theorem supports_freeT {l : 𝔸} {n : Finset 𝔸} (hl : l ∈ n) :
    Supports (↑n : Set 𝔸) (freeT l) :=
  Tree.supports_op ((supp_supports _).mono (Finset.coe_subset.2 (supp_freeA_subset hl)))

/-- `commute` (`equations.md` 4.7, and `commute-local` of 4.12), along frames, for two actions of
the standard model: from a part that has two separate parts, from each of which one of the
actions does not fault, they can be done in either order.  It is the instance of
`agreeNom_commute_local`: every action of the standard model is local and is never blocked. -/
theorem agreeNom_commute {Z : Type} [Nominal 𝔸 Z] (a b : (asigD16 𝔸).Act)
    {f : (asigD16 𝔸).R a → (asigD16 𝔸).R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {n : Finset 𝔸}
    {h h_a h_b hab r : Heap 𝔸} (hsa : supp a ⊆ n) (hsb : supp b ⊆ n) (hh : supp h ⊆ n)
    (h0a : (machD16 𝔸).step a h_a ≠ none) (h0b : (machD16 𝔸).step b h_b ≠ none)
    (jab : Join h_a h_b hab) (jr : Join hab r h) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).act a.kind a.arg) fun x =>
        Tree.bind ((model 𝔸).act b.kind b.arg) fun y => Tree.ret (f x y))
      (Tree.bind ((model 𝔸).act b.kind b.arg) fun y =>
        Tree.bind ((model 𝔸).act a.kind a.arg) fun x => Tree.ret (f x y)) h :=
  proof_agreeNom_commute a b hf hsa hsb hh h0a h0b jab jr

end SC.Std

end SSA.Designated
