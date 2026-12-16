module

public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Std.HeapAlong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/HeapAlong.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## `read` and `write-same` -/

/-- `read` (`equations.md` 4.7), along frames: a read of a cell whose contents are known is the
contents. -/
theorem agreeNom_read {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸} (hv : h.val l = some v)
    (n : Finset 𝔸) :
    (model 𝔸).Mt.AgreeNom n ((model 𝔸).act SEOp.read l) (Tree.ret v) h :=
  proof_agreeNom_read hv n

/-- `write-same` (`equations.md` 4.7), along frames: a write of what the cell holds does
nothing. -/
theorem agreeNom_write_same {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸} (hv : h.val l = some v)
    (n : Finset 𝔸) :
    (model 𝔸).Mt.AgreeNom n ((model 𝔸).act SEOp.write (l, v)) (Tree.ret PUnit.unit) h :=
  proof_agreeNom_write_same hv n

/-! ## `free-exhale` and `read-observe` -/

/-- `free-exhale` (`equations.md` 4.8), along frames: `free(l)` is `exhale (l ↦ −)`.  The two
have the same steps. -/
theorem agreeNom_free_exhale (l : 𝔸) (n : Finset 𝔸) (h : Heap 𝔸) :
    (model 𝔸).Mt.AgreeNom n ((model 𝔸).act SEOp.free l)
      ((model 𝔸).exhale .unit (ptAnyF l)) h :=
  proof_agreeNom_free_exhale l n h

/-- `read-observe` (`equations.md` 4.8), along frames: `read(l)` is `observe (x. l ↦ x)`.  The
two have the same steps. -/
theorem agreeNom_read_observe (l : 𝔸) (n : Finset 𝔸) (h : Heap 𝔸) :
    (model 𝔸).Mt.AgreeNom n ((model 𝔸).act SEOp.read l)
      ((model 𝔸).observe (.base .val) (ptValF l)) h :=
  proof_agreeNom_read_observe l n h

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
      (Tree.bind ((model 𝔸).act SEOp.alloc v) fun x => (model 𝔸).act SEOp.free x)
      (Tree.ret PUnit.unit) h :=
  proof_agreeNom_alloc_free hh

/-! ## `write-write` -/

/-- `write-write` (`equations.md` 4.7), along frames, from a part that has the cell: of two
writes to a cell the first is lost. -/
theorem agreeNom_write_write {l : 𝔸} {v v' : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸}
    (hl : l ∈ h.dom) (hh : supp h ⊆ n) (hv' : supp v' ⊆ n) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).act SEOp.write (l, v)) fun _ => (model 𝔸).act SEOp.write (l, v'))
      ((model 𝔸).act SEOp.write (l, v')) h :=
  proof_agreeNom_write_write hl hh hv'

/-! ## `write-free` -/

variable {X : Type} [Nominal 𝔸 X]

/-- From a part without the cell, `free(l)` has no step beside a frame: it refines every
tree. -/
theorem refNom_free_stuck {l : 𝔸} {h : Heap 𝔸} {n : Finset 𝔸} (hl : l ∉ h.dom) (hln : l ∈ n)
    (hh : supp h ⊆ n) (k : PUnit → (model 𝔸).T X) (c' : (model 𝔸).T X) :
    (model 𝔸).Mt.RefNom n (Tree.bind (freeT l) k) c' h :=
  proof_refNom_free_stuck hl hln hh k c'

/-- From a part without the cell, `exhale (l ↦ −)` has no step beside a frame. -/
theorem refNom_exhale_stuck {l : 𝔸} {h : Heap 𝔸} {n : Finset 𝔸} (hl : l ∉ h.dom) (hln : l ∈ n)
    (hh : supp h ⊆ n) (k : PUnit → (model 𝔸).T X) (c' : (model 𝔸).T X) :
    (model 𝔸).Mt.RefNom n (Tree.bind (exhaleAnyT l) k) c' h :=
  proof_refNom_exhale_stuck hl hln hh k c'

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
      (Tree.bind ((model 𝔸).act SEOp.write (l, v)) fun _ => (model 𝔸).act SEOp.free l)
      ((model 𝔸).act SEOp.free l) h :=
  proof_agreeNom_write_free hln hv hh

/-! ## `alloc-write` -/

/-- `alloc-write` (`equations.md` 4.7), along frames: a write to a new cell is an allocation
with the value written. -/
theorem agreeNom_alloc_write {v v' : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hv : supp v ⊆ n)
    (hv' : supp v' ⊆ n) (hh : supp h ⊆ n) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).act SEOp.alloc v) fun x =>
        Tree.bind ((model 𝔸).act SEOp.write (x, v')) fun _ => Tree.ret x)
      ((model 𝔸).act SEOp.alloc v') h :=
  proof_agreeNom_alloc_write hv hv' hh

/-! ## `alloc-new` -/

/-- `alloc-new` (`equations.md` 4.8), along frames: an allocation is a new name and an `inhale`
of the cell at it. -/
theorem agreeNom_alloc_new {v : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hv : supp v ⊆ n)
    (hh : supp h ⊆ n) :
    (model 𝔸).Mt.AgreeNom n ((model 𝔸).act SEOp.alloc v)
      (Tree.bind (model 𝔸).new fun x =>
        Tree.bind ((model 𝔸).inhale .unit (ptF x v)) fun _ => Tree.ret x) h :=
  proof_agreeNom_alloc_new hv hh

/-! ## `write-havoc` and `havoc-free` -/

theorem havocT_eq (l : 𝔸) :
    (model 𝔸).havocT (ptAnyF l) = Tree.bind (exhaleAnyT l) fun _ => inhaleAnyT l := rfl

theorem supports_writeT {l : 𝔸} {v : Val 𝔸} {n : Finset 𝔸} (hl : l ∈ n) (hv : supp v ⊆ n) :
    Supports (↑n : Set 𝔸) (writeT l v) :=
  proof_supports_writeT hl hv

theorem supports_freeT {l : 𝔸} {n : Finset 𝔸} (hl : l ∈ n) :
    Supports (↑n : Set 𝔸) (freeT l) :=
  proof_supports_freeT hl

theorem supports_exhaleAnyT {l : 𝔸} {n : Finset 𝔸} (hl : l ∈ n) :
    Supports (↑n : Set 𝔸) (exhaleAnyT l) :=
  proof_supports_exhaleAnyT hl

theorem supports_inhaleAnyT {l : 𝔸} {n : Finset 𝔸} (hl : l ∈ n) :
    Supports (↑n : Set 𝔸) (inhaleAnyT l) :=
  proof_supports_inhaleAnyT hl

/-- `write-havoc` (`equations.md` 4.8), along frames: a write to a cell that is havocked is
lost.  From `write-free` and `free-exhale`. -/
theorem agreeNom_write_havoc {l : 𝔸} {v : Val 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hln : l ∈ n)
    (hv : supp v ⊆ n) (hh : supp h ⊆ n) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).act SEOp.write (l, v)) fun _ => (model 𝔸).havocT (ptAnyF l))
      ((model 𝔸).havocT (ptAnyF l)) h :=
  proof_agreeNom_write_havoc hln hv hh

/-- `havoc-free` (`equations.md` 4.8), along frames: a havoc of a cell that is freed is lost.
From `free-exhale` and `agreeNom_havoc_exhale`; from a part without the cell neither side has a
step. -/
theorem agreeNom_havoc_free {l : 𝔸} {n : Finset 𝔸} {h : Heap 𝔸} (hln : l ∈ n)
    (hh : supp h ⊆ n) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).havocT (ptAnyF l)) fun _ => (model 𝔸).act SEOp.free l)
      ((model 𝔸).act SEOp.free l) h :=
  proof_agreeNom_havoc_free hln hh

/-! ## `commute` -/

theorem read_nonempty {l : 𝔸} {w : Heap 𝔸} {O : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))}
    (h : (mach 𝔸).step ⟨SEOp.read, l⟩ w = some O) : O.Nonempty :=
  proof_read_nonempty h

theorem write_nonempty {l : 𝔸} {v : Val 𝔸} {w : Heap 𝔸} {O : Set (Res 𝔸 (PUnit × Heap 𝔸))}
    (h : (mach 𝔸).step ⟨SEOp.write, (l, v)⟩ w = some O) : O.Nonempty :=
  proof_write_nonempty h

theorem alloc_nonempty {v : Val 𝔸} {w : Heap 𝔸} {O : Set (Res 𝔸 (𝔸 × Heap 𝔸))}
    (h : (mach 𝔸).step ⟨SEOp.alloc, v⟩ w = some O) : O.Nonempty :=
  proof_alloc_nonempty h

theorem free_nonempty {l : 𝔸} {w : Heap 𝔸} {O : Set (Res 𝔸 (PUnit × Heap 𝔸))}
    (h : (mach 𝔸).step ⟨SEOp.free, l⟩ w = some O) : O.Nonempty :=
  proof_free_nonempty h

theorem ch_nonempty {t : PUnit} {w : Heap 𝔸} {O : Set (Res 𝔸 ((PUnit ⊕ PUnit) × Heap 𝔸))}
    (h : (mach 𝔸).step ⟨SEOp.ch, t⟩ w = some O) : O.Nonempty :=
  proof_ch_nonempty h

/-- An action of the standard model is never blocked: where it does not fault it has an
outcome. -/
theorem step_nonempty (a : (asig 𝔸).Act) {w : Heap 𝔸}
    {O : Set (Res 𝔸 ((asig 𝔸).Ret a.kind × Heap 𝔸))} (h : (mach 𝔸).step a w = some O) :
    O.Nonempty :=
  proof_step_nonempty a h

theorem read_ne_none_of {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸} (hv : h.val l = some v) :
    (mach 𝔸).step ⟨SEOp.read, l⟩ h ≠ none := by
  rw [step_read, hv]
  exact Option.some_ne_none _

theorem write_ne_none_of {l : 𝔸} {h : Heap 𝔸} (hl : l ∈ h.dom) (v : Val 𝔸) :
    (mach 𝔸).step ⟨SEOp.write, (l, v)⟩ h ≠ none := by
  rw [step_write, ite_eq_left hl]
  exact Option.some_ne_none _

theorem alloc_ne_none (v : Val 𝔸) (h : Heap 𝔸) : (mach 𝔸).step ⟨SEOp.alloc, v⟩ h ≠ none := by
  rw [step_alloc]
  exact Option.some_ne_none _

theorem free_ne_none_of {l : 𝔸} {h : Heap 𝔸} (hl : l ∈ h.dom) :
    (mach 𝔸).step ⟨SEOp.free, l⟩ h ≠ none := by
  rw [step_free, ite_eq_left hl]
  exact Option.some_ne_none _

/-- `commute` (`equations.md` 4.7, and `commute-local` of 4.12), along frames, for two actions of
the standard model: from a part that has two separate parts, from each of which one of the
actions does not fault, they can be done in either order.  It is the instance of
`agreeNom_commute_local`: every action of the standard model is local and is never blocked. -/
theorem agreeNom_commute {Z : Type} [Nominal 𝔸 Z] (a b : (asig 𝔸).Act)
    {f : (asig 𝔸).R a → (asig 𝔸).R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {n : Finset 𝔸}
    {h h_a h_b hab r : Heap 𝔸} (hsa : supp a ⊆ n) (hsb : supp b ⊆ n) (hh : supp h ⊆ n)
    (h0a : (mach 𝔸).step a h_a ≠ none) (h0b : (mach 𝔸).step b h_b ≠ none)
    (jab : Join h_a h_b hab) (jr : Join hab r h) :
    (model 𝔸).Mt.AgreeNom n
      (Tree.bind ((model 𝔸).act a.kind a.arg) fun x =>
        Tree.bind ((model 𝔸).act b.kind b.arg) fun y => Tree.ret (f x y))
      (Tree.bind ((model 𝔸).act b.kind b.arg) fun y =>
        Tree.bind ((model 𝔸).act a.kind a.arg) fun x => Tree.ret (f x y)) h :=
  proof_agreeNom_commute a b hf hsa hsb hh h0a h0b jab jr

end Std

end SSA
