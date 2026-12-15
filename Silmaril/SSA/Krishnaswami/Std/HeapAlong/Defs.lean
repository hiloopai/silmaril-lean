module

public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlongLocal.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/HeapAlong.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The heap rules, along frames, at the standard model (notes/concurrent/theorems.md (A5))

The heap rules of `equations.md` 4.7 and 4.8 at the machine of threads `(model 𝔸).Mt` of the
standard model, as `AgreeNom` between small trees of `(model 𝔸).act`, `(model 𝔸).inhale`,
`(model 𝔸).exhale`, `(model 𝔸).observe` and `(model 𝔸).new`.  Each is an instance of a lemma
about any machine (`Par/GhostAlong*.lean`); what is proved here is about the steps of heaps.

Rules of 4.7:

* `agreeNom_read`: `read`, from a part that has the cell with the value.
* `agreeNom_write_same`: `write-same`, from such a part.
* `agreeNom_write_write`: `write-write`, from a part that has the cell.
* `agreeNom_alloc_write`: `alloc-write`.
* `agreeNom_alloc_free`: `alloc-free`.
* `agreeNom_write_free`: `write-free`.
* `agreeNom_commute`: `commute`, for two actions and two separate parts of the part, from each
  of which one of them does not fault.

Rules of 4.8:

* `agreeNom_alloc_new`: `alloc-new`.
* `agreeNom_free_exhale`: `free-exhale`.
* `agreeNom_read_observe`: `read-observe`.
* `agreeNom_write_havoc`: `write-havoc`.
* `agreeNom_havoc_free`: `havoc-free`.

`write-write` is false along frames from a part that does not have the cell, when the two
values differ.  Take the part `emp` and an environment with one state and no move, whose frame
is the cell `l` with `v'`.  Then `write(l, v')` has a step that leaves the frame as it is, and it
exits; the step of `write(l, v)` changes the frame, so `write(l, v); write(l, v')` has no run.
The other rules that write or free a cell hold from every part: from a part without the cell,
both sides exit nowhere, and show only what the environment shows alone.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The trees -/

theorem act_read (l : 𝔸) : (model 𝔸).act SEOp.read l = Tree.op (readA l) := rfl

theorem act_write (l : 𝔸) (v : Val 𝔸) :
    (model 𝔸).act SEOp.write (l, v) = Tree.op (writeA l v) := rfl

theorem act_alloc (v : Val 𝔸) : (model 𝔸).act SEOp.alloc v = Tree.op (allocA v) := rfl

theorem act_free (l : 𝔸) : (model 𝔸).act SEOp.free l = Tree.op (freeA l) := rfl

theorem inhale_eq (A : sig.Ty) (𝓟 : Fam 𝔸 ((model 𝔸).ty A) (Heap 𝔸)) :
    (model 𝔸).inhale A 𝓟 = Tree.op (inhaleA A 𝓟) := rfl

theorem exhale_eq (A : sig.Ty) (𝓟 : Fam 𝔸 ((model 𝔸).ty A) (Heap 𝔸)) :
    (model 𝔸).exhale A 𝓟 = Tree.op (exhaleA A 𝓟) := rfl

theorem observe_eq (A : sig.Ty) (𝓟 : Fam 𝔸 ((model 𝔸).ty A) (Heap 𝔸)) :
    (model 𝔸).observe A 𝓟 = Tree.op (observeA A 𝓟) := rfl

theorem new_eq : (model 𝔸).new = Tree.op (newA' 𝔸) := rfl

/-- `read(l)`, as a tree whose results are values. -/
noncomputable abbrev readT (l : 𝔸) : (model 𝔸).T (Val 𝔸) := Tree.op (readA l)

/-- `write(l, v)` -/
noncomputable abbrev writeT (l : 𝔸) (v : Val 𝔸) : (model 𝔸).T PUnit := Tree.op (writeA l v)

/-- `alloc(v)`, as a tree whose results are names. -/
noncomputable abbrev allocT (v : Val 𝔸) : (model 𝔸).T 𝔸 := Tree.op (allocA v)

/-- `free(l)` -/
noncomputable abbrev freeT (l : 𝔸) : (model 𝔸).T PUnit := Tree.op (freeA l)

/-- `exhale (l ↦ −)` -/
noncomputable abbrev exhaleAnyT (l : 𝔸) : (model 𝔸).T PUnit :=
  Tree.op (exhaleA .unit (ptAnyF l))

/-- `inhale (l ↦ −)` -/
noncomputable abbrev inhaleAnyT (l : 𝔸) : (model 𝔸).T PUnit :=
  Tree.op (inhaleA .unit (ptAnyF l))

/-- `inhale (l ↦ v)` -/
noncomputable abbrev inhalePtT (l : 𝔸) (v : Val 𝔸) : (model 𝔸).T PUnit :=
  Tree.op (inhaleA .unit (ptF l v))

/-- `observe (x. l ↦ x)`, as a tree whose results are values. -/
noncomputable abbrev observeValT (l : 𝔸) : (model 𝔸).T (Val 𝔸) :=
  Tree.op (observeA (.base .val) (ptValF l))

variable (𝔸) in
/-- `new`, as a tree whose results are names. -/
noncomputable abbrev newT' : (model 𝔸).T 𝔸 := Tree.op (newA' 𝔸)

/-- A tree whose result is not looked at. -/
theorem bind_unit (t : (model 𝔸).T PUnit) : Tree.bind t (fun _ => Tree.ret PUnit.unit) = t :=
  Tree.bind_ret t

theorem funSupports_ret {Y : Type} [Nominal 𝔸 Y] (n : Finset 𝔸) :
    FunSupports (↑n : Set 𝔸) (Tree.ret : Y → (model 𝔸).T Y) :=
  fun π _ x => Tree.smul_ret π x

theorem supp_writeA_subset {l : 𝔸} {v : Val 𝔸} {n : Finset 𝔸} (hl : l ∈ n) (hv : supp v ⊆ n) :
    supp (𝔸 := 𝔸) (writeA l v) ⊆ n := by
  rw [supp_writeA]
  exact Finset.union_subset (Finset.singleton_subset_iff.2 hl) hv

theorem supp_freeA_subset {l : 𝔸} {n : Finset 𝔸} (hl : l ∈ n) :
    supp (𝔸 := 𝔸) (freeA l) ⊆ n := by
  rw [supp_freeA]
  exact Finset.singleton_subset_iff.2 hl

theorem supp_exhaleA_ptAny_subset {l : 𝔸} {n : Finset 𝔸} (hl : l ∈ n) :
    supp (𝔸 := 𝔸) (exhaleA .unit (ptAnyF l)) ⊆ n := by
  rw [ActSig.supp_act]
  exact (supp_ptAnyF l).trans (Finset.singleton_subset_iff.2 hl)

theorem supp_inhaleA_ptAny_subset {l : 𝔸} {n : Finset 𝔸} (hl : l ∈ n) :
    supp (𝔸 := 𝔸) (inhaleA .unit (ptAnyF l)) ⊆ n := by
  rw [ActSig.supp_act]
  exact (supp_ptAnyF l).trans (Finset.singleton_subset_iff.2 hl)

end Std

end SSA
