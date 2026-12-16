module

public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlong.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms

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

/-! ## The trees -/

theorem act_read (l : 𝔸) : (model 𝔸).act SEOpD16.read l = Tree.op (readA l) := rfl

theorem act_write (l : 𝔸) (v : Val 𝔸) :
    (model 𝔸).act SEOpD16.write (l, v) = Tree.op (writeA l v) := rfl

theorem act_alloc (v : Val 𝔸) : (model 𝔸).act SEOpD16.alloc v = Tree.op (allocA v) := rfl

theorem act_free (l : 𝔸) : (model 𝔸).act SEOpD16.free l = Tree.op (freeA l) := rfl

/-- `read(l)`, as a tree whose results are values. -/
noncomputable abbrev readT (l : 𝔸) : (model 𝔸).T (Val 𝔸) := Tree.op (readA l)

/-- `write(l, v)` -/
noncomputable abbrev writeT (l : 𝔸) (v : Val 𝔸) : (model 𝔸).T PUnit := Tree.op (writeA l v)

/-- `alloc(v)`, as a tree whose results are names. -/
noncomputable abbrev allocT (v : Val 𝔸) : (model 𝔸).T 𝔸 := Tree.op (allocA v)

/-- `free(l)` -/
noncomputable abbrev freeT (l : 𝔸) : (model 𝔸).T PUnit := Tree.op (freeA l)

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

end SC.Std

end SSA.Designated
