module

public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Par.GhostAlong.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/HeapAlong.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The trees -/

theorem act_readD16 (l : 𝔸) : (modelD16 𝔸).act SEOpD16.read l = Tree.op (readAD16 l) := rfl

theorem act_writeD16 (l : 𝔸) (v : Val 𝔸) :
    (modelD16 𝔸).act SEOpD16.write (l, v) = Tree.op (writeAD16 l v) := rfl

theorem act_allocD16 (v : Val 𝔸) : (modelD16 𝔸).act SEOpD16.alloc v = Tree.op (allocAD16 v) := rfl

theorem act_freeD16 (l : 𝔸) : (modelD16 𝔸).act SEOpD16.free l = Tree.op (freeAD16 l) := rfl

/-- `read(l)`, as a tree whose results are values. -/
noncomputable abbrev readTD16 (l : 𝔸) : (modelD16 𝔸).T (Val 𝔸) := Tree.op (readAD16 l)

/-- `write(l, v)` -/
noncomputable abbrev writeTD16 (l : 𝔸) (v : Val 𝔸) : (modelD16 𝔸).T PUnit := Tree.op (writeAD16 l v)

/-- `alloc(v)`, as a tree whose results are names. -/
noncomputable abbrev allocTD16 (v : Val 𝔸) : (modelD16 𝔸).T 𝔸 := Tree.op (allocAD16 v)

/-- `free(l)` -/
noncomputable abbrev freeTD16 (l : 𝔸) : (modelD16 𝔸).T PUnit := Tree.op (freeAD16 l)

/-- A tree whose result is not looked at. -/
theorem bind_unitD16 (t : (modelD16 𝔸).T PUnit) : Tree.bind t (fun _ => Tree.ret PUnit.unit) = t :=
  Tree.bind_ret t

theorem funSupports_retD16 {Y : Type} [Nominal 𝔸 Y] (n : Finset 𝔸) :
    FunSupports (↑n : Set 𝔸) (Tree.ret : Y → (modelD16 𝔸).T Y) :=
  fun π _ x => Tree.smul_ret π x

theorem supp_writeA_subsetD16 {l : 𝔸} {v : Val 𝔸} {n : Finset 𝔸} (hl : l ∈ n) (hv : supp v ⊆ n) :
    supp (𝔸 := 𝔸) (writeAD16 l v) ⊆ n := by
  rw [supp_writeAD16]
  exact Finset.union_subset (Finset.singleton_subset_iff.2 hl) hv

theorem supp_freeA_subsetD16 {l : 𝔸} {n : Finset 𝔸} (hl : l ∈ n) :
    supp (𝔸 := 𝔸) (freeAD16 l) ⊆ n := by
  rw [supp_freeAD16]
  exact Finset.singleton_subset_iff.2 hl

end Std

end SSA
