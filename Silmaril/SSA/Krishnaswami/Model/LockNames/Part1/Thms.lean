module

public import Silmaril.SSA.Krishnaswami.Model.LockNames.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.LockNames.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/LockNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.LockNames

open Nom SepAlg Heap

open GhostHeap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem smul_listSet (π : FinPerm 𝔸) (l : 𝔸) : π • listSet l = listSet (π l) :=
  proof_smul_listSet π l

/-- `R = ∃x. l ↦ x ∗ x ↦ 0`, as a family at the sort with one element. -/
def listFam (l : 𝔸) : Fam 𝔸 Unit (Heap 𝔸) where
  sat := fun _ => listSet l
  fs := ⟨{l}, fun π hπ _ => by
    show π • listSet l = listSet l
    rw [smul_listSet, hπ l (by simp)]⟩

omit [Infinite 𝔸] in
theorem smul_listFam (π : FinPerm 𝔸) (l : 𝔸) : π • listFam l = listFam (π l) :=
  Fam.ext (funext fun _ => smul_listSet π l)

/-- The names of `R` are among `{l}`: the name `a` of its heap `[l ↦ a, a ↦ 0]` is not one. -/
theorem supp_listFam_subset (l : 𝔸) : supp (𝔸 := 𝔸) (listFam l) ⊆ {l} :=
  supp_subset fun π hπ => by rw [smul_listFam, hπ l (by simp)]

/-! ## The machine with ghost steps, and the thread -/

/-- `inhale R`: the local reading of `acquire`. -/
abbrev acqA (l : 𝔸) : (GS 𝔸).Act := inhA (listFam l)

/-- `exhale R`: the local reading of `release`. -/
abbrev relA (l : 𝔸) : (GS 𝔸).Act := exhA (listFam l)

omit [Infinite 𝔸] in
theorem supports_listFam (l : 𝔸) {s : Set 𝔸} (h : l ∈ s) : Supports s (listFam l) :=
  fun π hπ => by rw [smul_listFam, hπ l h]

/-- The thread of par 8.4, in its local reading. -/
noncomputable def lockThread (l : 𝔸) : Tree (GS 𝔸).R PUnit :=
  Machine.twice (acqA l) (relA l) (readA l) faultA

/-- What follows the first `release`, when the first `read` returned `v`. -/
noncomputable def lockRest (l : 𝔸) (v : Val 𝔸) : Tree (GS 𝔸).R PUnit :=
  Machine.twiceRest (acqA l) (relA l) (readA l) faultA v

omit [Infinite 𝔸] in
theorem supports_lockThread (l : 𝔸) :
    Supports (↑({l} : Finset 𝔸) : Set 𝔸) (lockThread l) :=
  Machine.supports_twice (supports_inhA (supports_listFam l (by simp)))
    (supports_exhA (supports_listFam l (by simp))) (supports_readA (by simp))
    (supports_faultA _)

/-- `take R`: the reading of `acquire` in par 8.7. -/
def takeA (l : 𝔸) : (TS 𝔸).Act := ⟨.inr (), listFam l⟩

/-- `exhale R` -/
def relT (l : 𝔸) : (TS 𝔸).Act := ⟨.inl (.inr (.exhale ())), listFam l⟩

/-- The thread of par 8.4, in its reading with `take`. -/
noncomputable def takeThread (l : 𝔸) : Tree (TS 𝔸).R PUnit :=
  Machine.twice (takeA l) (relT l) (readT l) faultT

theorem step_readT (l a : 𝔸) :
    (MT 𝔸).step (readT l) (cell2 l a) =
      some ({Res.mk ∅ (Val.name a, cell2 l a)} : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))) := by
  show (HM 𝔸).step (readA l) (cell2 l a) = _
  rw [step_readA, cell2_val]
  rfl

omit [Infinite 𝔸] in
theorem takeA_ne_relT (l : 𝔸) : takeA l ≠ relT l := fun h => by
  have := (ActSig.Act.mk.inj h).1
  cases this

end SSA.LockNames
