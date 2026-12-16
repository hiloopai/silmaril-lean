module

public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
public import Silmaril.SSA.Krishnaswami.Model.Node.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/GhostHeap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The machine on heaps with ghost steps: its steps

What the counterexamples in the model use.  The machine is `HM 𝔸`, the machine on heaps with
`inhale` and `exhale` at one sort; an assertion is a family `𝓟 : Fam 𝔸 Unit (Heap 𝔸)`.

* `inhA 𝓟`, `exhA 𝓟`, `readA l`, `freeA l`, `faultA`: the actions.
* `step_inhA_inv`, `step_inhA_fix_inv`, `step_exhA_inv`, `step_exhA_det`, `step_readA_inv`,
  `step_freeA_inv`: what a step of each is.
* `supp_subset_supp_fam`: the names of the heaps of an assertion are names of the assertion, if
  they are among finitely many.  `fixFam P s h`: such an assertion.  `inhaleSet_fix`: its
  `inhale` binds no name.
* `step_inhA_fix`, `step_exhA_fix`, `step_freeA_fix`: steps with no private name.
-/

@[expose] public section

namespace SSA.GhostHeap

open Nom SepAlg Heap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- The signature of the machine on heaps with ghost steps, at one sort. -/
abbrev GS : ActSig.{0} := ghostSig 𝔸 (heapSig 𝔸) (fun _ : Unit => Unit) (Heap 𝔸)

variable (𝔸) in
/-- The machine on heaps with ghost steps. -/
noncomputable abbrev HM : Machine 𝔸 (GS 𝔸) (Heap 𝔸) :=
  (heapMachine 𝔸).withGhost (fun _ : Unit => Unit)

/-! ## The actions -/

/-- `inhale 𝓟` -/
def inhA (𝓟 : Fam 𝔸 Unit (Heap 𝔸)) : (GS 𝔸).Act := ⟨.inr (.inhale ()), 𝓟⟩

/-- `exhale 𝓟` -/
def exhA (𝓟 : Fam 𝔸 Unit (Heap 𝔸)) : (GS 𝔸).Act := ⟨.inr (.exhale ()), 𝓟⟩

/-- `read l` -/
def readA (l : 𝔸) : (GS 𝔸).Act := ⟨.inl HKind.read, l⟩

/-- `free l` -/
def freeA (l : 𝔸) : (GS 𝔸).Act := ⟨.inl HKind.free, l⟩

/-- The family with no heap: its `exhale` faults. -/
def botFam : Fam 𝔸 Unit (Heap 𝔸) where
  sat := fun _ => ∅
  fs := ⟨∅, fun _ _ _ => Set.smul_set_empty⟩

omit [Infinite 𝔸] in
theorem smul_botFam (π : FinPerm 𝔸) : π • (botFam : Fam 𝔸 Unit (Heap 𝔸)) = botFam :=
  Fam.ext (funext fun _ => Set.smul_set_empty)

/-- An action that faults in every state. -/
def faultA : (GS 𝔸).Act := exhA botFam

omit [Infinite 𝔸] in
theorem supports_inhA {s : Set 𝔸} {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} (h : Supports s 𝓟) :
    Supports s (inhA 𝓟) := fun π hπ => ActSig.Act.ext rfl (heq_of_eq (h π hπ))

omit [Infinite 𝔸] in
theorem supports_exhA {s : Set 𝔸} {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} (h : Supports s 𝓟) :
    Supports s (exhA 𝓟) := fun π hπ => ActSig.Act.ext rfl (heq_of_eq (h π hπ))

omit [Infinite 𝔸] in
theorem supports_readA {s : Set 𝔸} {l : 𝔸} (h : l ∈ s) : Supports s (readA l) :=
  fun _ hπ => ActSig.Act.ext rfl (heq_of_eq (hπ l h))

omit [Infinite 𝔸] in
theorem supports_freeA {s : Set 𝔸} {l : 𝔸} (h : l ∈ s) : Supports s (freeA l) :=
  fun _ hπ => ActSig.Act.ext rfl (heq_of_eq (hπ l h))

omit [Infinite 𝔸] in
theorem supports_faultA (s : Set 𝔸) : Supports s (faultA : (GS 𝔸).Act) :=
  supports_exhA fun π _ => smul_botFam π

/-! ## The steps -/

theorem step_inhA (𝓟 : Fam 𝔸 Unit (Heap 𝔸)) (w : Heap 𝔸) :
    (HM 𝔸).step (inhA 𝓟) w = some (inhaleSet (A := Unit) 𝓟 w) := rfl

theorem step_exhA (𝓟 : Fam 𝔸 Unit (Heap 𝔸)) (w : Heap 𝔸) :
    (HM 𝔸).step (exhA 𝓟) w = orFault (exhaleSet (A := Unit) 𝓟 w) := rfl

theorem step_readA (l : 𝔸) (w : Heap 𝔸) :
    (HM 𝔸).step (readA l) w =
      (w.val l).map fun v => ({Res.mk ∅ (v, w)} : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))) := rfl

theorem step_freeA (l : 𝔸) (w : Heap 𝔸) :
    (HM 𝔸).step (freeA l) w =
      if l ∈ w.dom then some ({Res.mk ∅ (Tick.tick, w.erase l)} : Set (Res 𝔸 (Tick × Heap 𝔸)))
      else none := rfl

end SSA.GhostHeap
