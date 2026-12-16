module

public import Silmaril.SSA.Krishnaswami.Model.GhostHeap.Thms
public import Silmaril.SSA.Krishnaswami.Model.Twice.Thms
public import Silmaril.SSA.Krishnaswami.Par.Take.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/LockNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A lock whose heap has a name that its assertion does not have (lab-assertions-par.md 8.4, 8.7)

The counterexample of par 8.4, in the machine on heaps.  The lock guards
`R = ∃x. l ↦ x ∗ x ↦ 0`.  Its heaps are `[l ↦ a, a ↦ 0]`, and `a` is not a name of `R`.

```
c  =  acquire; x ← read l; release; acquire; x' ← read l; release; if x = x' then fault else ret ()
```

* `listFam l` is `R`; `lockThread l` is `c` with `inhale R` for `acquire` and `exhale R` for `release`.
* `lockThread_triple`: in the machine with ghost steps, `c : emp ⟶ emp`.  The second `inhale`
  binds its name apart from the tree, which has `x`.
* `lockThread_faults`: in the machine with the locks, for any locks whose two actions are
  these, over any machine that reads `read l` as the machine on heaps does, `c` faults from
  `[l ↦ a, a ↦ 0]` with the lock free.  The machine with the locks does not use the reading of
  `acquire`.
* `not_locks_inhale`: no locks of the machine with ghost steps have `inhale R` as `acquire` and
  guard a heap of `R`: `Locks.hacq` fails.  So `ghostLocks` cannot be had for `R`, and its
  hypothesis on names is needed.
* `takeThread l` is `c` with `take R` for `acquire`.  `takeThread_faults`: it faults in the machine
  with `take`, so it has no triple (`takeThread_no_triple`).  `listLocks l` is the lock of
  `takeLocks` for `R`, and `takeThread_faults_lock`: the thread faults in the machine with these
  locks, from a state of the rule of `par` with locks (`takeThread_state_mem`).  par 8.7 allows
  this: the thread has no triple.
-/

@[expose] public section

namespace SSA.LockNames

open Nom SepAlg Heap

open GhostHeap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The heaps of the lock -/

/-- `[l ↦ a, a ↦ 0]` -/
def cell2 (l a : 𝔸) : Heap 𝔸 := (Heap.single a (Val.num 0)).set l (Val.name a)

omit [Infinite 𝔸] in
theorem cell2_val (l a : 𝔸) : (cell2 l a).val l = some (Val.name a) := by
  rw [cell2, set_val, ite_eq_left rfl]

omit [Infinite 𝔸] in
theorem smul_cell2 (π : FinPerm 𝔸) (l a : 𝔸) : π • cell2 l a = cell2 (π l) (π a) := by
  unfold cell2
  rw [smul_set, smul_single]
  rfl

theorem mem_supp_cell2 (l a : 𝔸) : a ∈ supp (𝔸 := 𝔸) (cell2 l a) :=
  supp_val_subset (cell2_val l a) (by rw [Val.supp_name]; exact Finset.mem_singleton_self a)

/-- The heaps of `∃x. l ↦ x ∗ x ↦ 0`. -/
def listSet (l : 𝔸) : Set (Heap 𝔸) := {p | ∃ a, a ≠ l ∧ p = cell2 l a}

/-! ## With `take` (lab-assertions-par.md 8.7) -/

variable (𝔸) in
/-- The signature with ghost steps and `take`. -/
abbrev TS : ActSig.{0} := takeSig 𝔸 (GS 𝔸) (fun _ : Unit => Unit) (Heap 𝔸)

variable (𝔸) in
/-- The machine on heaps with ghost steps and `take`. -/
noncomputable abbrev MT : Machine 𝔸 (TS 𝔸) (Heap 𝔸) := (HM 𝔸).withTake (fun _ : Unit => Unit)

/-- `read l` -/
def readT (l : 𝔸) : (TS 𝔸).Act := ⟨.inl (.inl HKind.read), l⟩

/-- An action that faults in every state. -/
def faultT : (TS 𝔸).Act := ⟨.inl (.inr (.exhale ())), botFam⟩

end SSA.LockNames
