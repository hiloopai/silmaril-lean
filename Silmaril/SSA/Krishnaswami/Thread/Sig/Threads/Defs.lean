module

public import Silmaril.SSA.Krishnaswami.Ghost.Step.Thms
public import Silmaril.SSA.Krishnaswami.Run.Equivariant.Thms
public import Silmaril.SSA.Krishnaswami.Run.Support.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Sig.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Thread trees, and the actions of a scheduler (lab-assertions-threads.md 1.1)

* `Thr 𝔸`: a thread is the id of a child, or the main thread.
* `thrSig 𝔸 S`: the signature of thread trees.  The actions of `S`, and `fork`, `stop`, `join a`, `detach a`,
  `newlock`, `acquire ℓ`, `release ℓ`, `destroy ℓ`.  A thread node is not an action of any machine.
* `schedSig 𝔸 S`: the actions of `S`, and `pick E`, `fresh`, `abort`.
* `Machine.withSched`: the machine with the three actions of a scheduler.  `pick E` has the outcomes
  `(i, w)` for `i ∈ E`; `fresh` gives a new name; `abort` faults.  They keep the state.
* `withSched_equivariant`, `withSched_noInvent`: it is equivariant if the machine is, and it invents no
  name if the machine does not.
-/

@[expose] public section

universe u

namespace SSA

open Nom

/-- A thread: the id of a child, or the main thread. -/
abbrev Thr (𝔸 : Type u) : Type u := 𝔸 ⊕ PUnit.{u + 1}

/-- The main thread. -/
abbrev Thr.main {𝔸 : Type u} : Thr 𝔸 := Sum.inr PUnit.unit

/-- The kinds of thread node. -/
inductive ThrKind : Type u
  | fork | stop | join | detach | newlock | acquire | release | destroy

/-- The kinds of action of a scheduler. -/
inductive SchKind : Type u
  | pick | fresh | abort

/-- A finite set of threads: the argument of `pick`. -/
structure ThrSet (𝔸 : Type u) : Type u where
  set : Finset (Thr 𝔸)

section Sig

variable (𝔸 : Type u) [DecidableEq 𝔸]

instance instNominalPUnitThr : Nominal 𝔸 PUnit.{u + 1} := Nominal.discrete 𝔸 PUnit

instance instNominalPEmptyThr : Nominal 𝔸 PEmpty.{u + 1} := Nominal.discrete 𝔸 PEmpty

variable {𝔸}

instance : SMul (FinPerm 𝔸) (ThrSet 𝔸) where
  smul π E := ⟨E.set.image (π • ·)⟩

@[simp] theorem ThrSet.smul_set (π : FinPerm 𝔸) (E : ThrSet 𝔸) :
    (π • E).set = E.set.image (π • ·) := rfl

/-- The names of a set of threads. -/
def ThrSet.names (E : ThrSet 𝔸) : Finset 𝔸 :=
  E.set.biUnion fun i => Sum.elim (fun a => {a}) (fun _ => ∅) i

end Sig

end SSA
