module

public import Silmaril.SSA.Krishnaswami.Par.Nest.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostMoves.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Par.GhostOnly.Thms
public import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Flip.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# A machine with a choice: the action `flip` (notes/concurrent/ghost.md, "The operations")

A machine with a choice is a machine with a `Machine.Sched` (`Par/Interleave.lean`): an action
`ch` with two results `l` and `r`, no names, whose step in every state has the two outcomes
`ν∅. (l, w)` and `ν∅. (r, w)`.  This is `flip : 1 → 1 + 1`.  Nothing here is about one signature.

What the framework asks of an action, for `flip`:

* `Sched.localAct` (`Par/Nest.lean`), `Sched.persAct`: it does not consult the frame.
* `Sched.equivariant_at`, `Sched.noInvent_at`: its step is equivariant and invents no name.
* `Sched.step_nonempty`: it is never blocked, and it never faults.
* `Sched.tripleTotal`, `Sched.tripleTotal_emp`: its specification, from `emp` to `emp`, with any
  frame, in the total mode.
* `Sched.nb`: `Ψ_nb`.
* `Sched.not_det`, `Sched.not_ro`: it has neither `Ψ_det` nor `Ψ_ro`, as these are read in
  `Run/Behave.lean`: both ask one outcome.  `Sched.not_duplicate`: the rule `duplicate` is false
  of it.
* `Sched.only`, `Sched.ghostT`: the machine of threads of a machine with a choice has it.

Its laws, along frames (`AgreeNom`), at any part, for any continuation that the names known
support:

* `Sched.agreeNom_discard`: `flip-discard`, `let b = flip(); r = r`.
* `Sched.agreeNom_swap`: `flip-swap`, `let b = flip(); k b = let b = flip(); k b̄`.
* `Sched.agreeNom_assoc`: `flip-assoc`, `(r₁ ⊕ r₂) ⊕ r₃ = r₁ ⊕ (r₂ ⊕ r₃)`.
* `Sched.agreeNom_comm`: `flip` commutes with any action `b`, with nothing asked of `b`: it need
  not be local, it may block, it may fault.  `Sched.agreeNom_comm_two` is the same for the trees
  `two` of `commute` (`Par/GhostAlongLocal.lean`).

The proofs take the runs apart (`Sched.show_of`) and put them together (`Sched.show_mk`): a step of
`flip` is taken in any frame that the part fits, changes neither the part nor the names known, and
so it may be taken at any state of the environment of a run.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

namespace Sched

variable (𝒮 : M.Sched)

/-! ## The step -/

/-- `flip` has no name. -/
theorem supp_ch : supp (𝔸 := 𝔸) 𝒮.ch = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun π _ => 𝒮.fix_ch π)

/-- A result of `flip` has no name. -/
theorem supp_res (b : S.R 𝒮.ch) : supp (𝔸 := 𝔸) b = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun π _ => 𝒮.fix_res π b)

/-! ## The exchange of the results, and the choice of two trees -/

open Classical in
/-- `b̄`: the other result. -/
noncomputable def swap (b : S.R 𝒮.ch) : S.R 𝒮.ch :=
  if b = 𝒮.l then 𝒮.r else 𝒮.l

open Classical in
/-- What a result chooses, of two. -/
noncomputable def pick {α : Type*} (c c' : α) (b : S.R 𝒮.ch) : α :=
  if b = 𝒮.l then c else c'

/-- `r ⊕ r'`: `let b = flip(); case b {ιl _. r; ιr _. r'}`. -/
noncomputable abbrev oplus (r r' : Tree S.R X) : Tree S.R X :=
  Tree.bind (Tree.op 𝒮.ch) (𝒮.pick r r')

/-! ## What `let b = flip(); k b` shows -/

variable {E : Env 𝔸 W}

/-- A machine with a choice has it when the actions out of `𝒜` fault, if `flip` is in `𝒜`. -/
def only {𝒜 : S.Act → Prop} (h : 𝒜 𝒮.ch) : (M.only 𝒜).Sched where
  ch := 𝒮.ch
  l := 𝒮.l
  r := 𝒮.r
  ne := 𝒮.ne
  fix_ch := 𝒮.fix_ch
  fix_res := 𝒮.fix_res
  step_eq := fun w => (only_step_of h w).trans (𝒮.step_eq w)

end Sched

section GhostT

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

variable (El) in
/-- A machine with a choice has it with the ghost steps of typed terms: `flip` is an action of the
given signature, and these are steps of typed terms. -/
noncomputable def Sched.ghostT (𝒮 : M₀.Sched) : (M₀.withGhostTD16 El).Sched :=
  (𝒮.ghost El).only trivial

end GhostT

end Machine

end SSA
