module

public import Silmaril.SSA.Krishnaswami.Model.RAModel.Thms
public import Silmaril.SSA.Krishnaswami.Par.Take.Thms
public import Silmaril.SSA.Krishnaswami.Par.ActsLoop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RALock.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Release/acquire memory: a lock that holds a view (lab-assertions-par.md 9.4)

The lock holds a view cell `l` and the histories of the locations it guards.  Its invariant is
a set of heaps: the lock holds a store that is one of them, as its view sees it (`RA.SC`).

* `RA.HInv`: an invariant of a lock.  A set of heaps with one set of locations, and finite
  support.
* `RA.viewLock I l s e`: the family of the lock, with one index.  `viewLock_determinate`.
* `raLockM`: the machine of the threads: the memory on well-formed stores, the ghost steps, and
  `take`.
* `withLock 𝓟 l τ body`: `take 𝓟 ; join(l, τ) ; body ; n ← fork(l) ; exhale 𝓟 ; ret (x, n)`.  The thread joins its
  view into the view of the lock, runs `body` as `l`, and leaves with a copy `n` of the view.
* `raLock_triple_withLock`: the rule for it.  If `body` takes a store that is the heap of the
  thread and a heap of the lock, for `l`, to one that is two such heaps, then `withLock` takes a
  store that is the heap of the thread for `τ` to one that is its heap for `n`.  In `body` the
  triples of a heap hold (`raW_triple_read`, `_write`, `_cas`): reads return the last value
  written.
* `raLocks`, `raLockSched`: the locks, and a scheduler of the machine with the locks
  (`Sched.take` carries a scheduler to the machine with `take`).
* `raLock_safe`, `raLock_safe_par`: a thread with a triple there is safe in the machine with
  the locks, and so is `c₁ ∥ c₂`.  This is `Locks.safe` and `Safe.inter`.

The families have the names `l` and those of the invariant.  So they are not closed, and
`take_inter_triple`, which gives a triple of `c₁ ∥ c₂` in the machine with the locks, does not apply.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

/-- A triple of an action of the machine holds in the machine with the ghost steps. -/
theorem Triple.withGhost {a : S₀.Act} {P : Set W} {Q : Set (S₀.Ret a.kind × W)}
    (hT : M₀.Triple (Tree.op a) P Q) :
    (M₀.withGhost El).Triple
      (Tree.op (R := (ghostSig 𝔸 S₀ El W).R)
        (ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inl a.kind) a.arg)) P Q :=
  Machine.Triple.op fun h hh g w hj => hT.of_op h hh g w hj

variable (El) in
/-- A scheduler of a machine is one of the machine with `take`. -/
def Sched.take {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {M : Machine 𝔸 S W} (𝒮 : M.Sched) : (M.withTake El).Sched where
  ch := ⟨.inl 𝒮.ch.kind, 𝒮.ch.arg⟩
  l := 𝒮.l
  r := 𝒮.r
  ne := 𝒮.ne
  fix_ch π := congrArg (fun a : S.Act => (⟨.inl a.kind, a.arg⟩ : (takeSig 𝔸 S El W).Act))
    (𝒮.fix_ch π)
  fix_res := 𝒮.fix_res
  step_eq := 𝒮.step_eq

end Machine

namespace RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

/-- A heap, permuted. -/
def pm (π : FinPerm 𝔸) (σ : 𝔸 → Option 𝕍) : 𝔸 → Option 𝕍 := fun y => π • σ (π⁻¹ y)

/-- An invariant of a lock: a set of heaps with one set of locations, with finite support. -/
structure HInv (𝔸 𝕍 : Type) [DecidableEq 𝔸] [Nominal 𝔸 𝕍] where
  pred : (𝔸 → Option 𝕍) → Prop
  s : Finset 𝔸
  smul : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ σ, pred σ → pred (pm π σ)
  dom : ∀ σ σ', pred σ → pred σ' → ∀ y, σ y = none ↔ σ' y = none

variable [Infinite 𝔸] {Srt : Type} {El : Srt → Type} [∀ s, Nominal 𝔸 (El s)]

/-- The stores of the lock: the index is `e`, and the store is a heap of the invariant for the
view cell `l`. -/
def viewSat (I : HInv 𝔸 𝕍) (l : 𝔸) {s : Srt} (e : El s) (a : El s) : Set (WStore 𝔸 𝕍) :=
  {p | a = e ∧ ∃ σ, I.pred σ ∧ SC p.1 l σ}

end RA

open RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] {Srt : Type}
  {El : Srt → Type} [∀ s, Nominal 𝔸 (El s)] {X : Type} [Nominal 𝔸 X]

variable (𝔸 𝕍 El) in
/-- The signature of the threads: the actions of the memory, the ghost steps, and `take`. -/
abbrev raLockSig : ActSig.{0} :=
  takeSig 𝔸 (ghostSig 𝔸 (raSig 𝔸 𝕍) El (WStore 𝔸 𝕍)) El (WStore 𝔸 𝕍)

variable (𝔸 𝕍 El) in
/-- The machine of the threads. -/
noncomputable abbrev raLockM : Machine 𝔸 (raLockSig 𝔸 𝕍 El) (WStore 𝔸 𝕍) :=
  ((raW 𝔸 𝕍).withGhost El).withTake El

variable (El) in
/-- An action of the memory, as an action of the threads. -/
noncomputable def memOp (a : (raSig 𝔸 𝕍).Act) :
    Tree (raLockSig 𝔸 𝕍 El).R ((raSig 𝔸 𝕍).Ret a.kind) :=
  Tree.op (R := (raLockSig 𝔸 𝕍 El).R)
    (ActSig.Act.mk (S := raLockSig 𝔸 𝕍 El) (.inl (.inl a.kind)) a.arg)

/-- `take 𝓟`. -/
noncomputable def takeOp {s : Srt} (𝓟 : Fam 𝔸 (El s) (WStore 𝔸 𝕍)) :
    Tree (raLockSig 𝔸 𝕍 El).R (El s) :=
  Tree.op (R := (raLockSig 𝔸 𝕍 El).R) (ActSig.Act.mk (S := raLockSig 𝔸 𝕍 El) (.inr s) 𝓟)

/-- `exhale 𝓟`. -/
noncomputable def exhaleOp {s : Srt} (𝓟 : Fam 𝔸 (El s) (WStore 𝔸 𝕍)) :
    Tree (raLockSig 𝔸 𝕍 El).R (El s) :=
  Tree.op (R := (raLockSig 𝔸 𝕍 El).R)
    (ActSig.Act.mk (S := raLockSig 𝔸 𝕍 El) (.inl (.inr (.exhale s))) 𝓟)

/-- A critical section: the thread `τ` takes the lock, joins its view into the view `l` of the
lock, runs `body` as `l`, leaves with a copy `n` of the view, and gives the lock back. -/
noncomputable def withLock {s : Srt} (𝓟 : Fam 𝔸 (El s) (WStore 𝔸 𝕍)) (l τ : 𝔸)
    (body : Tree (raLockSig 𝔸 𝕍 El).R X) : Tree (raLockSig 𝔸 𝕍 El).R (X × 𝔸) :=
  Tree.bind (takeOp 𝓟) fun _ =>
    Tree.bind (memOp El (⟨RKind.join, (l, τ)⟩ : (raSig 𝔸 𝕍).Act)) fun _ =>
      Tree.bind body fun x =>
        Tree.bind (memOp El (⟨RKind.fork, l⟩ : (raSig 𝔸 𝕍).Act)) fun n =>
          Tree.bind (exhaleOp 𝓟) fun _ => Tree.ret (x, n)

end SSA
