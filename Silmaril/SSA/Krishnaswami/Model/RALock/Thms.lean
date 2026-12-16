module

public import Silmaril.SSA.Krishnaswami.Model.RALock.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Model.RALock.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RALock.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

variable [Infinite 𝔸] {Srt : Type} {El : Srt → Type} [∀ s, Nominal 𝔸 (El s)]

/-- A state has one part that the lock can hold. -/
theorem viewLock_determinate (I : HInv 𝔸 𝕍) (l : 𝔸) (s : Srt) (e : El s) :
    (viewLock I l s e).Determinate :=
  proof_viewLock_determinate I l s e

end RA

open RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] {Srt : Type}
  {El : Srt → Type} [∀ s, Nominal 𝔸 (El s)] {X : Type} [Nominal 𝔸 X]

/-- The rule for a critical section of a lock that holds a view.  `σ₁` is the heap of the
thread.  In `body` the thread has a store that is `σ₁` and a heap `σ₂` of the invariant, as one
heap for the view `l`: its view is current for the locations of the lock.  `body` must end with
such a store, for a heap `σ₁'` of the thread that `R` describes.  Then the section takes a store
that is `σ₁` for `τ` to one that is `σ₁'` for the name it returns. -/
theorem raLock_triple_withLock (I : HInv 𝔸 𝕍) (s : Srt) (e : El s) {l τ : 𝔸}
    {σ₁ : 𝔸 → Option 𝕍} {body : Tree (raLockSig 𝔸 𝕍 El).R X} {sb : Finset 𝔸}
    (hb : Supports (↑sb : Set 𝔸) body) {Qb : Set (X × WStore 𝔸 𝕍)} {sQb : Finset 𝔸}
    (hQb : Supports (↑sQb : Set 𝔸) Qb) {R : X → (𝔸 → Option 𝕍) → Prop} {sR : Finset 𝔸}
    (hR : ∀ π : FinPerm 𝔸, (∀ a ∈ sR, π a = a) → ∀ x σ, R x σ → R (π • x) (pm π σ))
    (hbody : ∀ σ₂, I.pred σ₂ →
      (raLockM 𝔸 𝕍 El).Triple body (scA l (hunion σ₁ σ₂)) Qb)
    (hpost : ∀ x h, (x, h) ∈ Qb → ∃ σ₁' σ₂', I.pred σ₂' ∧ (∀ y, σ₁' y = none ∨ σ₂' y = none) ∧
      h ∈ scA l (hunion σ₁' σ₂') ∧ R x σ₁') :
    (raLockM 𝔸 𝕍 El).Triple (withLock (viewLock I l s e) l τ body) (scA τ σ₁)
      {q | ∃ σ₁', R q.1.1 σ₁' ∧ q.2 ∈ scA q.1.2 σ₁'} :=
  proof_raLock_triple_withLock I s e hb hQb hR hbody hpost

omit [Nominal 𝔸 X] in
/-- The actions of a critical section are those of a thread that takes locks. -/
theorem acts_withLock (I : HInv 𝔸 𝕍) (s : Srt) (e : El s) (l τ : 𝔸)
    {body : Tree (raLockSig 𝔸 𝕍 El).R X} (hb : Machine.Acts (Machine.TAct El (raW 𝔸 𝕍)) body) :
    Machine.Acts (Machine.TAct El (raW 𝔸 𝕍)) (withLock (viewLock I l s e) l τ body) :=
  proof_acts_withLock I s e l τ hb

/-- A thread that takes the lock of `x`, writes `v` to `x` and reads `x`, reads `v`: under the lock
a read returns the last value written.  The heap `σ₁` of the thread is as it was. -/
theorem raLock_write_read (s : Srt) (e : El s) {l τ x : 𝔸} (v : 𝕍) {σ₁ : 𝔸 → Option 𝕍}
    {s₁ : Finset 𝔸} (hs₁ : FunSupports (↑s₁ : Set 𝔸) σ₁) (hx₁ : σ₁ x = none) :
    (raLockM 𝔸 𝕍 El).Triple
      (withLock (viewLock (cellInv x) l s e) l τ
        (Tree.bind (memOp El (⟨RKind.write, (l, x, v)⟩ : (raSig 𝔸 𝕍).Act)) fun _ =>
          memOp El (⟨RKind.read, (l, x)⟩ : (raSig 𝔸 𝕍).Act)))
      (scA τ σ₁) {q | ∃ σ₁', (q.1.1 = v ∧ σ₁' = σ₁) ∧ q.2 ∈ scA q.1.2 σ₁'} :=
  proof_raLock_write_read s e v hs₁ hx₁

/-! ## Safety in the machine with the locks -/

section Locks

variable {ι : Type} [DecidableEq ι] (I : ι → HInv 𝔸 𝕍) (l : ι → 𝔸) (s : ι → Srt)
  (e : ∀ i, El (s i))
  (hinj : Function.Injective fun i =>
    (⟨s i, viewLock (I i) (l i) (s i) (e i)⟩ : Σ s, Fam 𝔸 (El s) (WStore 𝔸 𝕍)))

/-- The locks: `acquire i` is `take` of the family of the lock `i`, and `release i` is its `exhale`. -/
noncomputable def raLocks : (raLockM 𝔸 𝕍 El).Locks ι :=
  Machine.takeLocks (raW 𝔸 𝕍) RA.WStore.w1 (fun i => viewLock (I i) (l i) (s i) (e i)) e
    (fun i => viewLock_determinate (I i) (l i) (s i) (e i))
    (fun i => viewLock_one (I i) (l i) (s i) (e i)) hinj

/-- The machine with the locks has a scheduler: the choice is not an action of a lock. -/
noncomputable def raLockSched : (Machine.lockMachine (raLocks I l s e hinj)).Sched :=
  Machine.Sched.lock (Machine.Sched.take El (Machine.Sched.ghost El raWSched))
    (raLocks I l s e hinj) (Machine.famOp_none.2
      ⟨fun i h => (by cases (ActSig.Act.mk.inj h).1), fun i h => (by cases (ActSig.Act.mk.inj h).1)⟩)

/-- A thread with a triple in the machine of the threads is safe in the machine with the
locks.  The threads share the stores of the locks that are free. -/
theorem raLock_safe {c : Tree (raLockSig 𝔸 𝕍 El).R X}
    (hA : Machine.Acts (Machine.TAct El (raW 𝔸 𝕍)) c) {P : Set (WStore 𝔸 𝕍)}
    {Q : Set (X × WStore 𝔸 𝕍)} (hT : (raLockM 𝔸 𝕍 El).Triple c P Q) {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) {D : Finset 𝔸} (hs : Supports (↑D : Set 𝔸) c)
    (hsQ : sQ ⊆ D) {h : WStore 𝔸 𝕍} (hh : h ∈ P) :
    (Machine.lockMachine (raLocks I l s e hinj)).Safe (Machine.LockInv (raLocks I l s e hinj)) D c
      (h, (Free.none : Free ι)) (fun _ => Machine.upPost ι Q) :=
  Machine.Locks.safe (raLocks I l s e hinj) RA.WStore.w1
    (fun _ h => Machine.TAct.persAct RA.WStore.w1 h) hA hT hQ hs hsQ hh

/-- Two threads with triples, on separate parts: `c₁ ∥ c₂` is safe in the machine with the locks. -/
theorem raLock_safe_par {Y : Type} [Nominal 𝔸 Y]
    {c₁ : Tree (raLockSig 𝔸 𝕍 El).R X} {c₂ : Tree (raLockSig 𝔸 𝕍 El).R Y}
    (hA₁ : Machine.Acts (Machine.TAct El (raW 𝔸 𝕍)) c₁)
    (hA₂ : Machine.Acts (Machine.TAct El (raW 𝔸 𝕍)) c₂)
    {P₁ P₂ : Set (WStore 𝔸 𝕍)} {Q₁ : Set (X × WStore 𝔸 𝕍)} {Q₂ : Set (Y × WStore 𝔸 𝕍)}
    (hT₁ : (raLockM 𝔸 𝕍 El).Triple c₁ P₁ Q₁) (hT₂ : (raLockM 𝔸 𝕍 El).Triple c₂ P₂ Q₂)
    {sQ₁ sQ₂ : Finset 𝔸} (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂)
    {D : Finset 𝔸} (hs₁ : Supports (↑D : Set 𝔸) c₁) (hs₂ : Supports (↑D : Set 𝔸) c₂)
    (hsQ₁ : sQ₁ ⊆ D) (hsQ₂ : sQ₂ ⊆ D) {h₁ h₂ k : WStore 𝔸 𝕍} (hh₁ : h₁ ∈ P₁) (hh₂ : h₂ ∈ P₂)
    (hj : Join h₁ h₂ k) :
    (Machine.lockMachine (raLocks I l s e hinj)).Safe (Machine.LockInv (raLocks I l s e hinj)) D
      ((raLockSched I l s e hinj).inter c₁ c₂) (k, (Free.none : Free ι))
      (fun _ => Machine.parPost 𝔸 (Machine.upPost ι Q₁) (Machine.upPost ι Q₂)) :=
  Machine.Safe.inter (raLockSched I l s e hinj) monotone_const monotone_const
    (raLock_safe I l s e hinj hA₁ hT₁ hQ₁ hs₁ hsQ₁ hh₁)
    (raLock_safe I l s e hinj hA₂ hT₂ hQ₂ hs₂ hsQ₂ hh₂) ⟨hj, Or.inl ⟨rfl, rfl⟩⟩

end Locks

end SSA
