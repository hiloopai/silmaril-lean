module

public import Silmaril.SSA.RARawTriples.Defs
import Silmaril.Proofs.SSA.RARawTriples.Initial
import Silmaril.Proofs.SSA.RARawTriples.Heap
import Silmaril.Proofs.SSA.RARawTriples.History
import Silmaril.Proofs.SSA.RARawTriples.Locks
import Silmaril.Proofs.SSA.RARawTriples.Sections
import Silmaril.Proofs.SSA.RARawTriples.Dynamic

/-!
# Raw triples for Neel Krishnaswami's *ssa-v2*

These new results for §9.4 use the original `SSA.Machine.Triple`. See
[README.md](README.md) for source correspondences and the two counterexamples.
-/

public section

namespace Silmaril.SSA.RARawTriples

open _root_.SSA Nom RA Machine SepAlg
open scoped Pointwise

variable {A V X Y : Type} [DecidableEq A]

/-! ## Realizing separate current views -/

/-- The zero views fit every initial history. -/
theorem initial_wf (D : Finset A) (h : Heap A) : WF (initial D h) :=
  Proofs.SSA.RARawTriples.initial_wf D h

/-- A single view is current for the entire heap when its key is available. -/
theorem initial_sc (τ : A) (h : Heap A) (ht : h.val τ = none) : SC (initial {τ} h) τ h.val :=
  Proofs.SSA.RARawTriples.initial_sc τ h ht

/-- The view key may occur as a stored value, but cannot also be a live location. -/
theorem scA_nonempty_iff (τ : A) (h : Heap A) :
    (scA τ h.val).Nonempty ↔ h.val τ = none :=
  Proofs.SSA.RARawTriples.scA_nonempty_iff τ h

/-- Disjoint keys suffice to join these initial stores. The union also satisfies `initial_wf`. -/
theorem initial_join (D E : Finset A) (h k : Heap A) (hd : Disjoint (D ∪ h.dom) (E ∪ k.dom)) :
    Join (initial D h) (initial E k) (initial (D ∪ E) (Heap.union h k)) :=
  Proofs.SSA.RARawTriples.initial_join D E h k hd

/-! ## Whole heap trees -/

section Heap

variable [Nominal A X] {τ : A} {r : Bool} {h : Heap A} {w : WStore A (Val A)}

/-- The thread name and the source tree are renamed together. -/
theorem smul_lower (π : FinPerm A) (τ : A) (c : Tree (heapSig A).R X) :
    π • lower τ c = lower (π τ) (π • c) :=
  Proofs.SSA.RARawTriples.smul_lower π τ c

/-- Disallowing retired histories recovers exactly the source assertion `RA.scA`. -/
theorem represents_false : Represents false τ h w ↔ w ∈ scA τ h.val :=
  Proofs.SSA.RARawTriples.represents_false

/-- Renaming respects both modes of representation. -/
theorem represents_smul (π : FinPerm A) (hr : Represents r τ h w) :
    Represents r (π τ) (π • h) (π • w) :=
  Proofs.SSA.RARawTriples.represents_smul π hr

variable [Infinite A]

/-- Exact transport on trees without deallocation. No support or finiteness premises. -/
theorem heap_triple_exact (τ : A) {c : Tree (heapSig A).R X} {P : Set (Heap A)}
    {Q : Set (X × Heap A)} (ha : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (tr : (heapMachine A).Triple c P Q) :
    (raW A (Val A)).Triple (lower τ c) (pre τ P) (post τ Q) :=
  Proofs.SSA.RARawTriples.heap_triple_exact τ ha tr

/-- All heap operations, including logical free. The postcondition may be arbitrary. -/
theorem heap_triple (τ : A) {c : Tree (heapSig A).R X} {P : Set (Heap A)}
    {Q : Set (X × Heap A)} {s : Finset A} (hc : Supports (↑s : Set A) c)
    (tr : (heapMachine A).Triple c P Q) :
    (raW A (Val A)).Triple (lower τ c) (pre τ P) (retiredPost τ Q) :=
  Proofs.SSA.RARawTriples.heap_triple τ hc tr

/-- The supported form of exact transport, for use with `SSA.raW_par`. -/
theorem heap_thread_exact (τ : A) {c : Tree (heapSig A).R X} {P : Set (Heap A)}
    {Q : Set (X × Heap A)} {s t : Finset A} (hc : Supports (↑s : Set A) c)
    (hq : Supports (↑t : Set A) Q) (ha : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (tr : (heapMachine A).Triple c P Q) :
    (raW A (Val A)).Thread (fun _ => True) (lower τ c) (pre τ P) (post τ Q) :=
  Proofs.SSA.RARawTriples.heap_thread_exact τ hc hq ha tr

/-- The supported form with retirement, for use with `SSA.raW_par`. -/
theorem heap_thread (τ : A) {c : Tree (heapSig A).R X} {P : Set (Heap A)}
    {Q : Set (X × Heap A)} {s t : Finset A} (hc : Supports (↑s : Set A) c)
    (hq : Supports (↑t : Set A) Q) (tr : (heapMachine A).Triple c P Q) :
    (raW A (Val A)).Thread (fun _ => True) (lower τ c) (pre τ P) (retiredPost τ Q) :=
  Proofs.SSA.RARawTriples.heap_thread τ hc hq tr

variable [Nominal A Y]
  {c : Tree (heapSig A).R X} {d : Tree (heapSig A).R Y}
  {P R : Set (Heap A)} {Q : Set (X × Heap A)} {T : Set (Y × Heap A)}
  {s t q u : Finset A}

/-- Separate current views, with the ordinary RA scheduler and any compatible frame. -/
theorem heap_par (τ υ : A) (hc : Supports (↑s : Set A) c) (hd : Supports (↑t : Set A) d)
    (hq : Supports (↑q : Set A) Q) (hu : Supports (↑u : Set A) T)
    (h₁ : (heapMachine A).Triple c P Q) (h₂ : (heapMachine A).Triple d R T) :
    (raW A (Val A)).Triple (raWSched.inter (lower τ c) (lower υ d))
      (star (pre τ P) (pre υ R)) (parPost A (retiredPost τ Q) (retiredPost υ T)) :=
  (raW_par (heap_thread τ hc hq h₁) (heap_thread υ hd hu h₂)).triple

/-- Without logical free, both exiting parts represent their heap postconditions exactly. -/
theorem heap_par_exact (τ υ : A) (hc : Supports (↑s : Set A) c) (hd : Supports (↑t : Set A) d)
    (hq : Supports (↑q : Set A) Q) (hu : Supports (↑u : Set A) T)
    (ac : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (ad : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) d)
    (h₁ : (heapMachine A).Triple c P Q) (h₂ : (heapMachine A).Triple d R T) :
    (raW A (Val A)).Triple (raWSched.inter (lower τ c) (lower υ d))
      (star (pre τ P) (pre υ R)) (parPost A (post τ Q) (post υ T)) :=
  (raW_par (heap_thread_exact τ hc hq ac h₁) (heap_thread_exact υ hd hu ad h₂)).triple

end Heap

/-! ## Deallocation -/

variable [Infinite A] [Nominal A V]

/-- A history remains a history at its key along every finite raw RA run. -/
theorem history_reaches [Nominal A X] {c c' : Tree (raSig A V).R X} {w w' : WStore A V} {x : A} {H : Hist A V}
    (hr : (raW A V).Reaches c w c' w') (hx : w.val.val x = some (.hist H)) :
    ∃ H', w'.val.val x = some (.hist H') :=
  Proofs.SSA.RARawTriples.history_reaches hr hx

/-- The source heap really deletes the cell. -/
theorem heap_free (x : A) (v : Val A) :
    (heapMachine A).Triple (Tree.op (⟨.free, x⟩ : (heapSig A).Act))
      {Heap.single x v} {q | q.2 = Heap.empty} :=
  Proofs.SSA.RARawTriples.heap_free x v

/-- Transport a real heap deletion, retaining a history whose last value is zero. -/
theorem heap_free_retired (τ x : A) (v : Val A) :
    (raW A (Val A)).Triple (lower τ (Tree.op (⟨.free, x⟩ : (heapSig A).Act)))
      (pre τ {Heap.single x v}) (retiredPost τ {q | q.2 = Heap.empty}) :=
  heap_triple τ (Tree.supports_op (supp_supports _)) (heap_free x v)

/-- An exiting raw write cannot meet the exact postcondition of `heap_free`. -/
theorem free_not_exact (τ x : A) (v : Val A) (hne : τ ≠ x) :
    ¬ (raW A (Val A)).Triple (lower τ (Tree.op (⟨.free, x⟩ : (heapSig A).Act)))
      (pre τ {Heap.single x v}) (post τ {q | q.2 = Heap.empty}) :=
  Proofs.SSA.RARawTriples.free_not_exact τ x v hne

/-! ## Named locks -/

variable {Sorts L : Type} {El : Sorts → Type} [∀ i, Nominal A (El i)] {K : Finset A}

omit [DecidableEq A] [Infinite A] in
/-- A unique index is fixed whenever its inhabited family is fixed. -/
theorem determinesReply_of_inhabited {Y W : Type} [Nominal A Y] [NomSepAlg A W]
    {f : Fam A Y W} {e : Y} (one : ∀ a p, p ∈ f.sat a → a = e)
    (inh : (f.sat e).Nonempty) : determinesReply f e :=
  Proofs.SSA.RARawTriples.determinesReply_of_inhabited one inh

/-- The family bound imposes no restriction on ordinary memory operations. -/
theorem static_memOp (a : (raSig A V).Act) : Acts (staticFamilies K) (memOp El a) :=
  Proofs.SSA.RARawTriples.static_memOp a

/-- A critical section preserves the family bound, including across the fresh fork. -/
theorem static_withLock {s : Sorts} (f : Fam A (El s) (WStore A V)) (l τ : A)
    {body : Tree (raLockSig A V El).R X} (hf : supp f ⊆ K)
    (hb : Acts (staticFamilies K) body) : Acts (staticFamilies K) (withLock f l τ body) :=
  Proofs.SSA.RARawTriples.static_withLock f l τ hf hb

/-- A finite support for the critical section, including its view keys. -/
theorem supports_withLock [Nominal A X] {s : Sorts} (f : Fam A (El s) (WStore A V)) (l τ : A)
    {body : Tree (raLockSig A V El).R X} {d : Finset A} (hb : Supports (↑d : Set A) body) :
    Supports (↑(insert l (insert τ (supp f ∪ d))) : Set A) (withLock f l τ body) :=
  Proofs.SSA.RARawTriples.supports_withLock f l τ hb

section Locks

variable [DecidableEq L] [Nominal A X]
  (I : L → HInv A V) (l : L → A) (s : L → Sorts) (e : ∀ i, El (s i))
  (inj : Function.Injective fun i =>
    (⟨s i, viewLock (I i) (l i) (s i) (e i)⟩ : Σ t, Fam A (El t) (WStore A V)))

/-- The common family support also supports the invariant for all free-lock sets. -/
theorem supports_raLockInv
    (hk : ∀ i, supp (viewLock (I i) (l i) (s i) (e i)) ⊆ K)
    (he : ∀ i, determinesReply (viewLock (I i) (l i) (s i) (e i)) (e i)) :
    Supports (↑K : Set A) (LockInv (raLocks I l s e inj)) :=
  Proofs.SSA.RARawTriples.supports_raLockInv I l s e inj hk he

/-- Lift one thread to the actual lock machine, restoring its shared invariant. -/
theorem raLocks_triple
    (hk : ∀ i, supp (viewLock (I i) (l i) (s i) (e i)) ⊆ K)
    (he : ∀ i, determinesReply (viewLock (I i) (l i) (s i) (e i)) (e i))
    {c : Tree (raLockSig A V El).R X} {P : Set (WStore A V)} {Q : Set (X × WStore A V)}
    (t : (raLockM A V El).Thread (TAct El (raW A V)) c P Q)
    (hc : Acts (staticFamilies K) c) :
    (lockMachine (raLocks I l s e inj)).Triple c
      (star (up L P) (LockInv (raLocks I l s e inj)))
      (starPost (upPost L Q) (LockInv (raLocks I l s e inj))) :=
  Proofs.SSA.RARawTriples.raLocks_triple I l s e inj hk he t hc

/-- Framed parallel triple for named families. No global equivariance of the lock machine. -/
theorem raLocks_par {Y : Type} [Nominal A Y]
    (hk : ∀ i, supp (viewLock (I i) (l i) (s i) (e i)) ⊆ K)
    (he : ∀ i, determinesReply (viewLock (I i) (l i) (s i) (e i)) (e i))
    {c₁ : Tree (raLockSig A V El).R X} {c₂ : Tree (raLockSig A V El).R Y}
    {P₁ P₂ : Set (WStore A V)} {Q₁ : Set (X × WStore A V)} {Q₂ : Set (Y × WStore A V)}
    (t₁ : (raLockM A V El).Thread (TAct El (raW A V)) c₁ P₁ Q₁)
    (t₂ : (raLockM A V El).Thread (TAct El (raW A V)) c₂ P₂ Q₂)
    (hc₁ : Acts (staticFamilies K) c₁) (hc₂ : Acts (staticFamilies K) c₂) :
    (lockMachine (raLocks I l s e inj)).Triple ((raLockSched I l s e inj).inter c₁ c₂)
      (star (up L (star P₁ P₂)) (LockInv (raLocks I l s e inj)))
      (starPost (upPost L (parPost A Q₁ Q₂)) (LockInv (raLocks I l s e inj))) :=
  Proofs.SSA.RARawTriples.raLocks_par I l s e inj hk he t₁ t₂ hc₁ hc₂

end Locks

/-! ## The shared-cell example and the dynamic-family counterexample -/

/-- Both threads return their own written value and a new view key on exit. -/
theorem cells_par (l τ υ x : A) (v u : V) :
    (lockMachine (oneLock (cellInv (𝕍 := V) x) l)).Triple
      ((oneSched (cellInv x) l).inter (cellThread l τ x v) (cellThread l υ x u))
      (star (up Unit (star (scA τ (fun _ => none)) (scA υ (fun _ => none))))
        (LockInv (oneLock (cellInv x) l)))
      (starPost (upPost Unit (parPost A (cellPost v) (cellPost u))) (LockInv (oneLock (cellInv x) l))) :=
  Proofs.SSA.RARawTriples.cells_par l τ υ x v u

/-- The shared-cell precondition is inhabited with the lock free and initial value `v`. -/
theorem cells_par_start (l τ υ x : A) (v : Val A) (htu : τ ≠ υ) (hlx : l ≠ x)
    (hd : Disjoint ({τ, υ} : Finset A) {l, x}) :
    ∃ w : WStore A (Val A), (w, Free.some {()}) ∈
      star (up Unit (star (scA τ (fun _ => none)) (scA υ (fun _ => none))))
        (LockInv (oneLock (cellInv x) l)) ∧
      w.val.val x = some (.hist (Hist.empty.add 0 (v, View.zero))) :=
  Proofs.SSA.RARawTriples.cells_par_start l τ υ x v htu hlx hd

/-- The counterexample registry is supported by one name and has a realizable resource. -/
theorem viewOnly_names (l : A) :
    supp (viewLock (El := One) viewOnly l () ()) ⊆ {l} ∧ ((oneLock viewOnly l).R ()).Nonempty :=
  Proofs.SSA.RARawTriples.viewOnly_names l

/-- The dynamic release is a supported, well-typed thread with a local triple. -/
theorem dynamicRelease_thread (τ : A) :
    (raLockM A (Val A) One).Thread (TAct One (raW A (Val A))) (dynamicRelease τ)
      (scA τ (fun _ => none)) {q | q.2 ∈ scA τ (fun _ => none)} :=
  Proofs.SSA.RARawTriples.dynamicRelease_thread τ

/-- The other thread of the counterexample owns the empty part. -/
theorem idle_thread :
    (raLockM A (Val A) One).Thread (TAct One (raW A (Val A))) (Tree.ret ())
      {emp} {q | q.2 = emp} :=
  Proofs.SSA.RARawTriples.idle_thread

/-- Even an arbitrary local postcondition cannot make the unrestricted parallel rule true. -/
theorem dynamicRelease_not_par (τ l : A) (hl : l ≠ τ) (Q : Set ((Unit × Unit) × WStore A (Val A))) :
    ¬ (lockMachine (oneLock viewOnly l)).Triple
      ((oneSched viewOnly l).inter (dynamicRelease τ) (Tree.ret ()))
      (star (up Unit (star (scA τ (fun _ => none)) {emp})) (LockInv (oneLock viewOnly l)))
      (starPost (upPost Unit Q) (LockInv (oneLock viewOnly l))) :=
  Proofs.SSA.RARawTriples.dynamicRelease_not_par τ l hl Q

end Silmaril.SSA.RARawTriples
