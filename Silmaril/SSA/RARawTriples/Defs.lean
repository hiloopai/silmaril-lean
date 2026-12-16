module

public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
public import Silmaril.SSA.Krishnaswami.Par.ActsLoop.Thms
public import Silmaril.SSA.Krishnaswami.Model.RALock.Thms
public import Silmaril.SSA.Krishnaswami.Tree.MapSig.Thms

/-!
# Raw release/acquire triples for Neel Krishnaswami's SSA semantics

New constructions for *ssa-v2*, `notes/lab-assertions-par.md` §9.4.
See [README.md](README.md) for the source revision and semantic qualifications.
-/

@[expose] public section

namespace Silmaril.SSA.RARawTriples

open _root_.SSA Nom RA

variable {A X : Type}

/-- Thread-local interpretation. There is no history deletion in the raw RA signature.
A logical free writes zero and retires the location from the represented heap. -/
def action (τ : A) : (heapSig A).Act → (raSig A (Val A)).Act
  | ⟨.read, x⟩ => ⟨.read, (τ, x)⟩
  | ⟨.write, x, v⟩ => ⟨.write, (τ, x, v)⟩
  | ⟨.alloc, v⟩ => ⟨.alloc, (τ, v)⟩
  | ⟨.free, x⟩ => ⟨.write, (τ, x, .num 0)⟩
  | ⟨.ch, _⟩ => ⟨.ch, ()⟩

/-- Heap writes and frees return `Tick`. RA writes return `Unit`. -/
def unitTick : Unit ≃ Tick :=
  ⟨fun _ => .tick, fun _ => (), fun _ => rfl, fun t => by cases t; rfl⟩

/-- Convert the target answer back to the heap continuation’s answer type. -/
def reply (τ : A) (a : (heapSig A).Act) :
    (raSig A (Val A)).R (action τ a) ≃ (heapSig A).R a :=
  match a with
  | ⟨.read, _⟩ => Equiv.refl _
  | ⟨.write, _, _⟩ => unitTick
  | ⟨.alloc, _⟩ => Equiv.refl _
  | ⟨.free, _⟩ => unitTick
  | ⟨.ch, _⟩ => Equiv.refl _

/-- Relabel the entire possibly infinite tree, including its choice nodes. -/
noncomputable def lower (τ : A) (c : Tree (heapSig A).R X) : Tree (raSig A (Val A)).R X :=
  Tree.mapSig (action τ) (reply τ) c

variable [DecidableEq A] [Infinite A]

/-- All histories are current. Extra histories, when allowed, must have last
value zero. Set `retire` to false for exact representation. -/
def Represents (retire : Bool) (τ : A) (h : Heap A) (w : WStore A (Val A)) : Prop :=
  ∃ σ, SC w.val τ σ ∧ ∀ x, σ x = h.val x ∨
    (retire = true ∧ h.val x = none ∧ σ x = some (.num 0))

/-- Start from an exact current view of some source heap in the precondition. -/
def pre (τ : A) (P : Set (Heap A)) : Set (WStore A (Val A)) :=
  {w | ∃ h ∈ P, w ∈ scA τ h.val}

/-- Exact current view of an exiting heap, keeping the returned value. -/
def post (τ : A) (Q : Set (X × Heap A)) : Set (X × WStore A (Val A)) :=
  {p | ∃ h, (p.1, h) ∈ Q ∧ p.2 ∈ scA τ h.val}

/-- Like `post`, allowing additional histories with last value zero. -/
def retiredPost (τ : A) (Q : Set (X × Heap A)) : Set (X × WStore A (Val A)) :=
  {p | ∃ h, (p.1, h) ∈ Q ∧ Represents true τ h p.2}

/-! ## Lock families -/

variable {V Sorts : Type} {El : Sorts → Type} [Nominal A V] [∀ i, Nominal A (El i)]

/-- Only the arguments of `take` and `exhale` need a uniform bound on their
names. Memory operations (including fork and allocation) are unrestricted. -/
def staticFamilies (K : Finset A) : (raLockSig A V El).Act → Prop
  | ⟨.inr i, f⟩ => supp (𝔸 := A) (X := Fam A (El i) (WStore A V)) f ⊆ K
  | ⟨.inl (.inr (.exhale i)), f⟩ => supp (𝔸 := A) (X := Fam A (El i) (WStore A V)) f ⊆ K
  | _ => True

/-- A permutation fixing the family fixes its designated reply. Automatic for
a discrete reply, or for an inhabited family with a unique index. -/
def determinesReply {Y W : Type} [Nominal A Y] [NomSepAlg A W] (f : Fam A Y W) (e : Y) : Prop :=
  ∀ π : FinPerm A, π • f = f → π • e = e

/-! ## Realizing the preconditions -/

/-- Initial views are zero and each live location has a single message at
timestamp zero. The view keys in `D` take precedence over heap keys. -/
def initial (D : Finset A) (h : Heap A) : Store A (Val A) where
  val x := if x ∈ D then some (.view View.zero)
    else (h.val x).map fun v => .hist (Hist.empty.add 0 (v, View.zero))
  fin := ⟨D ∪ h.dom, fun x hx => by
    by_cases hd : x ∈ D
    · exact Finset.mem_union_left _ hd
    · exact Finset.mem_union_right _ ((h.hdom x).2 fun he => hx (by simp [hd, he]))⟩

/-! ## Examples and limits -/

/-- One lock, with a single, discrete index. -/
abbrev One := fun _ : Unit => Unit

theorem one_inj (I : HInv A V) (l : A) :
    Function.Injective (fun _ : Unit =>
      (⟨(), viewLock (El := One) I l () ()⟩ : Σ s, Fam A (One s) (WStore A V))) :=
  fun _ _ _ => rfl

noncomputable abbrev oneLock (I : HInv A V) (l : A) : (raLockM A V One).Locks Unit :=
  raLocks (fun _ => I) (fun _ => l) (fun _ => ()) (fun _ => ()) (one_inj I l)

noncomputable abbrev oneSched (I : HInv A V) (l : A) : (Machine.lockMachine (oneLock I l)).Sched :=
  raLockSched (El := One) (fun _ : Unit => I) (fun _ => l) (fun _ => ()) (fun _ => ()) (one_inj I l)

/-- The write/read critical section of §9.4(d). -/
noncomputable def cellThread (l τ x : A) (v : V) : Tree (raLockSig A V One).R (V × A) :=
  withLock (viewLock (El := One) (cellInv x) l () ()) l τ
    (Tree.bind (memOp One (⟨.write, (l, x, v)⟩ : (raSig A V).Act)) fun _ =>
      memOp One (⟨.read, (l, x)⟩ : (raSig A V).Act))

/-- No private locations. The result keeps the new thread key. -/
def cellPost (v : V) : Set ((V × A) × WStore A V) :=
  {q | q.1.1 = v ∧ q.2 ∈ scA q.1.2 (fun _ => none)}

/-- The counterexample lock protects just its own view. -/
def viewOnly : HInv A (Val A) where
  pred σ := σ = fun _ => none
  s := ∅
  smul := fun _ _ _ h => by rw [h]; rfl
  dom := fun _ _ h h' _ => by rw [h, h']

/-- Fork a private name, then exhale the family *computed from* that name. -/
noncomputable def dynamicRelease (τ : A) : Tree (raLockSig A (Val A) One).R Unit :=
  Tree.bind (memOp One (⟨.fork, τ⟩ : (raSig A (Val A)).Act))
    fun n => exhaleOp (viewLock (El := One) viewOnly n () ())

end Silmaril.SSA.RARawTriples
