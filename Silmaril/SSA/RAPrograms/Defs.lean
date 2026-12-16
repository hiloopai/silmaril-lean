module

public import Silmaril.SSA.RAHistoryCompression.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Term.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.SchedNom.Thms

/-!
# Program observations for Neel Krishnaswami's RA-F question

The control states and compact runs are those of the SSA scheduler.
Only the reference memory interface is new. See
`docs/projects/compilers/ssa-v2/comparisons/ra-programs.md`.
-/

@[expose] public section

namespace SSA.RAF.Program

open Nom
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

/-- The archive machine at the standard, dependently typed action interface.
Both outcomes of the SSA coin flip preserve memory and views. -/
def Act (J : Archive A) (U : RA.View A) (B : Finset A) (K : Archive A) (W : RA.View A) :
    (k : Std.SEOpD16) → (Std.asigD16 A).Arg k → (Std.asigD16 A).Ret k → Prop
  | .alloc, v, x => B = {x} ∧ FullStep J U (.alloc x v) K W
  | .read, x, v => B = ∅ ∧ FullStep J U (.read x v) K W
  | .write, (x, v), _ => B = ∅ ∧ FullStep J U (.write x v) K W
  | .free, x, _ => B = ∅ ∧ FullStep J U (.free x) K W
  | .flip, _, _ => B = ∅ ∧ J = K ∧ U = W

/-- Errors are tested at the requested operation, before choosing its result. -/
def Bad (J : Archive A) (U : RA.View A) :
    (k : Std.SEOpD16) → (Std.asigD16 A).Arg k → Prop
  | .read, x => FullFault J U (.read x (.num 0))
  | .write, (x, v) => FullFault J U (.write x v)
  | .free, x => FullFault J U (.free x)
  | .alloc, _ | .flip, _ => False

/-- Latest data values only. There is no heap cell at a virgin or deleted location. -/
def records (J : Archive A) (h : Heap A) : Prop :=
  ∀ x, h.val x = match (J x).tip with
    | some (.data v, _) => some v
    | _ => none

/-- Both public SSA signatures use the same non-atomic memory actions.
Regions additionally have logical checks on the erased heap. -/
inductive Language where
  | heap
  | region

def Language.sig (l : Language) (A : Type) [DecidableEq A] [Infinite A] : ActSig :=
  match l with
  | .heap => Std.asigD16 A
  | .region => (Std.modelD16 A).sig

instance Language.arg (l : Language) : ∀ k, Nominal A ((l.sig A).Arg k) :=
  match l with
  | .heap => inferInstanceAs (∀ k, Nominal A ((Std.asigD16 A).Arg k))
  | .region => inferInstanceAs (∀ k, Nominal A (((Std.modelD16 A).sig).Arg k))

instance Language.ret (l : Language) : ∀ k, Nominal A ((l.sig A).Ret k) :=
  match l with
  | .heap => inferInstanceAs (∀ k, Nominal A ((Std.asigD16 A).Ret k))
  | .region => inferInstanceAs (∀ k, Nominal A (((Std.modelD16 A).sig).Ret k))

def Language.machine (l : Language) (A : Type) [DecidableEq A] [Infinite A] :
    Machine A ((l.sig A).withView A) (RAV.Mem A) :=
  match l with
  | .heap => RAV.mach A
  | .region => (RAV.overT A).MR

def Language.act (l : Language) (J : Archive A) (U : RA.View A) (B : Finset A)
    (K : Archive A) (W : RA.View A) :
    (k : (l.sig A).Kind) → (l.sig A).Arg k → (l.sig A).Ret k → Prop :=
  match l with
  | .heap => Act J U B K W
  | .region => fun k => match k with
    | .inl k => Act J U B K W k
    | .inr g => fun v b => B = ∅ ∧ W = U ∧ K = J ∧ ∃ w O, records J w ∧
        (Std.modelD16 A).Mt.step ⟨.inr g, v⟩ w = some O ∧
        Res.mk (X := GKind.Ret A (Ref.TyDen (Std.base A)) g × Heap A) ∅ (b, w) ∈ O

def Language.bad (l : Language) (J : Archive A) (U : RA.View A) :
    (k : (l.sig A).Kind) → (l.sig A).Arg k → Prop :=
  match l with
  | .heap => Bad J U
  | .region => fun k => match k with
    | .inl k => Bad J U k
    | .inr g => fun v => ∃ w, records J w ∧ (Std.modelD16 A).Mt.step ⟨.inr g, v⟩ w = none

abbrev Control (l : Language) (A X : Type) [DecidableEq A] [Infinite A] [Nominal A X] :=
  St A (l.sig A) X

abbrev Code (l : Language) (A X : Type) [DecidableEq A] [Infinite A] :=
  Tree (thrSig A (l.sig A)).R X

variable {l : Language}

/-- Disable base actions without faulting. This selects exactly the control
rules of the existing scheduler, including invalid thread and lock checks. -/
def controlOnly (l : Language) (A : Type) [DecidableEq A] [Infinite A] :
    Machine A ((l.sig A).withView A) (RAV.Mem A) := ⟨fun _ _ => some ∅⟩

/-- Reserve every past private name and the names of earlier control states. -/
def reserve (D B : Finset A) (σ : Control l A X) := D ∪ B ∪ supp σ

/-- A reference step drives the same continuations as the compact scheduler.
The archive has no recycled locations. -/
inductive Step (D : Finset A) : Control l A X × RAV.Views A → Archive A → Finset A →
    Control l A X × RAV.Views A → Archive A → Prop where
  | base {σ : Control l A X} {U : RAV.Views A} {i : Thr A} {k : (l.sig A).Kind}
      {v : (l.sig A).Arg k} {b : (l.sig A).Ret k}
      {κ : (l.sig A).Ret k → Code l A X} {J K B W} :
      σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ) → l.act J (U.view i) B K W k v b →
      Disjoint B D → Disjoint B (supp σ) → Disjoint B (supp U) →
      Step D (σ, U) J B (σ.setTree i (κ b), U.setView i W) K
  | control {c c' J B} :
      RAV.RPoolStep (controlOnly l A) c .empty B c' .empty → Disjoint B D → Step D c J B c' J

inductive Fault : Control l A X × RAV.Views A → Archive A → Prop where
  | base {σ : Control l A X} {U : RAV.Views A} {i : Thr A} {k : (l.sig A).Kind}
      {v : (l.sig A).Arg k} {κ : (l.sig A).Ret k → Code l A X} {J} :
      σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ) → l.bad J (U.view i) k v → Fault (σ, U) J
  | control {c J} : RAV.RPoolFault (controlOnly l A) c .empty → Fault c J

/-- Any finite prefix of successful reductions, including the empty one. -/
inductive Reaches : Finset A → Control l A X × RAV.Views A → Archive A →
    Control l A X × RAV.Views A → Archive A → Prop where
  | refl {D c J} : Reaches D c J c J
  | step {D c c' f J K L B} :
      Step D c J B c' K → Reaches (reserve D B c.1) c' K f L → Reaches D c J f L

def Faults (D : Finset A) (c : Control l A X × RAV.Views A) (J : Archive A) : Prop :=
  ∃ f K, Reaches D c J f K ∧ Fault f K

/-- An observer is insensitive to a uniform permutation of location names. -/
def Invariant (P : X → Heap A → Prop) : Prop :=
  ∀ (π : FinPerm A) x h, P x h → P (π • x) (π • h)

/-- Existence of an exit. Neither predicate requires safety of other runs. -/
def MayReturn (D : Finset A) (c : Control l A X × RAV.Views A) (J : Archive A)
    (P : X → Heap A → Prop) : Prop :=
  ∃ f K x h, Reaches D c J f K ∧ f.1.Done x ∧ records K h ∧ P x h

def CompactReturn (c : Control l A X × RAV.Views A) (m : RAV.Mem A)
    (P : X → Heap A → Prop) : Prop :=
  ∃ B x n, RAV.RPoolExits (l.machine A) c m B x n ∧ P x (RAV.erase n)

/-- The memories and all saved thread and lock publications are related. -/
structure Paired (J : Archive A) (U V : RAV.Views A) : Prop where
  main : Views J U.main V.main
  threads : Tables J U.thr V.thr
  locks : Tables J U.lk V.lk

/-- The divergence convention of `RPoolDiverges`: a bottom thread or
steps that can continue forever. No fairness or progress is assumed. -/
def Diverges (D : Finset A) (c : Control l A X × RAV.Views A) (J : Archive A) : Prop :=
  ∃ Q : Finset A → Control l A X × RAV.Views A → Archive A → Prop, Q D c J ∧
    ∀ E f K, Q E f K → (∃ i, f.1.tree i = some ⊥) ∨
      ∃ B g L, Step E f K B g L ∧ Q (reserve E B f.1) g L

/-- Exactly the program tree used by the standard RA adequacy theorem. -/
def region {T : Std.sigD16.Ty} (r : Ref.CTmD16 (Std.thrD16 A) [] (.arr T) .reg) :
    Code .region A ((Std.modelD16 A).ty T) :=
  Tree.forget (r.den (PUnit.unit : (Std.modelD16 A).env []))

def start (p : Code l A X) : Control l A X × RAV.Views A := (St.init p, .init .zero)

/-- Agreement at empty memory. Faults are existential. Their absence
quantifies over every reachable configuration. Exits are tested independently. -/
structure Agree (p q : Code l A X) : Prop where
  faults : RAV.RPoolFaults (l.machine A) (start p) .empty ↔ Faults ∅ (start q) (fun _ => .empty)
  returns : ∀ P, Invariant P →
    (CompactReturn (start p) .empty P ↔ MayReturn ∅ (start q) (fun _ => .empty) P)
  diverges : RAV.RPoolDiverges (l.machine A) (start p) .empty ↔ Diverges ∅ (start q) (fun _ => .empty)

end
end SSA.RAF.Program
