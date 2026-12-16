module

public import Silmaril.SSA.RAHistoryCompression.Thms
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

abbrev Control (A X : Type) [DecidableEq A] [Infinite A] [Nominal A X] :=
  St A (Std.asigD16 A) X

abbrev Code (A X : Type) [DecidableEq A] [Infinite A] :=
  Tree (thrSig A (Std.asigD16 A)).R X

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

/-- Disable base actions without faulting. This selects exactly the control
rules of the existing scheduler, including invalid thread and lock checks. -/
def controlOnly (A : Type) [DecidableEq A] [Infinite A] :
    Machine A (RAV.asig A) (RAV.Mem A) := ⟨fun _ _ => some ∅⟩

/-- Reserve every past private name and the names of earlier control states. -/
def reserve (D B : Finset A) (σ : Control A X) := D ∪ B ∪ supp σ

/-- A reference step drives the same continuations as the compact scheduler.
The archive has no recycled locations. -/
inductive Step (D : Finset A) : Control A X × RAV.Views A → Archive A → Finset A →
    Control A X × RAV.Views A → Archive A → Prop where
  | base {σ : Control A X} {U : RAV.Views A} {i : Thr A} {k : (Std.asigD16 A).Kind}
      {v : (Std.asigD16 A).Arg k} {b : (Std.asigD16 A).Ret k}
      {κ : (Std.asigD16 A).Ret k → Code A X} {J K B W} :
      σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ) → Act J (U.view i) B K W k v b →
      Disjoint B D → Disjoint B (supp σ) → Disjoint B (supp U) →
      Step D (σ, U) J B (σ.setTree i (κ b), U.setView i W) K
  | control {c c' J B} :
      RAV.RPoolStep (controlOnly A) c .empty B c' .empty → Disjoint B D → Step D c J B c' J

inductive Fault : Control A X × RAV.Views A → Archive A → Prop where
  | base {σ : Control A X} {U : RAV.Views A} {i : Thr A} {k : (Std.asigD16 A).Kind}
      {v : (Std.asigD16 A).Arg k} {κ : (Std.asigD16 A).Ret k → Code A X} {J} :
      σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ) → Bad J (U.view i) k v → Fault (σ, U) J
  | control {c J} : RAV.RPoolFault (controlOnly A) c .empty → Fault c J

/-- Any finite prefix of successful reductions, including the empty one. -/
inductive Reaches : Finset A → Control A X × RAV.Views A → Archive A →
    Control A X × RAV.Views A → Archive A → Prop where
  | refl {D c J} : Reaches D c J c J
  | step {D c c' f J K L B} :
      Step D c J B c' K → Reaches (reserve D B c.1) c' K f L → Reaches D c J f L

def Faults (D : Finset A) (c : Control A X × RAV.Views A) (J : Archive A) : Prop :=
  ∃ f K, Reaches D c J f K ∧ Fault f K

/-- Latest data values only. There is no heap cell at a virgin or deleted location. -/
def records (J : Archive A) (h : Heap A) : Prop :=
  ∀ x, h.val x = match (J x).tip with
    | some (.data v, _) => some v
    | _ => none

/-- An observer is insensitive to a uniform permutation of location names. -/
def Invariant (P : X → Heap A → Prop) : Prop :=
  ∀ (π : FinPerm A) x h, P x h → P (π • x) (π • h)

/-- Existence of an exit. Neither predicate requires safety of other runs. -/
def MayReturn (D : Finset A) (c : Control A X × RAV.Views A) (J : Archive A)
    (P : X → Heap A → Prop) : Prop :=
  ∃ f K x h, Reaches D c J f K ∧ f.1.Done x ∧ records K h ∧ P x h

def CompactReturn (c : Control A X × RAV.Views A) (m : RAV.Mem A)
    (P : X → Heap A → Prop) : Prop :=
  ∃ B x n, RAV.RPoolExits (RAV.mach A) c m B x n ∧ P x (RAV.erase n)

/-- The memories and all saved thread and lock publications are related. -/
structure Paired (J : Archive A) (U V : RAV.Views A) : Prop where
  main : Views J U.main V.main
  threads : Tables J U.thr V.thr
  locks : Tables J U.lk V.lk

/-- The divergence convention of `RPoolDiverges`: a bottom thread or
steps that can continue forever. No fairness or progress is assumed. -/
def Diverges (D : Finset A) (c : Control A X × RAV.Views A) (J : Archive A) : Prop :=
  ∃ Q : Finset A → Control A X × RAV.Views A → Archive A → Prop, Q D c J ∧
    ∀ E f K, Q E f K → (∃ i, f.1.tree i = some ⊥) ∨
      ∃ B g L, Step E f K B g L ∧ Q (reserve E B f.1) g L

def start (p : Code A X) : Control A X × RAV.Views A := (St.init p, .init .zero)

/-- Agreement at empty memory. Faults are existential. Their absence
quantifies over every reachable configuration. Exits are tested independently. -/
structure Agree (p q : Code A X) : Prop where
  faults : RAV.RPoolFaults (RAV.mach A) (start p) .empty ↔ Faults ∅ (start q) (fun _ => .empty)
  returns : ∀ P, Invariant P →
    (CompactReturn (start p) .empty P ↔ MayReturn ∅ (start q) (fun _ => .empty) P)
  diverges : RAV.RPoolDiverges (RAV.mach A) (start p) .empty ↔ Diverges ∅ (start q) (fun _ => .empty)

end
end SSA.RAF.Program
