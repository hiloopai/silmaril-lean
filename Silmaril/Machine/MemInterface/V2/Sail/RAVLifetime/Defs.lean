module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Trace
public import Silmaril.SSA.KrishnaswamiDec16.RA.Sched.Thms

/-! # Finite byte lifetimes at Neel Krishnaswami's non-atomic RAV scheduler

Labels are the actual Sail lifetime events. Generations belong to the allocator.
RAV observes an address, an issuer, the typed reply and the fresh binder. -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime

open _root_.SSA (Thr St Val)
open Silmaril.X86.MemoryModel.Tso
open LifetimeOwnership (Event)
open SchedulerRA (value)

abbrev Sig := SSA.Std.asigD16 Nat
abbrev Code (X : Type) := SSA.Tree (SSA.thrSig Nat Sig).R X
abbrev Pool (X : Type) [SSA.Nom.Nominal Nat X] := St Nat Sig X

/-- The main thread is Sail slot zero. A spawned ID must be nonzero. -/
def slot (i : Nat) : Thr Nat := if i = 0 then Thr.main else .inl i

variable {X : Type} [SSA.Nom.Nominal Nat X]

/-- Read the pending node and feed the actual reply into its continuation. -/
inductive Request : Pool X → Event → Pool X → Prop
  | alloc {σ t c b} {κ : Nat → Code X} :
      σ.tree (slot t) = some (SSA.Tree.node ⟨.inl .alloc, value b⟩ κ) →
      c.addr ∉ SSA.Nom.supp σ → Request σ (.alloc t c b) (σ.setTree (slot t) (κ c.addr))
  | write {σ t c b} {κ : PUnit → Code X} :
      σ.tree (slot t) = some (SSA.Tree.node ⟨.inl .write, (c.addr, value b)⟩ κ) →
      Request σ (.write t c b) (σ.setTree (slot t) (κ .unit))
  | read {σ t c b} {κ : Val Nat → Code X} :
      σ.tree (slot t) = some (SSA.Tree.node ⟨.inl .read, c.addr⟩ κ) →
      Request σ (.read t c b) (σ.setTree (slot t) (κ (value b)))
  | free {σ t c} {κ : PUnit → Code X} :
      σ.tree (slot t) = some (SSA.Tree.node ⟨.inl .free, c.addr⟩ κ) →
      Request σ (.free t c) (σ.setTree (slot t) (κ .unit))
  | fork {σ t j} {κ : Nat ⊕ PUnit → Code X} :
      σ.tree (slot t) = some (SSA.Tree.node ⟨.inr .fork, .unit⟩ κ) →
      j ≠ 0 → j ∉ SSA.Nom.supp σ → Request σ (.sync t (.spawn j))
        ((σ.setTree (slot t) (κ (.inl j))).addThr j (κ (.inr .unit)))
  | join {σ t j} {κ : PUnit → Code X} :
      σ.tree (slot t) = some (SSA.Tree.node ⟨.inr .join, j⟩ κ) →
      σ.JoinReady j → Request σ (.sync t (.join j)) ((σ.setTree (slot t) (κ .unit)).dropThr j)
  | finish {σ t v} : σ.tree (slot t) = some v → SSA.Ended v → Request σ (.sync t .finish) σ

structure Data where
  views : SSA.RAV.Views Nat
  mem : SSA.RAV.Mem Nat

/-- Matching a heap reply uses the machine's own outcome relation. -/
def Data.acts (s : Data) (t : Nat) (k : Sig.Kind) (v : Sig.Arg k) (B : Finset Nat)
    (r : Sig.Ret k) (z : Data) : Prop :=
  ∃ V, (SSA.RAV.mach Nat).ActStep ⟨k, (v, s.views.view (slot t))⟩ s.mem B (r, V) z.mem ∧
    z.views = s.views.setView (slot t) V

def Data.spawn (s : Data) (t j : Nat) : Data :=
  ⟨s.views.setView (.inl j) (s.views.view (slot t)), s.mem⟩

def Data.join (s : Data) (t j : Nat) : Data :=
  ⟨(s.views.setView (slot t) (s.views.view (slot t) ⊔ s.views.view (.inl j))).dropThr j, s.mem⟩

def Reply (s : Data) (e : Event) (z : Data) : Prop :=
  match e with
  | .alloc t c b => c.addr ∉ SSA.Nom.supp s.views ∧ s.acts t .alloc (value b) {c.addr} c.addr z
  | .write t c b => s.acts t .write (c.addr, value b) ∅ .unit z
  | .read t c b => s.acts t .read c.addr ∅ (value b) z
  | .free t c => s.acts t .free c.addr ∅ .unit z
  | .sync t (.spawn j) => j ∉ SSA.Nom.supp s.views ∧ j ∉ SSA.Nom.supp s.mem ∧ z = s.spawn t j
  | .sync t (.join j) => z = s.join t j
  | .sync _ .finish => z = s
  | _ => False

/-- The two components follow the same word, hence agree on all binders and replies. -/
def Runs (σ : Pool X) (s : Data) (es : List Event) (τ : Pool X) (z : Data) : Prop :=
  Execution Request σ es τ ∧ Execution Reply s es z

/-- Real scheduler steps with their binder list, including empty sets for plain actions. -/
abbrev Config (X : Type) [SSA.Nom.Nominal Nat X] := (Pool X × SSA.RAV.Views Nat) × SSA.RAV.Mem Nat

def Step (p : Config X) (B : Finset Nat) (q : Config X) : Prop :=
  SSA.RAV.RPoolStep (SSA.RAV.mach Nat) p.1 p.2 B q.1 q.2

/-- Omit acknowledgements but retain the empty binder of every unbinding step. -/
def binders (es : List Event) : List (Finset Nat) :=
  es.foldr (fun e bs => match e with
    | .sync _ .finish => bs
    | _ => e.binder.toList.toFinset :: bs) []

/-- One path through both pools. Each cut relates the checked allocator bytes
to the erasure of the current RAV history. -/
inductive Coupled : LifetimeOwnership.Cut X → Alloc.Heap → Pool X → Data → List Event →
    LifetimeOwnership.Cut X → Alloc.Heap → Pool X → Data → Prop where
  | nil {q h σ s} : SchedulerRA.agrees h.bytes (SSA.RAV.erase s.mem) →
      Coupled q h σ s [] q h σ s
  | cons {q h σ s e r k τ z es q' h' σ' s'} :
      SchedulerRA.agrees h.bytes (SSA.RAV.erase s.mem) →
      LifetimeOwnership.Offer 0 q e r → LifetimeOwnership.Calls h e k →
      Request σ e τ → Reply s e z →
      Coupled r k τ z es q' h' σ' s' → Coupled q h σ s (e :: es) q' h' σ' s'

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime
