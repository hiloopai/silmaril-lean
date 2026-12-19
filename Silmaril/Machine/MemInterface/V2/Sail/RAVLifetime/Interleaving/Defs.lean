module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.RelayContracts
public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Laws

/-! # Interleavings of disjoint byte stores

Neel Krishnaswami's SSA-v2 supplies the two action signatures, typed nodes and
non-atomic RAV scheduler. Silmaril supplies these observations of actual steps.
See the [guide](../../../../../../../docs/ssa/guides/sail-interleavings.md). -/

@[expose] public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving

open _root_.SSA (Thr St Val)
open _root_.SSA.RAV (Views wr)
open LifetimeOwnership (Event Cell Cut Offer Calls Ledger)
open Silmaril.X86.MemoryModel.Tso (Execution Byte Mem)
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X]

/-- A request to write one initialized byte through its generation-checked ticket. -/
structure Store where
  worker : Nat
  cell : Cell
  byte : Byte

def Store.event (w : Store) := Event.write w.worker w.cell w.byte

def config (σ : Pool X) (s : Data) : Config X := ((σ, s.views), s.mem)

/-- Test a real scheduler step for changes to both history and the proposed issuer’s view. -/
def Seen (p : Config X) (i : Nat) (q : Config X) : Prop :=
  Step p ∅ q ∧ p.2 ≠ q.2 ∧ p.1.2.view (slot i) ≠ q.1.2.view (slot i)

abbrev Pending (σ : Pool X) (w : Store) (κ : PUnit → Code X) : Prop :=
  σ.tree (slot w.worker) = some (SSA.Tree.node ⟨.inl .write, (w.cell.addr, value w.byte)⟩ κ)

open _root_.SSA (ActSig)
abbrev Legacy := SSA.RAModelBridge.Sig Nat
abbrev Program (S : ActSig) (X : Type) := SSA.Tree (SSA.thrSig Nat S).R X

def legacyStore (a : Nat) (b : Byte) (r : Program Legacy X) : Program Legacy X :=
  SSA.Tree.node ⟨.inl (.inl .write), (a, value b)⟩ (fun _ => r)

def ravStore (a : Nat) (b : Byte) (r : Code X) : Code X :=
  SSA.Tree.node ⟨.inl .write, (a, value b)⟩ (fun _ => r)

/-- Distinct child slots with pairwise distinct byte addresses. -/
structure Workers (I : Type) where
  id : I → Nat
  cell : I → Cell
  pos : ∀ i, id i ≠ 0
  workers : Function.Injective id
  cells : Function.Injective (fun i => (cell i).addr)

abbrev Streams (I : Type) := I → List Byte

variable {I : Type}

def Workers.put (f : Workers I) (p : I × Byte) : Store := ⟨f.id p.1, f.cell p.1, p.2⟩

/-- Pop one payload. Only the chosen worker advances. -/
def Consume [DecidableEq I] (ds : Streams I) (p : I × Byte) (ys : Streams I) : Prop :=
  ∃ rest, ds p.1 = p.2 :: rest ∧ ys = Function.update ds p.1 rest

abbrev RAVState (X : Type) [SSA.Nom.Nominal Nat X] := Pool X × Data
abbrev SailState (X : Type) [SSA.Nom.Nominal Nat X] := Cut X × Alloc.Heap

/-- A finite prefix in each worker, with arbitrary continuation. -/
structure Ready (f : Workers I) (ds : Streams I) (u : SailState X) (v : RAVState X) : Prop where
  backing : ∃ m : Mem, u.2 = u.1.ledger.heap m
  agree : agrees u.2.bytes (SSA.RAV.erase v.2.mem)
  live : ∀ i, u.1.ledger.admits (.free (f.id i) (f.cell i))
  fits : ∀ i, ∃ x : BitVec 64, x.toNat = (f.cell i).addr
  active : ∀ i, u.1.world.status (f.id i) = .active
  currency : ∀ i, ∃ g b, Holds g v.2 (f.id i) (f.cell i).addr b
  sail : ∀ i, ∃ r, u.1.site.pool.tree (.inl (f.id i)) =
    some ((ds i).foldr (legacyStore (f.cell i).addr) r)
  rav : ∀ i, ∃ r, v.1.tree (.inl (f.id i)) =
    some ((ds i).foldr (ravStore (f.cell i).addr) r)

/-- The old pending node, protocol and ledger admit the turn, and the Sail call succeeds. -/
def CheckedStep (f : Workers I) (u : SailState X) (p : I × Byte) (u' : SailState X) : Prop :=
  Offer 0 u.1 (f.put p).event u'.1 ∧ Calls u.2 (f.put p).event u'.2

/-- Observe the worker and payload in a raw transition. No request or reply is assumed. -/
def RawStep (f : Workers I) (v : RAVState X) (p : I × Byte) (v' : RAVState X) : Prop :=
  Seen (config v.1 v.2) (f.id p.1) (config v'.1 v'.2) ∧
    (SSA.RAV.erase v'.2.mem).val (f.cell p.1).addr = some (value p.2)

/-- Use the original coupling at consecutive cuts of the two executions. -/
def Paired (f : Workers I) (z : SailState X × RAVState X) (p : I × Byte) (z' : SailState X × RAVState X) : Prop :=
  Coupled z.1.1 z.1.2 z.2.1 z.2.2 [(f.put p).event] z'.1.1 z'.1.2 z'.2.1 z'.2.2

/-- A path recording all of its successor states, including the last one. -/
inductive Trace {S A : Type} (go : S → A → S → Prop) : S → List A → List S → S → Prop where
  | nil (s) : Trace go s [] [] s
  | cons {s t u e es ts} : go s e t → Trace go t es ts u → Trace go s (e :: es) (t :: ts) u

/-- Only the observed change of history is tested. There is no issuer tag or supplied reply. -/
def Delta (v : RAVState X) (B : Finset Nat) (v' : RAVState X) : Prop :=
  Step (config v.1 v.2) B (config v'.1 v'.2) ∧ v.2.mem ≠ v'.2.mem

def Quiet (r : Code X) : Prop :=
  ∀ (k : Sig.Kind) (x : Sig.Arg k) (κ : Sig.Ret k → Code X), r ≠ SSA.Tree.node ⟨.inl k, x⟩ κ

/-- No other base node can take a memory-changing step. Other threads may be at synchronization nodes. -/
def Closed (f : Workers I) (ds : Streams I) (v : RAVState X) : Prop :=
  ∀ j r, v.1.tree j = some r → Quiet r ∨
    ∃ i rest, j = .inl (f.id i) ∧ r = (ds i).foldr (ravStore (f.cell i).addr) rest ∧ Quiet rest

def labels {I : Type} (ps : List (I × Byte)) : List (Finset Nat) := ps.map (fun _ => ∅)

/-- Each registered legacy worker stops writing its ticket at the end of the listed prefix. -/
def Ends (f : Workers I) (ds : Streams I) (u : SailState X) : Prop :=
  ∀ i, ∃ r, u.1.site.pool.tree (.inl (f.id i)) = some ((ds i).foldr (legacyStore (f.cell i).addr) r) ∧
    ∀ b z, r ≠ legacyStore (f.cell i).addr b z

/-- Keep the passive frame implicit because the other workers can update it. -/
def Owns (s : Data) (t a : Nat) (b : Byte) := ∃ g, Holds g s t a b

/-- Project a finite schedule onto one worker’s ordered payloads. -/
def stream [DecidableEq I] (i : I) (ps : List (I × Byte)) : List Byte :=
  ps.filterMap fun p => if i = p.1 then some p.2 else none

/-- A store changes just one local projection. -/
theorem stream_cons [DecidableEq I] (i : I) (p : I × Byte) (ps : List (I × Byte)) :
    stream i (p :: ps) = if i = p.1 then p.2 :: stream i ps else stream i ps := by
  split <;> simp [stream, *]

section
open _root_.SSA.Nom

variable {f : Workers I} {ds ys ts : Streams I}
variable {S : SSA.ActSig} [∀ k, Nominal Nat (S.Arg k)] [∀ k, Nominal Nat (S.Ret k)]
    {σ τ ρ : SSA.St Nat S X} {W : Nat → Byte → Program S X → Program S X}

/-- Residual programs, join modes, and the pending parent. -/
structure Stable (f : Workers I) (W : Nat → Byte → Program S X → Program S X)
    (ds ys : Streams I) (σ τ : SSA.St Nat S X) : Prop where
  parent : τ.tree Thr.main = σ.tree Thr.main
  domain : τ.thr.dom = σ.thr.dom
  mode : ∀ j, τ.mode j = σ.mode j
  residual : ∀ i r, σ.tree (.inl (f.id i)) = some ((ds i).foldr (W (f.cell i).addr) r) →
    τ.tree (.inl (f.id i)) = some ((ys i).foldr (W (f.cell i).addr) r)

theorem Stable.refl : Stable f W ds ds σ σ := ⟨rfl, rfl, fun _ => rfl, fun _ _ h => h⟩

theorem Stable.trans (h : Stable f W ds ys σ τ) (g : Stable f W ys ts τ ρ) : Stable f W ds ts σ ρ :=
  ⟨g.parent.trans h.parent, g.domain.trans h.domain, fun j => (g.mode j).trans (h.mode j),
    fun i r e => g.residual i r (h.residual i r e)⟩

end

def remove (s : Data) (a : Nat) : Data := ⟨s.views, SSA.FMap.erase s.mem a⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving
