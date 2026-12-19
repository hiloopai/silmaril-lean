module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Observations

/-! Serial transfers of one byte in Neel Krishnaswami's SSA-v2. The two
closed programs receive addresses and worker IDs only at run time. -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay

open LifetimeOwnership
open Silmaril.X86.MemoryModel.Tso (Byte Execution)

/-- The first component is the fork reply. Only the second is part of the program. -/
abbrev Job := Nat × Byte

def round (c : Cell) (p : Job) : List Event :=
  [.sync 0 (.spawn p.1), .write p.1 c p.2, .sync p.1 .finish, .sync 0 (.join p.1)]

def suffix (c : Cell) (v : Byte) (ps : List Job) : List Event :=
  ps.foldr (fun p es => round c p ++ es) [.read 0 c v, .free 0 c, .sync 0 .finish]

/-- All turns on one live ticket, including the proposed load and the final finish. -/
def relay (c : Cell) (b v : Byte) (ps : List Job) : List Event :=
  .alloc 0 c b :: suffix c v ps

def last (b : Byte) (ps : List Job) : Byte := ps.foldl (fun _ p => p.2) b

/-- RAV data freshness alone deliberately omits global ID uniqueness. -/
def Available (s : Data) (c : Cell) (ps : List Job) : Prop :=
  ∀ p ∈ ps, p.1 ≠ 0 ∧ p.1 ≠ c.addr ∧ Fresh s p.1

/-- Distinct binders are required even after the child has joined. -/
structure Reserve (s : Data) (c : Cell) (ps : List Job) : Prop where
  address : Fresh s c.addr
  workers : Available s c ps
  distinct : (ps.map Prod.fst).Nodup

noncomputable section
namespace Legacy
open _root_.SSA Ref Std

/-- Over any context containing the cell, with its current payload. -/
abbrev Body := (Γ : Ctx sig) → Var Γ (.base .loc) → Byte →
  CTm (thr Nat) Γ (.arr (Ty.base SBase.val)) .reg

def body (ds : List Byte) : Body :=
  ds.foldr (fun d go _ x b =>
    .fork (cellF x b.toNat) (cellF x d.toNat)
      (.op SEOp.write (.pair (.var x) (numT d.toNat)) (.app .stoup .unit))
      (.join (.var .z) (go _ (.s x) d)))
    (fun _ x _ => .op SEOp.read (.var x)
      (.op SEOp.free (.var (.s x)) (.app .stoup (.var (.s .z)))))

def program (b : Byte) (ds : List Byte) : CTm (thr Nat) [] (.arr (Ty.base SBase.val)) .reg :=
  .op SEOp.alloc (numT b.toNat) (body ds _ .z b)

def source (b : Byte) (ds : List Byte) (g : Heap Nat) : MixedScheduler.Source (Val Nat) :=
  RAModelBridge.start 0 ((program b ds).den PUnit.unit) g

end Legacy

open _root_.SSA Designated Designated.Ref Designated.SC.Std
open SSA.Std (sigD16 SEOpD16 numTD16 SBase)

/-- The cell is computational. The two fork assertions use its inclusion in the full context. -/
abbrev Body := (Γ : Ctx sigD16) → (ξ : Comp Γ) → Var ξ.ctx (.base .loc) → Byte →
  CTm (thr Nat) Γ ξ (.arr (Ty.base SBase.val)) .reg

def body (ds : List Byte) : Body :=
  ds.foldr (fun d go _ ξ x b =>
    .fork (cellF (ξ.incl x) b.toNat) (cellF (ξ.incl x) d.toNat)
      (.op SEOpD16.write (.pair (.var x) (numTD16 d.toNat)) (.app .stoup .unit))
      (.join (.var .z) (go _ _ (.s x) d)))
    (fun _ _ x _ => .op SEOpD16.read (.var x)
      (.op SEOpD16.free (.var (.s x)) (.app .stoup (.var (.s .z)))))

/-- Generalize the designated handoff. No binders or expected replies occur here. -/
def program (b : Byte) (ds : List Byte) :
    CTm (thr Nat) [] .nil (.arr (Ty.base SBase.val)) .reg :=
  .op SEOpD16.alloc (numTD16 b.toNat) (body ds _ _ .z b)

def entry (b : Byte) (ds : List Byte) (g : History) (h : Alloc.Heap) : Cut (Val Nat) :=
  ⟨MixedScheduler.site (Legacy.source b ds (SSA.RAV.erase g)), MixedScheduler.parent, ⟨h.table, ∅⟩⟩

def target (b : Byte) (ds : List Byte) : RAVLifetime.Pool (Val Nat) :=
  SSA.RAGhostFree.target (program b ds)

/-- Control and allocator calls from a single entry, without resetting the name reserve. -/
def Checked (b : Byte) (ds : List Byte) (g : History) (h : Alloc.Heap)
    (es : List Event) (k : Alloc.Heap) : Prop :=
  ∃ q, Execution (Offer 0) (entry b ds g h) es q ∧ Execution Calls h es k

end
end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Relay
