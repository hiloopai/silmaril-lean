module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Bytes.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Fork

/-!
# Copying a byte range in Neel Krishnaswami's standard concurrent SSA

A new client of *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `NOTICES/KrishnaswamiSSA`. There is no new atomic copy primitive.
-/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref
open Silmaril.X86.MemoryModel.Tso (Byte Mem)
open Silmaril.SSA.SeparationInstitution.ReleaseAcquire (Start)
open _root_.SSA.Nom _root_.SSA.SepAlg
open Silmaril.SSA.RangeCSL (In)
open scoped ProdAlg
noncomputable section

/-- Physical addresses index a table of source variables. Arithmetic on
nominal locations is not a primitive of the standard signature. -/
abbrev Vars (Γ : Ctx sig) := Nat → Var Γ (.base SBase.loc)
variable {Γ : Ctx sig}

def terms (l : Vars Γ) : Bytes.Locations Γ := fun x => .var (l x)

/-- Pass the same address table through two result binders. -/
def lift (l : Vars Γ) : Vars (.unit :: .base SBase.val :: Γ) := fun x => (l x).s.s

/-- Statically unroll from the last offset down. The value stored is
the bound reply of the read, including on tentative replies. -/
def loop {Γ : Ctx sig} (l : Vars Γ) (s d : Nat) : Nat → CTm (thr Nat) Γ (.arr .unit) .reg
  | 0 => .app .stoup .unit
  | n + 1 =>
    .op SEOp.read (.var (l (s + n)))
      (.op SEOp.write (.pair (.var (l (d + n)).s) (.var .z)) (loop (lift l) s d n))

/-- Two separated ranges and a third cell. Byte contents in `before`
supply logical annotations and are absent from the copier's code. -/
structure Job where
  src : Nat
  dst : Nat
  peer : Nat
  before : Nat → Byte
  put : Byte

def copied (j : Job) (x : Nat) : Byte := j.before (j.src + (x - j.dst))

/-- The child takes and returns both entire ranges. -/
def ranges (l : Vars Γ) (j : Job) (v : Nat → Byte) (n : Nat) : FmlIn (thr Nat) Γ :=
  ((Bytes.body (terms l) j.before j.src n).star (Bytes.body (terms l) v j.dst n)).fml 0

/-- While the child copies, its parent writes a separate cell and then joins. -/
def program (l : Vars Γ) (j : Job) (n : Nat) : CTm (thr Nat) Γ (.arr .unit) .reg :=
  .fork (ranges l j j.before n) (ranges l j (copied j) n) (loop l j.src j.dst n)
    (.op SEOp.write (.pair (.var (l j.peer).s) (numT j.put.toNat))
      (.join (.var (.s .z)) (.app .stoup .unit)))

def pre (l : Vars Γ) (j : Job) (n : Nat) : CAssn (thr Nat) Γ :=
  (ranges l j j.before n).assn.star
    ((cellF (l j.peer) (j.before j.peer).toNat).assn.star (Ref.obsA (thr Nat) Γ ⊤ ∅))

def post (l : Vars Γ) (j : Job) (n : Nat) : CAssn (thr Nat) (.unit :: Γ) :=
  (((Ref.obsA (thr Nat) Γ ⊤ ∅).star (ranges l j (copied j) n).assn).star
    (cellF (l j.peer) j.put.toNat).assn).wk

def loopEffect : Nat → Fx
  | 0 => Fx.one
  | n + 1 => Fx.both Fx.one (Fx.both Fx.detNb (loopEffect n))

def effect (n : Nat) : Fx :=
  Fx.both Fx.nbOnly (Fx.both (loopEffect n) (Fx.both Fx.detNb (Fx.both Fx.none Fx.one)))

/-- At this input the standard nominal terms designate the physical locations. -/
structure Layout (l : Vars Γ) (j : Job) (n : Nat) (γ : (model Nat).env Γ) : Prop where
  src : Bytes.Resolved (terms l) γ j.src n
  dst : Bytes.Resolved (terms l) γ j.dst n
  peer : (model Nat).val (.var (l j.peer)) γ = j.peer

/-- An exact two-range heap joined with the parent's singleton. -/
def Split (j : Job) (n : Nat) (v : Nat → Byte) (b : Byte) (h : Heap Nat) : Prop :=
  ∃ c, Join (Bytes.heap j.before j.src n) (Bytes.heap v j.dst n) c ∧
    Join c (Heap.single j.peer (SchedulerRA.value b)) h

/-- Take the same admissible start as the source CSL interpretation.
The source parts need no input permission schedule. -/
structure Input (l : Vars Γ) (j : Job) (n : Nat) (γ : (model Nat).env Γ)
    (s : Start Nat) (m : Mem) : Prop where
  layout : Layout l j n γ
  owned : ∃ h, Split j n j.before (j.before j.peer) h ∧ s.admits (supp γ) h
  bytes : SchedulerRA.agrees m s.memory.heap

def source (l : Vars Γ) (j : Job) (n : Nat) (γ : (model Nat).env Γ) (s : Start Nat) :
    MixedScheduler.Source PUnit :=
  RAModelBridge.startAt s.root ((program l j n).den γ) s.memory

def initial (l : Vars Γ) (j : Job) (n : Nat) (γ : (model Nat).env Γ) (s : Start Nat) :
    InfiniteScheduler.RawState PUnit :=
  (MixedScheduler.site (source l j n γ s), RaceUB.Protocol.initial (fun t => t == s.root))

/-- Byte-for-byte copy from the starting memory, independent write to
the peer's cell, identical values and absence everywhere else. -/
def updated (j : Job) (n : Nat) (m : Mem) : Mem :=
  fun x => if In j.dst n x then m (j.src + (x - j.dst))
    else if x = j.peer then some j.put else m x

/-- Each request in the witness can name its byte with a 64-bit address. -/
def Fits (j : Job) (n : Nat) : Prop :=
  j.src + n ≤ 2 ^ 64 ∧ j.dst + n ≤ 2 ^ 64 ∧ j.peer < 2 ^ 64

def load (j : Job) (t k : Nat) : RaceUB.Action Nat :=
  .mem (.load t (j.src + k) [j.before (j.src + k)])

def store (j : Job) (t k : Nat) : RaceUB.Action Nat :=
  .mem (.store t (j.dst + k) [j.before (j.src + k)])

/-- Child turns at the remaining offsets, in descending order. -/
def moves (j : Job) (t : Nat) : Nat → List (RaceUB.Action Nat)
  | 0 => []
  | k + 1 => load j t k :: store j t k :: moves j t k

/-- Witness for a copy of length `k + 1`. The peer writes while the
child has a loaded value in its continuation. -/
def word (j : Job) (root t k : Nat) : List (RaceUB.Action Nat) :=
  .sync root (.spawn t) :: load j t k :: .mem (.store root j.peer [j.put]) ::
    store j t k :: (moves j t k ++ [.sync t .finish, .sync root (.join t)])

/-! ## A contiguous instance with no input evidence to supply -/

namespace Packed

/-- Variables and their values for addresses `0` up to and including `k`. -/
def ctx : Nat → Ctx sig
  | 0 => [.base SBase.loc]
  | k + 1 => .base SBase.loc :: ctx k

def env : (k : Nat) → (model Nat).env (ctx k)
  | 0 => (.unit, 0)
  | k + 1 => (env k, k + 1)

def vars : (k : Nat) → Vars (ctx k)
  | 0 => fun _ => .z
  | k + 1 => fun x => if x = k + 1 then .z else (vars k x).s

/-- The peer owns the byte immediately after the destination. -/
def job (n : Nat) (v : Nat → Byte) (b : Byte) : Job := ⟨0, n, n + n, v, b⟩

def start (n : Nat) (v : Nat → Byte) : Start Nat :=
  ⟨0, RAModelBridge.Memory.initial (Bytes.heap v 0 (n + n + 1)), emp⟩

def bytes (n : Nat) (v : Nat → Byte) : Mem :=
  fun x => if In 0 (n + n + 1) x then some (v x) else none

end Packed

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy
