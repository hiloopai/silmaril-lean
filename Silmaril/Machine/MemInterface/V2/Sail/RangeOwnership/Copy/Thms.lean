module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Runs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Packed

/-!
# Concurrent byte copy in Neel Krishnaswami's standard SSA

New proofs using *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the topic guide for hypotheses and `NOTICES/KrishnaswamiSSA` for attribution.
-/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open _root_.SSA.RAModelBridge (Run Exits)
open Silmaril.SSA.SeparationInstitution.ReleaseAcquire (Start entry)
open Silmaril.SSA.RangeCSL (In)
open Silmaril.X86.MemoryModel.Tso RaceUB
open InfiniteScheduler (RawState raw)
open MixedScheduler (site)
open SchedulerRA (agrees)
open scoped ProdAlg

variable {Γ : Ctx sig} {l : Vars Γ} {j : Job} {n : Nat}
  {γ : (model Nat).env Γ} {s : Start Nat} {m : Mem}

/-! ## Source typing, ownership and safety -/

/-- Frame the copy of arbitrarily many bytes in an open region of either mode. -/
theorem loop_der (μ : Mode) (l : Vars Γ) (j : Job) (n : Nat)
    (F : CAssn (thr Nat) Γ) (Q : CAssn (thr Nat) (.unit :: Γ))
    (ret : ∀ γ, ((ranges l j (copied j) n).assn.star F).sat γ ⊆ Q.sat (γ, .unit)) :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect
      (.reg μ (.arr .unit Q Fx.one) (loop l j.src j.dst n)
        ((ranges l j j.before n).assn.star F) (loopEffect n)) :=
  Proofs.loop_der μ l j n F Q ret

/-- Type the fork, copy, independent parent write and join in either source mode. -/
theorem derived (μ : Mode) (l : Vars Γ) (j : Job) (n : Nat) :
    CDerOn (specs Nat) (eff Nat) (ax Nat) CRule.NoEqEffect
      (.reg μ (.arr .unit (post l j n) Fx.one) (program l j n) (pre l j n) (effect n)) :=
  Proofs.derived μ l j n

/-- At a resolved input the entry assertion is exactly the three-way split. -/
theorem pre_iff (a : Layout l j n γ) (h : Heap Nat) :
    h ∈ entry ((pre l j n).sat γ) ↔ Split j n j.before (j.before j.peer) h :=
  Proofs.pre_iff a h

/-- The exit assertion binds the updated pieces and discharges every obligation. -/
theorem post_iff (a : Layout l j n γ) (p : LPart Nat (Heap Nat) (thr Nat).Fml) :
    p ∈ (post l j n).sat (γ, .unit) ↔
      ∃ h, Split j n (copied j) j.put h ∧ p = (statePart h, Obs.obs ⊤ ∅) :=
  Proofs.post_iff a p

/-- Derive disjointness of the ranges and the peer from the source heap joins. -/
theorem separated (i : Input l j n γ s m) :
    (j.src + n ≤ j.dst ∨ j.dst + n ≤ j.src) ∧ ¬ In j.src n j.peer ∧ ¬ In j.dst n j.peer :=
  Proofs.separated i

variable {x : Nat}

/-- Any byte required by the precondition is present with its annotated value. -/
theorem input_byte (i : Input l j n γ s m) (hx : In j.src n x ∨ In j.dst n x ∨ x = j.peer) :
    m x = some (j.before x) :=
  Proofs.input_byte i hx

/-- Source total correctness includes fault freedom, termination and completion from each cut. -/
theorem total (i : Input l j n γ s m) :
    RAModelBridge.Total s.root (source l j n γ s) s.frame
      (SSA.Machine.plus (postD (.arr .unit (post l j n) Fx.one) γ (Obs.obs ⊤ ∅))) :=
  Proofs.total i

/-- Even tentative replies cannot expose a private lock operation. -/
theorem static (a : Layout l j n γ) : Static (MixedScheduler.site (source l j n γ s)) :=
  Proofs.static a

/-- Exclude a reachable first race in every raw interleaving, including tentative offers. -/
theorem drf (i : Input l j n γ s m) (p : Policy) (b : RaceLadder.Model) :
    ¬ RaceUB.Fault (Protocol.schedule (raw s.root)) id p (RangeOwnership.step b)
      (initial l j n γ s) (origin b m) :=
  program_drf (total i).certified i.bytes (static i.layout) (initial l j n γ s).2 p b

/-! ## Exact results of all completed schedules -/

variable {B : Finset Nat} {z : PUnit}

/-- Every RA prefix preserves the domain. Private names avoid all initially live addresses. -/
theorem domain {d : MixedScheduler.Source PUnit} (a : Layout l j n γ)
    (hr : Run s.root (source l j n γ s) B d) :
    d.mem.heap.dom = s.memory.heap.dom ∧ Disjoint B s.memory.heap.dom :=
  Proofs.domain a hr

variable {d : MixedScheduler.Source PUnit}

/-- Every RA exit has the exact expected bytes and the original outside frame. -/
theorem ra_result (i : Input l j n γ s m) (exit : Exits s.root (source l j n γ s) B z d) :
    agrees (updated j n m) d.mem.heap :=
  Proofs.ra_result i exit

/-- Literal byte equality for every exit of the pinned standard scheduler, including absent bytes. -/
theorem standard_result {w : Heap Nat} (i : Input l j n γ s m)
    (exit : (model Nat).Mt.withSched.Exits (SSA.run (source l j n γ s).pool) s.memory.heap B z w) :
    agrees (updated j n m) w :=
  Proofs.standard_result i exit

variable {y : RawState PUnit} {es : List (Action Nat)} {b : RaceLadder.Model} {v : Store b}

/-- Any feasible completed raw word has the exact output and replays to both source exits.
For undrained TSO the observation includes the inferred owners’ pending bytes. -/
theorem raw_result (i : Input l j n γ s m)
    (sched : Visible.Runs (Protocol.schedule (raw s.root)) (initial l j n γ s) es y)
    (exec : Execution (RangeOwnership.step b) (origin b m) es v)
    (done : y.1.pool.Done .unit) :
    ∃ r B d, observe b r v = updated j n m ∧ At s.root y.1 (updated j n m) r ∧
      MixedScheduler.Path s.root (source l j n γ s) es B d ∧ site d = y.1 ∧
      agrees (updated j n m) d.mem.heap ∧ Exits s.root (source l j n γ s) B .unit d ∧
      (model Nat).Mt.withSched.Exits (SSA.run (source l j n γ s).pool) s.memory.heap B .unit d.mem.heap :=
  Proofs.raw_result i sched exec done

/-- The destination and the preserved source both read back the initial source sequence. -/
theorem readback (i : Input l j n γ s m) :
    ∃ bs, bs.length = n ∧ readMem m j.src n = some bs ∧
      readMem (updated j n m) j.dst n = some bs ∧ readMem (updated j n m) j.src n = some bs :=
  Proofs.readback i

/-! ## Successful interleaving and concrete contiguous layout -/

variable {k t : Nat}

/-- For length `k + 1`, interleave the peer between load and store. Witness raw control,
checked runs for every base and policy, and both source exits on that word. -/
theorem runs (i : Input l j (k + 1) γ s m) (fits : Fits j (k + 1))
    (fresh : t ∉ (source l j (k + 1) γ s).known) :
    let x := initial l j (k + 1) γ s
    let c := source l j (k + 1) γ s
    let es := word j s.root t k
    let v := updated j (k + 1) m
    ∃ y o r B d, At s.root x.1 m o ∧ y.1.pool.Done .unit ∧ y.2.status t = .joined ∧
      Visible.Runs (Protocol.schedule (raw s.root)) x es y ∧
      (∀ b p, MixedScheduler.Checked b p s.root (label x o) (label y r) m es v) ∧
      MixedScheduler.Path s.root c es B d ∧ site d = y.1 ∧ SchedulerRA.agrees v d.mem.heap ∧
      RAModelBridge.Exits s.root c B .unit d ∧
      (model Nat).Mt.withSched.Exits (SSA.run c.pool) s.memory.heap B .unit d.mem.heap :=
  Proofs.runs i fits fresh

open Packed

/-- Construct a valid input for two adjacent ranges and a peer immediately after them. -/
theorem packed (n : Nat) (v : Nat → Byte) (b : Byte) :
    Input (vars (n + n)) (job n v b) n (env (n + n)) (start n v) (bytes n v) :=
  Proofs.packed n v b

/-- The next number is available as a child identifier for the packed input. -/
theorem fresh (n : Nat) (v : Nat → Byte) (b : Byte) :
    n + n + 1 ∉ (source (vars (n + n)) (job n v b) n (env (n + n)) (start n v)).known :=
  Proofs.fresh n v b

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy
