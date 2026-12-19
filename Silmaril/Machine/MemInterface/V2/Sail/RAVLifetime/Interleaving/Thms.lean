module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Recovery

/-! # Matching disjoint store interleavings

Opt-in operational lemmas about Neel Krishnaswami's SSA-v2 RAV scheduler.
The [guide](../../../../../../../docs/ssa/guides/sail-interleavings.md)
distinguishes the data projected from each machine. -/

public section
noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving

open _root_.SSA (Thr St Val)
open _root_.SSA.RAV (Views wr)
open LifetimeOwnership (Event Cell Cut Offer Calls Ledger)
open Silmaril.X86.MemoryModel.Tso (Execution Byte Mem)
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X]

section
variable {σ : Pool X} {w : Store} {κ : PUnit → Code X} {s z : Data} {q : Config X}

/-- A history and view change identifies the pending store and its concrete reply. -/
theorem seen_iff (node : Pending σ w κ) :
    Seen (config σ s) w.worker q ↔
      ∃ z, Reply s w.event z ∧ q = config (σ.setTree (slot w.worker) (κ .unit)) z :=
  Proofs.seen_iff node

/-- A second thread cannot make the same transition. -/
theorem unique_worker (node : Pending σ w κ) (h : Seen (config σ s) w.worker q)
    {j : Nat} (hj : Seen (config σ s) j q) : j = w.worker :=
  Proofs.unique_worker node h hj

/-- Precisely the strictly newer timestamps are possible. -/
theorem clock_iff {g : History} {v : Byte} (node : Pending σ w κ) (hold : Holds g s w.worker w.cell.addr v) :
    Seen (config σ s) w.worker q ↔
      ∃ k : Time, (s.view w.worker).ts w.cell.addr < k.val ∧
        q = config (σ.setTree (slot w.worker) (κ .unit)) (s.stamp w.worker w.cell.addr w.byte k) :=
  Proofs.clock_iff node hold

/-- Erasure of the recorded successor gives the requested byte. -/
theorem seen_payload (node : Pending σ w κ) (h : Seen (config σ s) w.worker q) :
    (SSA.RAV.erase q.2).val w.cell.addr = some (value w.byte) :=
  Proofs.seen_payload node h

end

section
variable {S A : Type} {r : S → A → S → Prop} {s z : S} {es : List A} {ss : List S}

/-- Forget only the list of intermediate states. -/
theorem Trace.execution (h : Trace r s es ss z) : Execution r s es z :=
  Proofs.Trace.execution h

/-- An existing execution admits a list of all its successor states. -/
theorem record (h : Execution r s es z) : ∃ ss, Trace r s es ss z :=
  Proofs.record h

end

variable {I : Type} {f : Workers I} {ds ys : Streams I} {ps : List (I × Byte)}
    {u u' : SailState X} {v v' : RAVState X} {us : List (SailState X)} {vs : List (RAVState X)}
    {pairs : List (SailState X × RAVState X)}

section

/-- Keep the exact two trajectories. -/
theorem project_trace {a b : SailState X × RAVState X} (tr : Trace (Paired f) a ps pairs b) :
    Trace (CheckedStep f) a.1 ps (pairs.map Prod.fst) b.1 ∧
    Trace (RawStep f) a.2 ps (pairs.map Prod.snd) b.2 :=
  Proofs.project_trace tr

/-- Recover the original lifetime coupling on the store word. -/
theorem couple_trace {a b : SailState X × RAVState X}
    (h : agrees a.1.2.bytes (SSA.RAV.erase a.2.2.mem)) (tr : Trace (Paired f) a ps pairs b) :
    Coupled a.1.1 a.1.2 a.2.1 a.2.2 (ps.map fun p => (f.put p).event) b.1.1 b.1.2 b.2.1 b.2.2 :=
  Proofs.couple_trace h tr

end

variable {p : I × Byte}

/-- Both projections of a coupled store are executable. -/
theorem unzip_step (h : Paired f (u, v) p (u', v')) :
    CheckedStep f u p u' ∧ RawStep f v p v' :=
  Proofs.unzip_step h

/-- Every projected raw step is a real history-changing scheduler step. -/
theorem forget_workers {ps : List (I × Byte)} {vs : List (RAVState X)}
    (go : Trace (RawStep f) v ps vs v') : Trace Delta v (labels ps) vs v' :=
  Proofs.forget_workers go

section
variable {a b i j : Nat} {x y : Byte} {s : Data}

/-- The parent has both current parts across the two joins. -/
theorem join_two (nz : i ≠ 0) (pos : j ≠ 0) (ne : i ≠ j)
    (left : Owns s i a x) (right : Owns s j b y) :
    Owns ((s.join 0 i).join 0 j) 0 a x ∧ Owns ((s.join 0 i).join 0 j) 0 b y :=
  Proofs.join_two nz pos ne left right

/-- The RAV history is unchanged at every other byte. -/
theorem outside {I : Type} {f : Workers I} {ps : List (I × Byte)}
    {u u' : SailState X × RAVState X} {tr : List (SailState X × RAVState X)}
    (path : Trace (Paired f) u ps tr u') (apart : ∀ i, a ≠ (f.cell i).addr) :
    u'.2.2.mem.val a = u.2.2.mem.val a :=
  Proofs.outside path apart

end

variable {i : I} {d : Byte} {bs : List Byte}

/-- Pair a step at any permitted timestamp. -/
theorem at_clock [DecidableEq I] (ok : Ready f ds u v) (head : ds i = d :: bs) (k : Time) :
    (∃ u' v', Paired f (u, v) (i, d) (u', v') ∧
      (v'.2.view (f.id i)).ts (f.cell i).addr = k.val) ↔
        (v.2.view (f.id i)).ts (f.cell i).addr < k.val :=
  Proofs.at_clock ok head k

variable [DecidableEq I]

/-- A prefix may choose any order preserving each local payload sequence. -/
theorem shuffle_iff : Execution Consume ds ps ys ↔ ∀ i, ds i = stream i ps ++ ys i :=
  Proofs.shuffle_iff

section

/-- Every legal finite shuffle is inhabited. -/
theorem realize (ok : Ready f ds u v) (go : Execution Consume ds ps ys) :
    ∃ u' v' pairs, Trace (Paired f) (u, v) ps pairs (u', v') ∧ Ready f ys u' v' :=
  Proofs.realize ok go

/-- Couple two independently supplied trajectories without changing a single state. -/
theorem zip_trace (ok : Ready f ds u v) (go : Execution Consume ds ps ys)
    (old : Trace (CheckedStep f) u ps us u') (raw : Trace (RawStep f) v ps vs v') :
    ∃ pairs, Trace (Paired f) (u, v) ps pairs (u', v') ∧ pairs.map Prod.fst = us ∧
      pairs.map Prod.snd = vs ∧ Ready f ys u' v' :=
  Proofs.zip_trace ok go old raw

/-- Match any given raw trajectory on the shuffle, with its clocks. -/
theorem raw_iff (ok : Ready f ds u v) (go : Execution Consume ds ps ys) :
    Trace (RawStep f) v ps vs v' ↔ ∃ u' pairs,
      Trace (Paired f) (u, v) ps pairs (u', v') ∧ pairs.map Prod.snd = vs ∧ Ready f ys u' v' :=
  Proofs.raw_iff ok go

/-- Match any given checked Sail trajectory on the shuffle. -/
theorem checked_iff (ok : Ready f ds u v) (go : Execution Consume ds ps ys) :
    Trace (CheckedStep f) u ps us u' ↔ ∃ v' pairs,
      Trace (Paired f) (u, v) ps pairs (u', v') ∧ pairs.map Prod.fst = us ∧ Ready f ys u' v' :=
  Proofs.checked_iff ok go

end

section

/-- Under the syntactic closure condition, infer the order from history-changing steps. -/
theorem recover_changes {bs : List (Finset Nat)} {vs : List (RAVState X)}
    (closed : Closed f ds v) (go : Trace Delta v bs vs v') :
    ∃ ps ys, Execution Consume ds ps ys ∧ labels ps = bs ∧ Trace (RawStep f) v ps vs v' ∧ Closed f ys v' :=
  Proofs.recover_changes closed go

/-- The binder sets and raw states suffice. No order or payload is supplied. -/
theorem changing_iff {bs : List (Finset Nat)} {vs : List (RAVState X)}
    (ok : Ready f ds u v) (closed : Closed f ds v) :
    Trace Delta v bs vs v' ↔ ∃ ps ys u' ts, Execution Consume ds ps ys ∧
      labels ps = bs ∧ Trace (Paired f) (u, v) ps ts (u', v') ∧ ts.map Prod.snd = vs ∧ Ready f ys u' v' :=
  Proofs.changing_iff ok closed

end

/-- Recover legality even for an untrusted list of proposed stores. -/
theorem checked_recover {ps : List (I × Byte)} {us : List (SailState X)}
    (ok : Ready f ds u v) (ends : Ends f ds u) :
    Trace (CheckedStep f) u ps us u' ↔
      ∃ ys v' tr, Execution Consume ds ps ys ∧ Trace (Paired f) (u, v) ps tr (u', v') ∧
        tr.map Prod.fst = us ∧ Ready f ys u' v' :=
  Proofs.checked_recover ok ends

variable {tr : List (SailState X × RAVState X)}

/-- Each worker keeps currency and the last payload of its own projection. -/
theorem resulting (ok : Ready f ds u v) (play : Execution Consume ds ps ys)
    (path : Trace (Paired f) (u, v) ps tr (u', v')) {i : I} {b : Byte}
    (holds : Owns v.2 (f.id i) (f.cell i).addr b) :
    Owns v'.2 (f.id i) (f.cell i).addr (Relay.result b (stream i ps)) :=
  Proofs.resulting ok play path holds

/-- The pending parent and join modes persist in both pools. The exact local continuations are preserved. -/
theorem frame (ok : Ready f ds u v) (play : Execution Consume ds ps ys)
    (path : Trace (Paired f) (u, v) ps tr (u', v')) :
    u'.1.ledger = u.1.ledger ∧ u'.1.world = u.1.world ∧
    Stable f legacyStore ds ys u.1.site.pool u'.1.site.pool ∧ Stable f ravStore ds ys v.1 v'.1 :=
  Proofs.frame ok play path

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving
