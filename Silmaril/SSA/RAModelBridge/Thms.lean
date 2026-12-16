module

public import Silmaril.SSA.RAModelBridge.Defs
public import Silmaril.SSA.Krishnaswami.Std.Example.Thms
public import Silmaril.SSA.Krishnaswami.Std.ExampleLock.Thms
import Silmaril.Proofs.SSA.RAModelBridge.Locks
import Silmaril.Proofs.SSA.RAModelBridge.Examples

public section

/-!
# Concurrent SSA under release/acquire

New soundness and comparison results for Neel Krishnaswami's machine and
calculus. The bridge guide describes the visibility and freshness conditions.
-/

namespace SSA.RAModelBridge

open Nom SepAlg Ref
open scoped Pointwise ProdAlg
noncomputable section

/-! ## Memory and the upstream store -/

section
open RA
variable {A : Type} {m : Memory A} {V : RA.View A}

theorem initial_wf (w : Heap A) : (Memory.initial w).WF :=
  Proofs.initial_wf w

theorem initial_visible {w : Heap A} {o : Owner A} {h : Heap A} :
    Sees (Memory.initial w) o h :=
  Proofs.initial_visible

theorem fits_le (hw : m.WF) (h : m.fits V) (x : A) : V.ts x ≤ m.clock.ts x :=
  Proofs.fits_le hw h x

variable [DecidableEq A] {k : FMap A (Owner A)} {t τ x : A} {o : Owner A} {v : Val A}

theorem pack_wf (hw : m.WF) (k : FMap A (Owner A)) : RA.WF (m.pack k) :=
  Proofs.pack_wf hw k

theorem free_pack (hl : m.Layout k) (hx : x ∈ m.heap.dom) :
    (m.free x).pack k = (m.pack k).put x none :=
  Proofs.free_pack hl hx

variable [Infinite A]

theorem raW_step_iff {a : (raSig A (Val A)).Act} {w w' : WStore A (Val A)} {B b} :
    (raW A (Val A)).ActStep a w B b w' ↔ (raMachine A (Val A)).ActStep a w.1 B b w'.1 :=
  Proofs.raW_step_iff

theorem read_exact (hl : m.Layout k) (ht : k.val τ = some (.inl t)) {B b w'} :
    (raMachine A (Val A)).ActStep ⟨.read, (τ, x)⟩ (m.pack k) B b w' ↔
      ∃ m', Access m t (Std.readA x) B b m' ∧ w' = m'.pack k :=
  Proofs.read_exact hl ht

theorem write_exact (hl : m.Layout k) (ht : k.val τ = some (.inl t)) {B w'} :
    (raMachine A (Val A)).ActStep ⟨.write, (τ, x, v)⟩ (m.pack k) B () w' ↔
      ∃ m', Access m t (Std.writeA x v) B PUnit.unit m' ∧ w' = m'.pack k :=
  Proofs.write_exact hl ht

theorem read_fault (hw : m.WF) (hl : m.Layout k) (ht : k.val τ = some (.inl t)) :
    (raMachine A (Val A)).step ⟨.read, (τ, x)⟩ (m.pack k) = none ↔ x ∉ m.heap.dom :=
  Proofs.read_fault hw hl ht

theorem write_fault (hl : m.Layout k) (ht : k.val τ = some (.inl t)) :
    (raMachine A (Val A)).step ⟨.write, (τ, x, v)⟩ (m.pack k) = none ↔ x ∉ m.heap.dom :=
  Proofs.write_fault hl ht

theorem publish_fork (hl : m.Layout k) (ht : k.val τ = some (.inl t))
    (hx : x ∉ supp (m.pack k)) (ho : ∀ y, k.val y ≠ some o) :
    (m.publish t o).Layout (k.insert x o) ∧
    (raMachine A (Val A)).ActStep ⟨.fork, τ⟩ (m.pack k) {x} x
      ((m.publish t o).pack (k.insert x o)) :=
  Proofs.publish_fork hl ht hx ho

theorem collect_join (hl : m.Layout k) (ht : k.val τ = some (.inl t))
    (hx : k.val x = some o) (hne : τ ≠ x) :
    (m.collect t o).Layout (k.erase x) ∧
    (raMachine A (Val A)).ActStep ⟨.join, (τ, x)⟩ (m.pack k) ∅ ()
      ((m.collect t o).pack (k.erase x)) :=
  Proofs.collect_join hl ht hx hne

theorem alloc_pack (hl : m.Layout k) (ht : k.val τ = some (.inl t)) (hx : x ∉ supp (m.pack k))
    (hv : x ∉ supp v) :
    (m.alloc t x v).Layout k ∧
    (raMachine A (Val A)).ActStep ⟨.alloc, (τ, v)⟩ (m.pack k) {x} x ((m.alloc t x v).pack k) :=
  Proofs.alloc_pack hl ht hx hv

end

/-! ## Pool steps, finite runs and observations -/

section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c d : Config A X} {B : Finset A} {m m' : Memory A}
  {s s' u : Scheduler A X} {w' : Heap A}

theorem access_wf {t : A} {a : (Sig A).Act} {B b m'} (hw : m.WF)
    (h : Access m t a B b m') : m'.WF :=
  Proofs.access_wf hw h

theorem run_wf (hw : c.mem.WF) (hr : Run root c B d) : d.mem.WF :=
  Proofs.run_wf hw hr

theorem fault_iff (hw : c.mem.WF) :
    Fault root c ↔ (Std.model A).Mt.PoolFault c.pool c.mem.heap :=
  Proofs.fault_iff hw

theorem move_project (hw : m.WF) (hc : Current root s m) (h : Move root s m B s' m') :
    (Std.model A).Mt.PoolStep s m.heap B s' m'.heap :=
  Proofs.move_project hw hc h

theorem move_realize {w w' : Heap A} (hw : m.WF) (hheap : m.heap = w)
    (hs : (Std.model A).Mt.PoolStep s w B s' w') (hd : Disjoint B (supp m.clock)) :
    ∃ m', Move root s m B s' m' ∧ m'.heap = w' :=
  Proofs.move_realize hw hheap hs hd

theorem chain_project (hw : c.mem.WF)
    (hc : ∀ B e, Run root c B e → Current root e.pool e.mem) (hr : Run root c B d) :
    (Std.model A).Mt.PoolReaches c.pool c.mem.heap d.pool d.mem.heap ∧
      ∀ x, d.pool.Done x → (Std.model A).Mt.PoolExits c.pool c.mem.heap B x d.mem.heap :=
  Proofs.chain_project hw hc hr

theorem faults_project (hw : c.mem.WF)
    (hc : ∀ B e, Run root c B e → Current root e.pool e.mem) (hf : Faults root c) :
    (Std.model A).Mt.PoolFaults c.pool c.mem.heap :=
  Proofs.faults_project hw hc hf

theorem exits_realize {w' : Heap A} {x : X} (hw : c.mem.WF)
    (h : (Std.model A).Mt.PoolExits c.pool c.mem.heap B x w') :
    ∃ B' y d, Exits root c B' y d ∧ Res.mk B (x, w') = Res.mk B' (y, d.mem.heap) :=
  Proofs.exits_realize hw h

theorem certified_current {d : Config A X} (h : Certified root d) : Current root d.pool d.mem :=
  Proofs.certified_current h

theorem step_certified (hc : Certified root c) (hs : Step root c B d) : Certified root d :=
  Proofs.step_certified hc hs

theorem run_certified (hc : Certified root c) (hr : Run root c B d) : Certified root d :=
  Proofs.run_certified hc hr

theorem run_project (hc : Certified root c) (hr : Run root c B d) :
    (Std.model A).Mt.PoolReaches c.pool c.mem.heap d.pool d.mem.heap ∧
      ∀ x, d.pool.Done x → (Std.model A).Mt.PoolExits c.pool c.mem.heap B x d.mem.heap :=
  Proofs.run_project hc hr

theorem exits_project {x : X} (hc : Certified root c) (he : Exits root c B x d) :
    (Std.model A).Mt.withSched.Exits (SSA.run c.pool) c.mem.heap B x d.mem.heap :=
  Proofs.exits_project hc he

theorem diverges_project (hc : Certified root c) (hd : Diverges root c) :
    (Std.model A).Mt.PoolDiverges c.pool c.mem.heap :=
  Proofs.diverges_project hc hd

theorem reaches_realize (hw : c.mem.WF) (hr : (Std.model A).Mt.PoolReaches c.pool c.mem.heap u w') :
    ∃ B d, Run root c B d ∧ ∃ π : FinPerm A, π • u = d.pool ∧ π • w' = d.mem.heap :=
  Proofs.reaches_realize hw hr

theorem faults_realize (hw : c.mem.WF) (hf : (Std.model A).Mt.PoolFaults c.pool c.mem.heap) :
    Faults root c :=
  Proofs.faults_realize hw hf

theorem faults_iff (hw : c.mem.WF)
    (hc : ∀ B e, Run root c B e → Current root e.pool e.mem) :
    Faults root c ↔ (Std.model A).Mt.withSched.Faults (SSA.run c.pool) c.mem.heap :=
  Proofs.faults_iff hw hc

theorem diverges_realize (hw : c.mem.WF)
    (hd : (Std.model A).Mt.withSched.Diverges (SSA.run c.pool) c.mem.heap) : Diverges root c :=
  Proofs.diverges_realize hw hd

theorem diverges_iff (hc : Certified root c) :
    Diverges root c ↔ (Std.model A).Mt.withSched.Diverges (SSA.run c.pool) c.mem.heap :=
  Proofs.diverges_iff hc

theorem exits_iff (hc : Certified root c) (o : Res A (X × Heap A)) :
    (∃ B x d, Exits root c B x d ∧ o = Res.mk B (x, d.mem.heap)) ↔
      (Std.model A).Mt.withSched.ExitsTo (SSA.run c.pool) c.mem.heap o :=
  Proofs.exits_iff hc o

theorem out_eq (hc : Certified root c) :
    out root c = (Std.model A).Mt.withSched.out (SSA.run c.pool) c.mem.heap :=
  Proofs.out_eq hc

end

/-! ## Ownership and lock invariants -/

section
variable {A X : Type} [DecidableEq A] {m : Memory A} {h g : Heap A} {o : Owner A} {a : A}

theorem part_sc (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m o h) (ha : a ∉ h.dom) :
    RA.WF (m.partStore h a o) ∧ RA.SC (m.partStore h a o) a h.val :=
  Proofs.part_sc hw hj hv ha

variable [Infinite A] [Nominal A X] {c d : Config A X} {root ℓ : A} {B : Finset A}

theorem free_lock (hc : Certified root c) (hr : Run root c B d)
    (hl : d.pool.lk.val ℓ = some .free) :
    ∃ (R : Std.Fml A) (p : Part A (Heap A) (Std.Fml A)) (g : Heap A),
      p ∈ (Std.thr A).sem R ∧ Join p.1 g d.mem.heap ∧ Sees d.mem (.inr ℓ) p.1 ∧
        ∀ a ∉ p.1.dom, RA.WF (d.mem.partStore p.1 a (.inr ℓ)) ∧
          RA.SC (d.mem.partStore p.1 a (.inr ℓ)) a p.1.val :=
  Proofs.free_lock hc hr hl

theorem points_to_lock {p : Part A (Heap A) (Std.Fml A)} {x : A} {n : ℕ}
    (hp : p ∈ (Std.thr A).sem ⟨.ptAny x, n⟩) (hw : m.WF)
    (hj : Join p.1 g m.heap) (hs : Sees m (.inr ℓ) p.1) (ha : a ∉ p.1.dom) :
    ∃ w : RA.WStore A (Val A), w.1 = m.partStore p.1 a (.inr ℓ) ∧
      w ∈ (RA.viewLock (El := fun _ : Unit => Unit) (RA.cellInv x) a () ()).sat () :=
  Proofs.points_to_lock hp hw hj hs ha

end

/-! ## Closed-program soundness -/

section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {h g : Heap A} {m : Memory A}

theorem safeD_certified {tree : (Std.thr A).Tr X} {Q : Finset A → Set (X × Part A (Heap A) (Std.Fml A))}
    (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hs : (Std.model A).Mt.SafeD (Std.thr A).sem Q (fun _ => ∅)
      (insert root (supp m.heap)) tree (h, emp)) : Certified root (startAt root tree m) :=
  Proofs.safeD_certified hw hj hv hs

variable {c : Config A X}

/-- Transfer a standard partial triple on any certified pool at the given heap split. -/
theorem correct_of_triple {P : Set (Heap A)} {Q : Set (X × Heap A)}
    (hc : Certified root c) (hh : h ∈ P) (hj : Join h g c.mem.heap)
    (ht : (Std.model A).Mt.withSched.Triple (SSA.run c.pool) P Q) : Correct root c g Q :=
  Proofs.correct_of_triple hc hh hj ht

/-- Transfer a standard total triple, including completion from every reachable prefix. -/
theorem total_of_triple {P : Set (Heap A)} {Q : Set (X × Heap A)}
    (hc : Certified root c) (hh : h ∈ P) (hj : Join h g c.mem.heap)
    (ht : (Std.model A).Mt.withSched.TripleTotal (SSA.run c.pool) P Q) : Total root c g Q :=
  Proofs.total_of_triple hc hh hj ht

variable {T : Std.sig.Ty} {Q : CAssn (Std.thr A) [T]} {P : CAssn (Std.thr A) []} {φ : Fx}
  {r : CTm (Std.thr A) [] (.arr T) .reg}

theorem valid_certified (hvalid : CValidReg (.arr T Q φ) r P)
    (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hp : ((h, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    Certified root (startAt root (r.den PUnit.unit) m) :=
  Proofs.valid_certified hvalid hw hj hv hp

theorem valid_correct (hvalid : CValidReg (.arr T Q φ) r P)
    (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hp : ((h, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    Correct root (startAt root (r.den PUnit.unit) m) g (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  Proofs.valid_correct hvalid hw hj hv hp

theorem valid_total (hvalid : CValidRegT (.arr T ((Ref.obsA (Std.thr A) [T] ⊤ ∅).star Q) φ) r P)
    (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hp : ((h, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    Total root (startAt root (r.den PUnit.unit) m) g (Machine.plus (exitPostT Q)) :=
  Proofs.valid_total hvalid hw hj hv hp

variable {E : CEffAlg (Std.thr A)} {Ax : CAx (Std.thr A)} {ε : E.E []}

theorem typed_correct
    (hr : CDerOn (Std.specs A) E Ax CRule.NoEqEffect (.reg .part (.arr T Q φ) r P ε))
    (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hp : ((h, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    Correct root (startAt root (r.den PUnit.unit) m) g (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  Proofs.typed_correct hr hw hj hv hp

theorem typed_total
    (hr : CDerOn (Std.specs A) E Ax CRule.NoEqEffect
      (.reg .tot (.arr T ((Ref.obsA (Std.thr A) [T] ⊤ ∅).star Q) φ) r P ε))
    (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hp : ((h, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    Total root (startAt root (r.den PUnit.unit) m) g (Machine.plus (exitPostT Q)) :=
  Proofs.typed_total hr hw hj hv hp

end

/-! ## Examples and faults -/

section
variable {A : Type} [DecidableEq A] [Infinite A]

theorem fork_join_total (root : A) (g : Heap A) :
    Total root (start root (Std.prog1.den PUnit.unit) g) g (Machine.plus (exitPostT Std.post1)) :=
  Proofs.fork_join_total root g

theorem fork_join_value (root : A) (g : Heap A) :
    (∃ B d, Exits root (start root (Std.prog1.den PUnit.unit) g) B (Val.num 1) d) ∧
      ∀ B x d, Exits root (start root (Std.prog1.den PUnit.unit) g) B x d → x = Val.num 1 :=
  Proofs.fork_join_value root g

theorem lock_total (root : A) (g : Heap A) :
    Total root (start root (Std.prog2.den PUnit.unit) g) g (Machine.plus (exitPostT Std.post2)) :=
  Proofs.lock_total root g

theorem use_after_free_fault (root x : A) (v : Val A) :
    let c := start root ((useAfterFree (A := A)).den (PUnit.unit, x)) (Heap.single x v)
    ∃ d, Step root c ∅ d ∧ Fault root d ∧
      (Std.model A).Mt.PoolStep c.pool c.mem.heap ∅ d.pool d.mem.heap ∧
      (Std.model A).Mt.PoolFault d.pool d.mem.heap :=
  Proofs.use_after_free_fault root x v

theorem stale_read (t u x : A) (hu : u ≠ t) :
    let m := Memory.initial (Heap.single x (.num 0))
    let m' := m.write t x (.num 1) 1
    Access m t (Std.writeA x (.num 1)) ∅ PUnit.unit m' ∧ m'.WF ∧
      (∃ d, Access m' u (Std.readA x) ∅ (Val.num 0) d) ∧
      ¬ ∃ w, (Std.model A).Mt.ActStep (Std.readA x) m'.heap ∅ (Val.num 0) w :=
  Proofs.stale_read t u x hu

end

end
end SSA.RAModelBridge
