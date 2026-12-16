module

public import Silmaril.SSA.PowersetComparison.Reserve.Defs

/-! New comparison with a restricted allocator for Neel Krishnaswami's
powerset calculus. The schema induction follows AssertionPowerset.HeapRules. -/

public section

namespace Silmaril.SSA.PowersetComparison.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset HeapTheory Silmaril.Relational.UB

variable {X V Y : Type} [DecidableEq X] (B : Set X)

theorem wp_allocIn (v : V) (h : Heap X V) (Q : X × Heap X V → Prop) :
    Catastrophic.wp Q (allocIn B v h) ↔ ∀ i ∈ B, h.get i = none → Q (i, h.put i (some v)) := by
  constructor
  · exact fun k i b h => k _ ⟨b, h, rfl⟩
  · rintro k ⟨i, w⟩ ⟨b, e, z⟩
    change w = h.put i (some v) at z
    subst w
    exact k i b e

omit [DecidableEq X] in
theorem vacant (hb : B.Infinite) (h : Heap X V) : ∃ i ∈ B, h.get i = none := by
  by_contra! bad
  exact hb (h.finite.subset bad)

private theorem alloc_write (v w : V) (k : X → Beh (Heap X V) Y) :
    seq (allocIn B v) (fun i => seq (Heap.write i w) (fun _ => k i)) =
      seq (allocIn B w) k := by
  funext h
  apply wp_ext
  intro Q
  simp only [seq, Catastrophic.wp_bind, wp_allocIn, Heap.write, Heap.get_put,
    Catastrophic.wp_pure, Heap.put_put]

private theorem alloc_free (hb : B.Infinite) (v : V) :
    seq (allocIn B v) Heap.free = ret () := by
  funext h
  apply wp_ext
  intro Q
  simp only [seq, ret, Catastrophic.wp_bind, wp_allocIn, Heap.free, Heap.get_put,
    Catastrophic.wp_pure, Heap.put_put]
  constructor
  · intro k
    obtain ⟨i, b, hi⟩ := vacant B hb h
    simpa only [← hi, Heap.put_get] using k i b hi
  · intro k i _ hi
    rwa [← hi, Heap.put_get]

theorem alloc_exact (v : V) : Exact {Heap.empty} (allocIn B v) := by
  rintro _ rfl g w j Q
  have eq : w = g := join_func j (join_comm (join_emp g))
  subst w
  rw [wp_allocIn]
  constructor
  · intro k i a o u hu
    change i ∈ B ∧ _ ∧ a = Heap.cell i v at o
    rw [o.2.2] at hu
    obtain ⟨hi, rfl⟩ := Heap.union_cell.mp hu
    exact k i o.1 hi
  · intro k i b hi
    exact k i (Heap.cell i v) ⟨b, rfl, rfl⟩ _ (Heap.union_cell.mpr ⟨hi, rfl⟩)

variable (D : Data) [DecidableEq D.Loc] (B : Set D.Loc)
  {L : D.sig.LTy} {p q : D.spec.Point L}

/-- The four original contracts permit this implementation even with a finite supply. -/
theorem valid : (replace D.spec (reserve D B)).Valid := by
  intro f a e
  cases f with
  | read => exact Heap.op_valid (.read a e)
  | write => exact Heap.op_valid (.write a.1 a.2)
  | free => exact Heap.op_valid (.free a)
  | alloc =>
    apply exact_triple (alloc_exact B a)
    rintro _ rfl i u h
    exact h.2.2

private theorem properties (f : Kind) (a : D.Input f) (e : (D.spec.contract f a).Ghost) :
    let P := (D.spec.contract f a).pre e
    let c := reserve D B f a
    Exact P c ∧ (f ≠ .free → NoFree P c) ∧ (f ≠ .alloc → NoAlloc P c) := by
  cases f with
  | read =>
    let o := Heap.Op.read a e
    exact ⟨Heap.op_exact o, fun _ => Heap.op_noFree o rfl, fun _ => Heap.op_noAlloc o rfl⟩
  | write =>
    let o := Heap.Op.write a.1 a.2
    exact ⟨Heap.op_exact o, fun _ => Heap.op_noFree o rfl, fun _ => Heap.op_noAlloc o rfl⟩
  | free =>
    exact ⟨Heap.op_exact (.free a), fun h => (h rfl).elim, fun _ => Heap.op_noAlloc (.free a) rfl⟩
  | alloc =>
    refine ⟨alloc_exact B a, ?_, fun h => (h rfl).elim⟩
    rintro _ _ rfl _ _ _ g _
    exact ⟨g, join_comm (join_emp g)⟩

private theorem independent (f g : Kind) (a : D.Input f) (b : D.Input g)
    (e : (D.spec.contract f a).Ghost) (e' : (D.spec.contract g b).Ghost)
    (h : f.independent g) :
    Commutes (star ((D.spec.contract f a).pre e) ((D.spec.contract g b).pre e'))
      (reserve D B f a) (reserve D B g b) := by
  obtain ⟨ef, ff, af⟩ := properties D B f a e
  obtain ⟨eg, fg, ag⟩ := properties D B g b e'
  exact exact_commutes ef eg (h.1.imp ff ag) (h.2.imp fg af)

private noncomputable abbrev run (p : D.spec.Point L) := (point (reserve D B) p).eval.1

private theorem steps (s : Relation.EqvGen Spec.Step p q) : run D B p = run D B q := by
  induction s with
  | rel _ _ h => exact congrArg Prod.fst (Spec.step_eval (step (reserve D B) h))
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h k => exact h.trans k

private theorem front {f : Kind} {a : D.Input f} {k : D.Output f → D.spec.Point L}
    (h : Front D p f a k) : run D B p = seq (reserve D B f a) (fun x => run D B (k x)) := by
  induction h with
  | op v _ => rw [value (reserve D B) v]; rfl
  | change s _ g i =>
    rw [steps D B s, i]
    exact congrArg (seq _) (funext fun x => steps D B (g x))

/-- An infinite supply validates all six heap schemas and every permitted exchange. -/
theorem models (hb : B.Infinite) :
    (replace D.spec (reserve D B)).Models (transport (reserve D B) (Law D)) := by
  rintro L _ _ F ⟨p, q, h, rfl, rfl⟩
  change Agree F (run D B p) (run D B q)
  cases h with
  | read f =>
    rintro _ rfl g w j
    rw [front D B f, (Heap.union_cell.mp j).2]
    exact Heap.read_known (Heap.get_put ..) _
  | @writeSame l v k f =>
    rintro _ rfl g w j
    rw [front D B f, (Heap.union_cell.mp j).2]
    exact Heap.write_same (Heap.get_put g l (some v)) (run D B (k ()))
  | @writeWrite q l v w k h h' =>
    rw [front D B h, front D B h']
    change Agree _ (seq (Heap.write l v) (fun _ => seq (Heap.write l w) _)) _
    rw [← seq_assoc, Heap.write_write]
    exact fun _ _ _ _ _ => rfl
  | @writeFree q l v k h h' =>
    rw [front D B h, front D B h']
    change Agree _ (seq (Heap.write l v) (fun _ => seq (Heap.free l) _)) _
    rw [← seq_assoc, Heap.write_free]
    exact fun _ _ _ _ _ => rfl
  | @allocWrite q v w k k' h i j =>
    rw [front D B h, funext (fun l => front D B (i l)), front D B j]
    exact fun _ _ _ a _ => congrFun (alloc_write B v w (fun l => run D B (k' l))) a
  | @allocFree q v k h i =>
    rw [front D B h, funext (fun l => front D B (i l))]
    change Agree _ (seq (allocIn B v) (fun l => seq (Heap.free l) (fun _ => run D B q))) _
    rw [← seq_assoc, alloc_free B hb, ret_seq]
    exact fun _ _ _ _ _ => rfl
  | commute k e e' h a b c d =>
    rw [front D B a, funext (fun y => front D B (b y)), front D B c,
      funext (fun y => front D B (d y))]
    exact independent D B _ _ _ _ e e' h _ fun x y => run D B (k x y)

/-- Necessary condition for derivability without the optional extensionality rule. -/
theorem every_supply (hb : B.Infinite) {U : Set D.State} {Q : Post D.State (D.spec.Exit L)}
    {fr : Bool} (h : D.spec.EqDer (Law D) false fr p q U Q) :
    Equal U (point (reserve D B) p).eval.1 (point (reserve D B) q).eval.1 Q := by
  exact Spec.eqder_sound (valid D B) (models D B hb) (change_model (reserve D B) h)

end Silmaril.SSA.PowersetComparison.Proofs
