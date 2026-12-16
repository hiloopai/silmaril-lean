module

public import Silmaril.SSA.AssertionPowerset.HeapRules.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.HeapTheory.Proofs

open _root_.SSA SSA.SepAlg
variable (D : Data) [DecidableEq D.Loc] {L : D.sig.LTy}
    {p q : D.spec.Point L}

private theorem steps (s : Relation.EqvGen Spec.Step p q) : p.eval = q.eval := by
  induction s with
  | rel _ _ h => exact Spec.step_eval h
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h k => exact h.trans k

theorem front_run {f : Kind} {a : D.Input f} {k : D.Output f → D.spec.Point L}
    (h : Front D p f a k) : p.eval.1 = seq (D.spec.impl.eop f a) (fun x => (k x).eval.1) := by
  induction h with
  | op => rfl
  | change s _ g i =>
    rw [steps D s, i]
    exact congrArg (seq _) (funext fun x => congrArg Prod.fst (steps D (g x)))

private theorem properties (f : Kind) (a : D.Input f) (e : (D.spec.contract f a).Ghost) :
    ∃ o : Heap.Op D.Loc D.Val (D.Output f), o.run = D.spec.impl.eop f a ∧
      o.pre = (D.spec.contract f a).pre e ∧
      (f ≠ .free → o.frees = false) ∧ (f ≠ .alloc → o.allocates = false) := by
  cases f with
  | read => exact ⟨.read a e, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | write => exact ⟨.write a.1 a.2, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | free => exact ⟨.free a, rfl, rfl, fun h => (h rfl).elim, fun _ => rfl⟩
  | alloc => exact ⟨.alloc a, rfl, rfl, fun _ => rfl, fun h => (h rfl).elim⟩

theorem independent (f g : Kind) (a : D.Input f) (b : D.Input g)
    (e : (D.spec.contract f a).Ghost) (e' : (D.spec.contract g b).Ghost)
    (h : f.independent g) :
    Commutes (star ((D.spec.contract f a).pre e) ((D.spec.contract g b).pre e'))
      (D.spec.impl.eop f a) (D.spec.impl.eop g b) := by
  obtain ⟨o, ro, po, fo, ao⟩ := properties D f a e
  obtain ⟨v, rv, pv, fv, av⟩ := properties D g b e'
  rw [← po, ← pv, ← ro, ← rv]
  exact Heap.op_commutes o v ⟨h.1.imp fo av, h.2.imp fv ao⟩

theorem models [Infinite D.Loc] : D.spec.Models (Law D) := by
  intro L p q F h
  cases h with
  | read f =>
    rintro _ rfl g w j
    rw [front_run D f, (Heap.union_cell.mp j).2]
    exact Heap.read_known (Heap.get_put ..) _
  | @writeSame l v k f =>
    rintro _ rfl g w j
    rw [front_run D f, (Heap.union_cell.mp j).2]
    exact Heap.write_same (Heap.get_put g l (some v)) (k ()).eval.1
  | @writeWrite q l v w k h h' =>
    rw [front_run D h, front_run D h']
    change Agree _ (seq (Heap.write l v) (fun _ => seq (Heap.write l w) _)) _
    rw [← seq_assoc, Heap.write_write]
    exact fun _ _ _ _ _ => rfl
  | @writeFree q l v k h h' =>
    rw [front_run D h, front_run D h']
    change Agree _ (seq (Heap.write l v) (fun _ => seq (Heap.free l) _)) _
    rw [← seq_assoc, Heap.write_free]
    exact fun _ _ _ _ _ => rfl
  | @allocWrite q v w k k' h i j =>
    rw [front_run D h, funext (fun l => front_run D (i l)), front_run D j]
    exact fun _ _ _ a _ => congrFun (Heap.alloc_write v w (fun l => (k' l).eval.1)) a
  | @allocFree q v k h i =>
    rw [front_run D h, funext (fun l => front_run D (i l))]
    change Agree _ (seq (Heap.alloc v) (fun l => seq (Heap.free l) (fun _ => q.eval.1))) _
    rw [← seq_assoc, Heap.alloc_free, ret_seq]
    exact fun _ _ _ _ _ => rfl
  | commute k e e' h a b c d =>
    rw [front_run D a, funext (fun y => front_run D (b y)), front_run D c,
      funext (fun y => front_run D (d y))]
    exact independent D _ _ _ _ e e' h _ fun x y => (k x y).eval.1

theorem law_typing [Infinite D.Loc] {U F : Set D.State} {Q : Post D.State (D.spec.Exit L)}
    (h : Law D p q F) (hu : U ⊆ star F Set.univ) : p.der U Q ↔ q.der U Q := by
  have e := agree_frame (models D p q F h) Set.univ
  unfold Spec.Point.der
  rw [Spec.der_iff, Spec.der_iff, need_eq_wp (valid D) (precise D),
    need_eq_wp (valid D) (precise D)]
  constructor
  · intro a h hh f w j
    rw [show D.spec.run q.t q.γ q.x w = D.spec.run p.t p.γ p.x w from (e h (hu hh) f w j).symm]
    exact a hh f w j
  · intro a h hh f w j
    rw [show D.spec.run p.t p.γ p.x w = D.spec.run q.t q.γ q.x w from e h (hu hh) f w j]
    exact a hh f w j

theorem derive_law [Infinite D.Loc] {U F : Set D.State} {Q : Post D.State (D.spec.Exit L)}
    (h : Law D p q F) (hu : U ⊆ star F Set.univ) (hp : p.der U Q) :
    D.spec.EqDer (Law D) false false p q U Q :=
  .schema h hu hp ((law_typing D h hu).mp hp)

theorem regions {Γ Δ : Ctx D.sig} {M : D.sig.LTy} {P B : D.sig.CTy}
    {t : LTm D.sig Γ L P} {s : LTm D.sig Δ M B}
    {γ : D.spec.Env Γ} {δ : D.spec.Env Δ} {x : D.spec.Arg P} {y : D.spec.Arg B}
    {U V : Set D.State} {Q : Post D.State (D.spec.Exit L)} {R : Post D.State (D.spec.Exit M)}
    (dt : D.spec.Der true t γ x U Q) (ds : D.spec.Der true s δ y V R)
    (h : ∀ f ∈ Spec.uses t, ∀ g ∈ Spec.uses s, Kind.independent f g) :
    Commutes (star U V) (D.spec.run t γ x) (D.spec.run s δ y) := by
  apply Spec.typed_commute (valid D) dt ds
  rintro _ ⟨f, hf, a, e, rfl⟩ _ ⟨g, hg, b, e', rfl⟩
  exact independent D f g a b e e' (h f hf g hg)

theorem complete_with_heap_rules [Infinite D.Loc] {Γ : Ctx D.sig} {P : D.sig.CTy}
    {t s : LTm D.sig Γ L P} {U : D.spec.Refine Γ P} {Q : D.spec.Refine Γ (.lab L)} :
    D.spec.Proves (Law D) true t s U Q ↔ D.spec.Equivalent t s U Q :=
  complete D (models D)

end Silmaril.SSA.AssertionPowerset.HeapTheory.Proofs
