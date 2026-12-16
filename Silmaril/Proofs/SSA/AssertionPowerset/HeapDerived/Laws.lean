module

public import Silmaril.SSA.AssertionPowerset.HeapDerived.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.HeapTheory.Proofs

open _root_.SSA SSA.SepAlg
variable (D : Data) [DecidableEq D.Loc] {Γ : Ctx D.sig} {L : D.sig.LTy} {γ : D.spec.Env Γ}
    {U : Set D.State} {Q : Post D.State (D.spec.Exit L)} {f : Kind} {a : D.Input f}
    {l : D.Output f → D.Loc} {w : D.Output f → D.Val}

private theorem known_cell (h : Known D f a l w) (e : (D.spec.contract f a).Ghost) (x : D.Output f) :
    (D.spec.contract f a).post e x ⊆ {Heap.cell (l x) (w x)} := by
  cases h with
  | read => rintro _ ⟨rfl, rfl⟩; rfl
  | write | alloc => exact le_rfl

theorem load_typed (v : Tm D.sig .pure Γ D.addr) :
    D.spec.Typed (load D v) (fun δ _ => Set.range (Heap.cell (D.spec.interp.interpP v δ)))
      (fun δ x => {Heap.cell (D.spec.interp.interpP v δ) x}) := by
  rintro δ ⟨⟩
  apply Spec.der_iff.mpr
  rintro _ ⟨x, rfl⟩
  refine ⟨x, {emp}, ⟨_, _, rfl, rfl, join_emp _⟩, ?_⟩
  intro y
  rw [star_emp]
  rintro h ⟨e, eq⟩
  change h = Heap.cell (D.spec.interp.interpP v δ)
    (D.spec.interp.interpP (Γ := D.value :: Γ) (.var .z) ((δ, y) : D.spec.Env (D.value :: Γ)))
  simp only [Interp.interpP, Interp.var]
  exact e.symm ▸ eq

theorem load_not_plain (l : Tm D.sig .pure Γ D.addr) (v : Tm D.sig .pure Γ D.value)
    (δ : D.spec.Env Γ) : ¬ LEqv (load D l) (.app .stoup v) := by
  intro e
  have h := congrArg (fun r => (r δ .unit).1 emp) (Spec.eval_eq (C := D.spec) e)
  exact WithTop.coe_ne_top h.symm

variable [Infinite D.Loc]

theorem dead_read {p q : D.spec.Point L} {i : D.Loc} (rd : Front D p .read i (fun _ => q))
    (present : U ⊆ star (Set.range (Heap.cell i)) Set.univ) (typed : p.der U Q) :
    D.spec.EqDer (Law D) false false p q U Q := by
  apply Spec.EqDer.cover
  intro h hh
  obtain ⟨_, g, ⟨v, rfl⟩, _, j⟩ := present hh
  exact derive_law D (.read (v := v) rd) (Set.singleton_subset_iff.mpr ⟨_, g, rfl, trivial, j⟩)
    (.conseq typed (Set.singleton_subset_iff.mpr hh) le_rfl)

variable {v : Tm D.sig .pure Γ (D.sig.esrc f)} {r s : Reg D.sig (D.sig.etrg f :: Γ) L}

theorem after_known (k : Known D f (D.spec.interp.interpP v γ) l w)
    (d : D.spec.Der false (.op f v r) γ .unit U Q)
    (law : ∀ x, Law D ⟨r, (γ, x), .unit⟩ ⟨s, (γ, x), .unit⟩ {Heap.cell (l x) (w x)}) :
    D.spec.EqDer (Law D) false false ⟨.op f v r, γ, .unit⟩ ⟨.op f v s, γ, .unit⟩ U Q := by
  apply Spec.EqDer.cover
  intro h hh
  obtain ⟨e, g, hg, next⟩ := (Spec.op_inversion (C := D.spec) f v r).mp d h hh
  refine .conseq (.op e {g} rfl ?_) (Set.singleton_subset_iff.mpr hg) le_rfl
  intro x
  refine derive_law D (law x) ?_ (next x)
  rintro t ⟨a, b, ha, _, j⟩
  exact ⟨a, b, known_cell D k e x ha, trivial, j⟩

theorem after_read (k : Known D f (D.spec.interp.interpP v γ) l w)
    (d : D.spec.Der false (.op f v r) γ .unit U Q)
    (cont : D.Output f → D.Val → D.spec.Point L)
    (rd : ∀ x, Front D ⟨r, (γ, x), .unit⟩ .read (l x) (cont x))
    (sub : ∀ x, cont x (w x) = ⟨s, (γ, x), .unit⟩) :
    D.spec.EqDer (Law D) false false ⟨.op f v r, γ, .unit⟩ ⟨.op f v s, γ, .unit⟩ U Q :=
  after_known D k d fun x => sub x ▸ Law.read (rd x)

theorem after_write_same (k : Known D f (D.spec.interp.interpP v γ) l w)
    (d : D.spec.Der false (.op f v r) γ .unit U Q)
    (wr : ∀ x, Front D ⟨r, (γ, x), .unit⟩ .write (l x, w x) (fun _ => ⟨s, (γ, x), .unit⟩)) :
    D.spec.EqDer (Law D) false false ⟨.op f v r, γ, .unit⟩ ⟨.op f v s, γ, .unit⟩ U Q :=
  after_known D k d fun x => .writeSame (wr x)

theorem across {i : D.Loc} {z : D.Val} (e : (D.spec.contract f (D.spec.interp.interpP v γ)).Ghost)
    (F : Set D.State)
    (next : ∀ x, D.spec.Der false r (γ, x) .unit
      (star ((D.spec.contract f _).post e x) (star {Heap.cell i z} F)) Q)
    (law : ∀ x, Law D ⟨r, (γ, x), .unit⟩ ⟨s, (γ, x), .unit⟩ {Heap.cell i z}) :
    D.spec.EqDer (Law D) false false ⟨.op f v r, γ, .unit⟩ ⟨.op f v s, γ, .unit⟩
      (star ((D.spec.contract f _).pre e) (star {Heap.cell i z} F)) Q := by
  refine .op e (star {Heap.cell i z} F) rfl fun x => derive_law D (law x) ?_ (next x)
  rintro t ⟨a, b, _, ⟨c, g, hc, _, j⟩, m⟩
  obtain ⟨ag, _, jt⟩ := join_assoc j (join_comm m)
  exact ⟨c, ag, hc, trivial, jt⟩

theorem load_eq (l : Tm D.sig .pure Γ D.addr) (v : Tm D.sig .pure Γ D.value) :
    D.spec.Proves (Law D) false (load D l) (.app .stoup v)
      (fun δ _ => {Heap.cell (D.spec.interp.interpP l δ) (D.spec.interp.interpP v δ)})
      (fun δ _ => {Heap.cell (D.spec.interp.interpP l δ) (D.spec.interp.interpP v δ)}) := by
  rintro δ ⟨⟩
  let i := D.spec.interp.interpP l δ
  let z := D.spec.interp.interpP v δ
  let U : Set D.State := {Heap.cell i z}
  let Q : Post D.State D.Val := fun _ => U
  let jump : Reg D.sig (D.value :: Γ) (.arr D.value) := .app .stoup (.var .z)
  let a : D.spec.Point (.arr D.value) := ⟨load D l, δ, .unit⟩
  let b : D.spec.Point (.arr D.value) := ⟨jump, (δ, z), .unit⟩
  let c : D.spec.Point (.arr D.value) := ⟨.app .stoup v, δ, .unit⟩
  have edge : Spec.Step c b := by
    have e := Spec.Step.subst (C := D.spec) (P := .reg) (γ := δ) (x := .unit) ((Subst.id Γ).cons v) jump
    rw [D.spec.interp.subst_cons, D.spec.interp.subst_id] at e
    simp only [jump, LTm.subst, Tm.subst, Subst.cons, Tm.up_pure] at e
    exact e
  have typed : c.der U Q := Spec.der_iff.mpr le_rfl
  have tb := (Spec.step_der edge U Q).mp typed
  have law : Law D a b U := .read (v := z) (Front.op (D := D) (f := .read) (γ := δ) l jump)
  have hu : U ⊆ star U Set.univ := fun h hh => ⟨h, emp, hh, trivial, join_emp h⟩
  exact .trans (.schema law hu ((law_typing D law hu).mpr tb) tb) (.symm (.step edge typed))

end Silmaril.SSA.AssertionPowerset.HeapTheory.Proofs
