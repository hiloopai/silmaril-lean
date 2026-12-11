module

public import Silmaril.X86.ABI.Contract.Defs
import Silmaril.Proofs.X86.ABI.Contract.Laws

/-! # Bounds, overlap, refinement and projections of ABI contracts -/

@[expose] public section

namespace Silmaril.X86.ABI

variable {m n i : Nat} {R α : Type} {width : R → Nat}

namespace Span

@[simp] theorem mk?_isSome (limit base size : Nat) :
    (mk? limit base size).isSome ↔ base < limit ∧ base + size ≤ limit := by
  unfold mk?
  split <;> simp_all

@[simp] theorem mk?_self (s : Span n) : mk? n s.base s.size = some s := by
  simp [mk?, s.valid]

theorem Contains.lt_limit {s : Span n} (h : s.Contains i) : i < n :=
  Nat.lt_of_lt_of_le h.2 s.valid.2

theorem contains_offset (s : Span n) (j : Nat) : s.Contains (s.base + j) ↔ j < s.size := by
  unfold Contains stop
  omega

theorem overlaps_iff (s : Span m) (t : Span n) :
    s.Overlaps t ↔ ∃ i, s.Contains i ∧ t.Contains i :=
  Proofs.X86.ABI.Contract.span_overlaps s t

theorem overlaps_comm (s : Span m) (t : Span n) : s.Overlaps t ↔ t.Overlaps s := by
  simp only [Overlaps, Nat.max_comm, Nat.min_comm]

theorem disjoint_iff (s : Span m) (t : Span n) :
    ¬ s.Overlaps t ↔ s.size = 0 ∨ t.size = 0 ∨ s.stop ≤ t.base ∨ t.stop ≤ s.base := by
  unfold Overlaps stop
  omega

end Span

namespace RegRange

@[simp] theorem mk?_isSome (r : R) (lo size : Nat) :
    (mk? width r lo size).isSome ↔ lo < width r ∧ lo + size ≤ width r := by
  simp [mk?]

theorem extract_bit (s : RegRange width) (get : (r : R) → BitVec (width r))
    (j : Nat) (h : j < s.bits.size) :
    (s.extract get).getLsbD j = (get s.reg).getLsbD (s.bits.base + j) := by
  simp [extract, h]

theorem Contains.lt_width {s : RegRange width} {r : R} (h : s.Contains r i) : i < width r :=
  h.1 ▸ h.2.lt_limit

theorem overlaps_iff (s t : RegRange width) :
    s.Overlaps t ↔ ∃ r i, s.Contains r i ∧ t.Contains r i :=
  Proofs.X86.ABI.Contract.reg_overlaps s t

end RegRange

namespace Ranges

variable {s t u s' t' : Ranges α}

theorem Refines.refl (s : Ranges α) : s.Refines s :=
  ⟨fun _ h => h, fun h => ⟨h, fun _ hx => hx⟩⟩

theorem refines_unknown (s : Ranges α) : s.Refines unknown := by
  simp [Refines, unknown]

theorem Refines.trans (h : s.Refines t) (k : t.Refines u) : s.Refines u :=
  Proofs.X86.ABI.Contract.refines_trans h k

theorem Refines.append (h : s.Refines s') (k : t.Refines t') :
    (s.append t).Refines (s'.append t') :=
  Proofs.X86.ABI.Contract.refines_append h k

theorem test_true (s : Ranges α) (p : α → Bool) :
    s.test p = some true ↔ ∃ x ∈ s.known, p x = true :=
  Proofs.X86.ABI.Contract.test_true s p

theorem test_false (s : Ranges α) (p : α → Bool) :
    s.test p = some false ↔ s.complete = true ∧ ∀ x ∈ s.known, p x = false :=
  Proofs.X86.ABI.Contract.test_false s p

/-- A definite answer holds in every refinement, including every exact completion. -/
theorem Refines.test (h : s.Refines t) (p : α → Bool) {b : Bool}
    (ht : t.test p = some b) : s.test p = some b :=
  Proofs.X86.ABI.Contract.test_refines h p ht

end Ranges

namespace Footprint

variable {s t u s' t' : Footprint width}

theorem Refines.refl (s : Footprint width) : s.Refines s := ⟨.refl _, .refl _⟩

theorem Refines.trans (h : s.Refines t) (k : t.Refines u) : s.Refines u :=
  ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem Refines.append (h : s.Refines s') (k : t.Refines t') :
    (s.append t).Refines (s'.append t') :=
  ⟨h.1.append k.1, h.2.append k.2⟩

theorem refines_forgetMemory (s : Footprint width) : s.Refines s.forgetMemory :=
  ⟨.refl _, s.memory.refines_unknown⟩

theorem overlapsMem_true (s : Footprint width) (r : ByteRange) :
    s.overlapsMem r = some true ↔
      ∃ t ∈ s.memory.known, ∃ i, r.Contains i ∧ t.Contains i := by
  simp only [overlapsMem, Ranges.test_true, decide_eq_true_eq, ← Span.overlaps_iff]

theorem overlapsMem_false (s : Footprint width) (r : ByteRange) :
    s.overlapsMem r = some false ↔
      s.memory.complete = true ∧ ∀ t ∈ s.memory.known, ¬ r.Overlaps t := by
  simp only [overlapsMem, Ranges.test_false, decide_eq_false_iff_not]

theorem overlapsReg_true [DecidableEq R] (s : Footprint width) (r : RegRange width) :
    s.overlapsReg r = some true ↔
      ∃ t ∈ s.registers.known, ∃ reg i, r.Contains reg i ∧ t.Contains reg i := by
  simp only [overlapsReg, Ranges.test_true, decide_eq_true_eq, ← RegRange.overlaps_iff]

theorem overlapsReg_false [DecidableEq R] (s : Footprint width) (r : RegRange width) :
    s.overlapsReg r = some false ↔
      s.registers.complete = true ∧ ∀ t ∈ s.registers.known, ¬ r.Overlaps t := by
  simp only [overlapsReg, Ranges.test_false, decide_eq_false_iff_not]

theorem Refines.overlapsMem (h : s.Refines t) {r : ByteRange} {b : Bool}
    (ht : t.overlapsMem r = some b) : s.overlapsMem r = some b :=
  h.2.test _ ht

theorem Refines.overlapsReg [DecidableEq R] (h : s.Refines t) {r : RegRange width} {b : Bool}
    (ht : t.overlapsReg r = some b) : s.overlapsReg r = some b :=
  h.1.test _ ht

end Footprint

namespace Contract

variable {I B A B' A' B'' A'' : Type} (c : Contract I B A width)

theorem dispatch_some {select : B → Option I} {b : B} {a : A} {i : I}
    (h : select b = some i) : c.Dispatch select b a ↔ c.Step i b a := by
  simp [Dispatch, h]

theorem dispatch_none {select : B → Option I} {b : B} {a : A}
    (h : select b = none) : ¬ c.Dispatch select b a := by
  simp [Dispatch, h]

theorem comap_relates (before : B' → B) (after : A' → A)
    (i : I) (b : B') (x : c.Arguments i) (a : A') (y : c.ReturnValue i) :
    (c.comap before after).Relates i b x a y ↔ c.Relates i (before b) x (after a) y :=
  Iff.rfl

theorem via_relates (before : B' → B → Prop) (after : A' → A → Prop)
    (i : I) (b : B') (x : c.Arguments i) (a : A') (y : c.ReturnValue i) :
    (c.via before after).Relates i b x a y ↔
      ∃ s t, before b s ∧ after a t ∧ c.Relates i s x t y :=
  Proofs.X86.ABI.Contract.via_relates c before after i b x a y

theorem via_graph (before : B' → B) (after : A' → A)
    (i : I) (b : B') (x : c.Arguments i) (a : A') (y : c.ReturnValue i) :
    (c.via (fun s t => before s = t) (fun s t => after s = t)).Relates i b x a y ↔
      (c.comap before after).Relates i b x a y := by
  simp [via_relates, comap_relates]

namespace Projection

variable {c} {d : Contract I B' A' width} {e : Contract I B'' A'' width}
  (p : Projection d c) {i : I} {b : B'} {a : A'} {k : d.Context i}
  {x : d.Arguments i} {y : d.ReturnValue i}

theorem holds (h : d.Holds i b k x a y) :
    c.Holds i (p.before b) (p.context i k) (p.args i x) (p.after a) (p.result i y) :=
  ⟨p.pre i b k x h.1, p.post i b k x a y h⟩

theorem relates (h : d.Relates i b x a y) :
    c.Relates i (p.before b) (p.args i x) (p.after a) (p.result i y) :=
  h.elim fun k hk => ⟨p.context i k, p.holds hk⟩

theorem step (h : d.Step i b a) : c.Step i (p.before b) (p.after a) := by
  obtain ⟨x, y, hxy⟩ := h
  exact ⟨p.args i x, p.result i y, p.relates hxy⟩

theorem dispatch {fine : B' → Option I} {coarse : B → Option I}
    (agree : fine b = coarse (p.before b)) (h : d.Dispatch fine b a) :
    c.Dispatch coarse (p.before b) (p.after a) := by
  obtain ⟨j, hj, hs⟩ := h
  exact ⟨j, agree.symm.trans hj, p.step hs⟩

theorem locations (phase : Phase) (q : Query (c.Field i)) :
    (d.locations i k x y phase ⟨p.field i q.field, q.direction, q.role⟩).Refines
      (c.locations i (p.context i k) (p.args i x) (p.result i y) phase q) := by
  cases phase
  · exact p.inputs i k x _ _ _
  · exact p.outputs i k x y _ _ _

/-- Compose the state and payload maps forward, and the field maps backward. -/
def comp (q : Projection e d) : Projection e c where
  before := p.before ∘ q.before
  after := p.after ∘ q.after
  context i := p.context i ∘ q.context i
  args i := p.args i ∘ q.args i
  result i := p.result i ∘ q.result i
  field i := q.field i ∘ p.field i
  pre i b k x h := p.pre i _ _ _ (q.pre i b k x h)
  post i _ _ _ _ _ h := p.post i _ _ _ _ _ (q.holds h)
  inputs i k x f dir role := (q.inputs i k x _ dir role).trans (p.inputs i _ _ f dir role)
  outputs i k x y f dir role := (q.outputs i k x y _ dir role).trans (p.outputs i _ _ _ f dir role)

end Projection

def comapProjection (before : B' → B) (after : A' → A) :
    Projection (c.comap before after) c where
  before := before
  after := after
  context _ := id
  args _ := id
  result _ := id
  field _ := id
  pre _ _ _ _ h := h
  post _ _ _ _ _ _ h := h.2
  inputs _ _ _ _ _ _ := .refl _
  outputs _ _ _ _ _ _ _ := .refl _

/-- Project to a base that already knows some memory locations, such as stack
slots. The new memory descriptions must refine both sets of base queries. -/
def forgetTo (e : c.Enrichment)
    (ins : ∀ i k x q, (e.inputs i k x q).Refines (c.inputs i k x.1 q).memory)
    (outs : ∀ i k x y q, (e.outputs i k x y q).Refines (c.outputs i k x.1 y.1 q).memory) :
    Projection (c.enrich e) c where
  before := id
  after := id
  context _ := id
  args _ x := x.1
  result _ y := y.1
  field _ := id
  pre _ _ _ _ h := h.1
  post _ _ _ _ _ _ h := h.2.1
  inputs i k x f d r := ⟨.refl _, ins i k x ⟨f, d, r⟩⟩
  outputs i k x y f d r := ⟨.refl _, outs i k x y ⟨f, d, r⟩⟩

/-- Forget the dependent payloads. The target exposes only register queries. -/
def forget (e : c.Enrichment) : Projection (c.enrich e) c.registerQueries :=
  c.registerQueries.forgetTo ⟨e.Input, e.Output, e.pre, e.post, e.inputs, e.outputs⟩
    (fun _ _ _ _ => Ranges.refines_unknown _)
    (fun _ _ _ _ _ => Ranges.refines_unknown _)

theorem enrich_relates (e : c.Enrichment) {i : I} {b : B} {x : Sigma (e.Input i)}
    {a : A} {y : Sigma (e.Output i)} (h : (c.enrich e).Relates i b x a y) :
    c.Relates i b x.1 a y.1 := (c.forget e).relates h

end Contract
end Silmaril.X86.ABI
