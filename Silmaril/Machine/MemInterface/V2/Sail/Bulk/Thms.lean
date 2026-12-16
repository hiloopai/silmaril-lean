module

public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Bulk.Loop
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Bulk.Contract

/-! # Reduct laws and byte-loop correctness -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Bulk

open CategoryTheory

variable {I : Interface.{0, 0}} {T E S α : Type} {a b c : Mask}

theorem reduct_id (h : a ≤ a) : reduct I T E h = 𝟭 (Model I T E a) := rfl

theorem reduct_comp (f : a ≤ b) (g : b ≤ c) (h : a ≤ c) :
    reduct I T E g ⋙ reduct I T E f = reduct I T E h := rfl

theorem reduct_forget (h : a ≤ b) :
    reduct I T E h ⋙ forget I T E a = forget I T E b := rfl

theorem reduct_attach (h : a ≤ b) (M : Extension.Model I T E) (p : Port T M.State α) :
    (reduct I T E h).obj (attach b M p) = attach a M p := rfl

theorem forget_attach (M : Extension.Model I T E) (p : Port T M.State α) :
    (forget I T E a).obj (attach a M p) = M := rfl

instance : IsEmpty (api Mask.empty).Cmd where
  false c := by
    have h := c.property
    cases e : c.val.op.kind <;> simp [e, Mask.has, Mask.empty] at h

theorem valid_iff (p : Policy) (perm : Nat → Nat → Bool) (x n : Nat) :
    p.valid perm x n = true ↔ x < p.limit ∧ x + n ≤ p.limit ∧ perm x n = true := by
  simp [Policy.valid, and_assoc]

theorem truncation (v : Int) : (BitVec.ofInt 8 v).toNat = (v % 256).toNat :=
  BitVec.toNat_ofInt v

/-- Equality at every offset includes any initialization and provenance fields. -/
theorem inside (q : Input α) (h : Heap α) (d n i : Nat) (hi : i < n) :
    paint q d 0 n h (d+i) = q.get h i := by
  simp [paint, hi]

theorem outside (q : Input α) (h : Heap α) (d n x : Nat) (hx : x < d ∨ d+n ≤ x) :
    paint q d 0 n h x = h x := by
  unfold paint
  rw [ite_eq_right (by omega)]

theorem paint_empty (q : Input α) (d k : Nat) (h : Heap α) : paint q d k 0 h = h :=
  Proofs.empty q d k h

/-- Forward for a left shift, backward for a right shift. -/
theorem walk_eq (q : Input α) (d k n : Nat) (h : Heap α) :
    walk (q.backward d) q d k n h = paint q d k n h :=
  Proofs.walk_eq q d k n h

/-- Lift any local implementation of a byte iteration to the full span. -/
theorem replay (q : Input α) (d k n : Nat) (h : Heap α) (embed : Heap α → S)
    (step : Nat → S → S → Prop)
    (one : ∀ i, k ≤ i → i < k+n → ∀ u, u (d+i) = h (d+i) → q.get u i = q.get h i →
      step i (embed u) (embed (put u (d+i) (q.get u i)))) :
    Chain step (q.backward d) k n (embed h) (embed (paint q d k n h)) :=
  Proofs.replay q d k n h embed step one

theorem check_ok (p : Policy) (c : Call) (y : Nat) :
    p.check c = some (.ok y) ↔ Allowed p c ∧ y = c.dst :=
  Proofs.check_ok p c y

/-- The numeric test is exact for resolved byte locations, including empty spans. -/
theorem disjoint_iff (d x n : Nat) :
    disjoint d x n = true ↔ ∀ i < n, ∀ j < n, d+i ≠ x+j :=
  Proofs.disjoint_iff d x n

theorem overlap_ub (p : Policy) (d x n : Nat) (dst : p.valid p.writable d n = true)
    (src : p.valid p.readable x n = true) (overlap : disjoint d x n = false) :
    p.check ⟨d, .memcpy x, n⟩ = some (.ub .overlap) := by
  simp [Policy.check, Op.kind, Op.source, dst, src, overlap]

/-- An exact characterization of successful replies and joint post-states. -/
theorem spec_ok (p : Port T S α) (t : T) (c : Call) (s u : S) (y : Nat) :
    p.spec t c s = some (.ok y, u) ↔
      Allowed (p.policy t s) c ∧ y = c.dst ∧
      u = p.replace s (paint (c.op.input p.fresh) c.dst 0 c.count (p.view s)) :=
  Proofs.spec_ok p t c s u y

/-- Agreement on disjoint spans includes blocked and faulting outcomes. -/
theorem copy_via_move (p : Port T S α) (t : T) (s : S) (d x n : Nat)
    (hd : disjoint d x n = true) :
    p.spec t ⟨d, .memcpy x, n⟩ s = p.spec t ⟨d, .memmove x, n⟩ s :=
  Proofs.copy_move p t s d x n hd

theorem paint_self (d n : Nat) (h : Heap α) : paint (.bytes d) d 0 n h = h :=
  Proofs.self d n h

/-- The policy must authorize the smaller accesses throughout the loop. -/
theorem move_via_copies (p : Port T S α) (t : T) (s u : S) (d x n : Nat)
    (ok : p.spec t ⟨d, .memmove x, n⟩ s = some (.ok d, u))
    (permit : ∀ i < n, ∀ h : Heap α, h (d+i) = p.view s (d+i) → h (x+i) = p.view s (x+i) →
      let a := p.policy t (p.replace s h)
      a.valid a.writable (d+i) 1 = true ∧ a.valid a.readable (x+i) 1 = true ∧
      a.access (d+i) (some (x+i)) 1 = .isolated) :
    Pieces p t d x n s u :=
  Proofs.pieces p t s u d x n ok permit

/-- Every completed decomposition realizes the authorized move, with identical post-state. -/
theorem pieces_refine (p : Port T S α) (t : T) (s u : S) (d x n : Nat)
    (guard : Allowed (p.policy t s) ⟨d, .memmove x, n⟩)
    (run : Pieces p t d x n s u) :
    p.spec t ⟨d, .memmove x, n⟩ s = some (.ok d, u) :=
  Proofs.pieces_refine p t s u d x n guard run

/-- Exact agreement on replies (including UB), lack of a step and the whole state. -/
theorem loop_eq_spec (p : Port T S α) : p.loop = p.spec := by
  unfold Port.loop Port.spec
  congr 1
  funext q d n h; exact walk_eq q d 0 n h

theorem zero_unchanged (p : Port T S α) (t : T) (d : Nat) (op : Op) (s u : S)
    (ok : p.spec t ⟨d, op, 0⟩ s = some (.ok d, u)) : u = s := by
  rw [((spec_ok ..).mp ok).2.2, paint_empty, p.unchanged]

variable {β : Type} {M N : Extension.Model I T E} {f : M ⟶ N}
  {p : Port T M.State α} {q : Port T N.State β} {g : α → β}

theorem Compatible.spec_map (h : Compatible f p q g) (t : T) (c : Call) (s : M.State) :
    q.spec t c (f.fn s) = (p.spec t c s).map (fun (r, u) => (r, f.fn u)) :=
  Proofs.natural h t c s

/-- The same state map simulates the added handler, with unchanged events. -/
@[expose] def Compatible.lift (h : Compatible f p q g) (m : Mask) : attach m M p ⟶ attach m N q :=
  ⟨f, by
    rintro t c r e s u ⟨obs, ok⟩
    exact ⟨obs, by rw [h.spec_map, ok]; rfl⟩⟩

theorem Compatible.forget_lift (h : Compatible f p q g) (m : Mask) :
    (forget I T E m).map (h.lift m) = f := rfl

end Silmaril.Machine.MemInterface.V2.Sail.Bulk
