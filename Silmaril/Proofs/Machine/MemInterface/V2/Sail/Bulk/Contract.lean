module

public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Bulk.Loop

/-! # Successful calls and disjoint singleton decomposition -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Bulk.Proofs

variable {α S T : Type}

/-- The numeric test is exact for resolved byte locations, including empty spans. -/
theorem disjoint_iff (d x n : Nat) :
    disjoint d x n = true ↔ ∀ i < n, ∀ j < n, d+i ≠ x+j := by
  simp only [disjoint, decide_eq_true_eq]
  constructor
  · intro h i hi j hj; omega
  · intro h
    by_contra bad
    have neq := h (x-d) (by omega) (d-x) (by omega)
    omega

theorem check_ok (p : Policy) (c : Call) (y : Nat) :
    p.check c = some (.ok y) ↔ Allowed p c ∧ y = c.dst := by
  rcases c with ⟨d, op, n⟩
  cases op <;> simp [Policy.check, Op.source, Op.kind]
  all_goals grind [Allowed, Op.source]

theorem spec_ok (p : Port T S α) (t : T) (c : Call) (s u : S) (y : Nat) :
    p.spec t c s = some (.ok y, u) ↔
      Allowed (p.policy t s) c ∧ y = c.dst ∧
      u = p.replace s (paint (c.op.input p.fresh) c.dst 0 c.count (p.view s)) := by
  rw [← and_assoc, ← check_ok]
  unfold Port.spec Port.run
  cases (p.policy t s).check c with
  | none => simp
  | some r => cases r <;> simp [eq_comm]

theorem copy_move (p : Port T S α) (t : T) (s : S) (d x n : Nat)
    (hd : disjoint d x n = true) :
    p.spec t ⟨d, .memcpy x, n⟩ s = p.spec t ⟨d, .memmove x, n⟩ s := by
  simp [Port.spec, Port.run, Policy.check, Op.source, Op.kind, Op.input, hd]

private theorem singleton (d x : Nat) (h : Heap α) :
    paint (.bytes x) d 0 1 h = put h d (h x) := by
  funext a
  by_cases e : a = d
  · simp [paint, put, Input.get, e]
  · simp [paint, put, e]; omega

theorem self (d n : Nat) (h : Heap α) : paint (.bytes d) d 0 n h = h := by
  funext a
  unfold paint
  split
  · simp only [Input.get]; congr 1; omega
  · rfl

theorem pieces (p : Port T S α) (t : T) (s u : S) (d x n : Nat)
    (ok : p.spec t ⟨d, .memmove x, n⟩ s = some (.ok d, u))
    (permit : ∀ i < n, ∀ h : Heap α, h (d+i) = p.view s (d+i) → h (x+i) = p.view s (x+i) →
      let a := p.policy t (p.replace s h)
      a.valid a.writable (d+i) 1 = true ∧ a.valid a.readable (x+i) 1 = true ∧
      a.access (d+i) (some (x+i)) 1 = .isolated) :
    Pieces p t d x n s u := by
  obtain ⟨_, _, rfl⟩ := (spec_ok ..).mp ok
  simp only [Pieces, Op.input]
  split
  · subst x; rw [self, p.unchanged]
  · let step := fun i a b => p.spec t ⟨d+i, .memcpy (x+i), 1⟩ a = some (.ok (d+i), b)
    have chain := replay (.bytes x) d 0 n (p.view s) (p.replace s) step (by
      intro i _ hi h hd hx
      obtain ⟨w, r, gate⟩ := permit i (by omega) h hd hx
      apply (spec_ok ..).mpr
      refine ⟨⟨w, ?_, ?_, gate⟩, rfl, ?_⟩
      · intro j e
        cases Option.some.inj e
        exact r
      · intro j e
        cases Op.memcpy.inj e
        simp only [disjoint, decide_eq_true_eq]; omega
      · rw [p.readback, p.overwrite]
        simp only [Op.input, singleton, Input.get])
    rw [p.unchanged] at chain
    exact chain

theorem pieces_refine (p : Port T S α) (t : T) (s u : S) (d x n : Nat)
    (guard : Allowed (p.policy t s) ⟨d, .memmove x, n⟩)
    (run : Pieces p t d x n s u) :
    p.spec t ⟨d, .memmove x, n⟩ s = some (.ok d, u) := by
  apply (spec_ok ..).mpr
  refine ⟨guard, rfl, ?_⟩
  simp only [Op.input]
  unfold Pieces at run
  split at run
  · subst x; rw [self, p.unchanged, run]
  · rw [← walk_eq]
    let back := decide (x < d)
    let step := fun i a b => p.spec t ⟨d+i, .memcpy (x+i), 1⟩ a = some (.ok (d+i), b)
    suffices ∀ m k b, Chain step back k m s b →
        b = p.replace s (walk back (.bytes x) d k m (p.view s)) from this n 0 u run
    intro m
    induction m with
    | zero => intro k b eq; rw [walk, p.unchanged]; exact eq.symm
    | succ m ih =>
      rintro k b ⟨a, prev, last⟩
      have endState := ((spec_ok ..).mp last).2.2
      rw [endState, ih _ _ prev, p.readback, p.overwrite]
      simp only [Op.input, singleton, walk, Input.get]

open CategoryTheory

theorem natural {β E : Type} {I : Interface.{0, 0}} {M N : Extension.Model I T E}
    {f : M ⟶ N} {p : Port T M.State α} {q : Port T N.State β} {g : α → β}
    (h : Compatible f p q g) (t : T) (c : Call) (s : M.State) :
    q.spec t c (f.fn s) = (p.spec t c s).map (fun (r, u) => (r, f.fn u)) := by
  have eq : g ∘ paint (c.op.input p.fresh) c.dst 0 c.count (p.view s) =
      paint (c.op.input q.fresh) c.dst 0 c.count (q.view (f.fn s)) := by
    rw [h.view]
    funext x
    simp only [paint, Function.comp_apply]
    split
    · cases c.op <;> simp [Input.get, Op.input, h.fresh]
    · rfl
  unfold Port.spec Port.run
  rw [h.policy]
  cases (p.policy t s).check c with
  | none => rfl
  | some r => cases r <;> simp [h.replace, eq]

end Silmaril.Machine.MemInterface.V2.Sail.Bulk.Proofs
