module

public import Silmaril.SSA.AssertionIdeas.Rewrites.Defs

/-! # Sound rewrites and a correction to Neel Krishnaswami's §5.6 -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB
universe u
variable {H X Y Z W : Type u} {c d : Beh H X} {P : Set H} {Q : Post H X}

theorem Equation.symm (e : Equation P c d Q) : Equation P d c Q := by
  exact ⟨e.right, e.left, e.agrees.symm⟩

theorem Equation.of_left (hc : P ⊆ raw c Q) (e : Set.EqOn c d P) : Equation P c d Q := by
  exact equation_iff_guard.mpr ⟨hc, guard_iff.mpr e⟩

theorem Equation.mono {P' : Set H} {Q' : Post H X} (e : Equation P c d Q)
    (sub : P' ⊆ P) (post : Q ≤ Q') : Equation P' c d Q' := by
  apply Equation.of_left _ (fun _ m => e.agrees (sub m))
  exact fun _ m => Catastrophic.wp_mono (fun z hz => post z.1 hz) (e.left (sub m))

theorem Equation.iUnion {ι : Type*} (U : ι → Set H) :
    Equation (⋃ i, U i) c d Q ↔ ∀ i, Equation (U i) c d Q := by
  simp only [equation_iff_guard, Set.iUnion_subset_iff, guard_union, forall_and]

/-- A sharp discard criterion (§5.2) when j is constant. Taking j
to be the identity characterizes substitution of a known value. -/
theorem returnsAs_iff (j : X → Z) (h : H) (z : Z) :
    ReturnsAs c j h z ↔ seq c (fun x => ret (j x)) h = ret z h := by
  have test (R : Z × H → Prop) :
      Catastrophic.wp R (seq c (fun x => ret (j x)) h) ↔
        Catastrophic.wp (fun p => R (j p.1, p.2)) (c h) := by
    simp only [seq, Catastrophic.wp_bind, ret, Catastrophic.wp_pure]
  constructor
  · rintro ⟨ok, x, out⟩
    apply wp_ext
    intro R
    rw [test, ret, Catastrophic.wp_pure]
    have hv := ((Catastrophic.wp_iff _).mp ok).2 (x, h) out
    constructor
    · intro hR
      simpa only [hv.1] using ((Catastrophic.wp_iff _).mp hR).2 (x, h) out
    · intro hz
      refine Catastrophic.wp_mono ?_ ok
      rintro ⟨v, s⟩ ⟨e, rfl⟩
      simpa only [e] using hz
  · intro eq
    have ok : h ∈ raw c (fun x => {s | j x = z ∧ s = h}) :=
      (test (fun p => p.1 = z ∧ p.2 = h)).mp (by rw [eq]; exact (Catastrophic.wp_pure _).mpr ⟨rfl, rfl⟩)
    refine ⟨ok, ?_⟩
    by_contra none
    have no : Catastrophic.wp (fun _ => False) (seq c (fun x => ret (j x)) h) := by
      apply (test _).mpr
      obtain ⟨safe, all⟩ := (Catastrophic.wp_iff _).mp ok
      refine (Catastrophic.wp_iff _).mpr ⟨safe, ?_⟩
      rintro ⟨x, a⟩ m
      have same : a = h := (all (x, a) m).2
      exact none ⟨x, same ▸ m⟩
    rw [eq] at no
    exact (Catastrophic.wp_pure _).mp no

theorem replace_then {j : X → Z} {h : H} {z : Z} (ok : ReturnsAs c j h z)
    (k : Z → Beh H Y) : seq c (fun x => k (j x)) h = k z h := by
  have eq := (returnsAs_iff j h z).mp ok
  have e := congrArg (fun v : Catastrophic (Z × H) => v.bind fun a => k a.1 a.2) eq
  change seq (seq c (fun x => ret (j x))) k h = seq (ret z) k h at e
  simpa only [seq_assoc, ret_seq] using e

/-- Corrected spec-stable (§5.6). Only the second call needs the
stronger post and a possible return, on heaps reached by the first. -/
theorem spec_stable {R : Post H Y} (first : P ⊆ raw c Q)
    (stable : ∀ x h, h ∈ Q x → ReturnsAs c id h x) (k : X → X → Beh H Y)
    (next : ∀ x, Q x ⊆ raw (k x x) R) :
    Equation P (seq c fun x => seq c (k x)) (seq c fun x => k x x) R := by
  refine (Equation.of_left first (fun _ _ => rfl)).seq fun x => ?_
  exact Equation.symm (Equation.of_left (next x) fun h m => (replace_then (stable x h m) (k x)).symm)

/-- Loop unswitching (§5.8). In each invariant slice the selector
always returns that slice's index without changing the heap. The
index need not be known on entry. -/
theorem unswitch (choose : X → Beh H W) (body : W → X → Beh H (Y ⊕ X))
    {I : W → Post H X} {R : Post H Y}
    (inv : ∀ w, InductiveAt (body w) (I w) R)
    (fixed : ∀ w a, Set.EqOn (choose a) (ret w) (I w a)) (x : X) :
    Equation (⋃ w, I w x) (dagger (fun a => seq (choose a) (fun w => body w a)) x)
      (seq (choose x) (fun w => dagger (body w) x)) R := by
  apply (Equation.iUnion _).mpr
  intro w
  have step (a : X) : Set.EqOn (body w a) (seq (choose a) (fun b => body b a)) (I w a) := by
    intro h m
    simp [seq, fixed w a m, ret]
  have core := loop_congr (inv w) step x
  refine Equation.of_left core.right fun h m => ?_
  rw [← core.agrees m]
  simp [seq, fixed w x m, ret]

/-- Speculation of a discarded value on the previously unexecuted
branch. No requirement is made about the other branch (§5.2). -/
theorem speculate (discard : ∀ h ∈ P, ReturnsAs c (fun _ => PUnit.unit) h .unit)
    (r : Beh H Y) {R : Post H Y} (ht : P ⊆ raw r R) :
    Equation P r (seq c fun _ => r) R := by
  exact Equation.of_left ht fun h m => (replace_then (discard h m) (fun _ => r)).symm

/-- §5.6. Only reached results need to satisfy the pure branch fact. -/
theorem spec_branch (first : P ⊆ raw c Q) (p : X → Y ⊕ Z) (arg : X → Y)
    (yes : X → Y → Beh H W) (no : X → Z → Beh H W) {R : Post H W}
    (test : ∀ x, (Q x).Nonempty → p x = .inl (arg x))
    (next : ∀ x, Q x ⊆ raw (yes x (arg x)) R) :
    Equation P (seq c fun x => Sum.elim (yes x) (no x) (p x)) (seq c fun x => yes x (arg x)) R := by
  refine (Equation.of_left first (fun _ _ => rfl)).seq fun x => ?_
  exact Equation.symm (Equation.of_left (next x) fun h m => by rw [test x ⟨h, m⟩]; rfl)

/-- No partial-correctness postcondition can force a return (§5.11). -/
theorem no_return (h : H) (z : X) :
    (∀ R, h ∈ raw (⊥ : Beh H X) R) ∧ ¬ ReturnsAs (⊥ : Beh H X) id h z := by
  exact ⟨fun _ => Catastrophic.wp_bot, fun ⟨_, _, m⟩ => m⟩

variable {L V : Type} [DecidableEq L]

/-- Hiding the result of allocation still leaves a visible cell. -/
theorem leak (h : Heap L V) (v : V) :
    seq (Heap.alloc v) (fun _ => ret ()) h ≠ ret () h := by
  intro e
  obtain ⟨_, a, fr, ha⟩ := (returnsAs_iff (fun _ : L => ()) h ()).mpr e
  change h = h.put a (some v) at ha
  change h.get a = none at fr
  have eq : h.get a = some v := by rw [ha, Heap.get_put]
  rw [fr] at eq
  cases eq

omit [DecidableEq L] in
/-- Hoist a read whose result is invariant. Existential quantification
over the initial cell value is the union of invariant slices. -/
theorem hoist_read {X Y : Type} (l : L) (body : V → X → Beh (Heap L V) (Y ⊕ X))
    {I : V → Post (Heap L V) X} {R : Post (Heap L V) Y}
    (inv : ∀ w, InductiveAt (body w) (I w) R)
    (contents : ∀ w a h, h ∈ I w a → h.get l = some w) (x : X) :
    Equation (⋃ w, I w x) (dagger (fun a => seq (Heap.read l) (fun w => body w a)) x)
      (seq (Heap.read l) (fun w => dagger (body w) x)) R := by
  apply unswitch (fun _ => Heap.read l) body inv _ x
  intro w a h m
  simp [Heap.read, contents w a h m, ret]

theorem flip_on {l : L} {h : Heap L Bool} {b : Bool} (hit : h.get l = some b) :
    flipCell l h = Catastrophic.pure ((), h.put l (some (!b))) := by
  rw [flipCell, Heap.read_known hit, Heap.write, hit]

theorem flip_local (l : L) : Local (flipCell l) := by
  intro h safe g w j
  cases hit : h.get l with
  | none => simp [flipCell, seq, Heap.read, hit] at safe
  | some b =>
    obtain ⟨fr, keep⟩ := (j l).resolve_left (by simp [hit])
    rw [flip_on (keep.trans hit), Catastrophic.wp_pure]
    exact ⟨_, by simp [Out, flip_on hit, Catastrophic.pure], Heap.union_put j fr _⟩

/-- The proposed postcondition preserves ownership and the returned
value. Both calls are deterministic and terminate. -/
theorem flip_valid (l : L) :
    Triple (Set.range (Heap.cell l)) (flipCell l) (fun y => {h | y = () ∧ h ∈ Set.range (Heap.cell l)}) := by
  rw [Triple, ← (local_iff _).mp (flip_local l)]
  rintro _ ⟨b, rfl⟩
  have hit : (Heap.cell l b).get l = some b := Heap.get_put ..
  simp only [raw, Set.mem_ofPred_eq, flip_on hit, Catastrophic.wp_pure]
  exact ⟨True.intro, !b, (Heap.put_put ..).symm⟩

/-- The §5.6 inference fails even under a valid framed specification. -/
theorem flip_not_stable (l : L) (Q : Post (Heap L Bool) Unit) :
    ¬ Equation (Set.range (Heap.cell l)) (seq (flipCell l) (fun _ => flipCell l)) (flipCell l) Q := by
  intro e
  have eq := e.agrees (Set.mem_range_self false)
  have step (v : Bool) : flipCell l (Heap.cell l v) = Catastrophic.pure ((), Heap.cell l (!v)) := by
    unfold Heap.cell
    rw [flip_on (Heap.get_put ..), Heap.put_put]
  simp [seq, step] at eq
  simp [Catastrophic.pure, Catastrophic.defined] at eq
  have diff := congrArg (fun a : Heap L Bool => a.get l) eq
  simp [Heap.cell, Heap.get_put] at diff

end Silmaril.Proofs.SSA.AssertionIdeas
