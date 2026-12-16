module

public import Silmaril.Proofs.SSA.AssertionCompleteness.Schema.Programs

/-! A number is a finite chain of right views ending in a left view.
Check the length of a proposed successor by traversing two chains
together. A malformed implementation can cause divergence only. -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.AssertionCompleteness.Schema.Proofs

open _root_.SSA

abbrev view (w : World) (x : D w V) : PUnit ⊕ D w V := w.model.pop .view x
abbrev next (w : World) (x : D w V) : D w V := w.model.pop .next x
abbrev start (w : World) : D w V := w.model.pop .start .unit

def Depth (w : World) : ℕ → D w V → Prop
  | 0, x => view w x = .inl .unit
  | n + 1, x => ∃ y, view w x = .inr y ∧ Depth w n y

def Honest (w : World) : Prop :=
  Depth w 0 (start w) ∧ ∀ n x, Depth w n x → Depth w (n + 1) (next w x)

/-- In the witness model the length is exactly the interpreted number. -/
private theorem depth_naturals (n : ℕ) (x : Val ℕ) : Depth naturals n x ↔ number x = n := by
  induction n generalizing x with
  | zero =>
    change (match number x with
      | 0 => Sum.inl PUnit.unit | k+1 => .inr (Val.num k : Val ℕ)) = .inl .unit ↔ _
    cases number x <;> simp
  | succ n ih =>
    change (∃ y : Val ℕ, (match number x with
      | 0 => Sum.inl PUnit.unit | k+1 => .inr (Val.num k)) = .inr y ∧ Depth naturals n y) ↔ _
    cases number x <;> simp [ih, number]

theorem honest_naturals : Honest naturals := by
  refine ⟨rfl, fun n x hx => (depth_naturals _ _).mpr ?_⟩
  exact congrArg Nat.succ ((depth_naturals n x).mp hx)

/-- Total in honest interpretations. Any returned result is correct,
including in dishonest interpretations. -/
def Good {Y : Type} (w : World) (t : T w Y) (Q : Y → Prop) :=
  (¬ Honest w ∧ t = ⊥) ∨ ∃ y, t = Tree.ret y ∧ Q y

namespace Good

variable {X Y : Type} {w : World} {p : X → Prop} {q : Y → Prop}

theorem ret {x : X} (hx : p x) : Good w (Tree.ret x) p := .inr ⟨x, rfl, hx⟩

theorem bind {t : T w X} {f : X → T w Y} (ht : Good w t p)
    (hf : ∀ x, p x → Good w (f x) q) : Good w (Tree.bind t f) q := by
  rcases ht with ⟨hn, rfl⟩ | ⟨x, rfl, hx⟩
  · exact .inl ⟨hn, Tree.bot_bind _⟩
  · rw [Tree.ret_bind]
    exact hf x hx

end Good

open Prog

theorem run_view (w : World) (x : D w V) : (call .view).run w x = Tree.ret (view w x) := rfl
theorem run_start (w : World) : (call .start).run w .unit = Tree.ret (start w) := rfl
theorem run_next (w : World) (x : D w V) : (call .next).run w x = Tree.ret (next w x) := rfl

def zero : Prog .unit V := (call .start).seq ((call .view).branch fst diverge)

theorem zero_good (w : World) : Good w (zero.run w .unit) (Depth w 0) := by
  simp only [zero, seq, run_start, run_view, branch, fst, pureVal, Tree.ret_bind]
  cases h : view w (start w) with
  | inl u => exact Good.ret (p := Depth w 0) h
  | inr y => exact .inl ⟨fun hw => Sum.inr_ne_inl (h.symm.trans hw.1), rfl⟩

abbrev VV : S.Ty := .prod V V

def scan : Prog VV (.sum .unit VV) :=
  (fst.seq (call .view)).branch
    ((fst.seq snd |>.seq (call .view)).branch (unit.seq inl) diverge)
    ((fst.seq snd |>.seq (call .view)).branch diverge (((fst.seq snd).pair snd).seq inr))

private theorem scan_eq (w : World) (x y : D w V) :
    scan.run w (x, y) =
      match view w x, view w y with
      | .inl _, .inl _ => Tree.ret (.inl .unit)
      | .inr a, .inr b => Tree.ret (.inr (a, b))
      | _, _ => ⊥ := by
  simp only [scan, fst, snd, unit, inl, inr, pair, run_view, seq, branch, pureVal, Tree.ret_bind]
  cases view w x <;> cases view w y <;> rfl

private theorem scan_spec (w : World) (n : ℕ) (x y : D w V) (hx : Depth w n x) :
    (Depth w n y ∧ scan.loop.run w (x, y) = Tree.ret .unit) ∨
    (¬ Depth w n y ∧ scan.loop.run w (x, y) = ⊥) := by
  induction n generalizing x y with
  | zero =>
    change view w x = _ at hx
    simp only [loop]
    rw [Tree.dagger_fix, scan_eq, hx]
    cases h : view w y with
    | inl u => exact .inl ⟨h, Tree.ret_bind ..⟩
    | inr b => exact .inr ⟨fun hy => Sum.inr_ne_inl (h.symm.trans hy), Tree.bot_bind _⟩
  | succ n ih =>
    obtain ⟨a, ha, da⟩ := hx
    simp only [loop]
    rw [Tree.dagger_fix, scan_eq, ha]
    cases h : view w y with
    | inl u =>
      exact .inr ⟨fun ⟨_, hb, _⟩ => Sum.inl_ne_inr (h.symm.trans hb), Tree.bot_bind _⟩
    | inr b =>
      have test : Depth w (n+1) y ↔ Depth w n b := by simp [Depth, h]
      rw [test, Tree.ret_bind]
      exact ih a b da

/-- View the proposed successor and compare its tail with the original.
Return the proposal only if the scan succeeds. -/
def inc : Prog V V :=
  ((call .next).seq (call .view)).branch diverge
    (((scan.loop).pair (fst.seq (call .next))).seq snd)

theorem inc_good (w : World) (n : ℕ) (x : D w V) (hx : Depth w n x) :
    Good w (inc.run w x) (Depth w (n + 1)) := by
  have reject (h : ¬ Depth w (n+1) (next w x)) : ¬ Honest w := fun hw => h (hw.2 n x hx)
  simp only [inc, run_view, run_next, seq, branch, pair, fst, snd, pureVal, Tree.ret_bind]
  cases h : view w (next w x) with
  | inl u =>
    exact .inl ⟨reject (fun ⟨_, hv, _⟩ => Sum.inl_ne_inr (h.symm.trans hv)), rfl⟩
  | inr y =>
    have test : Depth w (n+1) (next w x) ↔ Depth w n y := by simp [Depth, h]
    rcases scan_spec w n x y hx with ⟨hy, he⟩ | ⟨hy, he⟩
    · simp only [Sum.elim_inr, he, Tree.ret_bind]
      exact Good.ret (test.mpr hy)
    · simp only [Sum.elim_inr, he, Tree.bot_bind]
      exact .inl ⟨reject (mt test.mp hy), rfl⟩

end Silmaril.SSA.AssertionCompleteness.Schema.Proofs
