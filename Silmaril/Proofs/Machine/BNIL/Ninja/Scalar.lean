module

public import Silmaril.Machine.BNIL.Ninja.Scalar
public import Silmaril.Proofs.Machine.BNIL.Ninja.Core

public section

namespace Silmaril.Machine.BNIL.Ninja.Scalar
open Silmaril.Proofs.Machine.BNIL.Ninja

variable {e : Scalar} {v w : Vars} {scratch : Nat → Bool} {locals : Nat}
  {l : MemoryLayout} {tag x : UInt64} {s after : State} {msg : String}

theorem simple (e : Scalar) : ∀ st ∈ e.loads, Simple st := by
  induction e <;> simp_all [loads, Simple, or_imp]

theorem expr_width (e : Scalar) : e.expr.width = e.width := by
  induction e <;> simp_all [expr, Expr.width, width]

theorem pure_eval (safe : e.safe scratch locals = true) (agree : Agree scratch v w)
    (pure : e.loads = []) :
    e.eval v l tag s = (BNIL.eval w e.expr).map (·, s) := by
  induction e with
  | literal => rfl
  | read bits slot =>
    simp only [Scalar.safe, Bool.and_eq_true, Bool.not_eq_true'] at safe
    rw [eval, expr, BNIL.eval, agree slot safe.1]
    cases w[slot]? with
    | none => rfl
    | some word => cases word <;> rfl
  | binary op a b ia ib =>
    simp only [Scalar.safe, Bool.and_eq_true] at safe
    simp only [loads, List.append_eq_nil_iff] at pure
    rw [eval, expr, BNIL.eval, expr_width, ia safe.1.1 pure.1]
    cases BNIL.eval w a.expr with
    | error => rfl
    | ok x =>
      simp only [Except.map, bind, Except.bind, ib safe.1.2 pure.2]
      cases BNIL.eval w b.expr <;> rfl
  | cast kind bits a ih =>
    rw [eval, expr, BNIL.eval, expr_width, ih safe pure]
    cases BNIL.eval w a.expr <;> rfl
  | fetch => simp [loads] at pure

theorem pure_sound (safe : e.safe scratch locals = true) (agree : Agree scratch v w)
    (pure : e.loads = []) : e.pureEval v = BNIL.eval w e.expr := by
  rw [pureEval, pure_eval safe agree pure]
  cases BNIL.eval w e.expr <;> rfl

private theorem pure_ok (safe : e.safe scratch locals = true) (agree : Agree scratch v w)
    (pure : e.loads = []) (ok : e.eval v l tag s = .ok (x, after)) :
    BNIL.eval w e.expr = .ok x ∧ s = after := by
  rw [pure_eval safe agree pure] at ok
  cases h : BNIL.eval w e.expr <;> rw [h] at ok <;> cases ok
  exact ⟨rfl, rfl⟩

private theorem pure_defined (defined : e.defined v = true) (pure : e.loads = [])
    (l : MemoryLayout) (tag : UInt64) (s : State) :
    ∃ x, e.eval v l tag s = .ok (x, s) := by
  induction e with
  | literal => exact ⟨_, rfl⟩
  | read bits slot =>
    rw [eval]
    simp only [Scalar.defined] at defined
    cases h : v[slot]? with
    | none => rw [h] at defined; contradiction
    | some word =>
      rw [h] at defined
      cases word with
      | none => contradiction
      | some value => exact ⟨mask bits value, rfl⟩
  | binary op a b ia ib =>
    simp only [Scalar.defined, Bool.and_eq_true] at defined
    simp only [loads, List.append_eq_nil_iff] at pure
    obtain ⟨x, hx⟩ := ia defined.1 pure.1
    obtain ⟨y, hy⟩ := ib defined.2 pure.2
    simp only [eval, hx, hy, bind, Except.bind]
    exact ⟨_, rfl⟩
  | cast kind bits a ih =>
    obtain ⟨x, hx⟩ := ih defined pure
    rw [eval, hx]
    exact ⟨_, rfl⟩
  | fetch => simp [loads] at pure

private theorem safe_binary {op : Binary} {a b : Scalar}
    (safe : (binary op a b).safe scratch locals = true) :
    a.safe scratch locals = true ∧ b.safe scratch locals = true ∧
      (a.loads = [] ∨ b.loads = []) := by
  simpa only [Scalar.safe, Bool.and_eq_true, and_assoc, Bool.or_eq_true, List.isEmpty_iff] using safe

private theorem safe_fetch {dst bytes : Nat} {addr : Scalar}
    (safe : (fetch dst bytes addr).safe scratch locals = true) :
    addr.safe scratch locals = true ∧ addr.loads = [] ∧ scratch dst = true ∧ dst < locals := by
  simpa only [Scalar.safe, Bool.and_eq_true, and_assoc, List.isEmpty_iff, decide_eq_true_eq] using safe

/-- The lifted scalar computes the same value after its embedded load has
    been extracted. A saved load may change only a temporary slot. -/
theorem sound (safe : e.safe scratch locals = true) (size : w.size = locals)
    (agree : Agree scratch v w) (ok : e.eval v l tag s = .ok (x, after)) :
    ∃ w', acts l tag w s e.loads = .ok (w', after) ∧ w'.size = locals ∧
      Agree scratch v w' ∧ BNIL.eval w' e.expr = .ok x := by
  induction e generalizing s x after with
  | literal | read =>
    obtain ⟨result, rfl⟩ := pure_ok safe agree rfl ok
    exact ⟨w, rfl, size, agree, result⟩
  | cast kind bits a ih =>
    rw [eval] at ok
    cases h : a.eval v l tag s with
    | error => rw [h] at ok; contradiction
    | ok pair =>
      obtain ⟨word, mid⟩ := pair
      rw [h] at ok
      cases ok
      obtain ⟨w', ran, sz, rel, result⟩ := ih safe h
      refine ⟨w', ran, sz, rel, ?_⟩
      rw [expr, BNIL.eval, expr_width, result]
      rfl
  | binary op a b ia ib =>
    obtain ⟨sa, sb, either⟩ := safe_binary safe
    rw [eval] at ok
    cases ha : a.eval v l tag s with
    | error => rw [ha] at ok; contradiction
    | ok pair =>
      obtain ⟨x, mid⟩ := pair
      simp only [ha, bind, Except.bind] at ok
      cases hb : b.eval v l tag mid with
      | error => rw [hb] at ok; contradiction
      | ok pair =>
        obtain ⟨y, fin⟩ := pair
        rw [hb] at ok
        cases ok
        rcases either with free | free
        · obtain ⟨w', ran, sz, rel, rb⟩ := ib sb hb
          obtain ⟨ra, rfl⟩ := pure_ok sa rel free ha
          refine ⟨w', by rwa [loads, free, List.nil_append], sz, rel, ?_⟩
          rw [expr, BNIL.eval, expr_width, ra, rb]
          rfl
        · obtain ⟨w', ran, sz, rel, ra⟩ := ia sa ha
          obtain ⟨rb, rfl⟩ := pure_ok sb rel free hb
          refine ⟨w', by rwa [loads, free, List.append_nil], sz, rel, ?_⟩
          rw [expr, BNIL.eval, expr_width, ra, rb]
          rfl
  | fetch dst bytes addr _ =>
    obtain ⟨sa, free, temp, bound⟩ := safe_fetch safe
    rw [eval, pure_eval sa agree free] at ok
    cases ha : BNIL.eval w addr.expr with
    | error => rw [ha] at ok; contradiction
    | ok a =>
      simp only [ha, Except.map, bind, Except.bind] at ok
      cases hc : checkAccess l a bytes with
      | error => rw [hc] at ok; contradiction
      | ok u =>
        cases u
        simp only [hc] at ok
        cases hr : loadBytes s.memory a bytes .little with
        | error => rw [hr] at ok; contradiction
        | ok word =>
          rw [hr] at ok
          cases ok
          refine ⟨w.set! dst (some word), ?_, by rw [Array.size_set!, size], ?_, ?_⟩
          · simp only [loads, free, List.nil_append, acts, act, ha, bind, Except.bind, hc, hr]
            rfl
          · intro i clear
            have ne : dst ≠ i := by intro eq; rw [← eq, temp] at clear; contradiction
            rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ite_eq_right ne, agree i clear]
          · rw [expr, BNIL.eval, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
              ite_eq_left rfl, size, ite_eq_left bound]
            rfl

/-- Given defined local reads, the only failing effect is a memory read.
    Moving it before pure operands preserves the exact access error. -/
theorem trap (safe : e.safe scratch locals = true) (_size : w.size = locals)
    (agree : Agree scratch v w) (defined : e.defined v = true)
    (err : e.eval v l tag s = .error msg) : acts l tag w s e.loads = .error msg := by
  induction e generalizing s with
  | literal | read =>
    obtain ⟨_, ok⟩ := pure_defined defined rfl l tag s
    rw [ok] at err
    contradiction
  | cast kind bits a ih =>
    rw [eval] at err
    cases h : a.eval v l tag s with
    | error =>
      rw [h] at err
      cases err
      exact ih safe defined h
    | ok pair => cases pair; rw [h] at err; contradiction
  | binary op a b ia ib =>
    obtain ⟨sa, sb, either⟩ := safe_binary safe
    simp only [Scalar.defined, Bool.and_eq_true] at defined
    rw [eval] at err
    rcases either with free | free
    · obtain ⟨_, ha⟩ := pure_defined defined.1 free l tag s
      simp only [ha, bind, Except.bind] at err
      rw [loads, free, List.nil_append]
      cases hb : b.eval v l tag s with
      | error =>
        rw [hb] at err
        cases err
        exact ib sb defined.2 hb
      | ok pair => cases pair; rw [hb] at err; contradiction
    · rw [loads, free, List.append_nil]
      cases ha : a.eval v l tag s with
      | error =>
        rw [ha] at err
        cases err
        exact ia sa defined.1 ha
      | ok pair =>
        obtain ⟨_, mid⟩ := pair
        obtain ⟨_, hb⟩ := pure_defined defined.2 free l tag mid
        simp only [ha, hb, bind, Except.bind] at err
        contradiction
  | fetch dst bytes addr _ =>
    obtain ⟨sa, free, _, _⟩ := safe_fetch safe
    obtain ⟨a, ha⟩ := pure_defined (e := addr) defined free l tag s
    have ra := (pure_ok sa agree free ha).1
    simp only [eval, ha, bind, Except.bind] at err
    rw [loads, free, List.nil_append, acts, act, ra]
    cases hc : checkAccess l a bytes with
    | error =>
      rw [hc] at err
      cases err
      simp only [bind, Except.bind, hc]
    | ok u =>
      cases u
      simp only [hc] at err
      cases hr : loadBytes s.memory a bytes .little with
      | error =>
        rw [hr] at err
        cases err
        simp only [bind, Except.bind, hc, hr]
      | ok => rw [hr] at err; contradiction

end Silmaril.Machine.BNIL.Ninja.Scalar
