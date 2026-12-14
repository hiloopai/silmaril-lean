module

public import Silmaril.Calculi.Forth.Control.Normalized.Defs
public import Silmaril.Calculi.Forth.Control.Thms
public import Silmaril.Calculi.ForspControlCategory.Normalized.Thms

/-! # Reuse the packed SSA comparison through the two compiler adequacy theorems -/

public section
namespace Silmaril.Calculi.Forth.Control.Normalized.Proofs

open Silmaril.Isotope Silmaril.Isotope.Bridge
open NamedFlat.Normalization
open LambdaSSA.Semantics (Env extend)
local notation "Eval" => LambdaSSA.Semantics.Region.Eval
open Silmaril.SSA.LambdaRTL (CFG)
open ForspControlCategory.Normalized (Encoding)

universe u v w
variable {α σ V K : Type u} {F : Type v} {τ : Type w} [DecidableEq V] [DecidableEq K]
  {n k : Nat} {g : CFG V K F} {exits : List K} {names : Fin n → V} {ctx : BoundCtx τ n}
  {code : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile g).blocks.length exits.length n}
  {store : V → Value α} {env : Env α} {s t : σ} {x : Value α}
  (E : Encoding α σ F) {raw : LambdaSSA.Semantics.Erasure.Primitive (May σ) F α}
  {ambient : Env E.Atom} {rel : Spec E.Atom E.Op E.State}
  {xs : List (Cell E.Atom)} {out : Store E.Atom E.State} {p : Program E.Atom E.Op}

/-- Strip the target-specific boxes from the existing packet theorem.
Only positional evaluation and primitive transitions occur in the conclusion. -/
private theorem packed (ok : NamedFlat.compile g exits names = some code)
    (inputs : ∀ i, env i.val = store (names i)) :
    Eval (E.instr raw) (extend ambient (E.packet n env))
      ((code.erase.packInputsDestructure ctx.toList).mapInstr E.opcode)
      (E.world s) k (E.value x) (E.world t) ↔ returns (rtlOutcomes raw g exits store) s (k, x) t := by
  have emits : ForspControlCategory.Normalized.compile? E.opcode g exits names ctx =
      some (ForspControlCategory.Normalized.emit (A := E.Atom) E.opcode ctx code.erase) := by
    rw [ForspControlCategory.Normalized.compile?, ok]; rfl
  have h := ForspControlCategory.Normalized.boxed_iff (xs := []) (s := s) (k := k) (x := x) (t := t)
    (raw := raw) E (ForspControlCategory.spec_exact (input := ambient)) emits inputs
  refine Iff.trans ?_ h
  refine Iff.trans ?_ (ForspControlCategory.entry_iff (xs := []) (x := E.packet n env)
    (s := E.world s) (out := E.finish [] k x t)
    (ForspControlCategory.spec_exact (input := ambient) (instr := E.instr raw)) _).symm
  constructor
  · exact fun ev => ⟨_, _, _, ev, rfl⟩
  · rintro ⟨j, y, u, ev, eq⟩
    obtain ⟨rfl, rfl, rfl⟩ := ForspControlCategory.output_inj eq
    exact ev

variable (H : Exact rel ambient (E.instr raw))
  (ok : compile? E.opcode g exits names ctx = some p) (inputs : ∀ i, env i.val = store (names i))
include H ok inputs

theorem compiled_iff :
    Effects.Exec rules rel (.start p (.val (E.packet n env) :: xs) (E.world s)) (.ok out) ↔
      ∃ k x t, returns (rtlOutcomes raw g exits store) s (k, x) t ∧
        out = ⟨.jump k (E.value x) :: xs, E.world t⟩ := by
  obtain ⟨code, hc, rfl⟩ := Option.map_eq_some_iff.mp ok
  refine (entry_iff H _).trans ?_
  constructor
  · rintro ⟨k, y, u, ev, eq⟩
    obtain ⟨x, rfl⟩ := E.value.surjective y
    obtain ⟨t, rfl⟩ := E.world.surjective u
    exact ⟨k, x, t, (packed E hc inputs).mp ev, eq⟩
  · rintro ⟨k, x, t, ev, eq⟩
    exact ⟨k, _, _, (packed E hc inputs).mpr ev, eq⟩

theorem compiled_at :
    Effects.Exec rules rel (.start p (.val (E.packet n env) :: xs) (E.world s))
      (.ok ⟨.jump k (E.value x) :: xs, E.world t⟩) ↔ returns (rtlOutcomes raw g exits store) s (k, x) t := by
  obtain ⟨code, hc, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact (entry_at H _).trans (packed E hc inputs)

theorem append_iff (q : Program E.Atom E.Op) :
    Effects.Exec rules rel (.start (p ++ q) (.val (E.packet n env) :: xs) (E.world s)) (.ok out) ↔
      ∃ k x t, returns (rtlOutcomes raw g exits store) s (k, x) t ∧
        Effects.Exec rules rel (.start q (.jump k (E.value x) :: xs) (E.world t)) (.ok out) := by
  rw [exec_append]
  constructor
  · rintro ⟨_, run, next⟩
    obtain ⟨k, x, t, src, rfl⟩ := (compiled_iff E H ok inputs).mp run
    exact ⟨k, x, t, src, next⟩
  · rintro ⟨k, x, t, src, next⟩
    exact ⟨_, (compiled_at E H ok inputs).mpr src, next⟩

end Silmaril.Calculi.Forth.Control.Normalized.Proofs
