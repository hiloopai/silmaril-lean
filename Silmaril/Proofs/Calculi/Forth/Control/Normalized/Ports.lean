module

public import Silmaril.Calculi.Forth.Control.Normalized.Thms
public import Silmaril.Calculi.Forth.Control.Category.Thms

/-! # Every returned mutable exit can drive a positional port -/

public section
namespace Silmaril.Calculi.Forth.Control.Normalized.Proofs

open Silmaril.Isotope Silmaril.Isotope.Bridge
open NamedFlat.Normalization
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Region (Follow)
local notation "Eval" => LambdaSSA.Semantics.Region.Eval
open Silmaril.SSA.LambdaRTL (CFG)
open ForspControlCategory (Arrow)
open ForspControlCategory.Normalized (Encoding)

universe u v w
variable {α σ V K : Type u} {F : Type v} {τ : Type w}
  {ev : F → Value α → σ → Value α → σ → Prop}
  {m n k l : Nat} {env : Env α} {s t : σ} {x y : Value α}

private theorem flat (a : LambdaSSA.Flat F m n) (run : Eval ev env a.erase s k x t) : k < m := by
  induction a generalizing env s with
  | br i _ => cases run; exact i.isLt
  | let₁ _ _ ih | let₂ _ _ ih => cases run; apply ih; assumption
  | case _ _ _ left right =>
    cases run with
    | case_inl _ h => exact left h
    | case_inr _ h => exact right h

private theorem table {d : Nat} {bs : Fin m → LambdaSSA.Region F} (run : Follow ev env bs k x s l y t)
    (body : ∀ i, ∃ b : LambdaSSA.Flat F (m + n) d, b.erase = bs i) (start : k < m + n) : l < n := by
  induction run using Follow.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | br | let₁ | let₂ | case_inl | case_inr | cfg => trivial
  | exit outside => omega
  | step inside block _ _ ih =>
    obtain ⟨a, eq⟩ := body ⟨_, inside⟩
    rw [← eq] at block
    exact ih body (flat a block)

variable [DecidableEq V] [DecidableEq K] {g : CFG V K F} {exits : List K} {names : Fin n → V}
  {ctx : BoundCtx τ n} {store : V → Value α}
  (E : Encoding α σ F) {raw : LambdaSSA.Semantics.Erasure.Primitive (May σ) F α}
  {ambient : Env E.Atom} {rel : Spec E.Atom E.Op E.State}
  {xs : List (Cell E.Atom)} {out : Store E.Atom E.State} {p q : Program E.Atom E.Op}

theorem exit_lt (ok : compile? E.opcode g exits names ctx = some p)
    (inputs : ∀ i, env i.val = store (names i)) (src : returns (rtlOutcomes raw g exits store) s (k, x) t) :
    k < exits.length := by
  obtain ⟨code, hc, _⟩ := Option.map_eq_some_iff.mp ok
  have run := (compile_eval_iff hc inputs).mp src
  cases run with
  | cfg e rest => exact table rest (fun i => ⟨code.block i, rfl⟩) (flat code.entry e)

theorem append_ports (H : Exact rel ambient (E.instr raw))
    (ok : compile? E.opcode g exits names ctx = some p) (inputs : ∀ i, env i.val = store (names i))
    {f : Arrow E.Atom E.State exits.length l} (next : Realizes rel q f) :
    Effects.Exec rules rel (.start (p ++ q) (.val (E.packet n env) :: xs) (E.world s)) (.ok out) ↔
      ∃ i : Fin exits.length, ∃ x t j, returns (rtlOutcomes raw g exits store) s (i.val, x) t ∧
        ((i, E.value x, E.world t), j) ∈ f.rel ∧ out = frame xs j := by
  rw [Normalized.append_iff E H ok inputs]
  constructor
  · rintro ⟨k, x, t, src, rest⟩
    let i : Fin exits.length := ⟨k, exit_lt E ok inputs src⟩
    obtain ⟨j, h, eq⟩ := (next xs (i, E.value x, E.world t) out).mp rest
    exact ⟨i, x, t, j, src, h, eq⟩
  · rintro ⟨i, x, t, j, src, h, eq⟩
    exact ⟨i, x, t, src, (next xs (i, E.value x, E.world t) out).mpr ⟨j, h, eq⟩⟩

end Silmaril.Calculi.Forth.Control.Normalized.Proofs
