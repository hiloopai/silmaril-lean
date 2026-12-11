module

public import Silmaril.Proofs.Calculi.ForspControlCategory.Normalized.Packet
import Silmaril.Proofs.Calculi.ForspControlCategory.Normalized.Encoding
import Silmaril.Proofs.Calculi.ForspControlCategory.Calculus

/-! # The exact successful stores of the normalized compiler -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Normalized.Proofs

open ForspControl Silmaril.Isotope Silmaril.Isotope.Bridge
open NamedFlat.Normalization
open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Region (Eval)
open Silmaril.SSA.LambdaRTL (CFG)

universe u v w
variable {α σ V K : Type u} {F : Type v} {τ : Type w} [DecidableEq V] [DecidableEq K]
  {n k : Nat} {g : CFG V K F} {exits : List K} {names : Fin n → V} {ctx : BoundCtx τ n}
  {code : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile g).blocks.length exits.length n}
  {store : V → Value α} {env : Env α} {s t : σ} {x : Value α}
  (E : Encoding α σ F) {raw : LambdaSSA.Semantics.Erasure.Primitive (May σ) F α}
  {ambient : Env E.Atom} {rel : Spec E.Atom E.Op E.State}
  {xs : Code E.Atom E.Op} {out : Store E.Atom E.Op E.State} {p : Program E.Atom E.Op}

theorem positional_iff (H : Exact rel ambient (E.instr raw))
    (ok : NamedFlat.compile g exits names = some code) (inputs : ∀ i, env i.val = store (names i)) :
    ForspCategory.denote rules rel (emit E.opcode ctx code.erase) (E.start n env xs s) (.ok out) ↔
      ∃ k x t, Eval (transitions raw) env code.erase s k x t ∧ out = E.finish xs k x t := by
  let base := extend ambient (E.packet n env)
  have packet : (E.value.symm ∘ base) 0 = NamedFlat.Capture.packEnv n env :=
    E.value.symm_apply_apply _
  have eval (k x t) := (encoded_eval (s := s) (k := k) (x := x) (t := t) E raw
    (code.erase.packInputsDestructure ctx.toList) base).trans (packet_eval ctx ok inputs packet)
  refine (entry_iff (xs := xs) (x := E.packet n env) H _).trans ?_
  constructor
  · rintro ⟨k, y, u, h, eq⟩
    obtain ⟨x, rfl⟩ := E.value.surjective y
    obtain ⟨t, rfl⟩ := E.world.surjective u
    exact ⟨k, x, t, (eval k x t).mp h, eq⟩
  · rintro ⟨k, x, t, h, eq⟩
    exact ⟨k, E.value x, E.world t, (eval k x t).mpr h, eq⟩

theorem compiled_iff (H : Exact rel ambient (E.instr raw))
    (ok : compile? E.opcode g exits names ctx = some p) (inputs : ∀ i, env i.val = store (names i)) :
    ForspCategory.denote rules rel p (E.start n env xs s) (.ok out) ↔
      ∃ k x t, returns (rtlOutcomes raw g exits store) s (k, x) t ∧ out = E.finish xs k x t := by
  obtain ⟨code, hc, rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [positional_iff E H hc inputs]
  simp only [← compile_eval_iff hc inputs]
  rfl

theorem boxed_iff (H : Exact rel ambient (E.instr raw))
    (ok : compile? E.opcode g exits names ctx = some p) (inputs : ∀ i, env i.val = store (names i)) :
    ForspCategory.denote rules rel p (E.start n env xs s) (.ok (E.finish xs k x t)) ↔
      returns (rtlOutcomes raw g exits store) s (k, x) t := by
  rw [compiled_iff E H ok inputs]
  constructor
  · rintro ⟨j, y, u, run, eq⟩
    obtain ⟨rfl, hv, hw⟩ := output_inj eq
    rw [E.value.injective hv, E.world.injective hw]
    exact run
  · exact fun h => ⟨k, x, t, h, rfl⟩

theorem seq_iff (H : Exact rel ambient (E.instr raw))
    (ok : compile? E.opcode g exits names ctx = some p) (inputs : ∀ i, env i.val = store (names i))
    (q : Program E.Atom E.Op) :
    ForspCategory.denote rules rel (p.seq q) (E.start n env xs s) (.ok out) ↔
      ∃ k x t, returns (rtlOutcomes raw g exits store) s (k, x) t ∧
        ForspCategory.denote rules rel q (E.finish xs k x t) (.ok out) := by
  erw [ForspCategory.denote_seq rules rel p q, ForspControlCategory.Proofs.seq_ok]
  constructor
  · rintro ⟨mid, run, next⟩
    obtain ⟨k, x, t, src, rfl⟩ := (compiled_iff E H ok inputs).mp run
    exact ⟨k, x, t, src, next⟩
  · rintro ⟨k, x, t, src, next⟩
    exact ⟨_, (boxed_iff E H ok inputs).mpr src, next⟩

end Silmaril.Calculi.ForspControlCategory.Normalized.Proofs
