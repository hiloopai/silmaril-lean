module

public import Silmaril.Calculi.ForspControlCategory.Normalized.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Operational.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Reflection.Thms

/-! # Recover the supplied slots of an open cyclic table from one packet -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Normalized.Proofs

open Silmaril.Isotope Silmaril.Isotope.Bridge
open NamedFlat.Capture (packEnv)
open NamedFlat.Normalization
open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Region (Eval)
open LambdaSSA.Region.InputDestructure
open Silmaril.SSA.LambdaRTL (CFG)

universe u v w
variable {α σ V K : Type u} {F : Type v} {τ : Type w} {n k : Nat}
  {raw : LambdaSSA.Semantics.Erasure.Primitive (May σ) F α} {s t : σ} {x : Value α}

/-- The pure decoder moves old bindings and makes each supplied field
available at the index used by the renamed body. -/
private theorem decode (Γ : List τ) (env ambient : Env α) (slot : Nat)
    (packet : ambient slot = packEnv Γ.length env) :
    ∃ body : Env α, (∀ i, body (retained Γ i) = ambient i) ∧
      (∀ i, i < Γ.length → body (field Γ i) = env i) ∧
      ∀ r, Eval (transitions raw) ambient (split Γ slot r) s k x t ↔
        Eval (transitions raw) body r s k x t := by
  induction Γ generalizing slot env ambient with
  | nil => exact ⟨ambient, fun _ => rfl, by simp, fun _ => Iff.rfl⟩
  | cons A Γ ih =>
    let tail := packEnv Γ.length (env ∘ Nat.succ)
    let next := extend (extend ambient tail) (env 0)
    obtain ⟨body, old, fields, rest⟩ := ih (env ∘ Nat.succ) next 1 rfl
    refine ⟨body, fun i => old (i + 2), ?_, fun r => ?_⟩
    · intro i hi
      cases i with
      | zero => exact old 0
      | succ i => exact fields i (Nat.lt_of_succ_lt_succ hi)
    · constructor
      · intro h
        cases h with
        | let₂ arg cont =>
          have eq : ∀ {v u}, LambdaSSA.Semantics.Tm.Eval (transitions raw) ambient (.var slot) s v u →
              v = .pair tail (env 0) ∧ u = s := by
            intro v u run; cases run; exact ⟨packet, rfl⟩
          obtain ⟨pair, rfl⟩ := eq arg
          obtain ⟨rfl, rfl⟩ := Value.pair.inj pair
          exact (rest r).mp cont
      · intro h
        exact .let₂ (.var_of_eq packet) ((rest r).mpr h)

variable [DecidableEq V] [DecidableEq K] {g : CFG V K F} {exits : List K}
  {names : Fin n → V} {store : V → Value α} {env base : Env α}
  {code : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile g).blocks.length exits.length n}

theorem packet_eval (ctx : BoundCtx τ n) (ok : NamedFlat.compile g exits names = some code)
    (inputs : ∀ i, env i.val = store (names i)) (packet : base 0 = packEnv n env) :
    Eval (transitions raw) base (code.erase.packInputsDestructure ctx.toList) s k x t ↔
      Eval (transitions raw) env code.erase s k x t := by
  obtain ⟨body, _, fields, law⟩ := decode (raw := raw) (s := s) (k := k) (x := x) (t := t)
    ctx.toList env base 0 (by rw [BoundCtx.length_toList]; exact packet)
  have agree : ∀ i, (body ∘ field ctx.toList) i.val = store (names i) :=
    fun i => (fields i.val (by rw [BoundCtx.length_toList]; exact i.isLt)).trans (inputs i)
  unfold LambdaSSA.Region.packInputsDestructure
  refine (law _).trans ((Eval.renameVars_iff (fun _ => rfl)).trans ?_)
  exact (compile_eval_iff ok agree).symm.trans (compile_eval_iff ok inputs)

end Silmaril.Calculi.ForspControlCategory.Normalized.Proofs
