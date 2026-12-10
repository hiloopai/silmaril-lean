module

public import Silmaril.Calculi.ForspControlCategory.Normalized.Defs

/-! # Transport of successful region evaluations across carrier universes -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Normalized.Proofs

open Silmaril.Isotope
open LambdaSSA.Semantics
open Bridge.NamedFlat.Normalization

universe u v w
variable {α σ : Type u} {β W : Type v} {F : Type w}
  {src : F → Value α → σ → Value α → σ → Prop}
  {tgt : F → Value β → W → Value β → W → Prop}
  {env : Env α} {s t : σ} {x : Value α} {k : Nat}

private theorem map_extend (f : α → β) (env : Env α) (x : Value α) :
    Value.map f ∘ extend env x = extend (Value.map f ∘ env) (x.map f) := by
  funext i
  cases i <;> rfl

section Transport

variable (f : α → β) (g : σ → W)
  (step : ∀ op a s b t, src op a s b t → tgt op (a.map f) (g s) (b.map f) (g t))
include step

private theorem term {a : LambdaSSA.Tm F} (run : Tm.Eval src env a s x t) :
    Tm.Eval tgt (Value.map f ∘ env) a (g s) (x.map f) (g t) := by
  induction run with
  | var => exact .var
  | unit => exact .unit
  | op _ h ih => exact .op ih (step _ _ _ _ _ h)
  | pair _ _ a b => exact .pair a b
  | inl _ a => exact .inl a
  | inr _ a => exact .inr a
  | let₁ _ _ a b => rw [map_extend] at b; exact .let₁ a b
  | let₂ _ _ a b => rw [map_extend, map_extend] at b; exact .let₂ a b
  | case_inl _ _ a b => rw [map_extend] at b; exact .case_inl a b
  | case_inr _ _ a b => rw [map_extend] at b; exact .case_inr a b

private theorem transport {r : LambdaSSA.Region F} (run : Region.Eval src env r s k x t) :
    Region.Eval tgt (Value.map f ∘ env) r (g s) k (x.map f) (g t) := by
  induction run using Region.Eval.rec
      (motive_2 := fun env _ blocks first initial before label value after _ =>
        Region.Follow tgt (Value.map f ∘ env) blocks first (initial.map f) (g before)
          label (value.map f) (g after)) with
  | br a => exact .br (term f g step a)
  | let₁ a _ b => rw [map_extend] at b; exact .let₁ (term f g step a) b
  | let₂ a _ b => rw [map_extend, map_extend] at b; exact .let₂ (term f g step a) b
  | case_inl a _ b => rw [map_extend] at b; exact .case_inl (term f g step a) b
  | case_inr a _ b => rw [map_extend] at b; exact .case_inr (term f g step a) b
  | cfg _ _ a b => exact .cfg a b
  | exit outside => exact .exit outside
  | step inside _ _ a b => rw [map_extend] at a; exact .step inside a b

end Transport

theorem encoded_eval (E : Encoding α σ F) (raw : Erasure.Primitive (May σ) F α)
    (r : LambdaSSA.Region F) (env : Env E.Atom) :
    Region.Eval (E.instr raw) env (r.mapInstr E.opcode) (E.world s) k (E.value x) (E.world t) ↔
      Region.Eval (transitions raw) (E.value.symm ∘ env) r s k x t := by
  let small := E.instr raw ∘ E.opcode
  refine (Region.Eval.mapInstr_iff (instr := small) E.opcode (fun _ _ _ _ _ => Iff.rfl)).trans ?_
  have back : ∀ f a u b v, small f a u b v →
      transitions raw f (E.value.symm a) (E.world.symm u) (E.value.symm b) (E.world.symm v) := by
    simp [small, Encoding.instr]
  have forth : ∀ f a u b v, transitions raw f a u b v →
      small f (E.value a) (E.world u) (E.value b) (E.world v) := by
    simp [small, Encoding.instr]
  constructor
  · intro h
    have hr := transport E.atom.symm E.world.symm back h
    change Region.Eval _ (E.value.symm ∘ env) _ _ _ (E.value.symm (E.value x)) _ at hr
    simpa only [Equiv.symm_apply_apply] using hr
  · intro h
    have hr := transport E.atom E.world forth h
    have eq : Value.map E.atom ∘ E.value.symm ∘ env = env :=
      funext fun i => E.value.apply_symm_apply (env i)
    rw [eq] at hr
    exact hr

end Silmaril.Calculi.ForspControlCategory.Normalized.Proofs
