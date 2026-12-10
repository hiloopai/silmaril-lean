module

public import Silmaril.Calculi.ForspTyped.Thms

/-! # Fixed-point induction excludes finite outcomes of self-application -/

namespace Silmaril.Calculi.ForspTyped.Proofs

open Forsp.Reference Partial
open Forsp.Examples (omega)
open Forsp (graph)

private def selfApply (x : String) : Value :=
  .list (Forsp.Examples.pop x ++ Forsp.Examples.push x ++ [.sym x])

private def self (i j : Nat) : Value := .closure (label (selfApply "x") i).1 env j

/-- This upper bound retains successful primitive replies and excludes
application of the self-applying closure to itself. -/
private def bound : Calls String Int64 Prim World
  | .prim p, st, r => ∀ out, handler p st = (.next, out) → r = .ok out
  | .closure body captured j, st, _ =>
    ∀ i, body = (label (selfApply "x") i).1 → captured = env → st.stack ≠ [self i j]
  | _, _, _ => True

/-- Each copy of the code can have different pair labels. -/
private theorem blocked (i j k : Nat) (x : String) (hx : x = "x" ∨ x = "w")
    (w : World) (r : Outcome String Int64 Prim World) :
    ¬ interpret rules bound (label (selfApply x) k).1 ⟨env, [self i j], w⟩ r := by
  let e := (x, self i j) :: env
  rcases hx with rfl | rfl
  all_goals
    rintro ⟨_, rfl, mid, pop, cont⟩
    have hp : mid = .ok ⟨e, [], w⟩ := pop _ rfl
    subst mid
    obtain ⟨_, rfl, mid, push, cont⟩ := cont
    have hu : mid = .ok ⟨e, [self i j], w⟩ := push _ rfl
    subst mid
    obtain ⟨_, app, _⟩ := cont
    exact app i rfl rfl rfl

private theorem prefixed : Below (unfoldCalls rules (graph handler) bound) bound := by
  intro v st r h
  cases v with
  | prim p =>
    obtain ⟨act, out, hr, k⟩ := h
    intro out' eq
    cases hr.symm.trans eq
    exact k
  | closure b e j =>
    rintro i rfl rfl stack
    obtain ⟨mid, hb, _⟩ := h
    change interpret rules bound _ ⟨env, st.stack, st.world⟩ mid at hb
    rw [stack] at hb
    exact blocked i j i "x" (.inl rfl) st.world mid hb
  | _ => trivial

public theorem omega_empty (input : List Value) (r : Outcome String Int64 Prim World) :
    ¬ denote rules (graph handler) (label omega 1).1 (start omega input).store r := by
  intro h
  have upper := interpret_mono (calls_least prefixed) _ _ _ h
  obtain ⟨_, rfl, tail⟩ := upper
  exact blocked _ _ _ "w" (.inr rfl) _ r tail

public theorem omega_untypable {Δ : Ctx} {t : Shape} : ¬ WellTyped [] .nil omega Δ t := by
  rintro ⟨p, hb⟩
  have initial : Related [] .nil ((), ()) (start omega).store := ⟨rfl, rfl⟩
  obtain ⟨_, hd, _⟩ := fundamental p (hb.label 1) initial
  exact omega_empty [] _ hd

end Silmaril.Calculi.ForspTyped.Proofs
