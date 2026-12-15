module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Hoare.Poll

/-! # The fuel guard and the loop rule in both readings of the logic -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs.Every
open Core Logic.Hoare Numerics Validation
open Logic.Core (Post)

variable {H : Type} {P : Profile} {host : HostSemantics H} {mode : Corr}
variable {s : Store H} {f : Frame} {Q : Post H}

/-- Exits of the conditional used here. A branch crosses its label. -/
def guardPost (Q : Post H) : Post H := fun s f o =>
  match o with
  | .normal vs => Q s f (.normal vs)
  | .br (l + 1) vs => Q s f (.br l vs)
  | .trap => Q s f .trap
  | .throw a => Q s f (.throw a)
  | _ => False

private theorem branch {body : Expr} (h : Wp mode P host s f (expression body) (guardPost Q)) :
    Wp mode P host s f [.plain (.block (.value i32) body)] Q := by
  cases mode with
  | part =>
    apply HWP.block (us := []) (vs := []) (t₁ := []) (t₂ := [Ty.i32]) rfl rfl
    refine HWP.mono ?_ h
    rintro t g (vs | ⟨_ | l, vs⟩ | vs | _ | a | ⟨vs, a, c⟩ | ⟨vs, c⟩) hq
    · change HWP P host t g (vals vs ++ []) Q
      rw [List.append_nil]
      exact HWP.of_vals hq
    all_goals first | exact hq | contradiction
  | total =>
    apply TWP.block (us := []) (vs := []) (t₁ := []) (t₂ := [Ty.i32]) rfl rfl
    refine TSafe.post_mono h ?_
    rintro t g (vs | ⟨_ | l, vs⟩ | vs | _ | a | ⟨vs, a, c⟩ | ⟨vs, c⟩) hq
    · change TWP P host t g (vals vs ++ []) Q
      rw [List.append_nil]
      exact Wp.of_vals (m := .total) hq
    all_goals first | exact hq | contradiction

theorem guard_wp {x : BitVec 32} {yes no : Expr}
    (hy : x ≠ 0 → Wp mode P host s f (expression yes) (guardPost Q))
    (hn : x = 0 → Wp mode P host s f (expression no) (guardPost Q)) :
    Wp mode P host s f (vals [.i32 x] ++ [.plain (.if_ (.value i32) yes no)]) Q := by
  cases mode with
  | part => exact HWP.if_ (us := []) (fun h => branch (hy h)) (fun h => branch (hn h))
  | total =>
    apply TWP.if_ (us := [])
    split
    · exact branch (hy (by assumption))
    · exact branch (hn (not_not.mp (by assumption)))

/-- For partial correctness the same back-edge proof works after dropping the decrease. -/
theorem loop_wp {body : Expr} {I : Store H → Frame → List Val → Prop}
    {V : Store H → Frame → List Val → Nat} (start : I s f [])
    (empty : ∀ t g vs, I t g vs → vs = [])
    (body_wp : ∀ t g vs, I t g vs →
      Wp mode P host t g (vals vs ++ expression body) (loopPostT 0 [] I V (V t g vs) Q)) :
    Wp mode P host s f [.plain (.loop (.value i32) body)] Q := by
  have len t g vs (h : I t g vs) : vs.length = 0 := by rw [empty _ _ _ h]; rfl
  cases mode with
  | total =>
    exact TWP.loop (us := []) (t₁ := []) (t₂ := [Ty.i32]) (fun _ _ _ _ => rfl) len body_wp start
  | part =>
    refine HWP.loop (us := []) (t₁ := []) (t₂ := [Ty.i32]) (fun _ _ _ _ => rfl) len ?_ start
    intro t g vs hi
    refine HWP.mono ?_ (body_wp t g vs hi)
    rintro _ _ (_ | ⟨_ | l, vs⟩ | _ | _ | _ | _ | _) h
    · exact h
    · obtain ⟨a, b, he, hn, hi, _⟩ := h
      exact ⟨a, b, he, hn, hi⟩
    all_goals exact h

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs.Every
