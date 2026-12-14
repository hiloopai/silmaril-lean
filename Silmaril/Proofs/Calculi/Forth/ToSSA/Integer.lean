module

public import Silmaril.Calculi.Forth.ToSSA.Integer.Model
public import Silmaril.Calculi.Forth.ToSSA.Kleisli

public section
namespace Silmaril.Calculi.Forth.ToSSA.Proofs

private theorem stack_append (op : StackOp) {x y : List Int} (t : List Int)
    (h : op.apply x = .ok y) : op.apply (x ++ t) = .ok (y ++ t) := by
  unfold StackOp.apply at h
  split at h <;> cases h <;> rfl

private theorem prim_append (p : Concrete.Prim) {x y : List Int} (t : List Int)
    (h : p.apply x = .ok y) : p.apply (x ++ t) = .ok (y ++ t) := by
  unfold Concrete.Prim.apply at h
  split at h
  · exact stack_append _ t h
  all_goals try cases h
  all_goals try rfl
  split at h <;> cases h
  simp_all [Concrete.Prim.apply]

open Typed Typed.Integer Premonoidal.Data ToSSA.Integer Isotope Isotope.LambdaSSA

theorem integer_models (prog : Forth.Concrete.Program) :
    Models prog.machine (Premonoidal.Concrete.handler primitives) := by
  rintro p i o ⟨e, ok, s, rfl, rfl⟩ x
  let pre := (cut e.input s x).2
  let tail := (cut e.input s x).1
  have hp : p.apply pre.val = .ok (primitives p e ok pre).val :=
    (primitive_safe ⟨[], []⟩).models p _ _ _ pre
  have hx : x.val = pre.val ++ tail.val := by
    rw [← append_val, append_cut]
  change p.apply x.val = .ok (append (primitives p e ok pre) tail).val
  rw [hx, append_val]
  exact prim_append p tail.val hp

variable {text : String} {i o : Shape Kind} {depth : Option Nat} {term : Tm (Op spec)}

theorem expanded_agreement (c : Expanded text i) (x : Stack spec i) :
    execute (m := Id) .unit instructions (compile c.code) (encode x) = encode (c.denote x) := by
  have hm := integer_models c.program
  have compat : Compatible c.program.machine.test (Premonoidal.Concrete.handler primitives)
      instructions := assignment_compatible (· != 0) primitives .unit
  apply (ToSSA.eval_id_iff .unit c.code hm compat x _).mp
  exact (c.code.eval_iff (primitive_safe c.program).models x).mpr rfl

theorem compile_correct (hc : compile? text i depth = some (o, term)) (x : Stack spec i) :
    Tm.HasType [stackTy i] term (stackTy o) ∧
      ∃ y : Stack spec o, execute (m := Id) .unit instructions term (encode x) = encode y ∧
        run? text x.val i depth = some y.val ∧
        (∀ ys, (∃ n, Concrete.interpret text n x.val = .ok ys) ↔ ys = y.val) := by
  obtain ⟨c, hex, eq⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have h := expanded_agreement c x
  refine ⟨ToSSA.compile_typed c.code, c.denote x, h, ?_, c.interpret_iff x⟩
  have hx := unpack_encode x
  change ToSSA.unpack spec i (pack x.val) = some x at hx
  simp [run?, hc, hx, h, unpack_encode]

theorem run_sound {xs ys : List Int} (h : run? text xs i depth = some ys) :
    ∃ n, Concrete.interpret text n xs = .ok ys := by
  cases hc : compile? text i depth with
  | none => simp [run?, hc] at h
  | some ot =>
    cases hx : ToSSA.unpack spec i (pack xs) with
    | none => simp [run?, hc, hx] at h
    | some x =>
      have he : x.val = xs := ToSSA.pack_injective (encode_unpack hx)
      obtain ⟨_, y, _, hy, iff⟩ := compile_correct hc x
      rw [he, h] at hy
      rw [← he]
      exact (iff ys).mpr (Option.some.inj hy)

end Silmaril.Calculi.Forth.ToSSA.Proofs
