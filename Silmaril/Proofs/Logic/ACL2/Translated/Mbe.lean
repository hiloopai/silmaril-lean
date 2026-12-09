module

public import Silmaril.Logic.ACL2.Translated.Mbe.Defs

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.Translated.Mbe

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Translated Silmaril.Logic.ACL2.Translated.Guards
open Silmaril.Logic.ACL2.Translated.Mbe Silmaril.Logic.ACL2.Standard

variable {S : Signature} (M : Interpretation S) (G : GuardTable S)

mutual
  theorem execute_sound (law : ReturnLastLaw M) {scope : List Name} : ∀ {raw : Raw} (c : Checked S scope raw)
      (env : Fin scope.length → Object), execObligation M G env c = true → mbeEquality M env c = true →
      execute M G env c = some (c.eval M env)
    | _, .var _ _, _, _, _ => rfl
    | _, .quote _ _, _, _, _ => rfl
    | _, .ite test yes no, env, ho, he => by
      simp only [execObligation, Bool.and_eq_true] at ho
      simp only [mbeEquality, Bool.and_eq_true] at he
      simp only [execute, execute_sound law test env ho.1 he.1, Option.bind_eq_bind, Option.bind_some,
        Checked.eval]
      by_cases e : test.eval M env = Object.nil
      · have ho := ho.2
        have he := he.2
        simp only [e, ↓reduceIte] at ho he ⊢
        exact execute_sound law no env ho he
      · have ho := ho.2
        have he := he.2
        simp only [e, ↓reduceIte] at ho he ⊢
        exact execute_sound law yes env ho he
    | _, .call (name := name) (actuals := actuals) callee args, env, ho, he => by
      by_cases hm : IsMbe name actuals = true
      · simp only [execObligation, hm, ↓reduceIte] at ho
        simp only [mbeEquality, hm, ↓reduceIte] at he
        simp only [execute, hm, ↓reduceIte]
        exact mbe_sound law callee args hm env ho he
      · simp only [execObligation, hm, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ho
        simp only [mbeEquality, hm, Bool.false_eq_true, ↓reduceIte] at he
        simp only [execute, hm, Bool.false_eq_true, ↓reduceIte, executeArgs_sound law args env ho.1 he,
          Option.bind_eq_bind, Option.bind_some, ho.2]
        rfl
    | _, .lambda _ arity body args, env, ho, he => by
      simp only [execObligation, Bool.and_eq_true] at ho
      simp only [mbeEquality, Bool.and_eq_true] at he
      simp only [execute, executeArgs_sound law args env ho.1 he.1, Option.bind_eq_bind, Option.bind_some]
      exact execute_sound law body _ ho.2 he.2

  theorem executeArgs_sound (law : ReturnLastLaw M) {scope : List Name} : ∀ {raw : RawArgs} (c : CheckedArgs S scope raw)
      (env : Fin scope.length → Object), execObligationArgs M G env c = true →
      mbeEqualityArgs M env c = true → executeArgs M G env c = some (c.eval M env)
    | _, .nil, _, _, _ => rfl
    | _, .cons head tail, env, ho, he => by
      simp only [execObligationArgs, Bool.and_eq_true] at ho
      simp only [mbeEqualityArgs, Bool.and_eq_true] at he
      simp only [executeArgs, execute_sound law head env ho.1 he.1, executeArgs_sound law tail env ho.2 he.2,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rfl

  theorem mbe_sound (law : ReturnLastLaw M) {scope : List Name} {name : Name} : ∀ {raw : RawArgs}
      (callee : Callee S name raw.arity) (args : CheckedArgs S scope raw), IsMbe name raw = true →
      ∀ (env : Fin scope.length → Object), mbeExecObligation M G env args = true →
      mbeNodeEquality M env args = true → executeMbe M G env args = some ((Checked.call callee args).eval M env)
    | _, callee, .cons (.quote _ _) (.cons exec (.cons logic .nil)), hm, env, ho, he => by
      simp only [IsMbe, Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨rfl, -⟩ := hm
      simp only [mbeExecObligation] at ho
      simp only [mbeNodeEquality, Bool.and_eq_true, decide_eq_true_eq] at he
      simp only [executeMbe, execute_sound law exec env ho he.1, he.2]
      cases callee with
      | primitive op named _ => cases op <;> simp [Primitive.name, returnLastName] at named
      | external declared =>
        refine congrArg some ?_
        refine Eq.trans ?_ (law declared _).symm
        rfl
    | _, _, .nil, hm, _, _, _ | _, _, .cons (.var _ _) _, hm, _, _, _
    | _, _, .cons (.ite _ _ _) _, hm, _, _, _ | _, _, .cons (.call _ _) _, hm, _, _, _
    | _, _, .cons (.lambda _ _ _ _) _, hm, _, _, _ | _, _, .cons (.quote _ _) .nil, hm, _, _, _
    | _, _, .cons (.quote _ _) (.cons _ .nil), hm, _, _, _
    | _, _, .cons (.quote _ _) (.cons _ (.cons _ (.cons _ _))), hm, _, _, _ => by
      simp [IsMbe, mbeActuals] at hm
end

end Silmaril.Proofs.Logic.ACL2.Translated.Mbe
