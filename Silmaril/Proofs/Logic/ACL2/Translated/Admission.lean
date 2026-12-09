module

public import Silmaril.Logic.ACL2.Translated.Admission.Defs
public import Silmaril.Logic.ACL2.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.Translated.Admission

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Translated Silmaril.Logic.ACL2.Translated.Admission
open Silmaril.Logic.ACL2.Standard

variable {S : Signature} (I : Interpretation S)

theorem objectTerm_eval {n : Nat} (env : Fin n → Object) :
    ∀ (value : Object) (t : Term S n), objectTerm value = some t →
      t.eval (objectModel S I) env = value
  | .cons head tail, t, h => by
    cases hh : objectTerm (S := S) (n := n) head <;> cases ht : objectTerm (S := S) (n := n) tail <;>
      simp [objectTerm, hh, ht] at h
    rename_i th tt
    subst h
    show Object.cons (th.eval (objectModel S I) env) (tt.eval (objectModel S I) env) = .cons head tail
    rw [objectTerm_eval env head th hh, objectTerm_eval env tail tt ht]
  | .rational q, t, h => by
    simp only [objectTerm] at h
    split_ifs at h with integral
    cases h
    exact integral
  | .symbol s, t, h | .character c, t, h | .string s, t, h
  | .complexRational r i ne, t, h => by
    simp only [objectTerm] at h
    split_ifs at h with hnil htruth <;> cases h <;>
      simp [Term.eval, objectModel, objectPrimitives, *]

mutual
  theorem toTerm_eval (add : AddLaw I) {scope : List Name} : ∀ {raw : Raw} (c : Checked S scope raw)
      (env : Fin scope.length → Object) (t : Term S scope.length), toTerm c = some t →
      t.eval (objectModel S I) env = c.eval I env
    | _, .var slot _, env, t, h => by
      simp only [toTerm, Option.some.injEq] at h
      subst h
      rfl
    | _, .quote value _, env, t, h => objectTerm_eval I env value t h
    | _, .ite test yes no, env, t, h => by
      cases ht : toTerm test <;> cases hy : toTerm yes <;> cases hn : toTerm no <;>
        simp [toTerm, ht, hy, hn] at h
      subst h
      rename_i tt ty tn
      simp only [Term.eval, Checked.eval, toTerm_eval add test env tt ht, toTerm_eval add yes env ty hy,
        toTerm_eval add no env tn hn]
      rfl
    | _, .call (.primitive .cons _ binary) args, env, t, h => by
      cases ha : toArgs args <;> simp [toTerm, ha] at h
      subst h
      rename_i a
      simp only [Term.eval, Checked.eval, Callee.eval, Primitive.eval, toArgs_eval add args env a ha]
      rfl
    | _, .call (.primitive .equal _ binary) args, env, t, h => by
      cases ha : toArgs args <;> simp [toTerm, ha] at h
      subst h
      rename_i a
      simp only [Term.eval, Checked.eval, Callee.eval, Primitive.eval, toArgs_eval add args env a ha]
      rfl
    | _, .call (.primitive .binaryAdd _ binary) args, env, t, h => by
      by_cases declared : S.arity Primitive.binaryAdd.name = some 2
      · cases ha : toArgs args <;> simp [toTerm, ha, declared] at h
        subst h
        rename_i a
        simp only [Term.eval, Checked.eval, Callee.eval, Primitive.eval]
        refine (add declared _).trans ?_
        simp only [toArgs_eval add args env a ha]
      · cases ha : toArgs args <;> simp [toTerm, ha, declared] at h
    | _, .call (.external declared) args, env, t, h => by
      cases ha : toArgs args <;> simp [toTerm, ha] at h
      subst h
      rename_i a
      exact congrArg (I ⟨_, declared⟩) (funext (toArgs_eval add args env a ha))
    | _, .lambda (formals := formals) _ arity body args, env, t, h => by
      cases hb : toTerm body <;> cases ha : toArgs args <;> simp [toTerm, hb, ha] at h
      subst h
      rename_i tb a
      refine (Term.eval_subst (objectModel S I) env _ tb).trans ?_
      have frame : (fun i : Fin formals.length => (a (i.cast arity)).eval (objectModel S I) env) =
          fun i : Fin formals.length => args.eval I env (i.cast arity) :=
        funext fun i => toArgs_eval add args env a ha (i.cast arity)
      rw [frame]
      exact toTerm_eval add body _ tb hb

  theorem toArgs_eval (add : AddLaw I) {scope : List Name} : ∀ {raw : RawArgs} (c : CheckedArgs S scope raw)
      (env : Fin scope.length → Object) (a : Fin raw.arity → Term S scope.length), toArgs c = some a →
      ∀ i, (a i).eval (objectModel S I) env = c.eval I env i
    | _, .nil, _, _, _, i => i.elim0
    | _, .cons head tail, env, a, h, i => by
      cases hh : toTerm head <;> cases ht : toArgs tail <;> simp [toArgs, hh, ht] at h
      rename_i th ta
      have h := Option.some.inj h
      subst h
      cases i using Fin.cases with
      | zero => exact toTerm_eval add head env th hh
      | succ i => exact toArgs_eval add tail env ta ht i
end

end Silmaril.Proofs.Logic.ACL2.Translated.Admission
