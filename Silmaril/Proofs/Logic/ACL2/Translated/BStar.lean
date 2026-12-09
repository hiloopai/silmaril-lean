module

public import Silmaril.Logic.ACL2.Translated.BStar.Defs

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.Translated.BStar

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Translated Silmaril.Logic.ACL2.Translated.BStar
open Silmaril.Logic.ACL2.Standard

variable {S : Signature} (M : Interpretation S)

theorem varArgs_arity : ∀ names : List Name, (varArgs names).arity = names.length
  | [] => rfl
  | _ :: names => by simp [varArgs, RawArgs.arity, varArgs_arity names]

theorem eval_var {scope : List Name} {name : Name} (env : Name → Object) :
    ∀ c : Checked S scope (.var name), c.eval M (named env scope) = env name
  | .var slot bound => by
    show env (scope.get slot) = env name
    rw [bound]

theorem lower_var {scope : List Name} {name : Name} (mem : name ∈ scope) :
    ∃ c, lower S scope (.var name) = some c := by
  obtain ⟨slot, hslot⟩ : ∃ slot, scope.findFinIdx? (fun formal => decide (formal = name)) = some slot := by
    apply Option.isSome_iff_exists.mp
    rw [List.isSome_findFinIdx?]
    simpa using mem
  have bound : scope.get slot = name := by
    simpa using (List.findFinIdx?_eq_some_iff.mp hslot).1
  exact ⟨.var slot bound, by simp [lower, hslot]; exact bound⟩

theorem lowerArgs_varArgs {scope : List Name} (env : Name → Object) :
    ∀ names : List Name, (∀ n ∈ names, n ∈ scope) →
      ∃ c, lowerArgs S scope (varArgs names) = some c ∧
        ∀ (k : Nat) (hk : k < (varArgs names).arity),
          c.eval M (named env scope) ⟨k, hk⟩ = env (names[k]'(by rwa [varArgs_arity] at hk))
  | [], _ => ⟨.nil, rfl, fun k hk => absurd hk (by simp [varArgs, RawArgs.arity])⟩
  | name :: names, mem => by
    obtain ⟨c, hc⟩ := lower_var (S := S) (mem name (by simp))
    obtain ⟨cs, hcs, eval⟩ := lowerArgs_varArgs env names (fun n h => mem n (by simp [h]))
    refine ⟨.cons c cs, by simp [varArgs, lowerArgs, hc, hcs], ?_⟩
    intro k hk
    cases k with
    | zero => exact eval_var M env c
    | succ k => exact eval k (by simp [varArgs, RawArgs.arity] at hk; omega)

theorem extend_nodup {scope : List Name} (name : Name) (nodup : scope.Nodup) :
    (extend name scope).Nodup :=
  List.nodup_cons.2 ⟨by simp [List.mem_filter], nodup.filter _⟩

theorem elaborate_eval : ∀ (binders : List Binder) (body : Raw) (scope : List Name)
    (env : Name → Object), scope.Nodup →
    (lower S scope (elaborate scope binders body)).map (·.eval M (named env scope)) =
      eval? M scope env binders body
  | [], _, _, _, _ => rfl
  | .when test result :: rest, body, scope, env, nodup => by
    have ih := elaborate_eval rest body scope env nodup
    simp only [elaborate, eval?, lower]
    rw [← ih]
    cases lower S scope test <;> cases lower S scope result <;>
      cases lower S scope (elaborate scope rest body) <;> simp [Checked.eval]
  | .bind name value :: rest, body, scope, env, nodup => by
    have distinct := extend_nodup name nodup
    have arity : (extend name scope).length =
        (RawArgs.cons value (varArgs (scope.filter (· ≠ name)))).arity := by
      simp [extend, RawArgs.arity, varArgs_arity]
    obtain ⟨cs, hcs, hcsEval⟩ := lowerArgs_varArgs M (S := S) env (scope.filter (· ≠ name))
      (fun n h => (List.mem_filter.mp h).1)
    simp only [elaborate, eval?]
    rw [lower, dite_eq_left distinct, dite_eq_left arity]
    cases hv : lower S scope value with
    | none => simp [lowerArgs, hv]
    | some cv =>
      let env' : Name → Object := fun other =>
        if other = name then cv.eval M (named env scope) else env other
      have ih := elaborate_eval rest body (extend name scope) env' distinct
      have frame : (fun i : Fin (extend name scope).length =>
          (CheckedArgs.cons cv cs).eval M (named env scope) (i.cast arity)) =
          named env' (extend name scope) := by
        funext i
        obtain ⟨k, hk⟩ := i
        cases k with
        | zero =>
          change (CheckedArgs.cons cv cs).eval M (named env scope) (Fin.cast arity ⟨0, hk⟩) =
            env' ((extend name scope).get ⟨0, hk⟩)
          calc (CheckedArgs.cons cv cs).eval M (named env scope) (Fin.cast arity ⟨0, hk⟩)
              = cv.eval M (named env scope) := rfl
            _ = env' ((extend name scope).get ⟨0, hk⟩) := by simp [env', extend]
        | succ k =>
          have hk' : k < (scope.filter (· ≠ name)).length := by simpa [extend] using hk
          have ne : (scope.filter (· ≠ name))[k] ≠ name := by
            have := List.getElem_mem hk'
            simpa using (List.mem_filter.mp this).2
          change (CheckedArgs.cons cv cs).eval M (named env scope) (Fin.cast arity ⟨k + 1, hk⟩) =
            env' ((extend name scope).get ⟨k + 1, hk⟩)
          calc (CheckedArgs.cons cv cs).eval M (named env scope) (Fin.cast arity ⟨k + 1, hk⟩)
              = cs.eval M (named env scope) ⟨k, by rw [varArgs_arity]; exact hk'⟩ := rfl
            _ = env (scope.filter (· ≠ name))[k] := hcsEval k _
            _ = env' ((extend name scope).get ⟨k + 1, hk⟩) := by
              simp only [env', extend, List.get_eq_getElem, List.getElem_cons_succ, ne, ↓reduceIte]
      simp only [lowerArgs, hv, hcs]
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      rw [← ih]
      cases lower S (extend name scope) (elaborate (extend name scope) rest body) with
      | none => rfl
      | some cb => simp [Checked.eval, ← frame]

theorem eval?_isSome : ∀ (binders : List Binder) (body : Raw) (scope : List Name)
    (env : Name → Object),
    (eval? M scope env binders body).isSome = wellScoped S scope binders body
  | [], body, scope, env => by simp [eval?, wellScoped]
  | .bind name value :: rest, body, scope, env => by
    simp only [eval?, wellScoped]
    cases lower S scope value <;> simp [eval?_isSome rest body]
  | .when test result :: rest, body, scope, env => by
    simp only [eval?, wellScoped]
    rw [← eval?_isSome rest body scope env]
    cases lower S scope test <;> cases lower S scope result <;>
      cases eval? M scope env rest body <;> simp

theorem elaborate_isSome (binders : List Binder) (body : Raw) {scope : List Name}
    (nodup : scope.Nodup) :
    (lower S scope (elaborate scope binders body)).isSome = wellScoped S scope binders body := by
  let M : Interpretation S := fun _ _ => Object.nil
  rw [← eval?_isSome M binders body scope (fun _ => Object.nil),
    ← elaborate_eval M binders body scope (fun _ => Object.nil) nodup, Option.isSome_map]

end Silmaril.Proofs.Logic.ACL2.Translated.BStar
