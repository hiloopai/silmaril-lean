module

public import Silmaril.Logic.Milawa.Level8.Ground.Evaluator.Defs

/-! Runtime hard-error detection for typed ordinary GROUND. Pinned ACL2
evaluates ordinary arguments eagerly, uses lazy IF, and reports an error
on a reached addition whose sum is at least 2^30. -/

@[expose] public section

namespace Silmaril.Milawa.ClauseRewrite.Live.GroundRuntime

open Level8.Ground (Evaluation bindValues definitionGuard initialArities)

/-- An outer failure is a reached hard error. A successful outer result
contains the optional value from the logical evaluator. -/
abbrev Attempt := Option (Option Object)

def addOverflows : String → List Object → Bool
  | "+", [left, right] => decide (1073741824 ≤ left.natFix + right.natFix)
  | _, _ => false

mutual
  /-- Keep every value produced by the checked evaluator. On a miss, visit
  the source's reached subexpressions to distinguish an ordinary miss from
  a runtime hard error. The extra traversal cannot supply a new value. -/
  def attempt (ctx : Context) (depth : Nat) (term : Term) : Attempt :=
    match Evaluation.run ctx depth term with
    | some ⟨value, _⟩ => some (some value)
    | none =>
      let status : Option Unit := do
        if _positive : depth = 0 then return ()
        match term with
        | .var _ | .quote _ => return ()
        | .call "IF" (.cons test (.cons yes (.cons no .nil))) =>
          let some value ← attempt ctx depth test | return ()
          let _ ← if value == .nil then attempt ctx depth no else attempt ctx depth yes
          return ()
        | .call name args =>
          let some values ← attemptArgs ctx depth args | return ()
          match initialArities.lookup name with
          | some arity =>
            if arity == values.length && addOverflows name values then none else some ()
          | none =>
            let some defn := ctx.definitions.find? (fun entry => entry.name == name) | return ()
            if defn.formals.length == values.length && definitionGuard ctx defn then
              let _ ← attempt ctx (depth - 1) (defn.body.substitute (bindValues defn.formals values))
              return ()
            else return ()
        | .lambda formals body args =>
          let some values ← attemptArgs ctx depth args | return ()
          let _ ← attempt ctx (depth - 1) (body.substitute (bindValues formals values))
          return ()
      status.map fun _ => none
  termination_by (depth, sizeOf term)
  decreasing_by all_goals (simp_wf; omega)

  /-- The tail is reached after a head miss. A head hard error aborts
  immediately. Operator dispatch waits for all argument values. -/
  def attemptArgs (ctx : Context) (depth : Nat) (args : Arguments) :
      Option (Option (List Object)) :=
    match args with
    | .nil => some (some [])
    | .cons head tail => do
      let value ← attempt ctx depth head
      let values ← attemptArgs ctx depth tail
      return List.cons <$> value <*> values
  termination_by (depth, sizeOf args)
  decreasing_by all_goals (simp_wf; omega)
end

end Silmaril.Milawa.ClauseRewrite.Live.GroundRuntime
