module

public import Silmaril.Logic.Lem.Elaboration.Code.Defs
public import Silmaril.Logic.Lem.Elaboration.Expression.Check

/-! # Check obligations against the preceding definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

structure Definition (w : World) (ns : Namespace) (e : Surface.Expr) (spec : Option Signature) where
  sig : Signature
  body : Checked w ns sig.params [] Fin.elim0 e.val sig.result
  agrees : Admitted w ns e.val spec sig body.term

/-- Only the type crosses the proposal boundary. The normal expression
checker constructs the term and lowering evidence in the preceding world. -/
def checkProposal (fuel : Nat) (w : World) (hook : ExpressionHook w) (ns : Namespace)
    (e : Surface.Expr) (bare : Annotation.Source.node e.val = []) (scheme : Core.Scheme) :
    Check {d : Definition w ns e none // d.sig.scheme = scheme ∧ Proposed w ns e.val d.sig d.body.term} := do
  let ⟨sig, exactType⟩ := asSignature (inferredNames scheme.arity) scheme (by simp [inferredNames])
  if used : sig.UsesParams then
    let b ← checkBodyWith fuel w hook ns sig e
    let ok : Proposed w ns e.val sig b.term := ⟨bare, used, b.lowers⟩
    return ⟨⟨sig, b, .inr ⟨rfl, .inr (.inr ok)⟩⟩, exactType, ok⟩
  else reject e.span "proposed scheme has duplicate or unused type parameters"

def checkDefinitionUsing (fuel : Nat) (w : World) (hook : ExpressionHook w)
    (propose : Namespace → Surface.Expr → Option Core.Scheme) (ns : Namespace) (e : Surface.Expr) :
    (spec : Option Signature) → Check (Definition w ns e spec)
  | some sig => do return ⟨sig, ← checkBodyWith fuel w hook ns sig e, .inl rfl⟩
  | none => do
    let mono := fun (t : Synth w ns [] [] Fin.elim0 e.val) =>
      (⟨⟨[], t.1⟩, t.2, .inl rfl⟩ : Definition w ns e none)
    if fuel == 0 then reject e.span "expression depth exhausted"
    -- Resolved trees have no annotations. A root hook still has priority.
    if let some u := resolveExpr w ns fuel [] e then
      if let some result := hook ns [] (synthWith w hook ns [] (fuel - 1)) [] Fin.elim0 e none then
        return mono (← result)
      let g ← generalizeResolved e.span u
      return ⟨g.sig, g.body, .inr ⟨rfl, .inl g.principal⟩⟩
    let annotations := Annotation.Source.node e.val
    if bare : annotations = [] then
      if let some scheme := propose ns e then
        return (← checkProposal fuel w hook ns e bare scheme).val
    let ps := (Annotation.types annotations).eraseDups
    if ps.isEmpty then
      return mono (← synthWith w hook ns [] fuel [] Fin.elim0 e none)
    let ⟨a, body⟩ ← synthWith w hook ns ps fuel [] Fin.elim0 e none
    let sig : Signature := ⟨ps, a⟩
    if ok : sig.UsesParams then
      return ⟨sig, body, .inr ⟨rfl, .inr (.inl ⟨rfl, ok⟩)⟩⟩
    else
      let used := (Inference.instantiate (n := 0) sig.scheme 0).vars
      let unused := ps.zipIdx.filterMap fun (x, i) => if used.contains i then none else some x
      reject e.span s!"ambiguous annotation variables absent from the definition type: {repr unused}"

/-- Standalone expression checking with no scheme proposals. -/
def checkDefinitionWith (fuel : Nat) (w : World) (hook : ExpressionHook w) :=
  checkDefinitionUsing fuel w hook (fun _ _ => none)

def compileWith (fuel : Nat) (w : World) (hooks : Hooks w.rules w.types) :
    (jobs : List Job) → Check (Σ v, Code w jobs v)
  | [] => .ok ⟨w, .done w⟩
  | .install s d p :: jobs => do
    let recur := fun ps => synthWith w (hooks.expression w rfl rfl) s.visible ps fuel
    let some result := hooks.runInstall w rfl rfl s d p recur
      | reject d.span "planned declaration has no typed installer"
    let i ← result
    if ok : p.provided s w i.world then
      let ⟨v, rest⟩ ← compileWith fuel i.world (hooks.forward i.extension) jobs
      return ⟨v, .install i ok rest⟩
    else if !p.providedValues s w i.world then
      reject d.span "adapter failed to supply a fresh symbol at its declared signature"
    else if !p.providedFamilies s w i.world then
      reject d.span "missing, conflicting or incorrectly typed numeric family"
    else reject d.span "alias has no preceding or newly published canonical value"
  | .definition k ns spec e :: jobs =>
    if family : (w.familyAt k).isSome then reject e.span s!"duplicate numeric family identity {repr k}"
    else match h : w.lookup k with
    | some _ => reject e.span s!"duplicate global identity {repr k}"
    | none =>
      let checked := checkDefinitionUsing fuel w (hooks.expression w rfl rfl) (hooks.propose w rfl rfl) ns e spec
      checked.bind fun d => do
        let ⟨v, rest⟩ ← compileWith fuel (w.extend k d.sig.scheme d.body.term) hooks jobs
        return ⟨v, .defn d.sig d.body d.agrees ⟨h, by simpa using family⟩ rest⟩
  | .claim _ ns _ e :: jobs =>
    (checkBodyWith fuel w (hooks.expression w rfl rfl) ns ⟨[], .bool⟩ e).bind fun t => do
      let ⟨v, rest⟩ ← compileWith fuel w hooks jobs
      return ⟨v, .claim t rest⟩

def checkDefinition (fuel : Nat) (w : World) :=
  checkDefinitionWith fuel w (({} : Hooks w.rules w.types).expression w rfl rfl)

def compile (fuel : Nat) (w : World) := compileWith fuel w {}

end Silmaril.Logic.Lem.Elaboration
