module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Standard
public import Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
public import Silmaril.Logic.Lem.Datatype.Source.Expression.Standard

/-! # Reconstruct saved Lem collection and do clients under the release imports -/

namespace Silmaril.Logic.Lem.Tests.SugarReading
open Core Elaboration Reconstruction.Expression

variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules}
    (inc : Component p.rules r p.types) {fs : List Surface.File} (d : DevelopmentWith r p.types fs)

open Classes.Reconstruction.Linked (qualified namedTerm namedValues locals)

/-- Each parameter of these three shapes occurs in the projected
element. The compiler lists the requirements in parameter order. -/
public def setProfile (sig : Signature) :=
  qualified sig (List.ofFn fun i => ⟨Classes.Adapter.emptyClass Library.Collections.setType, i⟩)

public def single : Signature := ⟨["#0"], Sugar.Sets.ty (.param 0)⟩
public abbrev pairs : Signature := ⟨["#0","#1"], Sugar.Sets.ty (.prod (.param 0) (.param 1))⟩
public def mixed : Signature :=
  ⟨pairs.params, .arr (Sugar.Sets.ty (.param 0)) (.arr (.list (.param 1)) pairs.result)⟩

private theorem eval_named {T : TypeModel} {F : Fragment} (M : @Model T F)
    (q : Classes.Qualified) (δ : TyEnv q.plain.arity) (v : Term F q.ctx q.plain.body)
    (ds : Env δ (q.domains Ty.param)) :
    (namedTerm q v).eval M δ (namedValues q ds) = v.eval M δ (Indreln.Binders.extend (fun i => i.elim0) ds) := by
  unfold namedTerm namedValues locals
  generalize (Classes.Adapter.slots q).length = k, Classes.Reconstruction.Linked.slots_depth q = e
  cases e; rfl

include inc in
private theorem inlineIncluded : (Directives.Linker.rules t).Included r := by
  have h := Read.Combined.includesInline p
  refine ⟨h.1.trans inc.rules.1, ?_, ?_, ?_⟩
  · intros; apply inc.rules.2.1; apply h.2.1; assumption
  · intros; apply inc.rules.2.2.1; apply h.2.2.1; assumption
  · intros; apply inc.rules.2.2.2; apply h.2.2.2; assumption

-- Check the actual class and its ordered indices. Different erased
-- dictionaries can have identical Core types.
private def collection? (hooks : Hooks (some r) p.types) (path : Key) (sig : Signature) : Option Unit := do
  let w := d.world
  let hr : w.rules = some r := d.files.extension.rules_eq
  let hd := d.files.extension.types_eq
  let (ns, rhs) ← d.files.jobs.findSome? fun
    | .install scope decl _ => do
      let (x, e) ← Classes.Adapter.binding decl.val
      guard (scope.key x.val == path)
      return (scope.visible, e)
    | _ => none
  guard ((Annotation.formals rhs.val).2 matches .set [] | .comprehension false ..)
  guard (sig.params == inferredNames sig.params.length)
  let q := setProfile sig
  let ctx := (Classes.Adapter.inventory ((p.classes.trans inc).readNotes hr) ns).context
  guard (ctx.qualified.lookup path == some q)
  let v ← Shallow.value? d path q.lower
  guard (v.key == path)
  if h : (w.bodyAt v.key).isSome then
    let u ← Classes.Reconstruction.openArgs? (a := q.plain.body) (q.domains Ty.param) (v.saved h)
    let go := synthUsing w (hooks.runGroup w hr hd) ns sig.params 128
    let atom := (Classes.Reconstruction.proposer w ctx ns).sum (Read.Inline.proposer t go)
    let prop := (Sugar.Source.Meaning.standard p inc w hr hd ns sig.params).sum atom
    let some z := Read.read w ns _ _ prop.step 128 (Classes.Adapter.slots q) (locals q)
      rhs.val (namedTerm q u.val) | none
    have _ := z.lowers (Licensed.sum (Sugar.Source.Meaning.standard_licensed p inc w hr ns sig.params _)
      (Licensed.sum (Classes.Reconstruction.licensed (p.classes.trans inc) hr rfl)
        (Read.Inline.licensed (inlineIncluded p inc) hr)))
    let _ := p.types
    let laws := Read.Mixed.constructorsAt w hd hr
    have _ := fun (δ : TyEnv sig.params.length) (ds : Env δ (q.domains Ty.param)) =>
      (congrArg (fun f => Curried.uncurry δ (q.domains Ty.param) q.plain.body f ds) (v.saved_eq h δ).symm).trans
        ((Classes.Reconstruction.eval_open _ (v.saved h) u (w.runtimeAt hd) δ (fun i => i.elim0) ds).trans
          ((eval_named _ q δ u.val ds).symm.trans
            (congrFun (z.eval laws.1 laws.2 (Realizes.sum (Sugar.Source.Meaning.realizesAt _ hd δ)
              (Realizes.sum (Classes.Reconstruction.realizes _ δ laws.1) (Read.Inline.realizesAt hd δ)))) _)))
    return ()
  else none

private def definition? (hooks : Hooks (some r) p.types) (miss : Option (d.world.frag.Const Sugar.arbitraryScheme))
    (path : Key) (s : Scheme) : Option Unit := do
  let _ := p.types
  let w := d.world
  let hr : w.rules = some r := d.files.extension.rules_eq
  let hd := d.files.extension.types_eq
  let sig ← d.files.jobs.findSome? fun
    | .definition k _ spec _ => if k == path then
        some (spec.getD (asSignature (List.ofFn fun i : Fin s.arity => "a" ++ toString i.val) s (by simp)).val)
      else none
    | _ => none
  guard (sig.scheme == s)
  -- Read.Combined targets a plain Standard link. This host also
  -- installed library supplements and the optional completion.
  let cls := p.classes.trans inc
  let ctx := fun ns => (Classes.Adapter.inventory (cls.readNotes hr) ns).context
  let scalar := p.scalarPart (p.expressionPart.trans inc)
  let i : Component (Library.Adapter.rules t p.types) r (Library.Scalar.types p.types) :=
    cast (congrArg (Component (Library.Adapter.rules t p.types) r) p.scalars.eq_types.symm) scalar
  let hsc := hd.trans p.scalars.eq_types.symm
  let lib := includeThrough (i.includes hr hsc) (Library.Adapter.ownBasis t p.types)
  let rows := Datatype.Source.Expression.standardRuntime p inc w hr hd
  let prop := fun ns =>
    let go := synthUsing w (hooks.runGroup w hr hd) ns sig.params 128
    let atom := (Read.Literals.proposer lib (ctx ns) ns).sum (Classes.Reconstruction.proposer w (ctx ns) ns)
    let extra := (Read.Inline.proposer t go).sum (Datatype.Source.Expression.records rows ns)
    (Sugar.Source.Meaning.standard p inc w hr hd ns sig.params none miss).sum (atom.sum extra)
  let some u := Read.definition? d path sig _ _ (fun ns => (prop ns).step) 128 | none
  guard (u.value.key == path)
  have _ := u.result.lowers (Licensed.sum (Sugar.Source.Meaning.standard_licensed p inc w hr u.ns sig.params _)
    (Licensed.sum (Licensed.sum (Read.Literals.licensed hr scalar.rules cls rfl) (Classes.Reconstruction.licensed cls hr rfl))
      (Licensed.sum (Read.Inline.licensed (inlineIncluded p inc) hr) (Datatype.Source.Expression.licensed rows))))
  let laws := Read.Mixed.constructorsAt w hd hr
  have _ := fun (δ : TyEnv sig.params.length) =>
    u.denotes δ _ laws.1 laws.2 (Realizes.sum (Sugar.Source.Meaning.realizesAt _ hd δ)
      (Realizes.sum (Realizes.sum
        (Read.Mixed.realizes_onTypes hsc hd (Read.Literals.realizes (congrArg Option.isSome hr) δ))
        (Classes.Reconstruction.realizes (w.runtimeAt hd) δ laws.1))
        (Realizes.sum (Read.Inline.realizesAt hd δ)
          (Read.Mixed.realizes_onTypes rfl hd (Datatype.Source.Expression.realizes_runtime rows δ)))))
  return ()

public abbrev Audit (r : Rules) (D : TypeModel) :=
  ∀ {files}, DevelopmentWith r D files → String → List (String × Scheme) → Check Unit

/-- Recheck the complete saved term under the original job's namespace.
A completion, when supplied, is the exact additional symbol of the host. -/
public def verify (hooks : Hooks (some r) p.types) (miss : Option ((r.basis p.types).frag.Const Sugar.arbitraryScheme)) :
    Audit r p.types := fun d owner keys => do
  let _ := p.types
  let embed := (d.world.includes d.files.extension.rules_eq d.files.extension.types_eq).hom
  for (k,s) in keys do
    let path := [owner,k]
    let result := match [single, pairs, mixed].find? (fun sig => (setProfile sig).lower == s) with
      | some sig => collection? p inc d hooks path sig
      | none =>
        definition? p inc d hooks (miss.map (embed _)) path s <|> match s with
        | ⟨0, a⟩ => collection? p inc d hooks path ⟨[], a⟩
        | _ => none
    unless result.isSome do reject default ("cannot reconstruct the original " ++ owner ++ "." ++ k)

end Silmaril.Logic.Lem.Tests.SugarReading
