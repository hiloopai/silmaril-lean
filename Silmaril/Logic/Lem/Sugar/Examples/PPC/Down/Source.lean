module

public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Thms
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Recursive
public import Silmaril.Logic.Lem.Standard.Denotation.Defs

/-! # Transfer from the original PPC declaration sites and their instance tables -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down
open Core Elaboration Library.Collections CrossTarget
open CrossTarget.Scheduled (Origin Original)

variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {k : Key} {q : Classes.Qualified}

/-- Recheck the surface RHS with its original imports and the ordered
factories from *before* installation. Require the exact stored syntax. -/
structure Source (d : Spine t ss) (k : Key) (q : Classes.Qualified) where
  origin : Origin d k
  profile : origin.q = q
  original : Original origin

def source (d : Spine t ss) (k : Key) (q : Classes.Qualified) : Check (Source d k q) :=
  match Scheduled.origin? d k with
  | none => reject default s!"no qualified installation of {repr k}"
  | some a =>
    if eq : a.q = q then a.check.map fun o => ⟨a, eq, o⟩
    else reject a.site.decl.span s!"unexpected qualification of {repr k}"

abbrev Source.RHS (s : Source d k q) := Standard.Denotation.RHS s.original.source s.original.body.mixed

abbrev Judgment (D : TypeModel) (q : Classes.Qualified) : Type 1 :=
  (δ : TyEnv q.plain.arity) → @Env _ _ D δ (q.domains Ty.param) → @Val _ D δ q.plain.body → Prop

/-- The Standard source judgment at the lexical reduct. The cast
only changes the spelling of the checked class profile. -/
def Source.denotes (s : Source d k q) (r : s.RHS) : Judgment d.types q :=
  letI := d.types
  let M := d.world.runtimeAt d.development.files.extension.types_eq
  cast (congrArg (Judgment d.types) s.profile) (r.denotes (M.reduct s.origin.site.through.hom))

/-- Evaluate the original source reading in its own runtime. Reindex
only the types and profile to those used by the public caller. -/
def Source.eval (s : Source d k q) (δ : TyEnv q.lower.arity) : @Val _ d.types δ q.lower.body :=
  letI := d.types
  let code : Body s.origin.site.before.frag q.lower :=
    cast (congrArg (fun q : Classes.Qualified => Body s.origin.site.before.frag q.lower) s.profile) s.original.body.term
  code.value (s.origin.site.before.runtimeAt s.origin.site.types) δ

private theorem rebase {w v : World} {D : TypeModel} {u : Scheme} {b : Body w.frag u}
    {c : v.frag.Const u} (hd : w.types = D) (he : v.types = w.types)
    (eq : v.runtimeAt he _ c = @Term.value _ w.types _ _ w.runtime b) :
    v.runtimeAt (he.trans hd) _ c = @Term.value _ D _ _ (w.runtimeAt hd) b := by
  cases hd
  exact eq

/-- Transfer any law of a public export back to the original source
reading, including the dictionary prefix. No coherence assumption. -/
theorem Source.eval_eq (s : Source d k q) (v : Shallow.Value d.development k q.lower) (key : v.key = k) :
    s.eval = v.apply := by
  rcases s with ⟨a, rfl, o⟩
  have eq := Option.some.inj (a.lookup.symm.trans (key ▸ v.found))
  exact (rebase a.site.types _ o.value).symm.trans (congrArg _ (eq_of_heq (Sigma.mk.inj eq).2))

/-- The bounded recursion has an installation, not an ordinary saved RHS. -/
structure Fix (d : Spine t ss) where
  origin : Origin d (utils "fix")
  profile : origin.q = fixQ
  targets : Surface.Targets
  binding : Recursion.Source.Binding
  decl : origin.site.decl.val = .value (.recursive targets [binding])
  owner : origin.site.scope.key (Recursion.Source.name binding) = utils "fix"
  name : Recursion.Source.name binding = "fix"
  primitive : (origin.site.after.bodyAt (utils "fix")).isNone

def fix? (d : Spine t ss) : Option (Fix d) := do
  let a ← Scheduled.origin? d (utils "fix")
  match eq : a.site.decl.val with
  | .value (.recursive ts [b]) =>
    if ok : a.q = fixQ ∧ a.site.scope.key (Recursion.Source.name b) = utils "fix" ∧
        Recursion.Source.name b = "fix" ∧ (a.site.after.bodyAt (utils "fix")).isNone then
      return ⟨a, ok.1, ts, b, eq, ok.2.1, ok.2.2.1, ok.2.2.2⟩
    else none
  | _ => none

theorem Fix.realized (s : Fix d)
    (only : Recursion.Source.Governed d.policy (.value (.recursive s.targets [s.binding]))) :
    Recursion.Iteration.RealizedAt s.origin.site.before s.origin.site.scope [s.binding] s.origin.site.suffix.reductFrame := by
  simpa only [Origin.Equations, Option.isNone_iff_eq_none.mp s.primitive, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte] using s.origin.recursive s.decl s.owner only

theorem Fix.symbol (s : Fix d) (z : Recursion.Iteration.Installed d.world (utils "fix") .bool xsTy) :
    HEq s.origin.final z.sym :=
  (Sigma.mk.inj (Option.some.inj (s.origin.lookup.symm.trans z.found))).2

/-- The original recursion, before later imports, at the public profile. -/
def Fix.eval (s : Fix d) (δ : TyEnv 1) : @Val _ d.types δ fixQ.lower.body :=
  let sym := cast (congrArg (fun q : Classes.Qualified => s.origin.site.after.frag.Const q.lower) s.profile)
    s.origin.symbol
  s.origin.site.after.runtimeAt (s.origin.site.install.extension.types_eq.trans s.origin.site.types) _ sym δ

private theorem at_cut {w v : World} (e : Extension w v) {D : TypeModel} (hd : w.types = D)
    {u s : Scheme} (eq : u = s) (x : w.frag.Const u) (y : v.frag.Const s) (same : HEq (e.hom u x) y) :
    w.runtimeAt hd _ (cast (congrArg w.frag.Const eq) x) = v.runtimeAt (e.types_eq.trans hd) _ y := by
  cases hd; cases eq; cases eq_of_heq same
  exact (congrFun (congrFun e.runtime_reduct _) x).symm

theorem Fix.eval_eq (s : Fix d) (z : Recursion.Iteration.Installed d.world (utils "fix") .bool xsTy) :
    s.eval = d.world.runtimeAt d.development.files.extension.types_eq fixQ.lower z.sym :=
  at_cut s.origin.site.suffix (s.origin.site.install.extension.types_eq.trans s.origin.site.types)
    (congrArg Classes.Qualified.lower s.profile) s.origin.symbol z.sym (s.symbol z)

open Library.Lists in
/-- In the two supplemented Utils links the only replacement recursion
is for a different name. Partial matching changes expression rules. -/
theorem governs {r : Rules} (p : Standard.Prepared t) (eq : t = r.target) {ts b}
    (name : Recursion.Source.name b = "fix")
    (base : Recursion.Source.Governed r (.value (.recursive ts [b]))) :
    Recursion.Source.Governed ((Unfoldr.rules t).union (Pattern.Partial.rules p.patterns r) eq)
      (.value (.recursive ts [b])) :=
  Scheduled.governs_unfoldr (by rw [name]; decide) base eq

variable {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
  {h : Hooks (some r) p.types} {b : SourceDevelopmentWith r p.types ss}

open Library.Collections.Sets.Iteration in
theorem Fix.bounded (s : Fix (.ofCombined p inc h b))
    (v : Dependencies p inc b.development) (lib : Client.Schemas.Imports p b.development) (δ : TyEnv 1)
    (sd : Bool) (n : Nat) (f : @Val _ p.types δ xsTy → @Val _ p.types δ xsTy) (u : @Val _ p.types δ xsTy) :
    p.carriers.elts δ elt (s.eval δ sd n f u) = bounded (decoded p.carriers δ f) n (p.carriers.elts δ elt u) := by
  erw [s.eval_eq v.fix]
  exact v.fix_eq lib δ sd n f u

/-- The law holds at the declaration, before later instances or
imports, with both incoming dictionaries still unconstrained. -/
theorem Source.mem (s : Source (.ofCombined p inc h b) (utils "down_closure") downQ)
    (c : Verified p inc b.development) (lib : Client.Schemas.Imports p b.development)
    (δ : TyEnv 1) (e : @Val _ p.types δ (cmpTy elt)) (sd : Bool) (rel : @Val _ p.types δ (rel elt))
    (x y : (δ 0).carrier) (fin : (endpoints (edges p.carriers δ rel)).Finite) :
    y ∈ p.carriers.elts δ elt (s.eval δ e sd rel x) ↔ reaches (edges p.carriers δ rel) y x := by
  erw [s.eval_eq c.code.ref c.code.canonical]
  exact c.mem lib δ e sd rel x y fin

open Pattern.Partial.Linked in
/-- The guarded logical image at the source installation. Its membership
law follows from `Image.mem`, including for infinite input. -/
theorem Source.image_eq (s : Source (.ofCombined p inc h b) Image.key Guarded.profile)
    (c : Guarded.Verified p inc b.development) (δ : TyEnv 2) :
    HEq (s.eval δ) (fun _ : Bool => @Term.value _ b.development.world.types _ _ b.development.world.runtime
      (Image.body c.inputs.val) δ) :=
  (congrFun (s.eval_eq c.code.ref c.code.canonical) δ).heq.trans (c.exported δ)

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down
