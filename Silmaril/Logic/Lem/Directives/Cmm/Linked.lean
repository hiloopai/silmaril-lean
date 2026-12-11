module

public import Silmaril.Logic.Lem.Directives.Cmm.Adapter
public import Silmaril.Logic.Lem.Directives.Cmm.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Targets
public import Silmaril.Logic.Lem.Shallow.Defs

/-! # Recovering Cmm equations in a completed link

Check the actual job and the canonical public value. Reconstruct the
formula using the final primitive inclusions, so other components need
no exclusion hypotheses and later imports can be present.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Cmm
open Core Elaboration
variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File} {o : Op}

structure Equation (b : Build t reg w fs) (path : Key) (o : Op) (rhs : Body b.world.frag o.scheme) where
  value : Shallow.Value b path o.scheme
  canonical : value.key = path
  eqn : @Term.value _ b.world.types _ _ b.world.runtime rhs = b.world.runtime _ value.symbol

def equation? (b : Build t reg w fs) (path : Key) (o : Op) (rhs : Body b.world.frag o.scheme) :
    Option (Equation b path o rhs) := do
  let value ← Shallow.value? b path o.scheme
  if primary : value.key = path then
    let original ← b.world.bodyAt value.key
    let proof ← Library.Lists.Inline.Check.matchBody b.world.symbolEq value.found rhs original
    return ⟨value, primary, proof.down⟩
  else none

namespace Equation
variable {b : Build t reg w fs} {path : Key} {rhs : Body b.world.frag o.scheme}
    (h : Equation b path o rhs)

def apply := b.world.runtime _ h.value.symbol

/-- Every use of this identity, also under local binders. -/
theorem same {n d : Nat} (Γ : Ctx n d) (args : Fin 1 → Ty n) :
    let ref : Ref b.world.frag n := ⟨o.scheme, h.value.symbol, args⟩
    Linker.Same b.world.frame (Linker.insertBody (Γ := Γ) ref rhs) (.global ref) :=
  Linker.eval_insertBody (Γ := Γ) b.world.runtime ⟨o.scheme, h.value.symbol, args⟩ rhs h.eqn

end Equation

structure HOLSite (b : Build t reg w fs) (o : Op) where
  scope : Scope
  decl : Surface.Decl
  site : Site scope o decl.val
  installed : Job.install scope decl o.publication ∈ b.files.jobs
  inputs : Inputs b.world.frame
  equation : Equation b o.key o (inputs.term o)

theorem Site.owner {s d} (h : Site s o d) : s.path = ["Cmm"] := by cases h; assumption

theorem Site.selected_iff {s d} (h : Site s o d) : active t d ↔ t = .hol := by
  cases h
  simp [active, directiveTargets, selected]
  cases t <;> constructor <;> intro e <;> cases e <;> rfl

theorem HOLSite.origin {b : Build t reg w fs} (h : HOLSite b o) :
    InSources fs ["Cmm"] h.decl.val ∧ active t h.decl.val := by
  have src := b.install_origin h.installed
  exact ⟨h.site.owner ▸ src.1, src.2.1⟩

theorem HOLSite.target {b : Build t reg w fs} (h : HOLSite b o) : t = .hol :=
  h.site.selected_iff.mp h.origin.2

theorem HOLSite.law {b : Build t reg w fs} (h : HOLSite b o) (δ : TyEnv 1) :
    Law h.inputs.sets.realizes δ o (h.equation.apply δ) := by
  unfold Equation.apply
  rw [← h.equation.eqn]
  exact body_law _ _ _ δ o

def checkHOL? (p : Standard.Prepared .hol) {r} (std : Component p.rules r p.types)
    (b : DevelopmentWith r p.types fs) (o : Op) : Option (HOLSite b o) := do
  let i ← inputs? p std b.world b.files.extension.rules_eq b.files.extension.types_eq
  let eq ← equation? b o.key o (i.term o)
  b.files.jobs.attach.findSome? fun
    | ⟨.install scope decl pub, job⟩ => do
      guard (scope.path == ["Cmm"])
      let s ← site? scope o decl.val
      if h : pub = o.publication then return ⟨scope, decl, s.down, h ▸ job, i, eq⟩ else none
    | _ => none

/-- The selected ordinary binding of this name occurs in the original
Cmm file and is excluded on HOL4. Its meaning is checked separately. -/
def Ordinary (fs : List Surface.File) (o : Op) : Prop :=
  ∃ f ∈ fs, moduleName f = some "Cmm" ∧ ∃ span ts b x e,
    ⟨span, .value (.plain ts b)⟩ ∈ f.decls ∧ selected .isabelle ts ∧ selected .hol ts = false ∧
      bindingRhs b = some (x, e) ∧ x.val = o.name

def ordinary? (fs : List Surface.File) (o : Op) : Option (PLift (Ordinary fs o)) :=
  fs.attach.findSome? fun f =>
    if owner : moduleName f.val = some "Cmm" then
      f.val.decls.attach.findSome? fun
        | ⟨⟨l, .value (.plain ts b)⟩, src⟩ => do
          let ⟨(x,e), rhs⟩ ← (bindingRhs b).attach
          if h : selected .isabelle ts ∧ selected .hol ts = false ∧ x.val = o.name then
            return ⟨f, f.property, owner, l, ts, b, x, e, src, h.1, h.2.1, rhs, h.2.2⟩
          else none
        | _ => none
    else none

structure IsabelleSite (b : Build .isabelle reg w fs) (o : Op) where
  source : Ordinary fs o
  equation : Equation b o.key o (fallback _ o)

def checkIsabelle? (b : Build .isabelle reg w fs) (o : Op) : Option (IsabelleSite b o) := do
  let src ← ordinary? fs o
  return ⟨src.down, ← equation? b o.key o (fallback _ o)⟩

end Silmaril.Logic.Lem.Directives.Cmm
