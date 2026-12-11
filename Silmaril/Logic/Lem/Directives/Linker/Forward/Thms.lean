module

public import Silmaril.Logic.Lem.Directives.Linker.Forward.Check
public import Silmaril.Logic.Lem.Directives.Linker.Thms
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Classes.Passing.Thms
public import Silmaril.Logic.Lem.Indreln.Binders.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms

/-! # The equation supplied by a pure representation of a val -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Forward
open Core Elaboration
open Classes (Qualified)
open CrossTarget (Spine)
open CrossTarget.Scheduled (Site sites)
open Indreln.Binders

/-- No dictionary values are visible to the written expression. Its
own independently selected instance calls remain in the term. -/
theorem abstractBody_value {T : TypeModel} {F : Fragment} (q : Qualified) (b : Body F q.plain)
    (M : @Model T F) (δ : TyEnv q.plain.arity) (ds : Env δ (q.domains Ty.param)) :
    Curried.uncurry δ (q.domains Ty.param) q.plain.body ((abstractBody q b).value M δ) ds = b.value M δ := by
  erw [Term.value, abstractBody, Classes.eval_abstractArgs, eval_rename, pull_outer]
  rfl

variable {w u v : World} {k : Key} {f : Extension w u} {sig : Signature}

theorem Added.denotes {b : Body w.frag sig.scheme} (h : Added w k sig.scheme b f) :
    Denotes w.frame u.frame k sig b := by
  cases h
  exact fresh_denotes k sig b

theorem Added.bijective {q b} (h : Added w k q b f) (P : Development.InstallPolicy) (C : Development.Contract w.frag) :
    Function.Bijective (Development.inclusion P f C).reduct :=
  Development.no_install_bijective P f C (by cases h; rfl)

/-- Every admitted interpretation after this definition and any
continuation satisfies its equation over the preceding reduct. -/
theorem Added.models {q b} (h : Added w k q b f) (g : Extension u v)
    (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (N : (Development.Signature.mk v (Development.follow P (f.comp g) C)).Model) :
    letI := N.val.types
    ∃ c : v.frag.Const q, v.lookup k = some ⟨q, c⟩ ∧ N.val.terms q c = b.value (N.val.terms.reduct (f.comp g).hom) := by
  cases h with
  | mk fresh n =>
    obtain ⟨lookup, eq⟩ := Development.after_definition P C b ((Extension.note (w.extend k q b) n).comp g) N
    exact ⟨_, lookup, eq⟩

variable {t : Surface.Target} {ss : Sources} {d : Spine t ss}

theorem source (i : Index d) : InSources d.source.inputs (site d i).scope.path (site d i).decl.val :=
  (d.development.install_origin (Site.job_mem (List.get_mem _ i))).1

namespace Equation

variable (a : Equation d k)

abbrev atSite := site d a.index
abbrev qualified := a.origin.spec.qualified

def lowered : Signature := ⟨a.origin.spec.sig.params, a.qualified.lower.body⟩

theorem sources :
    InSources d.source.inputs (site d a.origin.index).scope.path (.spec a.origin.name a.origin.ascii a.origin.ty) ∧
    InSources d.source.inputs a.atSite.scope.path
      (.directive (.termRep a.source.dst .function a.source.path a.source.xs (.replacement a.source.rhs))) :=
  ⟨a.origin.original ▸ Forward.source a.origin.index, a.source.original ▸ Forward.source a.index⟩

/-- The source proof moves with the final symbols, using the original
lexical scope. The telescope of term locals is empty. -/
theorem lowers :
    Lowers d.world a.atSite.scope.visible a.origin.spec.sig.params [] Fin.elim0
      a.source.closed.val a.origin.spec.sig.result (a.body.term.map a.atSite.through.hom).erase := by
  rw [Term.erase_map]
  exact a.body.lowers.map a.atSite.through

/-- Together with `Denotes.instances`, this justifies every type
specialization of the installed symbol in the designated runtime. -/
theorem runtime :
    Denotes d.world.frame d.world.frame k a.lowered ((abstractBody a.qualified a.body.term).map a.atSite.through.hom) :=
  (Added.denotes (sig := a.lowered) a.added).map a.atSite.install.extension a.atSite.suffix

/-- No model of the RHS is assumed. Follow the actual definition and
suffix under any import contract and primitive installation policy. -/
theorem models (P : Development.InstallPolicy) (C : Development.Contract a.atSite.before.frag)
    (N : (Development.Signature.mk d.world (Development.follow P a.atSite.through C)).Model) :
    letI := N.val.types
    let q := a.qualified
    ∃ c : d.world.frag.Const q.lower, d.world.lookup k = some ⟨q.lower, c⟩ ∧
      ∀ δ ds, Curried.uncurry δ (q.domains Ty.param) q.plain.body (N.val.terms _ c δ) ds =
        a.body.term.value (N.val.terms.reduct a.atSite.through.hom) δ := by
  obtain ⟨c, found, eq⟩ := a.added.models a.atSite.suffix P C N
  exact ⟨c, found, fun δ ds => by rw [eq]; exact abstractBody_value _ _ _ δ ds⟩

open Reconstruction.Expression in
/-- The intrinsic tree of the original curried RHS may use any mixture
of source forms. Interpret those forms in the reduct at the RHS site. -/
theorem eval (P : Development.InstallPolicy) (C : Development.Contract a.atSite.before.frag)
    (N : (Development.Signature.mk d.world (Development.follow P a.atSite.through C)).Model)
    {X : Forms a.origin.spec.sig.params} {code ok}
    (u : Read.Result (X := X) a.atSite.before a.atSite.scope.visible code ok [] Fin.elim0
      a.source.closed.val a.body.term) :
    letI := N.val.types
    let M := N.val.terms.reduct a.atSite.through.hom
    let q := a.qualified
    ∃ c : d.world.frag.Const q.lower, d.world.lookup k = some ⟨q.lower, c⟩ ∧
      ∀ δ ds μ, M.reduct a.atSite.before.data = Data.model → M.reduct a.atSite.before.lists = Lists.model →
        Realizes M δ code ok μ → Curried.uncurry δ (q.domains Ty.param) q.plain.body (N.val.terms _ c δ) ds =
          u.tree.denote M δ μ (fun i => i.elim0) := by
  obtain ⟨c, found, eq⟩ := a.models P C N
  exact ⟨c, found, fun δ ds μ data lists laws =>
    (eq δ ds).trans (congrFun (u.eval data lists laws) _)⟩

end Equation
end Silmaril.Logic.Lem.Directives.Linker.Forward
