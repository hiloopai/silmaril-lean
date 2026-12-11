module

public import Silmaril.Logic.Lem.Directives.Family.Model
public import Silmaril.Logic.Lem.Directives.Family.Sites
public import Silmaril.Logic.Lem.Directives.Family.Equations.Defs
public import Silmaril.Logic.Lem.Development.Targets.Equations.Defs
public import Silmaril.Logic.Lem.Reconstruction.Whole.Matching

/-! # Typed and realized pattern directives in whole Lem sources -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family
open Core
open Elaboration (World Extension Scope Publication)
variable {w v : World} {t : Surface.Target} {s : Scope} {d : Surface.Decl} {pub : Publication}
    {e : Extension w v}

/-- The opt-in family adapter emits exactly this publication and step.
A successful check is required even though the directive has no written expressions. -/
def contract (t : Surface.Target) : Reconstruction.Whole.Contract :=
  fun {w v} f s d pub _ => pub = {} ∧
    (⟨v, f⟩ : Σ v, Extension w v) = ⟨w, .id w⟩ ∧
    (check w.lookup s.visible t d.span d.val).toOption.isSome

def certificate (i : Reconstruction.Whole.Installation (contract t) e s d pub) :
    Checked t w.lookup s.visible d.val :=
  (check w.lookup s.visible t d.span d.val).toOption.get i.authorized.2.2

theorem Checked.noOperands (q : Checked t w.lookup s.visible d.val) :
    Reconstruction.Whole.operands d.val = [] := by rw [q.source]; rfl

/-- There are no expression operands to decorate. Use the empty plan
forced by the checked original header. -/
def installation (p : pub = {}) (step : (⟨v, e⟩ : Σ v, Extension w v) = ⟨w, .id w⟩)
    (ok : (check w.lookup s.visible t d.span d.val).toOption.isSome) :
    Reconstruction.Whole.Installation (contract t) e s d pub :=
  let q := (check w.lookup s.visible t d.span d.val).toOption.get ok
  let empty := congrArg List.length q.noOperands
  ⟨fun i => (i.cast empty).elim0, ⟨p, step, ok⟩, fun i => (i.cast empty).elim0⟩

/-- The unrestricted ordinary schema. This includes all ground and
open instances, all pointed assignments, and higher-order results. -/
def Checked.Uniform {F get ns src} (q : Checked (F := F) t get ns src) (M : Interpretation F) : Prop :=
  ∀ {n} (σ : Fin q.params.length → Ty n) δ r, q.Realizes σ M.terms δ r

/-- Read the actual runtime at the declaration. This law alone does
not constrain alternate primitive supplies. -/
def law (t : Surface.Target) : Reconstruction.Whole.Contract.Law (contract t) :=
  fun {w} {_ _ _ _ _} i => (certificate i).Uniform (Development.runtime w)

open Reconstruction.Whole (Profile Alignment)

/-- For a link using only the ordinary expression rules and the metadata adapter. -/
def profile (t : Surface.Target) : Profile := { Profile.ordinary with install := contract t }

def alignment (t : Surface.Target) : Alignment (profile t) :=
  ⟨Alignment.ordinary.code, Alignment.ordinary.ok, law t⟩

universe U V
open Silmaril.Inst (Comorphism)
open Development Development.Target
open CrossTarget.Scheduled (Site)
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}
  {F G : Fragment} {get : Reconstruction.Expression.Lookup F} {ns : Elaboration.Namespace} {src : Surface.DeclNode}
  (q : Checked t get ns src) (f : Hom F G) (E : EquationCompiler c)

abbrev AtSite (t : Surface.Target) {z} (a : Site z) :=
  Reconstruction.Whole.Installation (contract t) a.install.extension a.scope a.decl a.pub

/-- Additional obligations on one target model. When there is no case
function there are no rows to enforce separation. -/
def Checked.Obligations (X : B.Mod (c.sig G)) : Prop :=
  let A := (c.mod G X).reduct f
  letI := A.types
  ∀ {n} (σ : Fin q.params.length → Ty n),
    (q.exhaustive = true → ∀ δ, Function.Surjective (q.make σ A.terms δ)) ∧
    (q.casePath = none → ∀ δ, Function.Injective (q.make σ A.terms δ)) ∧
    ∀ p (has : q.casePath = some p) r,
      (∀ row ∈ q.hits σ has f r E.emit, (B.I.obj _).Sat X row.2) ∧
      ∀ δ, (q.atTypes σ).OnMiss δ (q.make σ A.terms δ) ((q.elim σ has r).value A.terms δ)

end Silmaril.Logic.Lem.Directives.Family
