module

public import Silmaril.Logic.Lem.Directives.Linker.Sized.Semantics
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Equations
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Sized

/-! # Semantic equations for a selected size-polymorphic representation -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Sized
open Numeric Numeric.Source
open Meaning.Varying (Incoming atModel pull data payloads equation compiled_iff)
open Elaboration (Frame Scope World Extension Job CheckedInstallation)
open Silmaril.Inst (Institution Comorphism)
variable {t dst : Surface.Target} {T : Core.TypeModel} {w v : Frame} {s : Scope}
  {path : Surface.Path} {xs : List Surface.Name} {e : Surface.Expr} {x : String}

/-- Recover both the installed symbol and its original operand, before
any later shadowing. The signature and operand use their own scopes. -/
theorem linked {ss l} (b : Standard.Linked t ss)
    (job : Job.install s ⟨l, .directive (.termRep dst .function path xs (.replacement e))⟩
      {families := [x]} ∈ b.development.files.jobs) :
    ∃ (w : World) (i : CheckedInstallation w s ⟨l, .directive (.termRep dst .function path xs (.replacement e))⟩
        {families := [x]}) (_ : Extension i.world b.development.world),
      Nonempty (Definition t dst b.prepared.types w.frame i.world.frame s path xs e x) :=
  Proofs.linked b job

namespace Definition

/-- Preserve the same checked RHS and all its equations through a suffix.
Expose the unchanged fields so the original forest still has the required type. -/
@[expose]
def later {u z : World} (a : Definition t dst T w u.frame s path xs e x) (f : Extension u z) :
    Definition t dst T w z.frame s path xs e x :=
  ⟨a.sig, a.source, a.fresh, a.body, a.before, f.types_eq.trans a.after,
    f.includes a.after a.realizes, f.family a.found⟩

variable (a : Definition t dst T w v s path xs e x)

theorem agrees (M : Incoming w) (nums : ∀ ν ok, payloads w M ν ok a.body.term) :
    a.value a.trees M = a.sig.scheme.denote (atModel a.before M) a.body.term :=
  Proofs.agrees a M nums

/-- Equality of the whole family, including unused sizes and arbitrary
type assignments. There is no user-supplied equation in the runtime. -/
theorem computes : a.Computes a.trees w.runtime v.runtime :=
  letI := Vector.types T
  a.realizes.denote.trans (a.agrees w.runtime (fun ν ok => Meaning.Varying.runtime_payloads ν ok _)).symm

universe u z
variable {B : Institution.{u,z,0,0,1}} {c : Comorphism Core.institution B} {G : Core.Fragment}

/-- Use any of the internal HOL, HOL4 or Isabelle equation compilers.
The additional family equations characterize the *same* operand trees
in the reduct of one target model. -/
theorem equations_iff (E : Development.Target.EquationCompiler c)
    (V : Core.Hom Vector.fragment w.frag) (before : Core.Hom w.frag G) (after : Core.Hom v.frag G)
    (N : B.Mod (c.sig G)) (M : @Core.Model (Vector.types T) G)
    (reduct : c.mod G N = ⟨_, M⟩)
    (ops : data w (pull a.before before M))
    (vec : @Core.Model.reduct (Vector.types T) _ _ (V.comp before) M = Vector.model T)
    (nums : ∀ ν ok, payloads w (pull a.before before M) ν ok a.body.term) :
    (∀ ν ok, (B.I.obj (c.sig G)).Sat N (equation (w := w) E a.output a.body.term V before after ν ok)) ↔
      a.Computes a.trees (pull a.before before M) (pull a.after after M) := by
  rw [Computes, a.agrees _ nums]
  exact compiled_iff E a.output a.body.term a.before V before after N M reduct ops vec

end Definition
end Silmaril.Logic.Lem.Directives.Linker.Sized
