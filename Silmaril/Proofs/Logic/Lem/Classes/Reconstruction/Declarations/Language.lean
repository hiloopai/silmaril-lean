module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Language
public import Silmaril.Logic.Lem.Development.Source.Defs

public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Proofs
open Core Lem.Reconstruction.Expression
open Elaboration (World Namespace Rules Component)

variable {w : World} {ctx : Adapter.Context} {ns : Namespace} {ps : List String}

theorem licensed {t D r} (inc : Component (Adapter.rules t) r D) (on : w.rules = some r)
    (hs : ctx = (Adapter.inventory (inc.readNotes on) ns).context) (L : Language w) :
    Licensed w ns (X := L.forms ctx ns ps) L.emit L.valid := by
  have cls : Licensed w ns (X := Language.calls.forms ctx ns ps) Language.calls.emit Language.calls.valid :=
    Licensed.sum (Reconstruction.licensed (ps := ps) inc on hs) (Indexed.licensed inc on hs)
  cases L with
  | calls => exact @cls
  | combined p i hr hd _ =>
    intro q n qs tag cs
    exact Read.Combined.Under.licensed p i ⟨w, hr, hd⟩ ns tag cs
  | expanded hr hi go =>
    intro q n qs tag cs
    exact Licensed.sum cls (Read.Inline.licensed hi hr) tag cs
  | scalar lib included =>
    have same : t = r.target := inc.rules.1
    subst t
    intro q n qs tag cs
    exact Licensed.sum cls (Read.Literals.licensed (lib := lib) on (included on) inc hs) tag cs

theorem realizes (L : Language w) (M : Interpretation w.frag) (h : L.Basis ns M)
    (hd : @Model.reduct M.types _ _ w.data M.terms = @Data.model M.types) (δ : TyEnv ps.length) :
    letI := M.types
    Realizes (X := L.forms ctx ns ps) M.terms δ L.emit L.valid (L.interpret M h δ) := by
  rcases M with ⟨T, M⟩
  have cls : Realizes (X := Language.calls.forms ctx ns ps) M δ Language.calls.emit Language.calls.valid
      (Language.calls.interpret ⟨T, M⟩ trivial δ) :=
    Realizes.sum (Reconstruction.realizes (ctx := ctx) (ns := ns) M δ hd)
      (Indexed.realizes (ctx := ctx) (ns := ns) M δ hd)
  cases L with
  | calls => exact @cls
  | combined =>
    intro q n qs tag cs
    exact h.choose_spec ps δ tag cs
  | expanded hr hi go =>
    intro q n qs tag cs
    exact Realizes.sum cls (Read.Inline.realizes ⟨T, M⟩ h δ) tag cs
  | @scalar base _ lib included =>
    have eq : T = Library.Scalar.types base := congrArg Interpretation.types h
    subst T
    let _ := Library.Scalar.types base
    have e : M.reduct (Read.Literals.embed lib) = Library.Scalar.model base :=
      eq_of_heq (Interpretation.mk.inj h).2
    intro q n qs tag cs
    exact Realizes.sum cls (Read.Literals.realizes_model (ctx := ctx) (ns := ns) δ e hd) tag cs

private theorem transport {T : TypeModel} (h : w.types = T) :
    Development.runtime w = ⟨T, w.runtimeAt h⟩ := by cases h; rfl

theorem runtime (L : Language w) : L.Basis ns (Development.runtime w) := by
  cases L with
  | calls => trivial
  | expanded => exact Read.Inline.runtime_equations
  | combined p inc hr hd _ =>
    exact ⟨hd.symm, fun ps δ => Read.Mixed.realizes_onTypes hd rfl
      (Read.Combined.Under.realizes p inc ⟨w, hr, hd⟩ ns δ)⟩
  | @scalar base hd lib _ =>
    let _ := Library.Scalar.types base
    rw [transport hd]
    exact congrArg (Interpretation.mk (Library.Scalar.types base)) lib.scalar.agrees

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Proofs
