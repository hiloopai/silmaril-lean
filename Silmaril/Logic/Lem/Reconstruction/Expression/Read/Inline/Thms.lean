module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline.Defs
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Read.Inline.Meaning

/-! # Inline interpretation at the designated runtime and in admitted models -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline
open Core Elaboration

variable {w : World} {target : Surface.Target} {ns : Namespace} {ps : List String} {r : Rules}

theorem licensed (inc : (Directives.Linker.rules target).Included r) (hr : w.rules = some r) :
    Licensed w ns (X := Form w target ns ps) code ready :=
  Proofs.licensed inc hr

theorem realizes (M : Interpretation w.frag)
    (eqs : ∀ e ∈ equations w target ns, ToHOL.family.holds M e) (δ : TyEnv ps.length) :
    letI := M.types
    Realizes (X := Form w target ns ps) M.terms δ code ready (meaning M.terms δ) :=
  Proofs.realizes M eqs δ

/-- Exact for the whole profile, including unapplied references at
their generic type. A single specialized call can need fewer laws. -/
theorem realizes_iff (M : Interpretation w.frag) :
    (letI := M.types
     ∀ (ps : List String) (δ : TyEnv ps.length),
       Realizes (X := Form w target ns ps) M.terms δ code ready (meaning M.terms δ)) ↔
      ∀ e ∈ equations w target ns, ToHOL.family.holds M e :=
  ⟨Proofs.equations_of_realizes M, fun h _ δ => realizes M h δ⟩

theorem admitted (C : Development.Contract w.frag) (covered : equations w target ns ⊆ C.laws)
    (M : Interpretation w.frag) (h : M ∈ C.admitted) (δ : TyEnv ps.length) :
    letI := M.types
    Realizes (X := Form w target ns ps) M.terms δ code ready (meaning M.terms δ) :=
  realizes M (fun e he => h.2 e (covered he)) δ

/-- A preferred expansion always implements its registered symbol in
the designated runtime, including after a verified replacement. -/
theorem runtime_equations (e : ToHOL.family.Assertion w.frag) (h : e ∈ equations w target ns) :
    ToHOL.family.holds ⟨w.types, w.runtime⟩ e := by
  obtain ⟨_, _, _, _, b, _, rfl⟩ := h
  exact (Development.body_equation_iff ⟨w.types, w.runtime⟩ b.sym b.term).mpr b.agrees

theorem realizesAt {D : TypeModel} (hd : w.types = D) (δ : TyEnv ps.length) :
    Realizes (X := Form w target ns ps) (w.runtimeAt hd) δ code ready (meaning (w.runtimeAt hd) δ) := by
  cases hd
  exact realizes ⟨w.types, w.runtime⟩ runtime_equations δ

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline
