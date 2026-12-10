module

public import Silmaril.Logic.Lem.Pattern.Linker.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Origin

/-! # Recover pattern semantics from the common linker's judgments -/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration

variable {P : Profile} {target : Surface.Target} {D : TypeModel} {v : World}
  {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {e : Surface.ExprNode} {a : Ty ps.length} {code : Linked v.frag ps.length ls.length}

theorem origin (h : Lowers v ns ps ls Γ e a code) (hr : v.rules = some (rulesWith P target D))
    (he : needsStep e) : Origin P v ns ps ls Γ e a code :=
  Proofs.origin h hr he

open Core.ToHOL in
/-- For both kinds of expression step, the value in the original pattern
telescope also determines the induced HOL evaluation in the final world. -/
theorem SameScope.hol_iff {l : Locals ps.length} (s : SameScope l ls Γ)
    {w : World} (f : Extension w v) (t : Term w.frag Γ a) (δ : TyEnv ps.length)
    (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    ∀ free z, @HOL.Eval _ _ (families v.frag δ) (primitives (v.runtimeAt f.types_eq) δ) _
      (ctx v.frag Γ) free (Core.ToHOL.env v.frag δ ρ) (term (t.map f.hom).erase) (ty v.frag a) z ↔
        z = encode v.frag δ a ((s.inward t).eval w.runtime δ (s.env δ ρ)) := by
  let _ := w.types
  intro free z
  rw [eval_iff, s.eval_mapped f]

/-- Useful also when a larger policy admits steps of other adapters. -/
theorem declaration_after {w z : World} {s : Scope} {d : Surface.Decl} {p : Publication}
    {c : Premise w.frag []} (h : declaration P w.frame s d p v.frame c) (f : Extension v z) :
    declaration P w.frame s d p z.frame c :=
  Proofs.declaration_after h f

/-- Under the pattern policy, every active plain binding without an
ordinary named RHS has the simultaneous interpretation. -/
theorem source_bindings {inputs : List Surface.File} (b : DevelopmentWith (rulesWith P target D) D inputs)
    {k : Key} {ts : Surface.Targets} {binding : Surface.Binding Surface.Expr}
    (occ : InSources inputs k (.value (.plain ts binding))) (on : selected target ts = true)
    (pattern : bindingRhs binding = none) :
    SourceBindings P b.world k (.value (.plain ts binding)) :=
  Proofs.source_bindings b occ on pattern

end Silmaril.Logic.Lem.Pattern.Linker
