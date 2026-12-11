module

public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Pattern.Linker.Constraints.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Origin

/-! # Recover pattern semantics from the common linker's judgments -/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration

variable {r : Rules} {P : Profile} {target : Surface.Target} {D : TypeModel} {v : World}
  {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {e : Surface.ExprNode} {a : Ty ps.length} {code : Linked v.frag ps.length ls.length}

/-- The base pattern resolver checks the original annotation under the same
namespace and rigid parameters as the expression checker. -/
theorem Imports.annotation_fits {f : Frame} (lib : Imports f) (obs : @Observations f.types)
    {t : Surface.Ty} (h : letI := f.types; letI := obs; (lib.resolver ns ps obs).annotationAt? t a = some a) :
    Annotation.Fits ns ps t a := Proofs.annotation_fits lib obs h

/-- Every derivation in a policy governed at this node has a first-match origin. -/
theorem origin_in (h : Lowers v ns ps ls Γ e a code) (hr : v.rules = some r) (only : GovernedExpr P r e)
    (he : needsStep e) : Origin P v ns ps ls Γ e a code :=
  Proofs.origin_in h hr only he

/-- Follow ordinary lambda binders and wrappers to the pattern step. This
also covers comparators which take several simple arguments before a tuple. -/
theorem enclosed_origin {u : Term v.frag Γ a} (h : Lowers v ns ps ls Γ e a u.erase)
    (hr : v.rules = some r) (only : ∀ {node}, Encloses node → GovernedExpr P r node)
    (he : Encloses e) : EnclosedOrigin P v ns ps ls e u :=
  Proofs.enclosed_origin h hr only he

/-- An ordinary named definition has a closed expansion in the final
runtime. It agrees with the looked-up symbol at every assignment, with
the source signature when supplied, and has a first-match origin. -/
theorem definition_origin {k spec rhs} (h : Defines v k ns spec rhs) (hr : v.rules = some r)
    (only : ∀ {node}, Encloses node → GovernedExpr P r node) (he : Encloses rhs.val) :
    ∃ (sig : Signature) (b : SavedBody v.runtime v.lookup k),
      (∀ s ∈ spec, s = sig) ∧ b.scheme = sig.scheme ∧ EnclosedOrigin P v ns sig.params [] rhs.val b.term :=
  Proofs.definition_origin h hr only he

/-- Recover a class or other declaration premise in a later world.
The original local telescope, including dictionary arguments, is unchanged. -/
theorem premise_origin {w : World} (ext : Extension w v) {c : DeclPremise w.frag}
    (h : c.Lowered (w := w)) (hr : v.rules = some r) (only : GovernedExpr P r c.child.node)
    (he : needsStep c.child.node) :
    Origin P v c.scope c.params c.child.locals c.child.ctx c.child.node c.child.type
      (c.child.term.map ext.hom).erase := by
  rw [Term.erase_map]
  exact origin_in (Lowers.map ext h) hr only he

theorem origin (h : Lowers v ns ps ls Γ e a code) (hr : v.rules = some (rulesWith P target D))
    (he : needsStep e) : Origin P v ns ps ls Γ e a code :=
  origin_in h hr .self he

/-- Every typed term with this origin has the first-match value in the
original pattern scope at every type assignment and local environment. -/
theorem Origin.denotes {u : Term v.frag Γ a} (h : Origin P v ns ps ls Γ e a u.erase) :
    ∃ (w : World) (f : Extension w v) (lib : Imports w.frame) (ev : P.Evidence w.frame)
      (l : Locals ps.length) (s : SameScope l ls Γ) (t : Term w.frag l.ctx a)
      (cs : List (Premise w.frag ps)),
      Denotes (P.resolver ev lib ns ps) l e t cs ∧
      (∀ c ∈ cs, Lowers v ns ps c.locals c.ctx c.node c.type (c.term.map f.hom).erase) ∧
      (letI := w.types
       ∀ δ ρ, u.eval (v.runtimeAt f.types_eq) δ ρ = t.eval w.runtime δ (s.env δ ρ)) := by
  obtain ⟨w, f, t, cs, eq, ⟨lib, ev, l, s, spec⟩, children⟩ := h
  rw [Term.erase_injective eq]
  exact ⟨w, f, lib, ev, l, s, _, cs, spec, children, fun δ ρ => s.eval_mapped f δ t ρ⟩

/-- Source tuple agreement is recoverable even from the erased case code. -/
theorem Origin.case_arities {src} {rows : Expression.Rows}
    (h : Origin P v ns ps ls Γ (.cases src rows) a code) : TupleArity.Consistent rows.arities := by
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, spec⟩, _⟩ := h
  exact spec.case_arities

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
    {c : Premise w.frag ps} (h : declaration P w.frame s d p v.frame c) (f : Extension v z) :
    declaration P w.frame s d p z.frame c :=
  Proofs.declaration_after h f

/-- Simultaneous bindings in the final world of a composed file development. -/
theorem source_bindings_in {inputs : List Surface.File} (b : DevelopmentWith r D inputs)
    {k : Key} {ts : Surface.Targets} {binding : Surface.Binding Surface.Expr}
    (occ : InSources inputs k (.value (.plain ts binding))) (on : selected r.target ts = true)
    (pattern : bindingRhs binding = none) (only : Governed P r (.value (.plain ts binding))) :
    SourceBindings P b.world k (.value (.plain ts binding)) :=
  Proofs.source_bindings_in b occ on pattern only

/-- Under the pattern policy, every active plain binding without an
ordinary named RHS has the simultaneous interpretation. -/
theorem source_bindings {inputs : List Surface.File} (b : DevelopmentWith (rulesWith P target D) D inputs)
    {k : Key} {ts : Surface.Targets} {binding : Surface.Binding Surface.Expr}
    (occ : InSources inputs k (.value (.plain ts binding))) (on : selected target ts = true)
    (pattern : bindingRhs binding = none) :
    SourceBindings P b.world k (.value (.plain ts binding)) :=
  source_bindings_in b occ on pattern .self

end Silmaril.Logic.Lem.Pattern.Linker
