module

public import Silmaril.Logic.Lem.Pattern.Source.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Installed

/-! # First-hit interpretation of installed pattern steps, including guarded lets -/

public section
namespace Silmaril.Logic.Lem.Pattern.Source
open Core Linker Reconstruction.Expression Elaboration
variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps ls : List String} {Γ : Ctx ps.length ls.length} {l : Locals ps.length} {r : Ty ps.length}
  {R : Resolver M ps.length}

/-- Recover the original syntax rule and strict side condition, also for
noncanonical implementations. The open child interpretations need only
agree with their mapped terms. The parent equation is a conclusion. -/
theorem installed {G} {N : Model G} (f : Includes N M) (s : SameScope l ls Γ)
    {e : Surface.ExprNode} {t : Term F Γ r} {cs : List (Premise F ps)}
    (h : Denotes R l e (s.inward t) cs) :
    ∃ tag : Form R ⟨ls,Γ,e,r⟩ (fun i => site (cs.get i)), strict tag (fun i => (cs.get i).term) ∧
      ∀ δ (children : ∀ i, (site (cs.get i)).Value δ),
        (∀ i, children i = ((cs.get i).term.map f.hom).eval N δ) →
        (t.map f.hom).eval N δ = meaning δ tag children :=
  Proofs.installed f s h

/-- The original patterns and lexical scopes survive every later file.
Use `Linker.origin_in` to recover the required origin from a lowering
when the installed policy is governed at this source node. -/
theorem origin {P : Profile} {v : World} {ns : Namespace} {e : Surface.ExprNode} {t : Term v.frag Γ r}
    (h : Linker.Origin P v ns ps ls Γ e r t.erase) :
    ∃ (w : World) (f : Extension w v) (lib : Imports w.frame) (ev : P.Evidence w.frame)
      (cs : List (Premise w.frag ps))
      (tag : Form (P.resolver ev lib ns ps) ⟨ls,Γ,e,r⟩ (fun i => site (cs.get i))),
      strict tag (fun i => (cs.get i).term) ∧
      (∀ c ∈ cs, (site c).Lowered v ns (c.term.map f.hom)) ∧
      (letI := w.types
       ∀ δ (children : ∀ i, (site (cs.get i)).Value δ),
         (∀ i, children i = ((cs.get i).term.map f.hom).eval (v.runtimeAt f.types_eq) δ) →
         t.eval (v.runtimeAt f.types_eq) δ = meaning δ tag children) :=
  Proofs.origin h

end Silmaril.Logic.Lem.Pattern.Source
