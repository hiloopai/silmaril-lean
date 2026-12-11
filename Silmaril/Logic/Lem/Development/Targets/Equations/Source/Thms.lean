module

public import Silmaril.Logic.Lem.Development.Targets.Equations.Source.Defs
public import Silmaril.Logic.Lem.Development.Targets.Equations.Sites.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms
import Silmaril.Proofs.Logic.Lem.Development.Targets.Equations.Source.Denotation

/-! # Source expressions and declarations in coherent Lem target models -/

public section
namespace Silmaril.Logic.Lem.Development.Target
open Core Reconstruction.Expression
open Elaboration (World Extension Checked Obligation Key)
open Silmaril.Inst (Comorphism)

universe U V
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}
  {w z : World}

/-- Standard interpretations of the builtins are preserved and reflected
along every continuation, even if it introduces new primitive batches. -/
theorem Compilation.basis_map (f : Extension w z) : (basis w).comp f.hom = basis z :=
  Proofs.basis_map f

/-- A checked expression always has a certificate with the installed
profile. Existence does not give independent meanings to these forms. -/
theorem checked_result {ns ps ls Γ e a} (b : Checked w ns ps ls Γ e a) :
    Nonempty (Read.Result w ns (X := Installed w ns ps) Installed.code Installed.matches ls Γ e b.term) := by
  obtain ⟨t, valid, same⟩ := checked_tree b
  exact ⟨⟨t, same, valid⟩⟩

/-- Both the open type context and locals come from the original claim.
A source reader may use any form profile that emits its exact checked matrix. -/
theorem goal_source_iff (q : Obligation z)
    {X : Forms q.body.params} {code : Handler X (Site.Code q.origin.frag)} {ok : Condition X q.origin.frag}
    (t : Read.Result q.origin q.scope code ok q.body.locals q.body.ctx q.body.matrix q.body.checked.term)
    (N : B.Mod (c.sig z.frag)) :
    let M := c.mod z.frag N
    letI := M.types
    let A := M.terms.reduct q.extension.hom
    M.terms.reduct (Compilation.basis z) = Recursion.builtinModel →
    ∀ (meaning : ∀ δ, Handler X (Site.Value δ)), (∀ δ, Realizes A δ code ok (meaning δ)) →
      ((B.I.obj (c.sig z.frag)).Sat N (c.sen _ q.sentence) ↔ ∀ δ ρ, t.tree.denote A δ (meaning δ) ρ = true) :=
  Proofs.goal_source_iff q t N

variable {ns : Elaboration.Namespace} {sig : Elaboration.Signature} {k : Key}
  {rhs : Surface.ExprNode} {g : Option (Elaboration.Shape.Scheme sig.scheme)}

/-- Test the literal row returned by `definition_mem`. Its truth says
the final symbol implements the source expression at every assignment. -/
theorem EquationCompiler.definition_source_iff (E : EquationCompiler c)
    (b : Checked w ns sig.params [] Fin.elim0 rhs sig.result) (fresh : w.lookup k = none)
    (tail : Extension (w.extend k sig.scheme b.term g) z)
    {X : Forms sig.params} {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}
    (t : Read.Result w ns code ok [] Fin.elim0 rhs b.term) (N : B.Mod (c.sig z.frag)) :
    let M := c.mod z.frag N
    letI := M.types
    let A := M.terms.reduct (Hom.left.comp tail.hom)
    M.terms.reduct (Compilation.basis z) = Recursion.builtinModel →
    ∀ (meaning : ∀ δ, Handler X (Site.Value δ)), (∀ δ, Realizes A δ code ok (meaning δ)) →
      ((B.I.obj (c.sig z.frag)).Sat N (E.emit ((Indreln.Binders.global (F := w.frag.sum (Elaboration.single sig.scheme))
        (Sum.inr Elaboration.Single.fresh)).map tail.hom) ((b.term.map Hom.left).map tail.hom)) ↔
        ∀ δ, M.terms sig.scheme (tail.hom _ (.inr .fresh)) δ = t.tree.denote A δ (meaning δ) (fun i => i.elim0)) :=
  Proofs.definition_source_iff E b fresh tail t N

end Silmaril.Logic.Lem.Development.Target
