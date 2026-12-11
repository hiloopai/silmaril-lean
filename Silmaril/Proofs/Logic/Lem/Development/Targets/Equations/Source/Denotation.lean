module

public import Silmaril.Logic.Lem.Development.Targets.Equations.Source.Defs
public import Silmaril.Logic.Lem.Development.Targets.Equations.Sites.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms

/-! # Source expressions and declarations in coherent Lem target models -/

public section
namespace Silmaril.Logic.Lem.Development.Target.Proofs
open Core Reconstruction.Expression
open Elaboration (World Extension Checked Obligation Key)
open Silmaril.Inst (Comorphism)

universe U V
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}
  {w z : World}

theorem basis_map (f : Extension w z) : (Compilation.basis w).comp f.hom = Compilation.basis z := by
  let j := inclusion pinned f (fixed w)
  rw [← inclusion_hom pinned f (fixed w)]
  funext s i
  cases i with
  | inl x => exact congrFun (congrFun j.data s) x
  | inr x => exact congrFun (congrFun j.lists s) x

theorem goal_source_iff (q : Obligation z)
    {X : Forms q.body.params} {code : Handler X (Site.Code q.origin.frag)} {ok : Condition X q.origin.frag}
    (t : Read.Result q.origin q.scope code ok q.body.locals q.body.ctx q.body.matrix q.body.checked.term)
    (N : B.Mod (c.sig z.frag)) :
    let M := c.mod z.frag N
    letI := M.types
    let A := M.terms.reduct q.extension.hom
    M.terms.reduct (Compilation.basis z) = Recursion.builtinModel →
    ∀ (meaning : ∀ δ, Handler X (Site.Value δ)), (∀ δ, Realizes A δ code ok (meaning δ)) →
      ((B.I.obj (c.sig z.frag)).Sat N (c.sen _ q.sentence) ↔ ∀ δ ρ, t.tree.denote A δ (meaning δ) ρ = true) := by
  intro M A std meaning law
  let _ := M.types
  rw [← basis_map q.extension] at std
  obtain ⟨hd, hl⟩ := (Compilation.basis_iff (M.reduct q.extension.hom)).mp std
  refine (goal_iff q N).trans ?_
  rw [← q.body.checked_close]
  exact forall_congr' fun δ => forall_congr' fun ρ =>
    iff_of_eq (congrArg (· = true) (congrFun (t.eval hd hl (law δ)) ρ))

variable {ns : Elaboration.Namespace} {sig : Elaboration.Signature} {k : Key}
  {rhs : Surface.ExprNode} {g : Option (Elaboration.Shape.Scheme sig.scheme)}

theorem definition_source_iff (E : EquationCompiler c)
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
        ∀ δ, M.terms sig.scheme (tail.hom _ (.inr .fresh)) δ = t.tree.denote A δ (meaning δ) (fun i => i.elim0)) := by
  intro M A std meaning law
  let _ := M.types
  let f := (Extension.add w k sig.scheme b.term fresh g).comp tail
  rw [← basis_map f] at std
  obtain ⟨hd, hl⟩ := (Compilation.basis_iff (M.reduct f.hom)).mp std
  erw [E.sat, Lem.ToHOL.equation_map]
  refine (Lem.ToHOL.family.plain.sat_map tail.hom M _).trans ?_
  refine (body_equation_iff (M.reduct tail.hom) (.inr .fresh) (b.term.map Hom.left)).trans ?_
  refine forall_congr' fun δ => ?_
  have value := congrFun (t.eval hd hl (law δ)) (fun i => i.elim0)
  exact iff_of_eq (congrArg (M.terms sig.scheme (tail.hom _ (.inr .fresh)) δ = ·)
    ((Term.eval_map Hom.left (M.terms.reduct tail.hom) δ b.term (fun i => i.elim0)).trans value))

end Silmaril.Logic.Lem.Development.Target.Proofs
