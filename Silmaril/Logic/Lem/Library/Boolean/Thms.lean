module

public import Silmaril.Logic.Lem.Library.Boolean.Defs
public import Silmaril.Logic.Lem.Core.ToHOL.Thms
import Silmaril.Proofs.Logic.Lem.Library.Boolean

/-! # Source equations, canonical lookup and internal HOL truth tables -/

public section
namespace Silmaril.Logic.Lem.Library.Boolean
open Core Elaboration

theorem Op.mem_ops (o : Op) : o ∈ ops := by
  cases o with | neg => decide | bin b => cases b <;> decide

theorem Op.lookup (o : Op) : world.lookup o.key = some ((entry o).map Hom.right) := by
  cases o with | neg => rfl | bin b => cases b <;> rfl

variable {t : Surface.Target} {ds : List Surface.Decl}

theorem Import.exports_eq (b : Import t empty ops ds) :
    b.exports = ops.foldl (fun ns o => o.publish ns) empty :=
  Proofs.exports b.bound

theorem Import.resolves (b : Import t empty ops ds) (o : Op) :
    b.exports.Resolves [o.names.1] o.key ∧
      b.exports.Resolves [o.names.2.getD o.names.1] o.key := by
  rw [b.exports_eq]
  cases o with | neg => exact ⟨.value rfl, .value rfl⟩ | bin v => cases v <;> exact ⟨.value rfl, .value rfl⟩

/-- Every operation has adjacent declarations in this file. Its scope
contains only earlier operations and their aliases. -/
theorem Import.source (b : Import t empty ops ds) (o : Op) :
    ∃ prev next spec defn before after, ops = prev ++ o :: next ∧
      ds = before ++ spec :: defn :: after ∧
      Binds t (prev.foldl (fun e v => v.publish e) empty) o spec.val defn.val :=
  Proofs.source b.bound o.mem_ops

theorem Op.eval [TypeModel] (o : Op) (x y : Bool) :
    (o.applied x y).value world.model Fin.elim0 = o.result x y := by cases o <;> rfl

/-- Exact result in the induced sorted HOL model, including false results. -/
theorem Op.hol_iff [TypeModel] (o : Op) (x y : Bool)
    (free : @HOL.FreeEnv _ (ToHOL.families world.frag Fin.elim0)) (z : Bool) :
    @HOL.Eval _ _ (ToHOL.families world.frag Fin.elim0) (ToHOL.primitives world.model Fin.elim0)
      _ (ToHOL.ctx world.frag Fin.elim0) free (ToHOL.env world.frag Fin.elim0 (fun i => i.elim0))
      (ToHOL.term (o.applied x y).erase) .boolTy z ↔ z = o.result x y := by
  rw [← o.eval x y]
  exact ToHOL.eval_iff world.model Fin.elim0 free (o.applied x y) (fun i => i.elim0) z

attribute [local instance] TypeModel.unit
variable {ns : Namespace}

/-- A table has a unique first-match result on every input. A conventional
definition has a typed lowering with the same extensional equation. -/
theorem Equation.realizes {o : Op} {rhs} (h : Equation ns o rhs) :
    (∃ rows cs, o.rows? rhs = some rows ∧ resolver.arms [] o.input .bool literalBody rows = .ok cs ∧
      ∀ x y v, (∃ i, Pattern.First (l := []) Fin.elim0 (fun j => j.elim0)
        ((o.argument x y).value patternModel Fin.elim0) cs i v) ↔ v = o.result x y) ∨
    (∃ body : Body world.frag ⟨0, o.ty⟩, Lowers world ns [] [] Fin.elim0 rhs.val o.ty body.erase ∧
      ∀ x y, applyBody o body x y = o.result x y) :=
  Proofs.realizes h

end Silmaril.Logic.Lem.Library.Boolean
