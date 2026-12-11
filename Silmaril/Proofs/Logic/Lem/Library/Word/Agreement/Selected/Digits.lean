module

public import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Digits.Defs

public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Digits
open Core CrossTarget Elaboration Recursion

namespace Proofs

theorem installed {w : World} (p : Primitives w) (b : FixedBody w p.frag ty)
    (seen : p.fixedBody? = some ⟨ty,b⟩) (q : Ranked.Accumulator.Checked w (a := .list .bool) (i := Scalar.natural) b.body) :
    @Solves w.types _ (w.install p).runtime ((Term.lam b.body).map Hom.left) (.inr b.sym) := by
  let _ := w.types
  have eq := p.fixedLaw _ seen
  change p.reference scheme b.sym Fin.elim0 = Signed.unfoldBody w.runtime b.body (p.reference scheme b.sym Fin.elim0) at eq
  have iff := Ranked.Accumulator.solves_iff w.runtime q.arms q.checked.ranks q.corresponds
  have fixed := (iff _).mp eq
  intro f
  change f = ((Term.lam b.body).map Hom.left).eval (w.runtime.sum p.implementation) _ _ f ↔
    f = p.implementation scheme b.sym Fin.elim0
  rw [Term.eval_map, p.correct, fixed]
  exact iff f

private theorem atD {w : World} {D} (e : w.types = D) (u : Signed.Closed w.frag (.arr ty ty))
    (c : w.frag.Const scheme) :
    @Solves D _ (w.runtimeAt e) u c ↔ @Solves w.types _ w.runtime u c := by cases e; rfl

theorem extended {w v : World} (e : Extension w v) {c} (u : Solution w c) :
    @Solves v.types _ v.runtime (u.step.map e.hom) (e.hom _ c) := by
  apply (atD e.types_eq _ _).mp
  let _ := w.types
  intro f
  change f = (u.step.map e.hom).eval _ _ _ f ↔ f = ((v.runtimeAt e.types_eq).reduct e.hom) _ c _
  rw [Term.eval_map, e.runtime_reduct]
  exact u.law f

theorem agree {l r : World} {c b} {types : l.types = r.types} (x : Solution l c) (y : Solution r b)
    (h : Compound.Agree types x.step y.step) : HEq (l.runtime scheme c) (r.runtime scheme b) := by
  let _ := l.types
  have same : x.step.value l.runtime Fin.elim0 = y.step.value (r.runtimeAt types.symm) Fin.elim0 := h _ _
  have fixed := (x.law _).mpr rfl
  rw [same] at fixed
  have point := ((atD types.symm _ _).mpr y.law _).mp fixed
  have tr {D} (e : r.types = D) : HEq (r.runtimeAt e scheme b) (r.runtime scheme b) := by cases e; rfl
  apply HEq.trans _ (tr types.symm)
  apply heq_of_eq
  funext δ
  cases (show δ = Fin.elim0 from funext fun i => i.elim0)
  exact point

end Proofs
end Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Digits
