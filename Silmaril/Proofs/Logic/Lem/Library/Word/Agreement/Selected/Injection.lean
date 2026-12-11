module

public import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Injection.Defs

public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Injection
open Elaboration CrossTarget Core
variable {ss : Sources} (h : Standard.Linked .hol ss)

namespace Proofs

private theorem word {e : Symbol} {c : (world h).frag.Const e.scheme} (job : supplied h e)
    (found : (world h).lookup e.key = some ⟨_,c⟩) :
    (world h).runtimeAt (carriers h) _ c = e.meaning h.prepared.backend (P h) h.prepared.types := by
  obtain ⟨_,u,hu,eq⟩ := realized job
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (found.symm.trans hu))).2
  exact funext eq

private theorem across {w : World} {A B : TypeModel} (e : w.types = A) (f : w.types = B)
    {s} (c : w.frag.Const s) (δ) : HEq (w.runtimeAt e s c δ) (w.runtimeAt f s c δ) := by cases e; cases f; rfl

private theorem widen_at {c : (world h).frag.Const widen} (job : Numbers.Agreement.provided h widenKey)
    (found : (world h).lookup widenKey = some ⟨_,c⟩) (δ : TyEnv 0) :
    (world h).runtimeAt (carriers h) widen c δ = Int.ofNat := by
  obtain ⟨e,u,hu,eq⟩ := Numbers.Agreement.installed h job (lookup h)
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (found.symm.trans hu))).2
  have hr := across (carriers h) e c δ
  cases (show δ = Fin.elim0 from funext fun i => i.elim0)
  exact eq_of_heq (hr.trans (heq_of_eq (eq _)))

private theorem atD {w : World} {E : TypeModel} (e : w.types = E)
    {s} (u : Body w.frag s) (c : w.frag.Const s)
    (law : w.runtimeAt e s c = @Term.value _ E _ _ (w.runtimeAt e) u) :
    w.runtime s c = @Term.value _ w.types _ _ w.runtime u := by cases e; exact law

theorem meaning {z : (world h).frag.Const natural.scheme} {x : (world h).frag.Const Symbol.fromInt.scheme}
    {a : (world h).frag.Const widen}
    (jn : supplied h natural) (ji : supplied h .fromInt) (jw : Numbers.Agreement.provided h widenKey)
    (fn : (world h).lookup natural.key = some ⟨_,z⟩)
    (fi : (world h).lookup Symbol.fromInt.key = some ⟨_,x⟩)
    (fw : (world h).lookup widenKey = some ⟨_,a⟩) :
    (world h).runtime _ z = @Term.value _ (world h).types _ _ (world h).runtime (proxy x a) := by
  apply atD (carriers h)
  let _ := D h
  let M := (world h).runtimeAt (carriers h)
  rw [word h jn fn]
  funext δ d n
  change BitVec.ofNat ((P h).width (δ (0 : Fin 1))) n = _
  unfold proxy Term.value
  dsimp only [Term.eval]
  erw [eq_of_heq ((Ref.mk _ x Ty.param).eval_term Symbol.fromInt.scheme.body.subst_id M δ _),
    eq_of_heq ((Ref.mk _ a Fin.elim0).eval_term rfl M δ _)]
  change _ = M _ x δ (M _ a _ n)
  rw [show M _ x = _ from word h ji fi, show M _ a _ = _ from widen_at h jw fw _]
  rfl

end Proofs
end Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Injection
