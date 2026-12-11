module
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Contract

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Proofs
open Core Elaboration Reconstruction Library.Lists Library.Structural
open Recursion.Source.Written (decl)
open Recursion.Source.Written.Curried (singleton singletonTrees)
variable {w v : World} {s : Scope} {span : Surface.Span} {t : Surface.Target}
  {ts : Surface.Targets} {b : Recursion.Source.Binding} {pub : Publication}

private theorem selected (hc : Unfoldr.accepts s (.value (.recursive ts [b]))) : ts = .all := by
  simp only [Unfoldr.accepts, Bool.and_eq_true] at hc
  have h := hc.1.1.1.2
  unfold Unfoldr.clauses at h
  split at h
  · rename_i eq
    cases eq
    rfl
  · contradiction

private theorem transport {D : TypeModel} (eq : v.types = D) (hv : Unfoldr.Realized v.frame) :
    ∃ (old : List TypeCtor) (m : (Maybe.group old).Realizes D) (c : v.frag.Const Unfoldr.scheme),
      v.lookup Unfoldr.key = some ⟨_, c⟩ ∧ Unfoldr.Law m (v.runtimeAt eq _ c) := by
  cases eq; exact hv

theorem installed (e : Extension w v)
    (h : (Unfoldr.rules t).declaration w.frame s (decl span ts [b]) pub v.frame) :
    ∃ x : Whole.Installation (Contract t) e s (decl span ts [b]) pub, Aligned t x := by
  obtain rfl := selected h.2.1
  obtain rfl := h.2.2.2.2.1
  obtain ⟨z, cons⟩ := Written.header h.2.1 h.2.2.1
  obtain ⟨old, m, c, key, valid⟩ := transport e.types_eq h.2.2.2.2.2
  let _ := w.types
  have good : Installed e z := ⟨old, m, c, key, cons, (guarded_iff z m w.runtime cons _).mpr valid⟩
  exact ⟨⟨_, .guarded e z h, singletonTrees (tree z)⟩, .guarded z h rfl HEq.rfl good⟩

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Proofs
