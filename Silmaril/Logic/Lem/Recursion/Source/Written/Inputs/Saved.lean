module

public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Thms

/-! # Recovering an equation from a body saved by a checked transition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Inputs
open Elaboration Core CrossTarget.Scheduled Development
variable {w v : World} {sc : Scheme}

/-- Compare after embedding every old symbol through the actual extension. -/
structure Definition (e : Extension w v) (k : Elaboration.Key) (u : Elaboration.Body w.frag sc) where
  fresh : w.lookup k = none
  symbol : v.frag.Const sc
  found : v.lookup k = some ⟨sc, symbol⟩
  saved : Stored v k (s := sc) (u.map e.hom)

def definition? (e : Extension w v) (k : Elaboration.Key) (u : Elaboration.Body w.frag sc) :
    Option (Definition (sc := sc) e k u) := do
  if h : (w.lookup k).isNone then
    let ⟨c, hc⟩ ← Classes.Link.qualified? v k ⟨sc, []⟩
    let ⟨saved⟩ ← checkStored v k (s := sc) (u.map e.hom)
    return ⟨Option.isNone_iff_eq_none.mp h, c, hc, saved⟩
  else none

variable {e : Extension w v} {k : Elaboration.Key} {u : Elaboration.Body w.frag sc}

theorem Definition.equation (b : Definition (sc := sc) e k u) {P C N}
    (ok : N ∈ (follow P e C).admitted) :
    letI := N.types; N.terms _ b.symbol = u.value (N.terms.reduct e.hom) := by
  let _ := N.types
  exact (Lem.Standard.Denotation.stored P e C b.fresh b.found b.saved ok).trans
    (funext fun δ => Term.eval_map e.hom N.terms δ u (emptyEnv δ))

theorem Definition.runtimeAt (b : Definition (sc := sc) e k u) {D : TypeModel} (h : v.types = D) :
    letI := D; v.runtimeAt h _ b.symbol = u.value ((v.runtimeAt h).reduct e.hom) := by
  cases h
  exact b.equation ((runtime_admitted e (fixed w)).mpr ⟨rfl, fun _ a => a.elim⟩)

theorem Definition.designated (b : Definition (sc := sc) e k u) :
    letI := w.types; v.runtimeAt e.types_eq _ b.symbol = u.value w.runtime :=
  (b.runtimeAt e.types_eq).trans (congrArg (fun M => @Term.value _ w.types _ _ M u) e.runtime_reduct)

end Silmaril.Logic.Lem.Recursion.Source.Written.Inputs
