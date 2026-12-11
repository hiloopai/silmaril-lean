module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Bindings
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Proofs
open Elaboration (Scope Frame World Publication bindingRhs)
variable {s : Scope} {l : Surface.Span} {ts : Surface.Targets} {b : Surface.Binding Surface.Expr}
  {x : Surface.Name} {rhs : Surface.Expr} {p : Publication} {t : Surface.Target}

private theorem of_rule {w v : Frame} {T}
    (h : Whole.Rule t T w s ⟨l, .value (.plain ts b)⟩ p v) (eq : bindingRhs b = some (x, rhs)) :
    Nonempty (Definition T s x.val b rhs v w) := by
  rcases h with h | h
  · cases h with
    | spec spec => cases spec
    | binding _ orig defn =>
      cases Option.some.inj (orig.symm.trans eq)
      exact Varying.plain eq defn
  · cases h with
    | binding _ _ _ orig defn =>
      cases Option.some.inj (orig.symm.trans eq)
      exact Varying.qualified eq defn

theorem authorized {w v : World} (a : Standard.Prepared t) (hr : w.rules = some a.rules)
    (h : Reconstruction.Authorized w v s ⟨l, .value (.plain ts b)⟩ p)
    (site : p.families ≠ []) (eq : bindingRhs b = some (x, rhs)) :
    Nonempty (Definition a.types s x.val b rhs v.frame w.frame) := by
  obtain ⟨_, reg, law⟩ := h
  cases Option.some.inj (reg.symm.trans hr)
  exact of_rule (l := l) (a.familyBinding (law.imp_right fun ⟨cs, step, _⟩ => ⟨cs, step⟩) site) eq

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Proofs
