module

public import Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Defs

/-! # The live schemes behind a registered pattern family -/

namespace Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Proofs
open Core Elaboration Library

private theorem live_at {f : Frame} {s : Scope} {x : String} {sig : Scheme}
    (h : Strings.Patterns.live f s x sig) : Bound f s x sig := by
  let _ := Library.Adapter.sameScheme
  simpa only [Bound, Strings.Patterns.live, Bool.and_eq_true, beq_iff_eq, and_assoc] using h

public theorem bindings {t : Surface.Target} {p : Standard.Prepared t}
    {w v : World} {s : Scope} {f : Extension w v} {node k e m} (h : Header p s f node k e m) :
    Bindings w.frame s k := by
  cases h with
  | bytes names checks =>
    simp only [Strings.Patterns.family, Bool.and_eq_true, beq_iff_eq] at names
    have owner := names.1.1.1.1
    simp only [Strings.Patterns.checked, owner, Strings.Patterns.constructorSite, Bool.and_eq_true] at checks
    exact ⟨owner, live_at checks.1.1.2.1, live_at checks.1.2.1, live_at checks.2⟩
  | sets _ checks _ =>
    simp only [Collections.Patterns.checked, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil,
      Bool.and_true] at checks
    obtain ⟨⟨⟨⟨owner, _⟩, e, c⟩, single⟩, _⟩ := checks
    exact ⟨owner, live_at e.1, live_at single, live_at c.1⟩

end Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Proofs
