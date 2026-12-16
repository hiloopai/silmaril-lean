module

public import Silmaril.Formats.Grammar.Prefix.Contract.Defs
public import Silmaril.Formats.Grammar.Prefix.Thms
public import Silmaril.Logic.Hoare.Bundle.Thms
import Silmaril.Proofs.Formats.Grammar.Prefix.Contract.Basic

/-! # Transport from parser contracts to a semantic prefix grammar -/

public section

namespace Silmaril.Formats.Grammar.Prefix.Contract

open Tokenization (Bytes Family)
open Silmaril.Logic.Hoare

variable {α K : Type*} {P Q : Spec α} {p : Parser α} {G : Family α}
  {input : Bytes} {reply : Reply α}

/-- Use forward inclusion for soundness and reverse inclusion for completeness. -/
theorem sound_mono (h : P ≤ Q) (s : sound P input reply) : sound Q input reply :=
  fun a r e => h input a r (s a r e)

theorem complete_anti (h : Q ≤ P) (c : complete P input reply) : complete Q input reply :=
  fun a r e => c a r (h input a r e)

/-- Exact negative result, independent of the implementation. -/
theorem rejection_iff (h : agrees P input reply) :
    reply = none ↔ ∀ a rest, ¬ P input a rest := by
  cases reply with
  | none => exact ⟨fun _ a r e => (by cases h.2 a r e), fun _ => rfl⟩
  | some y => exact ⟨fun e => (by cases e), fun n => (n _ _ (h.1 y.1 y.2 rfl)).elim⟩

theorem total_iff_models :
    Typed.Plain.TotalCorrectness (Bundle.functions Bytes (Reply α)).logic Set.univ p (agrees P) ↔
      Models p P := by
  refine (Bundle.function_total_iff p Set.univ (agrees P)).trans ?_
  exact ⟨fun h i a r => ⟨(h i trivial).1 a r, (h i trivial).2 a r⟩,
    fun h i _ => ⟨fun a r => (h i a r).mp, fun a r => (h i a r).mpr⟩⟩

variable {ps : K → Parser α} {specs : K → Spec α}

theorem valid_iff_models : Bundle.Valid (entries ps specs) ↔ ∀ k, Models (ps k) (specs k) :=
  ⟨fun h k => total_iff_models.mp (h.get k), fun h => ⟨fun k => total_iff_models.mpr (h k)⟩⟩

variable {gs : K → Family α}

/-- For relations, equality means both inclusions, pointwise on input,
semantic result and suffix. -/
theorem valid_specs_iff :
    Bundle.Valid (specEntries specs gs) ↔ ∀ k, specs k = Spec.ofPrefix (gs k) :=
  ⟨fun h k => funext fun i => (Bundle.function_total_iff ..).mp (h.get k) i trivial,
    fun h => ⟨fun k => (Bundle.function_total_iff ..).mpr fun i _ => congrFun (h k) i⟩⟩

/-- Compose two independently certified bundles through the named specs.
No instance search tries to guess an intermediate spec. -/
theorem grammar (specs : K → Spec α) [v : Bundle.Valid (entries ps specs)]
    [g : Bundle.Valid (specEntries specs gs)] :
    Bundle.Valid (entries ps (fun k => Spec.ofPrefix (gs k))) :=
  funext (valid_specs_iff.mp g) ▸ v

/-- One inclusion suffices for a soundness-only grammar judgment. Even
total correctness for this postcondition permits spurious rejection. -/
theorem grammar_sound (v : Bundle.Valid (entries ps specs))
    (hs : ∀ k, specs k ≤ Spec.ofPrefix (gs k)) :
    Bundle.Valid (Bundle.calls (Bundle.functions Bytes (Reply α)).logic ps (fun _ => Set.univ)
      (fun k => sound (Spec.ofPrefix (gs k)))) :=
  v.conseq (fun _ => le_rfl) (fun k _ _ h => sound_mono (hs k) h.1)

/-- The opposite inclusion gives completeness without excluding spurious successes. -/
theorem grammar_complete (v : Bundle.Valid (entries ps specs))
    (hc : ∀ k, Spec.ofPrefix (gs k) ≤ specs k) :
    Bundle.Valid (Bundle.calls (Bundle.functions Bytes (Reply α)).logic ps (fun _ => Set.univ)
      (fun k => complete (Spec.ofPrefix (gs k)))) :=
  v.conseq (fun _ => le_rfl) (fun k _ _ h => complete_anti (hc k) h.2)

/-- The reported span covers precisely the bytes deriving the semantic value. -/
theorem observe_grammar (h : Models p (Spec.ofPrefix G)) (input : Bytes) (obs : Observation α) :
    observe p input = some obs ↔
      ∃ bs, G obs.value bs ∧ input = bs ++ obs.rest ∧ obs.stop = bs.length :=
  Proofs.Formats.Grammar.Prefix.Contract.observe_grammar h input obs

theorem whole_iff (h : Models p (Spec.ofPrefix G)) (input : Bytes) (a : α) :
    whole p input = some a ↔ G a input :=
  Proofs.Formats.Grammar.Prefix.Contract.whole_iff h input a

end Silmaril.Formats.Grammar.Prefix.Contract
