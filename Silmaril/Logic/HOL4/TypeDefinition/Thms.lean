module

public import Silmaril.Logic.HOL4.TypeDefinition.Defs
import Silmaril.Proofs.Logic.HOL4.TypeDefinition

public section

namespace Silmaril.Logic.HOL4.TypeDefinition

variable {O : TypeOps} {S : Signature O} (d : TypeDefinition S) (X : Model d.target)

theorem inverse_iff :
    d.inverse.closed X = true ↔ ∀ x, d.abstr.closed X (d.repr.closed X x) = x :=
  Proofs.Logic.HOL4.TypeDefinition.inverse_iff d X

theorem range_iff : d.rangeEq.closed X = true ↔
    ∀ y, d.pred.closed (X.reduct d.inclusion) y = true ↔ d.repr.closed X (d.abstr.closed X y) = y :=
  Proofs.Logic.HOL4.TypeDefinition.range_iff d X

theorem injective (hi : d.inverse.closed X = true) : Function.Injective (d.repr.closed X) :=
  Function.LeftInverse.injective ((d.inverse_iff X).1 hi)

/-- The image clause of HOL4's type definition principle. -/
theorem image (hi : d.inverse.closed X = true) (hr : d.rangeEq.closed X = true) (y) :
    d.pred.closed (X.reduct d.inclusion) y = true ↔ ∃ x, d.repr.closed X x = y := by
  rw [(d.range_iff X).1 hr y]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨x, e⟩ => e ▸ congrArg (d.repr.closed X) ((d.inverse_iff X).1 hi x)⟩

theorem necessary (hi : d.inverse.closed X = true) (hr : d.rangeEq.closed X = true) :
    ∃ y, d.pred.closed (X.reduct d.inclusion) y = true :=
  Proofs.Logic.HOL4.TypeDefinition.necessary d X hi hr

/-- Nonemptiness is necessary and sufficient. The model may change
the reserved type slot and instances outside the old language. -/
theorem expands_iff (M : Model S) :
    (∃ Y : Model d.target, M.AgreeOutside d.key (Y.reduct d.inclusion) ∧
      d.inverse.closed Y = true ∧ d.rangeEq.closed Y = true) ↔ ∃ y, d.pred.closed M y = true :=
  Proofs.Logic.HOL4.TypeDefinition.expands_iff d M

theorem admissible_of_witness {E : Set (Sentence S)} (w : Term S [] d.base)
    (hw : (room S).Entails E (d.pred.app w)) : d.Admissible E :=
  fun M h => ⟨w.closed M, hw (.mk M) h⟩

/-- The two named bijection laws leave every consequence between
old assertions unchanged. -/
theorem conservative (E : Set (Sentence S)) (safe : ∀ e ∈ E, e.avoids d.key)
    (wit : d.Admissible E) (p : Sentence S) (old : p.avoids d.key) :
    (room d.target).Entails (d.presentation E).axioms (p.map d.inclusion) ↔
      (room S).Entails E p :=
  Proofs.Logic.HOL4.TypeDefinition.conservative d E safe wit p old

theorem conservative_lower (E : Set (Sentence S)) (safe : ∀ e ∈ E, e.avoids d.key)
    (wit : d.Admissible E) (p : Sentence S) (old : p.avoids d.key) :
    (kernelRoom O).Entails (Term.lower '' (d.presentation E).axioms) p.lower ↔
      (kernelRoom O).Entails (Term.lower '' E) p.lower := by
  have h := (entails_lower_iff _ (p.map d.inclusion)).symm.trans
    ((d.conservative E safe wit p old).trans (entails_lower_iff E p))
  rwa [p.lower_map d.inclusion] at h

end Silmaril.Logic.HOL4.TypeDefinition
