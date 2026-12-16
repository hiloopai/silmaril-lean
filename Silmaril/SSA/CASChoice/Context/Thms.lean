module

public import Silmaril.SSA.CASChoice.Context.Defs
import Silmaril.Proofs.SSA.CASChoice.Context

/-! A source context that distinguishes physical history memories.
This observation is finer than the heap erasure of RA adequacy. -/

public section
namespace SSA.CASChoice

open Nom RAV SepAlg CASWinners
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]

theorem publish_den (r : Closed A) {t : Flip.Program A Bit} (h : Tree.forget (r.den .unit) = embed t) :
    plugged r = St.init (embed (Tree.bind t keep)) :=
  Proofs.publish_den r h

/-- For either bit, an actual exit of the plugged CAS program matches
no exit of the plugged primitive, even up to renaming private names. -/
theorem publish_unmatched (b : Bit) :
    ∃ B n, RPoolExits (machine A) (plugged (flipCas (A := A)), Views.init RA.View.zero) emp B b n ∧
      ∀ C d k, RPoolExits (machine A) (plugged (primitive (tested A)), Views.init RA.View.zero) emp C d k →
        Res.mk B (b, n) ≠ Res.mk C (d, k) :=
  Proofs.publish_unmatched b

/-- Closed `outR` equality fails to be a congruence even for a
sequential source context, starting from empty memory and zero view. -/
theorem publish_ne :
    outR (machine A) (plugged (flipCas (A := A)), Views.init RA.View.zero) emp ≠
      outR (machine A) (plugged (primitive (tested A)), Views.init RA.View.zero) emp :=
  Proofs.publish_ne

end SSA.CASChoice
