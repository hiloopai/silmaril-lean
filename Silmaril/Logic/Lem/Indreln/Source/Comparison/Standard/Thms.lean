module

public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Comparison.Standard

/-! # Reconstructing successive jobs of the Standard compiler -/

public section

namespace Silmaril.Logic.Lem.Indreln.Source.Comparison

theorem hooks_eq_logical {t} (p : Standard.Prepared t) (h : p.predicates?.isSome) : p.hooks = p.logicalHooks :=
  Proofs.full p h

open Elaboration (Scope World Publication compileWith)
variable {t : Surface.Target} {p : Standard.Prepared t} {w v : World}
  {F : Core.Fragment} {n m} {σ : Signature n m} {B : Block F σ} {f : Core.Hom F w.frag}
  {D} (Q : Adapter.Full D) {s : Scope} {d : Surface.Decl} {pub : Publication}
  (c : Reconstructed t w s d pub f B) (plain : ¬ generates c.batch.group.members)

/-- Prefix any checked continuation with this source installation.
The conclusion is equality at the actual compiler, with the same fuel
and without introducing any new hook. -/
theorem Reconstructed.prepend (ext : Prefix (w := w) p) (fuel : Nat)
    (supply : p.predicates?.isSome) (first : uncontested p ext fuel s d pub)
    {jobs : List Elaboration.Job}
    (tail : ∃ code, compileWith fuel (c.world Q plain) (p.hooks.forward (c.advance p Q plain ext)) jobs =
      .ok ⟨v, code⟩) :
    ∃ code, compileWith fuel w (p.hooks.forward ext) (.install s d pub :: jobs) = .ok ⟨v, code⟩ :=
  Proofs.prepend Q c plain ext fuel supply first tail

end Silmaril.Logic.Lem.Indreln.Source.Comparison
