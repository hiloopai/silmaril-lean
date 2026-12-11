module

public import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Proofs.Logic.Lem.Library.Word.Configuration.Standard

/-! # Preservation of nominal word carriers through Standard preparation -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Configuration
open Core

/-- Explicit singleton selection reproduces the default fixed profile. -/
theorem singleton_fixed (n pos) (h : (fixed n pos).Valid [n]) :
    (Configuration.mk (fixed n pos) [n] h).profile = fixed n pos :=
  Proofs.singleton_fixed n pos h

theorem declared_iff (x : String) (w : Standard.Width) :
    Standard.declaredWidth? x = some w ↔ x = "ty" ++ toString w.val ∧ w.val ∈ widths :=
  Proofs.declared_iff x w

theorem prepare_selection {t fs q rr options p} (h : Standard.prepare t fs q rr options = .ok p) :
    p.size = ⟨Standard.wordSize fs, options.words?⟩ :=
  Proofs.prepare_selection h

/-- With no explicit request the first declared width still supplies the
single-width executable interpretation. -/
theorem automatic {t fs q rr options p} (h : Standard.prepare t fs q rr options = .ok p)
    (auto : options.words? = none) :
    Standard.wordProfile p.size = Standard.wordProfile (Standard.wordSize fs) := by
  rw [prepare_selection h, auto]

theorem prepared {t fs q rr options p c} (h : Standard.prepare t fs q rr options = .ok p)
    (useWidths : options.words? = some c) : c.profile.Realizes p.types := by
  have r := p.machine
  rw [prepare_selection h, useWidths] at r
  exact r

/-- Every selected width survives allocation in the same table. A name
only becomes visible through an accepted source declaration. -/
theorem carrier {t ss q rr options c n k} {d : Standard.Linked t ss}
    (h : Standard.linkSources t ss q rr options = .ok d)
    (useWidths : options.words? = some c) (seen : n ∈ c.sizes) (δ : TyEnv k) :
    @Val _ d.prepared.types δ (mword (indexTy ("ty" ++ toString n))) = BitVec n := by
  rw [← (prepared (Standard.linkSources_prepared h) useWidths).eq_types]
  exact c.profile.word_width _ ((c.lookup_iff _ n).2 ⟨rfl, seen⟩) δ

end Silmaril.Logic.Lem.Library.Word.Configuration
