module

public import Silmaril.SSA.MixedSCBounds.Trail.Defs
import Silmaril.Proofs.SSA.MixedSCBounds.Trail

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV
open Silmaril.SSA.MixedSCBounds.Trail

variable {𝔸 : Type}

theorem trail_support [DecidableEq 𝔸] [Infinite 𝔸] (x : Trail 𝔸) :
    ∃ D : Finset 𝔸, Supports (↑D : Set 𝔸) x :=
  Proofs.SSA.MixedSCBounds.trail_support x

instance [DecidableEq 𝔸] [Infinite 𝔸] : Nominal 𝔸 (Trail 𝔸) where
  exists_supports := trail_support

theorem trail_smul (π : FinPerm 𝔸) (h : Hist 𝔸) : ofHist (π • h) = π • ofHist h :=
  Proofs.SSA.MixedSCBounds.trail_smul π h

theorem trail_one (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) :
    ofHist (Hist.one t ht e) = Trail.one e.1 :=
  Proofs.SSA.MixedSCBounds.trail_one t ht e

theorem trail_append (h : Hist 𝔸) (v : Val 𝔸) (V : RA.View 𝔸) :
    ofHist (h.add (h.lastTs + 1) (Nat.succ_pos _) (v, V)) = (ofHist h).push v :=
  Proofs.SSA.MixedSCBounds.trail_append h v V

theorem trail_member {h : Hist 𝔸} {e : Val 𝔸 × RA.View 𝔸} {t : ℕ} (he : h.msg t = some e) :
    e.1 ∈ (ofHist h).values :=
  Proofs.SSA.MixedSCBounds.trail_member he

end Silmaril.SSA.MixedSCBounds
