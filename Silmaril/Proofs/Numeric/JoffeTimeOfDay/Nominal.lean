module

public import Silmaril.Numeric.JoffeTimeOfDay.Defs
public import Silmaril.Numeric.UnixRepresentation.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Numeric.JoffeTimeOfDay

open Silmaril.Numeric
open UnixRepresentation

theorem elapsed_bounds {t : Nat} (ht : t < 86400) :
    (JoffeTimeOfDay.elapsed t).hour < 24 ∧
    (JoffeTimeOfDay.elapsed t).minute < 60 ∧
    (JoffeTimeOfDay.elapsed t).second < 60 := by
  change t / 3600 < 24 ∧ t / 60 % 60 < 60 ∧ t % 60 < 60
  omega

theorem elapsed_eq_ofTimespec {kind : Timestamp.Kind} (value : Timespec kind) :
    let fields := CivilTime.ofTimespec value
    JoffeTimeOfDay.elapsed (value.seconds % 86400).toNat =
      ⟨fields.hour, fields.minute, fields.second⟩ := by
  have h := Int.emod_nonneg value.seconds (by decide : (86400 : Int) ≠ 0)
  have hh : (value.seconds % 86400).toNat / 3600 = ((value.seconds % 86400) / 3600).toNat := by omega
  have hm : (value.seconds % 86400).toNat / 60 % 60 = ((value.seconds % 86400) / 60 % 60).toNat := by omega
  have hs : (value.seconds % 86400).toNat % 60 = (value.seconds % 86400 % 60).toNat := by omega
  simp only [JoffeTimeOfDay.elapsed, CivilTime.ofTimespec, hh, hm, hs]

end Silmaril.Proofs.Numeric.JoffeTimeOfDay
