module

import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Thms
import Silmaril.Cerberus.Bmc.Cat.RC11.Thms
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms

open Silmaril.Cerberus.Bmc Cat RC11

private def writes (a : Fin 7) : Bool := a == 0 || a == 2 || a == 3 || a == 5

private def model (source : Fin 7) (reverseCo : Bool := false) : Env 7 :=
  ⟨(· != 3), (· != 0), fun s a => match s with
    | .w => writes a
    | .r => !writes a
    | .i => a == 0
    | .na => true
    | _ => false,
   fun e a b => match e with
    | .po => a != 0 && decide (a < b)
    | .loc | .int => true
    | .rf => (a == 0 && b == 1) || (a == source && b == 4) || (a == 5 && b == 6)
    | .co => writes a && writes b && decide (if reverseCo then b < a else a < b)
    | _ => false⟩

private theorem ordered (s : Fin 7) : OrderedSlot (model s) where
  order {a b} aa ab h := by
    by_cases init : a = 0
    · have noninit : b ≠ 0 := by omega
      apply sbOfInitial (model s) aa ab
      · simp [model,init]
      · simp [model,noninit]
      · by_cases hw : writes b <;> simp [model,hw]
    · apply sbOfPo (model s) aa ab
      simp [model,init,h]
  disjoint _ h := by simpa [model] using h
  coTotal _ _ wa wb different := by
    simp only [model] at wa wb ⊢
    simp only [wa, wb, Bool.true_and, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem source4 : ReadSources (model 2) 4 where
  active := rfl
  read := rfl
  existsSource := ⟨2,rfl⟩
  writeSource {w} rf := by
    have hw : w = 2 := by simpa [model] using rf
    subst w
    exact ⟨rfl,rfl⟩

private def run (η : Env 7) := Cached.evalChecks η RC11.program

-- Modifying only the RF source distinguishes stale from future reads. The
-- stale write precedes the read; it is not rejected by the `sb_rf` check.
example : (run (model 0)).toOption = some [false,true,true,true,true] := rfl
example : (run (model 5)).toOption.any (fun bits => bits[4]? == some false) = true := rfl
example : (run (model 2 true)).toOption.any (fun bits => bits[0]? == some false) = true := rfl

example : LatestWrite (model 2) 4 2 := by
  have checked : run (model 2) = .ok [true,true,true,true,true] := by rfl
  exact (rf_iff_latest (ordered 2) source4 ((Cached.evalChecks_eq ..).symm.trans checked) rfl).mp rfl
