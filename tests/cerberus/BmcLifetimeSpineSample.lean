module

public meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions.Snapshot.Thms

namespace CerberusLifetimeSpineSample
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton
open Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.ResultSpine.Assertions

private meta def report := Snapshot.decode (include_str "fixtures/lifetime-load-kill-spine-assertions-v3.sexp")

private meta def names : Converter.Names :=
  ⟨"_491_510!87", "load__490_509!95", "ret_read_g_484{104}!97", "#E_5", "n_457_511!88",
    "r_396_513!90", "dlt_395_512!89", "r_396_515!92", "dlt_395_514!91"⟩

-- An extension outside the observed slice, not an additional solver model.
-- No event, relation, allocation or type from this seed is source evidence.
private meta def extension (inactive : Int) : ReturnJoin.Valuation :=
  { rf := {
      write := {
        pnvi := {
          guard := {
            bool := fun _ => false, int := fun _ => inactive, loaded := fun _ => .unspecified (.other 0)
            ctype := fun _ => .other 0, basicType := fun _ => .other 0, integerType := fun _ => .other 0
            integerBase := fun _ => .other 0, getUnspecifiedInt := fun _ => inactive, modZero := fun _ => inactive }
          pointer := fun _ => ⟨0,0⟩, address := fun _ => 0
          location := ⟨fun _ => 0, fun _ => 0, fun _ _ => false⟩ }
        wval := fun _ => .other 0 }
      inverse := fun _ => 0, ty := fun _ => .other, act := fun _ => false, rval := fun _ => .other 0
      selectors := ⟨fun _ => .other 0, fun _ => 0, fun _ => .specified inactive, fun _ => 0,
        fun _ => false, fun _ => false, fun _ _ => .other 0, fun _ _ => .other 0⟩ }
    relation := fun _ _ _ => false, clock := fun _ _ => 0 }

/-- Takes the independent Raw result as input. `certify` computes a kernel
proof of extraction agreement; no direct test compares the return to it. -/
public meta def checkSource (source : Int) : Bool :=
  (do
    let s ← report
    let _ ← Snapshot.certify s (extension 0) 5 source names "rval!110" 27
    let _ ← Snapshot.certify s (extension (-761)) 5 source names "rval!110" 27
    let bad := { s with extracted := s.extracted + 1 }
    return (Snapshot.certify bad (extension 0) 5 source names "rval!110" 27).isNone &&
      (Snapshot.certify s (extension 0) 5 (source + 1) names "rval!110" 27).isNone).getD false

end CerberusLifetimeSpineSample
