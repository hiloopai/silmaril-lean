module

import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Thms
meta import Silmaril.Formats.Hive.Manifest.ParquetSnapshot.Heterogeneous.Discovery.Defs

namespace Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery

private def schema : Schema :=
  ⟨#[], ⟨#[⟨"year", .int32 false, .reject⟩]⟩⟩

private def admit (listing : List String) (limits : Inventory.Limits := ⟨16, 128⟩) :=
  discover schema {} limits listing

private def z := "year=%37/z.parquet"
private def a := "year=9/.a.parquet"

#guard (admit ["_SUCCESS", z, "unparsed/%GG/_metadata", a, "other/file.PARQUET",
  "year=invalid/f%2Eparquet", z, "_common_metadata"]).toOption ==
  some [(z, 1), (a, 3), (z, 6)]
#guard (admit []).toOption == some []
#guard (admit ["plain-directory/README", "_SUCCESS"]).toOption == some []

#guard match admit ["_SUCCESS", z, "../_/broken.parquet", "year=%GG/bad.parquet"] with
  | .error (.entry 2 "../_/broken.parquet" (.path (.relativePath "../_/broken.parquet" .invalidSegment))) => true
  | _ => false
#guard match admit [z, "_metadata", "year=%GG/bad.parquet", "../bad.parquet"] ⟨3, 128⟩ with
  | .error (.entry 2 "year=%GG/bad.parquet" (.path (.partitionPath "year=%GG/bad.parquet" .invalidEscape))) => true
  | _ => false
#guard match admit ["ignore", "year=__HIVE_DEFAULT_PARTITION__/null.parquet"] with
  | .error (.entry 1 "year=__HIVE_DEFAULT_PARTITION__/null.parquet" (.requiredNull "year")) => true
  | _ => false
#guard match admit ["../_SUCCESS"] with
  | .error (.entry 0 "../_SUCCESS" (.path (.relativePath "../_SUCCESS" .invalidSegment))) => true
  | _ => false
#guard match admit ["tmp/"] with
  | .error (.entry 0 "tmp/" (.path (.relativePath "tmp/" .missingFilename))) => true
  | _ => false

#guard (admit ["é/_SUCCESS"] ⟨1, 11⟩).toOption == some []
#guard match admit ["é/_SUCCESS"] ⟨1, 10⟩ with
  | .error (.pathByteLimit 0 "é/_SUCCESS" 11) => true
  | _ => false
#guard match admit ["_SUCCESS", z, z] ⟨2, 128⟩ with
  | .error (.entryLimit 2 path) => path == z
  | _ => false
#guard match discover {schema with fields := #[⟨0, "year", .int32 false⟩]} {} ⟨0, 0⟩ [] with
  | .error (.schema (.schema (.physicalCollision "year"))) => true
  | _ => false

#print axioms discover_occurrences
#print axioms discover_first_rejection
#print axioms scan_congr_bytes
#print axioms scan_first_error

end Silmaril.Formats.Hive.Manifest.Heterogeneous.Discovery
