module

import Silmaril.Machine.HDD.JsonManifest.TaggedBridge
import Silmaril.Prelude.Bytes.Elab.Defs

/-! Concrete JSONL packed dependent-segment demo. The file input is intentionally local to this
example target, which declares the Lake input dependency. -/

set_option exponentiation.threshold 8192
set_option maxRecDepth 100000

namespace TaggedSegmentDemo

open Silmaril Silmaril.TaggedSegments
open Silmaril.Machine.HDD.JsonManifest.TaggedBridge

kbytes_def sourceK from_file "jsonl-1202.jsonl"

inductive Tag where
  | first | crossing | tail
  deriving DecidableEq, Repr

noncomputable def firstPacked : PackedNat (8 * 503) :=
  ⟨0x3a227478657422202c333a226469227b0a0d7d65736c61663a226b6f22202c5d312d6539392e3435202c39385b3a226e22202c226f72657a20745c62617420ab8ce72030306564755c64333864755c206168706c612030306564755c64333864755c20a9c3666163206167656da9ce2039653030755c20a9c3666163206b616572626e5c656e696c20ab8ce7206f72657a2030306564755c64333864755c2030306564755c64333864755c20a9c3666163206576afc3616e206f72657a223a227478657422202c323a226469227b0a7d657572743a226b6f22202c5d306537332e3731202c3134315b3a226e22202c226168706c6120ab8ce7206168706c612064225c65746f75712030306564755c64333864755c2030306564755c64333864755c206168706c612030306564755c64333864755c206f72657a206f72657a20ab8ce720a9c36661632030306564755c64333864755c206168706c61223a227478657422202c313a226469227b0a0d097d65736c61663a226b6f22202c5d306531312e34202c3036352d5b3a226e22202c2239653030755c206168706c612030306564755c64333864755c206b616572626e5c656e696c20a9c36661632039653030755c20a9c3666163206168706c61206f72657a2064225c65746f7571206576afc3616e223a227478657422202c303a226469227b20, by decide +kernel⟩

noncomputable def crossingPacked : PackedNat (8 * 70) :=
  ⟨0x2239653030755c2080989ff02030306564755c64333864755c20a9c366616320ab8ce7202f5c6873616c73206167656da9ce206576afc3616e202f5c6873616c7320ab8ce722, by decide +kernel⟩

noncomputable def tailPacked : PackedNat (8 * 629) :=
  ⟨0x97d6c6c756e3a226b6f22202c5d336532362e31202c3232352d5b3a226e22202c226f72657a20ab8ce7206576afc3616e206576afc3616e20a9c3666163206576afc3616e20ab8ce72064225c65746f7571206f72657a206b616572626e5c656e696c2064225c65746f7571206167656da9ce2080989ff02039653030755c223a227478657422202c383a226469227b200a0d7d6c6c756e3a226b6f22202c5d306537352e3132202c3433382d5b3a226e22202c22745c6261742064225c65746f75712064225c65746f757120ab8ce7206167656da9ce223a227478657422202c373a226469227b0a097d65736c61663a226b6f22202c5d332d6538372e3132202c3237322d5b3a226e22202c22745c626174223a227478657422202c363a226469227b200a7d6c6c756e3a226b6f22202c5d312d6537352e3738202c3438315b3a226e22202c226f72657a2080989ff0206167656da9ce206167656da9ce206168706c6120a9c3666163206f72657a206167656da9ce20745c626174223a227478657422202c353a226469227b0a0d097d65736c61663a226b6f22202c5d316533362e3637202c3238322d5b3a226e22202c226167656da9ce206b616572626e5c656e696c206b616572626e5c656e696c202f5c6873616c732030306564755c64333864755c2039653030755c202f5c6873616c7320a9c3666163206f72657a206168706c612064225c65746f757120745c626174206576afc3616e206b616572626e5c656e696c202f5c6873616c73206576afc3616e2064225c65746f7571223a227478657422202c343a226469227b200a0d7d65736c61663a226b6f22202c5d306533392e3334202c34315b3a226e22202c, by decide +kernel⟩

noncomputable def layout : Layout Unit Tag 1202 :=
  .node none
    (.node none (.leaf none (some .first) 503) (.leaf none (some .crossing) 70))
    (.leaf none (some .tail) 629)

noncomputable def tagged : Silmaril.TaggedSegments.PackedSegment Unit Tag 1202 :=
  ⟨layout, ((firstPacked, crossingPacked), tailPacked)⟩


noncomputable def projectedShape : List (Nat × Option Tag × Nat) :=
  tagged.projectLeaves.map fun p => (p.offset, p.tag, p.size)

example : projectedShape =
    [(0, some .first, 503), (503, some .crossing, 70), (573, some .tail, 629)] := by
  decide +kernel

example : (tagged.projectLeaves.map (·.size)).sum = 1202 := by decide +kernel
noncomputable def projectionCheck (p : Silmaril.TaggedSegments.PackedLeafProjection Unit Tag) : Bool :=
  p.offset + p.size ≤ sourceK.len &&
    Silmaril.Machine.HDD.JsonManifest.TaggedBridge.packedCheck sourceK p.offset p.payload

theorem projected_acceptance : tagged.projectLeaves.all projectionCheck = true := by decide +kernel

theorem projected_leaf_sound (p : Silmaril.TaggedSegments.PackedLeafProjection Unit Tag)
    (h : projectionCheck p = true) :
    (sourceK.slice p.offset p.size).toList = p.payload.toListLE :=
  by
    have hp : Silmaril.Machine.HDD.JsonManifest.TaggedBridge.packedCheck
        sourceK p.offset p.payload = true := by
      have := (by simpa [projectionCheck, Bool.and_eq_true, decide_eq_true_eq] using h : p.offset + p.size ≤ sourceK.len ∧ Silmaril.Machine.HDD.JsonManifest.TaggedBridge.packedCheck sourceK p.offset p.payload = true)
      exact this.2
    exact Silmaril.Machine.HDD.JsonManifest.TaggedBridge.packedCheck_bytes p.payload
      sourceK.wf_true hp

example : tagged.bytes = sourceK.toList := by decide +kernel

example : tagged.bytes.length = sourceK.len := by
  rw [tagged.bytes_length]
  decide +kernel

noncomputable def mutatedCrossing : PackedNat (8 * 70) :=
  Silmaril.PackedNat.ofNatWrap (crossingPacked.val + 1)

example : Silmaril.Machine.HDD.JsonManifest.TaggedBridge.packedCheck sourceK 503 mutatedCrossing = false := by decide +kernel

end TaggedSegmentDemo
