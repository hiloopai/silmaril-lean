module

import Silmaril.Crypto.Blake3.Wide.Thms

/-! Kernel-checked examples for the wide backend (`decide +kernel`). -/

namespace Silmaril.Crypto.Blake3.Wide.Tests

open Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Wide

/-- Four random chaining values (seeded, from the reference in `benchmarks/blake3-kernel`). -/
def cvs4 : List Nat :=
  [95097065754048712493019462230827768523616324208853691743435754128633565197368,
    24860351219264002510127502876930881678393989031736188690584879294552619323435,
    63806912798634571738808025034475386892157271856625203989141421814633861828824,
    73021492421532667060410026606111736389590672304807578143368807500707988851238]

/-- The root output of the four, from the independent Python reference. -/
example : cvTree true 2 cvs4 =
    72668066899673579008037041024598740681948718923021782559448626617870329453762 := by
  decide +kernel

/-- The wide tree agrees with the `Swar.parentNat` tree (non-root and root). -/
example : cvTree false 2 cvs4 = perfectNat (fun j => cvs4[j]!) 2 0 := by decide +kernel

/-- End to end: the four chunk chaining values of the 4096-byte official test pattern
(`i % 251`), combined by `cvTree`, give the official BLAKE3 digest of that input
(`015094013f57a527…`, read little-endian). -/
example : cvTree true 2 ((List.range 4).map fun j =>
      Swar.chunkOutputNat false j 1024 (KBytes.leVal ((List.range 1024).map fun i =>
        UInt8.ofNat ((1024 * j + i) % 251)))) =
    47904808789337287813467810107480543982900246583993210270171338495699841208321 := by
  decide +kernel

/-- The same digest from the four raw chunks by `tree` (one wide leaf stage, two parent levels). -/
example : tree true 2 0 ((List.range 4).map fun j =>
      KBytes.leVal ((List.range 1024).map fun i => UInt8.ofNat ((1024 * j + i) % 251))) =
    47904808789337287813467810107480543982900246583993210270171338495699841208321 := by
  decide +kernel

end Silmaril.Crypto.Blake3.Wide.Tests
