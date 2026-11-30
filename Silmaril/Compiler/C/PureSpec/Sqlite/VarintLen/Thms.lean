module

public import Silmaril.Compiler.C.PureSpec.Sqlite.VarintLen.Generated
import Silmaril.Proofs.Compiler.C.PureSpec.SqliteVarintLen

public section

namespace Silmaril.Compiler.C.PureSpec.Sqlite.VarintLen

theorem increments_bound {v : Nat} (width : v < 2^64) : program.increments v ≤ 9 :=
  Proofs.Compiler.C.PureSpec.SqliteVarintLen.increments_bound width

/-- The linked non-debug helper returns ten for exactly the top half of u64. -/
theorem ten_iff {v : Nat} (width : v < 2^64) :
    sqlite3VarintLen (Int.ofNat v) = 10 ↔ 2^63 ≤ v :=
  Proofs.Compiler.C.PureSpec.SqliteVarintLen.ten_iff width

/-- Applying the format's cap gives nine at the threshold in `putVarint64`
and above. The linked length helper returns its uncapped count. -/
theorem ninth_byte {v : Nat} (high : 2^56 ≤ v) :
    min 9 (sqlite3VarintLen (Int.ofNat v)) = 9 :=
  Proofs.Compiler.C.PureSpec.SqliteVarintLen.ninth_byte high

/-- Every representable u64 input has defined checked execution and a signed
i32 result. The ten tests include the final shift to zero. -/
theorem checked (args : List Int) (domain : contract.domain args) :
    program.run 10 args = .ok (contract.result args) ∧
      contract.signature.result.inRange (contract.result args) = true :=
  Proofs.Compiler.C.PureSpec.SqliteVarintLen.checked args domain

end Silmaril.Compiler.C.PureSpec.Sqlite.VarintLen
