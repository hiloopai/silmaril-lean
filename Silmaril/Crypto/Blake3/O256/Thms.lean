module

public import Silmaril.Crypto.Blake3.O256.Defs
import Silmaril.Proofs.Crypto.Blake3.O256

/-! # `CV` and `O256` are in bijection -/

@[expose] public section

namespace Silmaril.Crypto.Blake3

@[simp] theorem O256.toCV_toO256 (cv : CV) : (CV.toO256 cv).toCV = cv :=
  Proofs.Crypto.Blake3.O256.toCV_toO256 cv

@[simp] theorem CV.toO256_toCV (o : O256) : CV.toO256 o.toCV = o :=
  Proofs.Crypto.Blake3.O256.toO256_toCV o

theorem CV.toO256_injective {lhs rhs : CV} (eq : CV.toO256 lhs = CV.toO256 rhs) : lhs = rhs := by
  simpa using congrArg O256.toCV eq

theorem O256.toCV_injective {lhs rhs : O256} (eq : lhs.toCV = rhs.toCV) : lhs = rhs := by
  simpa using congrArg CV.toO256 eq

end Silmaril.Crypto.Blake3
