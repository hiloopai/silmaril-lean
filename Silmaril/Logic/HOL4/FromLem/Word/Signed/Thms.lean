module

public import Silmaril.Logic.HOL4.FromLem.Word.Signed.Defs
import Silmaril.Proofs.Logic.HOL4.FromLem.Word.Signed

public section

/-! # Evaluation, existence and signed overflow for HOL4 word conversions -/

namespace Silmaril.Logic.HOL4.FromLem.Word.Signed

variable {O : TypeOps} (H : Families O)

/-- Resizing the Cartesian product commutes with bit-vector sign extension. -/
theorem resize_bits (k l : Nat) (x : BitVec (2 ^ k)) :
    resize H k l (bits H k x) = bits H l (x.signExtend (2 ^ l)) :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.resize_bits H k l x

/-- Unsigned resizing agrees exactly on truncation or a clear source sign bit. -/
theorem unsigned_iff (k l : Nat) (x : BitVec (2 ^ k)) :
    resize H k l (bits H k x) = bits H l (x.setWidth (2 ^ l)) ↔
      2 ^ l ≤ 2 ^ k ∨ x.msb = false :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.unsigned_iff H k l x

/-- Every native input has a preimage, so this characterizes the entire function. -/
theorem law_iff (k l : Nat) (f : Vector H k → Vector H l) :
    Law H k l f ↔ ∀ x, f (bits H k x) = bits H l (x.signExtend (2 ^ l)) :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.law_iff H k l f

variable (m : @HOL.TermModel _ _ (families H).toHOL)
  {S : Signature (ops O)} (decl : S.lookup key = some (scheme O)) (k l : Nat)

/-- Exact obligation on a kernel interpretation at the chosen ordered pair of indices. -/
theorem kernel_iff : Matches H m decl k l (BitVec.signExtend (2 ^ l)) ↔ Law H k l (native H m decl k l) :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.kernel_iff H m decl k l

/-- Preserve any parent lacking this constant and realize its coordinate law
at all pairs of power-of-two widths simultaneously. -/
theorem models (free : S.lookup key = none) :
    ∃ m' : @HOL.TermModel _ _ (families H).toHOL,
      (KernelModel.mk (families H) m').restrict S = (KernelModel.mk (families H) m).restrict S ∧
      ∀ a b, Law H a b (native H m' ((name free).declared (scheme O)) a b) :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.models H m free

/-- The primitive needs its coordinate law. The generated wrapper needs its defining equation. -/
theorem wrapper_iff (f : FreshName S) (ok : Law H k l (native H m decl k l))
    (ν : @HOL.FreeEnv _ (families H).toHOL) :
    letI := (families H).toHOL
    letI := m
    let d := wrapper decl k l f
    (∃ v, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (d.ref (Γ := []) Fin.elim0).lower.tm
      (d.scheme.type.subst Fin.elim0).lower v ∧ HEq v (resize H k l)) ↔
      (kernelRoom _).Sat (.mk ⟨families H, m⟩) (d.equation Fin.elim0).lower :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.wrapper_iff H m decl k l f ok ν

/-- One kernel model supplies the primitive contract and both generated equations. -/
theorem clients : ∃ m : @HOL.TermModel _ _ (families H).toHOL,
    (∀ k l, Law H k l (native H m (visible O) k l)) ∧
    (∀ w τ, (kernelRoom _).Sat (.mk ⟨families H, m⟩) ((client O w).equation τ).lower) :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.clients H

/-- Preserve every signature avoiding these three names in one kernel extension. -/
theorem extend_clients :
    ∃ m' : @HOL.TermModel _ _ (families H).toHOL,
      (∀ S : Signature (ops O), (∀ q ∈ keys, S.lookup q = none) →
        (KernelModel.mk (families H) m').restrict S = (KernelModel.mk (families H) m).restrict S) ∧
      (∀ k l, Law H k l (native H m' (visible O) k l)) ∧
      (∀ w τ, (kernelRoom _).Sat (.mk ⟨families H, m'⟩) ((client O w).equation τ).lower) :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.extend_clients H m

variable (narrow : Law H 6 5 (native H m decl 6 5))
  (widen : Law H 5 6 (native H m decl 5 6))

include narrow widen in
theorem roundTrip32 (x : Vector H 5) : native H m decl 6 5 (native H m decl 5 6 x) = x :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.roundTrip32 H m decl narrow widen x

include narrow widen in
theorem roundTrip64_iff (x : BitVec 64) :
    native H m decl 5 6 (native H m decl 6 5 (bits H 6 x)) = bits H 6 x ↔
      -2 ^ 31 ≤ x.toInt ∧ x.toInt < 2 ^ 31 :=
  Proofs.Logic.HOL4.FromLem.Word.Signed.roundTrip64_iff H m decl narrow widen x

end Silmaril.Logic.HOL4.FromLem.Word.Signed
