module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.SafeNames.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.SafeNames.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.Over.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeXNames.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]

/-- The family with no clause has the three properties. -/
theorem XFam.equiv_none : XFam.Equiv (fun _ => none : XFam 𝔸 S Mem Fml) :=
  fun _ _ h => nomatch h

omit [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem XFam.names_none : XFam.Names (fun _ => none : XFam 𝔸 S Mem Fml) :=
  fun _ _ h => nomatch h

theorem XFam.forget_none : XFam.Forget (fun _ => none : XFam 𝔸 S Mem Fml) :=
  fun _ _ h => nomatch h

end RAV

end SSA
