module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.Relabel.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Sig.Restrict.Thms
import Silmaril.Proofs.SSA.SignatureRestriction.Action

/-! Locality under restriction of Neel Krishnaswami's nominal action machines. -/

public section

namespace SSA.SignatureRestriction

open Nom SepAlg Ref

universe u

variable {𝔸 W : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S U : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {M : Machine 𝔸 U W} {f : ActSig.Hom 𝔸 S U}

/-- Locality of the image action suffices. No injectivity of actions is required. -/
theorem localAct (hf : f.RetBij) {a : S.Act} (ha : M.LocalAct (f.act a)) :
    (M.restrict f).LocalAct a :=
  Proofs.localAct hf ha

/-- Type preservation already gives bijective replies, even if sorts or opcodes merge. -/
theorem replies {A : Type} [DecidableEq A] [Infinite A] {s t : Sig} (h : Sig.Hom s t)
    (base : t.Base → Type) [∀ b, Nominal A (base b)] :
    (h.actHom (𝔸 := A) base).RetBij :=
  Proofs.replies h base

end SSA.SignatureRestriction
