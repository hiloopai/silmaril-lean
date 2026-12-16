module

public import Silmaril.SSA.MixedDesignations.Typing.Defs
import Silmaril.Proofs.SSA.MixedDesignations.Typing

public section
namespace Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.RAV SSA.Designated.Ref Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation 𝔸 B (State 𝔸 F)}
  (T : ThrModel I N) (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸))
  (app : F → Val 𝔸 → T.Fml)

variable {T f app} {H : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {R : Bool → SSA.Ref.CRuleD16 → Prop} (hc : Compatible T f app H)

/-- The minimal name set suffices at every larger known set.
Postconditions on the mixed stage do not depend on that set. -/
theorem retain (hr : ReadCheck T f app H E Ax R)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {μ : Mode} {ε : E.E Γ}
    (hd : CDerOn H E Ax R (.reg μ L r P ε)) (hro : E.pred .ro ε)
    (hs : (relation T f app).ValidReg L r P) (F' : CAssn T Γ) :
    (relation T f app).ValidReg (L.and F') r (P.and F') :=
  Proofs.SSA.MixedDesignations.retain hr hd hro hs F'

/-- Interpret the designated derivation itself. The two effect
conversions retain their original typing. The invariant rule uses
`retain` on its already valid premise. -/
theorem typing (hr : R false .roInv → ReadCheck T f app H E Ax R)
    {j : CJudg T E} (hd : CDerOn H E Ax R j) : j.IsTy → j.SafeIn (moded hc) :=
  Proofs.SSA.MixedDesignations.typing hc hr hd

/-- For any compatible signature, universal typed tree safety
is equivalent to the minimal-input test when `roInv` is enabled. -/
theorem typing_iff :
    (∀ {j : CJudg T E}, CDerOn H E Ax R j → j.IsTy → j.SafeIn (moded hc)) ↔
      (R false .roInv → ReadCheck T f app H E Ax R) :=
  Proofs.SSA.MixedDesignations.typing_iff hc

theorem typing_all_iff :
    (∀ {j : CJudg T E}, CDer H E Ax j → j.IsTy → j.SafeIn (moded hc)) ↔
      ReadCheck T f app H E Ax (fun _ _ => True) :=
  ⟨fun h => (typing_iff hc).mp (fun {j} d => h (j := j) d.toCDer) trivial,
    fun hr {j} d => typing (j := j) hc (fun _ => hr) d.toOn⟩

end Silmaril.SSA.MixedDesignations
