module

public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Conc.EffOrderRules.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunEffects.Sequencing

/-!
# Typed stoup substitution with nonblocking effects

Silmaril applies **Neel Krishnaswami**’s `NbR.bind` at `94785256`
to the typed sequencing rules at `8534662a`. These specializations
need neither I0 nor an assumed effect of the composite.
-/

public section
namespace SSA.RunEffects.Reserved

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l} {N : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

/-- All effects except a deterministic promise without a read-only
promise compose. In particular the prefix may promise only nonblocking. -/
theorem Reg.slet_of_det_imp_ro {P : CAssn T Γ} {δ : Fx} {r : CTm T Γ ξ k .reg}
    (ht : Lab .part L t N) (hr : Reg .part N r P δ) (det : δ.det → δ.ro) :
    Reg .part L (.slet t r) P δ :=
  SequencingProofs.reg he hi hw hl ht hr det

/-- Apply the condition separately at each label input. -/
theorem Lab.slet_of_det_imp_ro {j : S.LTy} {K : LTyR T.parts Γ j} {s : CTm T Γ ξ k (.lab j)}
    (ht : Lab .part L t N) (hs : Lab .part N s K) (det : ∀ e, (K.fx e).det → (K.fx e).ro) :
    Lab .part L (.slet t s) K :=
  SequencingProofs.lab he hi hw hl ht hs det

end SSA.RunEffects.Reserved
