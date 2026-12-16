module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyModes.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyNode.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetyModes.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Designated _root_.SSA.Designated.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

/-- A safety relation read through a map of holdings with a section is a safety relation. -/
def Safety.comap {Sg : OpSpecs T} {μ : Mode} (𝒮 : Safety T Sg μ) {Rs' : Type}
    {f : Rs' → 𝒮.Rs} {Kn' : Finset 𝔸 → Rs' → Prop} (σ : 𝒮.toSafeRel.Sect f Kn') :
    Safety T Sg μ where
  toSafeRel := 𝒮.toSafeRel.comap f Kn'
  knMono := σ.mono
  ret := fun he hK hρ => 𝒮.ret he (σ.kn hK) hρ
  cons := fun hP h => 𝒮.cons hP h
  seq := fun hd hM hsD hK hc hk =>
    𝒮.seq hd hM hsD (σ.kn hK) hc fun x _ D' hDD hx hK₁ hρ₁ =>
      σ.safe_of (fun ρ' e hK' => hk x ρ' D' hDD hx hK' (e ▸ hρ₁)) hK₁
  frame := fun h hρ hK =>
    𝒮.frame (fun _ h₁ hK₁ => σ.safe_of (fun ρ' e hK' => h ρ' (e ▸ h₁) hK') hK₁) hρ (σ.kn hK)
  forget := fun hP hc hDD hK h => 𝒮.forget hP hc hDD (σ.kn hK) h
  loop := fun hμ {_ _ _ _ _ _ _ _ _} hb hK hM hsD hbody he hKn hρ =>
    𝒮.loop hμ hb hK hM hsD (fun x _ D' hs hx hK₁ hρ₁ =>
      σ.safe_of (fun ρ' e hK' => hbody x ρ' D' hs hx hK' (e ▸ hρ₁)) hK₁) he (σ.kn hKn) hρ
  loopT := fun hμ {_} _ {_ _ _ _} r hr hwf {_ _ _ _ _ _} hb hK hM hsD hbody he hKn hρ =>
    𝒮.loopT hμ r hr hwf hb hK hM hsD (fun n x _ D' hs hx hK₁ hρ₁ =>
      σ.safe_of (fun ρ' e hK' => hbody n x ρ' D' hs hx hK' (e ▸ hρ₁)) hK₁) he (σ.kn hKn) hρ
  op := fun f {_ _ _} a v e {_ _ _ _} hside hds hex hr =>
    σ.validAt.2 (𝒮.op f a v e hside hds hex fun x hx => σ.validAt.1 (hr x hx))
  observe := fun {_ _ _ _ _ _} e {_ _} hfun hobs hds hr =>
    σ.validAt.2 (𝒮.observe e hfun hobs hds fun x => σ.validAt.1 (hr x))
  fork := fun hμ {_ _ _ _ _ _ _ _ _ _} hP hc hd =>
    σ.validAtS.2 (𝒮.fork hμ hP (σ.validAt.1 hc) fun a => σ.validAt.1 (hd a))
  forkT := fun hμ {_ _ _ _ _ _ _ _ _ _} hP hH hc hd =>
    σ.validAtS.2 (𝒮.forkT hμ hP hH (σ.validAt.1 hc) fun a => σ.validAt.1 (hd a))
  join := fun hμ {_ _ _ _ _ _ _ _} h => σ.validAtS.2 (𝒮.join hμ (σ.validAt.1 h))
  joinT := fun hμ {_ _ _ _ _ _ _ _ _ _} hb h => σ.validAtS.2 (𝒮.joinT hμ hb (σ.validAt.1 h))
  detach := fun he h => σ.validAtS.2 (𝒮.detach he (σ.validAt.1 h))
  newlock := fun hR hH hd => σ.validAtS.2 (𝒮.newlock hR hH fun ℓ => σ.validAt.1 (hd ℓ))
  acquire := fun hb h => σ.validAtS.2 (𝒮.acquire hb (σ.validAt.1 h))
  release := fun hH h => σ.validAtS.2 (𝒮.release hH (σ.validAt.1 h))
  destroy := fun h => σ.validAtS.2 (𝒮.destroy (σ.validAt.1 h))

/-- **A safety relation of the partial mode is one of the total mode**, on the same relation. -/
def Safety.toTot {Sg : OpSpecs T} (𝒮 : Safety T Sg .part) : Safety T Sg .tot where
  toSafeRel := 𝒮.toSafeRel
  knMono := 𝒮.knMono
  ret := 𝒮.ret
  cons := 𝒮.cons
  seq := 𝒮.seq
  frame := 𝒮.frame
  forget := 𝒮.forget
  loop h := nomatch h
  loopT _ := SafeRel.loopT_of_loop 𝒮.cons 𝒮.forget (𝒮.loop rfl)
  op := 𝒮.op
  observe := 𝒮.observe
  fork h := nomatch h
  forkT _ := SafeRel.forkT_of_fork 𝒮.cons (𝒮.fork rfl)
  join h := nomatch h
  joinT _ := SafeRel.joinT_of_join (𝒮.join rfl)
  detach := 𝒮.detach
  newlock := fun hP _ hd => 𝒮.newlock hP (fun h => nomatch h) hd
  acquire := fun _ h => 𝒮.acquire (fun h => nomatch h) h
  release := fun _ h => 𝒮.release (fun h => nomatch h) h
  destroy := 𝒮.destroy

/-- The moded relation with the one relation at both modes. -/
def Safety.moded {Sg : OpSpecs T} (𝒮 : Safety T Sg .part) : Safety.Moded T Sg where
  rel
    | .part => 𝒮
    | .tot => 𝒮.toTot
  forget := fun h => h

end Ref

end SSA.Specified
