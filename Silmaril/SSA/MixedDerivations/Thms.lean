module

public import Silmaril.SSA.MixedDerivations.Defs
public import Silmaril.SSA.MixedDerivations.Typing.Thms
public import Silmaril.SSA.MixedDerivations.World.Thms

/-! From guarded derivations of Neel Krishnaswami's concurrent
calculus to the physical RA pool. The extra premise is unnecessary
when the rule set omits `roInv`. -/

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV Silmaril.SSA.MixedSafety SSA.Guarded.Ref
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Interpretation 𝔸 S (State 𝔸 F)} (T : ThrModel I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

variable {T f app} {Sg : Specs I} (h : Compatible T f app Sg)
  {𝓔 : CEffAlg T} {Ax : CAx T} {R : Bool → SSA.Ref.CRuleD16 → Prop}
  (hr : R false .roInv → ReadOrbit (moded h) 𝓔 Ax R)
  {Γ : Ctx S} {ξ : Comp Γ} {k l : S.LTy} {μ : Mode} {ε : 𝓔.E Γ}
  {P : CAssn T Γ} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
  {r : CTm T Γ ξ l .reg} {t : CTm T Γ ξ l (.lab k)}

include h hr

theorem region_valid (hd : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) :
    (relation T f app).ValidReg L r P := by
  rw [← moded_rel h μ]
  exact typing (moded h) hr hd trivial

theorem label_valid (hd : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) :
    (relation T f app).ValidLab L t M := by
  rw [← moded_rel h μ]
  exact typing (moded h) hr hd trivial

variable [Nonempty T.Fml] {γ : I.env Γ} {V : RA.View 𝔸} {D : Finset 𝔸}
  {p g z : Atomic.APart 𝔸 F T.Fml} {o : Obs}

/-- A derived region, at any admissible initial decomposition. -/
theorem region_good (hd : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε))
    (hi : Initial T app D V p g z) (hγ : supp (𝔸 := 𝔸) γ ⊆ D) (hp : (project p, o) ∈ P.sat γ) :
    Starts T f app h.replies (L.at γ) D V (r.den γ) o g z :=
  starts T f app h.replies hi (region_valid h hr hd γ (V, p, o) hp D hγ hi.known)

/-- A derived label, applied to an admissible known entry. -/
theorem label_good (hd : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) {y : I.lab k}
    (hi : Initial T app D V p g z) (hγ : supp (𝔸 := 𝔸) γ ∪ supp y ⊆ D)
    (hp : (project p, o) ∈ M.at γ y) :
    Starts T f app h.replies (L.at γ) D V (t.den γ y) o g z :=
  starts T f app h.replies hi (label_valid h hr hd γ y (V, p, o) hp D hγ hi.known)

end Silmaril.SSA.MixedDerivations
