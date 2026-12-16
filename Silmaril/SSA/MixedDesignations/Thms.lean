module

public import Silmaril.SSA.MixedDesignations.Typing.Thms

/-! Derivations at arbitrary base and thread designations, on
the same mixed world as the guarded release of ssa-v2. -/

public section
namespace Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.RAV SSA.Designated.Ref Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation 𝔸 B (State 𝔸 F)}
  (T : ThrModel I N) (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸))
  (app : F → Val 𝔸 → T.Fml)

variable {T f app} {H : Specs I} {E : CEffAlg T} {Ax : CAx T} {R : Bool → SSA.Ref.CRuleD16 → Prop}
  (hc : Compatible T f app H) (hr : R false .roInv → ReadCheck T f app H E Ax R)
  {Γ : Ctx S} {ξ : Comp Γ} {k l : S.LTy} {μ : Mode} {ε : E.E Γ}
  {P : CAssn T Γ} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
  {r : CTm T Γ ξ l .reg} {t : CTm T Γ ξ l (.lab k)}

include hc hr

theorem region_valid (hd : CDerOn H E Ax R (.reg μ L r P ε)) :
    (relation T f app).ValidReg L r P := by
  rw [← moded_rel hc μ]
  exact typing hc hr hd trivial

theorem label_valid (hd : CDerOn H E Ax R (.lab μ L t M)) :
    (relation T f app).ValidLab L t M := by
  rw [← moded_rel hc μ]
  exact typing hc hr hd trivial

variable [Nonempty T.Fml] {γ : I.env Γ} {V : RA.View 𝔸} {D : Finset 𝔸}
  {p g z : Atomic.APart 𝔸 F T.Fml} {o : Obs}

open MixedDerivations (Initial Starts project)

/-- The existing pool post and invariant reserve apply to the
designated region's own denotation. -/
theorem region_good (hd : CDerOn H E Ax R (.reg μ L r P ε))
    (hi : Initial (packThreads T) app D V p g z) (hγ : supp (𝔸 := 𝔸) γ ⊆ D)
    (hp : (project p, o) ∈ P.sat γ) :
    Starts (packThreads T) f app hc.replies (L.at γ) D V (r.den γ) o g z :=
  MixedDerivations.starts (packThreads T) f app hc.replies hi
    (region_valid hc hr hd γ (V, p, o) hp D hγ hi.known)

/-- The label argument is known as well as the environment. -/
theorem label_good (hd : CDerOn H E Ax R (.lab μ L t M)) {y : I.lab k}
    (hi : Initial (packThreads T) app D V p g z) (hγ : supp (𝔸 := 𝔸) γ ∪ supp y ⊆ D)
    (hp : (project p, o) ∈ M.at γ y) :
    Starts (packThreads T) f app hc.replies (L.at γ) D V (t.den γ y) o g z :=
  MixedDerivations.starts (packThreads T) f app hc.replies hi
    (label_valid hc hr hd γ y (V, p, o) hp D hγ hi.known)

end Silmaril.SSA.MixedDesignations
