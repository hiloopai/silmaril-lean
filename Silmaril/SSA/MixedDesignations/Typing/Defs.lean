module

public import Silmaril.SSA.MixedDesignations.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Judg.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRules.Thms

/-! Test read-only strengthening on just the names of the input.
Use the existing orbit of the whole logical holding, which includes
thread tokens and the obligation as well as protocol cells. -/

@[expose] public section
namespace Silmaril.SSA.MixedDesignations
open _root_.SSA SSA.Nom SSA.RAV SSA.Designated.Ref Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Interpretation 𝔸 B (State 𝔸 F)}
  (T : ThrModel I N) (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸))
  (app : F → Val 𝔸 → T.Fml)

variable {Γ : Ctx S}

def orbit (γ : I.env Γ) (q : LPart 𝔸 (State 𝔸 F) T.Fml) : CAssn T Γ :=
  let P := MixedDerivations.orbit (T := packThreads T) γ q
  ⟨P.sat, P.smul_mem⟩

noncomputable def inputNames (γ : I.env Γ) (V : RA.View 𝔸) (p : Atomic.APart 𝔸 F T.Fml) :=
  supp (𝔸 := 𝔸) γ ∪ supp V ∪ supp p

/-- Only the read-only region premises of the invariant rule need
checking. An already valid typing must tolerate an additional
orbit test at the smallest set of known names for each input. -/
def ReadCheck (H : Specs I) (E : CEffAlg T) (Ax : CAx T) (R : Bool → SSA.Ref.CRuleD16 → Prop) :
    Prop :=
  ∀ {μ : Mode} {Δ : Ctx S} {ξ : Comp Δ} {l : S.LTy} {L : LTyR T.parts Δ l}
    {r : CTm T Δ ξ l .reg} {P : CAssn T Δ} {ε : E.E Δ},
    CDerOn H E Ax R (.reg μ L r P ε) → E.pred .ro ε → (relation T f app).ValidReg L r P →
    ∀ γ V p o, MixedDerivations.Current V p.1 → (MixedDerivations.project p, o) ∈ P.sat γ →
      (relation T f app).safe (fun x => L.at γ x ∩ (orbit T γ (MixedDerivations.project p, o)).sat γ)
        (inputNames T γ V p) (r.den γ) (V, p, o)

end Silmaril.SSA.MixedDesignations
