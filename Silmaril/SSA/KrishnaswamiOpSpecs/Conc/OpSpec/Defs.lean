module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyOpX.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.Obs.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/OpSpec.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

namespace OpSpec

variable {T : ThrModel I 𝒩} {f : S.EOp} (sp : OpSpec T f) {Γ : Ctx S}

variable {sp}

/-- Reindexing along an equivariant map of environments. -/
def AnnIn.map {Δ : Ctx S} (f' : I.env Δ → I.env Γ)
    (hf : ∀ (π : FinPerm 𝔸) δ, f' (π • δ) = π • f' δ) (a : sp.AnnIn Γ) : sp.AnnIn Δ where
  «at» δ := a.at (f' δ)
  at_smul π δ := by rw [hf, a.at_smul]

/-- Substitution in an annotation over a context. -/
def AnnIn.subst {Δ : Ctx S} (a : sp.AnnIn Γ) (σ : Subst Γ Δ) : sp.AnnIn Δ :=
  a.map (I.substEnv σ) (I.substEnv_smul σ)

@[simp] theorem AnnIn.subst_at {Δ : Ctx S} (a : sp.AnnIn Γ) (σ : Subst Γ Δ) (δ : I.env Δ) :
    (a.subst σ).at δ = a.at (I.substEnv σ δ) := rfl

/-- **The exchange**: the frame `F`, with what the step takes from the world, gives what the
step puts into the world and the rest `F'`, at each result. -/
def Exch (a : sp.AnnIn Γ) (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) (F : CAssn T Γ)
    (F' : CAssn T (S.etrg f :: Γ)) : Prop :=
  (F.wk.star (takeAt a v e)).Entails ((putAt a v e).star F')

theorem preAt_congr (a : sp.AnnIn Γ) {v v' : Tm S .pure Γ (S.esrc f)} (e : Tm S .pure Γ sp.G)
    (h : ∀ γ, I.val v γ = I.val v' γ) : preAt a v e = preAt a v' e :=
  Assn.ext fun γ => by
    show sp.pre _ (I.val v γ) _ = sp.pre _ (I.val v' γ) _
    rw [h]

theorem postAt_congr (a : sp.AnnIn Γ) {v v' : Tm S .pure Γ (S.esrc f)} (e : Tm S .pure Γ sp.G)
    (h : ∀ γ, I.val v γ = I.val v' γ) : postAt a v e = postAt a v' e :=
  Assn.ext fun γ => by
    show sp.post _ (I.val v γ.1) _ _ = sp.post _ (I.val v' γ.1) _ _
    rw [h]

end OpSpec

/-- **The specifications of the calculus with threads**: a specification of each operation, in
the form `op-x`, and the operations whose result is fresh. -/
structure _root_.SSA.Specified.Ref.OpSpecs (T : ThrModel I 𝒩) where
  /-- the specification of an operation -/
  sp : (f : S.EOp) → OpSpec T f
  /-- the result of the operation is fresh -/
  fresh : S.EOp → Prop

/-- The specifications of the sequential calculus, as specifications of the calculus with
threads: each action is lifted (`Spec.lift`).  The axioms of `Sg` are not read. -/
@[reducible] def Specs.lift {T : ThrModel I 𝒩} (Sg : Specs I) : _root_.SSA.Specified.Ref.OpSpecs T where
  sp f := (Sg.sp f).lift T
  fresh := Sg.fresh

end Ref

end SSA.Designated
