module

public import Silmaril.SSA.RunEffectRules.LabelContext.Defs
public import Silmaril.SSA.RunEffectSound.Contexts.Thms

import Silmaril.Proofs.SSA.RunEffectRules.LabelContext

/-! Labels as holes in Neel Krishnaswami's grammar of programs.
The incoming label value and the environment may both carry names. -/

public section

namespace SSA.RunEffects.Judgment.Label

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable {t u : CTm T Γ ξ l (.lab k)} {L : LTyR T.parts Γ l} {N : LTyR T.parts Γ k}

/-- The hole tests exactly the original label triple, at every incoming value. -/
theorem valid_iff : Pool.Fill.HasRuns I.Mt T.sem (ty L N) ∅ (fill t) ↔ (scRuns T).ValidLab L t N :=
  Proofs.valid_iff

/-- Comparison of the fillings imposes exactly the pointwise label order. -/
theorem le_iff : Pool.Fill.LeR I.Mt T.sem (ty L N) ∅ (fill t) (fill u) ↔ LabLe t u N :=
  Proofs.le_iff

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

/-- Compare the whole program at its given return and stop posts. -/
theorem holed (eq : PoolRelRuns.Lab L t u N) {X : Type} [Nominal A X]
    {Φ : Pool.Fill A I.sig T.Fml (holes I Γ k l) → T.Tr X}
    {Q : Finset A → Set (X × Part A W T.Fml)} {Sp : Finset A → Set (Part A W T.Fml)}
    {D : Finset A} {p : Part A W T.Fml} (h : Pool.HoledRuns I.Mt T.sem (ty L N) Φ Q Sp D p) :
    PoolRelRuns T Q Sp D (Φ (fill t)) (Φ (fill u)) p :=
  Proofs.holed he hi hw hl eq h

/-- Transfer the program's destination tags and tree predicate. -/
theorem context_iff (eq : PoolRelRuns.Lab L t u N) {Δ : Ctx S} {j : S.LTy}
    {Φ : Pool.Fill A I.sig T.Fml (holes I Γ k l) → T.Tr (I.lab j)}
    {Q : Finset A → Set (I.lab j × Part A W T.Fml)} {D : Finset A} {q : LPart A W T.Fml}
    (h : Pool.HoledRuns I.Mt T.sem (ty L N) Φ Q (fun _ => ∅) D q.1)
    (K : LTyR T.parts Δ j) (π : Pred) :
    Reserved.EffAtR π K D (Φ (fill t)) q ↔ Reserved.EffAtR π K D (Φ (fill u)) q :=
  let e := (holed he hi hw hl eq h).equiv
  ⟨Reserved.EffAtR.lower hw e.2, Reserved.EffAtR.lower hw e.1⟩

/-- With principal stops, transfer nonblocking at the given stop post. -/
theorem context_nb_iff (eq : PoolRelRuns.Lab L t u N) {X : Type} [Nominal A X]
    {Φ : Pool.Fill A I.sig T.Fml (holes I Γ k l) → T.Tr X}
    {Q : Finset A → Set (X × Part A W T.Fml)} {Sp : Finset A → Set (Part A W T.Fml)}
    {D : Finset A} {p : Part A W T.Fml} (h : Pool.HoledRuns I.Mt T.sem (ty L N) Φ Q Sp D p) :
    Reserved.NbR I.Mt T.sem Sp D (Φ (fill t)) p ↔ Reserved.NbR I.Mt T.sem Sp D (Φ (fill u)) p :=
  let e := (holed he hi hw hl eq h).equiv
  ⟨Reserved.NbR.lower e.2, Reserved.NbR.lower e.1⟩

end SSA.RunEffects.Judgment.Label
