module

public import Silmaril.SSA.RunEffectRules.LabelContext.Defs
public import Silmaril.SSA.RunEffectSound.Contexts.Thms

/-! Labels as holes in Neel Krishnaswami's grammar of programs.
The incoming label value and the environment may both carry names. -/

public section

namespace SSA.RunEffects.Judgment.Label.Proofs

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable {t u : CTm T Γ ξ l (.lab k)} {L : LTyR T.parts Γ l} {N : LTyR T.parts Γ k}

private theorem names (a : (I.env Γ × I.lab k) × Obs) : supp (𝔸 := A) a = supp a.1.1 ∪ supp a.1.2 := by
  obtain ⟨⟨γ, e⟩, o⟩ := a
  rw [supp_prod, supp_prod, Obs.supp_eq, Finset.union_empty]

/-- The hole tests exactly the original label triple, at every incoming value. -/
theorem valid_iff : Pool.Fill.HasRuns I.Mt T.sem (ty L N) ∅ (fill t) ↔ (scRuns T).ValidLab L t N := by
  constructor
  · intro h γ e q mem D env own
    exact h.2 .unit ((γ, e), q.2) D q.1 (Finset.empty_subset _)
      ((names (I := I) (Γ := Γ) (k := k) ((γ, e), q.2)).symm ▸ env) own mem
  · exact fun h => ⟨supports t, fun _ a D p _ env own mem =>
      h a.1.1 a.1.2 (p, a.2) mem D (names a ▸ env) own⟩

/-- Comparison of the fillings imposes exactly the pointwise label order. -/
theorem le_iff : Pool.Fill.LeR I.Mt T.sem (ty L N) ∅ (fill t) (fill u) ↔ LabLe t u N := by
  constructor
  · intro h γ e q mem D env own
    exact h .unit ((γ, e), q.2) D q.1 (Finset.empty_subset _)
      ((names (I := I) (Γ := Γ) (k := k) ((γ, e), q.2)).symm ▸ env) own mem
  · exact fun h _ a D p _ env own mem => h a.1.1 a.1.2 (p, a.2) mem D (names a ▸ env) own

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

/-- Compare the whole program at its given return and stop posts. -/
theorem holed (eq : PoolRelRuns.Lab L t u N) {X : Type} [Nominal A X]
    {Φ : Pool.Fill A I.sig T.Fml (holes I Γ k l) → T.Tr X}
    {Q : Finset A → Set (X × Part A W T.Fml)} {Sp : Finset A → Set (Part A W T.Fml)}
    {D : Finset A} {p : Part A W T.Fml} (h : Pool.HoledRuns I.Mt T.sem (ty L N) Φ Q Sp D p) :
    PoolRelRuns T Q Sp D (Φ (fill t)) (Φ (fill u)) p := by
  have hm := Model.mt_persAct hl hw
  have equiv := Model.mt_equivariant he
  have fresh := Model.mt_noInvent hi hw
  have ht := valid_iff.mpr eq.valid
  have hu := valid_iff.mpr eq.symm.valid
  exact ⟨h.validRuns hw hm equiv fresh T.sem_smul ht (Finset.empty_subset _),
    h.validRuns hw hm equiv fresh T.sem_smul hu (Finset.empty_subset _),
    h.leR_runs hw hm equiv fresh T.sem_smul ht hu (le_iff.mpr eq.le) (Finset.empty_subset _),
    h.leR_runs hw hm equiv fresh T.sem_smul hu ht (le_iff.mpr eq.symm.le) (Finset.empty_subset _)⟩

end SSA.RunEffects.Judgment.Label.Proofs
