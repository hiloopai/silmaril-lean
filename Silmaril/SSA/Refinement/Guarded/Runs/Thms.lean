module

public import Silmaril.SSA.Refinement.Guarded.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
import Silmaril.Proofs.SSA.Refinement.Guarded.Runs

/-!
# Interpreted equations and Krishnaswami’s order on runs

R0 in `SC/Thread/PoolLeR` at `1df3cb17934d33043540b19d20eeca6dc938c1b3`.

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

variable {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c d : T.Tr X}
  {p : Part 𝔸 W T.Fml}

/-- When both trees satisfy the post, the comparison is precisely R0.
Only the stop post must grow for the universal return triples. -/
theorem rel_iff (hSp : Monotone Sp) : Rel T Q Sp D c d p ↔
    I.Mt.SafeDRev T.sem Q Sp D c p ∧ I.Mt.SafeDRev T.sem Q Sp D d p ∧
    Pool.EquivR I.Mt T.sem Sp D c d p :=
  Proofs.rel_iff hSp

/-- For growing posts, both run triples also retain the original return guarantee. -/
theorem Rel.runs (h : Rel T Q Sp D c d p) (hQ : Monotone Q) (hSp : Monotone Sp) :
    Pool.ValidRuns I.Mt T.sem Q Sp D c p ∧ Pool.ValidRuns I.Mt T.sem Q Sp D d p ∧
      Pool.EquivR I.Mt T.sem Sp D c d p :=
  ⟨h.1.validRuns (fun _ _ e => hQ e) (fun _ _ e => hSp e),
    h.2.1.validRuns (fun _ _ e => hQ e) (fun _ _ e => hSp e), ((rel_iff hSp).mp h).2.2⟩

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  (H : Conditions I) (inputs : Inputs Sg 𝓔 Ax)
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

include H inputs

/-- The source order on runs, with both directions and both run-validity fields. -/
theorem Equation.region_runs {P : CAssn T Γ} {x y : CTm T Γ ξ l .reg}
    (h : Equation Sg 𝓔 Ax (.reg L x y P)) :
    ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.EquivRet I.Mt T.sem D (x.den γ) (y.den γ) q.1 :=
  fun γ q hq D hD hp => ((rel_iff monotone_const).mp (h.sound H inputs γ q hq D hD hp)).2.2

theorem Equation.label_runs {M : LTyR T.parts Γ k} {s t : CTm T Γ ξ l (.lab k)}
    (h : Equation Sg 𝓔 Ax (.lab L s t M)) :
    ∀ γ a, ∀ q ∈ M.at γ a, ∀ D : Finset 𝔸, supp γ ∪ supp a ⊆ D → supp q.1 ⊆ D →
      Pool.EquivRet I.Mt T.sem D (s.den γ a) (t.den γ a) q.1 :=
  fun γ a q hq D hD hp => ((rel_iff monotone_const).mp (h.sound H inputs γ a q hq D hD hp)).2.2

end Ref.Guarded

end SSA.Interpreted
