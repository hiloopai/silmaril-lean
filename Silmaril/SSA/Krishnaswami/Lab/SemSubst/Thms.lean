module

public import Silmaril.SSA.Krishnaswami.Iter.SemSubst.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sem.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Lab.SemSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/SemSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_lab: substitution lemmas (proofs.md §3.3, §6.9(b))

* `interpL_ren`, `interpL_subst`: renaming and substitution of values are reindexing (Lemma S).
* `interpL_ssubst`: substitution for the stoup is sequencing, `⟦u[θ/k]⟧ = ⟦u⟧ ▷ ⟦θ⟧`.
* `Pure.interpL_pure`: a pure label term or region denotes a pure computation.
-/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [-simp] MonoidalCategory.comp_whiskerRight MonoidalCategory.whisker_assoc

attribute [local simp] comp_lift_assoc comp_toUnit whisker_exchange whisker_exchange_assoc
  whiskerRight_comp_whiskerRight whiskerRight_comp_whiskerRight_assoc

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)

/-- Lemma S for renamings of value variables. -/
theorem interpL_ren {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (ρ : Ren Γ Δ) (u : LTm S Γ L P) :
    I.interpL (u.ren ρ) = I.lreidx (I.ren ρ) P (I.interpL u) :=
  proof_interpL_ren I ρ u

/-- Lemma S for substitutions of values. -/
theorem interpL_subst {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} (σ : Subst Γ Δ) (u : LTm S Γ L P) :
    I.interpL (u.subst σ) = I.lreidx (I.subst σ) P (I.interpL u) :=
  proof_interpL_subst I σ u

/-- Substitution for the stoup is sequencing: `⟦u[θ/k]⟧ = ⟦u⟧ ▷ ⟦θ⟧` (proofs.md §6.9(b)). -/
theorem interpL_ssubst {Γ : Ctx S} {L₀ L : S.LTy} {P : S.CTy} (u : LTm S Γ L P)
    (θ : Lbl S Γ L₀ L) :
    I.interpL (u.ssubst θ) = I.sbind P (I.interpL u) (I.interpL θ) :=
  proof_interpL_ssubst I u θ

end Interp

end SSA
