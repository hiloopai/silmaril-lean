module

public import Silmaril.SSA.BaseRuleRepair.Records.Thms

/-!
# Replacement and records with name-free arguments

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.1, 4.11 and proof §1.9.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair.Proofs

open Ref Nom BaseStructure

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k j : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}
  {A : S.Ty} {B : LTyR I (A :: Γ) k}

private theorem reindex {Δ : Ctx S} (g : EffectSubst E) (d : TypedEquation Sg E L t u M)
    (σ : Subst Γ Δ) (hs : ∀ δ : I.env Δ, supp (𝔸 := 𝔸) (I.substEnv σ δ) = supp δ) :
    TypedEquation Sg E (L.substS σ) (t.subst σ) (u.subst σ) (M.substS σ) := by
  refine ⟨?_, ?_, der_subst g d.equation σ hs⟩
  · simpa only [BaseStructure.subst, subst_set] using der_subst g d.left σ hs
  · simpa only [BaseStructure.subst, subst_set] using der_subst g d.right σ hs

private theorem support {C : S.Ty} (h : ∀ a : I.ty C, supp (𝔸 := 𝔸) a = ∅) :
    Admissible I (fun _ => True) (Subst.wk (Γ := Γ) (A := C)) := by
  rintro _ ⟨γ, c⟩
  rw [Model.substEnv_wk, supp_cons, h, Finset.union_empty]

private theorem add (g : EffectSubst E) (d : TypedEquation Sg E L t u M) (C : S.Ty)
    (h : ∀ a : I.ty C, supp (𝔸 := 𝔸) a = ∅) :
    TypedEquation Sg E (L.wk (A := C)) t.wk u.wk M.wk := by
  have f := reindex g d (Subst.ofRen (Ren.wk (A := C))) (support h trivial)
  simpa only [LTyR.substS_ofRen, ← LTyR.wk_eq_ren, ← wk_eq_subst] using f

/-- Allow every base rule including arbitrary nested replacement when
the entry arguments carry no names. The environment can carry names. -/
theorem meet_supported (g : EffectSubst E) (free : ∀ C ∈ arguments k, ∀ a : I.ty C, supp (𝔸 := 𝔸) a = ∅)
    (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u N) :
    TypedEquation Sg E L t u (M.meet N) := by
  exact meet_entries d e (fun C z => add g d C (free C z)) (fun C z => add g e C (free C z))

/-- Existential equality with unrestricted derivations and name-free
entry arguments. There is no support restriction on the witness. -/
theorem ex_supported (g : EffectSubst E) (free : ∀ C ∈ arguments k, ∀ a : I.ty C, supp (𝔸 := 𝔸) a = ∅)
    (d : TypedEquation Sg E L.wk t.wk u.wk B) :
    TypedEquation Sg E L t u B.ex := by
  apply ex_entries g d
  intro C z
  let σ := Subst.ofRen (Ren.wk (Γ := Γ) (A := C))
  have p := reindex g d σ.lift (admissible_lift (support (free C z)) trivial)
  change TypedEquation Sg E _ _ _ (B.substS σ.lift)
  simpa only [LTyR.substS_wk, subst_wk, σ, LTyR.substS_ofRen, ← LTyR.wk_eq_ren, ← wk_eq_subst] using p

end SSA.BaseRuleRepair.Proofs
