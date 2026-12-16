module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Assn.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.Assn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Assn.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]

namespace Assn

variable {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S}

@[ext]
theorem ext {P Q : Assn I Γ} (h : ∀ γ, P.sat γ = Q.sat γ) : P = Q :=
  proof_ext h

/-- `⟦P⟧_γ` is supported by the names of `γ`. -/
theorem supports (P : Assn I Γ) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (P.sat γ) := fun π hπ => by
  rw [← P.sat_smul, smul_eq_of_fixes_supp hπ]

theorem mem_ceil {P : Assn I Γ} {γ : I.env Γ} {w : W} :
    w ∈ P.ceil.sat γ ↔ (P.sat γ).Nonempty := Iff.rfl

theorem isPure_top : (top : Assn I Γ).IsPure := fun _ _ _ h => h

theorem isPure_ceil (P : Assn I Γ) : P.ceil.IsPure := fun _ _ _ h => h

theorem entails_ceil (P : Assn I Γ) : P.Entails P.ceil := fun _ w h => ⟨w, h⟩

/-- `⌈P⌉` is the least pure assertion that `P` entails. -/
theorem IsPure.ceil_entails {Φ P : Assn I Γ} (hΦ : Φ.IsPure) (h : P.Entails Φ) :
    P.ceil.Entails Φ := fun γ w ⟨w', hw'⟩ => hΦ γ w' w (h γ hw')

theorem Entails.ceil {P Q : Assn I Γ} (h : P.Entails Q) : P.ceil.Entails Q.ceil :=
  fun γ _ ⟨w, hw⟩ => ⟨w, h γ hw⟩

/-- A precondition with a pure assertion that the assertion `X` entails, from the one with `⌈X⌉`. -/
theorem IsPure.and_ceil_entails {Φ X P : Assn I Γ} (hΦ : Φ.IsPure) (h : X.Entails Φ) :
    (P.and X.ceil).Entails (P.and Φ) := fun γ _ hw => ⟨hw.1, hΦ.ceil_entails h γ hw.2⟩

theorem fam_smul {A : S.Ty} (P : Assn I (A :: Γ)) (π : FinPerm 𝔸) (γ : I.env Γ) :
    π • P.fam γ = P.fam (π • γ) :=
  proof_fam_smul P π γ

theorem supp_fam {A : S.Ty} (P : Assn I (A :: Γ)) (γ : I.env Γ) :
    supp (𝔸 := 𝔸) (P.fam γ) ⊆ supp γ :=
  supp_subset fun π hπ => by rw [fam_smul, smul_eq_of_fixes_supp hπ]

end Assn

namespace LTyR

variable {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S}

/-- The effect at an exit does not depend on the argument of the label. -/
theorem fx_smul (π : FinPerm 𝔸) : {l : S.LTy} → (L : LTyR I Γ l) → (e : I.lab l) →
    L.fx (π • e) = L.fx e :=
  @proof_fx_smul 𝔸 _ _ S 𝒟 W _ I Γ π

/-- The effects of the exits are invariant: the hypothesis of the laws of `HoldsL`. -/
theorem fx_inv {l : S.LTy} (L : LTyR I Γ l) (π : FinPerm 𝔸) (e : I.lab l) :
    L.fx (π • e) = L.fx e :=
  fx_smul π L e

theorem fx_prod {l m : S.LTy} (L : LTyR I Γ l) (M : LTyR I Γ m) :
    (LTyR.prod L M).fx = Sum.elim L.fx M.fx := by
  funext e
  cases e <;> rfl

theorem at_smul_mem (π : FinPerm 𝔸) : {l : S.LTy} → (L : LTyR I Γ l) → (γ : I.env Γ) →
    (e : I.lab l) → (w : W) → w ∈ L.at γ e → π • w ∈ L.at (π • γ) (π • e) :=
  @proof_at_smul_mem 𝔸 _ _ S 𝒟 W _ I Γ π

/-- `⟦L⟧_γ` is supported by the names of `γ`. -/
theorem supports_post {l : S.LTy} (L : LTyR I Γ l) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (L.post γ) :=
  supports_set fun π hπ q hq => by
    have := at_smul_mem π L γ q.1 q.2 hq
    rwa [smul_eq_of_fixes_supp hπ] at this

theorem at_map {Δ : Ctx S} (f : I.env Δ → I.env Γ)
    (hf : ∀ (π : FinPerm 𝔸) δ, f (π • δ) = π • f δ) : {l : S.LTy} → (L : LTyR I Γ l) →
    (δ : I.env Δ) → (e : I.lab l) → (L.map f hf).at δ e = L.at (f δ) e :=
  @proof_at_map 𝔸 _ _ S 𝒟 W _ I Γ Δ f hf

theorem fx_map {Δ : Ctx S} (f : I.env Δ → I.env Γ)
    (hf : ∀ (π : FinPerm 𝔸) δ, f (π • δ) = π • f δ) : {l : S.LTy} → (L : LTyR I Γ l) →
    (L.map f hf).fx = L.fx :=
  @proof_fx_map 𝔸 _ _ S 𝒟 W _ I Γ Δ f hf

theorem post_wk {A : S.Ty} {l : S.LTy} (L : LTyR I Γ l) (γ : I.env (A :: Γ)) :
    (L.wk (A := A)).post γ = L.post γ.1 :=
  proof_post_wk L γ

theorem at_wk {A : S.Ty} {l : S.LTy} (L : LTyR I Γ l) (γ : I.env (A :: Γ)) (e : I.lab l) :
    (L.wk (A := A)).at γ e = L.at γ.1 e :=
  at_map _ _ L γ e

theorem fx_wk {A : S.Ty} {l : S.LTy} (L : LTyR I Γ l) : (L.wk (A := A)).fx = L.fx :=
  fx_map _ _ L

theorem at_ex {A : S.Ty} : {l : S.LTy} → (L : LTyR I (A :: Γ) l) → (γ : I.env Γ) →
    (e : I.lab l) → L.ex.at γ e = {w | ∃ a : I.ty A, w ∈ L.at (γ, a) e} :=
  @proof_at_ex 𝔸 _ _ S 𝒟 W _ I Γ A

theorem fx_ex {A : S.Ty} : {l : S.LTy} → (L : LTyR I (A :: Γ) l) → L.ex.fx = L.fx :=
  @proof_fx_ex 𝔸 _ _ S 𝒟 W _ I Γ A

theorem at_star : {l : S.LTy} → (L : LTyR I Γ l) → (F : Assn I Γ) → (γ : I.env Γ) →
    (e : I.lab l) → (L.star F).at γ e = SepAlg.star (L.at γ e) (F.sat γ) :=
  @proof_at_star 𝔸 _ _ S 𝒟 W _ I Γ

theorem at_and : {l : S.LTy} → (L : LTyR I Γ l) → (F : Assn I Γ) → (γ : I.env Γ) →
    (e : I.lab l) → (L.and F).at γ e = L.at γ e ∩ F.sat γ :=
  @proof_at_and 𝔸 _ _ S 𝒟 W _ I Γ

theorem at_meet : {l : S.LTy} → (L M : LTyR I Γ l) → (γ : I.env Γ) →
    (e : I.lab l) → (L.meet M).at γ e = L.at γ e ∪ M.at γ e :=
  @proof_at_meet 𝔸 _ _ S 𝒟 W _ I Γ

theorem at_seq : {l : S.LTy} → (L : LTyR I Γ l) → (δ : Fx) → (γ : I.env Γ) → (e : I.lab l) →
    (L.seq δ).at γ e = L.at γ e :=
  @proof_at_seq 𝔸 _ _ S 𝒟 W _ I Γ

theorem at_set : {l : S.LTy} → (L : LTyR I Γ l) → (δ : Fx) → (γ : I.env Γ) → (e : I.lab l) →
    (L.set δ).at γ e = L.at γ e :=
  @proof_at_set 𝔸 _ _ S 𝒟 W _ I Γ

theorem fx_star : {l : S.LTy} → (L : LTyR I Γ l) → (F : Assn I Γ) → (L.star F).fx = L.fx :=
  @proof_fx_star 𝔸 _ _ S 𝒟 W _ I Γ

theorem fx_and : {l : S.LTy} → (L : LTyR I Γ l) → (F : Assn I Γ) → (L.and F).fx = L.fx :=
  @proof_fx_and 𝔸 _ _ S 𝒟 W _ I Γ

theorem fx_meet : {l : S.LTy} → (L M : LTyR I Γ l) → (e : I.lab l) →
    (L.meet M).fx e = (L.fx e).both (M.fx e) :=
  @proof_fx_meet 𝔸 _ _ S 𝒟 W _ I Γ

theorem fx_seq : {l : S.LTy} → (L : LTyR I Γ l) → (δ : Fx) →
    (L.seq δ).fx = fun e => (L.fx e).both δ :=
  @proof_fx_seq 𝔸 _ _ S 𝒟 W _ I Γ

theorem fx_set : {l : S.LTy} → (L : LTyR I Γ l) → (δ : Fx) → (L.set δ).fx = fun _ => δ :=
  @proof_fx_set 𝔸 _ _ S 𝒟 W _ I Γ

theorem fx_seq_apply {l : S.LTy} (L : LTyR I Γ l) (δ : Fx) (e : I.lab l) :
    (L.seq δ).fx e = (L.fx e).both δ :=
  congrFun (fx_seq L δ) e

theorem fx_set_apply {l : S.LTy} (L : LTyR I Γ l) (δ : Fx) (e : I.lab l) : (L.set δ).fx e = δ :=
  congrFun (fx_set L δ) e

theorem set_star : {l : S.LTy} → (L : LTyR I Γ l) → (F : Assn I Γ) → (δ : Fx) →
    (L.star F).set δ = (L.set δ).star F :=
  @proof_set_star 𝔸 _ _ S 𝒟 W _ I Γ

theorem set_seq : {l : S.LTy} → (L : LTyR I Γ l) → (δ δ' : Fx) → (L.seq δ).set δ' = L.set δ' :=
  @proof_set_seq 𝔸 _ _ S 𝒟 W _ I Γ

theorem set_set : {l : S.LTy} → (L : LTyR I Γ l) → (δ δ' : Fx) → (L.set δ).set δ' = L.set δ' :=
  @proof_set_set 𝔸 _ _ S 𝒟 W _ I Γ

theorem post_star {l : S.LTy} (L : LTyR I Γ l) (F : Assn I Γ) (γ : I.env Γ) :
    (L.star F).post γ = SepAlg.starPost (L.post γ) (F.sat γ) :=
  proof_post_star L F γ

theorem post_prod {l m : S.LTy} (L : LTyR I Γ l) (M : LTyR I Γ m) (γ : I.env Γ) :
    (LTyR.prod L M).post γ = sumPost (L.post γ) (M.post γ) := by
  ext ⟨e, w⟩
  cases e <;> rfl

theorem post_seq {l : S.LTy} (L : LTyR I Γ l) (δ : Fx) (γ : I.env Γ) :
    (L.seq δ).post γ = L.post γ :=
  proof_post_seq L δ γ

theorem post_set {l : S.LTy} (L : LTyR I Γ l) (δ : Fx) (γ : I.env Γ) :
    (L.set δ).post γ = L.post γ :=
  proof_post_set L δ γ

/-- Label types that differ only in their effects have the same postcondition. -/
theorem post_eq_of_set_eq {l : S.LTy} {L L' : LTyR I Γ l} {δ : Fx} (h : L.set δ = L'.set δ)
    (γ : I.env Γ) : L.post γ = L'.post γ := by
  rw [← post_set L δ, h, post_set]

/-- Label types that differ only in their effects have the same assertions. -/
theorem at_eq_of_set_eq {l : S.LTy} {L L' : LTyR I Γ l} {δ : Fx} (h : L.set δ = L'.set δ)
    (γ : I.env Γ) (e : I.lab l) : L.at γ e = L'.at γ e := by
  rw [← at_set L δ, h, at_set]

theorem Sub.refl {l : S.LTy} (L : LTyR I Γ l) : L.Sub L :=
  ⟨fun _ _ => subset_rfl, fun _ _ _ => Fx.le_refl _⟩

/-- Subtyping with the effects left out. -/
theorem Sub.set {l : S.LTy} {L M : LTyR I Γ l} (h : L.Sub M) (δ : Fx) :
    (L.set δ).Sub (M.set δ) :=
  ⟨fun γ e => by rw [at_set, at_set]; exact h.1 γ e, fun _ e _ => by
    rw [fx_set_apply, fx_set_apply]
    exact Fx.le_refl _⟩

/-- `L ≤ L · δ` -/
theorem sub_seq {l : S.LTy} (L : LTyR I Γ l) (δ : Fx) : L.Sub (L.seq δ) :=
  ⟨fun γ e => by rw [at_seq], fun _ e _ => by
    rw [fx_seq_apply]
    exact Fx.both_le_left _ _⟩

/-- `L ≤ L°`: the effects can be left out. -/
theorem sub_set_none {l : S.LTy} (L : LTyR I Γ l) : L.Sub (L.set Fx.none) :=
  ⟨fun γ e => by rw [at_set], fun _ e _ => by
    rw [fx_set_apply]
    exact Fx.le_none _⟩

/-- `L^1 ≤ L` -/
theorem set_one_sub {l : S.LTy} (L : LTyR I Γ l) : (L.set Fx.one).Sub L :=
  ⟨fun γ e => by rw [at_set], fun _ e _ => by
    rw [fx_set_apply]
    exact Fx.one_le _⟩

end LTyR

end Ref

end SSA.Designated
