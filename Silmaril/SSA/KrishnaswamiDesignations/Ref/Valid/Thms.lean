module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Valid.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.Valid

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Valid.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S}

variable {I : Model 𝔸 𝒟 W}

section Rules

variable {m : Mode} {ε ε' : Fx} {l k k' : S.LTy} {L : LTyR I♭ Γ l}

/-- A label term at `M°`: its typing with the effects left out. -/
theorem validLab_none_iff {M : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)} :
    ValidLab .part L t (M.set Fx.none) ↔ TypLab L t M :=
  proof_validLab_none_iff

/-- The typing of a region does not depend on the effects of the stoup. -/
theorem typReg_congr {L' : LTyR I♭ Γ l} {δ : Fx} (hL : L.set δ = L'.set δ) {P : Assn I♭ Γ}
    {r : RTm I♭ Γ l .reg} : TypReg L r P ↔ TypReg L' r P := by
  simp only [TypReg, LTyR.post_eq_of_set_eq hL]

/-- The typing `⊨ t : M°` does not depend on the effects of the stoup or of `M`. -/
theorem typLab_congr {L' : LTyR I♭ Γ l} {M M' : LTyR I♭ Γ k} {δ δ' : Fx} (hL : L.set δ = L'.set δ)
    (hM : M.set δ' = M'.set δ') {t : RTm I♭ Γ l (.lab k)} : TypLab L t M ↔ TypLab L' t M' := by
  simp only [TypLab, LTyR.post_eq_of_set_eq hL, LTyR.at_eq_of_set_eq hM]

theorem typReg_set_iff (δ : Fx) {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} :
    TypReg (L.set δ) r P ↔ TypReg L r P :=
  typReg_congr (δ := δ) (LTyR.set_set L δ δ)

theorem typLab_set_iff (δ δ' : Fx) {M : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)} :
    TypLab (L.set δ) t (M.set δ') ↔ TypLab L t M :=
  typLab_congr (δ := δ) (δ' := δ') (LTyR.set_set L δ δ) (LTyR.set_set M δ' δ')

/-- An equation does not depend on the effects of the stoup (note 1.4, 5.6): the typing of a
region at the effect with no predicate. -/
theorem validReg_none_set_iff (δ : Fx) {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} :
    ValidReg .part (L.set δ) r P Fx.none ↔ ValidReg .part L r P Fx.none := by
  rw [validReg_none_iff, validReg_none_iff, typReg_set_iff]

/-- An equation does not depend on the effects of the stoup (note 1.4, 5.6): the typing of a
label term at `M°`. -/
theorem validLab_none_set_iff (δ : Fx) {M : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)} :
    ValidLab .part (L.set δ) t (M.set Fx.none) ↔ ValidLab .part L t (M.set Fx.none) := by
  rw [validLab_none_iff, validLab_none_iff]
  exact typLab_congr (δ := δ) (δ' := Fx.none) (LTyR.set_set L δ δ) rfl

/-- At exits with the effect `1`, the effect is that of the region alone: the judgement of
theory 6.1 (note 3.9). -/
theorem validReg_one_iff {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} :
    ValidReg m (L.set Fx.one) r P ε ↔
      ∀ γ, I.M.Holds m ε (supp γ) (r.den γ) (P.sat γ) (L.post γ) := by
  simp only [ValidReg, LTyR.fx_set, LTyR.post_set, Machine.holdsL_one_iff]

/-- `Γ | k : L^1 ⊨ᵐ t : M^ε` is the judgement of theory 6.1 for a label term with the effect `ε`
(note 3.9). -/
theorem validLab_one_iff {M : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)} :
    ValidLab m (L.set Fx.one) t (M.set ε) ↔
      ∀ γ e, I.M.Holds m ε (supp γ ∪ supp e) (t.den γ e) (M.at γ e) (L.post γ) := by
  simp only [ValidLab, LTyR.fx_set, LTyR.post_set, LTyR.at_set, Machine.holdsL_one_iff]

/-! ### Rules that need nothing of the model -/

theorem ValidLab.fst {M₁ : LTyR I♭ Γ k} {M₂ : LTyR I♭ Γ k'} {t : RTm I♭ Γ l (.lab (.prod k k'))}
    (h : ValidLab m L t (.prod M₁ M₂)) : ValidLab m L (.fst t) M₁ :=
  ValidLab.proof_fst h

theorem ValidLab.snd {M₁ : LTyR I♭ Γ k} {M₂ : LTyR I♭ Γ k'} {t : RTm I♭ Γ l (.lab (.prod k k'))}
    (h : ValidLab m L t (.prod M₁ M₂)) : ValidLab m L (.snd t) M₂ :=
  ValidLab.proof_snd h

theorem ValidLab.pair {M₁ : LTyR I♭ Γ k} {M₂ : LTyR I♭ Γ k'} {t : RTm I♭ Γ l (.lab k)}
    {s : RTm I♭ Γ l (.lab k')} (ht : ValidLab m L t M₁) (hs : ValidLab m L s M₂) :
    ValidLab m L (.pair t s) (.prod M₁ M₂) :=
  ValidLab.proof_pair ht hs

theorem ValidLab.top : ValidLab m L .top .top := fun _ e => e.elim

/-- ⇒-intro: the effect of the label is that of its block. -/
theorem ValidLab.lam {A : S.Ty} {P : Assn I♭ (A :: Γ)} {r : RTm I♭ (A :: Γ) l .reg}
    (h : ValidReg m L.wk r P ε) : ValidLab m L (.lam r) (.arr A P ε) :=
  ValidLab.proof_lam h

/-- jump: the effect of the region is that of the label. -/
theorem ValidReg.app {A : S.Ty} {P : Assn I♭ (A :: Γ)} {t : RTm I♭ Γ l (.lab (.arr A))}
    (h : ValidLab m L t (.arr A P ε)) (v : Tm S .pure Γ A) :
    ValidReg m L (.app t v) (P.subst v) ε :=
  ValidReg.proof_app h v

theorem ValidReg.let_ {A : S.Ty} {P : Assn I♭ Γ} {v : Tm S .pure Γ A} {r : RTm I♭ (A :: Γ) l .reg}
    (h : ValidReg m L.wk r (P.wk.and (Assn.eqTop v)) ε) : ValidReg m L (.let_ v r) P ε :=
  ValidReg.proof_let_ h

theorem ValidReg.letpair {A B : S.Ty} {P : Assn I♭ Γ} {v : Tm S .pure Γ (.prod A B)}
    {r : RTm I♭ (B :: A :: Γ) l .reg}
    (h : ValidReg m L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) ε) :
    ValidReg m L (.letpair v r) P ε :=
  ValidReg.proof_letpair h

theorem ValidReg.case {A B : S.Ty} {P : Assn I♭ Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : RTm I♭ (A :: Γ) l .reg} {r₂ : RTm I♭ (B :: Γ) l .reg}
    (h₁ : ValidReg m L.wk r₁ (P.wk.and (Assn.inlTop v)) ε)
    (h₂ : ValidReg m L.wk r₂ (P.wk.and (Assn.inrTop v)) ε') :
    ValidReg m L (.case v r₁ r₂) P (ε.both ε') :=
  ValidReg.proof_case h₁ h₂

theorem ValidReg.abort {P : Assn I♭ Γ} (v : Tm S .pure Γ .zero) :
    ValidReg m L (.abort v) P ε := fun γ => (I.val v γ).elim

theorem holdsL_empty {X : Type} [Nominal 𝔸 X] (c : I.T X) (Q : Set (X × W)) (D₀ : Finset 𝔸)
    (e : X → Fx) : I.M.HoldsL m ε D₀ c ∅ Q e :=
  proof_holdsL_empty c Q D₀ e

/-- sub: a stronger assertion at a label, and an effect with fewer predicates.  At an exit whose
assertion has no state nothing is asked. -/
theorem ValidLab.sub {M M' : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)} (h : ValidLab m L t M)
    (hM : M.Sub M') : ValidLab m L t M' :=
  ValidLab.proof_sub h hM

/-- meet: a label of `M ⊓ M'` does what either does. -/
theorem ValidLab.meet {M M' : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)} (h : ValidLab m L t M)
    (h' : ValidLab m L t M') : ValidLab m L t (M.meet M') :=
  ValidLab.proof_meet h h'

theorem ValidReg.or {P P' : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} (h : ValidReg m L r P ε)
    (h' : ValidReg m L r P' ε) : ValidReg m L r (P.or P') ε :=
  ValidReg.proof_or h h'

/-- The rule `⊥`. -/
theorem ValidReg.bot {r : RTm I♭ Γ l .reg}
    (hT : ∀ γ, I.M.HoldsL m ε (supp γ) (r.den γ) ∅ (L.post γ) L.fx) : ValidReg m L r .bot ε := hT

theorem ValidReg.subEffect {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} (h : ValidReg m L r P ε)
    (hle : ε.le ε') : ValidReg m L r P ε' := fun γ => (h γ).sub hle

theorem ValidLab.forget {M : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)} (h : ValidLab m L t M) :
    ValidLab .part L t M := fun γ e => (h γ e).forget

theorem ValidReg.forget {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} (h : ValidReg m L r P ε) :
    ValidReg .part L r P ε := fun γ => (h γ).forget

/-- The typing of a region, for an equation. -/
theorem ValidReg.none {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} (h : ValidReg m L r P ε) :
    ValidReg .part L r P Fx.none :=
  h.forget.subEffect (Fx.le_none _)

/-- The typing of a label term with its effects left out, for an equation. -/
theorem ValidLab.none {M : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)} (h : ValidLab m L t M) :
    ValidLab .part L t (M.set Fx.none) :=
  h.forget.sub (LTyR.sub_set_none M)

/-- then, for a region: what is done after the exits is put after the effect. -/
theorem ValidReg.seq {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} (h : ValidReg m L r P ε) (δ : Fx) :
    ValidReg m (L.seq δ) r P (ε.both δ) :=
  ValidReg.proof_seq h δ

/-- then, for a label term. -/
theorem ValidLab.seq {M : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)} (h : ValidLab m L t M) (δ : Fx) :
    ValidLab m (L.seq δ) t (M.seq δ) := fun γ e => by
  rw [LTyR.post_seq, LTyR.fx_seq L, LTyR.fx_seq_apply, LTyR.at_seq]
  exact (h γ e).seq δ

/-! ### Rules that use the requirements on the model -/

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

/-- stoup-var: the effect of a label of `k` is its effect in `L`. -/
theorem ValidLab.stoup (m : Mode) (L : LTyR I♭ Γ l) : ValidLab m L .stoup L :=
  fun γ _ => Machine.HoldsL.ret m _ (L.supports_post γ) L.fx_inv Finset.subset_union_right
    (fun _ hh => hh) (Fx.le_refl _)

theorem ValidReg.conseq {P P' : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} (h : ValidReg m L r P ε)
    (hP : P'.Entails P) : ValidReg m L r P' ε := fun γ => (h γ).mono (hP γ)

include hE hI hW1

omit hI hW1 in
theorem ValidReg.narrow {L' : LTyR I♭ Γ l} {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg}
    (h : ValidReg m L r P ε) (hL : L'.Sub L) : ValidReg m L' r P ε :=
  ValidReg.proof_narrow hE h hL

omit hI hW1 in
theorem ValidLab.narrow {L' : LTyR I♭ Γ l} {M : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)}
    (h : ValidLab m L t M) (hL : L'.Sub L) : ValidLab m L' t M :=
  ValidLab.proof_narrow hE h hL

omit hE hI in
theorem ValidReg.frame {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} (h : ValidReg m L r P ε)
    (F : Assn I♭ Γ) : ValidReg m (L.star F) r (P.star F) ε := fun γ => by
  rw [LTyR.post_star, LTyR.fx_star]
  exact (h γ).frame hW1 (L.supports_post γ) (F.supports γ) L.fx_inv

omit hE hI in
theorem ValidLab.frame {M : LTyR I♭ Γ k} {t : RTm I♭ Γ l (.lab k)} (h : ValidLab m L t M)
    (F : Assn I♭ Γ) : ValidLab m (L.star F) t (M.star F) := fun γ e => by
  rw [LTyR.post_star, LTyR.at_star, LTyR.fx_star, LTyR.fx_star]
  exact (h γ e).frame hW1 (L.supports_post γ) (F.supports γ) L.fx_inv

/-- stoup-let: the region keeps its effect, which is read from `M` at the exits. -/
theorem ValidReg.slet {M : LTyR I♭ Γ k} {P : Assn I♭ Γ} {t : RTm I♭ Γ l (.lab k)}
    {r : RTm I♭ Γ k .reg} (ht : ValidLab m L t M) (hr : ValidReg m M r P ε) :
    ValidReg m L (.slet t r) P ε :=
  ValidReg.proof_slet hE hI hW1 ht hr

theorem ValidLab.slet {M : LTyR I♭ Γ k} {K : LTyR I♭ Γ k'} {t : RTm I♭ Γ l (.lab k)}
    {s : RTm I♭ Γ k (.lab k')} (ht : ValidLab m L t M) (hs : ValidLab m M s K) :
    ValidLab m L (.slet t s) K :=
  ValidLab.proof_slet hE hI hW1 ht hs

/-- fix: the effect of a label of the loop is in `M`, and the body is checked against `M`
assuming `M`. -/
theorem ValidLab.fix {K : LTyR I♭ Γ k} {M : LTyR I♭ Γ k'} {s : RTm I♭ Γ l (.lab k)}
    {t : RTm I♭ Γ (.prod k k') (.lab k')} (hs : ValidLab .part L s K)
    (ht : ValidLab .part (.prod K M) t M) :
    ValidLab .part L (.fix s t) M :=
  ValidLab.proof_fix hE hI hW1 hs ht

omit hI in
theorem ValidReg.eqEffect {ε₀ : Fx} {P : Assn I♭ Γ} {r r' : RTm I♭ Γ l .reg}
    (h : ValidReg m L r P ε₀) (hA : AgreeReg r r' P) (h' : ValidReg .part L r' P ε) :
    ValidReg m L r P ε := fun γ =>
  (h γ).of_agree (Machine.withGhost_equivariant hE) hW1
    (hA γ) (h' γ)

omit hI in
/-- eq-effect for a label term.  `M₀` is `M` with other effects. -/
theorem ValidLab.eqEffect {M₀ M : LTyR I♭ Γ k} {t t' : RTm I♭ Γ l (.lab k)}
    (h : ValidLab m L t M₀) (hM : M₀.set Fx.none = M.set Fx.none) (hA : AgreeLab t t' M)
    (h' : ValidLab .part L t' M) : ValidLab m L t M :=
  ValidLab.proof_eqEffect hE hW1 h hM hA h'

omit hI in
/-- ro-inv, with what is done after the exits. -/
theorem ValidReg.roInv {P : Assn I♭ Γ} {r : RTm I♭ Γ l .reg} (h : ValidReg m L r P ε)
    (hro : ε.ro) (F' F : Assn I♭ Γ) (δ : Fx) :
    ValidReg m (((L.and F').star F).seq δ) r ((P.and F').star F) (ε.both δ) :=
  ValidReg.proof_roInv hE hW1 h hro F' F δ

end Rules

end Ref

end SSA.Designated
