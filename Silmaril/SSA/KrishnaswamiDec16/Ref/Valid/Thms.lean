module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Valid.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.Valid

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Valid.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

section Rules

variable {m : Mode} {ε ε' : Fx} {l k k' : S.LTy} {L : LTyRD16 I Γ l}

/-- A label term at `M°`: its typing with the effects left out. -/
theorem validLab_none_iffD16 {M : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)} :
    ValidLabD16 .part L t (M.set Fx.none) ↔ TypLabD16 L t M :=
  proof_validLab_none_iffD16

/-- The typing of a region does not depend on the effects of the stoup. -/
theorem typReg_congrD16 {L' : LTyRD16 I Γ l} {δ : Fx} (hL : L.set δ = L'.set δ) {P : AssnD16 I Γ}
    {r : RTmD16 I Γ l .reg} : TypRegD16 L r P ↔ TypRegD16 L' r P := by
  simp only [TypRegD16, LTyRD16.post_eq_of_set_eq hL]

/-- The typing `⊨ t : M°` does not depend on the effects of the stoup or of `M`. -/
theorem typLab_congrD16 {L' : LTyRD16 I Γ l} {M M' : LTyRD16 I Γ k} {δ δ' : Fx} (hL : L.set δ = L'.set δ)
    (hM : M.set δ' = M'.set δ') {t : RTmD16 I Γ l (.lab k)} : TypLabD16 L t M ↔ TypLabD16 L' t M' := by
  simp only [TypLabD16, LTyRD16.post_eq_of_set_eq hL, LTyRD16.at_eq_of_set_eq hM]

theorem typReg_set_iffD16 (δ : Fx) {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} :
    TypRegD16 (L.set δ) r P ↔ TypRegD16 L r P :=
  typReg_congrD16 (δ := δ) (LTyRD16.set_set L δ δ)

theorem typLab_set_iffD16 (δ δ' : Fx) {M : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)} :
    TypLabD16 (L.set δ) t (M.set δ') ↔ TypLabD16 L t M :=
  typLab_congrD16 (δ := δ) (δ' := δ') (LTyRD16.set_set L δ δ) (LTyRD16.set_set M δ' δ')

/-- An equation does not depend on the effects of the stoup (note 1.4, 5.6): the typing of a
region at the effect with no predicate. -/
theorem validReg_none_set_iffD16 (δ : Fx) {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} :
    ValidRegD16 .part (L.set δ) r P Fx.none ↔ ValidRegD16 .part L r P Fx.none := by
  rw [validReg_none_iffD16, validReg_none_iffD16, typReg_set_iffD16]

/-- An equation does not depend on the effects of the stoup (note 1.4, 5.6): the typing of a
label term at `M°`. -/
theorem validLab_none_set_iffD16 (δ : Fx) {M : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)} :
    ValidLabD16 .part (L.set δ) t (M.set Fx.none) ↔ ValidLabD16 .part L t (M.set Fx.none) := by
  rw [validLab_none_iffD16, validLab_none_iffD16]
  exact typLab_congrD16 (δ := δ) (δ' := Fx.none) (LTyRD16.set_set L δ δ) rfl

/-- At exits with the effect `1`, the effect is that of the region alone: the judgement of
theory 6.1 (note 3.9). -/
theorem validReg_one_iffD16 {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} :
    ValidRegD16 m (L.set Fx.one) r P ε ↔
      ∀ γ, I.M.Holds m ε (supp γ) (r.den γ) (P.sat γ) (L.post γ) := by
  simp only [ValidRegD16, LTyRD16.fx_set, LTyRD16.post_set, Machine.holdsL_one_iff]

/-- `Γ | k : L^1 ⊨ᵐ t : M^ε` is the judgement of theory 6.1 for a label term with the effect `ε`
(note 3.9). -/
theorem validLab_one_iffD16 {M : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)} :
    ValidLabD16 m (L.set Fx.one) t (M.set ε) ↔
      ∀ γ e, I.M.Holds m ε (supp γ ∪ supp e) (t.den γ e) (M.at γ e) (L.post γ) := by
  simp only [ValidLabD16, LTyRD16.fx_set, LTyRD16.post_set, LTyRD16.at_set, Machine.holdsL_one_iff]

/-! ### Rules that need nothing of the model -/

theorem ValidLabD16.fst {M₁ : LTyRD16 I Γ k} {M₂ : LTyRD16 I Γ k'} {t : RTmD16 I Γ l (.lab (.prod k k'))}
    (h : ValidLabD16 m L t (.prod M₁ M₂)) : ValidLabD16 m L (.fst t) M₁ :=
  ValidLabD16.proof_fst h

theorem ValidLabD16.snd {M₁ : LTyRD16 I Γ k} {M₂ : LTyRD16 I Γ k'} {t : RTmD16 I Γ l (.lab (.prod k k'))}
    (h : ValidLabD16 m L t (.prod M₁ M₂)) : ValidLabD16 m L (.snd t) M₂ :=
  ValidLabD16.proof_snd h

theorem ValidLabD16.pair {M₁ : LTyRD16 I Γ k} {M₂ : LTyRD16 I Γ k'} {t : RTmD16 I Γ l (.lab k)}
    {s : RTmD16 I Γ l (.lab k')} (ht : ValidLabD16 m L t M₁) (hs : ValidLabD16 m L s M₂) :
    ValidLabD16 m L (.pair t s) (.prod M₁ M₂) :=
  ValidLabD16.proof_pair ht hs

theorem ValidLabD16.top : ValidLabD16 m L .top .top := fun _ e => e.elim

/-- ⇒-intro: the effect of the label is that of its block. -/
theorem ValidLabD16.lam {A : S.Ty} {P : AssnD16 I (A :: Γ)} {r : RTmD16 I (A :: Γ) l .reg}
    (h : ValidRegD16 m L.wk r P ε) : ValidLabD16 m L (.lam r) (.arr A P ε) :=
  ValidLabD16.proof_lam h

/-- jump: the effect of the region is that of the label. -/
theorem ValidRegD16.app {A : S.Ty} {P : AssnD16 I (A :: Γ)} {t : RTmD16 I Γ l (.lab (.arr A))}
    (h : ValidLabD16 m L t (.arr A P ε)) (v : Tm S .pure Γ A) :
    ValidRegD16 m L (.app t v) (P.subst v) ε :=
  ValidRegD16.proof_app h v

theorem ValidRegD16.let_ {A : S.Ty} {P : AssnD16 I Γ} {v : Tm S .pure Γ A} {r : RTmD16 I (A :: Γ) l .reg}
    (h : ValidRegD16 m L.wk r (P.wk.and (AssnD16.eqTop v)) ε) : ValidRegD16 m L (.let_ v r) P ε :=
  ValidRegD16.proof_let_ h

theorem ValidRegD16.letpair {A B : S.Ty} {P : AssnD16 I Γ} {v : Tm S .pure Γ (.prod A B)}
    {r : RTmD16 I (B :: A :: Γ) l .reg}
    (h : ValidRegD16 m L.wk.wk r (P.wk.wk.and (AssnD16.pairTop v)) ε) :
    ValidRegD16 m L (.letpair v r) P ε :=
  ValidRegD16.proof_letpair h

theorem ValidRegD16.case {A B : S.Ty} {P : AssnD16 I Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : RTmD16 I (A :: Γ) l .reg} {r₂ : RTmD16 I (B :: Γ) l .reg}
    (h₁ : ValidRegD16 m L.wk r₁ (P.wk.and (AssnD16.inlTop v)) ε)
    (h₂ : ValidRegD16 m L.wk r₂ (P.wk.and (AssnD16.inrTop v)) ε') :
    ValidRegD16 m L (.case v r₁ r₂) P (ε.both ε') :=
  ValidRegD16.proof_case h₁ h₂

theorem ValidRegD16.abort {P : AssnD16 I Γ} (v : Tm S .pure Γ .zero) :
    ValidRegD16 m L (.abort v) P ε := fun γ => (I.val v γ).elim

theorem holdsL_emptyD16 {X : Type} [Nominal 𝔸 X] (c : I.T X) (Q : Set (X × W)) (D₀ : Finset 𝔸)
    (e : X → Fx) : I.M.HoldsL m ε D₀ c ∅ Q e :=
  proof_holdsL_emptyD16 c Q D₀ e

/-- sub: a stronger assertion at a label, and an effect with fewer predicates.  At an exit whose
assertion has no state nothing is asked. -/
theorem ValidLabD16.sub {M M' : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)} (h : ValidLabD16 m L t M)
    (hM : M.Sub M') : ValidLabD16 m L t M' :=
  ValidLabD16.proof_sub h hM

/-- meet: a label of `M ⊓ M'` does what either does. -/
theorem ValidLabD16.meet {M M' : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)} (h : ValidLabD16 m L t M)
    (h' : ValidLabD16 m L t M') : ValidLabD16 m L t (M.meet M') :=
  ValidLabD16.proof_meet h h'

theorem ValidRegD16.or {P P' : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} (h : ValidRegD16 m L r P ε)
    (h' : ValidRegD16 m L r P' ε) : ValidRegD16 m L r (P.or P') ε :=
  ValidRegD16.proof_or h h'

/-- The rule `⊥`. -/
theorem ValidRegD16.bot {r : RTmD16 I Γ l .reg}
    (hT : ∀ γ, I.M.HoldsL m ε (supp γ) (r.den γ) ∅ (L.post γ) L.fx) : ValidRegD16 m L r .bot ε := hT

theorem ValidRegD16.subEffect {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} (h : ValidRegD16 m L r P ε)
    (hle : ε.le ε') : ValidRegD16 m L r P ε' := fun γ => (h γ).sub hle

theorem ValidLabD16.forget {M : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)} (h : ValidLabD16 m L t M) :
    ValidLabD16 .part L t M := fun γ e => (h γ e).forget

theorem ValidRegD16.forget {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} (h : ValidRegD16 m L r P ε) :
    ValidRegD16 .part L r P ε := fun γ => (h γ).forget

/-- The typing of a region, for an equation. -/
theorem ValidRegD16.none {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} (h : ValidRegD16 m L r P ε) :
    ValidRegD16 .part L r P Fx.none :=
  h.forget.subEffect (Fx.le_none _)

/-- The typing of a label term with its effects left out, for an equation. -/
theorem ValidLabD16.none {M : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)} (h : ValidLabD16 m L t M) :
    ValidLabD16 .part L t (M.set Fx.none) :=
  h.forget.sub (LTyRD16.sub_set_none M)

/-- then, for a region: what is done after the exits is put after the effect. -/
theorem ValidRegD16.seq {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} (h : ValidRegD16 m L r P ε) (δ : Fx) :
    ValidRegD16 m (L.seq δ) r P (ε.both δ) :=
  ValidRegD16.proof_seq h δ

/-- then, for a label term. -/
theorem ValidLabD16.seq {M : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)} (h : ValidLabD16 m L t M) (δ : Fx) :
    ValidLabD16 m (L.seq δ) t (M.seq δ) := fun γ e => by
  rw [LTyRD16.post_seq, LTyRD16.fx_seq L, LTyRD16.fx_seq_apply, LTyRD16.at_seq]
  exact (h γ e).seq δ

/-! ### Rules that use the requirements on the model -/

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

/-- stoup-var: the effect of a label of `k` is its effect in `L`. -/
theorem ValidLabD16.stoup (m : Mode) (L : LTyRD16 I Γ l) : ValidLabD16 m L .stoup L :=
  fun γ _ => Machine.HoldsL.ret m _ (L.supports_post γ) L.fx_inv Finset.subset_union_right
    (fun _ hh => hh) (Fx.le_refl _)

theorem ValidRegD16.conseq {P P' : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} (h : ValidRegD16 m L r P ε)
    (hP : P'.Entails P) : ValidRegD16 m L r P' ε := fun γ => (h γ).mono (hP γ)

include hE hI hW1

omit hI hW1 in
theorem ValidRegD16.narrow {L' : LTyRD16 I Γ l} {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg}
    (h : ValidRegD16 m L r P ε) (hL : L'.Sub L) : ValidRegD16 m L' r P ε :=
  ValidRegD16.proof_narrow hE h hL

omit hI hW1 in
theorem ValidLabD16.narrow {L' : LTyRD16 I Γ l} {M : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)}
    (h : ValidLabD16 m L t M) (hL : L'.Sub L) : ValidLabD16 m L' t M :=
  ValidLabD16.proof_narrow hE h hL

omit hE hI in
theorem ValidRegD16.frame {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} (h : ValidRegD16 m L r P ε)
    (F : AssnD16 I Γ) : ValidRegD16 m (L.star F) r (P.star F) ε := fun γ => by
  rw [LTyRD16.post_star, LTyRD16.fx_star]
  exact (h γ).frame hW1 (L.supports_post γ) (F.supports γ) L.fx_inv

omit hE hI in
theorem ValidLabD16.frame {M : LTyRD16 I Γ k} {t : RTmD16 I Γ l (.lab k)} (h : ValidLabD16 m L t M)
    (F : AssnD16 I Γ) : ValidLabD16 m (L.star F) t (M.star F) := fun γ e => by
  rw [LTyRD16.post_star, LTyRD16.at_star, LTyRD16.fx_star, LTyRD16.fx_star]
  exact (h γ e).frame hW1 (L.supports_post γ) (F.supports γ) L.fx_inv

/-- stoup-let: the region keeps its effect, which is read from `M` at the exits. -/
theorem ValidRegD16.slet {M : LTyRD16 I Γ k} {P : AssnD16 I Γ} {t : RTmD16 I Γ l (.lab k)}
    {r : RTmD16 I Γ k .reg} (ht : ValidLabD16 m L t M) (hr : ValidRegD16 m M r P ε) :
    ValidRegD16 m L (.slet t r) P ε :=
  ValidRegD16.proof_slet hE hI hW1 ht hr

theorem ValidLabD16.slet {M : LTyRD16 I Γ k} {K : LTyRD16 I Γ k'} {t : RTmD16 I Γ l (.lab k)}
    {s : RTmD16 I Γ k (.lab k')} (ht : ValidLabD16 m L t M) (hs : ValidLabD16 m M s K) :
    ValidLabD16 m L (.slet t s) K :=
  ValidLabD16.proof_slet hE hI hW1 ht hs

/-- fix: the effect of a label of the loop is in `M`, and the body is checked against `M`
assuming `M`. -/
theorem ValidLabD16.fix {K : LTyRD16 I Γ k} {M : LTyRD16 I Γ k'} {s : RTmD16 I Γ l (.lab k)}
    {t : RTmD16 I Γ (.prod k k') (.lab k')} (hs : ValidLabD16 .part L s K)
    (ht : ValidLabD16 .part (.prod K M) t M) :
    ValidLabD16 .part L (.fix s t) M :=
  ValidLabD16.proof_fix hE hI hW1 hs ht

omit hI in
theorem ValidRegD16.eqEffect {ε₀ : Fx} {P : AssnD16 I Γ} {r r' : RTmD16 I Γ l .reg}
    (h : ValidRegD16 m L r P ε₀) (hA : AgreeRegD16 r r' P) (h' : ValidRegD16 .part L r' P ε) :
    ValidRegD16 m L r P ε := fun γ =>
  (h γ).of_agree (Machine.withGhost_equivariant hE) hW1
    (hA γ) (h' γ)

omit hI in
/-- eq-effect for a label term.  `M₀` is `M` with other effects. -/
theorem ValidLabD16.eqEffect {M₀ M : LTyRD16 I Γ k} {t t' : RTmD16 I Γ l (.lab k)}
    (h : ValidLabD16 m L t M₀) (hM : M₀.set Fx.none = M.set Fx.none) (hA : AgreeLabD16 t t' M)
    (h' : ValidLabD16 .part L t' M) : ValidLabD16 m L t M :=
  ValidLabD16.proof_eqEffect hE hW1 h hM hA h'

omit hI in
/-- ro-inv, with what is done after the exits. -/
theorem ValidRegD16.roInv {P : AssnD16 I Γ} {r : RTmD16 I Γ l .reg} (h : ValidRegD16 m L r P ε)
    (hro : ε.ro) (F' F : AssnD16 I Γ) (δ : Fx) :
    ValidRegD16 m (((L.and F').star F).seq δ) r ((P.and F').star F) (ε.both δ) :=
  ValidRegD16.proof_roInv hE hW1 h hro F' F δ

end Rules

end Ref

end SSA
