module

public import Silmaril.SSA.DataImplementation.Validity.Defs

public section

namespace SSA.Ref.DataImplementation.Values.Proofs

open Nom Machine SepAlg ImplementationMaps Silmaril.SSA.SpawnLaws
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W}

section Triple

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] (e : X ≃ Y)
  (he : ∀ (π : FinPerm 𝔸) x, e (π • x) = π • e x)
  {Q : Set (Y × W)} {R : Set (X × W)} (q : ∀ x w, (e x, w) ∈ Q ↔ (x, w) ∈ R)
  {P : Set W} {a : I.T Y} {b : J.T X}

include he q in
omit [Infinite 𝔸] in
private theorem avoids {B : Finset 𝔸} (h : Avoids B R) : Avoids B Q := by
  obtain ⟨D, hd, dis⟩ := h
  refine ⟨D, supports_set ?_, dis⟩
  rintro π fix ⟨y, w⟩ hy
  obtain ⟨x, rfl⟩ := e.surjective y
  change (π • e x, π • w) ∈ Q
  rw [← he, q, ← hd π fix]
  exact Set.smul_mem_smul_set ((q x w).mp hy)

include q in
private theorem triple_back (h : ∀ u ∈ P, ∀ g w, Join u g w →
    I.M.out a w = onOut e he (J.M.out b w)) (t : J.M.Triple b P R) : I.M.Triple a P Q := by
  intro u hu g w j
  obtain ⟨safe, ht⟩ := t u hu g w j
  have eq := h u hu g w j
  unfold Machine.out onOut at eq
  rw [ite_eq_right safe, Option.map_some] at eq
  have nf : ¬ I.M.Faults a w := fun hf => by simp only [ite_eq_left hf, reduceCtorEq] at eq
  rw [ite_eq_right nf, Option.some.injEq] at eq
  refine ⟨nf, fun B y v run => ?_⟩
  have mem := (Set.ext_iff.mp eq (some (Res.mk B (y, v)))).mp (.inl ⟨_, _, _, run, rfl⟩)
  obtain ⟨_, (⟨B', x, v', rt, rfl⟩ | ⟨_, rfl⟩), eq'⟩ := mem
  · obtain ⟨N, z, u', w', oo, dis, av, hj, hz⟩ := ht _ _ _ rt
    refine ⟨N, e z, u', w', ?_, dis, avoids e he q av, hj, (q _ _).mpr hz⟩
    exact (Option.some.inj eq').symm.trans (congrArg (onExit e he) oo)
  · cases eq'

include q in
private theorem triple_iff (h : ∀ u ∈ P, ∀ g w, Join u g w →
    I.M.out a w = onOut e he (J.M.out b w)) : I.M.Triple a P Q ↔ J.M.Triple b P R := by
  refine ⟨?_, triple_back e he q h⟩
  apply triple_back e.symm (inv_smul e he)
  · intro y w
    rw [← q, e.apply_symm_apply]
  · intro u hu g w j
    rw [h u hu g w j, onOut_inv]

end Triple

variable (V : Values F I J) (C : Calls F J) {Γ : Ctx S} {l k : S.LTy}

theorem label_at (L : LTyR I Γ l) (γ : J.env (F.ctx Γ)) (x : J.lab (F.lab l)) :
    L.at (V.env Γ γ) (V.lab l x) = (V.label L).at γ x := by
  induction L with
  | arr => rfl
  | prod _ _ i j => cases x <;> [exact i _; exact j _]
  | top => exact x.elim

private theorem label_post (L : LTyR I Γ l) (γ : J.env (F.ctx Γ)) (x : J.lab (F.lab l)) (w : W) :
    (V.lab l x, w) ∈ L.post (V.env Γ γ) ↔ (x, w) ∈ (V.label L).post γ := by
  change w ∈ L.at _ _ ↔ w ∈ (V.label L).at _ _
  rw [label_at]

variable (red : I.mach = V.machine C) (hm : J.mach.Equivariant) (hi : J.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W) {L : LTyR I Γ l} {P : Assn I Γ} {M : LTyR I Γ k}

include red hm hi hw in
theorem region_typ_iff {r : RTm I Γ l .reg} (hr : Sequential r) (safe : SafeReg r P) :
    TypReg L r P ↔ TypReg (V.label L) (V.term C r) (V.assn P) := by
  have h (γ : J.env (F.ctx Γ)) := triple_iff (V.lab l) (V.lab_smul l) (label_post V L γ)
    (fun u hu g w j => V.region_out C red hm hi hw r hr γ (safe _ u hu g w j))
  refine ⟨fun t γ => (h γ).mp (t _), fun t δ => ?_⟩
  obtain ⟨γ, rfl⟩ := (V.env Γ).surjective δ
  exact (h γ).mpr (t γ)

include red hm hi hw in
theorem label_typ_iff {t : RTm I Γ l (.lab k)} (ht : Sequential t) (safe : SafeLab t M) :
    TypLab L t M ↔ TypLab (V.label L) (V.term C t) (V.label M) := by
  have h (γ : J.env (F.ctx Γ)) (x : J.lab (F.lab k)) :=
    triple_iff (V.lab l) (V.lab_smul l) (label_post V L γ)
      (fun u hu g w j => V.label_out C red hm hi hw t ht γ x (safe _ _ u hu g w j))
  refine ⟨fun d γ x => ?_, fun d δ y => ?_⟩
  · rw [← label_at V M γ x]
    exact (h γ x).mp (d _ _)
  · obtain ⟨γ, rfl⟩ := (V.env Γ).surjective δ
    obtain ⟨x, rfl⟩ := (V.lab k).surjective y
    apply (h γ x).mpr
    rw [label_at V M γ x]
    exact d γ x

private theorem out_injective :
    Function.Injective (onOut (W := W) (V.lab l) (V.lab_smul l)) :=
  Function.LeftInverse.injective (onOut_inv _ _)

include red hm hi hw in
theorem region_eq_iff {r s : RTm I Γ l .reg} (hr : Sequential r) (hs : Sequential s)
    (sr : SafeReg r P) (ss : SafeReg s P) :
    EqReg L r s P ↔ EqReg (V.label L) (V.term C r) (V.term C s) (V.assn P) := by
  simp only [EqReg, validReg_none_iff, region_typ_iff V C red hm hi hw hr sr,
    region_typ_iff V C red hm hi hw hs ss]
  apply and_congr_right'
  apply and_congr_right'
  constructor
  · intro eq γ u hu g w j
    apply out_injective V
    rw [← V.region_out C red hm hi hw r hr γ (sr _ u hu g w j),
        ← V.region_out C red hm hi hw s hs γ (ss _ u hu g w j)]
    exact eq _ u hu g w j
  · intro eq δ u hu g w j
    obtain ⟨γ, rfl⟩ := (V.env Γ).surjective δ
    rw [V.region_out C red hm hi hw r hr γ (sr _ u hu g w j),
        V.region_out C red hm hi hw s hs γ (ss _ u hu g w j), eq γ u hu g w j]

include red hm hi hw in
theorem label_eq_iff {t v : RTm I Γ l (.lab k)} (ht : Sequential t) (hv : Sequential v)
    (st : SafeLab t M) (sv : SafeLab v M) :
    EqLab L t v M ↔ EqLab (V.label L) (V.term C t) (V.term C v) (V.label M) := by
  simp only [EqLab, validLab_none_iff, label_typ_iff V C red hm hi hw ht st,
    label_typ_iff V C red hm hi hw hv sv]
  apply and_congr_right'
  apply and_congr_right'
  constructor
  · intro eq γ x u hu g w j
    rw [← label_at V M γ x] at hu
    apply out_injective V
    rw [← V.label_out C red hm hi hw t ht γ x (st _ _ u hu g w j),
        ← V.label_out C red hm hi hw v hv γ x (sv _ _ u hu g w j)]
    exact eq _ _ u hu g w j
  · intro eq δ y u hu g w j
    obtain ⟨γ, rfl⟩ := (V.env Γ).surjective δ
    obtain ⟨x, rfl⟩ := (V.lab k).surjective y
    rw [V.label_out C red hm hi hw t ht γ x (st _ _ u hu g w j),
        V.label_out C red hm hi hw v hv γ x (sv _ _ u hu g w j)]
    rw [label_at V M γ x] at hu
    rw [eq γ x u hu g w j]

variable {U : Specs I} {Z : Specs J} {D : EffAlg J}

include red in
theorem reduct_valid (m : ValidModel Z) (act : ∀ f, V.OpenContract C Z D U f)
    (ax : ∀ {Γ l} {L : LTyR I Γ l} {r s P}, U.ax L r s P →
      Sequential r ∧ Sequential s ∧ SafeReg r P ∧ SafeReg s P ∧
      EqReg (V.label L) (V.term C r) (V.term C s) (V.assn P)) : ValidModel U := by
  refine ⟨red.symm ▸ V.equivariant_machine C m.equivariant, red.symm ▸ V.noInvent C m.noInvent m.w1,
    m.w1, m.w2, fun f => V.spec_valid C red m (act f), ?_⟩
  intro Γ l L r s P h
  obtain ⟨hr, hs, sr, ss, eq⟩ := ax h
  exact (region_eq_iff V C red m.equivariant m.noInvent m.w1 hr hs sr ss).mpr eq

variable {V C} {E : EffAlg I} {G : DataImplementation.Effects V E D}

theorem axiom_image (H : DataImplementation.Rules G C U Z) (m : ValidModel Z) {r s : RTm I Γ l .reg}
    (h : U.ax L r s P) : EqReg (V.label L) (V.term C r) (V.term C s) (V.assn P) := by
  rcases H.ax h (Subst.id Γ) with ax | d
  · exact m.axioms _ _ _ _ ax
  · rw [F.sub_id] at d
    have k := Der.sound m.equivariant m.noInvent m.w1 m.w2 m.specs m.axioms d
    simpa only [Judg.Valid, EqReg, ValidReg, AgreeReg, RTm.den_subst, Assn.substS, Assn.map,
      LTyR.post_substS, LTyR.fx_substS, Model.substEnv_id] using k

include red in
theorem model_iff_safe (H : DataImplementation.Rules G C U Z) (m : ValidModel Z)
    (nb : ∀ f, (C f).IsCode → E.pred .nb (E.act f (input U f)))
    (seq : ∀ {Γ l} {L : LTyR I Γ l} {r s P}, U.ax L r s P → Sequential r ∧ Sequential s) :
    ValidModel U ↔ ∀ {Γ l} {L : LTyR I Γ l} {r s P}, U.ax L r s P → SafeReg r P ∧ SafeReg s P := by
  constructor
  · intro model Γ l L r s P ax
    have eq := model.axioms _ _ _ _ ax
    exact ⟨fun γ h hh g w j => ((eq.1 γ).triple h hh g w j).1,
      fun γ h hh g w j => ((eq.2.1 γ).triple h hh g w j).1⟩
  · intro safe
    apply reduct_valid V C red m (fun f => H.openContract f (nb f))
    intro Γ l L r s P ax
    exact ⟨(seq ax).1, (seq ax).2, (safe ax).1, (safe ax).2, axiom_image H m ax⟩

end SSA.Ref.DataImplementation.Values.Proofs
