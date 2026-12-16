module

public import Silmaril.SSA.DataImplementation.Logic.Defs

public section

namespace SSA.Ref.DataImplementation.Values.Proofs

open Nom ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W} (V : Values F I J)
  {Γ Δ : Ctx S} {A B : S.Ty} {l : S.LTy}

theorem entails {P Q : Assn I Γ} (h : P.Entails Q) : (V.assn P).Entails (V.assn Q) :=
  fun γ => h (V.env Γ γ)

include V in
theorem valEq {v w : Tm S .pure Γ A} (h : I.ValEq v w) : J.ValEq (F.value v) (F.value w) := by
  intro γ
  apply (V.ty A).injective
  rw [V.val, V.val, h]

theorem conditional {P : Assn I Γ} {v w : Tm S .pure Γ A}
    (h : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) :
    ∀ γ, ((V.assn P).sat γ).Nonempty → J.val (F.value v) γ = J.val (F.value w) γ := by
  intro γ hp
  apply (V.ty A).injective
  rw [V.val, V.val, h _ hp]

theorem ex (P : Assn I (A :: Γ)) : V.assn P.ex = (V.assn P).ex := by
  apply assn_ext
  intro γ
  ext w
  exact ((V.ty A).surjective.exists (p := fun a => w ∈ P.sat (V.env Γ γ, a)))

theorem assn_subst (P : Assn I (A :: Γ)) (v : Tm S .pure Γ A) :
    V.assn (P.subst v) = (V.assn P).subst (F.value v) :=
  assn_ext fun γ => congrArg (fun x => P.sat (V.env Γ γ, x)) (V.val v γ).symm

theorem fresh : V.assn (Assn.fresh (Γ := Γ) (A := A)) = .fresh := by
  apply assn_ext
  intro γ
  change {_w : W | Disjoint (supp (V.ty A γ.2)) (supp (V.env Γ γ.1))} = _
  rw [support _ (V.ty_smul A), support _ (V.env_smul Γ)]
  rfl

theorem fresh₂ : V.assn (Assn.fresh₂ (Γ := Γ) (A := A) (B := B)) = .fresh₂ := by
  apply assn_ext
  intro γ
  change {_w : W | Disjoint (supp (V.ty B γ.2)) (supp (V.env Γ γ.1.1))} = _
  rw [support _ (V.ty_smul B), support _ (V.env_smul Γ)]
  rfl

theorem eqTop (v : Tm S .pure Γ A) : V.assn (Assn.eqTop v) = .eqTop (F.value v) := by
  apply assn_ext
  intro γ
  change {_w : W | V.ty A γ.2 = I.val v (V.env Γ γ.1)} = _
  rw [← V.val]
  exact Set.ext fun _ => (V.ty A).injective.eq_iff

theorem pairTop (v : Tm S .pure Γ (.prod A B)) : V.assn (Assn.pairTop v) = .pairTop (F.value v) := by
  apply assn_ext
  intro γ
  change {_w : W | I.val v (V.env Γ γ.1.1) = V.ty (.prod A B) (γ.1.2, γ.2)} = _
  rw [← V.val]
  exact Set.ext fun _ => (V.ty (.prod A B)).injective.eq_iff

theorem inlTop (v : Tm S .pure Γ (.sum A B)) : V.assn (Assn.inlTop v) = .inlTop (F.value v) := by
  apply assn_ext
  intro γ
  change {_w : W | I.val v (V.env Γ γ.1) = V.ty (.sum A B) (.inl γ.2)} = _
  rw [← V.val]
  exact Set.ext fun _ => (V.ty (.sum A B)).injective.eq_iff

theorem inrTop (v : Tm S .pure Γ (.sum A B)) : V.assn (Assn.inrTop v) = .inrTop (F.value v) := by
  apply assn_ext
  intro γ
  change {_w : W | I.val v (V.env Γ γ.1) = V.ty (.sum A B) (.inr γ.2)} = _
  rw [← V.val]
  exact Set.ext fun _ => (V.ty (.sum A B)).injective.eq_iff

theorem determinate {P : Assn I (A :: Γ)} (h : ∀ γ, (P.fam γ).Determinate) :
    ∀ γ, ((V.assn P).fam γ).Determinate := by
  intro γ w w₁ p₁ w₂ p₂ a b j k hp hq
  obtain ⟨hab, hw⟩ := h (V.env Γ γ) (a₁ := V.ty A a) (a₂ := V.ty A b) j k hp hq
  exact ⟨(V.ty A).injective hab, hw⟩

theorem functional {P : Assn I (A :: Γ)} (h : ∀ γ, (P.fam γ).Functional) :
    ∀ γ, ((V.assn P).fam γ).Functional := by
  intro γ w w₁ p₁ w₂ p₂ a b j k hp hq
  exact (V.ty A).injective (h (V.env Γ γ) j k hp hq)

theorem noChoice {P : Assn I (A :: B :: Γ)} (h : NoChoice P) : NoChoice (V.assn P) :=
  ⟨fun δ a a' q q' => h.heap (V.env (B :: Γ) δ) (V.ty A a) (V.ty A a') q q', functional V h.val⟩

theorem avail {P : Assn I (A :: Γ)} (h : P.Avail) : (V.assn P).Avail := by
  intro γ w
  obtain ⟨a, p, hp, hj⟩ := h (V.env Γ γ) w
  obtain ⟨x, rfl⟩ := (V.ty A).surjective a
  exact ⟨x, p, hp, hj⟩

theorem room {P : Assn I Γ} {Q : Assn I (A :: Γ)} (h : P.Room Q) :
    (V.assn P).Room (V.assn Q) := by
  intro γ p hp g x hj
  obtain ⟨a, q, hq, hy⟩ := h (V.env Γ γ) p hp g x hj
  obtain ⟨b, rfl⟩ := (V.ty A).surjective a
  exact ⟨b, q, hq, hy⟩

theorem subtype {L M : LTyR I Γ l} (h : SubD L M) : SubD (V.label L) (V.label M) := by
  induction h with
  | arr e p => exact .arr (entails V e) p
  | prod _ _ i j => exact .prod i j
  | top => exact .top

theorem label_wk (L : LTyR I Γ l) : V.label (L.wk (A := A)) = (V.label L).wk := by
  induction L with
  | arr | top => rfl
  | prod _ _ i j => exact congrArg₂ LTyR.prod i j

theorem label_ex (L : LTyR I (A :: Γ) l) : V.label L.ex = (V.label L).ex := by
  induction L <;> simp only [LTyR.ex, label, ex, *]
  rfl

theorem label_subst (L : LTyR I Γ l) (σ : Subst Γ Δ) :
    V.label (L.substS σ) = (V.label L).substS (F.sub σ) := by
  induction L with
  | top => rfl
  | prod _ _ i j => exact congrArg₂ LTyR.prod i j
  | arr A P φ =>
    apply congrArg (fun p => LTyR.arr (F.ty A) p φ)
    exact assn_ext fun γ => congrArg (fun e => P.sat (e, V.ty A γ.2)) (V.substEnv σ γ.1).symm

theorem label_lower (L : LTyR I (A :: Γ) l) (ρ : I.ty A → I.ty A → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
    V.label (L.lower ρ hρ) = (V.label L).lower (fun m n => ρ (V.ty A m) (V.ty A n))
      (fun π m n h => by rw [V.ty_smul, V.ty_smul]; exact hρ π _ _ h) := by
  induction L with
  | top => rfl
  | prod _ _ i j => exact congrArg₂ LTyR.prod i j
  | arr B P φ =>
    apply congrArg (fun p => LTyR.arr (F.ty B) p φ)
    apply assn_ext
    intro γ
    ext w
    exact (V.ty A).surjective.exists (p := fun m =>
      ρ m (V.ty A γ.1.2) ∧ w ∈ P.sat ((V.env Γ γ.1.1, m), V.ty B γ.2))

theorem label_star (L : LTyR I Γ l) (P : Assn I Γ) :
    V.label (L.star P) = (V.label L).star (V.assn P) := by
  induction L <;> simp only [LTyR.star, label, *]
  rfl

theorem label_and (L : LTyR I Γ l) (P : Assn I Γ) :
    V.label (L.and P) = (V.label L).and (V.assn P) := by
  induction L <;> simp only [LTyR.and, label, *]
  rfl

theorem label_meet (L M : LTyR I Γ l) : V.label (L.meet M) = (V.label L).meet (V.label M) := by
  induction L <;> cases M <;> simp only [LTyR.meet, label, *]
  rfl

theorem label_seq (L : LTyR I Γ l) (φ : Fx) : V.label (L.seq φ) = (V.label L).seq φ := by
  induction L <;> simp only [LTyR.seq, label, *]

theorem label_set (L : LTyR I Γ l) (φ : Fx) : V.label (L.set φ) = (V.label L).set φ := by
  induction L <;> simp only [LTyR.set, label, *]

theorem label_mask {L M : LTyR I Γ l} (h : L.set Fx.none = M.set Fx.none) :
    (V.label L).set Fx.none = (V.label M).set Fx.none := by
  rw [← label_set, ← label_set, h]

private theorem avail_at {N X : T.Ty} {Ξ : Ctx T} (h : N = .base J.loc)
    (P : Assn J (X :: N :: Ξ))
    (hp : ∀ (γ : J.env Ξ) w n, n ∉ supp γ → n ∉ supp w →
      ∃ a p, p ∈ P.sat ((γ, h.symm ▸ J.ofName n), a) ∧ ∃ u, SepAlg.Join w p u) : AvailAt h P := by
  subst N
  exact hp

theorem availNu {P : Assn I (A :: .base I.loc :: Γ)} (h : P.AvailNu) :
    AvailAt V.loc (V.assn P) := by
  refine avail_at _ _ ?_
  intro γ w n hg hw
  obtain ⟨a, p, hp, hj⟩ := h (V.env Γ γ) w n (by rwa [support _ (V.env_smul Γ)]) hw
  obtain ⟨b, rfl⟩ := (V.ty A).surjective a
  refine ⟨b, p, ?_, hj⟩
  change p ∈ P.sat ((V.env Γ γ, V.base I.loc (V.loc.symm ▸ J.ofName n)), V.ty A b)
  rwa [V.name]

private theorem cast_inj {X Y : T.Ty} (e : X = Y) :
    Function.Injective (fun x : J.ty X => (e ▸ x : J.ty Y)) := by subst Y; exact fun _ _ h => h

include V in
theorem name_surjective (h : Function.Surjective I.ofName) : Function.Surjective J.ofName := by
  intro x
  obtain ⟨n, hn⟩ := h (V.base I.loc (V.loc.symm ▸ x))
  exact ⟨n, cast_inj V.loc.symm ((V.base I.loc).injective ((V.name n).trans hn))⟩

end SSA.Ref.DataImplementation.Values.Proofs
