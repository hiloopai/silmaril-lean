module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenReflection.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.EnvSubst.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.EnvSubst
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.NativeReflection

/-! # Proofs: unpacking the canonical packing of open syntax

Over a name-resolved free context `Γ`, the assembled environment
`pair (ctxAssembleTm Γ) (boundAssembleTm n)` is well typed. At it, every free
projection path is the name it reads (`freeVar_cancel`), and every bound path
is the bound variable it reads (`boundVar_cancel_open`). The bound case is the
closed `lookup_cancel`, transported along the embedding of closed syntax by
`equiv_substAll`. Composing the two substitutions (`substAll_substAll`)
gives the round trip `unpack (pack t) ≡ t` under every binder of `t`
(`unpack_pack`).
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenReflectionProofs

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm Pure)
open NativeReflectionProofs (boundAssembleTm_hasType boundAssembleTm_pure boundLookupTm_hasType'
  boundLookupTm_pure lookup_cancel)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {ν : Type} [DecidableEq ν]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-! ## Pairs and projection paths over any free context -/

/-- A pure pair destructures by substitution. -/
theorem pair_subst {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {A B C : τ} {a b : Tm ν Φ n}
    {c : Tm ν Φ (n + 2)} (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ β b B)
    (hc : HasType Φ Γ ((β.snoc A).snoc B) c C) (hpa : Pure pe a) (hpb : Pure pe b) :
    Eqv pe Γ β (.let₂ (.pair a b) c) (Tm.instantiate (Tm.instantiate c (Tm.lift b)) a) C := by
  have h₁ := HasType.instantiate hc (HasType.lift hb)
  refine (LocallyNameless.Equiv.ax (.structural (.pairBeta a b c)) (.let₂ (.pair ha hb) hc)
    (.let₁ ha (.let₁ (HasType.lift hb) hc))).trans ?_
  refine (LocallyNameless.Equiv.let₁ (.refl ha)
    (.ax (.structural (.letBeta (hpb.rename _))) (.let₁ (HasType.lift hb) hc) h₁)).trans ?_
  exact .ax (.structural (.letBeta hpa)) (.let₁ ha h₁) (HasType.instantiate h₁ ha)

theorem fst_pair {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {A B : τ} {a b : Tm ν Φ n}
    (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ β b B) (hpa : Pure pe a) (hpb : Pure pe b) :
    Eqv pe Γ β (.let₂ (.pair a b) (.bv 1)) a A :=
  pair_subst pe ha hb (.bv (ι := 1)) hpa hpb

theorem snd_pair {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {A B : τ} {a b : Tm ν Φ n}
    (ha : HasType Φ Γ β a A) (hb : HasType Φ Γ β b B) (hpa : Pure pe a) (hpb : Pure pe b) :
    Eqv pe Γ β (.let₂ (.pair a b) (.bv 0)) b B := by
  have e := pair_subst pe ha hb (.bv (ι := 0)) hpa hpb
  rwa [show Tm.instantiate (Tm.instantiate (.bv 0) (Tm.lift b)) a = b from
    EnvSubstProofs.bsubst_inst_lift a b] at e

omit [DecidableEq ν] in
/-- Unpacking a path `π; P` runs `π` on the environment, then `P` on its result. -/
theorem substAll_path {n : Nat} (E : Tm ν Φ n) (π : Tm Empty Φ 1) (P : Tm Empty Φ 1) :
    substAll (fun x => x.elim) (fun _ => E) (.let₁ π (Tm.underBinder P)) =
      .let₁ (substAll (fun x => x.elim) (fun _ => E) π)
        (substAll (fun x => x.elim) (fun _ => (.bv 0 : Tm ν Φ (n + 1))) P) := by
  show Tm.let₁ _ (substAll _ _ (Tm.rename _ P)) = _
  rw [EnvSubstProofs.substAll_rename]
  exact congrArg _ (PackingProofs.substAll_ext (fun x => x.elim)
    (fun i => Fin.cases rfl (fun j => j.elim0) i) P)

theorem substAll_one_hasType {Γ : Ctx ν τ} {n : Nat} {δ : BoundCtx τ n} {G B : τ}
    {P : Tm Empty Φ 1} (hP : HasType Φ Γ₀ (.snoc .nil G) P B) :
    HasType Φ Γ (δ.snoc G) (substAll (fun x => x.elim) (fun _ => (.bv 0 : Tm ν Φ (n + 1))) P) B :=
  PackingProofs.substAll_hasType hP (fun {x} _ => x.elim)
    (fun i => Fin.cases .bv (fun j => j.elim0) i)

/-- Running a one-variable term on a pure value substitutes the value. -/
theorem let_substAll_one {Γ : Ctx ν τ} {n : Nat} {δ : BoundCtx τ n} {G B : τ} {e : Tm ν Φ n}
    {P : Tm Empty Φ 1} (he : HasType Φ Γ δ e G) (hpe : Pure pe e)
    (hP : HasType Φ Γ₀ (.snoc .nil G) P B) :
    Eqv pe Γ δ (.let₁ e (substAll (fun x => x.elim) (fun _ => (.bv 0 : Tm ν Φ (n + 1))) P))
      (substAll (fun x => x.elim) (fun _ => e) P) B := by
  have hbody := substAll_one_hasType (Γ := Γ) (δ := δ) hP
  have k := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta hpe))
    (.let₁ he hbody) (HasType.instantiate hbody he)
  rwa [show Tm.instantiate (substAll (fun x => x.elim) (fun _ => (.bv 0 : Tm ν Φ (n + 1))) P) e =
      substAll (fun x => x.elim) (fun _ => e) P by
    rw [Tm.instantiate, PackingProofs.bsubst_substAll]
    exact PackingProofs.substAll_ext (fun x => x.elim) (fun _ => rfl) P] at k

/-! ## The free context -/

omit [TypeFormers τ] [HasTy Φ τ] [DecidableEq ν] in
theorem ctxAssemble_pure {n : Nat} : (Δ : Ctx ν τ) → Pure pe (ctxAssembleTm (Φ := Φ) (n := n) Δ)
  | .nil => .unit
  | .snoc Δ none _ => .pair (ctxAssemble_pure Δ) .unit
  | .snoc Δ (some _) _ => .pair (ctxAssemble_pure Δ) .fv

theorem ctxAssemble_hasType {Γ : Ctx ν τ} {n : Nat} {δ : BoundCtx τ n} :
    (Δ : Ctx ν τ) → SlotsResolve Γ Δ → HasType Φ Γ δ (ctxAssembleTm Δ) (ctxProd Δ)
  | .nil, _ => .unit
  | .snoc _ none _, h => h.elim
  | .snoc Δ (some _) _, h => .pair (ctxAssemble_hasType Δ h.2) (.fv h.1)

theorem ctxPathTm_hasType' : {Δ : Ctx ν τ} → {x : ν} → {A : τ} → Δ.lookup x = some A →
    HasType Φ Γ₀ (.snoc .nil (ctxProd Δ)) (ctxPathTm Δ x) A
  | .nil, _, _, h => by simp [Ctx.lookup] at h
  | .snoc Δ none _, _, _, h => .let₁ fstTm_hasType (HasType.underBinder (ctxPathTm_hasType' (Δ := Δ) h))
  | .snoc Δ (some y) B, x, A, h => by
    by_cases hxy : x = y
    · subst hxy
      have hA : B = A := by simpa [Ctx.lookup] using h
      subst hA
      simp only [ctxPathTm, ite_true]
      exact sndTm_hasType
    · simp only [Ctx.lookup, hxy, ite_false] at h
      simp only [ctxPathTm, hxy, ite_false]
      exact .let₁ fstTm_hasType (HasType.underBinder (ctxPathTm_hasType' h))

omit [TypeFormers τ] [HasTy Φ τ] in
theorem ctxPathTm_pure : (Δ : Ctx ν τ) → (x : ν) → Pure pe (ctxPathTm (Φ := Φ) Δ x)
  | .nil, _ => .unit
  | .snoc Δ none _, x => .let₁ (.let₂ .bv .bv) ((ctxPathTm_pure Δ x).rename _)
  | .snoc Δ (some y) _, x => by
    by_cases hxy : x = y
    · simp only [ctxPathTm, hxy, ite_true]
      exact .let₂ .bv .bv
    · simp only [ctxPathTm, hxy, ite_false]
      exact .let₁ (.let₂ .bv .bv) ((ctxPathTm_pure Δ x).rename _)

omit [TypeFormers τ] [HasTy Φ τ] in
theorem freeVarTm_pure (Δ : Ctx ν τ) (x : ν) : Pure pe (freeVarTm (Φ := Φ) Δ x) :=
  .let₁ (.let₂ .bv .bv) ((ctxPathTm_pure pe Δ x).rename _)

/-- **Free projection cancellation**: at the assembled context, the path to a
name is the name. -/
theorem ctxPath_cancel {Γ : Ctx ν τ} {n : Nat} {δ : BoundCtx τ n} :
    (Δ : Ctx ν τ) → SlotsResolve Γ Δ → {x : ν} → {B : τ} → Δ.lookup x = some B →
      Eqv pe Γ δ (substAll (fun x => x.elim) (fun _ => ctxAssembleTm Δ) (ctxPathTm (Φ := Φ) Δ x)) (.fv x) B
  | .nil, _, _, _, h => by simp [Ctx.lookup] at h
  | .snoc _ none _, hΔ, _, _, _ => hΔ.elim
  | .snoc Δ (some y) A, hΔ, x, B, h => by
    have hc := ctxAssemble_hasType (Φ := Φ) (Γ := Γ) (δ := δ) Δ hΔ.2
    have hpc := ctxAssemble_pure (Φ := Φ) (n := n) pe Δ
    by_cases hxy : x = y
    · subst hxy
      have hA : A = B := by simpa [Ctx.lookup] using h
      subst hA
      simp only [ctxPathTm, ite_true]
      exact snd_pair pe hc (.fv hΔ.1) hpc .fv
    · simp only [Ctx.lookup, hxy, ite_false] at h
      simp only [ctxPathTm, hxy, ite_false]
      rw [substAll_path]
      have hP := ctxPathTm_hasType' (Φ := Φ) h
      exact (LocallyNameless.Equiv.let₁ (fst_pair pe hc (.fv hΔ.1) hpc .fv)
        (.refl (substAll_one_hasType hP))).trans
        ((let_substAll_one pe hc hpc hP).trans (ctxPath_cancel Δ hΔ.2 h))

/-! ## The whole environment -/

omit [DecidableEq ν] in
theorem embed_pure {n : Nat} {t : Tm Empty Φ n} (h : Pure pe t) : Pure pe (embedTm (ν := ν) t) :=
  EnvSubstProofs.pure_substAll pe h (fun x => x.elim) (fun _ => .bv)

omit [HasEff Φ ε] in
theorem embed_hasType {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {t : Tm Empty Φ n} {A : τ}
    (ht : HasType Φ Γ₀ β t A) : HasType Φ Γ β (embedTm t) A :=
  PackingProofs.substAll_hasType ht (fun {x} _ => x.elim) (fun _ => .bv)

/-- Closed syntax embeds into any free context as a typed pure environment substitution. -/
theorem embed_subst (Γ : Ctx ν τ) {n : Nat} (β : BoundCtx τ n) :
    PureEnvSubst pe Γ₀ Γ β β (fun x => x.elim) (Tm.bv (Φ := Φ)) :=
  ⟨fun {x} _ => x.elim, fun x => x.elim, fun _ => .bv, fun _ => .bv⟩

theorem openAssemble_hasType {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {n : Nat} (β : BoundCtx τ n) :
    HasType Φ Γ β (openAssembleTm Γ n) (product (ctxProd Γ) (boundProd β)) :=
  .pair (ctxAssemble_hasType Γ hΓ) (embed_hasType (boundAssembleTm_hasType β))

omit [TypeFormers τ] [HasTy Φ τ] [DecidableEq ν] in
theorem openAssemble_pure (Γ : Ctx ν τ) (n : Nat) : Pure pe (openAssembleTm (Φ := Φ) Γ n) :=
  .pair (ctxAssemble_pure (Φ := Φ) pe Γ) (embed_pure pe (boundAssembleTm_pure pe n))

/-- **Free projection cancellation for the whole environment.** -/
theorem freeVar_cancel {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {n : Nat} (β : BoundCtx τ n)
    {x : ν} {B : τ} (h : Γ.lookup x = some B) :
    Eqv pe Γ β (substAll (fun x => x.elim) (fun _ => openAssembleTm Γ n) (freeVarTm (Φ := Φ) Γ x))
      (.fv x) B := by
  rw [freeVarTm, substAll_path]
  have hc := ctxAssemble_hasType (Φ := Φ) (Γ := Γ) (δ := β) Γ hΓ
  have hpc := ctxAssemble_pure (Φ := Φ) (n := n) pe Γ
  have hb := embed_hasType (Γ := Γ) (boundAssembleTm_hasType (Φ := Φ) β)
  have hpb := embed_pure (ν := ν) pe (boundAssembleTm_pure (Φ := Φ) pe n)
  have hP := ctxPathTm_hasType' (Φ := Φ) h
  exact (LocallyNameless.Equiv.let₁ (fst_pair pe hc hb hpc hpb)
    (.refl (substAll_one_hasType hP))).trans
    ((let_substAll_one pe hc hpc hP).trans (ctxPath_cancel pe Γ hΓ h))

/-- **Bound projection cancellation for the whole environment**, transported
from the closed `lookup_cancel`. -/
theorem boundVar_cancel_open {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {n : Nat} (β : BoundCtx τ n)
    (i : Fin n) :
    Eqv pe Γ β (substAll (fun x => x.elim) (fun _ => openAssembleTm Γ n) (boundVarTm (Φ := Φ) i))
      (.bv i) (β.get i) := by
  rw [boundVarTm, substAll_path]
  have hc := ctxAssemble_hasType (Φ := Φ) (Γ := Γ) (δ := β) Γ hΓ
  have hpc := ctxAssemble_pure (Φ := Φ) (n := n) pe Γ
  have hb := embed_hasType (Γ := Γ) (boundAssembleTm_hasType (Φ := Φ) β)
  have hpb := embed_pure (ν := ν) pe (boundAssembleTm_pure (Φ := Φ) pe n)
  have hL := boundLookupTm_hasType' (Φ := Φ) β i
  have k3 := equiv_substAll pe (lookup_cancel (Φ := Φ) pe β i) (embed_subst (Φ := Φ) pe Γ β)
  rw [substAll_bsubst] at k3
  exact (LocallyNameless.Equiv.let₁ (snd_pair pe hc hb hpc hpb)
    (.refl (substAll_one_hasType hL))).trans ((let_substAll_one pe hb hpb hL).trans k3)

/-- **The open unpacking round trip**: over a name-resolved context, unpacking
the packing of a term gives the term back, up to exact LetCase equivalence. -/
theorem unpack_pack {Γ : Ctx ν τ} (hΓ : NameResolved Γ) {n : Nat} {β : BoundCtx τ n}
    {t : Tm ν Φ n} {A : τ} (ht : HasType Φ Γ β t A) :
    Eqv pe Γ β (unpack Γ n (pack Γ t)) t A := by
  rw [unpack, pack, substAll_substAll]
  have e := PackingProofs.substAll_congr pe (Γ' := Γ) (δ := β) (ρ' := Tm.fv) (σ' := Tm.bv) ht
    (fun h => freeVar_cancel pe hΓ β h) (fun i => boundVar_cancel_open pe hΓ β i)
  rwa [substAll_id] at e

end Silmaril.Isotope.LetCase.Syntactic.OpenReflectionProofs
