module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Compile
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Embed
public import Silmaril.Proofs.SSA.Isotope.LetIter.Regroup
public import Silmaril.Proofs.SSA.Isotope.LetIter.Regroup.Chain
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain
public import Silmaril.Raw.SSA.Isotope.LetIter.LocallyNameless.TheoryStructural

/-! # Proofs: an inlined segment chain compiles to a batched phase chain -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)
open LetIter.LocallyNameless.Regroup (pl case_case rename_pl pl_hasType underBinder_case_bv)

section Commute

variable {τ : Type} [TypeFormers τ] {Φ ε : Type} [HasTy Φ τ] [HasEff Φ ε] {pe : ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

omit [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] in
theorem instantiate_lift {n : Nat} (t a : ITm Empty Φ n) : ITm.instantiate (ITm.lift t) a = t := by
  unfold ITm.instantiate ITm.lift
  rw [ITm.bsubst_rename]
  exact ITm.bsubst_id t

/-- `let₁ x (inl x)` is `inl x`. -/
theorem let_inl {n : Nat} {β : BoundCtx τ n} {A B : τ} {x : ITm Empty Φ n} (hx : HasType Φ Γ₀ β x A) :
    Equiv pe Γ₀ β (.let₁ x (.inl (.bv 0))) (.inl x) (Silmaril.coprod A B) :=
  (Equiv.caseBetaL (B := B) hx (.inl .bv) (.inr .bv)).symm.trans (Equiv.caseEta (.inl hx))

/-- In a context holding an empty value, all terms of a type are equal. -/
theorem empty_equiv {n : Nat} {β : BoundCtx τ n} {T : τ} {t t' : ITm Empty Φ (n + 1)}
    (ht : HasType Φ Γ₀ (β.snoc Silmaril.empty) t T) (ht' : HasType Φ Γ₀ (β.snoc Silmaril.empty) t' T) :
    Equiv pe Γ₀ (β.snoc Silmaril.empty) t t' T := by
  have hz : HasType Φ Γ₀ (β.snoc Silmaril.empty) (.abort (.bv 0) : ITm Empty Φ (n + 1)) Silmaril.empty :=
    .abort .bv
  have hp : Pure pe (.abort (.bv 0) : ITm Empty Φ (n + 1)) := .abort .bv
  have e₁ := Equiv.letBeta hp hz (ht.rename (LetIter.LocallyNameless.TypedRenaming.succ _ Silmaril.empty))
  have e₂ := Equiv.letBeta hp hz (ht'.rename (LetIter.LocallyNameless.TypedRenaming.succ _ Silmaril.empty))
  have e₃ := Equiv.emptyInitial (pureEff := pe) (A := Silmaril.empty) (.bv (ι := 0))
    (ht.rename (LetIter.LocallyNameless.TypedRenaming.succ _ Silmaril.empty))
    (ht'.rename (LetIter.LocallyNameless.TypedRenaming.succ _ Silmaril.empty))
  have hl : ∀ s : ITm Empty Φ (n + 1),
      ITm.instantiate (ITm.rename (BoundCtx.Renaming.succ (β.snoc Silmaril.empty) Silmaril.empty).toFun s)
        (.abort (.bv 0)) = s := fun s => instantiate_lift s _
  rw [hl] at e₁ e₂
  exact e₁.symm.trans (e₃.trans e₂)

/-- **Case of let.** -/
theorem case_let {n : Nat} {β : BoundCtx τ n} {A C D T : τ} {a : ITm Empty Φ n} {b : ITm Empty Φ (n + 1)}
    {L R : ITm Empty Φ (n + 1)} (ha : HasType Φ Γ₀ β a A) (hb : HasType Φ Γ₀ (β.snoc A) b (Silmaril.coprod C D))
    (hL : HasType Φ Γ₀ (β.snoc C) L T) (hR : HasType Φ Γ₀ (β.snoc D) R T) :
    Equiv pe Γ₀ β (.case (.let₁ a b) L R) (.let₁ a (.case b (ITm.underBinder L) (ITm.underBinder R))) T := by
  have hd : HasType Φ Γ₀ (β.snoc (Silmaril.coprod C D)) (.case (.bv 0) (ITm.underBinder L) (ITm.underBinder R)) T :=
    .case .bv hL.underBinder hR.underBinder
  have e₁ := Equiv.bindCase (pureEff := pe) (.let₁ ha hb) hL hR
  have e₂ := Equiv.bindLet (pureEff := pe) ha hb hd
  rw [underBinder_case_bv] at e₂
  have e₃ := Equiv.bindCase (pureEff := pe) hb hL.underBinder hR.underBinder
  exact e₁.trans (e₂.trans (.let₁ (.refl ha) e₃.symm))

/-- **Case of a pair split.** -/
theorem case_let₂ {n : Nat} {β : BoundCtx τ n} {A B C D T : τ} {a : ITm Empty Φ n} {b : ITm Empty Φ (n + 2)}
    {L R : ITm Empty Φ (n + 1)} (ha : HasType Φ Γ₀ β a (Silmaril.product A B))
    (hb : HasType Φ Γ₀ ((β.snoc A).snoc B) b (Silmaril.coprod C D))
    (hL : HasType Φ Γ₀ (β.snoc C) L T) (hR : HasType Φ Γ₀ (β.snoc D) R T) :
    Equiv pe Γ₀ β (.case (.let₂ a b) L R)
      (.let₂ a (.case b (ITm.underBinder (ITm.underBinder L)) (ITm.underBinder (ITm.underBinder R)))) T := by
  have hd : HasType Φ Γ₀ (β.snoc (Silmaril.coprod C D)) (.case (.bv 0) (ITm.underBinder L) (ITm.underBinder R)) T :=
    .case .bv hL.underBinder hR.underBinder
  have e₁ := Equiv.bindCase (pureEff := pe) (.let₂ ha hb) hL hR
  have e₂ := Equiv.bindLetPair (pureEff := pe) ha hb hd
  rw [underBinder_case_bv, underBinder_case_bv] at e₂
  have e₃ := Equiv.bindCase (pureEff := pe) hb hL.underBinder.underBinder hR.underBinder.underBinder
  exact e₁.trans (e₂.trans (.let₂ (.refl ha) e₃.symm))

end Commute

section Inline

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits : Nat} {D : Fin exits → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem embed_phaseL (A : Ty α) (f : Flat Φ (1 + exits) 1) :
    Morphism.CaseIter.embed (phaseL A f) = phaseTm (flatTm (blocks := 1) f) := by
  simp only [phaseL, dispL, underIterL, phaseTm, Morphism.CaseIter.embed, Morphism.CaseIter.embed_underBinder,
    embed_flatL]

omit [HasEff Φ ε] in
theorem flatTm_hasType {m : Nat} {γ : BoundCtx (Ty α) m} {R : Fin 1 → Ty α} {f : Flat Φ (1 + exits) m}
    (w : Body Φ (append R D) γ f) : HasType Φ Γ₀ γ (flatTm (blocks := 1) f) (flatTy R D) := by
  rw [← embed_flatL]
  exact Morphism.CaseIter.embed_hasType w.letD.toHasType

omit [HasEff Φ ε] in
theorem phaseTm_hasType {M T : Ty α} {K : ITm Empty Φ 1}
    (hK : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M) K T) :
    HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packedExitType [M])) (phaseTm K) T :=
  .case (A := M) (B := packedExitType []) .bv hK.underBinder (.abort .bv)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_pl {m : Nat} (K : ITm Empty Φ 1) :
    ITm.underBinder (pl (.bv 0 : ITm Empty Φ (m + 1)) K) = pl (.bv 0) K := by
  rw [LetIter.LocallyNameless.Regroup.underBinder_eq, rename_pl]
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Reading the phase at the newest slot. -/
theorem pl_phaseTm {m : Nat} (K : ITm Empty Φ 1) :
    pl (.bv 0 : ITm Empty Φ (m + 1)) (phaseTm K) =
      .case (.bv 0) (ITm.underBinder (pl (.bv 0 : ITm Empty Φ (m + 1)) K)) (.abort (.bv 0)) := by
  rw [underBinder_pl]
  simp only [pl, phaseTm, ITm.bsubst, ITm.upSub, Fin.cases_zero]
  refine congrArg₂ _ ?_ rfl
  unfold ITm.underBinder
  rw [ITm.bsubst_rename]
  refine ITm.bsubst_congr (fun i => ?_) K
  rw [Fin.fin_one_eq_zero i]
  rfl

omit [HasEff Φ ε] in
theorem append_zero {M : Ty α} (i : Fin (1 + exits)) (h : i.val = 0) : append ![M] D i = M := by
  have e : i = Fin.castAdd exits 0 := Fin.ext h
  rw [e, SSA.FiniteSum.append_left]
  rfl

/-- **Inlining at label `0` is a case on the segment's own result.** The
inlined code is natively equal to running the segment as a phase, exiting on
`inl` and running the continuation's phase on `inr`. -/
theorem inline_equiv {M Y : Ty α} {Kf : Flat Φ (1 + exits) 1}
    (hK : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M) (flatTm (blocks := 1) Kf)
      (Silmaril.coprod PB Y)) :
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (1 + exits) m}, Body Φ (append ![M] D) γ f →
      Equiv pe Γ₀ γ (flatTm (blocks := 1) (Flat.inline0 Kf f))
        (.case (flatTm (blocks := 1) f) (.inl (.bv 0)) (pl (.bv 0) (phaseTm (flatTm (blocks := 1) Kf))))
        (Silmaril.coprod PB Y) := by
  intro m γ f w
  have hP : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc (packedExitType [M]))
      (pl (.bv 0) (phaseTm (flatTm (blocks := 1) Kf))) (Silmaril.coprod PB Y) :=
    pl_hasType .bv (phaseTm_hasType hK)
  have hI : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc PB)
      (.inl (.bv 0) : ITm Empty Φ (k + 1)) (Silmaril.coprod PB Y) := .inl .bv
  induction w with
  | @br k δ i a =>
    have ha₀ : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (append ![M] D i) :=
      Morphism.CaseIter.embed_hasType a.2.toHasType
    by_cases h : i.val = 0
    · have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) M := by
        have h₂ := append_zero (M := M) (D := D) i h
        revert ha₀
        generalize Morphism.CaseIter.embed a.1 = t
        rw [h₂]
        exact id
      have hl : HasType Φ Γ₀ (δ.snoc M) (pl (.bv 0) (flatTm (blocks := 1) Kf)) (Silmaril.coprod PB Y) :=
        pl_hasType .bv hK
      have hr : HasType Φ Γ₀ (δ.snoc (packedExitType [])) (.abort (.bv 0) : ITm Empty Φ (k + 1))
          (Silmaril.coprod PB Y) := .abort .bv
      have e₁ := Equiv.caseBetaR (pureEff := pe) (A := PB) (.inl (B := packedExitType []) ha) hI hP
      have e₂ := Equiv.bindCase (pureEff := pe) (.inl (B := packedExitType []) ha) hl hr
      have e₃ := Equiv.caseBetaL (pureEff := pe) ha hl hr
      rw [pl_phaseTm] at e₁
      have hroute : flatTm (blocks := 1) (.br i a.1 : Flat Φ (1 + exits) k) =
          .inr (.inl (Morphism.CaseIter.embed a.1)) := by
        simp only [flatTm, routeTm, h, Nat.zero_lt_one, ↓reduceIte]
        rfl
      have hlhs : flatTm (blocks := 1) (Flat.inline0 Kf (Flat.br i a.1 : Flat Φ (1 + exits) k)) =
          .let₁ (Morphism.CaseIter.embed a.1) (pl (.bv 0) (flatTm (blocks := 1) Kf)) := by
        simp only [Flat.inline0, h, ↓reduceIte, flatTm]
        rw [← flatTm_bsubst]
        rfl
      rw [hroute, hlhs, pl_phaseTm]
      exact (e₁.trans (e₂.symm.trans e₃)).symm
    · have hroute : flatTm (blocks := 1) (.br i a.1 : Flat Φ (1 + exits) k) =
          .inl (Positional.Iter.inj (i.val - 1) (Morphism.CaseIter.embed a.1)) := by
        simp only [flatTm, routeTm, show ¬ i.val < 1 by omega, ↓reduceIte]
      have hlhs : Flat.inline0 Kf (Flat.br i a.1 : Flat Φ (1 + exits) k) = .br i a.1 := by
        simp only [Flat.inline0, h, ↓reduceIte]
      have hX := flatTm_hasType (Body.br (L := append ![M] D) (γ := δ) i a)
      rw [hroute] at hX
      cases hX with
      | inl hX =>
        rw [hlhs, hroute]
        exact ((Equiv.caseBetaL (pureEff := pe) hX hI hP).trans (let_inl hX)).symm
  | @let₁ k δ A a t tail ih =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) A := Morphism.CaseIter.embed_hasType a.2.toHasType
    have e := case_let (pe := pe) ha (flatTm_hasType tail) hI hP
    rw [underBinder_pl] at e
    exact (Equiv.let₁ (.refl ha) ih).trans e.symm
  | @let₂ k δ A B a t tail ih =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (Silmaril.product A B) :=
      Morphism.CaseIter.embed_hasType a.2.toHasType
    have e := case_let₂ (pe := pe) ha (flatTm_hasType tail) hI hP
    rw [underBinder_pl, underBinder_pl] at e
    exact (Equiv.let₂ (.refl ha) ih).trans e.symm
  | @case k δ A B e l r left right ihl ihr =>
    have he : HasType Φ Γ₀ δ (Morphism.CaseIter.embed e.1) (Silmaril.coprod A B) :=
      Morphism.CaseIter.embed_hasType e.2.toHasType
    have c := case_case (pe := pe) he (flatTm_hasType left) (flatTm_hasType right) hI hP
    rw [underBinder_pl] at c
    exact (Equiv.case (.refl he) ihl ihr).trans c.symm

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_eq_rename {k : Nat} (X : ITm Empty Φ 1) :
    pl (.bv 0 : ITm Empty Φ (k + 1)) X = ITm.rename (fun _ => (0 : Fin (k + 1))) X := by
  unfold pl
  exact ITm.bsubst_bv_eq_rename (fun _ => (0 : Fin (k + 1))) X

/-- A one-variable equation, read at the newest slot of any context. -/
theorem equiv_pl {k : Nat} {δ : BoundCtx (Ty α) k} {M T : Ty α} {X X' : ITm Empty Φ 1}
    (h : Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M) X X' T) :
    Equiv pe Γ₀ (δ.snoc M) (pl (.bv 0) X) (pl (.bv 0) X') T := by
  rw [pl_eq_rename, pl_eq_rename]
  exact h.rename ⟨fun _ => 0, fun i => by rw [Fin.fin_one_eq_zero i]; rfl⟩

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_case_inl {k : Nat} (e : ITm Empty Φ (k + 1)) (R : ITm Empty Φ (k + 2)) :
    ITm.underBinder (.case e (.inl (.bv 0)) R) =
      .case (ITm.underBinder e) (.inl (.bv 0)) (ITm.rename (ITm.up (ITm.up Fin.succ)) R) := rfl

variable {S : Ty α}

/-- **The inlined chain is its batched phase chain**, natively: the packed
dispatch over the inlined block equals the batch of the segment phases. -/
theorem chain_equiv : ∀ {A : Ty α} (c : SegChain Φ D S A),
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packedExitType [A]))
      (phaseTm (flatTm (blocks := 1) c.code))
      ((c.pchain.toChain c.q).batch (.bv 0)) (flatTy ![S] D)
  | _, .last w => by
    simp only [SegChain.code, SegChain.pchain, SegChain.q, PChain.toChain, LetIter.LocallyNameless.Regroup.Chain.batch,
      embed_phaseL]
    rw [LetIter.LocallyNameless.Regroup.pl_bv_zero]
    exact .refl (phaseTm_hasType (flatTm_hasType w))
  | _, @SegChain.cons _ _ _ _ _ _ A M s w rest => by
    have ih := chain_equiv rest
    have hrest := PChain.toChain_wt rest.pchain rest.qD
    have hs := flatTm_hasType w
    have hK := flatTm_hasType rest.codeW
    have e₁ := inline_equiv (pe := pe) (Y := packedExitType [S]) hK w
    have e₂ := e₁.underBinder (X := packedExitType [A])
    rw [underBinder_case_inl, rename_pl] at e₂
    have hb : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc (packedExitType [M]))
        ((rest.pchain.toChain rest.q).batch (.bv 0)) (flatTy ![S] D) :=
      LetIter.LocallyNameless.Regroup.Chain.batch_hasType hrest .bv
    have e₃ := equiv_pl (δ := ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packedExitType [A])).snoc A) ih
    rw [LetIter.LocallyNameless.Regroup.Chain.pl_batch] at e₃
    have hz : ITm.rename (ITm.up (ITm.up Fin.succ)) (.bv 0 : ITm Empty Φ 2) = .bv 0 := rfl
    rw [hz] at e₂
    have hI : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packedExitType [A])).snoc PB)
        (.inl (.bv 0) : ITm Empty Φ 2) (flatTy ![S] D) := .inl .bv
    have hb₂ : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packedExitType [A])).snoc (packedExitType [M]))
        ((rest.pchain.toChain rest.q).batch (.bv 0)) (flatTy ![S] D) := hb
    have hab : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packedExitType [A])).snoc (packedExitType []))
        (.abort (.bv 0) : ITm Empty Φ 2) (flatTy ![M] D) := .abort .bv
    have h0 : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packedExitType [A])) (.bv 0 : ITm Empty Φ 1)
        (Silmaril.coprod A (packedExitType [])) := .bv
    have cc := case_case (pe := pe) h0 hs.underBinder hab hI hb₂
    have hub : ITm.underBinder ((rest.pchain.toChain rest.q).batch (.bv 0) : ITm Empty Φ 2) =
        (rest.pchain.toChain rest.q).batch (.bv 0) := by
      rw [LetIter.LocallyNameless.Regroup.underBinder_eq, LetIter.LocallyNameless.Regroup.Chain.rename_batch]
      rfl
    have hil : ITm.underBinder (.inl (.bv 0) : ITm Empty Φ 2) = .inl (.bv 0) := rfl
    rw [hub, hil] at cc
    have hE : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packedExitType [A])).snoc Silmaril.empty)
        (.abort (.bv 0) : ITm Empty Φ 2) (flatTy ![S] D) := .abort .bv
    have hE' : HasType Φ Γ₀ (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (packedExitType [A])).snoc Silmaril.empty)
        (.case (.abort (.bv 0)) (.inl (.bv 0)) ((rest.pchain.toChain rest.q).batch (.bv 0)) : ITm Empty Φ 2)
        (flatTy ![S] D) := .case hab (.inl .bv) hb
    have eA := empty_equiv (pe := pe) hE hE'
    simp only [SegChain.code, SegChain.pchain, SegChain.q, PChain.toChain, LetIter.LocallyNameless.Regroup.Chain.batch,
      embed_phaseL, LetIter.LocallyNameless.Regroup.pl_bv_zero]
    refine (Equiv.case (.refl h0) (e₂.trans (.case (.refl hs.underBinder) (.refl (.inl .bv)) e₃)) eA).trans cc.symm

end Inline

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
