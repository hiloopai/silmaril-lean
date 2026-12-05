module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline

/-! # Proofs: an inlined row compiles to a phase chain behind a passive dispatcher -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)
open LetIter.LocallyNameless.Regroup (pl case_case rename_pl pl_hasType)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits : Nat} {D : Fin exits → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)

section Segment

variable {blocks : Nat} {R : Fin blocks → Ty α}

omit [HasEff Φ ε] in
theorem segTm_hasType {m : Nat} {γ : BoundCtx (Ty α) m} {M : Ty α} {f : Flat Φ (1 + exits) m}
    (w : Body Φ (append ![M] D) γ f) :
    HasType Φ Γ₀ γ (Morphism.CaseIter.embed (segL f)) (Silmaril.coprod PB M) :=
  Morphism.CaseIter.embed_hasType w.segD.toHasType

omit [HasEff Φ ε] in
theorem flatTm_hasType' {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (blocks + exits) m}
    (w : Body Φ (append R D) γ f) : HasType Φ Γ₀ γ (flatTm f) (flatTy R D) := by
  rw [← embed_flatL]
  exact Morphism.CaseIter.embed_hasType w.letD.toHasType

/-- **Inlining a segment's continuation is a case on the segment's phase**,
natively; exits are relabeled into the graph's exits. -/
theorem inlineAt_equiv {M : Ty α} {K : Flat Φ (blocks + exits) 1}
    (hK : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc M) (flatTm K) (flatTy R D)) :
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (1 + exits) m}, Body Φ (append ![M] D) γ f →
      Equiv pe Γ₀ γ (flatTm (Flat.inlineAt K f))
        (.case (Morphism.CaseIter.embed (segL f)) (.inl (.bv 0)) (pl (.bv 0) (flatTm K))) (flatTy R D) := by
  intro m γ f w
  have hP : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc M) (pl (.bv 0) (flatTm K)) (flatTy R D) :=
    pl_hasType .bv hK
  have hI : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc PB)
      (.inl (.bv 0) : ITm Empty Φ (k + 1)) (flatTy R D) := .inl .bv
  induction w with
  | @br k δ i a =>
    have ha₀ : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (append ![M] D i) :=
      Morphism.CaseIter.embed_hasType a.2.toHasType
    by_cases h : i.val = 0
    · have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) M := by
        have h₂ := append_head (M := M) (D := D) i h
        revert ha₀
        generalize Morphism.CaseIter.embed a.1 = t
        rw [h₂]
        exact id
      have e := Equiv.caseBetaR (pureEff := pe) (A := PB) ha hI hP
      have hl : flatTm (Flat.inlineAt K (Flat.br i a.1 : Flat Φ (1 + exits) k)) =
          .let₁ (Morphism.CaseIter.embed a.1) (pl (.bv 0) (flatTm K)) := by
        simp only [Flat.inlineAt, h, ↓reduceDIte, flatTm]
        rw [← flatTm_bsubst]
        rfl
      have hr : Morphism.CaseIter.embed (segL (Flat.br i a.1 : Flat Φ (1 + exits) k)) =
          .inr (Morphism.CaseIter.embed a.1) := by
        simp only [segL, h, ↓reduceIte]
        rfl
      rw [hl, hr]
      exact e.symm
    · have hd := segTm_hasType (D := D) (Body.br (L := append ![M] D) (γ := δ) i a)
      have hr : Morphism.CaseIter.embed (segL (Flat.br i a.1 : Flat Φ (1 + exits) k)) =
          .inl (Positional.Iter.inj (i.val - 1) (Morphism.CaseIter.embed a.1)) := by
        simp only [segL, h, ↓reduceIte, Morphism.CaseIter.embed, embed_injL]
      have hl : flatTm (Flat.inlineAt K (Flat.br i a.1 : Flat Φ (1 + exits) k)) =
          .inl (Positional.Iter.inj (i.val - 1) (Morphism.CaseIter.embed a.1)) := by
        simp only [Flat.inlineAt, h, ↓reduceDIte, flatTm, routeTm, show ¬ blocks + (i.val - 1) < blocks by omega,
          ↓reduceIte]
        congr 2
        omega
      rw [hr] at hd
      cases hd with
      | inl hX =>
        rw [hl, hr]
        exact ((Equiv.caseBetaL (pureEff := pe) hX hI hP).trans (let_inl hX)).symm
  | @let₁ k δ A a t tail ih =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) A := Morphism.CaseIter.embed_hasType a.2.toHasType
    have e := case_let (pe := pe) ha (segTm_hasType tail) hI hP
    rw [underBinder_pl] at e
    exact (Equiv.let₁ (.refl ha) ih).trans e.symm
  | @let₂ k δ A B a t tail ih =>
    have ha : HasType Φ Γ₀ δ (Morphism.CaseIter.embed a.1) (Silmaril.product A B) :=
      Morphism.CaseIter.embed_hasType a.2.toHasType
    have e := case_let₂ (pe := pe) ha (segTm_hasType tail) hI hP
    rw [underBinder_pl, underBinder_pl] at e
    exact (Equiv.let₂ (.refl ha) ih).trans e.symm
  | @case k δ A B e l r left right ihl ihr =>
    have he : HasType Φ Γ₀ δ (Morphism.CaseIter.embed e.1) (Silmaril.coprod A B) :=
      Morphism.CaseIter.embed_hasType e.2.toHasType
    have c := case_case (pe := pe) he (segTm_hasType left) (segTm_hasType right) hI hP
    rw [underBinder_pl] at c
    exact (Equiv.case (.refl he) ihl ihr).trans c.symm

/-- **The inlined row is its batched phase chain**, natively. -/
theorem row_equiv : ∀ {A : Ty α} (c : RowChain Φ R D A),
    Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) (flatTm c.code)
      ((c.pchain.toChain (flatL c.lastSeg)).batch (.bv 0)) (flatTy R D)
  | _, .last w => by
    simp only [RowChain.code, RowChain.pchain, RowChain.lastSeg, PChain.toChain,
      LetIter.LocallyNameless.Regroup.Chain.batch, embed_flatL]
    rw [LetIter.LocallyNameless.Regroup.pl_bv_zero]
    exact .refl (flatTm_hasType' w)
  | _, @RowChain.cons _ _ _ _ _ _ _ A M s w rest => by
    have ih := row_equiv rest
    have e₁ := inlineAt_equiv (pe := pe) (flatTm_hasType' rest.codeW) w
    have e₂ := equiv_pl (δ := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) ih
    rw [LetIter.LocallyNameless.Regroup.Chain.pl_batch] at e₂
    simp only [RowChain.code, RowChain.pchain, RowChain.lastSeg, PChain.toChain,
      LetIter.LocallyNameless.Regroup.Chain.batch, LetIter.LocallyNameless.Regroup.pl_bv_zero]
    exact e₁.trans (.case (.refl (segTm_hasType w)) (.refl (.inl .bv)) e₂)

end Segment

section Swap

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem embed_postL {m : Nat} (t : LetCase.LocallyNameless.Tm Empty Φ m) :
    Morphism.CaseIter.embed (postL t) = postI (Morphism.CaseIter.embed t) := rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem bsubst_postI {m k : Nat} (σ : Fin m → ITm Empty Φ k) (t : ITm Empty Φ m) :
    ITm.bsubst σ (postI t) = postI (ITm.bsubst σ t) := rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_postI {m : Nat} (v : ITm Empty Φ m) (t : ITm Empty Φ 1) : pl v (postI t) = postI (pl v t) := rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_postI {m : Nat} (t : ITm Empty Φ (m + 1)) :
    ITm.underBinder (postI t) = postI (ITm.underBinder t) := rfl

omit [HasEff Φ ε] in
theorem swapI_hasType {m : Nat} {β : BoundCtx (Ty α) m} {A C : Ty α} :
    HasType Φ Γ₀ (β.snoc (Silmaril.coprod A C)) (swapI : ITm Empty Φ (m + 1)) (Silmaril.coprod C A) :=
  .case (A := A) (B := C) .bv (.inr .bv) (.inl .bv)

omit [HasEff Φ ε] in
theorem postI_hasType {m : Nat} {β : BoundCtx (Ty α) m} {B A C : Ty α} {t : ITm Empty Φ m}
    (h : HasType Φ Γ₀ β t (Silmaril.coprod B (Silmaril.coprod A C))) :
    HasType Φ Γ₀ β (postI t) (Silmaril.coprod B (Silmaril.coprod C A)) :=
  .case h (.inl .bv) (.inr swapI_hasType)

/-- **Post-composing a batch's result is post-composing its last phase.** -/
theorem post_batch {B A C : Ty α} : ∀ {X L : Ty α} (pc : PChain α Φ B X L) {q : LetCase.LocallyNameless.Tm Empty Φ 1}
    (_ : LetCase.LocallyNameless.Derivation Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L) q
      (.coprod B (.coprod A C)))
    {m : Nat} {β : BoundCtx (Ty α) m} {v : ITm Empty Φ m}, HasType Φ Γ₀ β v X →
    Equiv pe Γ₀ β (postI ((pc.toChain q).batch v)) ((pc.toChain (postL q)).batch v)
      (Silmaril.coprod B (Silmaril.coprod C A))
  | _, _, .nil, q, dq, m, β, v, hv => by
    simp only [PChain.toChain, LetIter.LocallyNameless.Regroup.Chain.batch, embed_postL, pl_postI]
    exact .refl (postI_hasType (pl_hasType hv (Morphism.CaseIter.embed_hasType dq.toHasType)))
  | _, _, @PChain.cons _ _ _ _ _ M _ p dp c, q, dq, m, β, v, hv => by
    simp only [PChain.toChain, LetIter.LocallyNameless.Regroup.Chain.batch]
    have hp := pl_hasType hv (Morphism.CaseIter.embed_hasType dp.toHasType)
    have hb := LetIter.LocallyNameless.Regroup.Chain.batch_hasType (PChain.toChain_wt c dq)
      (.bv (β := β.snoc M) (ι := 0))
    have cc := case_case (pe := pe) hp (.inl (B := Silmaril.coprod A C) (.bv (ι := 0))) hb
      (.inl (B := Silmaril.coprod C A) (.bv (ι := 0)))
      (.inr swapI_hasType : HasType Φ Γ₀ (β.snoc (Silmaril.coprod A C)) _ _)
    have hl : HasType Φ Γ₀ ((β.snoc B).snoc B) (.inl (.bv 0) : ITm Empty Φ (m + 2))
        (Silmaril.coprod B (Silmaril.coprod C A)) := .inl .bv
    have hr : HasType Φ Γ₀ ((β.snoc B).snoc (Silmaril.coprod A C)) (.inr swapI : ITm Empty Φ (m + 2))
        (Silmaril.coprod B (Silmaril.coprod C A)) := .inr swapI_hasType
    have e₁ := LetIter.LocallyNameless.Regroup.case_inl (pe := pe)
      (.bv : Pure pe (.bv (0 : Fin (m + 1)) : ITm Empty Φ (m + 1))) (.bv (β := β.snoc B) (ι := 0)) hl hr
    have ih := post_batch c dq (.bv (β := β.snoc M) (ι := 0))
    refine cc.trans (.case (.refl hp) e₁ ih)

/-- **Swapping the loop state** (uniformity along the swap). -/
theorem iter_swap {m : Nat} {β : BoundCtx (Ty α) m} {B A C : Ty α} {a : ITm Empty Φ m} {X Y : ITm Empty Φ 1}
    (ha : HasType Φ Γ₀ β a (Silmaril.coprod A C))
    (hX : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) X (Silmaril.coprod B (Silmaril.coprod A C)))
    (hY : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc C) Y (Silmaril.coprod B (Silmaril.coprod A C))) :
    Equiv pe Γ₀ β (.iter a (.case (.bv 0) (pl (.bv 0) X) (pl (.bv 0) Y)))
      (.iter (.let₁ a swapI) (.case (.bv 0) (pl (.bv 0) (postI Y)) (pl (.bv 0) (postI X)))) B := by
  have hpX : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc A) (pl (.bv 0) X)
      (Silmaril.coprod B (Silmaril.coprod A C)) := pl_hasType .bv hX
  have hpY : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc C) (pl (.bv 0) Y)
      (Silmaril.coprod B (Silmaril.coprod A C)) := pl_hasType .bv hY
  have hpX' : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc A) (pl (.bv 0) (postI X))
      (Silmaril.coprod B (Silmaril.coprod C A)) := pl_hasType .bv (postI_hasType hX)
  have hpY' : ∀ {k : Nat} {δ : BoundCtx (Ty α) k}, HasType Φ Γ₀ (δ.snoc C) (pl (.bv 0) (postI Y))
      (Silmaril.coprod B (Silmaril.coprod C A)) := pl_hasType .bv (postI_hasType hY)
  have h0 : HasType Φ Γ₀ (β.snoc (Silmaril.coprod A C)) (.bv 0 : ITm Empty Φ (m + 1)) (Silmaril.coprod A C) := .bv
  refine Equiv.uniformity ha swapI_hasType (.case .bv (.inr .bv) (.inl .bv)) (.case h0 hpX hpY)
    (.case (.bv (ι := 0)) hpY' hpX') ?_
  -- left: case of case on the scrutinee
  have eL := case_case (pe := pe) h0 hpX hpY (.inl (B := Silmaril.coprod C A) (.bv (ι := 0)))
    (.inr swapI_hasType : HasType Φ Γ₀ ((β.snoc (Silmaril.coprod A C)).snoc (Silmaril.coprod A C)) _ _)
  -- right: the swapped scrutinee, then the sum β laws
  have eR := case_case (pe := pe) h0 (.inr (A := C) (.bv (ι := 0))) (.inl (B := A) (.bv (ι := 0))) hpY' hpX'
  have eR₁ := LetIter.LocallyNameless.Regroup.case_inr (pe := pe) (A := C)
    (.bv : Pure pe (.bv (0 : Fin (m + 2)) : ITm Empty Φ (m + 2)))
    (.bv (β := (β.snoc (Silmaril.coprod A C)).snoc A) (ι := 0)) hpY'.underBinder hpX'.underBinder
  have eR₂ := LetIter.LocallyNameless.Regroup.case_inl (pe := pe) (B := A)
    (.bv : Pure pe (.bv (0 : Fin (m + 2)) : ITm Empty Φ (m + 2)))
    (.bv (β := (β.snoc (Silmaril.coprod A C)).snoc C) (ι := 0)) hpY'.underBinder hpX'.underBinder
  have hX' : ITm.instantiate (ITm.underBinder (pl (.bv 0 : ITm Empty Φ (m + 2)) (postI X))) (.bv 0) =
      pl (.bv 0) (postI X) := by
    simp only [ITm.instantiate, underBinder_pl, LetIter.LocallyNameless.Regroup.bsubst_pl]
    rfl
  have hY' : ITm.instantiate (ITm.underBinder (pl (.bv 0 : ITm Empty Φ (m + 2)) (postI Y))) (.bv 0) =
      pl (.bv 0) (postI Y) := by
    simp only [ITm.instantiate, underBinder_pl, LetIter.LocallyNameless.Regroup.bsubst_pl]
    rfl
  rw [hX'] at eR₁
  rw [hY'] at eR₂
  have hrhs : ITm.instantiate (ITm.underBinder
      (.case (.bv 0) (pl (.bv 0 : ITm Empty Φ (m + 2)) (postI Y)) (pl (.bv 0) (postI X)))) swapI =
      (.case swapI (pl (.bv 0) (postI Y)) (pl (.bv 0) (postI X)) : ITm Empty Φ (m + 1)) := by
    simp only [ITm.instantiate, ITm.underBinder, ITm.rename, rename_pl, ITm.bsubst,
      LetIter.LocallyNameless.Regroup.bsubst_pl]
    rfl
  rw [hrhs]
  exact eL.trans ((LetIter.LocallyNameless.Equiv.case (.refl h0) eR₁.symm eR₂.symm).trans eR.symm)

end Swap

section Graph

variable {n : Nat} {R : Fin (n + 1) → Ty α}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem dispatchG_cons {c k : Nat} {A : Ty α} {Ls' : List (Ty α)} : ∀ (Ls : List (Ty α)) (h : Ls = A :: Ls')
    (code : (i : Nat) → i < Ls.length → (k : Nat) → ITm Empty Φ (c + k + 1)),
    dispatchG Ls code k = .case (.bv 0) (code 0 (by simp [h]) (k + 1))
      (dispatchG Ls' (fun i hi => code (i + 1) (by simp [h]; omega)) (k + 1)) := by
  rintro _ rfl code
  rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- The compiled body splits into row `0` and the dispatch over the other rows. -/
theorem graphBody_split (g : FiniteCFG Φ (n + 1) exits 0) :
    Morphism.CaseIter.embed (graphBodyL g R) =
      .case (.bv 0) (pl (.bv 0) (flatTm (g.block 0))) (pl (.bv 0) (Morphism.CaseIter.embed (tailL g R))) := by
  rw [embed_graphBodyL, dispatchG_cons _ (List.ofFn_succ (f := R))]
  have ht : Morphism.CaseIter.embed (tailL g R) =
      dispatchG (List.ofFn fun i : Fin n => R i.succ)
        (fun i h k => underIter k (flatTm (g.block ⟨i + 1, by simp at h; omega⟩))) 0 :=
    embed_dispL _ _ _ (fun i h k => by rw [embed_underIterL, embed_flatL]) 0
  rw [ht]
  congr 1
  · show underIter 1 (flatTm (g.block ⟨0, _⟩)) = _
    exact PChain.ub_eq_pl _
  · rw [← PChain.ub_eq_pl, underBinder_eq_ins]
    exact (rename_ins_dispatchG (List.ofFn fun i : Fin n => R i.succ)
      (fun i h k => underIter k (flatTm (g.block ⟨i + 1, by simp at h; omega⟩)))
      (fun i h k p hp hk => rename_ins_underIter k p hp hk _) 0 1 le_rfl le_rfl).symm

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem embed_injlL : ∀ (k : Nat) (t : LetCase.LocallyNameless.Tm Empty Φ 0),
    Morphism.CaseIter.embed (injlL k t) = LetIter.LocallyNameless.Regroup.Chain.injl k (Morphism.CaseIter.embed t)
  | 0, _ => rfl
  | k + 1, t => by rw [injlL, embed_injlL k]; rfl

omit [HasEff Φ ε] in
theorem pchain_len {A : Ty α} : ∀ (c : RowChain Φ R D A), c.pchain.len = c.mids.length
  | .last _ => rfl
  | .cons _ _ rest => by
    show rest.pchain.len + 1 = rest.mids.length + 1
    rw [pchain_len rest]

/-- **An inlined row is its phase-split normal form, natively.** The compiled
graph is LetIter-`Equiv` to the loop that runs one phase per step. The
designated row's phases sit behind the passive dispatcher of the other rows,
on the state `((C + A) + M₁) + … + M_k`. -/
theorem rowGraph_equiv_split {g : FiniteCFG Φ (n + 1) exits 0} (w : Witness g BoundCtx.nil R D)
    (c : RowChain Φ R D (R 0)) (hrow : g.block 0 = c.code)
    {i : Fin ((n + 1) + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ 0} (hentry : g.entry = .br i a)
    (hi : i.val < n + 1) (da : LetCase.LocallyNameless.Derivation Φ Γ₀ BoundCtx.nil a (R ⟨i.val, hi⟩)) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm g R)
      (.iter (Morphism.CaseIter.embed (rowEntry c.mids.length (injL i.val a)))
        (Morphism.CaseIter.embed (PChain.splitTm (postL (tailL g R)) c.pchain (postL (flatL c.lastSeg))))) PB := by
  have hA := Positional.Iter.ofFn_at R ⟨i.val, hi⟩ rfl
  have E₁ := graphTm_equiv_loop (pe := pe) w hentry hi hA da
  rw [graphBody_split, hrow] at E₁
  have hS := packed_succ R
  have ha : HasType Φ Γ₀ BoundCtx.nil (Morphism.CaseIter.embed (injL i.val a)) (Silmaril.coprod (R 0) (tailTy R)) := by
    have := Morphism.CaseIter.embed_hasType (injLD i.val hA da).toHasType
    rw [hS] at this
    exact this
  have hX : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)) (flatTm c.code)
      (Silmaril.coprod PB (Silmaril.coprod (R 0) (tailTy R))) := by
    have := flatTm_hasType' c.codeW
    rw [flatTy, hS] at this
    exact this
  have hY : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (tailTy R)) (Morphism.CaseIter.embed (tailL g R))
      (Silmaril.coprod PB (Silmaril.coprod (R 0) (tailTy R))) := by
    have := Morphism.CaseIter.embed_hasType (tailD w).toHasType
    rw [flatTy, hS] at this
    exact this
  have E₂ := iter_swap (pe := pe) ha hX hY
  -- the designated row, post-composed, is the batch with the post-composed last phase
  have dq : LetCase.LocallyNameless.Derivation Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc c.lastIn)
      (flatL c.lastSeg) (.coprod PB (.coprod (R 0) (tailTy R))) :=
    castLD (by rw [flatTy, hS]; rfl) c.lastW.letD
  have eRow : Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R 0)) (postI (flatTm c.code))
      ((c.pchain.toChain (postL (flatL c.lastSeg))).batch (.bv 0))
      (Silmaril.coprod PB (Silmaril.coprod (tailTy R) (R 0))) := by
    have e := row_equiv (pe := pe) c
    rw [flatTy, hS] at e
    exact (Equiv.case e (.refl (.inl .bv)) (.refl (.inr swapI_hasType))).trans (post_batch c.pchain dq .bv)
  have eRow' := equiv_pl (δ := (BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (tailTy R) (R 0))) eRow
  rw [LetIter.LocallyNameless.Regroup.Chain.pl_batch] at eRow'
  have hr : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (tailTy R)) (postI (Morphism.CaseIter.embed (tailL g R)))
      (Silmaril.coprod PB (Silmaril.coprod (tailTy R) (R 0))) := postI_hasType hY
  have hc := PChain.toChain_wt c.pchain (lastD c)
  have ha' : HasType Φ Γ₀ BoundCtx.nil (.let₁ (Morphism.CaseIter.embed (injL i.val a)) swapI)
      (Silmaril.coprod (tailTy R) (R 0)) := .let₁ ha swapI_hasType
  have E₃ := LetIter.LocallyNameless.Regroup.Chain.passive (pe := pe) _ _ rfl hr hc ha'
  rw [PChain.depth_toChain, pchain_len] at E₃
  have hb : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (Silmaril.coprod (tailTy R) (R 0)))
      (.case (.bv 0) (pl (.bv 0) (postI (Morphism.CaseIter.embed (tailL g R)))) (pl (.bv 0) (postI (flatTm c.code))))
      (Silmaril.coprod PB (Silmaril.coprod (tailTy R) (R 0))) :=
    .case .bv (pl_hasType .bv hr) (pl_hasType .bv (postI_hasType hX))
  have E₄ : Equiv pe Γ₀ BoundCtx.nil
      (.iter (.let₁ (Morphism.CaseIter.embed (injL i.val a)) swapI)
        (.case (.bv 0) (pl (.bv 0) (postI (Morphism.CaseIter.embed (tailL g R)))) (pl (.bv 0) (postI (flatTm c.code)))))
      (.iter (.let₁ (Morphism.CaseIter.embed (injL i.val a)) swapI)
        (.case (.bv 0) (pl (.bv 0) (postI (Morphism.CaseIter.embed (tailL g R))))
          ((c.pchain.toChain (postL (flatL c.lastSeg))).batch (.bv 0)))) PB :=
    .iter (.refl ha') (.case (.refl .bv) (.refl (pl_hasType .bv hr)) eRow')
  rw [rowEntry, embed_injlL, PChain.embed_splitTm, embed_postL]
  exact E₁.trans (E₂.trans (E₄.trans E₃))

end Graph

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
