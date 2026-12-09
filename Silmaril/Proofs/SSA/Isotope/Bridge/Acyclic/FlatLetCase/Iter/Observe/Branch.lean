module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Branch.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Capture.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Thms

/-! # Proofs: specializing and normalizing capture branches -/

public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

section Syntax

variable {Φ : Type}

theorem opFree_lift {n : Nat} (a : LetCase.LocallyNameless.Tm Empty Φ n) (h : opFree a = true) :
    opFree a.lift = true :=
  opFree_upSub' (σ := fun _ : Fin 1 => a) (fun _ => h) 1

theorem isSide_lift {n : Nat} (e : LetCase.LocallyNameless.Tm Empty Φ n) (h : isSide e = true) :
    isSide e.lift = true := by
  cases e with
  | inl a => exact opFree_lift a h
  | inr a => exact opFree_lift a h
  | _ => simp [isSide] at h

/-- **Specialization turns open capture branches into closed branch code.** -/
theorem branchSpec_bsubst : ∀ {L m k : Nat} (d : Nat) (f : Flat Φ L m)
    (τ : Fin m → LetCase.LocallyNameless.Tm Empty Φ k),
    fwdTree d f = true → (∀ j : Fin m, d < j.val → isSide (τ j) = true) → branchSpec (f.bsubst τ) = true
  | _, _, _, _, .br i a, τ, h, _ => by
    cases a <;> simp_all [fwdTree, Flat.bsubst, branchSpec, LetCase.LocallyNameless.Tm.bsubst]
  | _, _, _, d, .case e l r, τ, h, hτ => by
    cases e with
    | bv k =>
      simp only [fwdTree, Bool.and_eq_true, decide_eq_true_eq] at h
      have hup : ∀ j : Fin _, d + 1 < j.val → isSide (LetCase.LocallyNameless.Tm.upSub τ j) = true := by
        intro j hj
        induction j using Fin.cases with
        | zero => simp at hj
        | succ j =>
          exact isSide_lift _ (hτ j (by simp at hj; omega))
      simp only [Flat.bsubst, branchSpec, Bool.and_eq_true]
      exact ⟨⟨hτ k h.1.1, branchSpec_bsubst (d + 1) l _ h.1.2 hup⟩, branchSpec_bsubst (d + 1) r _ h.2 hup⟩
    | _ => simp [fwdTree] at h
  | _, _, _, _, .let₁ _ _, _, h, _ => by simp [fwdTree] at h
  | _, _, _, _, .let₂ _ _, _, h, _ => by simp [fwdTree] at h

theorem pickNorm_of_pick {L m : Nat} (f : Flat Φ L m) {t : Fin L} (h : f.pick = some t) :
    f.pickNorm = .br t .unit := by
  unfold Flat.pickNorm
  rw [h]

theorem pick_some : ∀ {L m : Nat} (f : Flat Φ L m), branchSpec f = true → ∃ i, f.pick = some i
  | _, _, .br i _, _ => ⟨i, rfl⟩
  | _, _, .case e l r, h => by
    simp only [branchSpec, Bool.and_eq_true] at h
    cases e with
    | inl a => exact pick_some l h.1.2
    | inr a => exact pick_some r h.2
    | _ => simp [isSide] at h
  | _, _, .let₁ _ _, h => by simp [branchSpec] at h
  | _, _, .let₂ _ _, h => by simp [branchSpec] at h

end Syntax

section Typed

open SSA.FiniteSum (append)
open LetIter.LocallyNameless (HasType Equiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {R : Fin n → Ty α}
  {D : Fin exits → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

omit [HasTy Φ (Ty α)] in
theorem pure_of_opFree : ∀ {m : Nat} (t : LetCase.LocallyNameless.Tm Empty Φ m), opFree t = true →
    LetCase.LocallyNameless.Pure pe t
  | _, .fv _, _ => .fv
  | _, .bv _, _ => .bv
  | _, .op _ _, h => by simp [opFree] at h
  | _, .let₁ a b, h => by
    simp only [opFree, Bool.and_eq_true] at h
    exact .let₁ (pure_of_opFree a h.1) (pure_of_opFree b h.2)
  | _, .unit, _ => .unit
  | _, .pair a b, h => by
    simp only [opFree, Bool.and_eq_true] at h
    exact .pair (pure_of_opFree a h.1) (pure_of_opFree b h.2)
  | _, .let₂ a b, h => by
    simp only [opFree, Bool.and_eq_true] at h
    exact .let₂ (pure_of_opFree a h.1) (pure_of_opFree b h.2)
  | _, .inl a, h => .inl (pure_of_opFree a h)
  | _, .inr a, h => .inr (pure_of_opFree a h)
  | _, .case e l r, h => by
    simp only [opFree, Bool.and_eq_true] at h
    exact .case (pure_of_opFree e h.1.1) (pure_of_opFree l h.1.2) (pure_of_opFree r h.2)
  | _, .abort a, h => .abort (pure_of_opFree a h)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem bsubst_inj_unit {m k : Nat} (σ : Fin m → LetIter.LocallyNameless.Tm Empty Φ k) :
    ∀ i : Nat, LetIter.LocallyNameless.Tm.bsubst σ (Positional.Iter.inj i .unit) = Positional.Iter.inj i .unit
  | 0 => rfl
  | i + 1 => by
    show LetIter.LocallyNameless.Tm.inr (LetIter.LocallyNameless.Tm.bsubst σ (Positional.Iter.inj i .unit)) = _
    rw [bsubst_inj_unit σ i]
    rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem instantiate_br_unit {m : Nat} (i : Fin (n + exits)) (a : LetIter.LocallyNameless.Tm Empty Φ m) :
    (flatTm (.br i .unit : Flat Φ (n + exits) (m + 1))).instantiate a = flatTm (.br i .unit : Flat Φ (n + exits) m) := by
  simp only [flatTm, routeTm, LetIter.LocallyNameless.Tm.instantiate]
  split
  · show LetIter.LocallyNameless.Tm.inr (LetIter.LocallyNameless.Tm.bsubst _ (Positional.Iter.inj _ _)) = _
    rw [show (Morphism.CaseIter.embed (LetCase.LocallyNameless.Tm.unit : LetCase.LocallyNameless.Tm Empty Φ (m + 1)))
      = .unit from rfl, bsubst_inj_unit]
    rfl
  · show LetIter.LocallyNameless.Tm.inl (LetIter.LocallyNameless.Tm.bsubst _ (Positional.Iter.inj _ _)) = _
    rw [show (Morphism.CaseIter.embed (LetCase.LocallyNameless.Tm.unit : LetCase.LocallyNameless.Tm Empty Φ (m + 1)))
      = .unit from rfl, bsubst_inj_unit]
    rfl

omit [HasEff Φ ε] in
/-- The selected destination takes a `unit` payload. -/
theorem pick_type : ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (n + exits) m},
    Body Φ (append R D) γ f → branchSpec f = true → ∀ i, f.pick = some i → append R D i = .unit
  | _, _, _, .br j ⟨t, dt⟩, h, i, hp => by
    cases t <;> simp [branchSpec] at h
    simp only [Flat.pick, Option.some.injEq] at hp
    subst hp
    generalize append R D j = T at dt
    cases dt
    rfl
  | _, _, _, .case ⟨e, _⟩ bl br, h, i, hp => by
    simp only [branchSpec, Bool.and_eq_true] at h
    cases e with
    | inl a => exact pick_type bl h.1.2 i hp
    | inr a => exact pick_type br h.2 i hp
    | _ => simp [isSide] at h
  | _, _, _, .let₁ _ _, h, _, _ => by simp [branchSpec] at h
  | _, _, _, .let₂ _ _, h, _, _ => by simp [branchSpec] at h

/-- **Closed branch code normalizes to its selected unit jump**, by
`caseBeta` and `letBeta`. -/
theorem pick_norm : ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (n + exits) m},
    Body Φ (append R D) γ f → branchSpec f = true → ∀ i : Fin (n + exits), f.pick = some i →
    append R D i = .unit →
    Equiv pe Γ₀ γ (flatTm f) (flatTm (.br i .unit : Flat Φ (n + exits) m)) (flatTy R D)
  | _, γ, _, .br j ⟨t, dt⟩, h, i, hp, _ => by
    cases t <;> simp [branchSpec] at h
    simp only [Flat.pick, Option.some.injEq] at hp
    subst hp
    exact .refl (Body.br (L := append R D) (γ := γ) j ⟨.unit, dt⟩).iterD.toHasType
  | _, γ, _, .case ⟨e, de⟩ bl br, h, i, hp, hu => by
    simp only [branchSpec, Bool.and_eq_true] at h
    have hbr : ∀ {k : Nat} (δ : BoundCtx (Ty α) k),
        HasType Φ Γ₀ δ (flatTm (.br i .unit : Flat Φ (n + exits) k)) (flatTy R D) :=
      fun δ => (Body.br (γ := δ) i ⟨.unit, castLD hu.symm .unit⟩).iterD.toHasType
    cases e with
    | inl a =>
      cases de with
      | inl da =>
        have ha := Morphism.CaseIter.embed_hasType da.toHasType
        have e₁ := Equiv.caseBetaL (pureEff := pe) ha bl.iterD.toHasType br.iterD.toHasType
        have e₂ : Equiv pe Γ₀ γ (.let₁ (Morphism.CaseIter.embed a) (flatTm _))
            (.let₁ (Morphism.CaseIter.embed a) (flatTm (.br i .unit : Flat Φ (n + exits) _))) (flatTy R D) :=
          .let₁ (.refl ha) (pick_norm bl h.1.2 i hp hu)
        have e₃ := Equiv.letBeta (pureEff := pe) (Morphism.CaseIter.embed_pure (pure_of_opFree a h.1.1)) ha (hbr _)
        rw [instantiate_br_unit] at e₃
        exact e₁.trans (e₂.trans e₃)
    | inr a =>
      cases de with
      | inr da =>
        have ha := Morphism.CaseIter.embed_hasType da.toHasType
        have e₁ := Equiv.caseBetaR (pureEff := pe) ha bl.iterD.toHasType br.iterD.toHasType
        have e₂ : Equiv pe Γ₀ γ (.let₁ (Morphism.CaseIter.embed a) (flatTm _))
            (.let₁ (Morphism.CaseIter.embed a) (flatTm (.br i .unit : Flat Φ (n + exits) _))) (flatTy R D) :=
          .let₁ (.refl ha) (pick_norm br h.2 i hp hu)
        have e₃ := Equiv.letBeta (pureEff := pe) (Morphism.CaseIter.embed_pure (pure_of_opFree a h.1.1)) ha (hbr _)
        rw [instantiate_br_unit] at e₃
        exact e₁.trans (e₂.trans e₃)
    | _ => simp [isSide] at h
  | _, _, _, .let₁ _ _, h, _, _, _ => by simp [branchSpec] at h
  | _, _, _, .let₂ _ _, h, _, _, _ => by simp [branchSpec] at h

end Typed

section Open

open SSA.FiniteSum (append)
open LetIter.LocallyNameless (HasType Equiv)
open LetIter.LocallyNameless renaming Tm → ITm
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits c : Nat} {D : Fin exits → Ty α}
  {β : BoundCtx (Ty α) c}

local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem opFree_valTm' {n : Nat} : ∀ (T : Ty α) (v : CVal α Φ T), opFree (valTm (n := n) T v) = true
  | .unit, _ => rfl
  | .coprod A _, .inl v => opFree_valTm' A v
  | .coprod _ B, .inr v => opFree_valTm' B v
  | .empty, v => v.elim
  | .base _, _ => rfl
  | .product _ _, _ => rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem isSide_valTm {n : Nat} : ∀ (T : Ty α), (∃ A B, T = .coprod A B) → ∀ v : CVal α Φ T,
    isSide (valTm (n := n) T v) = true := by
  rintro T ⟨A, B, rfl⟩ v
  rcases v with v | v
  · exact opFree_valTm' _ _
  · exact opFree_valTm' _ _

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem isSide_upSub_valσ (hβc : ∀ i, ∃ A B, β.get i = .coprod A B) (ρ : BoundEnv (CVal α Φ) β) :
    ∀ j : Fin (c + 1), 0 < j.val → isSide (LetCase.LocallyNameless.Tm.upSub (valσ (Φ' := Φ) β ρ) j) = true := by
  intro j hj
  induction j using Fin.cases with
  | zero => simp at hj
  | succ i => exact isSide_lift _ (isSide_valTm _ (hβc i) (ρ i))

/-- **Per-valuation certificates from capture-branch rows.** -/
theorem cert_of_branch (hβ : ∀ i, IsEnum (β.get i)) (hβc : ∀ i, ∃ A B, β.get i = .coprod A B)
    {n : Nat} {G : FiniteCFG Φ n exits c} {RG : Fin n → Ty α} (wG : Witness G β RG D) (hRG : ∀ j, IsEnum (RG j))
    {sil : Fin n → Bool} {sp : Fin n} (hu : ∀ s, sil s = true → RG s = .unit)
    (hf : ∀ s, sil s = true → fwdTree 0 (G.block s) = true)
    (hs : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ c', diverges ((G.bsubst (valσ β ρ)).branchNorm sil) sil c' = true →
      diverges ((G.bsubst (valσ β ρ)).branchNorm sil) sil sp = true)
    (hvr : ∀ j, sil j = false → oneRequestBlock (G.block j) = true)
    {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ c} (he : G.entry = .br i a)
    (hi : i.val < n) (hv : sil ⟨i.val, hi⟩ = false) (hfa : opFree a = true)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a (RG ⟨i.val, hi⟩)) :
    ∃ C : BoundEnv (CVal α Φ) β → ClassCert α Φ pe D, ∀ ρ,
      Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm (G.bsubst (valσ β ρ)) RG) (graphTm (C ρ).g (C ρ).R) PB := by
  have hσ : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ j, opFree (valσ (Φ' := Φ) β ρ j) = true := fun ρ j => opFree_valσ β ρ j
  -- the specialized silent rows are closed branch code
  have hbs : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ s, sil s = true → branchSpec ((G.bsubst (valσ β ρ)).block s) = true :=
    fun ρ s hs' => branchSpec_bsubst 0 _ _ (hf s hs') (isSide_upSub_valσ hβc ρ)
  have hsel : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ s, sil s = true →
      ∃ t, ((G.bsubst (valσ β ρ)).block s).pick = some t := fun ρ s hs' => pick_some _ (hbs ρ s hs')
  have hval := fun ρ : BoundEnv (CVal α Φ) β =>
    mrun_opFree' (da.bsubst (valDS β hβ ρ)) (opFree_bsubst' (hσ ρ) a hfa) env₀
  have hnb : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ s (hs' : sil s = true),
      ((G.bsubst (valσ β ρ)).branchNorm sil).block s = .br (hsel ρ s hs').choose .unit := by
    intro ρ s hs'
    simp only [FiniteCFG.branchNorm, hs', ↓reduceIte]
    exact pickNorm_of_pick _ (hsel ρ s hs').choose_spec
  have hnv : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ s, sil s = false →
      ((G.bsubst (valσ β ρ)).branchNorm sil).block s = (G.bsubst (valσ β ρ)).block s := by
    intro ρ s hs'
    simp [FiniteCFG.branchNorm, hs']
  have htype : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ s (hs' : sil s = true),
      append RG D (hsel ρ s hs').choose = .unit := fun ρ s hs' =>
    pick_type ((wG.bsubst (valDS β hβ ρ)).block s) (hbs ρ s hs') _ (hsel ρ s hs').choose_spec
  let wN : ∀ ρ : BoundEnv (CVal α Φ) β, Witness ((G.bsubst (valσ β ρ)).branchNorm sil) BoundCtx.nil RG D :=
    fun ρ =>
    { entry := (wG.bsubst (valDS β hβ ρ)).entry
      block := fun s =>
        if hs' : sil s = true then
          (congrArg (Body Φ (append RG D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (RG s))) (hnb ρ s hs')).mpr
            (Body.br _ ⟨.unit, castLD (htype ρ s hs').symm .unit⟩)
        else
          (congrArg (Body Φ (append RG D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (RG s)))
            (hnv ρ s (by simpa using hs'))).mpr ((wG.bsubst (valDS β hβ ρ)).block s) }
  refine ⟨fun ρ => {
    rows := n, g := (G.bsubst (valσ β ρ)).branchNorm sil, R := RG, w := wN ρ, silent := sil, spin := sp,
    fwd := ⟨hu, fun s hs' => ⟨_, .unit, hnb ρ s hs', rfl⟩⟩,
    hspin := hs ρ, enum := hRG,
    visible := fun j hj => by
      rw [hnv ρ j hj]
      exact oneRequestBlock_bsubst' (opFree_upSub' (hσ ρ)) _ (hvr j hj),
    entryRow := i, entryArg := a.bsubst (valσ β ρ),
    hentry := by simp [FiniteCFG.branchNorm, FiniteCFG.bsubst, he, Flat.bsubst], hi := hi, hv := hv,
    da := da.bsubst (valDS β hβ ρ), val := (hval ρ).choose,
    ha := fun ch => (hval ρ).choose_spec _ }, fun ρ => ?_⟩
  refine graphTm_block_congr' (wG.bsubst (valDS β hβ ρ)) rfl fun s => ?_
  by_cases hs' : sil s = true
  · show Equiv pe _ _ _ (flatTm (((G.bsubst (valσ β ρ)).branchNorm sil).block s)) _
    rw [hnb ρ s hs']
    exact pick_norm ((wG.bsubst (valDS β hβ ρ)).block s) (hbs ρ s hs') _ (hsel ρ s hs').choose_spec (htype ρ s hs')
  · show Equiv pe _ _ _ (flatTm (((G.bsubst (valσ β ρ)).branchNorm sil).block s)) _
    rw [hnv ρ s (by simpa using hs')]
    exact .refl ((wG.bsubst (valDS β hβ ρ)).block s).iterD.toHasType

/-- **The specialized graph is derivably its branch normalization**, with a
typing witness for the normalized table. -/
theorem branchNorm_equiv (hβ : ∀ i, IsEnum (β.get i)) (hβc : ∀ i, ∃ A B, β.get i = .coprod A B)
    {n : Nat} {G : FiniteCFG Φ n exits c} {RG : Fin n → Ty α} (wG : Witness G β RG D)
    {sil : Fin n → Bool} (hf : ∀ s, sil s = true → fwdTree 0 (G.block s) = true) (ρ : BoundEnv (CVal α Φ) β) :
    ∃ _ : Witness ((G.bsubst (valσ β ρ)).branchNorm sil) BoundCtx.nil RG D,
      Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm (G.bsubst (valσ β ρ)) RG)
        (graphTm ((G.bsubst (valσ β ρ)).branchNorm sil) RG) PB := by
  have hbs : ∀ s, sil s = true → branchSpec ((G.bsubst (valσ β ρ)).block s) = true :=
    fun s hs' => branchSpec_bsubst 0 _ _ (hf s hs') (isSide_upSub_valσ hβc ρ)
  have hsel : ∀ s, sil s = true → ∃ t, ((G.bsubst (valσ β ρ)).block s).pick = some t :=
    fun s hs' => pick_some _ (hbs s hs')
  have hnb : ∀ s (hs' : sil s = true),
      ((G.bsubst (valσ β ρ)).branchNorm sil).block s = .br (hsel s hs').choose .unit := by
    intro s hs'
    simp only [FiniteCFG.branchNorm, hs', ↓reduceIte]
    exact pickNorm_of_pick _ (hsel s hs').choose_spec
  have hnv : ∀ s, sil s = false →
      ((G.bsubst (valσ β ρ)).branchNorm sil).block s = (G.bsubst (valσ β ρ)).block s := by
    intro s hs'
    simp [FiniteCFG.branchNorm, hs']
  have htype : ∀ s (hs' : sil s = true), append RG D (hsel s hs').choose = .unit := fun s hs' =>
    pick_type ((wG.bsubst (valDS β hβ ρ)).block s) (hbs s hs') _ (hsel s hs').choose_spec
  refine ⟨{ entry := (wG.bsubst (valDS β hβ ρ)).entry
            block := fun s =>
              if hs' : sil s = true then
                (congrArg (Body Φ (append RG D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (RG s))) (hnb s hs')).mpr
                  (Body.br _ ⟨.unit, castLD (htype s hs').symm .unit⟩)
              else
                (congrArg (Body Φ (append RG D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (RG s)))
                  (hnv s (by simpa using hs'))).mpr ((wG.bsubst (valDS β hβ ρ)).block s) }, ?_⟩
  refine graphTm_block_congr' (wG.bsubst (valDS β hβ ρ)) rfl fun s => ?_
  by_cases hs' : sil s = true
  · show Equiv pe _ _ _ (flatTm (((G.bsubst (valσ β ρ)).branchNorm sil).block s)) _
    rw [hnb s hs']
    exact pick_norm ((wG.bsubst (valDS β hβ ρ)).block s) (hbs s hs') _ (hsel s hs').choose_spec (htype s hs')
  · show Equiv pe _ _ _ (flatTm (((G.bsubst (valσ β ρ)).branchNorm sil).block s)) _
    rw [hnv s (by simpa using hs')]
    exact .refl ((wG.bsubst (valDS β hβ ρ)).block s).iterD.toHasType

/-- **Observations at a valuation are those of the normalized table.** -/
theorem region_obs_branchNorm [DecidableEq α] (hβ : ∀ i, IsEnum (β.get i))
    (hβc : ∀ i, ∃ A B, β.get i = .coprod A B) {n : Nat} {G : FiniteCFG Φ n exits c} {RG : Fin n → Ty α}
    (wG : Witness G β RG D) {sil : Fin n → Bool} (hf : ∀ s, sil s = true → fwdTree 0 (G.block s) = true)
    {ch : Choice α Φ} (htot : ChoiceTotal pe ch) (ρ : BoundEnv (CVal α Φ) β) :
    obs PB ((region (choicePrimitive pe ch) (encEnv ρ) G.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) =
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
        ((G.bsubst (valσ β ρ)).branchNorm sil).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := by
  obtain ⟨wN, E⟩ := branchNorm_equiv (pe := pe) hβ hβc wG hf ρ
  exact (obs_specialize' htot wG hβ ρ).symm.trans
    ((wG.bsubst (valDS β hβ ρ)).region_obs_eq_of_abortEquiv htot wN (.equiv E) env₀)

variable [DecidableEq α] {blocks blocks' : Nat} {g : FiniteCFG Φ blocks exits c} {g' : FiniteCFG Φ blocks' exits c}
  {R : Fin blocks → Ty α} {R' : Fin blocks' → Ty α}

/-- **The open converse for capture-branch silent rows.** -/
theorem Witness.regionValidity_iff_obs_branch_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (hβc : ∀ i, ∃ A B, β.get i = .coprod A B)
    (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {silent : Fin blocks → Bool} {silent' : Fin blocks' → Bool} {spin : Fin blocks} {spin' : Fin blocks'}
    (hunit : ∀ s, silent s = true → R s = .unit) (hunit' : ∀ s, silent' s = true → R' s = .unit)
    (hfwd : ∀ s, silent s = true → fwdTree 0 (g.block s) = true)
    (hfwd' : ∀ s, silent' s = true → fwdTree 0 (g'.block s) = true)
    (hspin : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ c', diverges ((g.bsubst (valσ β ρ)).branchNorm silent) silent c' = true →
      diverges ((g.bsubst (valσ β ρ)).branchNorm silent) silent spin = true)
    (hspin' : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ c', diverges ((g'.bsubst (valσ β ρ)).branchNorm silent') silent' c' = true →
      diverges ((g'.bsubst (valσ β ρ)).branchNorm silent') silent' spin' = true)
    (hvisR : ∀ j, silent j = false → oneRequestBlock (g.block j) = true)
    (hvisR' : ∀ j, silent' j = false → oneRequestBlock (g'.block j) = true)
    {i : Fin (blocks + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ c} (hentry : g.entry = .br i a)
    (hi : i.val < blocks) (hv : silent ⟨i.val, hi⟩ = false) (hfa : opFree a = true)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a (R ⟨i.val, hi⟩))
    {i' : Fin (blocks' + exits)} {a' : LetCase.LocallyNameless.Tm Empty Φ c} (hentry' : g'.entry = .br i' a')
    (hi' : i'.val < blocks') (hv' : silent' ⟨i'.val, hi'⟩ = false) (hfa' : opFree a' = true)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a' (R' ⟨i'.val, hi'⟩)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) := by
  obtain ⟨C, hC⟩ := cert_of_branch (pe := pe) hβ hβc w hR hunit hfwd hspin hvisR hentry hi hv hfa da
  obtain ⟨C', hC'⟩ := cert_of_branch (pe := pe) hβ hβc w' hR' hunit' hfwd' hspin' hvisR' hentry' hi' hv' hfa' da'
  exact Witness.regionValidity_iff_obs_capture hvis w w' hg hg' hβ C C' hC hC'

end Open

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
