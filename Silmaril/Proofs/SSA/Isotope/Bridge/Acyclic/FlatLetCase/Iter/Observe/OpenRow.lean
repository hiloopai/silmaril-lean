module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenRow.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Thms
public import Silmaril.SSA.Isotope.LetCase.Thms

/-! # Proofs: specializing open row certificates -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.LocallyNameless (DerivSubst)

local notation "LTm" => LetCase.LocallyNameless.Tm Empty

section Syntax

variable {Φ : Type}

theorem upSub_comp' {n m k : Nat} (σ : Fin n → LTm Φ m) (θ : Fin m → LTm Φ k) (i : Fin (n + 1)) :
    (LetCase.LocallyNameless.Tm.upSub σ i).bsubst (LetCase.LocallyNameless.Tm.upSub θ) = LetCase.LocallyNameless.Tm.upSub (fun i => (σ i).bsubst θ) i :=
  Fin.cases rfl (fun j => LetCase.LocallyNameless.Tm.bsubst_lift θ (σ j)) i

theorem Flat.bsubst_congr {labels n m : Nat} {σ σ' : Fin n → LTm Φ m} (h : ∀ i, σ i = σ' i)
    (f : Flat Φ labels n) : f.bsubst σ = f.bsubst σ' := by
  rw [funext h]

theorem Flat.bsubst_comp {labels : Nat} : ∀ {n m k : Nat} (σ : Fin n → LTm Φ m) (θ : Fin m → LTm Φ k)
    (f : Flat Φ labels n), (f.bsubst σ).bsubst θ = f.bsubst (fun i => (σ i).bsubst θ)
  | _, _, _, σ, θ, .br _ a => by simp [Flat.bsubst, LetCase.LocallyNameless.Tm.bsubst_comp]
  | _, _, _, σ, θ, .let₁ a b => by
      simp only [Flat.bsubst, LetCase.LocallyNameless.Tm.bsubst_comp, Flat.bsubst_comp]
      exact congrArg _ (Flat.bsubst_congr (upSub_comp' σ θ) b)
  | _, _, _, σ, θ, .let₂ a b => by
      simp only [Flat.bsubst, LetCase.LocallyNameless.Tm.bsubst_comp, Flat.bsubst_comp]
      refine congrArg _ (Flat.bsubst_congr (fun i => ?_) b)
      rw [upSub_comp']
      exact congrArg (fun f => LetCase.LocallyNameless.Tm.upSub f i) (funext (upSub_comp' σ θ))
  | _, _, _, σ, θ, .case e l r => by
      simp only [Flat.bsubst, LetCase.LocallyNameless.Tm.bsubst_comp, Flat.bsubst_comp]
      rw [Flat.bsubst_congr (upSub_comp' σ θ) l, Flat.bsubst_congr (upSub_comp' σ θ) r]

/-- A closed term weakened is the same term placed deeper. -/
theorem closed_lift {m : Nat} (t : LTm Φ 0) (f : Fin 0 → LTm Φ m) :
    (t.bsubst f).lift = t.bsubst (Fin.elim0 : Fin 0 → LTm Φ (m + 1)) := by
  rw [LetCase.LocallyNameless.Tm.lift, LetCase.LocallyNameless.Tm.rename_bsubst]
  exact LetCase.LocallyNameless.Tm.bsubst_congr (fun i => i.elim0) t

theorem closed_lift_rename {m : Nat} (t : LTm Φ 0) (g : Fin 1 → LTm Φ m) :
    t.lift.bsubst g = t.bsubst (Fin.elim0 : Fin 0 → LTm Φ m) := by
  rw [LetCase.LocallyNameless.Tm.lift, LetCase.LocallyNameless.Tm.bsubst_rename]
  exact LetCase.LocallyNameless.Tm.bsubst_congr (fun i => i.elim0) t

theorem lift_hyp {m m' c : Nat} {σ : Fin c → LTm Φ 0} {τ : Fin m → LTm Φ m'} {θ : Fin c → LTm Φ m}
    (h : ∀ j, (θ j).bsubst τ = (σ j).bsubst Fin.elim0) (j : Fin c) :
    ((θ j).lift).bsubst (LetCase.LocallyNameless.Tm.upSub τ) = (σ j).bsubst Fin.elim0 := by
  rw [LetCase.LocallyNameless.Tm.bsubst_lift, h j, closed_lift]

/-- **Specialization commutes with capture-aware inlining.** When the inlining
substitution `θ` specializes to the closed values `σ`, specializing the
inlined code is the closed inlining (#8050) of the specialized parts. -/
theorem inlineC_bsubst {blocks exits c : Nat} (K : Flat Φ (blocks + exits) (c + 1)) (σ : Fin c → LTm Φ 0) :
    ∀ {m m' : Nat} (τ : Fin m → LTm Φ m') (θ : Fin c → LTm Φ m) (s : Flat Φ (1 + exits) m),
      (∀ j, (θ j).bsubst τ = (σ j).bsubst Fin.elim0) →
      (Flat.inlineC K θ s).bsubst τ = Flat.inlineAt (K.bsubst (LetCase.LocallyNameless.Tm.upSub σ)) (s.bsubst τ)
  | _, _, τ, θ, .br i a, h => by
      by_cases hi : i.val = 0
      · simp only [Flat.inlineC, hi, ↓reduceDIte, Flat.bsubst, Flat.inlineAt, Flat.bsubst_comp]
        refine congrArg _ (Flat.bsubst_congr (fun k => Fin.cases rfl (fun j => ?_) k) K)
        simp only [LetCase.LocallyNameless.Tm.upSub_succ]
        rw [lift_hyp h j, closed_lift_rename]
      · simp [Flat.inlineC, hi, Flat.bsubst, Flat.inlineAt]
  | _, _, τ, θ, .let₁ a b, h => by
      simp only [Flat.inlineC, Flat.bsubst, Flat.inlineAt]
      rw [inlineC_bsubst K σ _ _ b (lift_hyp h)]
  | _, _, τ, θ, .let₂ a b, h => by
      simp only [Flat.inlineC, Flat.bsubst, Flat.inlineAt]
      rw [inlineC_bsubst K σ _ _ b (lift_hyp (lift_hyp h))]
  | _, _, τ, θ, .case e l r, h => by
      simp only [Flat.inlineC, Flat.bsubst, Flat.inlineAt]
      rw [inlineC_bsubst K σ _ _ l (lift_hyp h), inlineC_bsubst K σ _ _ r (lift_hyp h)]

end Syntax

namespace ORowChain

variable {α Φ : Type} [HasTy Φ (Ty α)] {exits c blocks : Nat} {β : BoundCtx (Ty α) c}
  {R : Fin blocks → Ty α} {D : Fin exits → Ty α} {σ : Fin c → LTm Φ 0}
  (s : DerivSubst (Γ := (Ctx.nil : Ctx Empty (Ty α))) β BoundCtx.nil σ)

/-- **The specialized certificate certifies the specialized row.** -/
theorem spec_code : ∀ {A : Ty α} (o : ORowChain Φ β R D A), (o.spec s).code = o.code.bsubst (LetCase.LocallyNameless.Tm.upSub σ)
  | _, .last _ => rfl
  | _, .cons _ _ rest => by
      simp only [spec, RowChain.code, code]
      rw [inlineC_bsubst rest.code σ _ _ _ (fun j => ?_), spec_code rest]
      show (LetCase.LocallyNameless.Tm.upSub σ j.succ) = _
      rw [LetCase.LocallyNameless.Tm.upSub_succ, ← closed_lift (f := LetCase.LocallyNameless.Tm.bv), LetCase.LocallyNameless.Tm.bsubst_id]

theorem spec_mids : ∀ {A : Ty α} (o : ORowChain Φ β R D A),
    (o.spec s).mids = o.mids.map (Flat.bsubst (LetCase.LocallyNameless.Tm.upSub σ))
  | _, .last _ => rfl
  | _, .cons _ _ rest => by simp [spec, RowChain.mids, mids, spec_mids rest]

theorem spec_lastSeg : ∀ {A : Ty α} (o : ORowChain Φ β R D A),
    (o.spec s).lastSeg = o.lastSeg.bsubst (LetCase.LocallyNameless.Tm.upSub σ)
  | _, .last _ => rfl
  | _, .cons _ _ rest => spec_lastSeg rest

theorem spec_oneRequest (hσ : ∀ i, opFree (σ i) = true) {A : Ty α} (o : ORowChain Φ β R D A)
    (h : o.OneRequest) : (o.spec s).OneRequest := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [spec_mids, List.mem_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    exact oneRequestBlock_bsubst' (opFree_upSub' hσ) _ (h.1 t ht)
  · rw [spec_lastSeg]
    exact oneRequestBlock_bsubst' (opFree_upSub' hσ) _ h.2

theorem spec_enum : ∀ {A : Ty α} (o : ORowChain Φ β R D A), o.Enum → (o.spec s).Enum
  | _, .last _, _ => trivial
  | _, .cons _ _ rest, h => ⟨h.1, spec_enum rest h.2⟩

end ORowChain

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
