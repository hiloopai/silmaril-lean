module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Prefix.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Thms

/-! # Proofs: prefixed one-request blocks survive substitution and reparameterization -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

variable {Φ : Type}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ

theorem prefixOneRequest_bsubst {labels : Nat} : ∀ {n m : Nat} {σ : Fin n → LTm m}, (∀ i, opFree (σ i) = true) →
    ∀ (f : Flat Φ labels n), prefixOneRequest f = true → prefixOneRequest (f.bsubst σ) = true
  | _, _, σ, hσ, .let₁ a k, h => by
    simp only [prefixOneRequest, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Flat.bsubst, prefixOneRequest, Bool.or_eq_true, Bool.and_eq_true]
    rcases h with h | ⟨ha, hk⟩
    · exact Or.inl (oneRequestBlock_bsubst' hσ (.let₁ a k) h)
    · exact Or.inr ⟨opFree_bsubst' hσ a ha, prefixOneRequest_bsubst (opFree_upSub' hσ) k hk⟩
  | _, _, σ, hσ, .let₂ a k, h => by
    simp only [prefixOneRequest, Bool.and_eq_true] at h
    simp only [Flat.bsubst, prefixOneRequest, Bool.and_eq_true]
    exact ⟨opFree_bsubst' hσ a h.1, prefixOneRequest_bsubst (opFree_upSub' (opFree_upSub' hσ)) k h.2⟩
  | _, _, _, _, .br _ _, h => by simp [prefixOneRequest] at h
  | _, _, _, _, .case _ _ _, h => by simp [prefixOneRequest] at h

theorem opFree_atTop {m : Nat} (t : LTm 1) (h : opFree t = true) : opFree (atTop (m := m) t) = true :=
  opFree_bsubst' (fun _ => rfl) t h

theorem flat_opFree_reparam {n exits : Nat} (enc : Fin n → LTm 1) (henc : ∀ k, opFree (enc k) = true) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m), Flat.opFree f = true → Flat.opFree (f.reparam enc) = true
  | _, .br i a, h => by
    by_cases hi : i.val < n
    · rw [reparam_br_lt enc i a hi]
      simp only [Flat.opFree] at h ⊢
      simp [h, opFree_atTop _ (henc _)]
    · rw [reparam_br_ge enc i a hi]
      exact h
  | _, .let₁ a b, h => by
    simp only [Flat.opFree, Bool.and_eq_true, Flat.reparam] at h ⊢
    exact ⟨h.1, flat_opFree_reparam enc henc b h.2⟩
  | _, .let₂ a b, h => by
    simp only [Flat.opFree, Bool.and_eq_true, Flat.reparam] at h ⊢
    exact ⟨h.1, flat_opFree_reparam enc henc b h.2⟩
  | _, .case e l r, h => by
    simp only [Flat.opFree, Bool.and_eq_true, Flat.reparam] at h ⊢
    exact ⟨⟨h.1.1, flat_opFree_reparam enc henc l h.1.2⟩, flat_opFree_reparam enc henc r h.2⟩

theorem prefixOneRequest_reparam {n exits : Nat} (enc : Fin n → LTm 1) (henc : ∀ k, opFree (enc k) = true) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m), prefixOneRequest f = true → prefixOneRequest (f.reparam enc) = true
  | _, .let₁ a k, h => by
    simp only [prefixOneRequest, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [Flat.reparam, prefixOneRequest, Bool.or_eq_true, Bool.and_eq_true]
    rcases h with h | ⟨ha, hk⟩
    · refine Or.inl ?_
      cases a with
      | op f x =>
        simp only [oneRequestBlock, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, flat_opFree_reparam enc henc k h.2⟩
      | _ => simp [oneRequestBlock] at h
    · exact Or.inr ⟨ha, prefixOneRequest_reparam enc henc k hk⟩
  | _, .let₂ a k, h => by
    simp only [prefixOneRequest, Bool.and_eq_true] at h
    simp only [Flat.reparam, prefixOneRequest, Bool.and_eq_true]
    exact ⟨h.1, prefixOneRequest_reparam enc henc k h.2⟩
  | _, .br _ _, h => by simp [prefixOneRequest] at h
  | _, .case _ _ _, h => by simp [prefixOneRequest] at h

/-- **Every reparameterized row is a prefixed one-request block.** -/
theorem prefixOneRequest_reparam_block {n exits : Nat} (g : FiniteCFG Φ n exits 0) (enc dec : Fin n → LTm 1)
    (henc : ∀ k, opFree (enc k) = true) (hdec : ∀ k, opFree (dec k) = true)
    (hpre : ∀ k, prefixOneRequest (g.block k) = true) (k : Fin n) :
    prefixOneRequest ((g.reparam enc dec).block k) = true := by
  show prefixOneRequest (.let₁ (dec k) (((g.block k).reparam enc).bsubst fun _ => .bv 0)) = true
  simp only [prefixOneRequest, Bool.or_eq_true, Bool.and_eq_true]
  exact Or.inr ⟨hdec k, prefixOneRequest_bsubst (fun _ => rfl) _
    (prefixOneRequest_reparam enc henc _ (hpre k))⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
