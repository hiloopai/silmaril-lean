module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Dispatch

/-! # Proofs: specialization commutes with compilation -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetIter.LocallyNameless renaming Tm → ITm

universe u

variable {Φ : Type u}

section Emit

variable {blocks exits : Nat}

theorem bsubst_inj {n m : Nat} (σ : Fin n → ITm Empty Φ m) :
    ∀ (i : Nat) (v : ITm Empty Φ n), ITm.bsubst σ (Positional.Iter.inj i v) = Positional.Iter.inj i (ITm.bsubst σ v)
  | 0, _ => rfl
  | i + 1, v => by simp only [Positional.Iter.inj, ITm.bsubst, bsubst_inj σ i v]

theorem bsubst_routeTm {n m : Nat} (σ : Fin n → ITm Empty Φ m) (i : Fin (blocks + exits)) (v : ITm Empty Φ n) :
    ITm.bsubst σ (routeTm i v) = routeTm i (ITm.bsubst σ v) := by
  unfold routeTm
  split <;> simp [ITm.bsubst, bsubst_inj]

/-- **Emitters**: compiled flat code commutes with substitution. -/
theorem flatTm_bsubst : ∀ {n m : Nat} (σ : Fin n → LetCase.LocallyNameless.Tm Empty Φ m)
    (f : Flat Φ (blocks + exits) n),
    ITm.bsubst (fun i => Morphism.CaseIter.embed (σ i)) (flatTm f) = flatTm (f.bsubst σ)
  | _, _, σ, .br i a => by
    simp only [flatTm, Flat.bsubst, bsubst_routeTm, Morphism.CaseIter.embed_bsubst]
  | _, _, σ, .let₁ a b => by
    simp only [flatTm, Flat.bsubst, ITm.bsubst, Morphism.CaseIter.embed_bsubst]
    rw [← Morphism.CaseIter.embed_upSub, flatTm_bsubst]
  | _, _, σ, .let₂ a b => by
    simp only [flatTm, Flat.bsubst, ITm.bsubst, Morphism.CaseIter.embed_bsubst]
    rw [← Morphism.CaseIter.embed_upSub, ← Morphism.CaseIter.embed_upSub, flatTm_bsubst]
  | _, _, σ, .case e l r => by
    simp only [flatTm, Flat.bsubst, ITm.bsubst, Morphism.CaseIter.embed_bsubst]
    rw [← Morphism.CaseIter.embed_upSub, flatTm_bsubst, flatTm_bsubst]

end Emit

section Dispatch

/-- A substitution of the captures, lifted under `k + 1` binders. -/
def upN {c c' : Nat} (σ : Fin c → ITm Empty Φ c') : (k : Nat) → Fin (c + k + 1) → ITm Empty Φ (c' + k + 1)
  | 0 => ITm.upSub σ
  | k + 1 => ITm.upSub (upN σ k)

theorem upN_bv0 {c c' : Nat} (σ : Fin c → ITm Empty Φ c') : ∀ k, upN σ k 0 = .bv 0
  | 0 => rfl
  | _ + 1 => rfl

theorem upN_old {c c' : Nat} (σ : Fin c → ITm Empty Φ c') :
    ∀ (k : Nat) (j : Fin c), upN σ k ⟨j.val + 1 + k, by omega⟩ =
      ITm.rename (fun x => ⟨x.val + (k + 1), by omega⟩) (σ j)
  | 0, j => by
    show ITm.upSub σ (Fin.succ j) = _
    simp only [ITm.upSub, Fin.cases_succ, ITm.lift]
    rfl
  | k + 1, j => by
    show ITm.upSub (upN σ k) (Fin.succ ⟨j.val + 1 + k, by omega⟩) = _
    simp only [ITm.upSub, Fin.cases_succ, ITm.lift, upN_old σ k j, ITm.rename_comp]
    apply ITm.rename_congr
    intro x
    apply Fin.ext
    simp
    omega

/-- **Block weakening**: the dispatch's weakened block code commutes with the
lifted substitution. -/
theorem bsubst_underIter {c c' : Nat} (σ : Fin c → ITm Empty Φ c') (k : Nat) (t : ITm Empty Φ (c + 1)) :
    ITm.bsubst (upN σ k) (underIter k t) = underIter k (ITm.bsubst (ITm.upSub σ) t) := by
  rw [underIter_eq, underIter_eq, ITm.bsubst_rename, ITm.rename_bsubst]
  refine ITm.bsubst_congr (fun i => ?_) t
  refine Fin.cases ?_ (fun j => ?_) i
  · show upN σ k (skipMap k 0) = ITm.rename (skipMap k) (ITm.upSub σ 0)
    rw [show skipMap (c := c) k 0 = 0 from Fin.ext (by simp [skipMap]), upN_bv0]
    rfl
  · show upN σ k (skipMap k j.succ) = ITm.rename (skipMap k) (ITm.upSub σ j.succ)
    rw [show skipMap (c := c) k j.succ = ⟨j.val + 1 + k, by omega⟩ from Fin.ext (by simp [skipMap]), upN_old]
    simp only [ITm.upSub, Fin.cases_succ, ITm.lift, ITm.rename_comp]
    apply ITm.rename_congr
    intro x
    apply Fin.ext
    simp [skipMap]
    omega

variable {τ : Type u} [TypeFormers τ]

omit [TypeFormers τ] in
/-- **Dispatch**: the case tree on the packed state commutes with the lifted
substitution whenever every row's code does. -/
theorem bsubst_dispatchG {c c' : Nat} (σ : Fin c → ITm Empty Φ c') : ∀ (Ls : List τ)
    (code : (i : Nat) → i < Ls.length → (k : Nat) → ITm Empty Φ (c + k + 1))
    (code' : (i : Nat) → i < Ls.length → (k : Nat) → ITm Empty Φ (c' + k + 1)),
    (∀ i h k, ITm.bsubst (upN σ k) (code i h k) = code' i h k) →
    ∀ k, ITm.bsubst (upN σ k) (dispatchG Ls code k) = dispatchG Ls code' k
  | [], _, _, _, k => by
    simp only [dispatchG, ITm.bsubst, upN_bv0]
  | _ :: Ls, code, code', hc, k => by
    simp only [dispatchG, ITm.bsubst, upN_bv0]
    rw [show ITm.upSub (upN σ k) = upN σ (k + 1) from rfl, hc,
      bsubst_dispatchG σ Ls _ _ (fun i h k => hc (i + 1) _ k) (k + 1)]

end Dispatch

section Graph

variable {τ : Type u} [TypeFormers τ] {blocks exits c c' : Nat}

omit [TypeFormers τ] in
/-- **The outer loop**: compiling a specialized graph is substituting the
compiled graph, exactly. -/
theorem graphTm_bsubst (σ : Fin c → LetCase.LocallyNameless.Tm Empty Φ c') (g : FiniteCFG Φ blocks exits c)
    (R : Fin blocks → τ) :
    ITm.bsubst (fun i => Morphism.CaseIter.embed (σ i)) (graphTm g R) = graphTm (g.bsubst σ) R := by
  simp only [graphTm, ITm.bsubst]
  rw [flatTm_bsubst]
  congr 2
  rw [show ITm.upSub (ITm.upSub fun i => Morphism.CaseIter.embed (σ i)) =
    upN (fun i => Morphism.CaseIter.embed (σ i)) 1 from rfl]
  refine bsubst_dispatchG _ _ _ _ (fun i h k => ?_) 1
  simp only [graphCode]
  rw [bsubst_underIter, ← Morphism.CaseIter.embed_upSub, flatTm_bsubst]
  rfl

end Graph

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
