module

public import Silmaril.SSA.Krishnaswami.Dom.ContMonad.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Dom.ContMonad

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Dom/ContMonad.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open OmegaCompletePartialOrder Dom

namespace ContMonad

variable (M : ContMonad.{u}) {Δ Δ' A A' B C : Type u}

theorem iterF_cont (g : Δ × A → M.T (B ⊕ A)) : ωScottContinuous (M.iterF g) :=
  proof_iterF_cont M g

theorem pure_bind (v : Δ → A) (g : Δ × A → M.T B) :
    M.bindK (M.pure v) g = fun d => g (d, v d) := by
  funext d; exact M.ret_bind _ _

theorem bind_pure (f : Δ → M.T A) : M.bindK f (M.pure Prod.snd) = f := by
  funext d; exact M.bind_ret _

theorem bindK_assoc (f : Δ → M.T A) (g : Δ × A → M.T B) (h : Δ × B → M.T C) :
    M.bindK (M.bindK f g) h = M.bindK f (M.bindK g fun p => h (p.1.1, p.2)) := by
  funext d; exact M.bind_assoc _ _ _

theorem iter_fix (g : Δ × A → M.T (B ⊕ A)) :
    M.iter g = M.bindK g (M.case (M.pure Prod.snd) fun p => M.iter g (p.1.1, p.2)) := by
  funext p
  exact (congrFun (lfp_fix (M.iterF_cont g)) p).symm

/-- `iter g` unfolded once, at a point. -/
theorem iter_apply (g : Δ × A → M.T (B ⊕ A)) (p : Δ × A) :
    M.iter g p = M.bind (g p) (Sum.elim M.ret fun a => M.iter g (p.1, a)) :=
  proof_iter_apply M g p

theorem iter_reidx (u : Δ' → Δ) (g : Δ × A → M.T (B ⊕ A)) :
    (fun p : Δ' × A => M.iter g (u p.1, p.2)) = M.iter fun p => g (u p.1, p.2) :=
  proof_iter_reidx M u g

theorem iter_bind (g : Δ × A → M.T (B ⊕ A)) (h : Δ × B → M.T C) :
    M.bindK (M.iter g) (fun p => h (p.1.1, p.2)) =
      M.iter (M.bindK g (M.case (M.bindK (fun p => h (p.1.1, p.2)) (M.pure fun p => Sum.inl p.2))
        (M.pure fun p => Sum.inr p.2))) :=
  proof_iter_bind M g h

theorem iter_codiag (g : Δ × A → M.T ((B ⊕ A) ⊕ A)) :
    M.iter (M.iter g) = M.iter (M.bindK g (M.pure fun p => codiag p.2)) :=
  proof_iter_codiag M g

theorem iter_unif (h : Δ × A → A') (g : Δ × A → M.T (B ⊕ A)) (g' : Δ × A' → M.T (B ⊕ A'))
    (hyp : M.bindK g (M.case (M.pure fun p => Sum.inl p.2)
        (M.pure fun p => Sum.inr (h (p.1.1, p.2)))) = fun p => g' (p.1, h p)) :
    M.iter g = fun p => M.iter g' (p.1, h p) :=
  proof_iter_unif M h g g' hyp

/-- The indexed Elgot Freyd category of an ω-continuous monad on types. -/
noncomputable def toIndexedElgotFreyd : IndexedElgotFreyd.{u} (Type u) where
  Hom Δ A := Δ → M.T A
  reidx u f := fun d => f (u d)
  pure v := M.pure v
  bind f g := M.bindK f g
  case g₁ g₂ := M.case g₁ g₂
  abort := fun p => p.2.elim
  iter g := M.iter g
  reidx_id _ := rfl
  reidx_comp _ _ _ := rfl
  reidx_pure _ _ := rfl
  pure_bind v g := M.pure_bind v g
  bind_pure f := M.bind_pure f
  bind_assoc f g h := M.bindK_assoc f g h
  reidx_bind _ _ _ := rfl
  inl_case _ _ := rfl
  inr_case _ _ := rfl
  case_ext {Δ A B C} g g' hl hr := by
    apply funext; rintro ⟨d, a | b⟩
    · exact congrFun hl ((d, a) : Δ × A)
    · exact congrFun hr ((d, b) : Δ × B)
  abort_ext _ _ := by funext ⟨_, e⟩; exact e.elim
  reidx_iter u g := M.iter_reidx u g
  iter_fix g := M.iter_fix g
  iter_bind g h := M.iter_bind g h
  iter_codiag g := M.iter_codiag g
  iter_unif h g g' hyp := M.iter_unif h g g' hyp

end ContMonad

end SSA
