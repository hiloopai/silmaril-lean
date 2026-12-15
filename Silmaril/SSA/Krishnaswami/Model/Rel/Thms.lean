module

public import Silmaril.SSA.Krishnaswami.Model.Rel.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.Rel

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Rel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

namespace Rel

variable {Δ Δ' A A' B C : Type u}

theorem bind_assoc (f : Δ → Set A) (g : Δ × A → Set B) (h : Δ × B → Set C) :
    bind (bind f g) h = bind f (bind g fun p => h (p.1.1, p.2)) :=
  proof_bind_assoc f g h

theorem run_reidx (u : Δ' → Δ) (g : Δ × A → Set (B ⊕ A)) {d : Δ'} {a : A} {b : B} :
    Run (fun p => g (u p.1, p.2)) d a b ↔ Run g (u d) a b :=
  proof_run_reidx u g

theorem iter_reidx (u : Δ' → Δ) (g : Δ × A → Set (B ⊕ A)) :
    (fun p : Δ' × A => iter g (u p.1, p.2)) = iter fun p => g (u p.1, p.2) := by
  funext ⟨d, a⟩; ext b; exact (run_reidx u g).symm

theorem iter_fix (g : Δ × A → Set (B ⊕ A)) :
    iter g = bind g (case (pure Prod.snd) fun p => iter g (p.1.1, p.2)) :=
  proof_iter_fix g

theorem iter_bind (g : Δ × A → Set (B ⊕ A)) (h : Δ × B → Set C) :
    bind (iter g) (fun p => h (p.1.1, p.2)) =
      iter (bind g (case (bind (fun p => h (p.1.1, p.2)) (pure fun p => Sum.inl p.2))
        (pure fun p => Sum.inr p.2))) :=
  proof_iter_bind g h

theorem iter_codiag (g : Δ × A → Set ((B ⊕ A) ⊕ A)) :
    iter (iter g) = iter (bind g (pure fun p => codiag p.2)) :=
  proof_iter_codiag g

theorem iter_unif (h : Δ × A → A') (g : Δ × A → Set (B ⊕ A)) (g' : Δ × A' → Set (B ⊕ A'))
    (hyp : bind g (case (pure fun p => Sum.inl p.2) (pure fun p => Sum.inr (h (p.1.1, p.2)))) =
      fun p => g' (p.1, h p)) :
    iter g = fun p => iter g' (p.1, h p) :=
  proof_iter_unif h g g' hyp

end Rel

/-- The relational indexed Elgot Freyd category over the category of types. -/
def rel : IndexedElgotFreyd.{u} (Type u) where
  Hom Δ A := Δ → Set A
  reidx u f := fun d => f (u d)
  pure v := Rel.pure v
  bind f g := Rel.bind f g
  case g₁ g₂ := Rel.case g₁ g₂
  abort := fun p => p.2.elim
  iter g := Rel.iter g
  reidx_id _ := rfl
  reidx_comp _ _ _ := rfl
  reidx_pure _ _ := rfl
  pure_bind v g := Rel.pure_bind v g
  bind_pure f := Rel.bind_pure f
  bind_assoc f g h := Rel.bind_assoc f g h
  reidx_bind _ _ _ := rfl
  inl_case _ _ := rfl
  inr_case _ _ := rfl
  case_ext {Δ A B C} g g' hl hr := by
    apply funext; rintro ⟨d, a | b⟩
    · exact congrFun hl ((d, a) : Δ × A)
    · exact congrFun hr ((d, b) : Δ × B)
  abort_ext _ _ := by funext ⟨_, e⟩; exact e.elim
  reidx_iter u g := Rel.iter_reidx u g
  iter_fix g := Rel.iter_fix g
  iter_bind g h := Rel.iter_bind g h
  iter_codiag g := Rel.iter_codiag g
  iter_unif h g g' hyp := Rel.iter_unif h g g' hyp

end TypeModel

end SSA
