module

public import Silmaril.SSA.Krishnaswami.Complete.TermModel.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Complete.TermModel

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/TermModel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig}

open Tm

namespace Syn

/-! ## The term model -/

/-- The term model of λ_iter: an indexed Elgot Freyd category over the syntactic category, built
from the equational theory `Eqv`. -/
def K (S : Sig) : IndexedElgotFreyd.{0} (Syn S) where
  Hom Δ A := KHom S Δ A
  reidx u f := reidx u f
  pure v := pureK v
  bind f g := bind f g
  case g₁ g₂ := caseK g₁ g₂
  abort := abortK
  iter g := iterK g
  reidx_id f := by
    induction f using kind with | h f => ?_
    simp only [synmk, tmnorm]
  reidx_comp u' u f := by exact proof_K_reidx_comp u' u f
  reidx_pure u v := by
    induction u using ind with | h u => ?_
    induction v using ind with | h v => ?_
    simp only [synmk, tmnorm]
  pure_bind v g := by exact proof_K_pure_bind v g
  bind_pure f := by exact proof_K_bind_pure f
  bind_assoc f g h := by exact proof_K_bind_assoc f g h
  reidx_bind u f g := by exact proof_K_reidx_bind u f g
  inl_case g₁ g₂ := by exact proof_K_inl_case g₁ g₂
  inr_case g₁ g₂ := by exact proof_K_inr_case g₁ g₂
  case_ext hl hr := by exact proof_K_case_ext hl hr
  abort_ext g g' := by
    induction g using kind with | h g => ?_
    induction g' using kind with | h g' => ?_
    exact kmk_eq_kmk.2 (Eqv.abortT_ext g g')
  reidx_iter u g := by exact proof_K_reidx_iter u g
  iter_fix g := by exact proof_K_iter_fix g
  iter_bind g h := by exact proof_K_iter_bind g h
  iter_codiag g := by exact proof_K_iter_codiag g
  iter_unif h g g' hyp := by exact proof_K_iter_unif h g g' hyp

/-! The operations of `Syn.K S`, by name. -/

@[synmk] theorem K_reidx {Δ' Δ A : Syn S} (u : Δ' ⟶ Δ) (f : (K S).Hom Δ A) :
    (K S).reidx u f = reidx u f := rfl

@[synmk] theorem K_pure {Δ A : Syn S} (v : Δ ⟶ A) : (K S).pure v = pureK v := rfl

@[synmk] theorem K_bind {Δ A B : Syn S} (f : (K S).Hom Δ A) (g : (K S).Hom (Δ ⊗ A) B) :
    (K S).bind f g = bind f g := rfl

@[synmk] theorem K_case {Δ A B C : Syn S} (g₁ : (K S).Hom (Δ ⊗ A) C)
    (g₂ : (K S).Hom (Δ ⊗ B) C) : (K S).case g₁ g₂ = caseK g₁ g₂ := rfl

@[synmk] theorem K_abort {Δ C : Syn S} :
    ((K S).abort : (K S).Hom (Δ ⊗ (Distributive.zero : Syn S)) C) = kmk abortT := rfl

@[synmk] theorem K_iter {Δ A B : Syn S} (g : (K S).Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    (K S).iter g = iterK g := rfl

end Syn

end SSA
