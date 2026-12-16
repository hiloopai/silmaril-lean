module

public import Silmaril.SSA.HigherEEC.HeapLoopsThms

/-! # Indexed computations on a fixed heap resource interface -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural

open CategoryTheory
open _root_.SSA (NomSepAlg IndexedFreyd IterOn IndexedElgotFreyd Distributive)
open _root_.SSA.TypeModel (hom_ext')
open HeapSlice (Family)
open HeapLocal

variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  (X : Family A H)

noncomputable section

/-- Only the outer Set context is shared between a command and its continuation.
Each command must pass the updated resource to the continuation. -/
abbrev actions (b : Bool) : IndexedFreyd Type where
  Hom Γ B := Γ ⟶ Action X b B
  reidx u f := u ≫ f
  pure w := ↾fun γ => put X b (w γ)
  bind f g := ↾fun γ => feed X (f γ) (fun i => g (γ, i))
  case := Distributive.case
  abort := Distributive.abort
  reidx_id _ := rfl
  reidx_comp _ _ _ := rfl
  reidx_pure _ _ := rfl
  pure_bind _ _ := hom_ext' fun _ => put_feed X _ _
  bind_pure _ := hom_ext' fun _ => feed_put X _
  bind_assoc _ _ _ := hom_ext' fun _ => feed_feed X _ _ _
  reidx_bind _ _ _ := rfl
  inl_case _ _ := rfl
  inr_case _ _ := rfl
  case_ext := Distributive.case_ext
  abort_ext := Distributive.abort_ext

private theorem put_map {B C D : Type} (u : B → D) :
    (fun j : C ⊕ B => put X true (j.map id u)) =
      Sum.elim (fun c => put X true (.inl c)) (fun j => put X true (.inr (u j))) := by
  funext j
  cases j <;> rfl

/-- The parameter is fixed for the entire iteration. Only the partial
local monad admits the always-diverging loop on a nonempty interface. -/
def actionIter : IterOn (actions X true) where
  iter g := ↾fun p => loop X (fun i => g (p.1, i)) p.2
  reidx_iter _ _ := rfl
  iter_fix g := hom_ext' fun p => loop_fix X (fun i => g (p.1, i)) p.2
  iter_bind g h := hom_ext' fun p => loop_bind X (fun i => g (p.1, i)) (fun j => h (p.1, j)) p.2
  iter_codiag g := hom_ext' fun p => loop_diag X (fun i => g (p.1, i)) p.2
  iter_unif h g g' hyp := hom_ext' fun p =>
    loop_uniform X (fun i => g (p.1, i)) (fun j => g' (p.1, j)) (fun i => h (p.1, i))
      (fun i => by rw [put_map]; exact _root_.SSA.TypeModel.congr_app hyp (p.1, i)) p.2

abbrev heapIndexed : IndexedElgotFreyd Type := (actions X true).withIter (actionIter X)

end
end Silmaril.SSA.HigherEEC.Structural
