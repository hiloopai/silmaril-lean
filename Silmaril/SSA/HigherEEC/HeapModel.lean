module

public import Silmaril.SSA.HigherEEC.HeapIndexed
public import Silmaril.SSA.HeapLocal.Algebra.Thms

/-!
# Structural EEC† over Neel Krishnaswami's local heap monads

The base is Set and the computation objects are local Eilenberg–Moore
algebras. Use the product with the dual for two independent copies of
the partial effect. Both indexed fragments recover actual heap commands.
-/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural

open CategoryTheory Limits
open _root_.SSA (NomSepAlg Model IterOn ElgotModel)
open _root_.SSA.TypeModel (hom_ext')
open HeapSlice (Family)
open HeapLocal

variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  (X : Family A H) {Γ B C : Type}

noncomputable section

/-- The resource interface fixes the distinguished free algebra. -/
abbrev heapBase (b : Bool) : Model Type := resourceModel X (monadOver A H b)

theorem pointArrow_feed {b : Bool} (f : (heapBase X b).Kd.Hom Γ B)
    (g : (heapBase X b).Kd.Hom (Γ × B) C) (γ : Γ) :
    pointArrow X (monadOver A H b) C (((heapBase X b).Kd.bind f g) γ) =
      feed X (pointArrow X (monadOver A H b) B (f γ)) (fun i => pointArrow X (monadOver A H b) C (g (γ, i))) :=
  (pointArrow_bind X (monadOver A H b) (f γ) (fun i => g (γ, i))).trans
    (congrArg (pointArrow X (monadOver A H b) B (f γ)).comp ((tripleOver A H b).monad_extend _))

/-- Exact agreement in every structural context, in total and partial mode. -/
def heapEquiv (b : Bool) : (heapBase X b).Kd.Equiv (actions X b) where
  fwd f := ↾fun γ => pointArrow X (monadOver A H b) _ (f γ)
  inv f := ↾fun γ => (pointArrow X (monadOver A H b) _).symm (f γ)
  inv_fwd f := hom_ext' fun γ => (pointArrow X (monadOver A H b) _).symm_apply_apply (f γ)
  fwd_inv f := hom_ext' fun γ => (pointArrow X (monadOver A H b) _).apply_symm_apply (f γ)
  fwd_reidx _ _ := rfl
  fwd_pure w := hom_ext' fun γ => pointArrow_unit X (monadOver A H b) (w γ)
  fwd_bind f g := hom_ext' (pointArrow_feed X f g)
  fwd_case _ _ := hom_ext' fun ⟨_, j⟩ => by cases j <;> rfl

def heapDirect (b : Bool) : (StrongIndexed.double (heapBase X b)).Kd.Equiv (actions X b) :=
  (StrongIndexed.doubleDirect _).trans (heapEquiv X b)

def heapLabel (b : Bool) : (StrongIndexed.double (heapBase X b)).Kl.Equiv (actions X b) :=
  (StrongIndexed.doubleLabel _).trans (heapEquiv X b)

/-- An EEC† model for partial local computations. -/
def heapModel : ElgotModel Type :=
  doubled (heapBase X true) (IterOn.ofEquiv (heapIndexed X) (heapEquiv X true))

theorem heap_itD (g : (heapModel X).toModel.Kd.Hom (Γ × B) (C ⊕ B)) :
    (heapDirect X true).fwd ((heapModel X).itD.iter g) =
      (heapIndexed X).iter ((heapDirect X true).fwd g) :=
  (heapDirect X true).fwd_inv _

theorem heap_itL (g : (heapModel X).toModel.Kl.Hom (Γ × B) (C ⊕ B)) :
    (heapLabel X true).fwd ((heapModel X).itL.iter g) =
      (heapIndexed X).iter ((heapLabel X true).fwd g) :=
  (heapLabel X true).fwd_inv _

private theorem total_tag {o : Out A (bundle X B)} {h : H} (e : Outcome false (bundle X B) h o) :
    Nonempty B := by
  cases e with
  | success _ t _ => exact ⟨t.idx⟩
  | failure h => cases h

theorem no_total_exit (x : X) : IsEmpty (Action X false Empty) :=
  ⟨fun f => (total_tag X (f x).valid).elim Empty.elim⟩

/-- Take a singleton state and no exits. The back edge exists, but no total
command can implement its iteration on an inhabited resource interface. -/
theorem no_total_iter (x : X) {K : _root_.SSA.IndexedFreyd Type} (e : K.Equiv (actions X false)) :
    IsEmpty (IterOn K) :=
  ⟨fun it => (no_total_exit X x).false
    (e.fwd (it.iter (Δ := Unit) (A := Unit) (B := Empty) (K.pure (↾fun _ => Sum.inr ()))) ((), ()))⟩

end
end Silmaril.SSA.HigherEEC.Structural
