module

public import Silmaril.SSA.BasePreservation.FoldLoop.Defs

/-! Structural operations on erased label typings. -/

@[expose] public section
namespace SSA.BasePreservation.FoldLoop.Proofs
open Ref Nom SSA.Std BaseStructure BaseStructure.Standard

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l i k : sig.LTy}
  {S : Specs (model N)} {m n : Mode} {A B : sig.Ty}
  {L K : LTyR (model N) Γ l} {t : RTm (model N) Γ l (.lab k)} {M J : LTyR (model N) Γ k}

local macro "ok" : term => `(by unfold NoReplace; decide)

theorem erase (h : On S (HeapTypicality.effects N) Regular (.lab m L t M)) : Bare S m L t M :=
  regular_insert (erase_lab (mono h fun _ a => a.1)) trivial

theorem sub {X Y : LTyR (model N) Γ k} (h : Covers X Y) : SubD (X.seq .none) (Y.seq .none) := by
  rw [seq_none, seq_none]
  induction X with
  | top => cases Y; exact .top
  | arr => cases Y; exact .arr (fun γ => h γ.1 γ.2) (Fx.le_refl _)
  | prod _ _ a b =>
    cases Y
    exact .prod (a (fun γ x => h γ (.inl x))) (b (fun γ x => h γ (.inr x)))

theorem inputs (d : Bare S m L t M) (h : Covers M J) : Bare S m L t J := .subLab ok d (sub h)

theorem exits (d : Bare S m L t M) (h : Covers K L) : Bare S m K t M := .narrowLab ok d (sub h)

theorem below (d : Bare S m L t M) (h : Mode.Below n m) : Bare S n L t M :=
  onMode_lab ok d h

theorem meet (a : Bare S m L t M) (b : Bare S m L t J) : Bare S m L t (M.meet J) := by
  unfold Bare
  rw [LTyR.meet_seq]
  exact .meet ok a b

theorem hide {X : LTyR (model N) (A :: Γ) k} (a : Bare S m L.wk t.wk X) : Bare S m L t X.ex := by
  unfold Bare at a ⊢
  rw [← LTyR.seq_wk] at a
  rw [LTyR.ex_seq]
  exact .exLab ok a

theorem extend (d : Bare S m L t M) (A : sig.Ty) : Bare S m (L.wk (A := A)) t.wk M.wk := by
  unfold Bare
  rw [← LTyR.seq_wk, ← LTyR.seq_wk]
  exact weaken (heapSubst N) ok (fun _ => ok) (fun h => h rfl) d A

theorem frame (d : Bare S m L t M) (F : Assn (model N) Γ) : Bare S m (L.star F) t (M.star F) := by
  unfold Bare
  rw [← LTyR.seq_star, ← LTyR.seq_star]
  exact .frameLab ok d F

theorem map (d : Bare S m L t M) (σ : Subst Γ Δ) : Bare S m (L.substS σ) (t.subst σ) (M.substS σ) := by
  have h := on_subst (heapSubst N) ok (fun _ => ok) d σ (fun e => (e rfl).elim)
  simpa only [subst, csubst, Bare, LTyR.substS_seq] using h

theorem left (M J : LTyR (model N) Γ k) : Covers (M.meet J) M := by
  intro γ x
  rw [LTyR.at_meet]
  exact Set.subset_union_left

theorem right (M J : LTyR (model N) Γ k) : Covers (M.meet J) J := by
  intro γ x
  rw [LTyR.at_meet]
  exact Set.subset_union_right

theorem trans {X Y Z : LTyR (model N) Γ k} (a : Covers X Y) (b : Covers Y Z) : Covers X Z :=
  fun γ x _ h => a γ x (b γ x h)

end SSA.BasePreservation.FoldLoop.Proofs
