module

public import Silmaril.Proofs.SSA.BasePreservation.FoldLoop.Bare

/-! Change the sort of an index. A separating frame carries the graph of
an equivariant function on indices, then the old index is hidden. This
construction needs no pure projection out of a sum or inhabitant of either sort. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.FoldLoop.Proofs
open Ref Nom SSA.Std BaseStructure SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
  {S : Specs (model N)} {m : Mode} {A B : sig.Ty} {t : RTm (model N) Γ l (.lab k)}

structure IndexMap (N : Type) [DecidableEq N] [Infinite N] (A B : sig.Ty) where
  fn : (model N).ty A → (model N).ty B
  perm : ∀ (π : FinPerm N) x, fn (π • x) = π • fn x

def graph (f : IndexMap N A B) : Assn (model N) (A :: B :: Γ) where
  sat δ := {w | w = emp ∧ f.fn δ.2 = δ.1.2}
  smul_mem π δ _ h :=
    ⟨(congrArg (π • ·) h.1).trans (NomSepAlg.smul_emp π), (f.perm π δ.2).trans (congrArg (π • ·) h.2)⟩

def attach (f : IndexMap N A B) (M : LTyR (model N) (A :: Γ) k) : LTyR (model N) (A :: B :: Γ) k :=
  (M.substS (Subst.ofRen Ren.wk).lift).star (graph f)

def image (f : IndexMap N A B) (M : LTyR (model N) (A :: Γ) k) : LTyR (model N) (B :: Γ) k :=
  (attach f M).ex

theorem at_sub (σ : Subst Γ Δ) (M : LTyR (model N) Γ k) (δ : (model N).env Δ) (x : (model N).lab k) :
    (M.substS σ).at δ x = M.at ((model N).substEnv σ δ) x :=
  LTyR.at_map _ _ _ _ _

theorem attached (f : IndexMap N A B) (M : LTyR (model N) (A :: Γ) k)
    (γ : (model N).env Γ) (a : (model N).ty A) (b : (model N).ty B) (x : (model N).lab k) (w : Heap N) :
    w ∈ (attach f M).at ((γ, b), a) x ↔ f.fn a = b ∧ w ∈ M.at (γ, a) x := by
  rw [attach, LTyR.at_star, at_sub, Model.substEnv_lift, Model.substEnv_ofRen, Model.renEnv_wk]
  constructor
  · rintro ⟨p, _, hp, ⟨rfl, e⟩, h⟩
    rw [join_func h (join_emp p)]
    exact ⟨e, hp⟩
  · exact fun h => ⟨w, emp, h.2, ⟨rfl, h.1⟩, join_emp w⟩

theorem include_input (f : IndexMap N A B) (M : LTyR (model N) (A :: Γ) k)
    (γ : (model N).env Γ) (a : (model N).ty A) (x : (model N).lab k) :
    M.at (γ, a) x ⊆ (image f M).at (γ, f.fn a) x := by
  rw [image, LTyR.at_ex]
  exact fun w h => ⟨a, (attached ..).mpr ⟨rfl, h⟩⟩

theorem move (f : IndexMap N A B) {L : LTyR (model N) (A :: Γ) l} {M : LTyR (model N) (A :: Γ) k}
    (d : Bare S m L t.wk M) (K : LTyR (model N) (B :: Γ) l)
    (he : ∀ γ a x, L.at (γ, a) x ⊆ K.at (γ, f.fn a) x) :
    Bare S m K t.wk (image f M) := by
  have b := frame (map d (Subst.ofRen (Ren.wk (A := B))).lift) (graph f)
  rw [subst_wk, ← wk_eq_subst] at b
  apply hide (exits b ?_)
  rintro ⟨⟨γ, y⟩, a⟩ x w h
  obtain ⟨rfl, ha⟩ := (attached f L γ a y x w).mp h
  rw [LTyR.at_wk]
  exact he γ a x ha

def sum (R T : Rank N m) : Rank N m where
  sort := .sum R.sort T.sort
  rel := Sum.Lex R.rel T.rel
  perm π _ _ h := by
    cases h with
    | inl h => exact .inl (R.perm π _ _ h)
    | inr h => exact .inr (T.perm π _ _ h)
    | sep => exact .sep _ _
  wf h := Sum.lex_wf (R.wf h) (T.wf h)

def first (R T : Rank N m) : IndexMap N R.sort (sum R T).sort := ⟨.inl, fun _ _ => rfl⟩

def second (R T : Rank N m) : IndexMap N T.sort (sum R T).sort := ⟨.inr, fun _ _ => rfl⟩

end SSA.BasePreservation.FoldLoop.Proofs
