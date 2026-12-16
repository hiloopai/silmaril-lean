module

public import Silmaril.SSA.AssertionIdeas.Abstract.Defs

/-! # Abstract completeness over a fixed pure and assertion theory (§6.5) -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas.Abstract

open Silmaril.SSA.AssertionIdeas.Abstract
open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA

universe u v w z
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {G : Tests.{u,v,w} V} {Op : V → V → Type w} {T : Theory G Op}
  {Δ A : V} {f g : Code G Op Δ A}

theorem sound (M : Model.{u,v,w,z} G Op) (ok : Models M T) (h : Der T f g) :
    eval M f = eval M g := by
  induction h with
  | given h => exact ok _ _ h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | gate _ _ ih | reidx _ _ ih | iter _ ih => simp only [eval, ih]
  | bind _ _ ih ih' | branch _ _ ih ih' => simp only [eval, ih, ih']
  | reidx_id => exact M.K.reidx_id _
  | reidx_comp => exact M.K.reidx_comp _ _ _
  | reidx_pure => exact M.K.reidx_pure _ _
  | pure_bind => exact M.K.pure_bind _ _
  | bind_pure => exact M.K.bind_pure _
  | bind_assoc => exact M.K.bind_assoc _ _ _
  | reidx_bind => exact M.K.reidx_bind _ _ _
  | inl_case => exact M.K.inl_case _ _
  | inr_case => exact M.K.inr_case _ _
  | case_ext _ _ _ _ ihl ihr => exact M.K.case_ext ihl ihr
  | abort_ext => exact M.K.abort_ext _ _
  | reidx_iter => exact M.K.reidx_iter _ _
  | iter_fix => exact M.K.iter_fix _
  | iter_bind => exact M.K.iter_bind _ _
  | iter_codiag => exact M.K.iter_codiag _
  | iter_unif _ _ _ _ ihyp => exact M.K.iter_unif _ _ _ ihyp
  | top => exact M.top _
  | meet => exact M.meet _ _ _
  | empty => exact M.empty _ _
  | union _ _ _ _ _ _ ihp ihq => exact M.union _ _ _ _ ihp ihq
  | witness _ _ _ _ ih => exact M.witness _ _ _ ih
  | subst => exact M.subst _ _ _
  | reidx_gate => exact M.reidx_gate _ _ _
  | gate_bind => exact M.gate_bind _ _ _
  | invariant _ _ _ ih => exact M.invariant _ _ ih

private def rel (T : Theory G Op) (Δ A : V) : Setoid (Code G Op Δ A) :=
  ⟨Der T, Der.refl, Der.symm, Der.trans⟩

/-- Lift the indexed operations to classes modulo the inference rules.
For a conditional law, reflect equality of classes to a derivation
*before* applying its rule. -/
private def freeK (T : Theory G Op) : IndexedElgotFreyd.{max u v w} V where
  Hom Δ A := Quotient (rel T Δ A)
  reidx u := Quotient.map (Code.reidx u) fun _ _ h => Der.reidx u h
  pure v := Quotient.mk _ (.pure v)
  bind := Quotient.map₂ Code.bind fun _ _ h _ _ k => Der.bind h k
  case := Quotient.map₂ Code.branch fun _ _ h _ _ k => Der.branch h k
  abort := Quotient.mk _ .abort
  iter := Quotient.map Code.iter fun _ _ h => Der.iter h
  reidx_id f := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    exact Quotient.sound (Der.reidx_id f)
  reidx_comp u' u f := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    exact Quotient.sound (Der.reidx_comp u' u f)
  reidx_pure u v := by
    exact Quotient.sound (Der.reidx_pure u v)
  pure_bind v g := by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    exact Quotient.sound (Der.pure_bind v g)
  bind_pure f := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    exact Quotient.sound (Der.bind_pure f)
  bind_assoc f g h := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    obtain ⟨h, rfl⟩ := Quotient.exists_rep h
    exact Quotient.sound (Der.bind_assoc f g h)
  reidx_bind u f g := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    exact Quotient.sound (Der.reidx_bind u f g)
  inl_case g₁ g₂ := by
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep g₁
    obtain ⟨g₂, rfl⟩ := Quotient.exists_rep g₂
    exact Quotient.sound (Der.inl_case g₁ g₂)
  inr_case g₁ g₂ := by
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep g₁
    obtain ⟨g₂, rfl⟩ := Quotient.exists_rep g₂
    exact Quotient.sound (Der.inr_case g₁ g₂)
  case_ext {_ _ _ _ g g'} hl hr := by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    obtain ⟨g', rfl⟩ := Quotient.exists_rep g'
    exact Quotient.sound (Der.case_ext g g' (Quotient.exact hl) (Quotient.exact hr))
  abort_ext g g' := by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    obtain ⟨g', rfl⟩ := Quotient.exists_rep g'
    exact Quotient.sound (Der.abort_ext g g')
  reidx_iter u g := by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    exact Quotient.sound (Der.reidx_iter u g)
  iter_fix g := by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    exact Quotient.sound (Der.iter_fix g)
  iter_bind g h := by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    obtain ⟨h, rfl⟩ := Quotient.exists_rep h
    exact Quotient.sound (Der.iter_bind g h)
  iter_codiag g := by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    exact Quotient.sound (Der.iter_codiag g)
  iter_unif h g g' hyp := by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    obtain ⟨g', rfl⟩ := Quotient.exists_rep g'
    exact Quotient.sound (Der.iter_unif h g g' (Quotient.exact hyp))

private def free (T : Theory G Op) : Model.{u,v,w,max u v w} G Op where
  K := freeK T
  call i := Quotient.mk _ (.call i)
  gate p := Quotient.map (Code.gate p) fun _ _ h => Der.gate p h
  top f := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    exact Quotient.sound (Der.top f)
  meet p q f := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    exact Quotient.sound (Der.meet p q f)
  empty f g := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    exact Quotient.sound (Der.empty f g)
  union p q f g hp hq := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    exact Quotient.sound (Der.union p q f g (Quotient.exact hp) (Quotient.exact hq))
  witness p f g h := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    exact Quotient.sound (Der.witness p f g (Quotient.exact h))
  subst u v f := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    exact Quotient.sound (Der.subst u v f)
  reidx_gate u p f := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    exact Quotient.sound (Der.reidx_gate u p f)
  gate_bind p f g := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    obtain ⟨g, rfl⟩ := Quotient.exists_rep g
    exact Quotient.sound (Der.gate_bind p f g)
  invariant p f h := by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep f
    exact Quotient.sound (Der.invariant p f (Quotient.exact h))

private theorem denotes (f : Code G Op Δ A) :
    eval (free T) f = Quotient.mk (rel T Δ A) f := by
  induction f with
  | pure | call | abort => rfl
  | gate _ _ ih | reidx _ _ ih | iter _ ih => rw [eval, ih]; rfl
  | bind _ _ ih ih' | branch _ _ ih ih' => rw [eval, ih, ih']; rfl

/-- The separating model has no extra computations. Every element is
denoted by a tree, and two trees coincide precisely when derivable. -/
theorem term_model (T : Theory G Op) :
    ∃ M : Model.{u,v,w,max u v w} G Op, Models M T ∧
      (∀ (Δ A : V) (c : M.K.Hom Δ A), ∃ t, eval M t = c) ∧
      ∀ (Δ A : V) (f g : Code G Op Δ A), eval M f = eval M g ↔ Der T f g := by
  refine ⟨free T, ?_, ?_, ?_⟩
  · intro Δ A f g h
    rw [denotes, denotes]
    exact Quotient.sound (Der.given h)
  · intro Δ A c
    obtain ⟨t, rfl⟩ := Quotient.exists_rep c
    exact ⟨t, denotes t⟩
  · intro Δ A f g
    rw [denotes, denotes]
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Target A. Soundness also holds for hom sets of any other size. -/
theorem targetA : Der T f g ↔
    ∀ M : Model.{u,v,w,max u v w} G Op, Models M T → eval M f = eval M g := by
  refine ⟨fun d M h => sound M h d, fun all => ?_⟩
  obtain ⟨M, ok, _, reflects⟩ := term_model T
  exact (reflects _ _ f g).mp (all M ok)

end Silmaril.Proofs.SSA.AssertionIdeas.Abstract
