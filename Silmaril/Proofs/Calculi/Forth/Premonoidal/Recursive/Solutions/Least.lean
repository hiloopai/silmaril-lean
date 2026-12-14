module

public import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Solutions.Order
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Solutions.Open
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Kleisli.Combinators

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Powerset.Proofs
open Typed Concrete CategoryTheory CategoryTheory.Limits
open scoped Elgot.Nondet

variable {A P T W N : Type} {S : Spec A P T} {sig : Signatures N T}
  {d : Dictionary A N P} {ws : Code A N P} {i j o : Shape T}
  (t : A → Bool) (h : Prefix S (StateT W SetM)) (b : Bodies S sig d)
  {ρ τ : Model.Names (layout S W) sig}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem row_below (hs : Included (expand (model t h) b ρ) ρ) (q : Point S sig o) :
    Below (row (model t h) b (𝟙 _) (openPoint (model t h) ρ) q)
      (openPoint (model t h) ρ q) := by
  apply SolutionProofs.row_rel b ρ (fun _ => Below) (fun _ _ _ _ _ hy => hy)
  intro n i j hp k
  rw [(frame_laws t h).resolve]
  exact comp (instantiate hs hp) (fun _ _ _ hy => hy)

private noncomputable def resume (ρ : Model.Names (layout S W) sig) (z : Live S sig o) :
    StateT W SetM (Stack S o) :=
  (openPoint (model t h) ρ z.1).of z.2

-- Postcomposing the compiled row with an open interpretation of the
-- remaining control replaces each jump by that interpretation.
private theorem next_bind (q : Point S sig o) (x : Stack S q.input) :
    (next (model t h) b ⟨q, x⟩ >>= Sum.elim pure (resume t h ρ)) =
      (row (model t h) b (𝟙 _) (openPoint (model t h) ρ) q).of x := by
  let k : (J (StateT W SetM)).obj (Result S sig o) ⟶ (layout S W).obj o :=
    Kleisli.Hom.mk (↾(Sum.elim (fun z => (pure z : StateT W SetM _)) (resume t h ρ)))
  have hf : finish ≫ k = 𝟙 _ := by
    apply Kleisli.hom_ext
    apply ConcreteCategory.coe_ext
    funext y
    rw [Concrete.Proofs.comp_apply]
    exact pure_bind _ _
  have hj (q : Point S sig o) : jump q ≫ k = openPoint (model t h) ρ q := by
    apply Kleisli.hom_ext
    apply ConcreteCategory.coe_ext
    funext y
    rw [Concrete.Proofs.comp_apply]
    exact pure_bind _ _
  have eq := row_comp (model t h) b finish jump q k
  rw [hf, funext hj] at eq
  rw [← eq, Concrete.Proofs.comp_apply]
  rfl

-- Powerset iteration consists of finite runs. Keep the mutable world
-- in the recursive input and in the returned value throughout induction.
private theorem iter_below {X Y : Type} (p : X → StateT W SetM (Y ⊕ X))
    (k : X → StateT W SetM Y)
    (hs : ∀ x w y, y ∈ₘ (p x >>= Sum.elim pure k).run w → y ∈ₘ (k x).run w)
    (x : X) (w : W) (y : Y × W) :
    y ∈ₘ (Elgot.iter p x).run w → y ∈ₘ (k x).run w := by
  let resume : X × W → SetM (Y × W) := fun a => (k a.1).run a.2
  have step (a : X × W) :
      (Elgot.StateT.body p a >>= Sum.elim pure resume) =
        (p a.1 >>= Sum.elim pure k).run a.2 := by
    simp only [Elgot.StateT.body, StateT.run_bind, bind_assoc, Function.comp_apply, pure_bind]
    congr 1
    funext z
    obtain ⟨_ | _, _⟩ := z <;> rfl
  have bound {a z} (hr : Elgot.Nondet.Runs (Elgot.StateT.body p) a z) : z ∈ₘ resume a := by
    induction hr with
    | done he =>
      apply hs
      rw [← step]
      exact Elgot.Nondet.mem_bind_iff.mpr ⟨_, he, Elgot.Nondet.mem_pure _⟩
    | more he _ ih =>
      apply hs
      rw [← step]
      exact Elgot.Nondet.mem_bind_iff.mpr ⟨_, he, ih⟩
  rw [Elgot.StateT.run_iter, Elgot.Nondet.mem_iter_iff]
  exact bound

theorem meaning_below (rules : Effects.Rules A N P) (b : Bodies S sig rules.dict)
    (hs : Included (expand (model rules.test h) b ρ) ρ) (f : HasType S sig ws i o) :
    Below (meaning rules b h f) ((model rules.test h).code ρ f) := by
  intro x w y
  unfold meaning
  rw [closed_of]
  have hb := iter_below (next (model rules.test h) b) (resume rules.test h ρ) (by
    rintro ⟨q, xs⟩ w' y'
    rw [next_bind]
    exact row_below rules.test h b hs q xs w' y') ⟨point f .stop, x⟩ w y
  simpa only [resume, openPoint, openKont, Category.comp_id] using hb

variable (rules : Effects.Rules A N P) (b : Bodies S sig rules.dict)

theorem exec_iff_all_solutions {rel : Effects.PrimSpec A P W}
    (hm : Realizes (Denotation.relational rel) h) (f : HasType S sig ws i o)
    (x : Stack S i) (w : W) (r : Effects.Reply A W) :
    Effects.Exec rules rel (.start ws x.val w) r ↔
      ∀ ρ, Solves (model rules.test h) b ρ →
        ∃ y, y ∈ₘ (((model rules.test h).code ρ f).of x : StateT W SetM (Stack S o)).run w ∧
          r = reply y := by
  rw [exec_iff rules b hm f]
  constructor
  · rintro ⟨y, hy, he⟩ ρ hs
    have inc : Included (expand (model rules.test h) b ρ) ρ := by
      rw [hs]
      exact fun _ _ _ _ _ _ hy => hy
    exact ⟨y, meaning_below h rules b inc f x w y hy, he⟩
  · intro ha
    have hh := ha (names rules b h) (names_solve rules b hm)
    rw [← meaning_code rules b hm] at hh
    exact hh

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Powerset.Proofs
