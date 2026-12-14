module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.Defs

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.SolutionProofs
open Typed CategoryTheory CategoryTheory.Limits

universe u v
variable {A N P T : Type} {S : Spec A P T} {sig : Signatures N T}
  {i j o : Shape T} {ws : Code A N P} {d : Dictionary A N P}
  {C : Type u} [Category.{v} C] [PremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributiveTensor C] {L : Layout T C}

variable {M : Model S L} (hl : FrameLaws M) (b : Bodies S sig d) (ρ : Model.Names L sig)

include hl in
theorem code_frame (p : HasType S sig ws i o) (s : Shape T) :
    M.code ρ (p.frame s) = L.frame s (M.code ρ p) := by
  induction p with
  | nil => exact (L.frame_id s _).symm
  | cons w p ih =>
    change M.instruction ρ (w.frame s) ≫ M.code ρ (p.frame s) =
      L.frame s (M.instruction ρ w ≫ M.code ρ p)
    rw [ih, L.frame_comp]
    apply congrArg (· ≫ _)
    cases w with
    | lit a => exact hl.lit a _ s
    | prim hp => exact hl.profile (M.prim _) hp s
    | call hp => exact hl.profile (ρ _) hp s
    | branch ok l r =>
      change M.algebra.branch ok (L.instantiate _ (l.frame s)) (L.instantiate _ (r.frame s)) = _
      rw [hl.profile, hl.profile, hl.branch]
      rfl

include hl in
theorem resolve_code {n : N} (hp : CallType sig n i j) :
    M.code ρ (b.resolve hp) = L.instantiate (expand M b ρ n) hp := by
  obtain ⟨e, ok, u, rfl, rfl⟩ := hp
  exact code_frame hl ρ (b.typing n e ok) u

-- Only the call row replaces an assigned name by its definition.
-- This calculation works for equality and for one-sided refinement.
theorem row_rel (R : ∀ i, L.Arrow i o → L.Arrow i o → Prop)
    (refl : ∀ i f, R i f f)
    (call : ∀ {n i j} (hp : CallType sig n i j) (k : L.Arrow j o),
      R i (M.code ρ (b.resolve hp) ≫ k) (L.instantiate (ρ n) hp ≫ k))
    (q : Point S sig o) :
    R q.input (row M b (𝟙 _) (openPoint M ρ) q) (openPoint M ρ q) := by
  obtain ⟨i, j, ws, p, ks⟩ := q
  cases p with
  | nil =>
    simp only [openPoint, Model.code, Category.id_comp]
    cases ks <;> apply refl
  | cons w f =>
    simp only [openPoint, Model.code, Category.assoc]
    cases w with
    | lit a => apply refl
    | prim hp => apply refl
    | call hp => exact call hp _
    | branch ok l r =>
      let k := M.code ρ f ≫ openKont M ρ ks
      let a := L.instantiate (ρ _) l
      let b' := L.instantiate (ρ _) r
      change R _ (M.algebra.branch ok ((a ≫ 𝟙 _) ≫ k) ((b' ≫ 𝟙 _) ≫ k))
        (M.algebra.branch ok a b' ≫ k)
      rw [Category.comp_id, Category.comp_id, Model.branch_comp]
      exact refl _ _

include hl in
theorem row_eq (hs : Solves M b ρ) (q : Point S sig o) :
    row M b (𝟙 _) (openPoint M ρ) q = openPoint M ρ q := by
  apply row_rel b ρ (fun _ => Eq) (fun _ _ => rfl)
  intro n i j hp k
  rw [resolve_code hl, hs]

variable {X : Space S sig L o} (hx : IsColimit X)

include hl in
theorem body_fixed (hs : Solves M b ρ) :
    let g := Cofan.IsColimit.desc hx (openPoint M ρ)
    body M b hx ≫ coprod.desc (𝟙 _) g = g := by
  dsimp only
  apply Cofan.IsColimit.hom_ext hx
  intro q
  rw [← Category.assoc, enter, row_comp, Cofan.IsColimit.fac]
  simp only [Category.assoc, coprod.inl_desc, coprod.inr_desc, Cofan.IsColimit.fac]
  exact row_eq hl b ρ hs q

include hl in
theorem closed_of_unique [Iteration C] [ElgotCategory C] (hs : Solves M b ρ)
    (unique : ∃! g : X.pt ⟶ L.obj o, body M b hx ≫ coprod.desc (𝟙 _) g = g)
    (p : HasType S sig ws i o) :
    closed M b hx p = M.code ρ p := by
  have eq := unique.unique (ElgotCategory.unfold (body M b hx)) (body_fixed hl b ρ hx hs)
  rw [closed, eq, Cofan.IsColimit.fac]
  exact Category.comp_id _

end Silmaril.Calculi.Forth.Premonoidal.Recursive.SolutionProofs
