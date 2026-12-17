module

public import Silmaril.SSA.LabelCuts.Defs
public import Silmaril.SSA.RecordDerivations.Thms
import Silmaril.SSA.RestrictiveExits.Sequential.Backward.Thms

/-! Restrict each handler comparison to the returns of one fixed body.
Intermediate bodies need not be pure or satisfy a syntactic test. -/

public section
namespace SSA.LabelCuts.Proofs
open Ref SSA.Std Nom SepAlg BasePreservation.Escape RecordDerivations
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {f : Form} {X : LTyR (model N) Γ l} {B : LTyR (model N) Γ j}
    {K : LTyR (model N) Γ k} {r s a : RTm (model N) Γ (f.target k j) (.lab j)}
    {t u : RTm (model N) Γ l (.lab k)} {D : Site.J N → Prop}

theorem congruent (p : Proven (.eqLab X t u K)) (q : Proven (.eqLab (f.ports K B) r s B)) :
    Proven (.eqLab X (f.apply t r) (f.apply u s) B) := by
  cases f
  · exact .congSletLab p q
  · exact .congFix p q

theorem derive (lift : ∀ i, D i → Proven i) (c : Chain f D X B t r u s) :
    Proven (.eqLab X (f.apply t r) (f.apply u s) B) := by
  induction c with
  | link p q => exact congruent (lift _ p) q
  | trans _ _ h e => exact h.transLab e

theorem sound {i : Site.J N} (d : Proven i) : i.Valid :=
  Der.sound equivariant noInvent Heap.w1 SSA.Std.w2 specs_valid (fun _ _ _ _ h => h.elim) d

theorem agree (c : Chain f D X B t r u s) : AgreeLab r s B := by
  induction c with
  | link _ q => exact (sound q).2.2
  | trans _ _ h e => exact h.trans e

theorem first (c : Chain f D X B t r u s) : ∃ K, TypLab (f.ports K B) r B := by
  induction c with
  | link _ q => exact ⟨_, (eqLab_iff.mp (sound q)).1⟩
  | trans _ _ h _ => exact h

private theorem reply_smul (π : FinPerm N) (z : (model N).lab k) :
    π • f.reply (j := j) z = f.reply (j := j) (π • z) := by cases f <;> rfl

theorem image (B : LTyR (model N) Γ j) (r : RTm (model N) Γ (f.target k j) (.lab j)) :
    ∃ K : LTyR (model N) Γ k, ∀ γ z w, w ∈ K.at γ z ↔ Returns f B r γ z w := by
  obtain ⟨K, h⟩ := Silmaril.SSA.RestrictiveExits.Sequential.label_of_family
    (I := model N) (k := k) (fun γ z => {w | Returns f B r γ z w}) (by
      rintro π γ z w ⟨x, hw, e⟩
      refine ⟨π • x, B.at_smul_mem π γ x w hw, ?_⟩
      rw [← RTm.den_smul π r γ x, e, Tree.smul_ret, reply_smul])
  exact ⟨K, fun γ z w => by rw [h]; rfl⟩

theorem returned {P : LTyR (model N) Γ l} {v : RTm (model N) Γ l (.lab j)}
    (b : TypLab P v B) {γ x y w} (h : w ∈ B.at γ x) (e : v.den γ x = Tree.ret y) :
    w ∈ P.at γ y := by
  have p := b γ x
  rw [e] at p
  obtain ⟨v, g, hv⟩ := p.exits (P.supports_post γ) h (join_emp w) (.ret y w)
    (Finset.disjoint_empty_left _)
  obtain rfl := join_func g (join_emp v)
  exact hv

private theorem at_reply (γ : (model N).env Γ) (z : (model N).lab k) :
    (f.ports K B).at γ (f.reply z) = K.at γ z := by cases f <;> rfl

theorem restrict {V : LTyR (model N) Γ k} (h : ∀ γ z, V.at γ z ⊆ K.at γ z) :
    SubD K (V.set .none) := by
  induction K with
  | top => cases V; exact .top
  | arr => cases V; exact .arr (fun δ => h δ.1 δ.2) (Fx.le_none _)
  | prod _ _ i n => cases V; exact .prod (i (fun γ z => h γ (.inl z))) (n (fun γ z => h γ (.inr z)))

-- Keep the same representative `a` on both sides of a cut. Triple transport
-- uses the full framed agreement, even when an intermediate body takes steps.
theorem handlers (c : Chain f D X B t r u s)
    (sub : ∀ {v w : RTm (model N) Γ l (.lab k)} {J}, D (.eqLab X v w J) →
      SubD J (K.set .none) → D (.eqLab X v w (K.set .none)))
    (cut : ∀ {v w z : RTm (model N) Γ l (.lab k)}, D (.eqLab X v w (K.set .none)) →
      D (.eqLab X w z (K.set .none)) → D (.eqLab X v z (K.set .none)))
    (h : ∀ γ z w, w ∈ K.at γ z → Returns f B a γ z w) (g : AgreeLab r a B) :
    D (.eqLab X t u (K.set .none)) := by
  induction c with
  | @link t r u s J p q =>
    refine sub p (restrict ?_)
    intro γ z w hw
    obtain ⟨x, hx, e⟩ := h γ z w hw
    have b : TypLab (f.ports J B) a B := fun δ i => ((eqLab_iff.mp (sound q)).1 δ i).of_agree (g δ i)
    rw [← at_reply (B := B) (f := f) γ z]
    exact returned b hx e
  | trans c _ i n => exact cut (i g) (n ((agree c).symm.trans g))

end SSA.LabelCuts.Proofs
