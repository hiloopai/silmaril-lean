module

public import Silmaril.Logic.Isabelle.Logics.CCL.Sets.Defs

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Sets

open Silmaril.Logic.Isabelle.Logics.CCL

variable {s t a b : Term} {R : Set Program} {v w : Value}

theorem pair_eq : cls (.pair s t) = cls (.pair a b) ↔ Equiv s a ∧ Equiv t b := by
  refine ⟨fun h => Equiv.values (v := .pair s t) (w := .pair a b) (cls_eq.mp h), ?_⟩
  rintro ⟨h, k⟩
  apply cls_eq.mpr
  apply eq_iff.mpr
  exact ⟨values_below (v := .pair s t) (w := .pair a b) ⟨(eq_iff.mp h).1, (eq_iff.mp k).1⟩,
    values_below (v := .pair a b) (w := .pair s t) ⟨(eq_iff.mp h).2, (eq_iff.mp k).2⟩⟩

theorem gen_mono (q : Bool) : Monotone (gen q) := by
  rintro A B h _ ⟨s, t, e, k | ⟨v, w, ev, ew, m⟩⟩
  · exact ⟨s, t, e, .inl k⟩
  · exact ⟨s, t, e, .inr ⟨v, w, ev, ew, m.mono fun _ _ hx => h hx⟩⟩

private theorem transport (h : Equiv s a) (k : Equiv t b) (m : edge R a b) : edge R s t := by
  unfold edge
  rw [pair_eq.mpr ⟨h, k⟩]
  exact m

private theorem swap_matches {X : Term → Term → Prop} (m : Matches X v w) :
    Matches (Function.swap X) w v := by
  cases v <;> cases w <;> simp only [Matches, Function.swap] at *
  all_goals first | assumption | exact m.symm

private theorem forward_of_match {X : Term → Term → Prop}
    (hX : ∀ {s t a b : Term}, Equiv s a → Equiv t b → X a b → X s t)
    (h : Equiv s v.term) (k : Equiv t w.term) (m : Matches X v w) : Forward X s t := by
  intro u e
  have m₁ := (e.equiv.symm.trans h).values
  obtain ⟨z, f, m₂⟩ := k.symm.unfold w w.eval
  have m' : Matches X u w := m₁.compose (S := X) (fun _ _ _ x y => hX x (.refl _) y) m
  exact ⟨z, f, m'.compose (S := Silmaril.Logic.Isabelle.Logics.CCL.Equiv) (fun _ _ _ x y => hX (.refl _) y.symm x) m₂⟩

private theorem unpack {q} (k : edge (gen q R) s t) :
    Forward (edge R) s t ∧ (q = true → Forward (Function.swap (edge R)) t s) := by
  obtain ⟨a, b, e, h⟩ := k
  obtain ⟨sa, tb⟩ := pair_eq.mp e
  rcases h with ⟨ha, hb⟩ | ⟨v, w, ha, hb, m⟩
  · exact ⟨fun v f => (eq_bot_iff.mp (sa.trans (cls_eq.mp ha)) v f).elim,
      fun hq v f => (eq_bot_iff.mp (tb.trans (cls_eq.mp (hb hq))) v f).elim⟩
  · have ev := sa.trans (cls_eq.mp ha)
    have ew := tb.trans (cls_eq.mp hb)
    exact ⟨forward_of_match transport ev ew m, fun _ =>
      forward_of_match (fun h k => transport k h) ew ev (swap_matches m)⟩

/-- Pack a postfixed operational relation into an object set of pairs. -/
private theorem pack {q} (X : Term → Term → Prop)
    (hX : ∀ a b, X a b → Forward X a b ∧ (q = true → Forward (Function.swap X) b a))
    (h : X s t) : edge (gfp (gen q)) s t := by
  let A : Set Program := {z | ∃ x y, z = cls (.pair x y) ∧ X x y}
  have step : A ⊆ gen q A := by
    rintro z ⟨x, y, rfl, k⟩
    refine ⟨x, y, rfl, ?_⟩
    obtain ⟨fwd, back⟩ := hX x y k
    by_cases he : ∃ v, Eval x v
    · obtain ⟨v, e⟩ := he
      obtain ⟨w, f, m⟩ := fwd _ e
      exact .inr ⟨v, w, cls_eq.mpr e.equiv, cls_eq.mpr f.equiv,
        m.mono fun i j hij => ⟨i, j, rfl, hij⟩⟩
    · refine .inl ⟨cls_eq.mpr (eq_bot_iff.mpr fun v e => he ⟨v, e⟩), fun hq => ?_⟩
      apply cls_eq.mpr
      apply eq_bot_iff.mpr
      intro w e
      obtain ⟨v, f, _⟩ := back hq _ e
      exact he ⟨v, f⟩
  exact (show A ⊆ gfp (gen q) from le_sSup step) ⟨s, t, rfl, h⟩

theorem PO_iff : Below s t ↔ edge PO s t := by
  constructor
  · rintro ⟨X, h, a⟩
    exact pack X (fun x y b => ⟨h x y b, by simp⟩) a
  · intro h
    have e : gen false PO = PO := (OrderHom.mk _ (gen_mono false)).map_gfp
    exact ⟨edge PO, fun _ _ k => (unpack (e.symm ▸ k)).1, h⟩

theorem EQ_iff : Equiv s t ↔ edge EQ s t := by
  constructor
  · rintro ⟨X, h, a⟩
    exact pack X (fun x y b => ⟨(h x y b).1, fun _ => (h x y b).2⟩) a
  · intro h
    have e : gen true EQ = EQ := (OrderHom.mk _ (gen_mono true)).map_gfp
    refine ⟨edge EQ, ?_, h⟩
    intro x y k
    obtain ⟨f, g⟩ := unpack (e.symm ▸ k)
    exact ⟨f, g rfl⟩

variable {α : Type*} {f : Set α → Set α} {A : Set α}

theorem induct (m : Monotone f) (h : f (lfp f ∩ A) ⊆ A) : lfp f ⊆ A := by
  have e : f (lfp f) = lfp f := (OrderHom.mk _ m).map_lfp
  have k : f (lfp f ∩ A) ⊆ lfp f ∩ A :=
    Set.subset_inter ((m Set.inter_subset_left).trans e.subset) h
  exact (show lfp f ⊆ lfp f ∩ A from sInf_le k).trans Set.inter_subset_right

theorem coinduct2 (m : Monotone f) (h : A ⊆ f A ∪ gfp f) : A ⊆ gfp f := by
  have e : gfp f = f (gfp f) := (OrderHom.mk _ m).map_gfp.symm
  have k : gfp f ⊆ f (A ∪ gfp f) := e.subset.trans (m Set.subset_union_right)
  have step : A ∪ gfp f ⊆ f (A ∪ gfp f) :=
    Set.union_subset (h.trans (Set.union_subset (m Set.subset_union_left) k)) k
  exact Set.subset_union_left.trans (show A ∪ gfp f ⊆ gfp f from le_sSup step)

end Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Sets
