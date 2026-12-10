module

public import Silmaril.Logic.Isabelle.Logics.LK0.Derivations.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Derivations

open Silmaril.Logic.Isabelle.Logics.LK0
open Silmaril.Consequence (DerivationSystem Gentzen.Seq)

variable {k : ℕ} {Γ : List FirstOrder.Judgment}

theorem infer {r ps c} (h : FirstOrder.Step r ps c)
    (hs : ∀ p ∈ ps, FirstOrder.system.derives Γ p) : FirstOrder.system.derives Γ c := by
  obtain ⟨ts, ht, rfl⟩ := DerivationSystem.exists_trees hs
  exact ⟨_, .infer h ht, rfl⟩

theorem prop {r ps c} (h : Step (ops k) r ps c)
    (hs : ∀ s ∈ ps, proves Γ s.1 s.2) : proves Γ c.1 c.2 :=
  infer (.prop [] h) (List.forall_mem_map.mpr hs)

theorem one {r a c} (h : Step (ops k) r [a] c) (ha : proves Γ a.1 a.2) :
    proves Γ c.1 c.2 := prop h (List.forall_mem_singleton.mpr ha)

theorem two {r a b c} (h : Step (ops k) r [a, b] c)
    (ha : proves Γ a.1 a.2) (hb : proves Γ b.1 b.2) : proves Γ c.1 c.2 :=
  prop h (List.forall_mem_cons.mpr ⟨ha, List.forall_mem_singleton.mpr hb⟩)

theorem basic {h e : List (Formula k)} {a} (hl : a ∈ h) (hr : a ∈ e) : proves Γ h e := by
  obtain ⟨h, g, rfl⟩ := List.append_of_mem hl
  obtain ⟨e, f, rfl⟩ := List.append_of_mem hr
  exact prop (.basic h a g e f) (by simp)

private theorem subset {F : Type} (P : List F → Prop)
    (thin : ∀ a b, P a → P (a ++ b))
    (swap : ∀ p a b, P (p :: (a ++ b)) → P (a ++ p :: b))
    (cont : ∀ a p b, P (a ++ p :: p :: b) → P (a ++ p :: b))
    {xs ys} (h : xs ⊆ ys) (d : P xs) : P ys := by
  have remove : ∀ zs : List F, zs ⊆ ys → P (zs ++ ys) → P ys := by
    intro zs
    induction zs with
    | nil => exact fun _ d => d
    | cons p zs ih =>
      intro sub proof
      apply ih (fun _ hm => sub (.tail _ hm))
      obtain ⟨a, b, he⟩ := List.append_of_mem (List.mem_append_right zs (sub (.head _)))
      rw [List.cons_append, he] at proof
      rw [he]
      exact cont a p b (swap p a (p :: b) proof)
  exact remove xs h (thin xs ys d)

theorem weakL {h h' e : List (Formula k)} (w : h ⊆ h') (d : proves Γ h e) : proves Γ h' e := by
  apply subset (fun xs => proves Γ xs e) _ _ _ w d
  · intro a b da
    simpa using one (Γ := Γ) (.thinLS a b [] e) (by simpa using da)
  · intro p a b da
    simpa using one (Γ := Γ) (.exchLS [] [p] a b e) da
  · intro a p b da
    simpa using one (Γ := Γ) (.contLS a [p] b e) (by simpa using da)

theorem weakR {h e e' : List (Formula k)} (w : e ⊆ e') (d : proves Γ h e) : proves Γ h e' := by
  apply subset (fun xs => proves Γ h xs) _ _ _ w d
  · intro a b da
    simpa using one (Γ := Γ) (.thinRS h a b []) (by simpa using da)
  · intro p a b da
    simpa using one (Γ := Γ) (.exchRS h [] [p] a b) da
  · intro a p b da
    simpa using one (Γ := Γ) (.contRS h a [p] b) (by simpa using da)

theorem closed : Silmaril.Consequence.Gentzen.Closed Silmaril.Consequence.Gentzen.defaultRules (proves Γ (k := k)) := by
  refine ⟨fun _ _ _ _ => basic, fun _ _ _ _ hl hr d => weakR hr (weakL hl d), ?_⟩
  intro _ h h' e e' a dl dr
  apply two (.cut (h ++ h') (e ++ e') a)
  · exact weakL (by grind) (weakR (by grind) dl)
  · exact weakR (by grind) (weakL (by grind) dr)

theorem detach {h e : List (Formula k)} {a}
    (ha : proves Γ h [a]) (d : proves Γ (a :: h) e) : proves Γ h e :=
  two (.cut h e a) (weakR (by simp) ha) (weakL (by grind) d)

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Derivations
