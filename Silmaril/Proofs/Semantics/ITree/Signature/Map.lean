module

public import Silmaril.Semantics.ITree.Signature.Thms
import Silmaril.Proofs.Semantics.ITree.Signature.Coherence

/-! # Proofs: translating trees with a result map, across universes -/

public section

namespace Silmaril.Elgot.ITree.Signature.Proofs

open CategoryTheory

universe u v w

/-- Partial iteration commutes with a state and result map, across universes. -/
theorem part_iter_map {X C : Type v} {Y D : Type w} (state : X → Y) (result : C → D)
    (f : X → _root_.Part (C ⊕ X)) (g : Y → _root_.Part (D ⊕ Y))
    (step : ∀ x, _root_.Part.map (Sum.map result state) (f x) = g (state x)) (x : X) :
    _root_.Part.map result (Elgot.iter f x) = Elgot.iter g (state x) := by
  apply _root_.Part.ext
  intro d
  rw [_root_.Part.mem_map_iff, Elgot.Part.mem_iter_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [Elgot.Part.mem_iter_iff] at hc
    induction hc with
    | done h =>
      refine .done ?_
      rw [← step]
      exact _root_.Part.mem_map_iff _ |>.mpr ⟨_, h, rfl⟩
    | more h _ ih =>
      refine .more ?_ ih
      rw [← step]
      exact _root_.Part.mem_map_iff _ |>.mpr ⟨_, h, rfl⟩
  · intro hr
    have key : ∀ y d, Elgot.Part.Runs g y d → ∀ x, y = state x → ∃ c, Elgot.Part.Runs f x c ∧ result c = d := by
      intro y d hr
      induction hr with
      | done h =>
        intro x hx
        subst hx
        rw [← step, _root_.Part.mem_map_iff] at h
        obtain ⟨s, hs, he⟩ := h
        cases s with
        | inl c => exact ⟨c, .done hs, Sum.inl.inj he⟩
        | inr _ => cases he
      | more h _ ih =>
        intro x hx
        subst hx
        rw [← step, _root_.Part.mem_map_iff] at h
        obtain ⟨s, hs, he⟩ := h
        cases s with
        | inl _ => cases he
        | inr x' =>
          obtain ⟨c, hc, rfl⟩ := ih x' (Sum.inr.inj he).symm
          exact ⟨c, .more hs hc, rfl⟩
    obtain ⟨c, hc, rfl⟩ := key _ _ hr x rfl
    exact ⟨c, (Elgot.Part.mem_iter_iff _ _ _).mpr hc, rfl⟩

variable {S T : Signature.{u}}

theorem tree_diverge_map {A : Type v} {B : Type w} (f : S ⟶ T) (a : A → B) :
    f.tree a (diverge : Tree S.Event A) = diverge := by
  apply out_injective
  simp [f.out_tree, out_diverge, _root_.Part.map_none]

theorem approx_bind_map {A B : Type v} {A' B' : Type w} (f : S ⟶ T) (a : A → A') (b : B → B') :
    ∀ (n : Nat) (x : Approx S.Event A n) (k : A → Approx S.Event B n) (k' : A' → Approx T.Event B' n),
      (∀ z, k' (a z) = f.approx b n (k z)) →
      f.approx b n (Approx.bind n x k) = Approx.bind n (f.approx a n x) k'
  | 0, _, _, _, _ => rfl
  | n + 1, x, k, k', hk => by
    simp only [Approx.bind, Hom.approx, Part.bind_eq_bind, Part.map_bind, Part.bind_map]
    apply congrArg (_root_.Part.bind x)
    funext node
    cases node with
    | ret z => exact (hk z).symm
    | @vis R event next =>
      let q : Request S.Event := ⟨R, event⟩
      change _root_.Part.map (f.visible b (f.approx b n))
          (_root_.Part.some (.vis event fun r => Approx.bind n (next r) (fun z => Approx.truncate n (k z)))) =
        _root_.Part.some (.vis (f.request q).2 fun r =>
          Approx.bind n (f.approx a n (next (f.reply q r))) (fun z => Approx.truncate n (k' z)))
      rw [_root_.Part.map_some]
      apply congrArg (fun k => _root_.Part.some (Visible.vis (f.request q).2 k))
      funext r
      exact approx_bind_map f a b n (next (f.reply q r)) _ _ (fun z => by
        rw [hk z, truncate_approx f b])

theorem tree_bind_map {A B : Type v} {A' B' : Type w} (f : S ⟶ T) (a : A → A') (b : B → B')
    (t : Tree S.Event A) (k : A → Tree S.Event B) (k' : A' → Tree T.Event B')
    (hk : ∀ z, k' (a z) = f.tree b (k z)) :
    f.tree b (t >>= k) = (f.tree a t >>= k') :=
  Tree.ext fun n => approx_bind_map f a b n (t.observe n) (fun z => (k z).observe n) (fun z => (k' z).observe n)
    (fun z => by rw [hk z]; rfl)

theorem approx_iter_map {A B : Type v} {A' B' : Type w} (f : S ⟶ T) (a : A → A') (b : B → B') :
    ∀ (n : Nat) (x : Approx S.Event (B ⊕ A) n) (k : A → Approx S.Event (B ⊕ A) n)
      (k' : A' → Approx T.Event (B' ⊕ A') n),
      (∀ z, k' (a z) = f.approx (Sum.map b a) n (k z)) →
      f.approx b n (Approx.iter n x k) = Approx.iter n (f.approx (Sum.map b a) n x) k'
  | 0, _, _, _, _ => rfl
  | n + 1, x, k, k', hk => by
    let state := f.approx (Sum.map b a) (n + 1)
    let result := f.visible b (f.approx b n)
    change _root_.Part.map result (Elgot.iter (Approx.iterStep n k) x) =
      Elgot.iter (Approx.iterStep n k') (state x)
    apply part_iter_map state result
    intro y
    change _root_.Part.map (Sum.map result state) (Approx.iterStep n k y) =
      Approx.iterStep n k' (_root_.Part.map (f.visible (Sum.map b a) (f.approx (Sum.map b a) n)) y)
    simp only [Approx.iterStep, Part.bind_eq_bind, Part.map_bind, Part.bind_map]
    apply congrArg (_root_.Part.bind y)
    funext node
    cases node with
    | ret s =>
      cases s with
      | inl c => rfl
      | inr z =>
        change _root_.Part.some (Sum.inr (state (k z))) = _root_.Part.some (Sum.inr (k' (a z)))
        rw [hk z]
    | @vis R event next =>
      let q : Request S.Event := ⟨R, event⟩
      change _root_.Part.some (Sum.inl (β := Approx T.Event (B' ⊕ A') (n + 1)) (result (.vis event fun r =>
          Approx.iter n (next r) (fun z => Approx.truncate n (k z))))) =
        _root_.Part.some (Sum.inl (Visible.vis (f.request q).2 fun r =>
          Approx.iter n (f.approx (Sum.map b a) n (next (f.reply q r)))
            (fun z => Approx.truncate n (k' z))))
      apply congrArg (fun k => _root_.Part.some (Sum.inl (β := Approx T.Event (B' ⊕ A') (n + 1))
        (Visible.vis (f.request q).2 k)))
      funext r
      exact approx_iter_map f a b n (next (f.reply q r)) _ _ (fun z => by
        rw [hk z, truncate_approx f (Sum.map b a)])

theorem tree_iter_map {A B : Type v} {A' B' : Type w} (f : S ⟶ T) (a : A → A') (b : B → B')
    (step : A → Tree S.Event (B ⊕ A)) (step' : A' → Tree T.Event (B' ⊕ A'))
    (hs : ∀ z, step' (a z) = f.tree (Sum.map b a) (step z)) (x : A) :
    f.tree b (Elgot.iter step x) = Elgot.iter step' (a x) := by
  apply Tree.ext
  intro n
  change f.approx b n ((Elgot.iter step x).observe n) = (Elgot.iter step' (a x)).observe n
  simp only [observe_iter]
  rw [hs x]
  exact approx_iter_map f a b n ((step x).observe n) (fun z => (step z).observe n) (fun z => (step' z).observe n)
    (fun z => by rw [hs z]; rfl)

end Silmaril.Elgot.ITree.Signature.Proofs
