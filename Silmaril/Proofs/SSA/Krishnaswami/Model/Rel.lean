module

public import Silmaril.SSA.Krishnaswami.Model.Rel.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Rel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace TypeModel

namespace Rel

variable {Δ Δ' A A' B C : Type u}

theorem proof_bind_assoc (f : Δ → Set A) (g : Δ × A → Set B) (h : Δ × B → Set C) :
    bind (bind f g) h = bind f (bind g fun p => h (p.1.1, p.2)) := by
  funext d; ext c
  constructor
  · rintro ⟨b, ⟨a, ha, hb⟩, hc⟩; exact ⟨a, ha, b, hb, hc⟩
  · rintro ⟨a, ha, b, hb, hc⟩; exact ⟨b, ⟨a, ha, hb⟩, hc⟩

theorem proof_run_reidx (u : Δ' → Δ) (g : Δ × A → Set (B ⊕ A)) {d : Δ'} {a : A} {b : B} :
    Run (fun p => g (u p.1, p.2)) d a b ↔ Run g (u d) a b := by
  constructor
  · intro r
    induction r with
    | done h => exact .done h
    | step h _ ih => exact .step h ih
  · intro r
    induction r with
    | done h => exact .done h
    | step h _ ih => exact .step h ih

theorem proof_iter_fix (g : Δ × A → Set (B ⊕ A)) :
    iter g = bind g (case (pure Prod.snd) fun p => iter g (p.1.1, p.2)) := by
  funext ⟨d, a⟩; ext b
  change Run g d a b ↔ ∃ z, z ∈ g (d, a) ∧ b ∈ Sum.elim (fun b' => {b'}) (fun a' => {b | Run g d a' b}) z
  constructor
  · intro r
    cases r with
    | done h => exact ⟨.inl b, h, rfl⟩
    | step h r' => exact ⟨.inr _, h, r'⟩
  · rintro ⟨z, hz, hb⟩
    cases z with
    | inl b' => cases hb; exact Run.done hz
    | inr a' => exact Run.step hz hb

theorem proof_iter_bind (g : Δ × A → Set (B ⊕ A)) (h : Δ × B → Set C) :
    bind (iter g) (fun p => h (p.1.1, p.2)) =
      iter (bind g (case (bind (fun p => h (p.1.1, p.2)) (pure fun p => Sum.inl p.2))
        (pure fun p => Sum.inr p.2))) := by
  have mem_inl : ∀ {d : Δ} {a : A} {c : C},
      Sum.inl c ∈ bind g (case (bind (fun p => h (p.1.1, p.2)) (pure fun p => Sum.inl p.2))
        (pure fun p => Sum.inr p.2)) (d, a) ↔ ∃ b, Sum.inl b ∈ g (d, a) ∧ c ∈ h (d, b) := by
    intro d a c
    constructor
    · rintro ⟨z, hz, hc⟩
      cases z with
      | inl b =>
        obtain ⟨c', hc', e⟩ := hc
        cases e
        exact ⟨b, hz, hc'⟩
      | inr a' => cases hc
    · rintro ⟨b, hb, hc⟩
      exact ⟨.inl b, hb, c, hc, rfl⟩
  have mem_inr : ∀ {d : Δ} {a a' : A},
      Sum.inr a' ∈ bind g (case (bind (fun p => h (p.1.1, p.2)) (pure fun p => Sum.inl p.2))
        (pure fun p => Sum.inr p.2)) (d, a) ↔ Sum.inr a' ∈ g (d, a) := by
    intro d a a'
    constructor
    · rintro ⟨z, hz, hc⟩
      cases z with
      | inl b => obtain ⟨c', _, e⟩ := hc; cases e
      | inr a'' => cases hc; exact hz
    · intro ha
      exact ⟨.inr a', ha, rfl⟩
  funext ⟨d, a⟩; ext c
  change (∃ b, Run g d a b ∧ c ∈ h (d, b)) ↔ Run _ d a c
  constructor
  · rintro ⟨b, r, hc⟩
    induction r with
    | done hb => exact Run.done (mem_inl.2 ⟨_, hb, hc⟩)
    | step ha _ ih => exact Run.step (mem_inr.2 ha) (ih hc)
  · intro r
    induction r with
    | done hc =>
      obtain ⟨b, hb, hc⟩ := mem_inl.1 hc
      exact ⟨b, Run.done hb, hc⟩
    | step ha _ ih =>
      obtain ⟨b, r, hc⟩ := ih
      exact ⟨b, Run.step (mem_inr.1 ha) r, hc⟩

theorem proof_iter_codiag (g : Δ × A → Set ((B ⊕ A) ⊕ A)) :
    iter (iter g) = iter (bind g (pure fun p => codiag p.2)) := by
  have mem : ∀ {d : Δ} {a : A} {z : B ⊕ A},
      z ∈ bind g (pure fun p => codiag p.2) (d, a) ↔ ∃ y, y ∈ g (d, a) ∧ z = codiag y := by
    intro d a z
    constructor
    · rintro ⟨y, hy, e⟩; exact ⟨y, hy, e⟩
    · rintro ⟨y, hy, e⟩; exact ⟨y, hy, e⟩
  have inner : ∀ {d : Δ} {a : A} {z : B ⊕ A}, Run g d a z →
      (∀ b, z = .inl b → Run (bind g (pure fun p => codiag p.2)) d a b) ∧
      (∀ a' b, z = .inr a' → Run (bind g (pure fun p => codiag p.2)) d a' b →
        Run (bind g (pure fun p => codiag p.2)) d a b) := by
    intro d a z r
    induction r with
    | done hz =>
      constructor
      · rintro b rfl; exact Run.done (mem.2 ⟨_, hz, rfl⟩)
      · rintro a' b rfl r'; exact Run.step (mem.2 ⟨_, hz, rfl⟩) r'
    | step hz _ ih =>
      constructor
      · rintro b rfl; exact Run.step (mem.2 ⟨_, hz, rfl⟩) (ih.1 b rfl)
      · rintro a' b rfl r'; exact Run.step (mem.2 ⟨_, hz, rfl⟩) (ih.2 a' b rfl r')
  -- a run of the outer loop, each step of which is a run of the inner loop
  have fwd : ∀ {d : Δ} {a : A} {b : B}, Run (iter g) d a b →
      Run (bind g (pure fun p => codiag p.2)) d a b := by
    intro d a b r
    induction r with
    | done h => exact (inner h).1 _ rfl
    | step h _ ih => exact (inner h).2 _ _ rfl ih
  have bwd : ∀ {d : Δ} {a : A} {b : B}, Run (bind g (pure fun p => codiag p.2)) d a b →
      Run (iter g) d a b := by
    intro d a b r
    induction r with
    | done h =>
      obtain ⟨y, hy, e⟩ := mem.1 h
      cases y with
      | inl z => cases e; exact Run.done (Run.done hy)
      | inr a' => cases e
    | step h _ ih =>
      obtain ⟨y, hy, e⟩ := mem.1 h
      cases y with
      | inl z =>
        cases e
        exact Run.step (Run.done hy) ih
      | inr a' =>
        cases e
        cases ih with
        | done h' => exact Run.done (Run.step hy h')
        | step h' r' => exact Run.step (Run.step hy h') r'
  funext ⟨d, a⟩; ext b
  exact ⟨fwd, bwd⟩

theorem proof_iter_unif (h : Δ × A → A') (g : Δ × A → Set (B ⊕ A)) (g' : Δ × A' → Set (B ⊕ A'))
    (hyp : bind g (case (pure fun p => Sum.inl p.2) (pure fun p => Sum.inr (h (p.1.1, p.2)))) =
      fun p => g' (p.1, h p)) :
    iter g = fun p => iter g' (p.1, h p) := by
  have hyp' : ∀ (d : Δ) (a : A) (z : B ⊕ A'), z ∈ g' (d, h (d, a)) ↔
      ∃ y, y ∈ g (d, a) ∧ z = Sum.elim Sum.inl (fun a₁ => Sum.inr (h (d, a₁))) y := by
    intro d a z
    rw [← show bind g (case (pure fun p => Sum.inl p.2)
      (pure fun p => Sum.inr (h (p.1.1, p.2)))) (d, a) = g' (d, h (d, a)) from congrFun hyp (d, a)]
    constructor
    · rintro ⟨y, hy, e⟩
      refine ⟨y, hy, ?_⟩
      cases y with
      | inl b => exact e
      | inr a₁ => exact e
    · rintro ⟨y, hy, e⟩
      refine ⟨y, hy, ?_⟩
      cases y with
      | inl b => exact e
      | inr a₁ => exact e
  have fwd : ∀ {d : Δ} {a : A} {b : B}, Run g d a b → Run g' d (h (d, a)) b := by
    intro d a b r
    induction r with
    | done hb => exact Run.done ((hyp' d _ _).2 ⟨_, hb, rfl⟩)
    | step ha _ ih => exact Run.step ((hyp' d _ _).2 ⟨_, ha, rfl⟩) ih
  have bwd : ∀ {d : Δ} {a'' : A'} {b : B}, Run g' d a'' b → ∀ a, a'' = h (d, a) → Run g d a b := by
    intro d a'' b r
    induction r with
    | done hb =>
      rintro a rfl
      obtain ⟨y, hy, e⟩ := (hyp' d a _).1 hb
      cases y with
      | inl b' => cases e; exact Run.done hy
      | inr a₁ => cases e
    | step ha _ ih =>
      rintro a rfl
      obtain ⟨y, hy, e⟩ := (hyp' d a _).1 ha
      cases y with
      | inl b' => cases e
      | inr a₁ => cases e; exact Run.step hy (ih a₁ rfl)
  funext ⟨d, a⟩; ext b
  exact ⟨fwd, fun r => bwd r a rfl⟩

end Rel

end TypeModel

end SSA
