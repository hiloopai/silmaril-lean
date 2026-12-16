module

public import Silmaril.Proofs.SSA.MorphismCompleteness.CycleTransport

/-! Neel Krishnaswami's C3. Transport of marked divergence and finite returns from a commuting square. -/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness.Counter.Proofs

namespace Obs

variable {X Y Z : Type}

/-- Simulate only the recursive port. -/
def hat (h : X → Obs Z) : Y ⊕ X → Obs (Y ⊕ Z) :=
  Sum.elim (fun y => ret (.inl y)) (fun a => (h a).bind (fun z => ret (.inr z)))

variable {f : X → Obs (Y ⊕ X)} {g : Z → Obs (Y ⊕ Z)} {h : X → Obs Z} {I : X → Prop}

def Square (I : X → Prop) (f : X → Obs (Y ⊕ X)) (g : Z → Obs (Y ⊕ Z)) (h : X → Obs Z) :=
  ∀ x, I x → (f x).bind (hat h) = (h x).bind g

variable (sq : Square I f g h) {a : X} (ha : I a)
include sq ha

theorem Square.step (d : Z) :
    (∃ c, back f a c ∧ (h c).out d) ↔ ∃ b, (h a).out b ∧ back g b d := by
  have eq := congrArg (fun o => o.out (.inr d)) (sq a ha)
  simpa [bind, hat, ret, Sum.exists, back] using iff_of_eq eq

theorem Square.exit (y : Y) : (f a).out (.inl y) ↔ ∃ b, (h a).out b ∧ (g b).out (.inl y) := by
  have eq := congrArg (fun o => o.out (.inl y)) (sq a ha)
  simpa [bind, hat, ret, Sum.exists] using iff_of_eq eq

variable (inv : ∀ a c, I a → back f a c → I c)
include inv

theorem Square.local_mark (none : ∀ a, I a → ¬ (h a).marked) :
    (f a).marked ↔ ∃ b, (h a).out b ∧ (g b).marked := by
  have e := congrArg marked (sq a ha)
  have no : ¬ ∃ c, (f a).out (.inr c) ∧ (h c).marked :=
    fun ⟨c, r, m⟩ => none c (inv _ _ ha r) m
  simpa [bind, hat, ret, Sum.exists, no, none a ha] using iff_of_eq e

theorem Square.returns (y : Y) : (iter f a).out y ↔ ((h a).bind (iter g)).out y := by
  constructor
  · rintro ⟨c, p, q⟩
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨b, m, s⟩ := (sq.exit ha y).mp q
      exact ⟨b, m, b, .refl, s⟩
    | head r _ ih =>
      obtain ⟨d, n, b, v, s⟩ := ih (inv _ _ ha r)
      obtain ⟨z, m, u⟩ := (sq.step ha d).mp ⟨_, r, n⟩
      exact ⟨z, m, b, v.head u, s⟩
  · rintro ⟨b, m, d, p, s⟩
    induction p using Relation.ReflTransGen.head_induction_on generalizing a with
    | refl => exact ⟨_, .refl, (sq.exit ha y).mpr ⟨_, m, s⟩⟩
    | head r _ ih =>
      obtain ⟨c, u, n⟩ := (sq.step ha _).mpr ⟨_, m, r⟩
      obtain ⟨x, v, q⟩ := ih (inv _ _ ha u) n
      exact ⟨x, v.head u, q⟩

theorem Square.iterate (sizeX : X → ℕ) (sizeZ : Z → ℕ)
    (fx : ∀ n, {a | sizeX a ≤ n}.Finite) (fz : ∀ n, {b | sizeZ b ≤ n}.Finite)
    (total : ∀ a, I a → ∃ b, (h a).out b) (none : ∀ a, I a → ¬ (h a).marked)
    (forward : ∀ a b c, I a → (h a).out b → back f a c → ∃ d, back g b d ∧ (h c).out d)
    (cap : ∀ a b c d, I a → (h a).out b → back f a c → back g b d → (h c).out d →
      sizeX c = sizeZ d ∨ (sizeX c = sizeX a ∧ sizeZ d = sizeZ b)) :
    iter f a = (h a).bind (iter g) := by
  apply ext (sq.returns ha inv)
  simp only [bind, none a ha, false_or]
  exact Regular.transport sizeX sizeZ fx fz total inv (fun _ p => sq.local_mark p inv none)
    (fun _ d p => sq.step p d) forward cap ha

end Obs
end Silmaril.SSA.MorphismCompleteness.Counter.Proofs
