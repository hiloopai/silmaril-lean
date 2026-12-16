module

public import Mathlib.Data.Set.Finite.Lattice
public import Silmaril.Proofs.SSA.MorphismCompleteness.CounterRuns

/-! Neel Krishnaswami's C3. Finite postfixed sets and the decomposition of nested recursion. -/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness.Counter.Proofs

/-- A finite graph witnessing divergence. A vertex either has a local
witness or can continue within the graph. No determinism is assumed. -/
def Regular {X : Type} (step : X → X → Prop) (localD : X → Prop) (x : X) : Prop :=
  ∃ U : Set X, U.Finite ∧ x ∈ U ∧ ∀ a ∈ U, localD a ∨ ∃ b ∈ U, step a b

namespace Regular

variable {X : Type} {R S : X → X → Prop} {P Q I : X → Prop} {x y : X}

theorem here (h : P x) : Regular R P x :=
  ⟨{x}, Set.finite_singleton x, rfl, by rintro _ rfl; exact .inl h⟩

theorem head (h : R x y) (r : Regular R P y) : Regular R P x := by
  obtain ⟨U, fin, hy, ok⟩ := r
  refine ⟨insert x U, fin.insert _, .inl rfl, ?_⟩
  rintro a (rfl | ha)
  · exact .inr ⟨y, .inr hy, h⟩
  · rcases ok a ha with p | ⟨b, hb, q⟩
    · exact .inl p
    · exact .inr ⟨b, .inr hb, q⟩

theorem reach (h : Star R x y) (r : Regular R P y) : Regular R P x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact r
  | head s _ ih => exact head s ih

theorem unroll : Regular R P x ↔ P x ∨ ∃ y, R x y ∧ Regular R P y := by
  constructor
  · rintro ⟨U, fin, hx, ok⟩
    rcases ok x hx with p | ⟨y, hy, q⟩
    · exact .inl p
    · exact .inr ⟨y, q, U, fin, hy, ok⟩
  · rintro (p | ⟨y, q, r⟩)
    · exact here p
    · exact head q r

theorem restrict (hi : I x) (hp : ∀ a, I a → P a → Q a)
    (hs : ∀ a b, I a → R a b → I b ∧ S a b) (r : Regular R P x) : Regular S Q x := by
  obtain ⟨U, fin, hx, ok⟩ := r
  refine ⟨{a | a ∈ U ∧ I a}, fin.subset fun _ h => h.1, ⟨hx, hi⟩, ?_⟩
  rintro a ⟨ha, ia⟩
  rcases ok a ha with p | ⟨b, hb, q⟩
  · exact .inl (hp _ ia p)
  · exact .inr ⟨b, ⟨hb, (hs _ _ ia q).1⟩, (hs _ _ ia q).2⟩

theorem mono (hp : ∀ a, P a → Q a) (hs : ∀ a b, R a b → S a b) :
    Regular R P x → Regular S Q x :=
  restrict (I := fun _ => True) trivial (fun a _ => hp a) (fun a b _ e => ⟨trivial, hs a b e⟩)

theorem split : Regular R (fun a => P a ∨ Q a) x ↔
    Regular R P x ∨ ∃ a, Star R x a ∧ Q a := by
  constructor
  · intro r
    by_cases h : ∃ a, Star R x a ∧ Q a
    · exact .inr h
    · exact .inl (restrict (I := Star R x) .refl
        (fun a ha p => p.resolve_right (fun q => h ⟨a, ha, q⟩)) (fun _ _ u v => ⟨u.tail v, v⟩) r)
  · rintro (p | ⟨a, h, q⟩)
    · exact mono (fun _ => Or.inl) (fun _ _ => id) p
    · exact reach h (here (.inr q))

/-- Glue finitely many finite witnesses by reconnecting their open edges. -/
theorem glue {U : Set X} (fin : U.Finite) (hx : x ∈ U)
    (h : ∀ a ∈ U, Regular R (fun c => P c ∨ ∃ b ∈ U, R c b) a) : Regular R P x := by
  classical
  let V := fun a => if p : a ∈ U then (h a p).choose else ∅
  have hv (a) (p : a ∈ U) : V a = (h a p).choose := dite_eq_left p
  let W := ⋃ a ∈ U, V a
  have inc (a) (ha : a ∈ U) (b) (hb : b ∈ (h a ha).choose) : b ∈ W :=
    Set.mem_iUnion₂.mpr ⟨a, ha, (hv a ha).symm ▸ hb⟩
  have root (b) (hb : b ∈ U) := inc b hb b (h b hb).choose_spec.2.1
  refine ⟨W, Set.Finite.biUnion fin (fun a ha => by rw [hv a ha]; exact (h a ha).choose_spec.1), root x hx, ?_⟩
  intro c hc
  obtain ⟨a, ha, hc⟩ := Set.mem_iUnion₂.mp hc
  rw [hv a ha] at hc
  rcases (h a ha).choose_spec.2.2 c hc with (p | ⟨b, hb, q⟩) | ⟨b, hb, q⟩
  · exact .inl p
  · exact .inr ⟨b, root b hb, q⟩
  · exact .inr ⟨b, inc a ha b hb, q⟩

/-- Diagonal for nested iteration. Inner finite segments become outer
edges. Inner cycles become local witnesses in the outer graph. -/
theorem diagonal :
    Regular (fun a b => ∃ c, Star R a c ∧ S c b) (Regular R P) x ↔
      Regular (fun a b => R a b ∨ S a b) P x := by
  constructor
  · rintro ⟨U, fin, hx, ok⟩
    apply glue fin hx
    intro a ha
    rcases ok a ha with p | ⟨b, hb, c, r, s⟩
    · exact mono (fun _ => Or.inl) (fun _ _ => Or.inl) p
    · apply mono (fun _ => id) (fun _ _ => Or.inl) (reach r (here (.inr ⟨b, hb, .inr s⟩)))
  · rintro ⟨U, fin, hx, ok⟩
    refine ⟨U, fin, hx, fun a ha => ?_⟩
    have grow : Regular R (fun c => P c ∨ ∃ b ∈ U, S c b) a := by
      refine ⟨U, fin, ha, fun c hc => ?_⟩
      rcases ok c hc with p | ⟨b, hb, r | s⟩
      · exact .inl (.inl p)
      · exact .inr ⟨b, hb, r⟩
      · exact .inl (.inr ⟨b, hb, s⟩)
    rcases split.mp grow with h | ⟨c, r, b, hb, s⟩
    · exact .inl h
    · exact .inr ⟨b, hb, c, r, s⟩

end Regular
end Silmaril.SSA.MorphismCompleteness.Counter.Proofs
