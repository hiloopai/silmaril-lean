module

public import Silmaril.Proofs.SSA.MorphismCompleteness.Observations

/-! Neel Krishnaswami's C3. Pulling back finite divergence witnesses along a relation with bounded fibers. -/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness.Counter.Proofs

namespace Regular

variable {X Z : Type} {R : X → X → Prop} {S : Z → Z → Prop}
    {P : X → Prop} {Q : Z → Prop} {H : X → Z → Prop} {x : X} {z : Z}

theorem cases : Regular R P x ↔ Regular R (fun _ => False) x ∨ ∃ a, Star R x a ∧ P a := by
  simpa only [false_or] using (split (R := R) (P := fun _ => False) (Q := P) (x := x))

/-- Lift a finite graph, allowing many representatives per vertex.
A lifted step either preserves the previous size or synchronizes
with the new vertex. Thus only finitely many sizes can occur. -/
theorem lift_cycle (f : X → ℕ) (g : Z → ℕ) (fin : ∀ n, {a | g a ≤ n}.Finite)
    (step : ∀ a b c, H a b → R a c → ∃ d, S b d ∧ H c d ∧ (g d = g b ∨ g d = f c))
    (h : H x z) (r : Regular R (fun _ => False) x) : Regular S Q z := by
  obtain ⟨U, hu, hx, ok⟩ := r
  let N := insert (g z) (f '' U)
  have hn : N.Finite := (hu.image f).insert _
  let V := {b | g b ∈ N ∧ ∃ a ∈ U, H a b}
  have hv : V.Finite := by
    apply (Set.Finite.biUnion hn (fun n _ => fin n)).subset
    exact fun b hb => Set.mem_iUnion₂.mpr ⟨g b, hb.1, Nat.le_refl (g b)⟩
  refine ⟨V, hv, ⟨.inl rfl, x, hx, h⟩, ?_⟩
  rintro b ⟨n, a, ha, hab⟩
  obtain ⟨c, hc, p⟩ := (ok a ha).resolve_left id
  obtain ⟨d, q, hcd, e | e⟩ := step a b c hab p
  · exact .inr ⟨d, ⟨e.symm ▸ n, c, hc, hcd⟩, q⟩
  · exact .inr ⟨d, ⟨.inr ⟨c, hc, e.symm⟩, c, hc, hcd⟩, q⟩

/-- The forward path to a local mark is reconstructed backwards:
the square need only produce *some* related intermediate output. -/
theorem transport {I : X → Prop} (f : X → ℕ) (g : Z → ℕ)
    (fx : ∀ n, {a | f a ≤ n}.Finite) (fz : ∀ n, {b | g b ≤ n}.Finite)
    (total : ∀ a, I a → ∃ b, H a b) (inv : ∀ a c, I a → R a c → I c)
    (loc : ∀ a, I a → (P a ↔ ∃ b, H a b ∧ Q b))
    (square : ∀ a d, I a → ((∃ c, R a c ∧ H c d) ↔ ∃ b, H a b ∧ S b d))
    (forward : ∀ a b c, I a → H a b → R a c → ∃ d, S b d ∧ H c d)
    (cap : ∀ a b c d, I a → H a b → R a c → S b d → H c d →
      f c = g d ∨ (f c = f a ∧ g d = g b))
    (hx : I x) : Regular R P x ↔ ∃ z, H x z ∧ Regular S Q z := by
  constructor
  · intro h
    rcases cases.mp h with cycle | ⟨a, p, ha⟩
    · obtain ⟨b, hb⟩ := total x hx
      refine ⟨b, hb, lift_cycle (H := fun a b => I a ∧ H a b) f g fz ?_ ⟨hx, hb⟩ cycle⟩
      rintro a b c ⟨i, m⟩ r
      obtain ⟨d, s, n⟩ := forward a b c i m r
      rcases cap _ _ _ _ i m r s n with e | e
      · exact ⟨d, s, ⟨inv _ _ i r, n⟩, .inr e.symm⟩
      · exact ⟨d, s, ⟨inv _ _ i r, n⟩, .inl e.2⟩
    · clear h
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl =>
        obtain ⟨b, m, q⟩ := (loc _ hx).mp ha
        exact ⟨b, m, here q⟩
      | head r _ ih =>
        obtain ⟨d, n, q⟩ := ih (inv _ _ hx r)
        obtain ⟨b, m, s⟩ := (square _ _ hx).mp ⟨_, r, n⟩
        exact ⟨b, m, head s q⟩
  · rintro ⟨b, m, h⟩
    rcases cases.mp h with cycle | ⟨d, p, hd⟩
    · refine lift_cycle (H := fun b a => I a ∧ H a b) g f fx ?_ ⟨hx, m⟩ cycle
      rintro b a d ⟨i, n⟩ s
      obtain ⟨c, r, m⟩ := (square _ _ i).mpr ⟨b, n, s⟩
      rcases cap _ _ _ _ i n r s m with e | e
      · exact ⟨c, r, ⟨inv _ _ i r, m⟩, .inr e⟩
      · exact ⟨c, r, ⟨inv _ _ i r, m⟩, .inl e.1⟩
    · clear h
      induction p using Relation.ReflTransGen.head_induction_on generalizing x with
      | refl => exact here ((loc _ hx).mpr ⟨_, m, hd⟩)
      | head s _ ih =>
        obtain ⟨c, r, n⟩ := (square _ _ hx).mpr ⟨_, m, s⟩
        exact head r (ih (inv _ _ hx r) n)

end Regular
end Silmaril.SSA.MorphismCompleteness.Counter.Proofs
