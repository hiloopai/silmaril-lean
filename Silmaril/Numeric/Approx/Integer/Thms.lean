module

public import Silmaril.Numeric.Approx.Integer.Defs
public import Silmaril.Numeric.Approx.Core.Thms
import Silmaril.Numeric.Exact.Thms
import Silmaril.Proofs.Numeric.Approx.Integer.Ranges

/-! Integer range certificates, exact embeddings and successful conversions. -/

public section

namespace Silmaril.Numeric.Approx

variable {p : ℕ → Prop} {r s : WithTop ℕ}

theorem intRun_finite (n : ℕ) :
    IntRun p n ↔ (∀ k ≤ n, p k) ∧ ¬ p (n + 1) :=
  Proofs.Numeric.Approx.Integer.run_finite n

theorem intRun_top : IntRun p ⊤ ↔ ∀ k, p k :=
  ⟨fun h k => (h k).mpr le_top k le_rfl, fun h _ => ⟨fun _ => le_top, fun _ k _ => h k⟩⟩

theorem IntRun.unique (h : IntRun p r) (g : IntRun p s) : r = s :=
  Proofs.Numeric.Approx.Integer.run_unique h g

variable {α : Type*} [GeneralView α] {c : ℤ → Option α} {a b : ℤ}

theorem exactIntRange_exists (h : ExactInt α 0) : ∃ lo hi, ExactIntRange α lo hi := by
  obtain ⟨l, hl⟩ := Proofs.Numeric.Approx.Integer.run_exists (p := fun n => ExactInt α (-(n : ℤ))) h
  obtain ⟨u, hu⟩ := Proofs.Numeric.Approx.Integer.run_exists (p := fun n => ExactInt α n) h
  exact ⟨l, u, hl, hu⟩

theorem ExactIntRange.unique {l u l' u' : WithTop ℕ}
    (h : ExactIntRange α l u) (g : ExactIntRange α l' u') : l = l' ∧ u = u' :=
  ⟨h.1.unique g.1, h.2.unique g.2⟩

theorem ExactIntRange.nonneg {l u : WithTop ℕ} (h : ExactIntRange α l u)
    {n : ℕ} (hn : (n : WithTop ℕ) ≤ u) : ExactInt α n := (h.2 n).mpr hn _ le_rfl

theorem ExactIntRange.nonpos {l u : WithTop ℕ} (h : ExactIntRange α l u)
    {n : ℕ} (hn : (n : WithTop ℕ) ≤ l) : ExactInt α (-(n : ℤ)) := (h.1 n).mpr hn _ le_rfl

theorem ExactIntRange.upper_gap {l : WithTop ℕ} {n : ℕ}
    (h : ExactIntRange α l n) : ¬ ExactInt α ((n : ℤ) + 1) := (intRun_finite n).mp h.2 |>.2

theorem ExactIntRange.lower_gap {u : WithTop ℕ} {n : ℕ}
    (h : ExactIntRange α n u) : ¬ ExactInt α (-((n : ℤ) + 1)) := (intRun_finite n).mp h.1 |>.2

@[simp] theorem observeInt_none : observeInt c a = none ↔ c a = none := by simp [observeInt]

/-- A failure or a special output cannot witness either finite predicate. -/
theorem not_finite_conversion (h : ∀ r, observeInt c a ≠ some (Value.finite r)) :
    ¬ RoundTrips c a ∧ ¬ CollisionFree c a ∧ ∀ b, ¬ IntCollision c a b :=
  ⟨h a, fun ⟨⟨r, hr⟩, _⟩ => h r hr, fun _ ⟨_, r, hr, _⟩ => h r hr⟩

theorem RoundTrips.exactInt (h : RoundTrips c a) : ExactInt α a := by
  cases he : c a with
  | none => simp [RoundTrips, observeInt, he] at h
  | some x => exact ⟨x, by simpa [RoundTrips, observeInt, he] using h⟩

theorem RoundTrips.inj (ha : RoundTrips c a) (hb : RoundTrips c b)
    (he : observeInt c a = observeInt c b) : a = b := by
  simpa using ha.symm.trans (he.trans hb)

theorem collisionFree_iff (a : ℤ) :
    CollisionFree c a ↔ (∃ r : ℝ, observeInt c a = some (Value.finite r)) ∧
      ∀ b, ¬ IntCollision c a b :=
  Proofs.Numeric.Approx.Integer.collisionFree_iff a

/-- If success always preserves the input, every accepted input is unique. -/
theorem checked_collisionFree (h : ∀ b, c b ≠ none → RoundTrips c b) (a : ℤ) :
    CollisionFree c a ↔ c a ≠ none :=
  Proofs.Numeric.Approx.Integer.checked_collisionFree h a

namespace IntEmbedding

variable {e : ℤ → α}

theorem injective (h : IntEmbedding e) : Function.Injective e := by
  intro a b he
  simpa using (h a).symm.trans ((congrArg toValue he).trans (h b))

theorem exactInt (h : IntEmbedding e) (z : ℤ) : ExactInt α z := ⟨e z, h z⟩

theorem neighborExact (h : IntEmbedding e) (z : ℤ) : NeighborExact α z :=
  ⟨h.exactInt z, h.exactInt _, h.exactInt _⟩

theorem range (h : IntEmbedding e) : ExactIntRange α ⊤ ⊤ :=
  ⟨intRun_top.mpr (fun _ => h.exactInt _), intRun_top.mpr (fun _ => h.exactInt _)⟩

theorem roundTrips (h : IntEmbedding e) (z : ℤ) : RoundTrips (fun n => some (e n)) z :=
  congrArg some (h z)

theorem collisionFree (h : IntEmbedding e) (z : ℤ) : CollisionFree (fun n => some (e n)) z :=
  ⟨⟨z, h.roundTrips z⟩, fun b => (h.roundTrips b).inj (h.roundTrips z)⟩

end IntEmbedding

theorem real_intEmbedding : IntEmbedding (fun z : ℤ => (z : ℝ)) := fun _ => rfl

theorem rat_intEmbedding : IntEmbedding (fun z : ℤ => (z : ℚ)) := by
  intro z
  simp [toValue_of_real]

theorem decimal_intEmbedding : IntEmbedding (fun z : ℤ => (z : Exact.Decimal)) := by
  intro z
  simp [toValue_of_real, Exact.Decimal.toReal]

theorem dyadic_intEmbedding : IntEmbedding (fun z : ℤ => (z : Dyadic)) := by
  intro z
  simp [toValue_of_real]

end Silmaril.Numeric.Approx
