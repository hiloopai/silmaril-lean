module

public import Silmaril.Computability.Complexity.Rational.Defs
import Silmaril.Proofs.Computability.Complexity.Rational

/-! # Rational and real views of Nat classes: membership and monotonicity -/

@[expose] public section

namespace Silmaril.Computability.Complexity.ClassSet

open Silmaril.Proofs.Computability.Complexity

/-! ## Preimage transport -/

@[simp] theorem mem_pull {α : Type*} {decode : Nat → α} {K : Class} {S : Set α} :
    S ∈ pull decode K ↔ decode ⁻¹' S ∈ K := Iff.rfl

theorem pull_mono {α : Type*} {decode : Nat → α} {K K' : Class} (sub : K ⊆ K') :
    pull decode K ⊆ pull decode K' := fun _ member => sub member

/-- Encoding change: if `t` translates `d₁`-codes into `d₂`-codes and `K` is
closed under preimage along `t`, every `d₂`-transported set is `d₁`-transported. -/
theorem pull_subset_of_translate {α : Type*} {K : Class} {d₁ d₂ : Nat → α} {t : Nat → Nat}
    (translate : ∀ m, d₂ (t m) = d₁ m) (closed : PreimageClosed K t) :
    pull d₂ K ⊆ pull d₁ K :=
  Rational.pull_subset_of_translate translate closed

/-- Translations both ways give the same transported class. -/
theorem pull_eq_of_translate {α : Type*} {K : Class} {d₁ d₂ : Nat → α} {t u : Nat → Nat}
    (forward : ∀ m, d₂ (t m) = d₁ m) (closedForward : PreimageClosed K t)
    (backward : ∀ m, d₁ (u m) = d₂ m) (closedBackward : PreimageClosed K u) :
    pull d₁ K = pull d₂ K :=
  (pull_subset_of_translate backward closedBackward).antisymm
    (pull_subset_of_translate forward closedForward)

/-! ## The inclusion `Nat → ℚ` -/

@[simp] theorem natCast_mem_natToRat {L : NatSet} {n : Nat} : (n : ℚ) ∈ natToRat L ↔ n ∈ L :=
  Nat.cast_injective.mem_set_image

/-- A Nat language in `K` gives a rational set in the transported class, when
`K` is closed under the decoder's range-and-retraction construction. -/
theorem natToRat_mem_pull {K : Class} {decode : Nat → ℚ} (e : NatEmbedding decode)
    (closed : RetractClosed K e.range e.retract) {L : NatSet} (member : L ∈ K) :
    natToRat L ∈ pull decode K :=
  Rational.natToRat_mem_pull e closed member

/-- Conversely, closure under preimage along the section recovers the Nat language. -/
theorem mem_of_natToRat_mem_pull {K : Class} {decode : Nat → ℚ} (e : NatEmbedding decode)
    (closed : PreimageClosed K e.code) {L : NatSet} (member : natToRat L ∈ pull decode K) :
    L ∈ K :=
  Rational.mem_of_natToRat_mem_pull e closed member

theorem natToRat_mem_pull_iff {K : Class} {decode : Nat → ℚ} (e : NatEmbedding decode)
    (retractClosed : RetractClosed K e.range e.retract) (codeClosed : PreimageClosed K e.code)
    {L : NatSet} : natToRat L ∈ pull decode K ↔ L ∈ K :=
  ⟨mem_of_natToRat_mem_pull e codeClosed, natToRat_mem_pull e retractClosed⟩

/-! ## Lower cuts -/

@[simp] theorem mem_lowerCut {x : ℝ} {q : ℚ} : q ∈ lowerCut x ↔ (q : ℝ) < x := Iff.rfl

theorem lowerCut_strictMono : StrictMono lowerCut := Rational.lowerCut_strictMono

theorem lowerCut_mono : Monotone lowerCut := lowerCut_strictMono.monotone

/-- Distinct reals have distinct cuts, by density of `ℚ` in `ℝ`. -/
theorem lowerCut_injective : Function.Injective lowerCut := lowerCut_strictMono.injective

@[simp] theorem lowerCut_subset_iff {x y : ℝ} : lowerCut x ⊆ lowerCut y ↔ x ≤ y :=
  Rational.lowerCut_subset_iff

/-- The cut of a rational is decided by rational comparison. -/
@[simp] theorem lowerCut_ratCast (r : ℚ) : lowerCut r = {q | q < r} := by
  ext q; simp

@[simp] theorem mem_natCut {decode : Nat → ℚ} {x : ℝ} {m : Nat} :
    m ∈ natCut decode x ↔ (decode m : ℝ) < x := Iff.rfl

theorem natCut_mono (decode : Nat → ℚ) : Monotone (natCut decode) :=
  fun _ _ le => Set.preimage_mono (lowerCut_mono le)

theorem natCut_ratCast (decode : Nat → ℚ) (r : ℚ) : natCut decode r = {m | decode m < r} := by
  ext m; simp

/-- For a surjective decoder, distinct reals have distinct coded cuts. -/
theorem natCut_injective {decode : Nat → ℚ} (surjective : Function.Surjective decode) :
    Function.Injective (natCut decode) :=
  fun _ _ eq => lowerCut_injective ((Set.preimage_injective.2 surjective) eq)

theorem realIn_iff_mem_pull {decode : Nat → ℚ} {K : Class} {x : ℝ} :
    RealIn decode K x ↔ lowerCut x ∈ pull decode K := Iff.rfl

@[simp] theorem mem_realClass {decode : Nat → ℚ} {K : Class} {x : ℝ} :
    x ∈ realClass decode K ↔ RealIn decode K x := Iff.rfl

theorem RealIn.mono {decode : Nat → ℚ} {K K' : Class} {x : ℝ} (sub : K ⊆ K')
    (h : RealIn decode K x) : RealIn decode K' x := sub h

theorem realClass_mono (decode : Nat → ℚ) {K K' : Class} (sub : K ⊆ K') :
    realClass decode K ⊆ realClass decode K' := fun _ => RealIn.mono sub

/-- Encoding change for reals, under a translation of codes. -/
theorem RealIn.of_translate {K : Class} {d₁ d₂ : Nat → ℚ} {t : Nat → Nat}
    (translate : ∀ m, d₂ (t m) = d₁ m) (closed : PreimageClosed K t) {x : ℝ}
    (h : RealIn d₂ K x) : RealIn d₁ K x :=
  pull_subset_of_translate translate closed h

/-! ## The explicit presentation `decodeRat` -/

@[simp] theorem decodeInt_encodeInt (z : ℤ) : decodeInt (encodeInt z) = z :=
  Rational.decodeInt_encodeInt z

@[simp] theorem decodeRat_encodeRat (q : ℚ) : decodeRat (encodeRat q) = q :=
  Rational.decodeRat_encodeRat q

theorem decodeRat_surjective : Function.Surjective decodeRat :=
  fun q => ⟨encodeRat q, decodeRat_encodeRat q⟩

@[simp] theorem decodeRat_natCode (n : Nat) : decodeRat (natCode n) = n :=
  Rational.decodeRat_natCode n

theorem mem_natRange {m : Nat} : m ∈ natRange ↔ ∃ n : Nat, decodeRat m = n :=
  Rational.mem_natRange m

theorem decodeRat_of_mem_natRange {m : Nat} (h : m ∈ natRange) : decodeRat m = natRetract m :=
  Rational.decodeRat_of_mem_natRange m h

/-- How `decodeRat` presents the natural numbers. -/
def natEmbedding : NatEmbedding decodeRat where
  code := natCode
  decode_code := decodeRat_natCode
  range := natRange
  mem_range _ := mem_natRange
  retract := natRetract
  decode_of_mem_range _ := decodeRat_of_mem_natRange

/-- The `decodeRat` cut determines the real. -/
theorem natCut_decodeRat_injective : Function.Injective (natCut decodeRat) :=
  natCut_injective decodeRat_surjective

end Silmaril.Computability.Complexity.ClassSet
