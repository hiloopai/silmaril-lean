module

public import Silmaril.Logic.Hoare.Function.Boundary
import Silmaril.Proofs.Logic.Hoare.Function.Lowering

/-! # Preservation and reflection of interpreted call contracts -/

public section

namespace Silmaril.Logic.Hoare.Function.Boundary

open Typed
open Fragment.Algebra (out)

variable {F P : Program} [Fragment.Algebra P] {K : Sort _} {abi : K}
  {A : Algebra F P abi} {M : Fragment.Interpretation P} (B : Boundary A M)
  {i : F.Input} {o : F.Output} (p : Set (B.Args i)) (f : F.Code i o) (q : B.Args i → B.Exit o → Prop)

/-- On encodable inputs one guarded contract for the whole fragment
is equivalent to all per-call obligations. No disjointness is needed. -/
theorem partial_lower_iff :
    PartialCorrectness B.logic p f q ↔ (∀ g ∈ p, (B.repr i o).encodable g) ∧
      PartialCorrectness M.logic (B.lowerPre p) (realize A f) (B.lowerPost p q) :=
  Proofs.Logic.Hoare.Function.partial_lower_iff B p f q

/-- Must-progress ranges over *all* entries of each admitted caller. -/
theorem must_lower_iff :
    B.logic.must p f ↔ (∀ g ∈ p, (B.repr i o).encodable g) ∧
      M.logic.must (B.lowerPre p) (realize A f) :=
  Proofs.Logic.Hoare.Function.must_lower_iff B p f

/-- A totally correct call produces an observable exit even if the
caller has several concrete encodings. It need not be a normal return. -/
theorem total_has_exit (h : TotalCorrectness B.logic p f q) {g : B.Args i} (hg : g ∈ p) :
    ∃ b, (B.repr i o).liftPost (Representation.exits (M.eval (realize A f))) g b ∧ q g b :=
  Proofs.Logic.Hoare.Function.total_has_exit B p f q h hg

theorem total_lower_iff :
    TotalCorrectness B.logic p f q ↔ (∀ g ∈ p, (B.repr i o).encodable g) ∧
      TotalCorrectness M.logic (B.lowerPre p) (realize A f) (B.lowerPost p q) := by
  unfold TotalCorrectness
  rw [B.partial_lower_iff p f q, B.must_lower_iff p f]
  exact ⟨fun ⟨⟨h, a⟩, _, t⟩ => ⟨h, a, t⟩, fun ⟨h, a, t⟩ => ⟨⟨h, a⟩, h, t⟩⟩

/-- The lifted relation alone could drop malformed returns or hide a
trap. These side conditions recover exactly the liberal judgment. -/
theorem partial_lift_iff :
    let R := B.repr i o
    let seen := Representation.exits (M.eval (realize A f))
    PartialCorrectness B.logic p f q ↔ (∀ g ∈ p, R.encodable g) ∧
      PartialCorrectness M.logic (B.lowerPre p) (realize A f) (fun _ => Set.univ) ∧
      R.Covers (· ∈ p) seen ∧ ∀ g ∈ p, R.liftPost seen g ≤ q g :=
  (B.partial_lower_iff p f q).trans
    (and_congr_right' ((B.repr i o).all_lift_iff (M.eval (realize A f)) (· ∈ p) q False True))

/-- For total validity the concrete fragment must also progress on
*every* path. -/
theorem total_lift_iff :
    let R := B.repr i o
    let seen := Representation.exits (M.eval (realize A f))
    TotalCorrectness B.logic p f q ↔ (∀ g ∈ p, R.encodable g) ∧
      TotalCorrectness M.logic (B.lowerPre p) (realize A f) (fun _ => Set.univ) ∧
      R.Covers (· ∈ p) seen ∧ ∀ g ∈ p, R.liftPost seen g ≤ q g := by
  dsimp only
  rw [B.total_lower_iff, M.total_iff, M.total_iff]
  exact and_congr_right' ((B.repr i o).all_lift_iff (M.eval (realize A f)) (· ∈ p) q False False)

variable {f} {u : Set (M.Entry (A.src i))} {r : M.Post (A.src i) (out (A.resume o))}

theorem lower_lift_pre_le : B.lowerPre (B.liftPre u) ⊆ u :=
  fun x ⟨_, e, _, all⟩ => all x e

theorem le_lower_lift_post (cover : (B.repr i o).Covers (· ∈ p) (fun x z => z ∈ r x)) :
    r ≤ B.lowerPost p (B.liftPost r) :=
  ((B.repr i o).post_iff (· ∈ p) _ _).mpr ⟨cover, fun _ _ => le_rfl⟩

/-- Reuse an existing fragment proof when its postcondition ensures
decodability. For the weaker condition on reachable exits alone, use
`partial_lift_iff`. -/
theorem partial_of_fragment (h : PartialCorrectness M.logic u (realize A f) r)
    (cover : (B.repr i o).Covers (· ∈ B.liftPre u) (fun x z => z ∈ r x)) :
    PartialCorrectness B.logic (B.liftPre u) f (B.liftPost r) :=
  (B.partial_lower_iff _ _ _).mpr
    ⟨fun _ hg => hg.1, h.conseq B.lower_lift_pre_le (B.le_lower_lift_post _ cover)⟩

theorem total_of_fragment (h : TotalCorrectness M.logic u (realize A f) r)
    (cover : (B.repr i o).Covers (· ∈ B.liftPre u) (fun x z => z ∈ r x)) :
    TotalCorrectness B.logic (B.liftPre u) f (B.liftPost r) :=
  (B.total_lower_iff _ _ _).mpr
    ⟨fun _ hg => hg.1, h.conseq B.lower_lift_pre_le (B.le_lower_lift_post _ cover)⟩

end Silmaril.Logic.Hoare.Function.Boundary
