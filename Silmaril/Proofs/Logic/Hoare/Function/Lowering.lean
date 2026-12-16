module

public import Silmaril.Logic.Hoare.Function.Boundary

/-! # Proofs of function contract lowering -/

public section

namespace Silmaril.Proofs.Logic.Hoare.Function

open Silmaril.Logic.Hoare Silmaril.Logic.Hoare.Function
open Typed
open Fragment.Algebra (out)

variable {F P : Program} [Fragment.Algebra P] {K : Sort _} {abi : K}
  {A : Algebra F P abi} {M : Fragment.Interpretation P} (B : Boundary A M)
  {i : F.Input} {o : F.Output} (p : Set (B.Args i)) (f : F.Code i o) (q : B.Args i → B.Exit o → Prop)

theorem partial_lower_iff :
    PartialCorrectness B.logic p f q ↔ (∀ g ∈ p, (B.repr i o).encodable g) ∧
      PartialCorrectness M.logic (B.lowerPre p) (realize A f) (B.lowerPost p q) := by
  let R := B.repr i o
  let run := M.eval (realize A f)
  have lower := R.all_lower_iff run (· ∈ p) q False True
  constructor
  · intro h
    refine ⟨fun g hg => (h g hg).1, lower.mpr ?_⟩
    intro g hg x e
    exact (run x).all_mono _ _ (fun _ k => k.2) ((h g hg).2 x e)
  · rintro ⟨adm, h⟩ g hg
    refine ⟨adm g hg, fun x e => ?_⟩
    exact (run x).all_mono _ _ (fun _ k => ⟨e, k⟩) (lower.mp h g hg x e)

theorem must_lower_iff :
    B.logic.must p f ↔ (∀ g ∈ p, (B.repr i o).encodable g) ∧
      M.logic.must (B.lowerPre p) (realize A f) := by
  constructor
  · intro h
    exact ⟨fun g hg => (h g hg).1, fun x ⟨g, e, hg⟩ => (h g hg).2 x e⟩
  · exact fun ⟨adm, h⟩ g hg => ⟨adm g hg, fun x e => h x ⟨g, e, hg⟩⟩

theorem total_has_exit (h : TotalCorrectness B.logic p f q) {g : B.Args i} (hg : g ∈ p) :
    ∃ b, (B.repr i o).liftPost (Representation.exits (M.eval (realize A f))) g b ∧ q g b := by
  obtain ⟨⟨x, e⟩, tot⟩ := (Function.total_iff B.convention).mp h g hg
  obtain ⟨z, seen, _, ⟨b, dec⟩, all⟩ := M.total_has_exit tot e
  exact ⟨b, ⟨x, z, e, seen, dec⟩, all b dec⟩

end Silmaril.Proofs.Logic.Hoare.Function
