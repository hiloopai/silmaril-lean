module

public import Silmaril.SSA.Refinement.Guarded.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
import Silmaril.SSA.Refinement.RunOrder.Thms

/-!
# Interpreted equations and Krishnaswami’s order on runs

R0 in `SC/Thread/PoolLeR` at `1df3cb17934d33043540b19d20eeca6dc938c1b3`.

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

namespace Proofs

variable {X : Type} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c d : T.Tr X}
  {p : Part 𝔸 W T.Fml}

/-- When both trees satisfy the post, the comparison is precisely R0.
Only the stop post must grow for the universal return triples. -/
theorem rel_iff (hSp : Monotone Sp) : Rel T Q Sp D c d p ↔
    I.Mt.SafeDRev T.sem Q Sp D c p ∧ I.Mt.SafeDRev T.sem Q Sp D d p ∧
    Pool.EquivR I.Mt T.sem Sp D c d p := by
  constructor
  · rintro ⟨hc, hd, h, h'⟩
    have a := (safeD_univ hc).validRuns (fun _ _ _ => subset_rfl) (fun _ _ h => hSp h)
    have b := (safeD_univ hd).validRuns (fun _ _ _ => subset_rfl) (fun _ _ h => hSp h)
    obtain ⟨ab, dead⟩ := (RunOrder.on_valid a b).mpr h
    obtain ⟨ba, dead'⟩ := (RunOrder.on_valid b a).mpr h'
    exact ⟨hc, hd, ⟨a, b, ab, dead⟩, ⟨b, a, ba, dead'⟩⟩
  · rintro ⟨hc, hd, h, h'⟩
    exact ⟨hc, hd, (RunOrder.on_valid h.valid h.valid').mp ⟨h.shows, h.stuck⟩,
      (RunOrder.on_valid h'.valid h'.valid').mp ⟨h'.shows, h'.stuck⟩⟩

end Proofs

end Ref.Guarded

end SSA.Interpreted
