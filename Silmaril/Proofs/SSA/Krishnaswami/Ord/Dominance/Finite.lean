module

public import Silmaril.SSA.Krishnaswami.Ord.Syntax.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Dominance.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

variable {S : Sig}

theorem Lab.proof_finite : (N : Ctx S) → Finite (Lab N)
  | [] => Finite.of_injective (β := Unit) (fun _ => ()) fun a => nomatch a.2
  | A :: N =>
      haveI := Lab.proof_finite N
      Finite.of_surjective (α := Option (Lab N))
        (fun o => match o with
          | none => ⟨A, .z⟩
          | some b => ⟨b.1, .s b.2⟩)
        (by
          rintro ⟨B, x⟩
          cases x with
          | z => exact ⟨none, rfl⟩
          | s x => exact ⟨some ⟨B, x⟩, rfl⟩)

end SSA.Ord
