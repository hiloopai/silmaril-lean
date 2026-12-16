module

public import Silmaril.SSA.BasePreservation.AllocationKeys.Thms

/-! # Separating a heap observation from the work after it

New base S2 proofs for Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.BasePreservation.StagedObservation
open Ref SSA.Std Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty}

/-- The observation returns its witness before calling the given body. -/
def bind (Q : Assn (model N) (A :: Γ)) (r : RTm (model N) (A :: Γ) l .reg) : RTm (model N) Γ l .reg :=
  .slet (.lam r) (.observe A Q (.app .stoup (.var .z)))

/-- Stop if reaching an allocation whose continuation may need freshness. -/
def stop (crossAlloc : Bool) : SEOp → Bool
  | .alloc => !crossAlloc
  | _ => false

/-- Stage observations along sequential region paths. Leave existing labels
and parallel nodes alone. With `crossAlloc = false` also stop at allocation. -/
noncomputable def stage (crossAlloc : Bool) : {Γ : Ctx sig} → {l : sig.LTy} →
    {i : sig.CTy} → RTm (model N) Γ l i → RTm (model N) Γ l i
  | _, _, .lab _, t => t
  | _, _, .reg, .app t v => .app t v
  | _, _, .reg, .abort v => .abort v
  | _, _, .reg, .par r s t => .par r s t
  | _, _, .reg, .observe _ Q r => bind Q (stage crossAlloc r)
  | _, _, .reg, .slet t r => .slet t (stage crossAlloc r)
  | _, _, .reg, .let_ v r => .let_ v (stage crossAlloc r)
  | _, _, .reg, .letpair v r => .letpair v (stage crossAlloc r)
  | _, _, .reg, .case v r s => .case v (stage crossAlloc r) (stage crossAlloc s)
  | _, _, .reg, .op f v r => if stop crossAlloc f then .op f v r else .op f v (stage crossAlloc r)
  | _, _, .reg, .new r => .new (stage crossAlloc r)
  | _, _, .reg, .inhale B P r => .inhale B P (stage crossAlloc r)
  | _, _, .reg, .exhale B P r => .exhale B P (stage crossAlloc r)

end SSA.BasePreservation.StagedObservation
