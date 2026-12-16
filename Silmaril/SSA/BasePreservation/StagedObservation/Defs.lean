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

namespace Retain
variable (N) (k : ℕ)

/-- Two distinct numbered cells. The observation returns the address of
the first one. It says nothing about the address of the second. -/
def footprint (Γ : Ctx sig) : Assn (model N) (Addr :: Addr :: Addr :: Γ) where
  sat δ := {w | δ.2 = δ.1.1.2 ∧ ∃ y : N, SepAlg.Join (Heap.single (𝔸 := N) δ.2 (.num k)) (Heap.single y (.num k)) w}
  smul_mem := by
    rintro π ⟨⟨⟨γ, x⟩, z⟩, a⟩ w ⟨h, y, j⟩
    refine ⟨congrArg π h, π y, ?_⟩
    simpa only [Heap.smul_single] using! NomSepAlg.join_smul π j

/-- Free the observed cell. Return unit with the other cell still allocated. -/
noncomputable def program (Γ : Ctx sig) : RTm (model N) Γ (.arr .unit) .reg :=
  .op .alloc (numT k) (.op .alloc (numT k) (.observe Addr (footprint N k Γ)
    (.op .free (.var .z) (.app .stoup .unit))))

/-- Same postcondition as allocating just one numbered cell. -/
noncomputable def code : Parameters.Code N [] :=
  { IsolatedCell.allocateOnly N k with c := program N k [] }

end Retain

end SSA.BasePreservation.StagedObservation
