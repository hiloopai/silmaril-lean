module

public import Silmaril.SSA.CoherentUnion.Example.Defs
import Silmaril.Proofs.SSA.EqualCeiling.Control

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril extension to a common ceiling. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.EqualCeiling

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open CoherentUnion.Example (T K cycle)
open scoped Pointwise ProdAlg

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

variable {m : WithTop ℕ} {O : Finset ℕ} {ℓ : ℕ} {D : Finset ℕ} {Post : PostL T K}
  {q : LPart ℕ (Heap ℕ) T.Fml} {f : Part ℕ (Heap ℕ) T.Fml} {cl : LCell T.Fml}

/-- An unheld share protecting emp suffices, even with a frame, if the
lock is below both the ceiling and all recorded levels. -/
theorem framed_bound (key : ℓ ∈ D) (token : q.2 = Obs.obs m O) (mem : q ∈ Post ())
    (j : Join (cell (Heap ℕ) ℓ cl) f q.1) (free : cl.held = false)
    (empty : T.sem cl.fml = {emp}) (low : Below (T.lvl cl.fml) m O) :
    Bounds Post D (cycle ℓ) (cycle ℓ) q :=
  Proofs.framed_bound key token mem j free empty low

/-- Arbitrarily many holdings share one bound when each admits the
cycle by the level test and can return unchanged. -/
theorem uniform_cycle (s : Finset ℕ) {P : Set (LPart ℕ (Heap ℕ) T.Fml)}
    (mem : P ⊆ Post ())
    (parts : ∀ q ∈ P, ∃ m O cl f, q.2 = Obs.obs m O ∧ Join (cell (Heap ℕ) ℓ cl) f q.1 ∧
      cl.held = false ∧ T.sem cl.fml = {emp} ∧ Below (T.lvl cl.fml) m O) :
    Uniform Post s (cycle ℓ) P :=
  Proofs.uniform_cycle s mem parts

end SSA.Pool.EqualCeiling
