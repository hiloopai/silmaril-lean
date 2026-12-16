module

public import Silmaril.SSA.ConcurrentAudit.Release.Defs

import Silmaril.Proofs.SSA.ConcurrentAudit.Release

/-! Total validity of a release on parts excluded by pool fit.
New tests of Neel Krishnaswami's concurrent §5.12. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit.Release

open Nom SepAlg Ref SSA.Std
open DeterministicRule (unitExit)
open scoped ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A]

/-- The free lock has an impossible invariant. -/
theorem unsat (γ : (model A).env Γ) : (thr A).sem ((conflict A).at γ) = ∅ :=
  Proofs.unsat A γ

/-- Nevertheless the two lock cells compose in the original algebra of parts. -/
theorem inhabited_input :
    ∃ (γ : (model A).env Γ) (q : LPart A (Heap A) (thr A).Fml),
      q ∈ (pre A).sat γ ∧ q.2 = Obs.none :=
  Proofs.inhabited_input A

/-- The release satisfies total region safety at these inputs. The destroy
clause quantifies over the empty invariant, so no return test is reached. -/
theorem valid : CValidRegT (unitExit (thr A) Γ) (term A) (pre A) :=
  Proofs.valid A

/-- No whole of a fitting pool contains one of these inputs. -/
theorem no_fit {γ : (model A).env Γ} {q : LPart A (Heap A) (thr A).Fml}
    (mem : q ∈ (pre A).sat γ) {S : ActSig} {X : Type} {σ : Pool.Cfg A S (Heap A) (thr A).Fml X}
    {g z : Part A (Heap A) (thr A).Fml} (fit : Pool.FitsAt (thr A).sem σ g z) :
    ¬ Sub q.1 z :=
  Proofs.no_fit A mem fit

/-- The rules still forbid this head at an input without an obligation. -/
theorem not_typed (ε : (eff A).E Γ) (μ : Mode) :
    ¬ CDer (specs A) (eff A) (ax A) (.reg μ (unitExit (thr A) Γ) (term A) (pre A) ε) :=
  Proofs.not_typed A ε μ

end SSA.ConcurrentAudit.Release
