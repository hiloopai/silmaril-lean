module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
import Silmaril.Proofs.SSA.LawsAudit.Examples.Thms

/-!
# Examples of concurrent typing

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
before §1 and in §1.5. The fork proof follows his `Std.prog1_der`. See
`NOTICES/KrishnaswamiSSA`. These proofs avoid equality-based effects.
-/

public section

namespace SSA.LawsAudit.Examples

open Ref Nom SepAlg SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Ax : CAx (thr 𝔸)} {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "D" => CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect
local notation "V" => Ty.base SBase.val

/-- The exit receives the unknown contents together with the same cell. -/
theorem read (μ : Mode) (l : Var Γ (.base .loc)) :
    D (.reg μ (.arr V (liftA T (pt (.var (.s l)) (.var .z))) Fx.one)
      (.op SEOp.read (.var l) (.app .stoup (.var .z))) (liftA T (ptAny (.var l))) Fx.one) :=
  Proofs.read μ l

/-- A level-zero child writes an arbitrary value into the transferred
cell. The parent's exit recovers the cell and the initial obligations. -/
theorem fork_write_join (μ : Mode) (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ V) :
    let P := (BodyIn.ptAny (𝔸 := 𝔸) l).fml 0
    let Q := (BodyIn.pt (𝔸 := 𝔸) l w).fml 0
    let o := Ref.obsA T Γ ⊤ ∅
    ∃ ε, D (.reg μ (.arr .unit (o.star (liftA T (pt l w))).wk Fx.one)
      (.fork P Q (.op SEOp.write (.pair l w) (.app .stoup .unit))
        (.join (.var .z) (.app .stoup .unit))) (o.star (liftA T (ptAny l))) ε) :=
  Proofs.fork_write_join μ l w

/-- Read-only and deterministic grades exclude reachable thread nodes.
The other arm of a known injection may contain *any* thread syntax,
even under total typing at the inhabited empty-part assertion. -/
theorem dead_arm (μ : Mode) (s : CTm T (.unit :: Γ) (.arr .unit) .reg) :
    D (.reg μ (.arr .unit .emp Fx.one)
      (.case (.inl .unit) (.app .stoup .unit) s) .emp Fx.one) :=
  Proofs.dead_arm μ s

end SSA.LawsAudit.Examples
