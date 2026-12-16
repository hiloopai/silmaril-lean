module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.RA.Atomic.StageEff.Thms
public import Silmaril.SSA.KrishnaswamiRunTriples.RA.Atomic.StageSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageExample.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV
open _root_.SSA.RAV.Atomic.Counting

open _root_.SSA.Std (SEOpD16 SPOp SBase)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

noncomputable section

variable {Ax : Ref.CAx (iThr 𝔸)}

/-- The rule is not `ro-inv` and not `eq-effect`. -/
local macro "ok" : term => `((⟨by decide, by decide, by decide⟩ : CRuleD16.NoRoInv _))

/-- The numeral `n`. -/
def numA {Γ : Ctx sig} (n : ℕ) : Tm sig .pure Γ (.base .val) := .pop (SPOp.num n) .unit

/-- A numeral has no variable. -/
theorem numA_ren {Γ Δ : Ctx sig} (n : ℕ) (ρ : Ren Γ Δ) : (numA n).ren ρ = numA n := rfl

/-- The value of a numeral. -/
theorem val_numA {Fam : Type} [Nominal 𝔸 Fam] {Γ : Ctx sig} (n : ℕ) (γ : (interp 𝔸 Fam).env Γ) :
    (interp 𝔸 Fam).val (numA n) γ = Val.num n := by
  simp only [numA, Interpretation.val]
  rfl

/-- The value of a numeral over the computational variables. -/
theorem val_numA_lg {Fam : Type} [Nominal 𝔸 Fam] {Γ : Ctx sig} {c : Comp Γ} (n : ℕ)
    (γ : (interp 𝔸 Fam).env Γ) : (interp 𝔸 Fam).val ((numA n).lg (c := c)) γ = Val.num n :=
  val_numA n γ

/-- The argument of the `cas`, over `c, l`: `(l, (0, 1))`. -/
def casArg : Tm sig .pure [Ty.base SBase.loc, Ty.base SBase.loc]
    (.prod (.base SBase.loc) (.prod (.base SBase.val) (.base SBase.val))) :=
  .pair (.var .z) (.pair (numA 0) (numA 1))

/-- The value of the argument of the `cas`: the location `l`, `0` and `1`. -/
theorem val_casArg_lg {Fam : Type} [Nominal 𝔸 Fam]
    (γ : (interp 𝔸 Fam).env [Ty.base SBase.loc, Ty.base SBase.loc]) :
    (interp 𝔸 Fam).val (casArg.lg (c := Comp.nil.c.c)) γ = (γ.2, Val.num 0, Val.num 1) := by
  show (interp 𝔸 Fam).val casArg γ = _
  simp only [casArg, Interpretation.val, Interpretation.var, val_numA]

/-- The location of the `cas` is `l`. -/
theorem casArg_loc {Fam : Type} [Nominal 𝔸 Fam]
    (γ : (interp 𝔸 Fam).env [Ty.base SBase.loc, Ty.base SBase.loc]) :
    ((interp 𝔸 Fam).val (casArg.lg (c := Comp.nil.c.c)) γ).1 = γ.2 :=
  congrArg Prod.fst (val_casArg_lg γ)

/-- The value compared is `0`. -/
theorem casArg_old {Fam : Type} [Nominal 𝔸 Fam]
    (γ : (interp 𝔸 Fam).env [Ty.base SBase.loc, Ty.base SBase.loc]) :
    ((interp 𝔸 Fam).val (casArg.lg (c := Comp.nil.c.c)) γ).2.1 = Val.num 0 :=
  congrArg (fun x => x.2.1) (val_casArg_lg γ)

/-- The new value is `1`. -/
theorem casArg_new {Fam : Type} [Nominal 𝔸 Fam]
    (γ : (interp 𝔸 Fam).env [Ty.base SBase.loc, Ty.base SBase.loc]) :
    ((interp 𝔸 Fam).val (casArg.lg (c := Comp.nil.c.c)) γ).2.2 = Val.num 1 :=
  congrArg (fun x => x.2.2) (val_casArg_lg γ)

/-- The value of the newest variable, computational. -/
theorem val_var_z_lg {Fam : Type} [Nominal 𝔸 Fam] {Γ : Ctx sig} {c : Comp Γ} {A : sig.Ty}
    (γ : (interp 𝔸 Fam).env (A :: Γ)) :
    (interp 𝔸 Fam).val ((Tm.var Var.z : Tm sig .pure (c.c (A := A)).ctx A).lg) γ = γ.2 := by
  show (interp 𝔸 Fam).val (.var .z) γ = _
  simp only [Interpretation.val, Interpretation.var]

/-- A set at a value, at an equal value. -/
theorem mem_at_of_eq {α β : Type} {a b : α} (e : a = b) {S : α → Set β} {x : β} (h : x ∈ S b) :
    x ∈ S a := e ▸ h

/-- `lock(c)(1)` is `emp`. -/
theorem emp_mem_lock_one (c : 𝔸) :
    (emp : Part 𝔸 (StW 𝔸 (Counting.IFam 𝔸)) (Counting.IFml 𝔸)) ∈ isemW (Counting.iapp (Counting.IFam.lock c) (Val.num 1)) := by
  rw [Counting.iapp_one]
  rfl

/-- The program: `let c = alloc(0); let l = alloc_at(0); let x = cas(l, 0, 1); exit x`. -/
def casOnce : CTm (iThr 𝔸) [] .nil (.arr (.sum (.base SBase.val) .unit)) .reg :=
  .op (.inl SEOpD16.alloc) (numA 0)
    (.op (.inr Op.allocAt) (numA 0)
      (.op (.inr Op.cas) casArg
        (.app .stoup (.var .z))))

/-- The annotation of `alloc_at`: the family `lock c`, for the newest variable `c`. -/
def lockAnn : (allocAtSpec (iThr 𝔸) Counting.iapp Counting.iapp_smul).AnnIn [Ty.base SBase.loc] :=
  ⟨fun γ => Counting.IFam.lock γ.2, fun _ _ => rfl⟩

/-- The annotation of `cas`: the whole token of the family `lock c`, over `c, l`. -/
def casAnn : (casSpec (iThr 𝔸) Counting.iapp Counting.iapp_smul).AnnIn [Ty.base SBase.loc, Ty.base SBase.loc] :=
  ⟨fun γ => ⟨1, Counting.IFam.lock γ.1.2⟩, fun _ _ => rfl⟩

/-- The postcondition, over the result `x`: the obligation token `obs(⊤, ∅)`, any part, and
`x = ιr ()` (the success) or `x = ιl 1` (a failure, at the value seen). -/
def postC : CAssn (iThr 𝔸) [Ty.sum (.base SBase.val) .unit] :=
  ⟨fun γ => {q | q.2 = Obs.obs ⊤ ∅ ∧ (γ.2 = Sum.inr PUnit.unit ∨ γ.2 = Sum.inl (Val.num 1))},
    fun π γ q hq => ⟨hq.1, by
      rcases hq.2 with h | h
      · exact Or.inl (by rw [show (π • γ).2 = π • γ.2 from rfl, h]; rfl)
      · exact Or.inr (by rw [show (π • γ).2 = π • γ.2 from rfl, h]; rfl)⟩⟩

/-- The effect of the program: `alloc · alloc_at · cas · 1`.  Each action has `nb` only. -/
def effC : Fx := Fx.both Fx.nbOnly (Fx.both Fx.nbOnly (Fx.both Fx.nbOnly Fx.one))

end

end RAV.Atomic

end SSA.Designated
