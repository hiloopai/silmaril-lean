module

public import Silmaril.SSA.BaseStructure.Thms
public import Silmaril.SSA.StoupRead.Thms

/-!
# Unrestricted stoup substitution in the base calculus

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-theory.md` §1.6.
This base proof adapts Silmaril's concurrent `StoupRead` argument.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

@[expose] public section

namespace SSA.BaseStructure.Read

open Nom Ref SepAlg
open scoped Pointwise ProdAlg
open Silmaril.SSA.StoupRead (someZero Arg)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig}

/-- Read a location, then jump with unit. -/
def readJump (v : Tm Std.sig .pure Γ (.base .loc)) : RTm (Std.model 𝔸) Γ (.arr .unit) .reg :=
  .op Std.SEOp.read v (.app .stoup .unit)

/-- Read the indicated location, observe unit, then jump with unit. -/
def readObserve (v : Tm Std.sig .pure Γ (.base .loc)) : RTm (Std.model 𝔸) Γ (.arr .unit) .reg :=
  .op .read v (.observe .unit someZero (.app .stoup .unit))

/-- A necessary syntactic condition on the heap domain. A read needs its
address and keeps the domain. Observation must work for every heap in
the selected fiber compatible with the residual frame. Other instructions
end the test. The subset allows external framing. -/
def Admits : {Γ : Ctx Std.sig} → {l : Std.sig.LTy} → {P : Std.sig.CTy} →
    RTm (Std.model 𝔸) Γ l P → (Std.model 𝔸).env Γ → Arg 𝔸 P → Finset 𝔸 → Prop
  | _, _, _, .lam r, γ, x, D => Admits r (γ, x) () D
  | _, _, _, .app t v, γ, _, D => Admits t γ ((Std.model 𝔸).val v γ) D
  | _, _, _, .op .read v r, γ, _, D =>
      (show 𝔸 from (Std.model 𝔸).val v γ) ∈ D ∧ ∃ b, Admits r (γ, b) () D
  | _, _, _, .observe _ P r, γ, _, D =>
      ∃ x h F, h ∈ P.sat (γ, x) ∧ Disjoint h.dom F ∧ h.dom ∪ F ⊆ D ∧
        ∀ h' ∈ P.sat (γ, x), Disjoint h'.dom F → Admits r (γ, x) () (h'.dom ∪ F)
  | _, _, _, _, _, _, _ => True

variable {l k : Std.sig.LTy} {𝓔 : EffAlg (Std.model 𝔸)}

def RegBound (r : RTm (Std.model 𝔸) Γ l .reg) (Q : Assn (Std.model 𝔸) Γ) :=
  ∀ γ w, w ∈ Q.sat γ → Admits r γ () w.dom

def LabBound (t : RTm (Std.model 𝔸) Γ l (.lab k)) (M : LTyR (Std.model 𝔸) Γ k) :=
  ∀ γ a w, w ∈ M.at γ a → Admits t γ a w.dom

/-- Apply the domain test to both sides of each equation. -/
def Bound : Judg (Std.model 𝔸) 𝓔 → Prop
  | .reg _ _ r Q _ => RegBound r Q
  | .lab _ _ t M => LabBound t M
  | .eqReg _ r s Q => RegBound r Q ∧ RegBound s Q
  | .eqLab _ t u M => LabBound t M ∧ LabBound u M

/-- Two total premises whose substituted region is untypable at every effect. -/
def RegionFailure (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : Prop :=
  let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
  let Sg := Std.specs 𝔸
  let 𝓔 := HeapTypicality.effects 𝔸
  let L := LTyR.arr (I := Std.model 𝔸) .unit .top Fx.one
  let r := readObserve (𝔸 := 𝔸) v
  let t := RTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
  let Q := Std.pt (𝔸 := 𝔸) v (Std.numT 0)
  ∃ M ε, Der Sg 𝓔 (.reg .tot M r Q ε) ∧ On Sg 𝓔 NoReplace (.lab .tot L t M) ∧
    (∀ μ δ, ¬ Der Sg 𝓔 (.reg μ L (r.ssubst t) Q δ)) ∧
    (∀ s, ¬ Der Sg 𝓔 (.eqReg L (r.ssubst t) s Q))

/-- The same obstruction after abstraction, even if all exit predicates are dropped. -/
def LabelFailure (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : Prop :=
  let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
  let Sg := Std.specs 𝔸
  let 𝓔 := HeapTypicality.effects 𝔸
  let L := LTyR.arr (I := Std.model 𝔸) .unit .top Fx.one
  let r := readObserve (𝔸 := 𝔸) v
  let t := RTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
  let Q := Std.pt (𝔸 := 𝔸) v (Std.numT 0)
  let u := RTm.lam (A := .unit) r.wk
  ∃ M φ, Der Sg 𝓔 (.lab .tot M u (.arr .unit Q.wk φ)) ∧ On Sg 𝓔 NoReplace (.lab .tot L t M) ∧
    (∀ μ ψ, ¬ Der Sg 𝓔 (.lab μ L (u.ssubst t) (.arr .unit Q.wk ψ))) ∧
    (∀ s ψ, ¬ Der Sg 𝓔 (.eqLab L (u.ssubst t) s (.arr .unit Q.wk ψ)))

end SSA.BaseStructure.Read
