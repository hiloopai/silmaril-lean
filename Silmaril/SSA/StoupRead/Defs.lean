module

public import Silmaril.SSA.RefinedConcurrent.Thms

/-! # Standard reads and stoup substitution in Neel Krishnaswami's concurrent SSA

The specifications, effects and typing rules are unchanged. See [README](README.md).
-/

@[expose] public section

namespace Silmaril.SSA.StoupRead

open _root_.SSA Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig}

/-- Observe unit on a singleton containing zero, at any location.
This assertion is independent of all variables in its context. -/
def someZero : Assn (Std.model 𝔸) Γ where
  sat _ := {h | ∃ a, h = Heap.single a (.num 0)}
  smul_mem π _ _ hx := by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨π a, Heap.smul_single π a (.num 0)⟩

/-- Read the indicated location, observe unit, then jump with unit. -/
def readObserve (v : Tm Std.sig .pure Γ (.base .loc)) : CTm (Std.thr 𝔸) Γ (.arr .unit) .reg :=
  .op .read v (.observe .unit someZero (.app .stoup .unit))

/-- Actual label argument, with a dummy unit for regions. -/
abbrev Arg (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : Std.sig.CTy → Type
  | .reg => Unit
  | .lab k => (Std.model 𝔸).lab k

/-- A necessary syntactic condition on the heap domain. A read needs its
address and keeps the domain. Observation must work for every heap in
the selected fiber compatible with the residual frame. Other instructions
end the test. The subset allows external framing. -/
def Admits : {Γ : Ctx Std.sig} → {l : Std.sig.LTy} → {P : Std.sig.CTy} →
    CTm (Std.thr 𝔸) Γ l P → (Std.model 𝔸).env Γ → Arg 𝔸 P → Finset 𝔸 → Prop
  | _, _, _, .lam r, γ, x, D => Admits r (γ, x) () D
  | _, _, _, .app t v, γ, _, D => Admits t γ ((Std.model 𝔸).val v γ) D
  | _, _, _, .op .read v r, γ, _, D =>
      (show 𝔸 from (Std.model 𝔸).val v γ) ∈ D ∧ ∃ b, Admits r (γ,b) () D
  | _, _, _, .observe _ P r, γ, _, D =>
      ∃ x h F, h ∈ P.sat (γ,x) ∧ Disjoint h.dom F ∧ h.dom ∪ F ⊆ D ∧
        ∀ h' ∈ P.sat (γ,x), Disjoint h'.dom F → Admits r (γ,x) () (h'.dom ∪ F)
  | _, _, _, _, _, _, _ => True

variable {l k : Std.sig.LTy} {𝓔 : CEffAlg (Std.thr 𝔸)}

def RegBound (r : CTm (Std.thr 𝔸) Γ l .reg) (Q : CAssn (Std.thr 𝔸) Γ) :=
  ∀ γ w, w ∈ Q.sat γ → Admits r γ () w.1.1.dom

def LabBound (t : CTm (Std.thr 𝔸) Γ l (.lab k)) (M : LTyR (Std.thr 𝔸).parts Γ k) :=
  ∀ γ a w, w ∈ M.at γ a → Admits t γ a w.1.1.dom

/-- Apply the domain test to both sides of each equation. -/
def Bound : CJudg (Std.thr 𝔸) 𝓔 → Prop
  | .reg _ _ r Q _ => RegBound r Q
  | .lab _ _ t M => LabBound t M
  | .eqReg _ _ r s Q => RegBound r Q ∧ RegBound s Q
  | .eqLab _ _ t u M => LabBound t M ∧ LabBound u M

end Silmaril.SSA.StoupRead
