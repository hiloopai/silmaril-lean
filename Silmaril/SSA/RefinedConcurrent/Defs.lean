module

public import Silmaril.SSA.Krishnaswami.Conc.MetaThen.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Judg.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Thms
public import Silmaril.SSA.Krishnaswami.Std.Eff.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-!
# Refined concurrent SSA

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

@[expose] public section

namespace SSA.RefinedConcurrent

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Keep all of Krishnaswami's standard specifications except the postcondition
    of read. It now guarantees nothing about the value or the resource. -/
noncomputable def weakRead (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : Specs (Std.model 𝔸) :=
  { Std.specs 𝔸 with
    sp
      | .read => { Std.readSpec with post := fun _ _ _ => Set.univ, post_smul := fun _ _ _ _ _ _ => trivial }
      | f => (Std.specs 𝔸).sp f }

/-- Count consecutive reads, looking through jumps to abstractions.
    Other constructors end the count. -/
def reads : {Γ : Ctx Std.sig} → {l : Std.sig.LTy} → {P : Std.sig.CTy} →
    CTm (Std.thr 𝔸) Γ l P → Nat
  | _, _, _, .lam r => reads r
  | _, _, _, .app t _ => reads t
  | _, _, _, .op .read _ r => reads r + 1
  | _, _, _, _ => 0

variable {Γ : Ctx Std.sig}

/-- Read a cell and jump to the stoup with unit. -/
def readJump (v : Tm Std.sig .pure Γ (.base .loc)) : CTm (Std.thr 𝔸) Γ (.arr .unit) .reg :=
  .op Std.SEOp.read v (.app .stoup .unit)

/-- The owned heap cell containing zero. -/
noncomputable def owned (v : Tm Std.sig .pure Γ (.base .loc)) : CAssn (Std.thr 𝔸) Γ :=
  liftA (Std.thr 𝔸) (Std.pt v (Std.numT 0))

end

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

/-- Every exit in the old stoup already promises the additional resource fact. -/
def Promises (M : LTyR T.parts Γ k) (A : CAssn T Γ) : Prop :=
  ∀ γ a, M.at γ a ⊆ A.sat γ

/-- Derivations may use any pinned rule. At ro-inv the old exit domains
    must entail the invariant. The new separating frame is unrestricted. -/
inductive Checked (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) : CJudg T 𝓔 → Prop
  | step {c : CRule} {j : CJudg T 𝓔} {X : CJudg T 𝓔 → Prop} :
      c ≠ .roInv → CStep Sg 𝓔 Ax X c j → (∀ i, X i → Checked Sg 𝓔 Ax i) → Checked Sg 𝓔 Ax j
  | ro {Γ : Ctx S} {k : S.LTy} {M : LTyR T.parts Γ k} {r : CTm T Γ k .reg} {μ : Mode}
      {Q : CAssn T Γ} {ε : 𝓔.E Γ} (A F : CAssn T Γ) (δ : 𝓔.E Γ) :
      𝓔.pred .ro ε → Promises M A → Checked Sg 𝓔 Ax (.reg μ M r Q ε) →
      Checked Sg 𝓔 Ax (.reg μ (((M.and A).star F).seq (𝓔.fx δ)) r ((Q.and A).star F) (𝓔.seq ε δ))

end SSA.RefinedConcurrent
