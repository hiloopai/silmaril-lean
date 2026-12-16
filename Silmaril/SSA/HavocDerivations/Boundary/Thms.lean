module

public import Silmaril.SSA.HavocDerivations.Boundary.Defs
public import Silmaril.SSA.HavocDerivations.Allocation.Thms
public import Silmaril.SSA.OuterSoundness.Thms
import Silmaril.Proofs.SSA.HavocDerivations.Boundary

/-! # When an existential thread formula covers a heap predicate -/

public section

namespace SSA.HavocDerivations

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "I" => model 𝔸

local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ}
  {w : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) (.base .loc :: Γ) k .reg} {ε : Fx}

/-- Every heap key named by a standard formula belongs to the support
of the environment from which the formula was computed. -/
theorem keys_in_support (φ : FmlIn (thr 𝔸) Γ) {γ : (model 𝔸).env Γ}
    {p : Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml} (hp : p ∈ (thr 𝔸).sem (φ.at γ)) :
    p.1.dom ⊆ supp γ :=
  Proofs.keys_in_support φ hp

/-- Standard SSA environments in any fixed value context have uniformly
bounded support, even though the set of possible names is infinite. -/
theorem context_bound (Δ : Ctx sig) :
    ∃ n : ℕ, ∀ γ : (model 𝔸).env Δ, (supp (𝔸 := 𝔸) γ).card ≤ n :=
  Proofs.context_bound Δ

/-- Exact scope of the existential thread-formula argument. It
characterizes covers, without asserting independence of other rules. -/
theorem cover_iff (P : Assn I Γ) :
    (∃ (A : sig.Ty) (φ : FmlIn (thr 𝔸) (A :: Γ)) (U : Assn I (A :: Γ)),
      φ.assn = liftA T U ∧ P.Entails U.ex) ↔
    ∃ n : ℕ, ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ n :=
  Proofs.cover_iff P

/-- All split inputs are covered, with F unchanged. -/
theorem covers_input (γ : (model 𝔸).env Γ) (x : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) :
    x ∈ ((liftA T Q).star F).sat γ ↔ ∃ n, x ∈ ((liftA T (upToSize Q n)).star F).sat γ :=
  Proofs.covers_input γ x

/-- Equations derived on all the bounded inputs imply typed open pool
comparison on the entire input. This conclusion is semantic. -/
theorem pools_of_cover {s t : CTm T Γ k .reg}
    (h : ∀ n, D (.eqReg b L s t ((liftA T (upToSize Q n)).star F))) :
    CValidReg L s ((liftA T Q).star F) ∧ CValidReg L t ((liftA T Q).star F) ∧
      PoolEqAt s t ((liftA T Q).star F) :=
  Proofs.pools_of_cover h

/-- Both allocation placements have an increasing cover of derivations
in the original signature, even for an unbounded precise predicate. -/
theorem alloc_cover (p : Placement) (n : ℕ)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.alloc).postAt w .unit) F.wk) ε)) :
    D (.eqReg true L (p.region Q SEOp.alloc w r)
      (.op SEOp.alloc w (CTm.havoc Q.wk r)) ((liftA T (upToSize Q n)).star F)) :=
  Proofs.alloc_cover p n hd h

/-- The chain reached from the root determines a unique split. -/
theorem chains_determinate (γ : (model 𝔸).env [.base .loc]) :
    (((chains (𝔸 := 𝔸)).wk (A := .unit)).fam γ).Determinate :=
  Proofs.chains_determinate γ

/-- Every positive size occurs even at a single fixed root. -/
theorem chains_size (γ : (model 𝔸).env [.base .loc]) (n : ℕ) :
    ∃ u ∈ (chains (𝔸 := 𝔸)).sat γ, u.dom.card = n + 1 :=
  Proofs.chains_size γ n

/-- Precision alone does not give an existential thread-formula
cover. The obstruction is specific to this proof method. -/
theorem chains_no_cover :
    ¬ ∃ (A : sig.Ty) (φ : FmlIn (thr 𝔸) [A, .base .loc]) (U : Assn I [A, .base .loc]),
      φ.assn = liftA T U ∧ (chains (𝔸 := 𝔸)).Entails U.ex :=
  Proofs.chains_no_cover

end SSA.HavocDerivations
