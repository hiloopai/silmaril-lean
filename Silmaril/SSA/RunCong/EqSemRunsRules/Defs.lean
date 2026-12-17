module

public import Silmaril.SSA.RunCong.Interface.EqSemRuns.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyRuns.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSemRunsRules.lean
   Revision dd6c851bb38845ae472ca052188a7c475d60ca92.
   See docs/ssa/ssa-v2/comparisons/eqsem-runs-rules.md. -/

@[expose] public section
namespace SSA.Designated.Ref
open _root_.SSA.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩}

/-- The tree `c` is valid on runs at the part `q` of the calculus, knowing `D`, for the postcondition
of `L`: `SafeAt` (`SC/Conc/Valid.lean`) with `Pool.ValidRuns` for `Machine.SafeD`. -/
def _root_.SSA.SC.ValidAtRuns {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ)
    (D : Finset 𝔸) (c : T.Tr (I.lab l)) (q : LPart 𝔸 W T.Fml) : Prop :=
  Pool.ValidRuns I.Mt T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D c q.1

variable {Γ : Ctx S} {ξ : Comp Γ}

/-- `c` and `c'` are equal at the part `q` of the calculus, knowing `D`, for the postcondition of
`L` with the names of the part known at the exit, and for the empty postcondition of `stop`. -/
def _root_.SSA.SC.RelAtRuns (E : EqSemRuns T) {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ)
    (D : Finset 𝔸)
    (c c' : T.Tr (I.lab l)) (q : LPart 𝔸 W T.Fml) : Prop :=
  E.Rel (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) D c c' q.1

open _root_.SSA.SC (RelAtRuns)

/-- `Γ | k : L ⊨ r = r' : P`: the denotations are equal at each part of `P`.  The names known have
those of the environment and of the part. -/
def _root_.SSA.SC.CEqRegRuns (E : EqSemRuns T) {l : S.LTy} (L : LTyR T.parts Γ l) (r r' : CTm T Γ ξ l .reg)
    (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    RelAtRuns E L γ D (r.den γ) (r'.den γ) q

/-- `Γ | k : L ⊨ t = t' : M`: at each exit of `M` the denotations are equal at each part of the
assertion of the exit. -/
def _root_.SSA.SC.CEqLabRuns (E : EqSemRuns T) {l k : S.LTy} (L : LTyR T.parts Γ l)
    (t t' : CTm T Γ ξ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → RelAtRuns E L γ D (t.den γ e) (t'.den γ e) q

end SSA.Designated.Ref

namespace SSA.Designated.SC
export _root_.SSA.SC (ValidAtRuns RelAtRuns CEqRegRuns CEqLabRuns)
end SSA.Designated.SC
