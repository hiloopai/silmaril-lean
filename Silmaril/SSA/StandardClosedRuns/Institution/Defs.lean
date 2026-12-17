module

public import Silmaril.SSA.RunCong.EqSemRunsRules.Defs
public import Silmaril.SSA.SeparationInstitution.Native.Thms

/-! A pair of Neel Krishnaswami's designated SSA terms as one separation-logic contract.
Use the caller's equality on runs, including its indexed exit post. -/

@[expose] public section

namespace SSA.StandardClosedRuns.Institution

open Nom Designated Designated.Ref Designated.SC Silmaril.SSA.SeparationInstitution
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] {S : Sig}
  {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- At each admitted input the equality sees the same two trees as the calculus.
The final lockset is existential and the names in the final part must be known. -/
def comparison {G C : Type} (E : EqSemRuns T) (known : G → Finset A)
    (eval : C → G → T.Tr (I.lab l)) : Native.Meaning G (LPart A W T.Fml) (I.lab l) (C × C) :=
  fun g pair pre post => ∀ a ∈ pre, ∀ D, known g ⊆ D → supp a.1 ⊆ D →
    E.Rel (Machine.namesPost {y | ∃ O, (y.2, a.2.set O) ∈ post y.1})
      (fun _ => ∅) D (eval pair.1 g) (eval pair.2 g) a.1

/-- Region inputs consist of an SSA environment. -/
def regions (E : EqSemRuns T) :
    Native.Meaning (I.env Γ) (LPart A W T.Fml) (I.lab l) (CTm T Γ ξ l .reg × CTm T Γ ξ l .reg) :=
  comparison E (fun γ => supp γ) (fun r γ => r.den γ)

/-- A label invocation also supplies an incoming value, which can carry names. -/
def labels (E : EqSemRuns T) :
    Native.Meaning (I.env Γ × I.lab k) (LPart A W T.Fml) (I.lab l)
      (CTm T Γ ξ l (.lab k) × CTm T Γ ξ l (.lab k)) :=
  comparison E (fun g => supp g.1 ∪ supp g.2) (fun t g => t.den g.1 g.2)

end SSA.StandardClosedRuns.Institution
