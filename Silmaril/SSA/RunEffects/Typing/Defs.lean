module

public import Silmaril.SSA.RunEffects.Bounds.Defs
public import Silmaril.SSA.KrishnaswamiErasure.Conc.RoRuns.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms

/-!
# Typing with run effects

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§6 and `notes/lab-assertions-fork.md` decision 71 at `82249052`.
For multiple exits this is Silmaril's single-result interpretation.
The additional exit check retains the effect of the destination label
at a lockset admitted by the partial post, as in decision 69.
-/

@[expose] public section

namespace SSA.RunEffects

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

/-- The lower predicate and the typed exit condition for a single entry. -/
def At (π : Pred) (L : LTyR T.parts Γ l) (γ : I.env Γ) (D : Finset A)
    (c : T.Tr (I.lab l)) (q : LPart A W T.Fml) : Prop :=
  Holds I.Mt T.sem (fun _ => ∅) D c q.1 π ∧
    Pool.ValidRuns I.Mt T.sem (fun _ => {z | z ∈ postD L γ q.2 ∧ (L.fx z.1).has π}) (fun _ => ∅) D c q.1

/-- Test all claimed predicates at every admitted part and name reservation. -/
def EffReg (L : LTyR T.parts Γ l) (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) (δ : Fx) : Prop :=
  ∀ π, δ.has π → ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
    At π L γ D (r.den γ) q

/-- The incoming label selects the claimed predicates. -/
def EffLab (L : LTyR T.parts Γ l) (t : CTm T Γ ξ l (.lab k)) (N : LTyR T.parts Γ k) : Prop :=
  ∀ π γ e, (N.fx e).has π → ∀ q ∈ N.at γ e, ∀ D : Finset A, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → At π L γ D (t.den γ e) q

/-- Partial mode uses validity on runs. Total mode keeps the SC total triple. -/
def safety (T : ThrModel I.toInterpretation 𝒩) : Mode → SSA.Designated.Ref.SafeRel T
  | .part => scRuns T
  | .tot => scTot T

def Reg (μ : Mode) (L : LTyR T.parts Γ l) (r : CTm T Γ ξ l .reg)
    (P : CAssn T Γ) (δ : Fx) : Prop :=
  (safety T μ).ValidReg L r P ∧ EffReg L r P δ

def Lab (μ : Mode) (L : LTyR T.parts Γ l) (t : CTm T Γ ξ l (.lab k))
    (N : LTyR T.parts Γ k) : Prop :=
  (safety T μ).ValidLab L t N ∧ EffLab L t N

/-- Interpret exactly the typing forms of the existing judgement syntax. -/
def Typed {𝓔 : CEffAlg T} : CJudg T 𝓔 → Prop
  | .reg μ L r P ε => Reg μ L r P (𝓔.fx ε)
  | .lab μ L t N => Lab μ L t N
  | .eqReg .. | .eqLab .. => False

/-- Unlike a bare observation implication, this includes the two run domains. -/
def RegLe (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
    Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1

def LabLe (t t' : CTm T Γ ξ l (.lab k)) (N : LTyR T.parts Γ k) : Prop :=
  ∀ γ e, ∀ q ∈ N.at γ e, ∀ D : Finset A, supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D →
    Pool.LeRet I.Mt T.sem D (t.den γ e) (t'.den γ e) q.1

end SSA.RunEffects
