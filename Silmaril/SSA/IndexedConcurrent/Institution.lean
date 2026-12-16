module

public import Silmaril.SSA.IndexedConcurrent.Judgments
public import Silmaril.SSA.IndexedConcurrent.Links
public import Silmaril.SSA.IndexedConcurrent.Semantics
public import Silmaril.SSA.SeparationInstitution.Native.Refined
public import Silmaril.SSA.SeparationInstitution.Concurrent.Languages
public import Silmaril.SSA.SeparationInstitution.Concurrent.Equations

/-!
# Separation judgments on indexed code

The linked institutions interpret Neel Krishnaswami's four judgment forms
in each calculus. The refined equation tests whole-state agreement.
The concurrent equation uses the relation selected by its Boolean flag.
-/

@[expose] public section

namespace SSA.Indexed

open Ref Nom CategoryTheory Silmaril.SSA.SeparationInstitution
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {d : Dialect} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

/-- Regions take an environment. Labels also take an input exit. -/
def RControl.institutionIso (d : Dialect)
    (J : Native.Meaning (Concurrent.Input I Γ p) W (I.lab l) (RTm I Γ l p)) :
    Native.institution (Contracts.pull J (RControl.split d).equiv) ≅
      (Contracts.links (RControl.split d).equiv).functor ⋙ Native.institution J :=
  Contracts.expansionIso J (RControl.split d)

/-- Applies separately to partial safety, total safety and the effect reading. -/
def CControl.institutionIso (d : Dialect)
    (J : Native.Meaning (Concurrent.Input I Γ p) (Concurrent.Owned T) (I.lab l) (CTm T Γ l p)) :
    Native.institution (Contracts.pull J (CControl.split d).equiv) ≅
      (Contracts.links (CControl.split d).equiv).functor ⋙ Native.institution J :=
  Contracts.expansionIso J (CControl.split d)

/-- The source uses the support of the environment, enlarged by that of
the argument when the operands are labels. -/
def CControl.comparison (eq : EqSem T) (Γ : Ctx S) (l : S.LTy) :
    (p : S.CTy) → Native.Meaning (Concurrent.Input I Γ p) (Concurrent.Owned T) (I.lab l)
      (CTm T Γ l p × CTm T Γ l p)
  | .reg => Concurrent.comparison eq (fun γ => supp γ) (fun t γ => t.den γ)
  | .lab _ => Concurrent.comparison eq (fun g => supp g.1 ∪ supp g.2) (fun t g => t.den g.1 g.2)

/-- Both operands of a relational contract range over classes. -/
def CControl.equationIso (d : Dialect) (eq : EqSem T) (Γ : Ctx S) (l : S.LTy) (p : S.CTy) :=
  Contracts.comparisonIso (CControl.comparison eq Γ l p) (CControl.split d)

namespace RJudgment

variable {E : EffAlg I}

def Region (m : Mode) (L : LTyR I Γ l) (r : RControl d I Γ l .reg) (P : Assn I Γ) (ε : Fx) : Prop :=
  Native.Valid (Contracts.pull (Native.Refined.regions m ε L.fx) RControl.expand)
    (Native.contract P.sat r L.at)

def Label (m : Mode) (L : LTyR I Γ l) (t : RControl d I Γ l (.lab k)) (K : LTyR I Γ k) : Prop :=
  Native.Valid (Contracts.pull (Native.Refined.labels m K.fx L.fx) RControl.expand)
    (Native.contract (fun g => K.at g.1 g.2) t (fun g => L.at g.1))

/-- The two safety contracts drop entry effects for equations. Agreement
is an entailment in the same input-dependent assertion vocabulary. -/
def Holds : RJudgment d I E → Prop
  | .reg m L r P ε => Region m L r P (E.fx ε)
  | .lab m L t K => Label m L t K
  | .eqReg L r s P => Region .part L r P Fx.none ∧ Region .part L s P Fx.none ∧
    Native.Valid (Contracts.pull (Native.Refined.regions .part Fx.none L.fx) (RControl.expand (d := d)))
      (Native.Refined.agreeing P.sat r.den s.den)
  | .eqLab L t u K => Label .part L t (K.set Fx.none) ∧ Label .part L u (K.set Fx.none) ∧
    Native.Valid (Contracts.pull (Native.Refined.labels .part K.fx L.fx) (RControl.expand (d := d)))
      (Native.Refined.agreeing (fun g => K.at g.1 g.2) (fun g => t.den g.1 g.2) (fun g => u.den g.1 g.2))

theorem holds_expand (j : RJudgment d I E) : j.Holds ↔ Native.Refined.Holds j.expand := by
  cases j <;> simp only [Holds, Region, Label, expand, Native.Refined.Holds, Native.Refined.Region,
    Native.Refined.Label, Native.valid_iff] <;> rfl

theorem holds_iff (j : RJudgment d I E) : j.Holds ↔ j.expand.Valid :=
  j.holds_expand.trans (Native.Refined.holds_iff _)

theorem holds_quote (d : Dialect) (j : Judg I E) : (quote d j).Holds ↔ j.Valid := by
  rw [holds_iff, expand_quote]

end RJudgment

namespace CJudgment

variable {E : CEffAlg T}

def Region (read : Concurrent.Reading T l (I.env Γ)) (L : LTyR T.parts Γ l)
    (r : CControl d T Γ l .reg) (P : CAssn T Γ) : Prop :=
  Native.Valid (Contracts.pull (Concurrent.regions read) CControl.expand) (Native.contract P.sat r L.at)

def Label (read : Concurrent.Reading T l (I.env Γ × I.lab k)) (L : LTyR T.parts Γ l)
    (t : CControl d T Γ l (.lab k)) (K : LTyR T.parts Γ k) : Prop :=
  Native.Valid (Contracts.pull (Concurrent.labels read) CControl.expand)
    (Native.contract (fun g => K.at g.1 g.2) t (fun g => L.at g.1))

/-- Safety and effects. For an equation this checks partial safety of both sides. -/
def Valid (Es : EffSem I) : CJudgment d T E → Prop
  | .reg m L r P ε => Region (.safety m) L r P ∧ Region (.effects Es (fun _ => E.fx ε) L.fx) L r P
  | .lab m L t K => Label (.safety m) L t K ∧ Label (.effects Es (fun g => K.fx g.2) L.fx) L t K
  | .eqReg _ L r s P => Region (.safety .part) L r P ∧ Region (.safety .part) L s P
  | .eqLab _ L t u K => Label (.safety .part) L t K ∧ Label (.safety .part) L u K

/-- Equations use a single relational contract on the two raw operands.
Both safety and the names in the postcondition belong to the source relation. -/
def Sem (eqs : Bool → EqSem T) (Es : EffSem I) : CJudgment d T E → Prop
  | .eqReg b L r s P =>
    Native.Valid (Concurrent.comparison (eqs b) (fun γ => supp γ) (fun t γ => t.den γ))
      (Native.contract P.sat (r, s) L.at)
  | .eqLab (Γ := Γ) (k := k) b L t u K =>
    Native.Valid (Concurrent.comparison (eqs b) (fun g => supp g.1 ∪ supp g.2) (fun x g => x.den g.1 g.2))
      (Native.contract (fun g : I.env Γ × I.lab k => K.at g.1 g.2) (t, u) (fun g => L.at g.1))
  | j => j.Valid Es

theorem valid_expand (Es : EffSem I) (j : CJudgment d T E) : j.Valid Es ↔ Concurrent.Valid Es j.expand := by
  cases j <;> simp only [Valid, Region, Label, expand, Concurrent.Valid, Concurrent.Region, Concurrent.Label,
    Concurrent.RegionEffects, Concurrent.LabelEffects, Contracts.contract_pull]

theorem valid_iff (Es : EffSem I) (j : CJudgment d T E) : j.Valid Es ↔ j.expand.Valid Es :=
  (valid_expand Es j).trans (Concurrent.valid_iff ..)

theorem sem_expand (eqs : Bool → EqSem T) (Es : EffSem I) (j : CJudgment d T E) :
    j.Sem eqs Es ↔ Concurrent.Sem eqs Es j.expand := by
  cases j <;> simp only [Sem, valid_expand, expand, Concurrent.Sem, Concurrent.RegionEq, Concurrent.LabelEq,
    Native.contract_iff] <;> rfl

theorem sem_iff (eqs : Bool → EqSem T) (Es : EffSem I) (j : CJudgment d T E) :
    j.Sem eqs Es ↔ j.expand.Sem eqs Es :=
  (sem_expand eqs Es j).trans (Concurrent.sem_iff ..)

theorem sem_quote (d : Dialect) (eqs : Bool → EqSem T) (Es : EffSem I) (j : CJudg T E) :
    (quote d j).Sem eqs Es ↔ j.Sem eqs Es := by
  rw [sem_iff, expand_quote]

end CJudgment
end SSA.Indexed
