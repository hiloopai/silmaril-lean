module

public import Silmaril.Logic.Milawa.Level11.Induct.Witness
public import Silmaril.Logic.Milawa.Level1.Thms

@[expose] public section

namespace Silmaril.Milawa.Level11.Induct.Proofs

open Level1
open FormulaAxioms (nilTerm truthTerm)

structure Checked (ctx : Context) (f : Formula) where
  appeal : Appeal
  valid : Level1.level.Accepts ctx appeal f

variable {ctx : Context} {a b c p : Formula}

abbrev WF (ctx : Context) (f : Formula) := f.wellFormed ctx.hasArity = true
abbrev TW (ctx : Context) (t : Term) := termAt ctx t = true

theorem Checked.wf (h : Checked ctx a) : WF ctx a :=
  derives_wellFormed (level_contract h.valid)

theorem Checked.tree (h : Checked ctx a) : h.appeal.checkTree ctx = true :=
  (accepts_iff.mp h.valid).1

theorem Checked.claim (h : Checked ctx a) : h.appeal.claim = a :=
  (accepts_iff.mp h.valid).2

theorem wf_syntax (h : WF ctx a) : a.syntaxOk = true :=
  formulaSyntax_of_arity h

theorem termSyntax (term : Term) {scope : String → Bool}
    (wf : term.wellFormed ctx.hasArity scope = true) :
    term.wellFormed (fun _ _ => true) scope = true :=
  termSyntax_of_arity wf

theorem wf_not (h : WF ctx a) : WF ctx (.pnot a) := h

theorem wf_or (ha : WF ctx a) (hb : WF ctx b) : WF ctx (.por a b) := by
  simp [WF, Formula.wellFormed, ha, hb]

def Checked.toShared (proof : Checked ctx a) : CheckedAppeal ctx a :=
  ⟨proof.appeal, proof.claim, proof.tree⟩

def Checked.ofShared (proof : CheckedAppeal ctx a) : Checked ctx a :=
  ⟨proof.appeal, accepts_iff.mpr ⟨proof.checked, proof.claim_eq⟩⟩

def schemaProof (h : WF ctx a) : Checked ctx (.por (.pnot a) a) :=
  Checked.ofShared (Proof.schema (⟨a, h⟩ : ArityFormula ctx))

def expandProof (ha : WF ctx a) (hb : Checked ctx b) : Checked ctx (.por a b) :=
  Checked.ofShared (Proof.expand (⟨a, ha⟩ : ArityFormula ctx) (b := ⟨b, hb.wf⟩) hb.toShared)

def cutProof (x : Checked ctx (.por a b)) (y : Checked ctx (.por (.pnot a) c)) :
    Checked ctx (.por b c) :=
  have hab := Bool.and_eq_true_iff.mp x.wf
  have hc := (Bool.and_eq_true_iff.mp y.wf).2
  Checked.ofShared (Proof.cut (a := ⟨a, hab.1⟩) (b := ⟨b, hab.2⟩) (c := ⟨c, hc⟩)
    x.toShared y.toShared)

def assocProof (x : Checked ctx (.por a (.por b c))) : Checked ctx (.por (.por a b) c) :=
  have habc := Bool.and_eq_true_iff.mp x.wf
  have hbc := Bool.and_eq_true_iff.mp habc.2
  Checked.ofShared (Proof.associate (a := ⟨a, habc.1⟩) (b := ⟨b, hbc.1⟩) (c := ⟨c, hbc.2⟩) x.toShared)

def contractProof (x : Checked ctx (.por a a)) : Checked ctx a :=
  Checked.ofShared (Proof.contract (a := ⟨a, (Bool.and_eq_true_iff.mp x.wf).1⟩) x.toShared)

def commuteProof (x : Checked ctx (.por a b)) : Checked ctx (.por b a) :=
  cutProof x (schemaProof (Bool.and_eq_true_iff.mp x.wf).1)

def rot (x : Checked ctx (.por a (.por b c))) : Checked ctx (.por c (.por a b)) :=
  commuteProof (assocProof x)

def unassoc (x : Checked ctx (.por (.por a b) c)) : Checked ctx (.por a (.por b c)) :=
  rot (rot (commuteProof x))

/-- Eliminate complementary literals under a common disjunct. -/
def underCut (x : Checked ctx (.por p a)) (y : Checked ctx (.por p (.por (.pnot a) b))) :
    Checked ctx (.por p b) :=
  have hb : WF ctx b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp y.wf).2).2
  let pos := rot (expandProof hb x)
  let neg := rot (rot y)
  commuteProof (contractProof (cutProof pos neg))

def resolve (x : Checked ctx (.por p a)) (y : Checked ctx (.por (.pnot a) b)) :
    Checked ctx (.por p b) :=
  cutProof (commuteProof x) y

def resolveNeg (x : Checked ctx (.por p (.pnot a))) (y : Checked ctx (.por a b)) :
    Checked ctx (.por p b) :=
  commuteProof (cutProof y (commuteProof x))

def modusPonensNot (x : Checked ctx (.pnot a)) (y : Checked ctx (.por a b)) :
    Checked ctx b :=
  have hb : WF ctx b := (Bool.and_eq_true_iff.mp y.wf).2
  contractProof (cutProof y (commuteProof (expandProof hb x)))

def insertDoubleNeg (x : Checked ctx (.por a b)) : Checked ctx (.por (.pnot (.pnot a)) b) :=
  let ha : WF ctx a := (Bool.and_eq_true_iff.mp x.wf).1
  commuteProof (cutProof x (commuteProof (schemaProof (wf_not ha))))

def addLeft (hb : WF ctx b) (x : Checked ctx (.por a c)) :
    Checked ctx (.por (.por a b) c) :=
  assocProof (rot (expandProof hb (commuteProof x)))

def addRight (ha : WF ctx a) (x : Checked ctx (.por b c)) :
    Checked ctx (.por (.por a b) c) :=
  assocProof (expandProof ha x)

def disjoinedContractProof (x : Checked ctx (.por p (.por a a))) : Checked ctx (.por p a) :=
  have hp : WF ctx p := (Bool.and_eq_true_iff.mp x.wf).1
  contractProof (assocProof (expandProof hp (rot x)))

def joinCases (x : Checked ctx (.por a b)) (y : Checked ctx (.por (.por p (.pnot a)) b)) :
    Checked ctx (.por p b) :=
  let combined := cutProof x (rot (rot (unassoc y)))
  disjoinedContractProof (rot combined)

/-- Convert two implications into an implication from a disjunction. -/
def joinImplications
    (x : Checked ctx (.por (.pnot a) c)) (y : Checked ctx (.por (.pnot b) c)) :
    Checked ctx (.por (.pnot (.por a b)) c) :=
  have ha : WF ctx a := (Bool.and_eq_true_iff.mp x.wf).1
  have hb : WF ctx b := (Bool.and_eq_true_iff.mp y.wf).1
  let left := rot (schemaProof (wf_or ha hb))
  let consumeB := cutProof left y
  let exposeA := rot (commuteProof consumeB)
  disjoinedContractProof (rot (commuteProof (cutProof exposeA x)))

def axiomProof (wf : WF ctx a) (mem : a ∈ ctx.axioms) : Checked ctx a :=
  ⟨.node .axiom a [] .none, accepts_iff.mpr ⟨by
    simp [Appeal.checkTree, Appeal.checkForest, step, wf_syntax wf, wf, mem], rfl⟩⟩

def theoremProof (wf : WF ctx a) (mem : a ∈ ctx.theorems) : Checked ctx a :=
  ⟨.node .theorem a [] .none, accepts_iff.mpr ⟨by
    simp [Appeal.checkTree, Appeal.checkForest, step, wf_syntax wf, wf, mem], rfl⟩⟩

def instanceProof (x : Checked ctx a) (sigma : Substitution)
    (valid : substitutionOk sigma = true) (wf : WF ctx (a.substitute sigma)) :
    Checked ctx (a.substitute sigma) :=
  ⟨.node .instantiation (a.substitute sigma) [x.appeal] (.substitution sigma),
    accepts_iff.mpr ⟨by
      simp [Appeal.checkTree, Appeal.checkForest, step, wf_syntax wf, wf, valid, x.claim, x.tree],
      rfl⟩⟩

@[local simp] theorem wf_equal {x y : Term} :
    WF ctx (.pequal x y) ↔ TW ctx x ∧ TW ctx y :=
  Bool.and_eq_true_iff

@[local simp] theorem wf_pnot : WF ctx (.pnot a) ↔ WF ctx a := Iff.rfl

@[local simp] theorem wf_por : WF ctx (.por a b) ↔ WF ctx a ∧ WF ctx b :=
  Bool.and_eq_true_iff

theorem wf_if (env : FormulaEnvironment ctx) {x y z : Term} :
    TW ctx (ifTerm x y z) ↔ TW ctx x ∧ TW ctx y ∧ TW ctx z := by
  change (ctx.hasArity "IF" 3 && (termAt ctx x && (termAt ctx y && (termAt ctx z && true)))) = true ↔ _
  simp only [env.ifArity, Bool.true_and, Bool.and_true, Bool.and_eq_true]

theorem wf_equalTerm (env : FormulaEnvironment ctx) {x y : Term} :
    TW ctx (equalTerm x y) ↔ TW ctx x ∧ TW ctx y := by
  change (ctx.hasArity "EQUAL" 2 && (termAt ctx x && (termAt ctx y && true))) = true ↔ _
  simp only [env.equalArity, Bool.true_and, Bool.and_true, Bool.and_eq_true]

theorem wf_nil : TW ctx nilTerm := rfl
theorem wf_truth : TW ctx truthTerm := rfl

theorem formulaTerm_wf (env : FormulaEnvironment ctx) (f : Formula) :
    TW ctx (formulaTerm f) ↔ WF ctx f := by
  induction f with
  | pequal _ _ => exact (wf_equalTerm env).trans wf_equal.symm
  | pnot a ih =>
      change TW ctx (ifTerm (formulaTerm a) nilTerm truthTerm) ↔ WF ctx a
      exact ⟨fun h => ih.mp ((wf_if env).mp h).1,
        fun h => (wf_if env).mpr ⟨ih.mpr h, wf_nil, wf_truth⟩⟩
  | por a b iha ihb =>
      change TW ctx (ifTerm (formulaTerm a) truthTerm (formulaTerm b)) ↔ _
      rw [wf_if env, iha, ihb, wf_por]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, wf_truth, h.2⟩⟩

open FormulaAxioms (reflexivity equality truthNotNil equalWhenSame equalWhenDiff
  ifWhenNil ifWhenNotNil)

def reflexivityProof (mem : reflexivity (.var "X") ∈ ctx.axioms) {x : Term} (hx : TW ctx x) :
    Checked ctx (reflexivity x) :=
  let base := axiomProof rfl mem
  instanceProof base [("X", x)] (by
    simp only [substitutionOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨by decide, termSyntax x hx⟩)
    (wf_equal.mpr ⟨hx, hx⟩)

def equalityProof
    (mem : equality (.var "X1") (.var "Y1") (.var "X2") (.var "Y2") ∈ ctx.axioms)
    {x₁ y₁ x₂ y₂ : Term}
    (hx₁ : TW ctx x₁) (hy₁ : TW ctx y₁) (hx₂ : TW ctx x₂) (hy₂ : TW ctx y₂) :
    Checked ctx (equality x₁ y₁ x₂ y₂) :=
  let base := axiomProof rfl mem
  instanceProof base [("X1", x₁), ("Y1", y₁), ("X2", x₂), ("Y2", y₂)] (by
    simp only [substitutionOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨by decide, termSyntax x₁ hx₁⟩, ⟨by decide, termSyntax y₁ hy₁⟩,
      ⟨by decide, termSyntax x₂ hx₂⟩, ⟨by decide, termSyntax y₂ hy₂⟩⟩)
    (wf_por.mpr ⟨wf_equal.mpr ⟨hx₁, hy₁⟩, wf_por.mpr ⟨wf_equal.mpr ⟨hx₂, hy₂⟩,
      wf_por.mpr ⟨wf_equal.mpr ⟨hx₁, hx₂⟩, wf_equal.mpr ⟨hy₁, hy₂⟩⟩⟩⟩)

def equalSameProof (env : FormulaEnvironment ctx) {x y : Term}
    (hx : TW ctx x) (hy : TW ctx y) : Checked ctx (equalWhenSame x y) :=
  let base := axiomProof (a := equalWhenSame (.var "X") (.var "Y"))
    (wf_por.mpr ⟨rfl, wf_equal.mpr ⟨(wf_equalTerm env).mpr ⟨rfl, rfl⟩, wf_truth⟩⟩)
    (env.axioms _ (by simp [sourceAxioms]))
  instanceProof base [("X", x), ("Y", y)] (by
    simp only [substitutionOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨by decide, termSyntax x hx⟩, ⟨by decide, termSyntax y hy⟩⟩)
    (wf_por.mpr ⟨wf_equal.mpr ⟨hx, hy⟩, wf_equal.mpr ⟨(wf_equalTerm env).mpr ⟨hx, hy⟩, wf_truth⟩⟩)

def equalDiffProof (env : FormulaEnvironment ctx) {x y : Term}
    (hx : TW ctx x) (hy : TW ctx y) : Checked ctx (equalWhenDiff x y) :=
  let base := axiomProof (a := equalWhenDiff (.var "X") (.var "Y"))
    (wf_por.mpr ⟨rfl, wf_equal.mpr ⟨(wf_equalTerm env).mpr ⟨rfl, rfl⟩, wf_nil⟩⟩)
    (env.axioms _ (by simp [sourceAxioms]))
  instanceProof base [("X", x), ("Y", y)] (by
    simp only [substitutionOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨by decide, termSyntax x hx⟩, ⟨by decide, termSyntax y hy⟩⟩)
    (wf_por.mpr ⟨wf_equal.mpr ⟨hx, hy⟩, wf_equal.mpr ⟨(wf_equalTerm env).mpr ⟨hx, hy⟩, wf_nil⟩⟩)

def ifNilProof (env : FormulaEnvironment ctx) {x y z : Term}
    (hx : TW ctx x) (hy : TW ctx y) (hz : TW ctx z) : Checked ctx (ifWhenNil x y z) :=
  let base := axiomProof (a := ifWhenNil (.var "X") (.var "Y") (.var "Z"))
    (wf_por.mpr ⟨rfl, wf_equal.mpr ⟨(wf_if env).mpr ⟨rfl, rfl, rfl⟩, rfl⟩⟩)
    (env.axioms _ (by simp [sourceAxioms]))
  instanceProof base [("X", x), ("Y", y), ("Z", z)] (by
    simp only [substitutionOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨by decide, termSyntax x hx⟩, ⟨by decide, termSyntax y hy⟩,
      ⟨by decide, termSyntax z hz⟩⟩)
    (wf_por.mpr ⟨wf_equal.mpr ⟨hx, wf_nil⟩, wf_equal.mpr ⟨(wf_if env).mpr ⟨hx, hy, hz⟩, hz⟩⟩)

def ifNotNilProof (env : FormulaEnvironment ctx) {x y z : Term}
    (hx : TW ctx x) (hy : TW ctx y) (hz : TW ctx z) : Checked ctx (ifWhenNotNil x y z) :=
  let base := axiomProof (a := ifWhenNotNil (.var "X") (.var "Y") (.var "Z"))
    (wf_por.mpr ⟨rfl, wf_equal.mpr ⟨(wf_if env).mpr ⟨rfl, rfl, rfl⟩, rfl⟩⟩)
    (env.axioms _ (by simp [sourceAxioms]))
  instanceProof base [("X", x), ("Y", y), ("Z", z)] (by
    simp only [substitutionOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨by decide, termSyntax x hx⟩, ⟨by decide, termSyntax y hy⟩,
      ⟨by decide, termSyntax z hz⟩⟩)
    (wf_por.mpr ⟨wf_equal.mpr ⟨hx, wf_nil⟩, wf_equal.mpr ⟨(wf_if env).mpr ⟨hx, hy, hz⟩, hy⟩⟩)

open SourceTheorems (equalityTrans notTruthOrNotNil)

def deriveEqualityTrans
    (refl : reflexivity (.var "X") ∈ ctx.axioms)
    (eq : equality (.var "X1") (.var "Y1") (.var "X2") (.var "Y2") ∈ ctx.axioms)
    {x y z : Term} (hx : TW ctx x) (hy : TW ctx y) (hz : TW ctx z) :
    Checked ctx (equalityTrans x y z) :=
  let neqXY := Formula.pnot (.pequal x y)
  let neqYZ := Formula.pnot (.pequal y z)
  let xy := addLeft (b := neqYZ) (wf_equal.mpr ⟨hy, hz⟩) (schemaProof (wf_equal.mpr ⟨hx, hy⟩))
  let yz := addRight (a := neqXY) (wf_equal.mpr ⟨hx, hy⟩) (schemaProof (wf_equal.mpr ⟨hy, hz⟩))
  have hp := (wf_por.mp xy.wf).1
  let rule := expandProof hp (equalityProof eq hx hx hy hz)
  let xx := expandProof hp (reflexivityProof refl hx)
  unassoc (underCut xy (underCut yz (underCut xx rule)))

def deriveNotTruthOrNotNil
    (refl : reflexivity (.var "X") ∈ ctx.axioms)
    (eq : equality (.var "X1") (.var "Y1") (.var "X2") (.var "Y2") ∈ ctx.axioms)
    (tNotNil : truthNotNil ∈ ctx.axioms) {x : Term} (hx : TW ctx x) :
    Checked ctx (notTruthOrNotNil x) :=
  -- If x equals both constants, equality and reflexivity give T = NIL.
  let rule := assocProof (equalityProof eq hx wf_truth hx wf_nil)
  let xx := expandProof (wf_or (wf_not (wf_equal.mpr ⟨hx, wf_truth⟩))
    (wf_not (wf_equal.mpr ⟨hx, wf_nil⟩))) (reflexivityProof refl hx)
  modusPonensNot (axiomProof rfl tNotNil) (commuteProof (underCut xx rule))

def transUnder (env : FormulaEnvironment ctx) {x y z : Term}
    (xy : Checked ctx (.por p (.pequal x y))) (yz : Checked ctx (.por p (.pequal y z))) :
    Checked ctx (.por p (.pequal x z)) :=
  have ⟨hp, hxy⟩ := wf_por.mp xy.wf
  have ⟨hx, hy⟩ := wf_equal.mp hxy
  have hz := (wf_equal.mp (wf_por.mp yz.wf).2).2
  let base : Checked ctx (equalityTrans (.var "X") (.var "Y") (.var "Z")) :=
    ⟨env.equalityTrans, env.transChecked⟩
  let rule := instanceProof base [("X", x), ("Y", y), ("Z", z)] (by
    simp only [substitutionOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨by decide, termSyntax x hx⟩, ⟨by decide, termSyntax y hy⟩,
      ⟨by decide, termSyntax z hz⟩⟩)
    (wf_por.mpr ⟨hxy, wf_por.mpr ⟨wf_equal.mpr ⟨hy, hz⟩, wf_equal.mpr ⟨hx, hz⟩⟩⟩)
  underCut yz (underCut xy (expandProof hp rule))

def truthImpliesNotNil (env : FormulaEnvironment ctx) {x : Term} (hx : TW ctx x) :
    Checked ctx (notTruthOrNotNil x) :=
  let base : Checked ctx (notTruthOrNotNil (.var "X")) := ⟨env.notTruthOrNotNil, env.notTruthChecked⟩
  instanceProof base [("X", x)] (by
    simp only [substitutionOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨by decide, termSyntax x hx⟩)
    (wf_por.mpr ⟨wf_equal.mpr ⟨hx, wf_truth⟩, wf_equal.mpr ⟨hx, wf_nil⟩⟩)

/-- The two conclusions of the pinned `build.compile-formula` builder. -/
def formulaProofs (env : FormulaEnvironment ctx) (f : Formula) (wf : WF ctx f) :
    Checked ctx (.por (.pnot f) (.pequal (formulaTerm f) truthTerm)) ×
      Checked ctx (.por f (.pequal (formulaTerm f) nilTerm)) :=
  match f with
  | .pequal _ _ =>
      let ⟨hx, hy⟩ := wf_equal.mp wf
      (equalSameProof env hx hy, equalDiffProof env hx hy)
  | .pnot a =>
      let (positive, negative) := formulaProofs env a wf
      let wa := (formulaTerm_wf env a).mpr wf
      let negComp := resolve positive (truthImpliesNotNil env wa)
      (insertDoubleNeg (resolve negative (ifNilProof env wa wf_nil wf_truth)),
        resolveNeg negComp (ifNotNilProof env wa wf_nil wf_truth))
  | .por a b =>
      let ⟨ha, hb⟩ := wf_por.mp wf
      let (apos, aneg) := formulaProofs env a ha
      let (bpos, bneg) := formulaProofs env b hb
      let wa := (formulaTerm_wf env a).mpr ha
      let wb := (formulaTerm_wf env b).mpr hb
      let ifNil := ifNilProof env wa wf_truth wb
      let ifNonNil := ifNotNilProof env wa wf_truth wb
      let left := resolveNeg (resolve apos (truthImpliesNotNil env wa)) ifNonNil
      -- When the right term is true, both IF branches equal T.
      let right := joinCases ifNonNil (transUnder env (addRight (wf_not hb) ifNil)
        (addLeft (wf_not (wf_equal.mpr ⟨wa, wf_nil⟩)) bpos))
      let whenFalse := transUnder env (addLeft hb (resolve aneg ifNil)) (addRight ha bneg)
      (joinImplications left right, whenFalse)

def lowerFormula (env : FormulaEnvironment ctx) (f : Formula)
    (child : Checked ctx (literal (formulaTerm f))) : Checked ctx f :=
  let wf := (formulaTerm_wf env f).mp (wf_equal.mp child.wf).1
  modusPonensNot child (commuteProof (formulaProofs env f wf).2)

end Silmaril.Milawa.Level11.Induct.Proofs
