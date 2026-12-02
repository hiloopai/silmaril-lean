module

public import Silmaril.Logic.Milawa.Level11.Fertilize.Defs
public import Silmaril.Logic.Milawa.Level11.Goals.Thms
public import Silmaril.Logic.Milawa.Level11.Bridges.Defs

@[expose] public section

namespace Silmaril.Milawa.Level11.Fertilize.Proofs

local infix:60 " =ᶠ " => ArityFormula.eq
local prefix:75 "¬ᶠ" => ArityFormula.neg
local infixr:55 " ∨ᶠ " => ArityFormula.disj

variable {ctx : Context} {p : ArityFormula ctx}

def varTerm (name : String) (valid : variableName name = true) : ArityTerm ctx :=
  ⟨.var name, by simp [termAt, Term.wellFormed, valid]⟩

def instanceProof {schema : Formula} (base : CheckedAppeal ctx schema) (sigma : Substitution)
    (valid : substitutionOk sigma = true) (f : ArityFormula ctx)
    (exactClaim : schema.substitute sigma = f.val) : Proof f :=
  base.unary .instantiation _ (.substitution sigma) (by
    simp [Level1.step, formulaSyntax_of_arity f.property, f.property, valid, exactClaim])

theorem sigma1 (x : ArityTerm ctx) : substitutionOk [("X", x.val)] = true := by
  simp [substitutionOk, Bridge.boundTermSyntax x, variableName]

theorem sigma2 (x y : ArityTerm ctx) : substitutionOk [("X", x.val), ("Y", y.val)] = true := by
  simp [substitutionOk, Bridge.boundTermSyntax x, Bridge.boundTermSyntax y, variableName]

theorem sigma3 (x y z : ArityTerm ctx) :
    substitutionOk [("X", x.val), ("Y", y.val), ("Z", z.val)] = true := by
  simp [substitutionOk, Bridge.boundTermSyntax x, Bridge.boundTermSyntax y, Bridge.boundTermSyntax z,
    variableName]

def theoremLeaf (f : ArityFormula ctx) (mem : f.val ∈ ctx.theorems) : Proof f :=
  CheckedAppeal.leaf .theorem f.val (by
    simp [Level1.step, formulaSyntax_of_arity f.property, f.property, mem])

def reflexivity (env : Environment ctx) (x : ArityTerm ctx) : Proof (x =ᶠ x) :=
  let f := Source.reflexivity (.var "X")
  have mem : f ∈ ctx.axioms := env.obligations.axioms _ (by simp [f, sourceAxioms])
  let leaf := CheckedAppeal.leaf (ctx := ctx) .axiom f (by
    have hs : f.syntaxOk = true := rfl
    have hw : f.wellFormed ctx.hasArity = true := rfl
    simp [Level1.step, hs, hw, mem])
  instanceProof leaf [("X", x.val)] (sigma1 x) (x =ᶠ x) rfl

def equalityComm (env : Environment ctx) (x y : ArityTerm ctx) : Proof (¬ᶠ(x =ᶠ y) ∨ᶠ (y =ᶠ x)) :=
  let f : ArityFormula ctx := ⟨Source.equalityComm (.var "X") (.var "Y"), rfl⟩
  let leaf := theoremLeaf f (env.obligations.theorems _ (by simp [f, sourceTheorems]))
  instanceProof leaf [("X", x.val), ("Y", y.val)] (sigma2 x y) _ rfl

def equalityTrans (env : Environment ctx) (x y z : ArityTerm ctx) :
    Proof (¬ᶠ(x =ᶠ y) ∨ᶠ ¬ᶠ(y =ᶠ z) ∨ᶠ (x =ᶠ z)) :=
  let f : ArityFormula ctx := ⟨Source.equalityTrans (.var "X") (.var "Y") (.var "Z"), rfl⟩
  let leaf := theoremLeaf f (env.obligations.theorems _ (by simp [f, sourceTheorems]))
  instanceProof leaf [("X", x.val), ("Y", y.val), ("Z", z.val)] (sigma3 x y z) _ rfl

def transUnder (env : Environment ctx) (x y z : ArityTerm ctx)
    (xy : Proof (p ∨ᶠ (x =ᶠ y))) (yz : Proof (p ∨ᶠ (y =ᶠ z))) :
    Proof (p ∨ᶠ (x =ᶠ z)) :=
  Proof.disjoinedMp yz (Proof.disjoinedMp xy (Proof.expand p (equalityTrans env x y z)))

def substituteIntoNotEqual (env : Environment ctx) (x y z : ArityTerm ctx) :
    Proof ((x =ᶠ y) ∨ᶠ ¬ᶠ(z =ᶠ x) ∨ᶠ ¬ᶠ(z =ᶠ y)) :=
  let f : ArityFormula ctx := ⟨Source.substituteIntoNotEqual (.var "X") (.var "Y") (.var "Z"), rfl⟩
  let leaf := theoremLeaf f (env.obligations.theorems _ (by simp [f, sourceTheorems]))
  instanceProof leaf [("X", x.val), ("Y", y.val), ("Z", z.val)] (sigma3 x y z) _ rfl

def notEqualTerm (env : Environment ctx) (x y : ArityTerm ctx) : ArityTerm ctx :=
  .call1 "NOT" rfl env.notArity (.call2 "EQUAL" rfl env.equalArity x y)

def lit (x : ArityTerm ctx) : ArityFormula ctx := ¬ᶠ(x =ᶠ Bridge.n)

def hypothesis (env : Environment ctx) (x y : ArityTerm ctx) :
    Proof (lit (notEqualTerm env x y) ∨ᶠ (x =ᶠ y)) :=
  let lhs := varTerm (ctx := ctx) "X" rfl
  let rhs := varTerm (ctx := ctx) "Y" rfl
  let f := lit (notEqualTerm env lhs rhs) ∨ᶠ (lhs =ᶠ rhs)
  have hf : f.val = Source.hypothesis (.var "X") (.var "Y") := rfl
  let leaf := theoremLeaf f (env.obligations.theorems _ (by rw [hf]; simp [sourceTheorems]))
  instanceProof leaf [("X", x.val), ("Y", y.val)] (sigma2 x y) _ rfl

def rotate {a b c : ArityFormula ctx} (proof : Proof (a ∨ᶠ b ∨ᶠ c)) :
    Proof (c ∨ᶠ a ∨ᶠ b) :=
  Proof.commute (Proof.associate proof)

def unassociate {a b c : ArityFormula ctx} (proof : Proof ((a ∨ᶠ b) ∨ᶠ c)) :
    Proof (a ∨ᶠ b ∨ᶠ c) :=
  rotate (rotate (Proof.commute proof))

end Silmaril.Milawa.Level11.Fertilize.Proofs
