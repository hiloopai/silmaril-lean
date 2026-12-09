module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Equalization.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Lifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.EqualizationExample

abbrev Scope : List VarSort := [.val, .val, .val, .val, .lft, .type]
abbrev ChildScope := .lft :: Scope
abbrev CallEdgeScope := .lft :: ChildScope

def receiver : Val Scope := .var .here
def callee : Val Scope := .var (.there .here)
def argument : Val Scope := .var (.there (.there .here))
def other : Val Scope := .var (.there (.there (.there .here)))
def parent : LftTerm Scope := .var (.there (.there (.there (.there .here))))
def payload : Ty Scope := .var (.there (.there (.there (.there (.there .here)))))

def signature : CallSignature Scope 2 1 :=
  let loan : Ty (lfts Scope 2) := .unique (.var .here) .integer
  ⟨.cons loan .nil, loan, [(.var (.there .here), .var (.there (.there .here)))]⟩

def locals : LocalLifetimes Scope := [(parent, [])]

def callerFrame : Resource Scope := .hasty (.root other) (.box payload)

def demand : Resources (.val :: Scope) :=
  [.hasty (.root (.var .here)) (.box (.unique (parent.replace Substitution.weakenVal) .integer)),
   (.hasty (.root callee) signature.type : Resource Scope).subst Substitution.weakenVal,
   callerFrame.subst Substitution.weakenVal]

def receiverContract : Continuation Scope := ⟨receiver, locals, 1, demand⟩

def beforeNew : BodyJudgment Scope :=
  ⟨[], locals, [receiverContract],
    [.hasty (.root callee) signature.type, .hasty (.root argument) (.box (.unique parent .integer)), callerFrame],
    .call (.root callee) (Vector.singleton (.root argument)) receiver⟩

def child : LftTerm ChildScope := .var .here
def parentInChild : LftTerm ChildScope := parent.replace Substitution.weakenLft

def callScope : BodyJudgment ChildScope := beforeNew.subst Substitution.weakenLft

def site : CallSite ChildScope 2 1 :=
  ⟨.root (callee.replace Substitution.weakenLft),
    Vector.singleton (.root (argument.replace Substitution.weakenLft)),
    receiver.replace Substitution.weakenLft, #v[parentInChild, child]⟩

/-- At the raw call there is a further fresh call lifetime. Its generated
edge points into the existing parent. -/
def generatedCallEdge : LftTerm CallEdgeScope × LftTerm CallEdgeScope :=
  (.var .here, parentInChild.replace Substitution.weakenLft)

def callEdges (E : Edges ChildScope) : Edges CallEdgeScope :=
  generatedCallEdge :: E.replace Substitution.weakenLft

def reverseCallEdge : LftTerm CallEdgeScope × LftTerm CallEdgeScope :=
  (parentInChild.replace Substitution.weakenLft, child.replace Substitution.weakenLft)

def localsBeforeEqualization : LocalLifetimes CallEdgeScope :=
  (reverseCallEdge.2, [reverseCallEdge.1]) :: callScope.localLifetimes.replace Substitution.weakenLft

def required : Edges CallEdgeScope :=
  [reverseCallEdge, generatedCallEdge, generatedCallEdge]

def program : BodyJudgment Scope := { beforeNew with code := .newLifetime beforeNew.code }

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.EqualizationExample
