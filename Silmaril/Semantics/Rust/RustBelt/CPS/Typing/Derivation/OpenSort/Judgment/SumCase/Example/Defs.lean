module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.SumCaseExample

abbrev Scope : List VarSort := [.val, .val, .val, .val, .val, .lft, .type]

def zeroTarget : Val Scope := .var .here
def productTarget : Val Scope := .var (.there .here)
def wholeTarget : Val Scope := .var (.there (.there .here))
def base : Val Scope := .var (.there (.there (.there .here)))
def other : Val Scope := .var (.there (.there (.there (.there .here))))
def lifetime : LftTerm Scope := .var (.there (.there (.there (.there (.there .here)))))
def outerType : Ty Scope := .var (.there (.there (.there (.there (.there (.there .here))))))

def locals : LocalLifetimes Scope := [(lifetime, [])]
def frame : Resource Scope := .hasty (.root other) (.box outerType)
def sumPath : Path Scope := .offset (.root base) 2
def payloadPath : Path Scope := .offset sumPath 1
def productType : Ty Scope := .product (.cons outerType (.cons (.shared lifetime .integer) .nil))

def zeroArm : Ty Scope × Expr := (.uninit 0, .app (.var "zero") [payloadPath.withRoot "base"])
def productArm : Ty Scope × Expr := (productType, .app (.var "product") [payloadPath.withRoot "base"])
def wholeArm : Ty Scope × Expr := (.boolean, .app (.var "whole") [sumPath.withRoot "base"])

def site : SumCaseSite Scope :=
  ⟨sumPath, "base", [("zero", zeroTarget), ("product", productTarget), ("whole", wholeTarget)],
    [zeroArm, productArm, wholeArm], rfl⟩

def receiver (target : Val Scope) (payload : Ty Scope) : Continuation Scope :=
  ⟨target, locals, 1,
    [.hasty (.root (.var .here)) (payload.subst Substitution.weakenVal),
     frame.subst Substitution.weakenVal]⟩

def continuations : Continuations Scope :=
  [receiver zeroTarget (.unique lifetime (.uninit 0)),
   receiver productTarget (.unique lifetime productType),
   receiver wholeTarget (.unique lifetime site.sumType)]

def program : BodyJudgment Scope :=
  ⟨[], locals, continuations, [frame, site.whole .unique lifetime], site.code⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.SumCaseExample
