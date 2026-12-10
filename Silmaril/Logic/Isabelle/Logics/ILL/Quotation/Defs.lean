module

public import Silmaril.Logic.Isabelle.Logics.ILL.Calculus.Defs
public import Silmaril.Logic.Isabelle.Logics.Sequents.Quotation.Defs

/-! # Deep quotations of Isabelle/ILL formulas and its three ordered judgments -/

namespace Silmaril.Logic.Isabelle.Logics.ILL.Quotation

public meta section

open Lean

declare_syntax_cat isaILL
syntax:max ident : isaILL
syntax:max num : isaILL
syntax:max "(" isaILL ")" : isaILL
syntax:max "‹" term "›" : isaILL
syntax:1000 "!" isaILL:100 : isaILL
syntax:1000 "~" isaILL:1000 : isaILL
syntax:35 isaILL:36 " >< " isaILL:35 : isaILL
syntax:35 isaILL:36 " && " isaILL:35 : isaILL
syntax:35 isaILL:36 " ++ " isaILL:35 : isaILL
syntax:45 isaILL:46 " -o " isaILL:45 : isaILL
syntax:45 isaILL:46 " o-o " isaILL:45 : isaILL

/-- I, 1 and 0 are different constants. Other names refer to Lean formulas. -/
scoped syntax "isa_ill%[" isaILL "]" : term

private def formula (p : TSyntax `isaILL) : MacroM Term :=
  match p with
  | `(isaILL| $x:ident) =>
    if x.getId.eraseMacroScopes == `I then `(Formula.eye) else `(($x : Formula))
  | `(isaILL| $n:num) =>
    match n.getNat with
    | 0 => `(Formula.zero)
    | 1 => `(Formula.top)
    | _ => Macro.throwErrorAt n "ILL numeric constants are 0 and 1"
  | `(isaILL| ($a)) => `(isa_ill%[$a])
  | `(isaILL| ‹$q:term›) => `(($q : Formula))
  | `(isaILL| !$a) => `(Formula.bang isa_ill%[$a])
  | `(isaILL| ~$a) => `(Formula.aneg isa_ill%[$a])
  | `(isaILL| $a >< $b) => `(Formula.tens isa_ill%[$a] isa_ill%[$b])
  | `(isaILL| $a && $b) => `(Formula.lconj isa_ill%[$a] isa_ill%[$b])
  | `(isaILL| $a ++ $b) => `(Formula.ldisj isa_ill%[$a] isa_ill%[$b])
  | `(isaILL| $a -o $b) => `(Formula.limp isa_ill%[$a] isa_ill%[$b])
  | `(isaILL| $a o-o $b) => `(Formula.liff isa_ill%[$a] isa_ill%[$b])
  | _ => Macro.throwUnsupported

macro_rules
  | `(isa_ill%[$p]) => formula p

syntax isaILLBlock := isaILL

private def context (g : TSyntaxArray ``isaILLBlock) : MacroM Term := do
  Sequents.Quotation.context (← `(Formula)) (fun p => formula ⟨p⟩) g.raw

scoped macro "isa_ill_seq%[" g:isaILLBlock,* " ⊢ " a:isaILL "]" : term => do
  `(Judgment.seq $(← context g.getElems) isa_ill%[$a])

scoped macro "isa_ill_seq%[" f:isaILLBlock,* " :=: " g:isaILLBlock,* "]" : term => do
  `(Judgment.ctx $(← context f.getElems) $(← context g.getElems))

scoped macro "isa_ill_seq%[" &"promaux" "{" g:isaILLBlock,* " || " h:isaILLBlock,* " || "
    a:isaILL "}" "]" : term => do
  `(Judgment.prom $(← context g.getElems) $(← context h.getElems) isa_ill%[$a])

end
end Silmaril.Logic.Isabelle.Logics.ILL.Quotation
