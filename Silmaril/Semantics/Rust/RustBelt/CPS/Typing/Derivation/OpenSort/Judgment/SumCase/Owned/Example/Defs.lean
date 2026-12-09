module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.SumCase.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.OwnedSumCaseExample

open Iris

abbrev Ambient : List VarSort := [.val, .val, .val, .val, .lft]
abbrev Scope := .type :: Ambient

def outerType : Ty Scope := .var .here
def variableTarget : Val Scope := .var (.there .here)
def fixedTarget : Val Scope := .var (.there (.there .here))
def base : Val Scope := .var (.there (.there (.there .here)))
def other : Val Scope := .var (.there (.there (.there (.there .here))))
def lifetime : LftTerm Scope := .var (.there (.there (.there (.there (.there .here)))))

def locals : LocalLifetimes Scope := [(lifetime, [])]
def frame : LayoutResource Scope := .plain (.hasty (.root other) (.box (.unique lifetime .integer)))

def variableArm : Ty Scope × Expr := (outerType, .app (.var "variable") [.var "base"])
def fixedArm : Ty Scope × Expr := (.uninit 4, .app (.var "fixed") [.var "base"])

def site : SumCaseSite Scope :=
  ⟨.root base, "base", [("variable", variableTarget), ("fixed", fixedTarget)], [variableArm, fixedArm], rfl⟩

def allocation : LayoutWidth Scope := .sizeOf site.sumType

def parts (payload : Ty Scope) : LayoutResources Scope :=
  ownedSumLayout site.path allocation site.sumType payload ++ [frame]

def receiver (target : Val Scope) (payload : Ty Scope) : LayoutContinuation Scope :=
  let lift : Substitution Scope (.val :: Scope) := Substitution.weakenVal
  ⟨target, locals, 1,
    ownedSumLayout (.root (.var .here)) (allocation.subst lift) (site.sumType.subst lift) (payload.subst lift) ++
      [frame.subst lift]⟩

def continuations : LayoutContinuations Scope :=
  [receiver variableTarget variableArm.1, receiver fixedTarget fixedArm.1]

def program : LayoutBodyJudgment Scope :=
  ⟨[], locals, continuations, [frame, site.ownedWhole allocation], .plain site.code⟩

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def atWidth (env : Env GF Ambient) (width : Nat) : Env GF Scope :=
  env.extend (s := .type) ((Ty.uninit width).interp env)

noncomputable def variableLayout (env : Env GF Scope) : Nat × Nat × Nat × Nat :=
  (allocation.interp env, (LayoutWidth.sizeOf outerType).interp env,
   (sumPaddingOffset outerType).interp env, (sumPaddingWidth site.sumType outerType).interp env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.OwnedSumCaseExample
