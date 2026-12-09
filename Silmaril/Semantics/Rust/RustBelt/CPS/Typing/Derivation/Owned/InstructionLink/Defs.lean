module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris Lifetime

/-- Source declaration for one instruction component. Its code and fixed-shape
context template are scoped over the declared lexical captures. -/
structure InstructionDecl where
  scope : List String
  external : ExternalCtx
  localCtx : LocalCtx
  input : Context
  rhs : Expr
  output : ContextTemplate 1
  closed : rhs.Closed scope
  inputScoped : ∀ entry ∈ input, PathBound scope entry.1
  outputScoped : ∀ path ∈ output.captures, PathBound scope path

/-- One instruction declaration at each instantiation of a function
signature and each fresh call lifetime. -/
structure InstructionFamily where
  arity : Nat
  scheme : FunctionScheme arity
  instantiate : scheme.Parameter → Lft → InstructionDecl

/-- A linking catalog contains fixed declarations and families that can be
instantiated under function or local lifetime binders. -/
structure InstructionImports where
  fixed : List InstructionDecl := []
  families : List InstructionFamily := []
  lifetimeFamilies : List (Lft → InstructionDecl) := []

instance : Coe (List InstructionDecl) InstructionImports where
  coe decls := { fixed := decls }

/-- An imported leaf selects either a fixed declaration or one instance of
a listed family at the source signature or local lifetime index. -/
inductive InstructionImports.Contains (imports : InstructionImports) : InstructionDecl → Prop where
  | fixed {decl : InstructionDecl} (member : decl ∈ imports.fixed) : imports.Contains decl
  | instantiate (family : InstructionFamily) (member : family ∈ imports.families)
      (selected : family.scheme.Parameter) (call : Lft) : imports.Contains (family.instantiate selected call)
  | atLifetime (family : Lft → InstructionDecl) (member : family ∈ imports.lifetimeFamilies)
      (κ : Lft) : imports.Contains (family κ)

/-- A client instruction comes from the ordinary source judgment or a
syntactically scoped declaration at its exact local lifetime context. -/
inductive ClientInstruction (imports : InstructionImports)
    (scope : List String) (L : LocalCtx) (E : ExternalCtx) :
    Context → Expr → ContextTemplate 1 → Prop where
  | source {input rhs output} (derivation : Instruction scope L E input rhs output) :
      ClientInstruction imports scope L E input rhs output.toTemplate
  | imported (decl : InstructionDecl) (member : imports.Contains decl)
      (captures : decl.scope ⊆ scope) (locals : decl.localCtx = L)
      (externalBound : decl.external ⊆ E) :
      ClientInstruction imports scope L E decl.input decl.rhs decl.output

theorem ClientInstruction.sourceSeq {imports scope L E input rhs output}
    (instruction : Instruction scope L E input rhs ⟨output, none⟩) :
    ClientInstruction imports scope L E input rhs (capturedOutput output) := by
  simpa [InstructionOutput.toTemplate] using (ClientInstruction.source (imports := imports) instruction)

/-- Compose declared and ordinary instructions with source control flow.
Existing source derivations can discharge any subtree via `body`. -/
inductive InstructionClient (imports : InstructionImports) :
    (ret : String) → (returnL : LocalCtx) → List String → Context → Expr →
    (localCont : LocalTargets := []) → (current : LocalCtx := returnL) →
    (returnTy : FunctionArgument := .owned .unit) → (external : ExternalCtx := []) → Prop where
  | body {ret returnL scope T e localCont L returnTy E}
      (derivation : Body ret returnL scope T e localCont L returnTy E) :
      InstructionClient imports ret returnL scope T e localCont L returnTy E
  | letInstr {ret returnL scope T input rest rhs output x next localCont L returnTy E}
      (instr : ClientInstruction imports scope L E input rhs output)
      (fresh : x ∉ scope) (take : ExtractInputs T input rest)
      (tail : InstructionClient imports ret returnL (x :: scope) (output.plug #v[.var x] ++ rest)
        next localCont L returnTy E) :
      InstructionClient imports ret returnL scope T (.letIn (.named x) rhs next) localCont L returnTy E
  /-- Jump with the actual Boolean result of a source or imported instruction. -/
  | letJumpSelect {ret returnL returnTy E L entryL localCont n scope T input rest output x rhs label}
      {position : Fin n} {branches : Bool → ContextTemplate n} (paths : Vector Expr n)
      (instruction : ClientInstruction imports scope L E input rhs output)
      (fresh : x ∉ scope) (extract : ExtractInputs T input rest)
      (jump : BoolResultJump scope L entryL E localCont output rest x label position branches paths) :
      InstructionClient imports ret returnL scope T (.letIn (.named x) rhs (.app (.var label) paths.toList))
        localCont L returnTy E
  /-- Named S-fn and F-let. The callee is checked afresh at each exact
  instantiation of its ordered signature, using the same import catalog. -/
  | letFunctionInstr {ret returnL scope T input rest name next localCont L returnTy E n}
      (fn : FunctionIntro n) (distinct : fn.params.toList.Nodup)
      (returnFresh : fn.ret ∉ fn.params.toList) (selfFresh : fn.self ∉ fn.ret :: fn.params.toList)
      (captures : CaptureContext (visibleScope scope fn.binders) input)
      (callee : ∀ (selected : fn.scheme.Parameter) (call : Lft),
        let signature := fn.scheme.instantiate selected
        InstructionClient imports fn.ret [(call, [])] (fn.bodyScope scope)
          (fn.bodyContext signature input) fn.body [] [(call, [])] signature.result (signature.external call))
      (fresh : name ∉ scope) (take : ExtractInputs T input rest)
      (tail : InstructionClient imports ret returnL (name :: scope) ((.var name, .function fn.scheme) :: rest)
        next localCont L returnTy E) :
      InstructionClient imports ret returnL scope T (.letIn (.named name) fn.expr next) localCont L returnTy E
  | seqInstr {ret returnL scope T input rest rhs output next localCont L returnTy E}
      (instr : ClientInstruction imports scope L E input rhs (capturedOutput output))
      (take : ExtractInputs T input rest)
      (tail : InstructionClient imports ret returnL scope (output ++ rest) next localCont L returnTy E) :
      InstructionClient imports ret returnL scope T (.letIn .anon rhs next) localCont L returnTy E

  | consequence {ret returnL scope T U e localCont offered L entryL returnTy E}
      (lifetimes : LocalLifetimeIncl L entryL)
      (continuations : LocalTargets.Consequence localCont offered E)
      (resources : ContextIncl L E T U)
      (tail : InstructionClient imports ret returnL scope U e offered entryL returnTy E) :
      InstructionClient imports ret returnL scope T e localCont L returnTy E
  /-- Frozen Newlft. Check the linked tail at every fresh local lifetime index. -/
  | newLifetime {ret returnL scope T next localCont L returnTy E} (parents : List Lft)
      (tail : ∀ κ : Lft,
        InstructionClient imports ret returnL scope T next localCont ((κ, parents) :: L) returnTy E) :
      InstructionClient imports ret returnL scope T (.letIn .anon newLifetimeExpr next) localCont L returnTy E
  /-- Frozen Endlft. The linked tail receives the exact context after unblocking. -/
  | endLifetime {ret returnL scope T next localCont L returnTy E κ parents}
      (tail : InstructionClient imports ret returnL scope (unblockContext κ T) next localCont L returnTy E) :
      InstructionClient imports ret returnL scope T (.letIn .anon endLifetimeExpr next)
        localCont ((κ, parents) :: L) returnTy E
  | ifBool {ret returnL scope T p yes no localCont L returnTy E}
      (bound : PathBound scope p) (condition : (p, .value .boolean) ∈ T)
      (whenTrue : InstructionClient imports ret returnL scope T yes localCont L returnTy E)
      (whenFalse : InstructionClient imports ret returnL scope T no localCont L returnTy E) :
      InstructionClient imports ret returnL scope T (.case p [no, yes]) localCont L returnTy E
  | caseOwn {ret returnL scope T rest p owner variants localCont L returnTy E}
      (arms : List (Expr × CaseMode)) (bound : PathBound scope p)
      (sum : owner.contents = .initialized (.sum variants)) (take : Extract p owner T rest)
      (length : variants.length = arms.length)
      (branches : ∀ (i : Nat) payload e mode, variants[i]? = some payload →
        arms[i]? = some (e, mode) →
        InstructionClient imports ret returnL scope (caseContext p owner variants payload rest mode)
          e localCont L returnTy E)
      (owning : owner.isOwner := by rfl) :
      InstructionClient imports ret returnL scope T (.case (.read .na1 p) (arms.map Prod.fst))
        localCont L returnTy E
  | caseBorrow {ret returnL scope T rest p κ variants localCont L returnTy E}
      (kind : BorrowKind) (arms : List (Expr × CaseMode)) (bound : PathBound scope p)
      (live : CallLifetime L κ E) (take : Extract p (kind.slot κ (.sum variants)) T rest)
      (length : variants.length = arms.length)
      (branches : ∀ (i : Nat) payload e mode, variants[i]? = some payload →
        arms[i]? = some (e, mode) →
        InstructionClient imports ret returnL scope (borrowCaseContext kind p κ variants payload rest mode)
          e localCont L returnTy E) :
      InstructionClient imports ret returnL scope T (.case (.read .na1 p) (arms.map Prod.fst))
        localCont L returnTy E
  | letContWithContract {ret returnL scope T label cont next localCont L entryL returnTy E n}
      (params : Vector String n) (contract : LocalContract n)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (capturesBound : ∀ p ∈ contract.captures, PathBound scope p)
      (continuation : InstructionClient imports ret returnL (params.toList ++ scope) (contract.bind params)
        cont localCont entryL returnTy E)
      (tail : InstructionClient imports ret returnL (label :: scope) T next
        (⟨label, entryL, n, contract⟩ :: localCont) L returnTy E) :
      InstructionClient imports ret returnL scope T (.letCont (.named label) (params.toList.map Binder.named) cont next)
        localCont L returnTy E
  | letContRecWithContract {ret returnL scope T label cont next localCont L entryL returnTy E n}
      (params : Vector String n) (contract : LocalContract n)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (capturesBound : ∀ p ∈ contract.captures, PathBound scope p)
      (continuation : InstructionClient imports ret returnL (label :: (params.toList ++ scope)) (contract.bind params)
        cont (⟨label, entryL, n, contract⟩ :: localCont) entryL returnTy E)
      (tail : InstructionClient imports ret returnL (label :: scope) T next
        (⟨label, entryL, n, contract⟩ :: localCont) L returnTy E) :
      InstructionClient imports ret returnL scope T (.letCont (.named label) (params.toList.map Binder.named) cont next)
        localCont L returnTy E

  /-- A selected recursive continuation may link instructions in either arm. -/
  | letContRecSelect {ret returnL returnTy E L entryL localCont n scope T label next}
      (params : Vector String n) (position : Fin n) (branches : Bool → ContextTemplate n)
      (arms : Bool → Expr)
      (labelFresh : label ∉ scope) (distinct : params.toList.Nodup)
      (paramFresh : ∀ p ∈ params.toList, p ∉ label :: scope)
      (capturesBound : ∀ path ∈ (TargetContract.selectBool position branches).captures, PathBound scope path)
      (continuation : ∀ b : Bool, InstructionClient imports ret returnL (label :: (params.toList ++ scope))
        ((branches b).plug (params.map Expr.var)) (arms b)
        (LocalTarget.selectBool label entryL position branches :: localCont) entryL returnTy E)
      (tail : InstructionClient imports ret returnL (label :: scope) T next
        (LocalTarget.selectBool label entryL position branches :: localCont) L returnTy E) :
      InstructionClient imports ret returnL scope T
        (.letCont (.named label) (params.toList.map Binder.named)
          (.case (.var params[position.val]) [arms false, arms true]) next)
        localCont L returnTy E

  /-- Fork a closed worker with its transferred Send context and sequence the parent with the residual frame. -/
  | forkSend {ret returnL returnTy external current localCont n scope T rest childRet child next}
      (names : Vector String n) (slots : Vector Slot n) (result : Layout)
      (distinct : (childRet :: names.toList).Nodup)
      (bound : ∀ name ∈ names.toList, name ∈ scope)
      (send : ∀ entry ∈ argumentContext names slots, SendSlot entry.2)
      (take : ExtractInputs T (argumentContext names slots) rest)
      (worker : InstructionClient imports childRet [] (childRet :: names.toList) (argumentContext names slots)
        child [] [] (.owned result) external)
      (tail : InstructionClient imports ret returnL scope rest next localCont current returnTy external) :
      InstructionClient imports ret returnL scope T (.letIn .anon (.fork (forkChild childRet result.width child)) next)
        localCont current returnTy external

/-- The source body interface of a linked named function instruction. -/
abbrev LinkedFunctionBody (imports : InstructionImports) {n : Nat} (fn : FunctionIntro n)
    (scope : List String) (input : Context) : Prop :=
  ∀ (selected : fn.scheme.Parameter) (call : Lft),
    let signature := fn.scheme.instantiate selected
    InstructionClient imports fn.ret [(call, [])] (fn.bodyScope scope) (fn.bodyContext signature input)
      fn.body [] [(call, [])] signature.result (signature.external call)

/-- A declaration family may refer to the actual entry lifetime in its slots
and lifetime contexts. The executable expression is uniform in that lifetime. -/
abbrev InstructionMainDerivation (imports : Lft → InstructionImports) (ret : String) (e : Expr) : Prop :=
  ∀ κ, InstructionClient (imports κ) ret [(κ, [])] [ret] [] e

/-- The link certificate is the frozen instruction judgment at the exact
declared lifetimes, under every closure of the declared lexical captures. -/
def InstructionCertificate {GF : BundledGFunctors} [TypeG GF] (decl : InstructionDecl) : Prop :=
  ∀ (env : Environment), decl.scope ⊆ env.names →
    ⊢ typedInstruction decl.external decl.localCtx (Context.interp (GF := GF) env decl.input)
      (env.close decl.rhs) (fun v => decl.output.interp env #v[v])

/-- Semantic certificates are supplied at the link, independently of the
syntax derivation and without a certificate for its tail. -/
abbrev InstructionCertificates {GF : BundledGFunctors} [TypeG GF] (imports : InstructionImports) : Prop :=
  ∀ decl, imports.Contains decl → InstructionCertificate (GF := GF) decl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
