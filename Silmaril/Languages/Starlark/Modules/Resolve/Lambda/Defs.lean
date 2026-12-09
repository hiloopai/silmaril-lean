module

public import Silmaril.Languages.Starlark.Modules.Resolve.Defs

public section

namespace Silmaril.Languages.Starlark.Modules.Resolve

open Functions
open Functions.Lowering.Resolve (Context)

/-- The anonymous declaration is appended only after linking its body. An
error from either scope produces no successful program or declaration ID. -/
inductive LinksLambda (parent : Context) (header : LambdaSignature)
    (compile : Context → StateT Program (Except Error) (Comprehensions.Expression × List Binding))
    (program : Program) : Except Error ((Comprehensions.Expression × List Binding) × Program) → Prop where
  | defaultError {error} : resolveLambdaHeader parent header = .error error →
      LinksLambda parent header compile program (.error error)
  | bodyError {signature reads error} : resolveLambdaHeader parent header = .ok (signature, reads) →
      compile (lambdaContext parent header) program = .error error →
      LinksLambda parent header compile program (.error error)
  | append {signature defaults body reads linked} : resolveLambdaHeader parent header = .ok (signature, defaults) →
      compile (lambdaContext parent header) program = .ok ((body, reads), linked) →
      LinksLambda parent header compile program
        (let (declaration, forwarded) := finishLambda header signature defaults body reads
         .ok ((.closure linked.size, forwarded), linked.push declaration))

end Silmaril.Languages.Starlark.Modules.Resolve
