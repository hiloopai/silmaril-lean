module

public import Silmaril.Compiler.Core.ParameterCallReturn.Defs

/-! The constructed integer conversion runtime for the Explorer's concrete
LP64 Core runner. The integer bounds come from Core's `Ivmin` and `Ivmax`.
For the runner's ordinary integer types, the wrapping branch is the same
`rem_f` calculation as Core's `PEconv_int`. The Linux AMD64 profile selects
two's-complement wrapping for nonrepresentable signed results. The parameter
list helpers retain the singleton call contract of `ParameterCallReturn`. -/

@[expose] public section
namespace Silmaril.Project.Shapes.C.Runtime

open Silmaril.Cerberus Silmaril.Cerberus.Core
open Silmaril.Cerberus.Elaboration
open Silmaril.Cerberus.Elaboration.Construction
open Silmaril.Compiler.Core.ParameterCallReturn.Example
  (sym conversion convertInteger representable typeParameter valueParameter numberParameter)

/-- Keep the original runtime's symbol keys and call helpers. The two conversion
entries implement the integer paths of the pinned `std.core`, with `impl`
selecting the LP64 result for an out-of-range signed conversion. -/
def linuxLP64 : Functions.RuntimeInputs :=
  let wrap := sym 41 "wrapI"
  let spanSymbol := sym 13 "span"
  let residueSymbol := sym 14 "residue"
  let ty := symbolPure typeParameter
  let num := symbolPure numberParameter
  let span := symbolPure spanSymbol
  let residue := symbolPure residueSymbol
  let integerParameters : List (Sym × BaseType) :=
    [(typeParameter, .ctype), (numberParameter, .object .integer)]
  let wrapCall := call (.sym wrap) [ty, num]
  let wrapBody :=
    letPure (symbolPattern spanSymbol (.object .integer))
      (operation .add (operation .sub (ivmax ty) (ivmin ty)) (integer 1))
      (letPure (symbolPattern residueSymbol (.object .integer)) (operation .remF num span)
        (ifPure (operation .le residue (ivmax ty)) residue (operation .sub residue span)))
  let convertBody :=
    ifPure (operation .eq ty (ctype (.mk [] (.basic (.integer .bool)))))
      (ifPure (operation .eq num (integer 0)) (integer 0) (integer 1))
      (ifPure (call (.sym representable) [num, ty]) num
        (ifPure (.mk [] () (.isUnsigned ty)) wrapCall
          (call (.impl .integerConvNonrepresentableSignedInteger) [ty, num])))
  let loadedBody :=
    casePure (symbolPure valueParameter)
      [(specifiedPattern (symbolPattern numberParameter (.object .integer)),
          specified (call (.sym convertInteger) [ty, num])),
       (unspecifiedPattern (wildcard .ctype), .mk [] () (.ctor .unspecified [ty]))]
  let baseRuntime := Silmaril.Compiler.Core.ParameterCallReturn.Example.runtime
  let stdlib := baseRuntime.stdlib.map fun (symbol, decl) =>
    (symbol, if symbol.key == conversion.key then
      .function (.loaded .integer)
        [(typeParameter, .ctype), (valueParameter, .loaded .integer)] loadedBody
    else if symbol.key == convertInteger.key then
      .function (.object .integer) integerParameters convertBody
    else decl)
  { baseRuntime with
    stdlib := stdlib ++ [(wrap, .function (.object .integer) integerParameters wrapBody)]
    impl := [(.integerConvNonrepresentableSignedInteger,
      .function (.object .integer) integerParameters wrapCall)] }

end Silmaril.Project.Shapes.C.Runtime
