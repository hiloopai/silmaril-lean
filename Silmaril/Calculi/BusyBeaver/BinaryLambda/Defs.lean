module

/-!
# Tromp binary lambda calculus

The wire format follows Section 2.5, Definition 2 of John Tromp,
*Binary Lambda Calculus and Combinatory Logic*, in
*Randomness and Complexity: From Leibniz to Chaitin*,
[doi:10.1142/9789812770837_0014](https://doi.org/10.1142/9789812770837_0014)
([author's copy](https://tromp.github.io/cl/LC.pdf)). See also Tromp's
[Lambda encoding](https://tromp.github.io/cl/Binary_lambda_calculus.html#lambda_encoding).
Bits are `Bool`, with `false` for `0` and `true` for `1`.
-/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

/-- Untyped lambda terms with zero-based de Bruijn indices. `var 0` refers to the
nearest enclosing binder. -/
inductive Term where
  | var (index : Nat)
  | lam (body : Term)
  | app (fn arg : Term)
  deriving DecidableEq, Repr

/-- Every variable is in scope given `depth` surrounding binders. -/
def WellScoped : Nat → Term → Prop
  | depth, .var index => index < depth
  | depth, .lam body => WellScoped (depth + 1) body
  | depth, .app fn arg => WellScoped depth fn ∧ WellScoped depth arg

instance instDecidableWellScoped :
    (depth : Nat) → (term : Term) → Decidable (WellScoped depth term)
  | depth, .var index => inferInstanceAs (Decidable (index < depth))
  | depth, .lam body => instDecidableWellScoped (depth + 1) body
  | depth, .app fn arg =>
    letI := instDecidableWellScoped depth fn
    letI := instDecidableWellScoped depth arg
    inferInstanceAs (Decidable (WellScoped depth fn ∧ WellScoped depth arg))

/-- A term with no free variables. -/
abbrev Closed (term : Term) : Prop := WellScoped 0 term

/-- Serialize abstractions as `00` and applications as `01`, followed by the
encoded subterms in order. The one-based wire index for `var index` is
`index + 1`, so its code is `index + 1` ones followed by a zero. -/
def encode : Term → List Bool
  | .var index => List.replicate (index + 1) true ++ [false]
  | .lam body => false :: false :: encode body
  | .app fn arg => false :: true :: (encode fn ++ encode arg)

/-- After the first `1`, count additional ones until the zero terminator. -/
private def parseIndex : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: bits => (parseIndex bits).map fun (index, rest) => (index + 1, rest)

/-- Use one unit of fuel per level of the term tree. -/
private def parseTerm : Nat → List Bool → Option (Term × List Bool)
  | fuel + 1, false :: false :: bits => do
    let (body, rest) ← parseTerm fuel bits
    return (.lam body, rest)
  | fuel + 1, false :: true :: bits => do
    let (fn, bits) ← parseTerm fuel bits
    let (arg, rest) ← parseTerm fuel bits
    return (.app fn arg, rest)
  | _ + 1, true :: bits => (parseIndex bits).map fun (index, rest) => (.var index, rest)
  | _, _ => none
termination_by structural fuel _ => fuel

/-- Read one term from the start of the input and return its unconsumed suffix.
Return `none` if the input has no complete term prefix. Open terms are accepted. -/
@[no_expose] def parsePrefix (bits : List Bool) : Option (Term × List Bool) :=
  parseTerm bits.length bits

/-- Read exactly one term, requiring the entire input to be consumed. -/
def decode (bits : List Bool) : Option Term :=
  match parsePrefix bits with
  | some (term, []) => some term
  | _ => none

end Silmaril.Calculi.BusyBeaver.BinaryLambda
