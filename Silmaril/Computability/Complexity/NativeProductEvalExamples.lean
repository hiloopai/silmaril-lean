module

public import Silmaril.Computability.Complexity.NativeProductEval

@[expose] public section

namespace Silmaril.Computability.Complexity

open Silmaril.Computability.UniformHaltingClock

example {p : Program} {c : ProductCodecs p} :
    ∀ stmt : EncodedStmt c, Computable (productStep stmt) :=
  productStep_computable

example {p : Program} (c : ProductCodecs p)
    (config : ProductConfig c) :
    productStep (.halt : EncodedStmt c) config = productSetLabel config none :=
  productStep_halt_agrees c config

example {p : Program} (c : ProductCodecs p)
    (stack : Fin c.stackCount) (table : Fin c.stateCount → Nat)
    (next : EncodedStmt c) (config : ProductConfig c) :
    productStep (.push stack table next) config =
      productStep next (config.1, (config.2.1,
        stackUpdate config.2.2 stack
          (table config.2.1 :: stackLookup config.2.2 stack))) :=
  productStep_push_agrees c stack table next config

example {p : Program} (c : ProductCodecs p)
    (stack other : Fin c.stackCount) (table : Fin c.stateCount → Nat)
    (different : other ≠ stack) (config : ProductConfig c) :
    stackLookup
        (productStep (.push stack table (.halt : EncodedStmt c)) config).2.2 other =
      stackLookup config.2.2 other :=
  productStep_push_halt_other c stack other table different config

end Silmaril.Computability.Complexity
