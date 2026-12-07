module

public import Silmaril.Computability.Complexity.NativeStmtCompile

@[expose] public section

namespace Silmaril.Computability.Complexity

open Silmaril.Computability.UniformHaltingClock

example {p : Program} {c : ProductCodecs p}
    {q : Turing.TM2.Stmt p.tm.Γ p.tm.Λ p.tm.σ}
    {encoded : EncodedStmt c}
    (compiled : compileStmt (p := p) (c := c) q = some encoded)
    (config : Turing.TM2.Cfg p.tm.Γ p.tm.Λ p.tm.σ) :
    productStep encoded (encodeProductCfg c config) =
      encodeProductCfg c (Turing.TM2.stepAux q config.var config.stk) :=
  compileStmt_agrees compiled config

end Silmaril.Computability.Complexity
