module
public import Silmaril.Formats.Lemon.Table.Fold.Defs
import Silmaril.Proofs.Formats.Lemon.FoldChain

namespace Silmaril.Formats.Lemon.Table

public theorem FoldChain.of_check {production : RuleId → Option Production} {rhs : String}
    {steps : List FoldStep} (h : checkFoldChain production rhs steps = true) :
    FoldChain production rhs steps :=
  Proofs.Formats.Lemon.foldChain_of_check h

end Silmaril.Formats.Lemon.Table
