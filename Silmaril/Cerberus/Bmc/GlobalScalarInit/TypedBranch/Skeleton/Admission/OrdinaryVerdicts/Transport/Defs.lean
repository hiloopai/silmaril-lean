module

public import Silmaril.Cerberus.Bmc.Cat.RC11.Ordinary.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Defs
public import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts

open Cat

def Operands.named (o : Operands) (r : HbProjection.Readouts) : List (String × Matrix Branch.Rows) :=
  [("eco",o.eco),("fr",o.fr),("mo",o.mo),("sb",r.matrix "sb")]

/-- Check named binding cells, never the output of a source CAT verdict run.
The evaluator is applied to the installed dependency environment. -/
def bindingCheck (o : Operands) (r : HbProjection.Readouts) (η : Env Branch.Rows) : Bool :=
  ((Cached.evalBindings η RC11.program).toOption).any fun bs =>
    (o.named r).all fun (key,m) => (bs.lookup (.ordinary key)).any fun src =>
      (vertices Branch.Rows).all fun a => (vertices Branch.Rows).all fun b =>
        !(η.active a && η.active b) || m a b == src a b

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts
