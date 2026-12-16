module

public import Silmaril.Machine.SQLiteInt.Defs
public import Silmaril.Machine.MachineIR.Plan.Integer.Thms

public section
namespace Silmaril.Machine.SQLiteInt

export Silmaril.Machine.MachineIR.Plan.Integer
  (Summary.eval_seq Summary.frame summarize_sound source_eq certify eval_pair
   backend_sound step_eq program_iff covered_sound stackOr_valid stackOr_summary stackOr_eval
   rep_zero rep_progress)

theorem Plan.run_bind (p : Plan) (g : Summary) (m : Silmaril.Process.Memory) :
    (p.bind g).run m = (p.run m).bind fun (c, t) => (g c).run t :=
  MachineIR.Plan.Integer.Effect.run_bind p g m

end Silmaril.Machine.SQLiteInt
