module

public import Silmaril.Machine.MemInterface.Supported.Defs

public section

namespace Silmaril.Proofs.Machine.MemInterface.Supported

open Silmaril.Machine.MemInterface Supported V2.Free V2.StepCat

theorem run_translate {I J : Interface} {A : Type} (f : Interface.Hom I J)
    {M : StepModel I} {N : StepModel J} (π : StepHom (restrict f N) M)
    (p : FreeI I A) (s : N.State) :
    run M p (π.fn s) = Prod.map id π.fn (run N (translate f p) s) := by
  induction p generalizing s with
  | ret => rfl
  | request c k ih =>
    change run M (k (M.step (π.fn s) c).1) (M.step (π.fn s) c).2 = _
    rw [π.comm s c]
    exact ih (f.replyMap c (N.step s (f.cmdMap c)).1) (N.step s (f.cmdMap c)).2

end Silmaril.Proofs.Machine.MemInterface.Supported
