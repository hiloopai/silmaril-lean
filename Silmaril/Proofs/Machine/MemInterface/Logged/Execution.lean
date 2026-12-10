module

public import Silmaril.Machine.MemInterface.Logged.Defs

public section

namespace Silmaril.Proofs.Machine.MemInterface.Logged

open Silmaril.Machine Silmaril.Machine.MemInterface
open Silmaril.Machine.MemInterface.Logged V2.Free V2.StepCat Supported

variable {I : Interface} {A : Type}

theorem run_append (H : StepModel I) (p : FreeI I A) (s : H.State)
    (xs ys : List (Exchange I)) :
    (run (instrument H) p (s, xs ++ ys)).2.2 =
      xs ++ (run (instrument H) p (s, ys)).2.2 := by
  induction p generalizing s ys with
  | ret => rfl
  | request c k ih =>
    let z := H.step s c
    change (run (instrument H) (k z.1) (z.2, (xs ++ ys) ++ [⟨c, z.1⟩])).2.2 = _
    rw [List.append_assoc]
    exact ih z.1 z.2 (ys ++ [⟨c, z.1⟩])

open Interleaving

theorem runs_map {Tid S T : Type} [DecidableEq Tid]
    {H : Handler I Tid S} {K : Handler I Tid T} (f : S → T)
    (h : ∀ t c s r s', H t c s r s' → K t c (f s) r (f s'))
    {x y : (Tid → FreeI I A) × S} {es}
    (path : Trace.Runs (Step H) x es y) :
    Trace.Runs (Step K) (x.1, f x.2) es (y.1, f y.2) := by
  induction path with
  | refl => exact .refl _
  | cons step _ ih =>
    cases step with
    | reply pending ans => exact .cons (.reply pending (h _ _ _ _ _ ans)) ih

end Silmaril.Proofs.Machine.MemInterface.Logged
