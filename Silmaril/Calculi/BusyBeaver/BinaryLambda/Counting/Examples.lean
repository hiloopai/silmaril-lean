module

import Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Thms

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting

attribute [local cbv_eval] count_zero count_one count_succ_succ
  countAll_zero countAll_one countAll_succ_succ

-- Grygiel and Lescanne, §§4–5. Both sequences start at bit length zero.
example : (List.range 20).map (count 0) =
    [0, 0, 0, 0, 1, 0, 1, 1, 2, 1, 6, 5, 13, 14, 37, 44, 101, 134, 298, 431] := by cbv

example : (List.range 20).map countAll =
    [0, 0, 1, 1, 2, 2, 4, 5, 10, 14, 27, 41, 78, 126, 237, 399, 745, 1292, 2404, 4259] := by cbv

-- A three-bit variable needs two outer binders.
example : (List.range 3).map (fun m => count m 3) = [0, 0, 1] := by cbv

-- Applying the four-bit identity to itself gives a ten-bit closed term.
example : Term.app (Term.lam (Term.var 0)) (Term.lam (Term.var 0)) ∈ terms 0 10 := by
  rw [mem_terms_iff]
  decide

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting
