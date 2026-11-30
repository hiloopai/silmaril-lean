module

public import Silmaril.Logic.Milawa.Indexed.Defs
import Std.Data.HashMap.Lemmas

public section

namespace Silmaril.Milawa.Proofs

theorem indexArity_lookup (table : ArityTable) (name : String) :
    (indexArities table)[name]? = table.lookup name := by
  induction table with
  | nil => simp [indexArities]
  | cons entry tail ih =>
    rcases entry with ⟨key, value⟩
    simp only [indexArities, List.foldr_cons, Std.HashMap.getElem?_insert,
      List.lookup_cons] at *
    by_cases equal : name = key
    · simp [equal]
    · simp [beq_false_of_ne equal, beq_false_of_ne (Ne.symm equal), ih]

end Silmaril.Milawa.Proofs
