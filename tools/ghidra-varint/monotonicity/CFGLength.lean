module

public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Thms
public import Silmaril.Machine.Ghidra.Backends.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Monotonicity.CFGLength

def machine : Machine Invocation
  | .length x, s, _, h => ∃ n t, Backends.length x s = .ok (n, t) ∧ h = .ok (n, t)
  | .codec e x, s, l, h => pcode (.codec e x) s l h

theorem certified : Exact machine := by
  intro c s l hc h
  cases c with
  | length x => simp [lower, machine, Backends.length_eq, Short.callSpec, and_assoc]
  | put x => exact pcode_exact (.put x) s l hc h
  | get => exact pcode_exact .get s l hc h

theorem order {d : Domain} {p q : Program Short.Call} (hp : AdmittedOn d p) (hq : AdmittedOn d q) :
    RefinesOn d (runs machine (compile p)) (runs machine (compile q)) ↔
      RefinesOn d (translated p) (translated q) :=
  certified.refinement_iff hp hq

#print axioms order

end Silmaril.Machine.Ghidra.Varint.Monotonicity.CFGLength
