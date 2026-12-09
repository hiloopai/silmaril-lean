module

public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Thms
public import Silmaril.Machine.Ghidra.Backends.Codec.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Monotonicity.CFGCodec

/-- Compare the complete checked API, including first faults. -/
def machine : Machine Invocation
  | .length x, s, l, h => pcode (.length x) s l h
  | .codec e x, s, l, h =>
    ∃ fuel, Backends.Codec.runChecked Codec.code e l x s fuel = h ∧ h ≠ .error .exhausted

theorem projection (i : Invocation) (s : Codec.State) (l : Codec.Layout) (h : Reply) :
    machine i s l h ↔ pcode i s l h := by
  cases i <;> simp only [machine, pcode, Backends.Codec.runChecked_eq]

theorem certified : Exact machine :=
  fun c s l hc h => (projection (lower c) s l h).trans (pcode_exact c s l hc h)

theorem order {d : Domain} {p q : Program Short.Call} (hp : AdmittedOn d p) (hq : AdmittedOn d q) :
    RefinesOn d (runs machine (compile p)) (runs machine (compile q)) ↔
      RefinesOn d (translated p) (translated q) :=
  certified.refinement_iff hp hq

#print axioms projection
#print axioms order

end Silmaril.Machine.Ghidra.Varint.Monotonicity.CFGCodec
