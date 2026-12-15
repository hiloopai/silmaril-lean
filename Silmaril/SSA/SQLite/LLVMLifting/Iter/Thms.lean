module

public import Silmaril.SSA.SQLite.LLVMLifting.Iter.Defs
public import Silmaril.SSA.SQLite.LLVMLifting.Thms

public section

namespace Silmaril.SSA.SQLite.LLVMLifting

open SimpleProfiles (Grants Heap Span)

/-- Compile once, then rewrite each defined execution under its own bounds,
permissions, initial bytes and call handler. -/
theorem Program.correct {b : Body} {env : CallsABI.Env} (p : Program b env)
    (a : b.sig.Args) (src dst : Span) (safe : b.Safe src dst a) (g : Grants)
    (h : Heap) {W E : Type} (m : CallsABI.Model W E) :
    b.eval src dst g h m a = b.kind.observe g h m (p.target.tree a) := by
  rw [p.agrees]
  exact b.lower_correct env p.permit a src dst safe g h m

end Silmaril.SSA.SQLite.LLVMLifting
