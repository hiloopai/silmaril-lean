module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Assumptions.Defs
public import Silmaril.Logic.Milawa.Level8.Thms
import Silmaril.Proofs.Logic.Milawa.ClauseRewrite.Live.Assumptions

public section

namespace Silmaril.Milawa.ClauseRewrite.Live

open Level8 (Trace)
open Level8.EqTrace (Tree)

theorem Eqdatabase.tryEquiv_rhs {database : Eqdatabase} {term : Term} {iffp : Bool} {tree : Tree}
    (found : database.tryEquiv term iffp = some tree) : tree.ends.rhs = term :=
  Proofs.tryEquiv_rhs found

theorem Eqdatabase.extend_preserves_contradiction {database next : Eqdatabase} {world : World} {term : Term}
    {tree : Tree} (previous : database.contradiction = some tree)
    (extended : database.extend world term = some next) : next.contradiction = some tree :=
  Proofs.extend_preserves_contradiction previous extended

theorem Assumptions.assumeLeft_spec {assms next : Assumptions} {world : World} {term : Term}
    (extended : assms.assumeLeft world term = some next) :
    next.box = Level8.RewriteIf.prepend term assms.box ∧
      assms.database.extend world term = some next.database :=
  Proofs.assumeLeft_spec extended

theorem Assumptions.trace_spec {assms : Assumptions} {term : Term} {iffp : Bool} {trace : Trace}
    (built : assms.trace term iffp = some trace) :
    ∃ tree, assms.database.tryEquiv term iffp = some tree ∧ tree.ends.rhs = term ∧
      trace = .assumptions ⟨assms.box, term, tree.ends.lhs, iffp⟩ tree ∧ trace.forced = [] :=
  Proofs.assumption_trace_spec built

theorem Assumptions.trace_witness {ctx : Context} (live : Level6.SourceContext ctx)
    {assms : Assumptions} {term : Term} {iffp : Bool} {trace : Trace}
    (built : assms.trace term iffp = some trace) (guard : trace.guard ctx = true) :
    ∃ proof, trace.compile ctx [] = some proof ∧ Level1.level.Accepts ctx proof trace.formula :=
  Proofs.assumption_trace_witness live built guard

end Silmaril.Milawa.ClauseRewrite.Live
