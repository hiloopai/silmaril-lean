module
public import Silmaril.Formats.Lemon.Table.Construction.Actions.Defs
import Silmaril.Proofs.Formats.Lemon.Construction.Actions

namespace Silmaril.Formats.Lemon.Table.Construction.Actions

public theorem rows_at (w : ActionWitness) (state : Nat) :
    w.rows[state]? = if state < w.rowCount then
      some ((w.rowAt state).map (·.cells) |>.getD []) else none :=
  Proofs.Formats.Lemon.Construction.Actions.rows_at w state

/-- Coverage includes every state and key, including keys omitted from the sparse rows. -/
public theorem exact_of_checks {g : Grammar} {lr : Witness} {graph : Propagation.Witness}
    {w : ActionWitness} (header : checkHeader g lr w = true)
    (rows : checkRows g lr graph w 0 lr.rowCount = true) : Exact g lr graph w :=
  Proofs.Formats.Lemon.Construction.Actions.exact_of_checks header rows

public theorem survivors_exact (g : Grammar) (key : Key) (pending : List Candidate)
    (actions : List Action) :
    survivors g key pending = actions ↔ Resolution (tokenPriority g key) pending actions :=
  Proofs.Formats.Lemon.Construction.Actions.survivors_exact g key pending actions

public theorem shift_candidate {row : Row} {key : Key} {target : Nat} :
    (key, .shift target) ∈ shiftCandidates row ↔
      ∃ slot, (slot, target) ∈ row.edges ∧ key ∈ shiftKeys slot :=
  Proofs.Formats.Lemon.Construction.Actions.shift_candidate

public theorem accept_candidate {g : Grammar} {lr : Witness} {state : Nat} {key : Key} :
    (key, .accept) ∈ acceptCandidates g lr state ↔
      state = lr.initial ∧ key = .nonterminal g.start :=
  Proofs.Formats.Lemon.Construction.Actions.accept_candidate

public theorem reduction_candidate {g : Grammar} {lr : Witness} {graph : Propagation.Witness}
    {first : First.Witness}
    (lookahead : ∀ a bit, graph.contains a bit = true ↔ Lookahead.Derives g lr first a bit)
    {state : Nat} {row : Row} {key : Key} {rule : RuleId} {priority : Option Priority} :
    (key, .reduce rule priority) ∈ reductionCandidates g lr graph state row ↔
      ∃ (index bit : Nat) (item : Dotted) (p : Production),
        (row.items lr)[index]? = some item ∧ item.production g = some p ∧
        item.dot = p.rhs.size ∧ p.id = rule ∧
        p.precedenceToken.bind (fun token => g.priorities.lookup token) = priority ∧
        (terminalKeys g)[bit]? = some key ∧ Lookahead.Derives g lr first ⟨state, index⟩ bit :=
  Proofs.Formats.Lemon.Construction.Actions.reduction_candidate lookahead

public theorem complete_occurrence_order {g : Grammar} {a b : Dotted} {p q : Production}
    (order : (g.rules.toList.map (·.id.occurrence)).Pairwise (· < ·))
    (positions : a.lt b = true)
    (ap : a.production g = some p) (bp : b.production g = some q)
    (adot : a.dot = p.rhs.size) (bdot : b.dot = q.rhs.size) :
    p.id.occurrence < q.id.occurrence :=
  Proofs.Formats.Lemon.Construction.Actions.complete_occurrence_order order positions ap bp adot bdot

public theorem checkRows_append {g : Grammar} {lr : Witness} {graph : Propagation.Witness}
    {w : ActionWitness} {start left right : Nat}
    (first : checkRows g lr graph w start left = true)
    (last : checkRows g lr graph w (start + left) right = true) :
    checkRows g lr graph w start (left + right) = true :=
  Proofs.Formats.Lemon.Construction.Actions.checkRows_append first last

end Silmaril.Formats.Lemon.Table.Construction.Actions
