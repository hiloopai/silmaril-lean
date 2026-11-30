module
public import Silmaril.Formats.Lemon.Table.Construction.Lookahead.Defs
public import Silmaril.Formats.Lemon.Table.Construction.First.Thms
public import Silmaril.Formats.Lemon.Table.Construction.Propagation.Thms
public import Silmaril.Formats.Lemon.Table.Construction.Witness.Thms

namespace Silmaril.Proofs.Formats.Lemon.Construction.Lookahead

open Silmaril.Formats.Lemon.Table
open Silmaril.Formats.Lemon.Table.Construction
open Silmaril.Formats.Lemon.Table.Construction.Lookahead
open Propagation (Address)

private theorem firstNames_exact (first : First.Witness) (rhs : List Slot) (name : String) :
    name ∈ firstNames first rhs ↔ First.firstSuffix first rhs name = true := by
  simp only [firstNames, First.firstSuffix, List.mem_flatMap, List.any_eq_true]
  refine exists_congr (fun slot => and_congr_right (fun _ => ?_))
  cases slot <;> simp [First.Witness.first, First.Witness.tokenFact]

private theorem tokenMask_bit (g : Grammar) (name : String) (bit : Nat) :
    (tokenMask g name).testBit bit = true ↔ tokenIndex g name = some bit := by
  cases hi : tokenIndex g name <;> simp [tokenMask, hi, Nat.testBit_two_pow]

private theorem pack_bit (g : Grammar) (names : List String) (bit : Nat) :
    (pack g names).testBit bit = true ↔ ∃ name ∈ names, tokenIndex g name = some bit := by
  induction names with
  | nil => simp [pack]
  | cons name rest ih => simp [pack, Nat.testBit_or, tokenMask_bit, ih]

public theorem suffix_source_facts {g : Grammar} {first : First.Witness}
    (exact : First.Exact g first) {i : Dotted} {rule : Production} {name : String}
    (atRule : i.production g = some rule) (atSlot : rule.rhs[i.dot]? = some (.nonterminal name)) :
    ∃ suffix, suffixOf g first i = some suffix ∧
      (suffix.nullable = true ↔ First.NullableSuffix g (rule.rhs.toList.drop (i.dot + 1))) ∧
      ∀ bit, suffix.seeds.testBit bit = true ↔ ∃ token, tokenIndex g token = some bit ∧
        First.DerivesSuffix g (rule.rhs.toList.drop (i.dot + 1)) token := by
  let rhs := rule.rhs.toList.drop (i.dot + 1)
  refine ⟨⟨First.nullableSuffix first rhs, pack g (firstNames first rhs)⟩,
    by simp [suffixOf, atRule, atSlot, rhs], First.nullableSuffix_exact exact rhs, ?_⟩
  intro bit
  simp only [pack_bit, firstNames_exact, First.firstSuffix_exact exact]
  exact exists_congr (fun _ => and_comm)

private theorem items_eq {g : Grammar} {lr : Witness} {first : First.Witness} {cache : Index}
    (checked : checkItems g lr first cache 0 lr.rowCount = true) (state : Nat) :
    (cache.tables lr.rowCount g.rules.size).itemsAt state = (sourceTables g lr first).itemsAt state := by
  by_cases h : state < lr.rowCount
  · exact of_decide_eq_true (List.all_eq_true.mp checked state
      (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa⟩))
  · simp [Index.tables, sourceTables, Witness.rowAt, h]

private theorem suffix_eq {g : Grammar} {first : First.Witness} {cache : Index}
    (checked : checkSuffixes g first cache 0 g.rules.size = true) (count : Nat) (i : Dotted) :
    (cache.tables count g.rules.size).suffixAt i = suffixOf g first i := by
  by_cases h : i.rule < g.rules.size
  · have test := List.all_eq_true.mp checked i.rule
      (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa⟩)
    cases rp : g.rules[i.rule]? with
    | none => simp [rp] at test
    | some p =>
      have hcache := of_decide_eq_true (by simpa only [rp, Option.any_some] using test :
        decide (cache.suffixes[i.rule]? = some
          ((List.range p.rhs.size).toArray.map (fun dot => suffixOf g first ⟨i.rule, dot⟩))) = true)
      simp only [Index.tables, h, ↓reduceIte, hcache, Option.bind_some,
        Array.getElem?_map, List.getElem?_toArray]
      by_cases hd : i.dot < p.rhs.size
      · simp [List.getElem?_range hd]
      · have ho : p.rhs[i.dot]? = none := by simp [hd]
        have noRange : (List.range p.rhs.size)[i.dot]? = none :=
          List.getElem?_eq_none (by simpa only [List.length_range] using Nat.le_of_not_gt hd)
        simp [noRange, suffixOf, Dotted.production, rp, ho]
  · simp [Index.tables, h, suffixOf, Dotted.production]

private theorem tables_eq {g : Grammar} {lr : Witness} {first : First.Witness} {cache : Index}
    (items : checkItems g lr first cache 0 lr.rowCount = true)
    (suffixes : checkSuffixes g first cache 0 g.rules.size = true) :
    cache.tables lr.rowCount g.rules.size = sourceTables g lr first := by
  exact congr (congrArg Tables.mk (funext (items_eq items)))
    (funext (suffix_eq suffixes lr.rowCount))

private def Linked (lr : Witness) (tables : Tables) (graph : Propagation.Witness)
    (a : Address) : Prop :=
  match graph.nodeAt a, factsAt lr tables a with
  | some node, some facts => facts.1 = node.seeds ∧ ∀ b, b ∈ facts.2 ↔ b ∈ node.edges
  | none, none => True
  | _, _ => False

private theorem link_test {lr : Witness} {tables : Tables} {a : Address}
    {node : Propagation.Node} (test : checkLink lr tables a node = true) :
    ∃ facts, factsAt lr tables a = some facts ∧
      facts.1 = node.seeds ∧ ∀ b, b ∈ facts.2 ↔ b ∈ node.edges := by
  cases h : factsAt lr tables a with
  | none => simp [checkLink, h] at test
  | some facts =>
    obtain ⟨seeds, edges⟩ := facts
    simp only [checkLink, h, Option.any_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.any_eq_true, decide_eq_true_eq] at test
    refine ⟨(seeds, edges), rfl, test.1.1, fun b => ⟨?_, ?_⟩⟩
    · intro mem
      obtain ⟨_, edge, rfl⟩ := test.1.2 b mem
      exact edge
    · intro mem
      obtain ⟨_, edge, rfl⟩ := test.2 b mem
      exact edge

private theorem linked_of_checks {g : Grammar} {lr : Witness} {first : First.Witness}
    {graph : Propagation.Witness} (size : graph.rowCount = lr.rowCount)
    (checked : checkLinks lr (sourceTables g lr first) graph 0 graph.rowCount = true)
    (a : Address) : Linked lr (sourceTables g lr first) graph a := by
  obtain ⟨state, item⟩ := a
  by_cases bound : state < graph.rowCount
  · have rowTest := List.all_eq_true.mp checked state
      (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa⟩)
    cases hr : lr.rowAt state with
    | none => simp [sourceTables, hr] at rowTest
    | some row =>
      let items := ((row.items lr).map (itemInfo g)).toArray
      have expected : (sourceTables g lr first).itemsAt state = some items := by
        simp [sourceTables, hr, items]
      cases hg : graph.rowAt state with
      | none => simp [expected, hg] at rowTest
      | some nodes =>
        simp only [expected, hg, Option.any_some, Bool.and_eq_true, beq_iff_eq] at rowTest
        by_cases hi : item < nodes.size
        · have found : graph.nodeAt ⟨state, item⟩ = some nodes[item] := by
            simp [Propagation.Witness.nodeAt, hg, getElem?_pos, hi]
          have test := List.all_eq_true.mp rowTest.2 item (List.mem_range.mpr hi)
          simp only [getElem?_pos nodes item hi, Option.any_some] at test
          obtain ⟨facts, h, seeds, edges⟩ := link_test test
          simp [Linked, found, h, seeds, edges]
        · have hitem : items[item]? = none := by
            simp [rowTest.1, Nat.le_of_not_gt hi]
          have hnode : nodes[item]? = none := by
            simp [Nat.le_of_not_gt hi]
          simp [Linked, factsAt, Propagation.Witness.nodeAt, hr, hg, expected, hitem, hnode]
  · have lrBound : ¬state < lr.rowCount := size ▸ bound
    simp [Linked, factsAt, Propagation.Witness.nodeAt, Propagation.Witness.rowAt,
      Witness.rowAt, bound, lrBound]

private theorem derives_iff {g : Grammar} {lr : Witness} {first : First.Witness}
    {graph : Propagation.Witness}
    (linked : ∀ a, Linked lr (sourceTables g lr first) graph a) (a : Address) (bit : Nat) :
    Propagation.Derives graph a bit ↔ Derives g lr first a bit := by
  constructor
  · intro proof
    induction proof with
    | @seed loc node token atNode hit =>
      have h := linked loc
      cases atFacts : factsAt lr (sourceTables g lr first) loc with
      | none => simp [Linked, atNode, atFacts] at h
      | some facts =>
        simp only [Linked, atNode, atFacts] at h
        exact .seed atFacts (h.1.symm ▸ hit)
    | @step source _ node _ atNode edge _ ih =>
      have h := linked source
      cases atFacts : factsAt lr (sourceTables g lr first) source with
      | none => simp [Linked, atNode, atFacts] at h
      | some facts =>
        simp only [Linked, atNode, atFacts] at h
        exact .step atFacts ((h.2 _).mpr edge) ih
  · intro proof
    induction proof with
    | @seed loc facts token atFacts hit =>
      have h := linked loc
      cases atNode : graph.nodeAt loc with
      | none => simp [Linked, atNode, atFacts] at h
      | some node =>
        simp only [Linked, atNode, atFacts] at h
        exact .seed atNode (h.1 ▸ hit)
    | @step source _ facts _ atFacts edge _ ih =>
      have h := linked source
      cases atNode : graph.nodeAt source with
      | none => simp [Linked, atNode, atFacts] at h
      | some node =>
        simp only [Linked, atNode, atFacts] at h
        exact .step atNode ((h.2 _).mp edge) ih

public theorem exact_of_checks {g : Grammar} {lr : Witness} {first : First.Witness} {cache : Index}
    {graph : Propagation.Witness} (size : graph.rowCount = lr.rowCount)
    (items : checkItems g lr first cache 0 lr.rowCount = true)
    (suffixes : checkSuffixes g first cache 0 g.rules.size = true)
    (links : checkLinks lr (cache.tables lr.rowCount g.rules.size) graph 0 graph.rowCount = true)
    (propagation : Propagation.checkRows graph 0 graph.rowCount = true) (a : Address) (bit : Nat) :
    graph.contains a bit = true ↔ Derives g lr first a bit := by
  rw [tables_eq items suffixes] at links
  exact (Propagation.exact_of_checks propagation a bit).trans
    (derives_iff (linked_of_checks size links) a bit)

public theorem checkItems_append {g : Grammar} {lr : Witness} {first : First.Witness}
    {cache : Index} {start left right : Nat}
    (firstPart : checkItems g lr first cache start left = true)
    (lastPart : checkItems g lr first cache (start + left) right = true) :
    checkItems g lr first cache start (left + right) = true := by
  unfold checkItems at *
  rw [← List.range'_append_1, List.all_append, firstPart, lastPart]
  rfl

public theorem checkSuffixes_append {g : Grammar} {first : First.Witness}
    {cache : Index} {start left right : Nat}
    (firstPart : checkSuffixes g first cache start left = true)
    (lastPart : checkSuffixes g first cache (start + left) right = true) :
    checkSuffixes g first cache start (left + right) = true := by
  unfold checkSuffixes at *
  rw [← List.range'_append_1, List.all_append, firstPart, lastPart]
  rfl

public theorem checkLinks_append {lr : Witness} {tables : Tables}
    {graph : Propagation.Witness} {start left right : Nat}
    (firstPart : checkLinks lr tables graph start left = true)
    (lastPart : checkLinks lr tables graph (start + left) right = true) :
    checkLinks lr tables graph start (left + right) = true := by
  unfold checkLinks at *
  rw [← List.range'_append_1, List.all_append, firstPart, lastPart]
  rfl

end Silmaril.Proofs.Formats.Lemon.Construction.Lookahead
