module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Uflia.Defs
import Silmaril.Logic.Smt.NelsonOppen.Properties.Syntax.Thms
import Mathlib.Tactic.FinCases
import all Std.Sat.AIG.CNF
import all Std.Sat.CNF.Basic
meta import Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Uflia.Defs

namespace Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Adapter.UfliaExample

open Silmaril.Logic.Institution.Examples
open Silmaril.Logic.Smt Silmaril.Logic.Smt.DPLLT Silmaril.Logic.Smt.DPLLT.Calculus
open Silmaril.Logic.Smt.DPLLT.Clausification Silmaril.Logic.Smt.DPLLT.Clausification.Adapter
open Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.UfliaExample
open Silmaril.Logic.Smt.NelsonOppen Silmaril.Logic.Smt.NelsonOppen.Properties
open Silmaril.Logic.Smt.NelsonOppen.UfliaBridge

private abbrev skel := skeleton refutation

private def originalQuery : Trail skel.atoms :=
  [⟨⟨1, by decide⟩, true⟩, ⟨⟨0, by decide⟩, true⟩]

private def conjunctionQuery : Uflia.Problem RefutationExample.signature :=
  [zeroEq, RefutationExample.assertion]

private theorem originalQuery_toUflia : originalQuery.toUflia = conjunctionQuery := rfl

private abbrev small := purifyProblem (mixedInput [RefutationExample.assertion])
private abbrev full := purifyProblem (mixedInput conjunctionQuery)

-- The variables of the last assertion occupy the first indices in the final scope.
private def includeMixed : ContextMap small.scope full.scope :=
  fun i => ⟨i.castAdd 4, by fin_cases i <;> rfl⟩

private def mapFiber {S : Type} {n m : Nat} {Γ : Fin n → S} {Δ : Fin m → S}
    (f : ContextMap Γ Δ) {s : S} (i : Fiber Γ s) : Fiber Δ s :=
  ⟨(f i.val).val, (f i.val).property.trans i.property⟩

private def restrictArrangement (a : Arrangement full.scope) : Arrangement small.scope := by
  let m : Arrangement.Matrix small.scope := fun p =>
    a.equal (includeMixed p.val.1) (mapFiber includeMixed ⟨p.val.2, p.property.symm⟩)
  refine ⟨m, m.valid_iff.mpr fun s => ?_⟩
  exact ⟨fun i => (a.setoid s).iseqv.refl (mapFiber includeMixed i),
    fun {i j} h => @Equivalence.symm _ _ (a.setoid s).iseqv
      (mapFiber includeMixed i) (mapFiber includeMixed j) h,
    fun {i j k} h h' => @Equivalence.trans _ _ (a.setoid s).iseqv
      (mapFiber includeMixed i) (mapFiber includeMixed j) (mapFiber includeMixed k) h h'⟩

private theorem restrictRealizes {S : Type} {n m : Nat} {Γ : Fin n → S} {Δ : Fin m → S}
    {C : S → Type} (f : ContextMap Γ Δ) (ρ : ∀ i, C (Δ i)) {s : S} (i : Fiber Γ s) :
    fiberValue (restrict f ρ) i = fiberValue ρ (mapFiber f i) := by
  obtain ⟨i, hi⟩ := i
  cases hi
  rfl

private abbrev left := ufLanguage RefutationExample.signature
private abbrev right := builtinLanguage Unit

private theorem restrictSide {L : Language (Uflia.SortCode Unit)}
    {T : Set (FOL.Sentence L.toFOL)} {Φ : List (FOL.Formula L.toFOL small.scope)}
    {Ψ : List (FOL.Formula L.toFOL full.scope)}
    (a : Arrangement full.scope)
    (includes : ∀ φ ∈ Φ, ∃ q : QuantifierFree φ, renameFormula includeMixed φ q ∈ Ψ)
    (sat : SideSat T _ (a.augment Ψ)) : SideSat T _ ((restrictArrangement a).augment Φ) := by
  obtain ⟨M, ρ, hT, holds⟩ := sat
  let _ : DecidableEq L.toFOL.S := inferInstanceAs (DecidableEq (Uflia.SortCode Unit))
  have ha := (Arrangement.holds_formula_iff (Sg := L.toFOL) a).mp (holds _ List.mem_cons_self)
  refine ⟨M, restrict includeMixed ρ, hT, fun φ hφ => ?_⟩
  rcases List.mem_cons.mp hφ with rfl | hφ
  · apply (Arrangement.holds_formula_iff (Sg := L.toFOL) (restrictArrangement a)).mpr
    intro s i j
    have eqI := restrictRealizes (C := fun t => M.carrier t) includeMixed ρ i
    have eqJ := restrictRealizes (C := fun t => M.carrier t) includeMixed ρ j
    exact (ha s (mapFiber includeMixed i) (mapFiber includeMixed j)).trans
      ⟨fun h => eqI.trans (h.trans eqJ.symm), fun h => eqI.symm.trans (h.trans eqJ)⟩
  · obtain ⟨q, hq⟩ := includes φ hφ
    exact (Query.holds_rename ⟨φ, q⟩ includeMixed M ρ).mp (holds _ (List.mem_cons_of_mem _ hq))

private theorem leftIncludes (φ : FOL.Formula left.toFOL small.scope) (h : φ ∈ small.problem.1) :
    ∃ q : QuantifierFree φ, renameFormula includeMixed φ q ∈ full.problem.1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
  change Fin 3 at i
  refine ⟨by fin_cases i <;> trivial, List.mem_iff_get.mpr ⟨⟨i.val + 1, by change _ < 4; omega⟩, ?_⟩⟩
  fin_cases i <;> first | rfl | (
    apply congrArg (FOL.Formula.eq _)
    apply congrArg (EQ.Term.app _)
    funext j
    fin_cases j; rfl)

private theorem rightIncludes (φ : FOL.Formula right.toFOL small.scope) (h : φ ∈ small.problem.2) :
    ∃ q : QuantifierFree φ, renameFormula includeMixed φ q ∈ full.problem.2 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
  change Fin 6 at i
  refine ⟨by fin_cases i <;> trivial, List.mem_iff_get.mpr ⟨⟨i.val + 4, by change _ < 10; omega⟩, ?_⟩⟩
  fin_cases i
  all_goals
    apply congrArg (FOL.Formula.eq _)
    apply congrArg (EQ.Term.app _)
    funext j
    fin_cases j
    all_goals rfl

-- Reuse the mixed fixture's local receipt for the restricted arrangement, then
-- weaken it to the exact two-assertion query that arrives at the oracle.
private def evidence : RefutationExample.ProofEvidence conjunctionQuery := fun a =>
  match RefutationExample.evidence (restrictArrangement a) with
  | none => none
  | some (.inl e) => some (.inl ⟨fun sat => e.down (restrictSide a leftIncludes sat)⟩)
  | some (.inr e) => some (.inr ⟨fun sat => e.down (restrictSide a rightIncludes sat)⟩)

private theorem accepted : checker.check conjunctionQuery evidence = true := by
  apply decide_eq_true
  intro a _
  have supplied := RefutationExample.evidence_isSome (restrictArrangement a)
  unfold evidence
  cases h : RefutationExample.evidence (restrictArrangement a) with
  | none => simp [h] at supplied
  | some e => cases e <;> rfl

private instance {A : Uflia.Signature Unit} {table : AtomMap A} : DecidableEq (Literal table) :=
  fun ⟨i, p⟩ ⟨j, q⟩ =>
  decidable_of_iff (i = j ∧ p = q) (by simp)

private def provide (σ : Trail skel.atoms) : Option (RefutationExample.ProofEvidence σ.toUflia) :=
  if h : σ = originalQuery then some ((congrArg Trail.toUflia h |>.trans originalQuery_toUflia).symm ▸ evidence)
  else none

private def checkedOracle : Oracle refutation :=
  TheoryOracle.ofUfliaRefutations (atoms := skel.atoms) checker provide

-- The cache uses an opaque hash. Inspect observable AIG fields using cache soundness,
-- then reduce the Tseitin and search steps on those fields.
namespace BooleanSearch

open Std.Sat (AIG)
open Std.Sat.AIG

private theorem cacheMiss {ds : Array (Decl Nat)} (cache : Cache Nat ds)
    (d : Decl Nat) (absent : d ∉ ds) : cache.get? d = none := by
  cases h : cache.get? d with
  | none => rfl
  | some hit => exact False.elim (absent (hit.hvalid ▸ Array.getElem_mem hit.hbound))

private theorem atomShape {ds : Array (Decl Nat)} (g : AIG Nat) (h : g.decls = ds) (n : Nat)
    (absent : Decl.atom n ∉ ds) :
    (g.mkAtomCached n).aig.decls = ds.push (.atom n) ∧
      (g.mkAtomCached n).ref.gate = ds.size ∧ (g.mkAtomCached n).ref.invert = false := by
  subst ds
  have miss := cacheMiss g.cache (.atom n) absent
  cases g with
  | mk ds c dag hz hc =>
    change c.get? (.atom n) = none at miss
    simp only [AIG.mkAtomCached]
    split <;> simp_all

private abbrev a0 := (AIG.empty : AIG Nat).mkAtomCached 0
private abbrev a1 := a0.aig.mkAtomCached 1
private theorem a0shape :
    a0.aig.decls = #[.false, .atom 0] ∧ a0.ref.gate = 1 ∧ a0.ref.invert = false :=
  atomShape _ rfl _ (by simp [AIG.empty])

private theorem a1shape :
    a1.aig.decls = #[.false, .atom 0, .atom 1] ∧ a1.ref.gate = 2 ∧ a1.ref.invert = false :=
  atomShape _ a0shape.1 _ (by simp)

private abbrev and01 := a1.aig.mkAndCached
  ⟨a0.ref.cast (LawfulOperator.le_size (f := AIG.mkAtomCached) ..), a1.ref⟩

private abbrev inputNodes : Array (Decl Nat) := #[.false, .atom 0, .atom 1]
private abbrev conjunctionNode : Decl Nat := .gate (.mk 1 false) (.mk 2 false)
private abbrev nodes : Array (Decl Nat) := inputNodes.push conjunctionNode

private theorem andShape (g : AIG Nat) (h : g.decls = inputNodes) (x y : Ref g)
    (hx : x.gate = 1 ∧ x.invert = false) (hy : y.gate = 2 ∧ y.invert = false) :
    (g.mkAndCached ⟨x, y⟩).aig.decls = nodes ∧
      (g.mkAndCached ⟨x, y⟩).ref.gate = 3 ∧ (g.mkAndCached ⟨x, y⟩).ref.invert = false := by
  cases g with
  | mk ds c dag hz hc =>
    change ds = inputNodes at h
    subst ds
    cases x with
    | mk x xn hx' =>
      cases y with
      | mk y yn hy' =>
        obtain ⟨rfl, rfl⟩ := hx
        obtain ⟨rfl, rfl⟩ := hy
        have miss := cacheMiss c conjunctionNode (by simp [conjunctionNode])
        simp [AIG.mkAndCached, AIG.mkGateCached, AIG.mkGateCached.go, AIG.getConstant]
        split <;> simp_all [conjunctionNode]

private theorem bothShape :
    and01.aig.decls = nodes ∧ and01.ref.gate = 3 ∧ and01.ref.invert = false :=
  andShape _ a1shape.1 _ _ a0shape.2 a1shape.2

private theorem andTrue (g : AIG Nat) (h : g.decls = nodes) (x : Ref g)
    (hx : x.gate = 3 ∧ x.invert = false) :
    g.mkAndCached ⟨x, g.mkConstCached true⟩ = ⟨g, x⟩ := by
  cases g with
  | mk ds c dag hz hc =>
    change ds = nodes at h
    subst ds
    cases x with
    | mk x xn hx' =>
      obtain ⟨rfl, rfl⟩ := hx
      have miss := cacheMiss c (.gate (.mk 0 true) (.mk 3 false)) (by simp [conjunctionNode, Fanin.mk])
      simp [AIG.mkAndCached, AIG.mkGateCached, AIG.mkGateCached.go, AIG.getConstant,
        AIG.mkConstCached]
      split <;> simp_all

private theorem entryShape : skel.entry = and01 := by
  have inv (x : Ref and01.aig) : x.not.not = x := by
    cases x
    simp [Ref.not, Ref.flip]
  change and01.aig.mkAndCached ⟨and01.ref.not.not, and01.aig.mkConstCached true⟩ = and01
  rw [inv, andTrue _ bothShape.1 _ bothShape.2]

private theorem skelShape :
    skel.entry.aig.decls = nodes ∧ skel.entry.ref.gate = 3 ∧ skel.entry.ref.invert = false :=
  entryShape.symm ▸ bothShape

private abbrev concrete (cache : Cache Nat nodes) : Skeleton RefutationExample.signature :=
  ⟨skel.atoms, ⟨⟨nodes, cache, skelShape.1 ▸ skel.entry.aig.hdag, by decide, rfl⟩,
    ⟨3, false, by change 3 < nodes.size; decide⟩⟩⟩

private theorem concrete_eq : ∃ cache, skel = concrete cache := by
  have shape := skelShape
  change ∃ cache, (⟨skel.atoms, skel.entry⟩ : Skeleton _) = concrete cache
  generalize skel.entry = e at shape ⊢
  rcases e with ⟨⟨ds, cache, dag, hz, hc⟩, ⟨i, inv, hi⟩⟩
  obtain ⟨hs, rfl, rfl⟩ := shape
  change ds = nodes at hs
  subst ds
  exact ⟨cache, rfl⟩

private theorem generatedCnf (cache : Cache Nat nodes) :
    (concrete cache).cnf = [[-6, 1], [-6, 2], [6, -1, -2], [6]] := by cbv

private theorem three (cache : Cache Nat nodes) :
    (atoms (concrete cache)).formulas.size = 3 := by
  simp only [atoms, Array.size_map, variableTable, generatedCnf]
  decide

variable (cache : Cache Nat nodes)

private def gatePos : Literal (atoms (concrete cache)) := ⟨⟨2, by rw [three]; decide⟩, true⟩
private def mixedPos : Literal (atoms (concrete cache)) := ⟨⟨0, by rw [three]; decide⟩, true⟩
private def zeroPos : Literal (atoms (concrete cache)) := ⟨⟨1, by rw [three]; decide⟩, true⟩
private abbrev leaf := [zeroPos cache, mixedPos cache, gatePos cache]

private abbrev clauses :=
  [[opposite (gatePos cache), mixedPos cache],
   [opposite (gatePos cache), zeroPos cache],
   [gatePos cache, opposite (mixedPos cache), opposite (zeroPos cache)],
   [gatePos cache]]

private theorem problem_eq : problem (concrete cache) = clauses cache := by cbv

private theorem stepGate : Search.step (clauses cache) [] =
    .unit [gatePos cache] (gatePos cache) (by simp) (by cbv) := rfl

private theorem stepMixed : Search.step (clauses cache) [gatePos cache] =
    .unit [opposite (gatePos cache), mixedPos cache] (mixedPos cache) (by simp) (by cbv) := rfl

private theorem stepZero : Search.step (clauses cache) [mixedPos cache, gatePos cache] =
    .unit [opposite (gatePos cache), zeroPos cache] (zeroPos cache) (by simp) (by cbv) := rfl

private theorem leafTotal : Total (leaf cache) := by
  intro i
  have hi : i.val < 3 := three cache ▸ i.isLt
  have cases : i = (mixedPos cache).atom ∨ i = (zeroPos cache).atom ∨ i = (gatePos cache).atom := by
    have hCases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hCases with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases cases with rfl | rfl | rfl <;> exact of_decide_eq_false (by cbv)

private theorem leafClear : ∀ C ∈ clauses cache, ¬ Falsifies (leaf cache) C := by
  have h : ¬ ∃ C ∈ clauses cache, Falsifies (leaf cache) C := of_decide_eq_false (by cbv)
  exact fun C hm hf => h ⟨C, hm, hf⟩

private theorem stepLeaf : Search.step (clauses cache) (leaf cache) =
    .leaf (leafTotal cache) (leafClear cache) := by
  have noFresh : Search.freshAtoms (leaf cache) = [] := by
    apply List.filter_eq_nil_iff.mpr
    exact fun i _ h => leafTotal cache i (of_decide_eq_true h)
  simp only [Search.step]
  split
  · next C hit =>
    have falsified := List.find?_some hit
    exact (leafClear cache C (List.mem_of_find?_eq_some hit) (of_decide_eq_true falsified)).elim
  · split
    · next s hit =>
      change (none : Option (Search.Step (clauses cache) (leaf cache))) = some s at hit
      contradiction
    · split <;> simp_all

private theorem projected : projectQuery (concrete cache) (leaf cache) = originalQuery := by cbv

private def outcome {table : AtomMap (signature RefutationExample.signature)}
    {oracle : TheoryOracle table} {F : Problem table}
    (answer : Option (CheckedResult oracle F [])) : Option Bool :=
  answer.map (fun a => match a.val with | .sat _ => true | .unsat => false)

private def certificateVerdict {A : Uflia.Signature Unit} {T : Set (Uflia.room A).Sen}
    (answer : Option ((Uflia.room A).Certificate T)) : Option Bool :=
  answer.map fun
    | .sat .. => true
    | .unsat .. => false

private theorem atLeaf (oracle : TheoryOracle skel.atoms) :
    outcome (run (concrete cache) oracle) = certificateVerdict (oracle originalQuery) := by
  unfold run
  rw [problem_eq]
  unfold outcome Search.solve
  rw [Search.searchFrom.eq_def]
  simp only [stepGate]
  rw [Search.searchFrom.eq_def]
  simp only [stepMixed]
  rw [Search.searchFrom.eq_def]
  simp only [stepZero]
  rw [Search.searchFrom.eq_def]
  simp only [stepLeaf]
  have distinct : ((leaf cache).map (·.atom)).Nodup := of_decide_eq_true (by cbv)
  have liftedVerdict : certificateVerdict (liftOracle (concrete cache) oracle (leaf cache)) =
      certificateVerdict (oracle (projectQuery (concrete cache) (leaf cache))) := by
    simp only [liftOracle, dite_eq_left distinct]
    cases oracle (projectQuery (concrete cache) (leaf cache)) with
    | none => rfl
    | some certificate => cases certificate <;> rfl
  have originalVerdict := congrArg (fun trail => certificateVerdict (oracle trail)) (projected cache)
  refine Eq.trans ?_ (liftedVerdict.trans originalVerdict)
  split <;> rename_i h <;> exact (congrArg certificateVerdict h).symm

theorem verdict_at_query (oracle : Oracle refutation) :
    verdict (solve refutation none oracle) = certificateVerdict (oracle originalQuery) := by
  have fromRun : verdict (solve refutation none oracle) = outcome (run skel oracle) := by
    unfold verdict solve outcome
    cases run skel oracle with
    | none => rfl
    | some answer => rcases answer with ⟨value, proof⟩; cases value <;> rfl
  rw [fromRun]
  obtain ⟨cache, h⟩ := concrete_eq
  let erased (e : AIG.Entrypoint Nat) : Option Bool :=
    outcome (run (⟨skel.atoms, e⟩ : Skeleton RefutationExample.signature) oracle)
  have he : skel.entry = (concrete cache).entry := congrArg Skeleton.entry h
  have hv := congrArg erased he
  change outcome (run skel oracle) = outcome (run (concrete cache) oracle) at hv
  exact hv.trans (atLeaf cache oracle)

end BooleanSearch

-- The relaxed CNF has a model and contains a Tseitin variable besides the two source atoms.
#guard skel.cnf.eval (fun _ => true)
#guard variableTable skel == [1, 2, 6]
#guard (Arrangement.pairs full.scope).length == 80

private theorem receipt : checkedOracle.Refutes originalQuery := by
  have supplied : provide originalQuery = some (show RefutationExample.ProofEvidence
      originalQuery.toUflia from evidence) := by simp [provide]
  exact TheoryOracle.ofUfliaRefutations_refutes supplied accepted

-- Exercise the actual runner with a receipt available only on the exact original trail.
-- The proof is erased, so this guard checks the projection without enumerating arrangements.
private def queryRegressionOracle : Oracle refutation := fun σ =>
  if h : σ = originalQuery then some (.unsat (by
    subst σ
    obtain ⟨refutes, _⟩ := receipt
    exact refutes))
  else none

#guard verdict (solve refutation none queryRegressionOracle) == some false

public theorem entails : (Uflia.room RefutationExample.signature).Entails (sourceTheory []) goal := by
  obtain ⟨_, accepted⟩ := receipt
  have result : verdict (solve refutation none checkedOracle) = some false := by
    rw [BooleanSearch.verdict_at_query, accepted]
    rfl
  have proved : (proveEntailment [] goal none checkedOracle).isSome = true := by
    unfold proveEntailment
    cases h : solve refutation none checkedOracle with
    | none => simp [verdict, h] at result
    | some answer => cases answer <;> simp_all [verdict]
  exact ((proveEntailment [] goal none checkedOracle).get proved).down

public theorem missingReceipt_unknown : solve refutation none missingOracle = none := by
  have result : verdict (solve refutation none missingOracle) = none := BooleanSearch.verdict_at_query missingOracle
  cases h : solve refutation none missingOracle with
  | none => rfl
  | some answer => cases answer <;> simp [verdict, h] at result

#guard (solve refutation none missingOracle).isNone

end Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Adapter.UfliaExample
