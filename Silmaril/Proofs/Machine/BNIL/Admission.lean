module

public import Silmaril.Machine.BNIL.VeIRTranslate
public import Silmaril.Proofs.Machine.BNIL.VeIRSound

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL.VeIR.Plan
open Silmaril.Machine.BNIL.VeIRCore
open VeIRSound

/-- The separator before the decimal suffix cannot occur in that suffix,
    even when labels themselves contain arbitrary underscores and digits. -/
private theorem tmp_label {a b : String} {i j : Nat} (eq : tmp a i = tmp b j) : a = b := by
  let strip := fun (s : String) => s.toList.reverse.dropWhile Char.isDigit
  have recover (label : String) (n : Nat) :
      strip (tmp label n) = ("_".toList.reverse ++ ("%v" ++ label).toList.reverse) := by
    have digits (c : Char) (hc : c ∈ n.repr.toList.reverse) : c.isDigit := by
      rw [List.mem_reverse, Nat.toList_repr] at hc
      exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    change ((("%v" ++ label ++ "_") ++ n.repr).toList.reverse.dropWhile Char.isDigit) = _
    rw [String.toList_append, List.reverse_append, List.dropWhile_append_of_pos digits,
      String.toList_append, List.reverse_append]
    exact List.dropWhile_cons_of_neg (by decide : ¬ '_'.isDigit = true)
  have stripped := congrArg strip eq
  rw [recover, recover, List.append_right_inj, List.reverse_inj, String.toList_inj,
    String.append_right_inj] at stripped
  exact stripped

private def namesOf (body : List Instruction) : List String :=
  body.filterMap fun
    | .bind name _ => some name
    | .store .. => none

/-- The half-open interval of temporary numbers reserved by one fragment. -/
private structure Temps (label : String) (lo hi : Nat) (body : List Instruction) : Prop where
  le : lo ≤ hi
  unique : (namesOf body).Nodup
  range : ∀ s ∈ namesOf body, ∃ i, lo ≤ i ∧ i < hi ∧ s = tmp label i

variable {l : String} {n m k : Nat} {xs ys : List Instruction}

private theorem Temps.nil (l : String) (n : Nat) : Temps l n n [] :=
  ⟨Nat.le_refl _, List.nodup_nil, by simp [namesOf]⟩

private theorem Temps.one (l : String) (n : Nat) (op : Op) :
    Temps l n (n+1) [.bind (tmp l n) op] := by
  refine ⟨by omega, by simp [namesOf], ?_⟩
  intro s hs
  exact ⟨n, by omega, by omega, by simpa [namesOf] using hs⟩

private theorem Temps.append (a : Temps l n m xs) (b : Temps l m k ys) :
    Temps l n k (xs ++ ys) := by
  have names : namesOf (xs ++ ys) = namesOf xs ++ namesOf ys := List.filterMap_append
  have left := a.le
  have right := b.le
  refine ⟨by omega, ?_, ?_⟩
  · rw [names]
    refine List.nodup_append.mpr ⟨a.unique, b.unique, ?_⟩
    intro x hx y hy eq
    obtain ⟨i, _, hi, rfl⟩ := a.range x hx
    obtain ⟨j, hj, _, rfl⟩ := b.range y hy
    have ij : i = j := Nat.repr_injective ((String.append_right_inj _).mp eq)
    omega
  · intro s hs
    rw [names, List.mem_append] at hs
    rcases hs with hx | hy
    · obtain ⟨i, lo, hi, rfl⟩ := a.range s hx
      exact ⟨i, lo, by omega, rfl⟩
    · obtain ⟨j, lo, hi, rfl⟩ := b.range s hy
      exact ⟨j, by omega, hi, rfl⟩

private theorem Temps.bind (a : Temps l n m xs) (op : Op) :
    Temps l n (bindCode l m xs op).next (bindCode l m xs op).body :=
  a.append (Temps.one l m op)

private theorem scalar_temps {w : Width} (e : Scalar w) (l : String) (n : Nat) :
    Temps l n (e.compile l n).next (e.compile l n).body := by
  induction e generalizing n with
  | lit => exact Temps.one ..
  | bin _ _ _ ih jh | cmp _ _ _ ih jh =>
    rw [Scalar.compile]
    exact ((ih n).append (jh _)).bind _
  | mux _ _ _ ih jh kh =>
    rw [Scalar.compile]
    exact (((ih n).append (jh _)).append (kh _)).bind _
  | resize _ _ _ ih =>
    rw [Scalar.compile]
    dsimp only
    split
    · exact ih n
    · exact (ih n).bind _
  | read _ ih =>
    rw [Scalar.compile]
    exact ((ih n).bind _).bind _

private theorem words_temps (ws : List Word) (l : String) (n : Nat) :
    Temps l n (compileWords l n ws).next (compileWords l n ws).body := by
  induction ws generalizing n with
  | nil => exact Temps.nil l n
  | cons e es ih =>
    rw [compileWords]
    exact (scalar_temps e l n).append (ih _)

private theorem writes_temps (ws : List Write) (l : String) (n : Nat) :
    Temps l n (compileWrites l n ws).next (compileWrites l n ws).body := by
  induction ws generalizing n with
  | nil => exact Temps.nil l n
  | cons pair es ih =>
    obtain ⟨a, v⟩ := pair
    rw [compileWrites]
    exact ((scalar_temps a l n).append (scalar_temps v _ _)).append (ih _)

private theorem stores_temps (rs : List (Ref × Ref)) (l : String) (n : Nat) :
    ∃ m, Temps l n m (compileStores l n rs) := by
  induction rs generalizing n with
  | nil => exact ⟨n, Temps.nil l n⟩
  | cons pair es ih =>
    obtain ⟨a, v⟩ := pair
    obtain ⟨m, rest⟩ := ih (n+1)
    have store : Temps l n (n+1) (storeCode l n a v) := by
      refine ⟨by omega, by simp [storeCode, namesOf], ?_⟩
      intro s hs
      exact ⟨n, by omega, by omega, by simpa [storeCode, namesOf] using hs⟩
    exact ⟨m, store.append rest⟩

private theorem block_temps (l : String) (e : Exit) :
    (emitBlock l e).definitions.Nodup ∧
      (∀ s ∈ (emitBlock l e).definitions, ∃ i, s = tmp l i) := by
  have existsRange : ∃ m, Temps l 0 m (compileExit l e).1 := by
    cases e with
    | test cond => exact ⟨_, scalar_temps cond l 0⟩
    | ret ws => exact ⟨_, words_temps ws l 0⟩
    | jump ws dest =>
      let batch := compileWrites l 0 ws
      obtain ⟨m, store⟩ := stores_temps batch.refs l batch.next
      exact ⟨m, (writes_temps ws l 0).append store⟩
  obtain ⟨m, hs⟩ := existsRange
  have eq : (emitBlock l e).definitions = namesOf (compileExit l e).1 := by
    simp [emitBlock, Block.definitions, namesOf]
    rfl
  rw [eq]
  refine ⟨hs.unique, ?_⟩
  intro s mem
  obtain ⟨i, _, _, eq⟩ := hs.range s mem
  exact ⟨i, eq⟩

private def graphNames (g : Graph) : List String :=
  g.flatMap fun (label, exit) => (emitBlock label exit).definitions

private theorem graphNames_mem {g : Graph} {name : String} (mem : name ∈ graphNames g) :
    ∃ label ∈ g.map Prod.fst, ∃ i, name = tmp label i := by
  obtain ⟨⟨label, e⟩, hg, hv⟩ := List.mem_flatMap.mp mem
  exact ⟨label, List.mem_map.mpr ⟨(label, e), hg, rfl⟩, (block_temps label e).2 name hv⟩

private theorem graphNames_nodup {g : Graph} (labels : (g.map Prod.fst).Nodup) :
    (graphNames g).Nodup := by
  induction g with
  | nil => exact List.nodup_nil
  | cons pair rest ih =>
    obtain ⟨label, exit⟩ := pair
    rw [List.map_cons, List.nodup_cons] at labels
    change ((emitBlock label exit).definitions ++ graphNames rest).Nodup
    refine List.nodup_append.mpr ⟨(block_temps _ _).1, ih labels.2, ?_⟩
    intro x hx y hy eq
    obtain ⟨i, rfl⟩ := (block_temps _ _).2 x hx
    obtain ⟨other, inLabels, j, rfl⟩ := graphNames_mem hy
    exact labels.1 (tmp_label eq ▸ inLabels)

/-- Block-local numbering is disjoint across the graph. The entry allocation
    and its size use a separate prefix. No SSA uniqueness assumption remains. -/
theorem emitGraph_definitions {g : Graph} (size : Nat) (start : String)
    (labels : (g.map Prod.fst).Nodup) :
    ((emitGraph size start g).toList.flatMap Block.definitions).Nodup := by
  have unused (s : String) (hs : s ∈ graphNames g) :
      s ≠ "%arenaSize" ∧ s ≠ "%arena" := by
    obtain ⟨label, _, i, rfl⟩ := graphNames_mem hs
    have head : (tmp label i).toList.take 2 = ['%', 'v'] := by
      simp only [tmp, String.toList_append]
      rfl
    constructor <;> intro eq <;> rw [eq] at head <;> revert head <;> decide
  rw [emitGraph, List.toList_toArray, List.flatMap_cons, List.flatMap_map]
  change (["%arenaSize", "%arena"] ++ graphNames g).Nodup
  refine List.nodup_append.mpr ⟨by decide, graphNames_nodup labels, ?_⟩
  intro x hx s hs eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  exact hx.elim (fun h => (unused s hs).1 (eq.symm.trans h))
    (fun h => (unused s hs).2 (eq.symm.trans h))

private theorem fresh_definitions (seen : Std.HashSet String) (names : List String)
    (nodup : names.Nodup) (fresh : ∀ n ∈ names, n ∉ seen) :
    ∃ out, names.foldlM insertDefinition seen = .ok out := by
  induction names generalizing seen with
  | nil => exact ⟨seen, rfl⟩
  | cons name rest ih =>
    obtain ⟨unused, unique⟩ := List.nodup_cons.mp nodup
    have first := fresh name List.mem_cons_self
    have good : ∀ n ∈ rest, n ∉ seen.insert name := by
      intro n hn h
      rcases Std.HashSet.mem_insert.mp h with eq | mem
      · exact unused ((beq_iff_eq.mp eq).symm ▸ hn)
      · exact fresh n (List.mem_cons_of_mem _ hn) mem
    obtain ⟨out, remaining⟩ := ih _ unique good
    exact ⟨out, by rw [List.foldlM_cons, insertDefinition, ite_eq_right first]; exact remaining⟩

/-- Static admission is sufficient for construction. Label uniqueness can
    be proved on the graph of templates without evaluating a hash function
    or inspecting the much larger list of SSA definitions. -/
theorem translate_of_labels {c : Config}
    (layout : c.layout.valid = true) (calls : c.calls.length < 2^55)
    (arena : c.size < 2^60) (program : c.p.validate = .ok ()) (sites : checkSites c = true)
    (unique : ("entry" :: (graph c).map Prod.fst).Nodup) :
    ∃ m, translate c = .ok m := by
  let blocks := emitGraph c.size "boot" (graph c)
  have labels : (blocks.toList.map (·.label)).Nodup := by
    unfold blocks
    rw [emitGraph, List.toList_toArray, List.map_cons, List.map_map]
    exact unique
  obtain ⟨map, built⟩ := veir_buildBlockMap_complete blocks labels
  have defs : ∃ names, checkDefinitions blocks = .ok names :=
    fresh_definitions {} _ (emitGraph_definitions _ _ (List.nodup_cons.mp unique).2) (by simp)
  obtain ⟨names, checked⟩ := defs
  refine ⟨⟨blocks, c.output⟩, ?_⟩
  simp only [translate, layout, calls, arena, decide_true, Bool.and_self, ite_true, program,
    sites, assemble, ← show blocks = emitGraph c.size "boot" (graph c) from rfl, built, checked,
    bind, Except.bind]
  rfl

end Silmaril.Proofs.Machine.BNIL.Simulation
