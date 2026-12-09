module

public import Silmaril.Languages.Python.Compile.Closure.Body.Defs

public section
namespace Silmaril.Proofs.Languages.Python.Compile.Closure.Body

open Silmaril.Languages.Python
open Silmaril.Languages.Python.Compile.Closure.Body

private theorem emitConjuncts_paths {layout : Core.Closure.Layout} (checks : List (AssertionConjunct layout))
    (next : Code layout) : (emitConjuncts checks next).childPaths = next.childPaths := by
  induction checks with
  | nil => rfl
  | cons head _ ih => cases head <;> exact ih

theorem ordinary {tree : Source.ScopeTree} {start : Nat} {source : List Source.Stmt}
    {code : Code (Compile.Closure.frameLayout tree.scope)} (translated : Translation tree start source code) :
    tree.scope.context.containsYield = false := by
  induction translated with
  | ret clear _ _ _ | fallthrough clear _ => exact clear
  | assign _ _ _ _ tail | assignGlobal _ _ _ _ tail | augmentSlot _ _ _ _ tail | augmentGlobal _ _ _ _ tail
  | assert _ _ tail | pass _ tail | nonlocal _ tail | global _ tail => exact tail
  | assertCallEqual _ _ _ _ tail | assertConjunction _ _ _ tail | assertIntegerMessage _ _ _ _ _ tail
  | assertTupleMessage _ _ _ _ _ tail
  | assertBoolean _ tail | assertEqInt _ _ tail | assertGreaterInt _ _ tail
  | assertEqText _ _ _ tail | assertFreeVars _ _ _ tail
  | assertCellVars _ _ _ tail | assertCodeNames _ _ _ tail | discardCall _ _ _ tail
  | append _ _ tail | parallel _ _ tail | forLoop _ _ tail | whileLoop _ _ tail
  | tryExcept _ _ _ _ _ tail | tryFinally _ _ _ _ tail | tryBareElse _ _ _ _ _ tail | tryCall _ _ _ _ _ _ tail | mutate _ _ tail => exact tail
  | closure _ _ _ _ _ _ _ _ _ _ tail | defineClass _ _ _ _ _ _ tail
  | tryClass _ _ _ _ _ _ _ _ _ _ tail => exact tail
  | defineClassMethod _ _ _ _ _ _ _ _ _ _ _ _ _ tail => exact tail
  | returnLambda _ clear _ _ _ _ _ _ _ _ _ => exact clear

theorem ordinaryChild {tree : Source.ScopeTree} {start : Nat} {source : List Source.Stmt}
    {code : Code (Compile.Closure.frameLayout tree.scope)} (translated : Translation tree start source code)
    {emittedPath : Source.BlockPath} (member : emittedPath ∈ code.childPaths) :
    ∃ relative block, tree.atPath relative = some block ∧
      emittedPath = tree.scope.context.path ++ relative ∧ block.context.containsYield = false := by
  induction translated with
  | ret | fallthrough => simp [Code.childPaths] at member
  | assign _ _ _ _ tail | assignGlobal _ _ _ _ tail | augmentSlot _ _ _ _ tail | augmentGlobal _ _ _ _ tail
  | assert _ _ tail | pass _ tail | nonlocal _ tail | global _ tail => exact tail member
  | assertCallEqual _ _ _ _ tail | assertIntegerMessage _ _ _ _ _ tail
  | assertTupleMessage _ _ _ _ _ tail
  | assertBoolean _ tail | assertEqInt _ _ tail | assertGreaterInt _ _ tail
  | assertEqText _ _ _ tail | assertFreeVars _ _ _ tail
  | assertCellVars _ _ _ tail | assertCodeNames _ _ _ tail | discardCall _ _ _ tail
  | append _ _ tail | parallel _ _ tail | forLoop _ _ tail | whileLoop _ _ tail
  | tryExcept _ _ _ _ _ tail | tryFinally _ _ _ _ tail | tryBareElse _ _ _ _ _ tail | tryCall _ _ _ _ _ _ tail | defineClass _ _ _ _ _ _ tail | mutate _ _ tail
  | tryClass _ _ _ _ _ _ _ _ _ _ tail => exact tail member
  | assertConjunction _ _ _ tail => exact tail (emitConjuncts_paths _ _ ▸ member)
  | @closure tree start name declaration body rest slot child params code next found path _ _ _ _ _
      childTranslation _ childOrdinary nextOrdinary =>
    simp only [Code.childPaths, List.mem_cons, List.mem_append] at member
    rcases member with direct | inner | later
    · exact ⟨[start], child.scope, by simp [Source.ScopeTree.atPath, found], direct,
        ordinary childTranslation⟩
    · obtain ⟨relative, block, located, emitted, clear⟩ := childOrdinary inner
      refine ⟨start :: relative, block, ?_, ?_, clear⟩
      · simpa [Source.ScopeTree.atPath, found] using located
      · simpa only [path, List.append_assoc, List.singleton_append] using emitted
    · exact nextOrdinary later
  | @defineClassMethod tree start name bases body _ rest child method slot plan after parameters code next _
      found methodFound definition methodPath _ _ _ _ _ _ inner tail childOrdinary nextOrdinary =>
    simp only [Code.childPaths, List.mem_cons, List.mem_append] at member
    rcases member with direct | nested | later
    · exact ⟨[start, 0], method.scope, by simp [Source.ScopeTree.atPath, found, methodFound],
        direct.trans methodPath, ordinary inner⟩
    · obtain ⟨relative, block, located, emitted, clear⟩ := childOrdinary nested
      refine ⟨start :: 0 :: relative, block, ?_, ?_, clear⟩
      · simpa [Source.ScopeTree.atPath, found, methodFound] using located
      · simpa only [methodPath, List.append_assoc, List.cons_append, List.nil_append] using emitted
    · exact nextOrdinary later
  | @returnLambda tree start source declaration body child params code arguments _ _ _ found path _ _ _ _
      childTranslation childOrdinary =>
    simp only [Code.childPaths, List.mem_cons] at member
    rcases member with direct | inner
    · exact ⟨[start], child.scope, by simp [Source.ScopeTree.atPath, found], direct,
        ordinary childTranslation⟩
    · obtain ⟨relative, block, located, emitted, clear⟩ := childOrdinary inner
      refine ⟨start :: relative, block, ?_, ?_, clear⟩
      · simpa [Source.ScopeTree.atPath, found] using located
      · simpa only [path, List.append_assoc, List.singleton_append] using emitted

theorem childPaths {tree : Source.ScopeTree} {start : Nat} {source : List Source.Stmt}
    {code : Code (Compile.Closure.frameLayout tree.scope)} (translated : Translation tree start source code) :
    code.childPaths.Nodup ∧ ∀ path ∈ code.childPaths,
      ∃ index suffix, start ≤ index ∧ path = tree.scope.context.path ++ index :: suffix := by
  induction translated with
  | ret | fallthrough => simp [Code.childPaths]
  | assign _ _ _ _ tail | assignGlobal _ _ _ _ tail | augmentSlot _ _ _ _ tail | augmentGlobal _ _ _ _ tail
  | assert _ _ tail | assertBoolean _ tail | assertEqInt _ _ tail | assertGreaterInt _ _ tail
  | assertCallEqual _ _ _ _ tail | assertIntegerMessage _ _ _ _ _ tail
  | assertTupleMessage _ _ _ _ _ tail
  | assertEqText _ _ _ tail | assertFreeVars _ _ _ tail | assertCellVars _ _ _ tail
  | assertCodeNames _ _ _ tail | discardCall _ _ _ tail | tryExcept _ _ _ _ _ tail | tryFinally _ _ _ _ tail | tryBareElse _ _ _ _ _ tail
  | append _ _ tail | parallel _ _ tail | forLoop _ _ tail | whileLoop _ _ tail
  | tryCall _ _ _ _ _ _ tail | mutate _ _ tail => exact tail
  | pass _ tail | nonlocal _ tail | global _ tail => exact tail
  | assertConjunction _ _ _ tail => simpa only [emitConjuncts_paths] using tail
  | defineClass _ _ _ _ _ _ tail | tryClass _ _ _ _ _ _ _ _ _ _ tail =>
    refine ⟨tail.1, ?_⟩
    intro path member
    obtain ⟨index, suffix, later, located⟩ := tail.2 path member
    exact ⟨index, suffix, Nat.le_of_lt later, located⟩
  | @closure tree start name declaration body rest slot child params code next _ path _ _ _ _ _ _ _ inner tail =>
    let parent := tree.scope.context.path
    have nestedPath {nested : Source.BlockPath} (member : nested ∈ code.childPaths) :
        ∃ suffix : Source.BlockPath, nested = parent ++ start :: suffix ∧ suffix ≠ [] := by
      obtain ⟨index, suffix, _, located⟩ := inner.2 nested member
      refine ⟨index :: suffix, ?_, by simp⟩
      simpa only [path, List.append_assoc, List.singleton_append] using located
    have laterPath {later : Source.BlockPath} (member : later ∈ next.childPaths) :
        ∃ index suffix, start < index ∧ later = parent ++ index :: suffix :=
      tail.2 later member
    have separate : List.Disjoint code.childPaths next.childPaths := by
      intro candidate inside after
      obtain ⟨suffix, found, _⟩ := nestedPath inside
      obtain ⟨index, rest, later, elsewhere⟩ := laterPath after
      have clash := List.append_cancel_left (found.symm.trans elsewhere)
      exact (Nat.ne_of_lt later) (List.cons.inj clash).1
    have distinct : parent ++ [start] ∉ code.childPaths ++ next.childPaths := by
      intro member
      rcases List.mem_append.mp member with innerMember | tailMember
      · obtain ⟨suffix, found, nonempty⟩ := nestedPath innerMember
        exact nonempty (List.cons.inj (List.append_cancel_left found)).2.symm
      · obtain ⟨index, rest, later, elsewhere⟩ := laterPath tailMember
        exact (Nat.ne_of_lt later) (List.cons.inj (List.append_cancel_left elsewhere)).1
    refine ⟨List.nodup_cons.mpr ⟨distinct, inner.1.append tail.1 separate⟩, ?_⟩
    intro candidate member
    rcases List.mem_cons.mp member with own | others
    · exact ⟨start, [], Nat.le_refl _, own⟩
    rcases List.mem_append.mp others with innerMember | tailMember
    · obtain ⟨suffix, located, _⟩ := nestedPath innerMember
      exact ⟨start, suffix, Nat.le_refl _, located⟩
    · obtain ⟨index, suffix, later, located⟩ := laterPath tailMember
      exact ⟨index, suffix, Nat.le_of_lt later, located⟩
  | @defineClassMethod tree start name bases body _ rest child method slot plan after parameters code next _
      _ _ _ methodPath _ _ _ _ _ _ _ _ inner tail =>
    let parent := tree.scope.context.path
    have nestedPath {nested : Source.BlockPath} (member : nested ∈ code.childPaths) :
        ∃ index suffix, nested = parent ++ start :: 0 :: index :: suffix := by
      obtain ⟨index, suffix, _, located⟩ := inner.2 nested member
      exact ⟨index, suffix, by
        simpa only [methodPath, List.append_assoc, List.cons_append, List.nil_append] using located⟩
    have laterPath {later : Source.BlockPath} (member : later ∈ next.childPaths) :
        ∃ index suffix, start < index ∧ later = parent ++ index :: suffix :=
      tail.2 later member
    have separate : List.Disjoint code.childPaths next.childPaths := by
      intro candidate inside later
      obtain ⟨index, suffix, found⟩ := nestedPath inside
      obtain ⟨other, rest, larger, elsewhere⟩ := laterPath later
      exact (Nat.ne_of_lt larger) (List.cons.inj (List.append_cancel_left (found.symm.trans elsewhere))).1
    have distinct : method.scope.context.path ∉ code.childPaths ++ next.childPaths := by
      intro member
      rcases List.mem_append.mp member with inside | later
      · obtain ⟨index, suffix, found⟩ := nestedPath inside
        have clash := List.append_cancel_left (methodPath.symm.trans found)
        simp at clash
      · obtain ⟨index, suffix, larger, found⟩ := laterPath later
        exact (Nat.ne_of_lt larger) (List.cons.inj (List.append_cancel_left (methodPath.symm.trans found))).1
    refine ⟨List.nodup_cons.mpr ⟨distinct, inner.1.append tail.1 separate⟩, ?_⟩
    intro candidate member
    rcases List.mem_cons.mp member with own | others
    · exact ⟨start, [0], Nat.le_refl _, own.trans methodPath⟩
    rcases List.mem_append.mp others with inside | later
    · obtain ⟨index, suffix, located⟩ := nestedPath inside
      exact ⟨start, 0 :: index :: suffix, Nat.le_refl _, located⟩
    · obtain ⟨index, suffix, larger, located⟩ := laterPath later
      exact ⟨index, suffix, Nat.le_of_lt larger, located⟩
  | @returnLambda tree start source declaration body child params code arguments _ _ _ _ path _ _ _ _ _ inner =>
    let parent := tree.scope.context.path
    have nestedPath {nested : Source.BlockPath} (member : nested ∈ code.childPaths) :
        ∃ index suffix, nested = parent ++ start :: index :: suffix := by
      obtain ⟨index, suffix, _, located⟩ := inner.2 nested member
      exact ⟨index, suffix, by simpa only [path, List.append_assoc, List.singleton_append] using located⟩
    have distinct : parent ++ [start] ∉ code.childPaths := by
      intro member
      obtain ⟨index, suffix, located⟩ := nestedPath member
      have clash := List.append_cancel_left located
      simp at clash
    refine ⟨List.nodup_cons.mpr ⟨distinct, inner.1⟩, ?_⟩
    intro candidate member
    rcases List.mem_cons.mp member with own | nested
    · exact ⟨start, [], Nat.le_refl _, own⟩
    · obtain ⟨index, suffix, located⟩ := nestedPath nested
      exact ⟨start, index :: suffix, Nat.le_refl _, located⟩

theorem paths_distinct {source : Source.Module} (compiled : Compiled source) : compiled.paths.Nodup := by
  have paths := childPaths compiled.translated
  refine List.nodup_cons.mpr ⟨?_, paths.1⟩
  intro member
  obtain ⟨index, suffix, _, located⟩ := paths.2 _ member
  have impossible := congrArg List.length located
  simp at impossible

end Silmaril.Proofs.Languages.Python.Compile.Closure.Body
