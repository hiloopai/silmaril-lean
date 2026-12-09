module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeNormalize
public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeAccessSteps
import all Silmaril.Proofs.Machine.BNIL.VeIRCFG
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeHeader
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

private theorem mapMember {m : VeIRModule} {blocks : Blocks} (map : buildBlockMap m.blocks = .ok blocks)
    (b : VeIRCore.Block) (found : blocks[b.label]? = some b) : b ∈ m.blocks.toList := by
  obtain ⟨_, present, absent⟩ := veir_buildBlockMap_sound _ _ map
  by_cases h : b.label ∈ m.blocks.toList.map (·.label)
  · obtain ⟨a, inList, same⟩ := List.mem_map.mp h
    have lookup := present a inList
    rw [same, found] at lookup
    cases Option.some.inj lookup
    exact inList
  · rw [absent _ h] at found
    cases found

private theorem blockDefinitions_nodup {m : List VeIRCore.Block} {b : VeIRCore.Block}
    (global : (m.flatMap VeIRCore.Block.definitions).Nodup) (member : b ∈ m) : b.definitions.Nodup := by
  induction m with
  | nil => simp at member
  | cons x xs ih =>
    have h := List.nodup_append.mp global
    rcases List.mem_cons.mp member with e | e
    · exact e ▸ h.1
    · exact ih h.2.1 e

private theorem separateBlockDefinitions {m : List VeIRCore.Block} {a b : VeIRCore.Block} {n : String}
    (global : (m.flatMap VeIRCore.Block.definitions).Nodup) (left : a ∈ m) (right : b ∈ m) (different : a ≠ b)
    (aDef : n ∈ a.definitions) (bDef : n ∈ b.definitions) : False := by
  induction m with
  | nil => simp at left
  | cons x xs ih =>
    have h := List.nodup_append.mp global
    rcases List.mem_cons.mp left with rfl | al <;> rcases List.mem_cons.mp right with rfl | br
    · exact different rfl
    · exact h.2.2 n aDef n (List.mem_flatMap.mpr ⟨_, br, bDef⟩) rfl
    · exact h.2.2 n bDef n (List.mem_flatMap.mpr ⟨_, al, aDef⟩) rfl
    · exact ih h.2.1 al br

private theorem constantOperand (setup : VeIR.Output) (declared : ConstantsDeclared setup) {r : Ref} {v : UInt64}
    (h : setup.constants[(64, v)]? = some r) : EntryConstant setup r w64 v := by
  obtain ⟨w, bits, typed, known⟩ := declared _ _ _ h
  have same : w = w64 := by
    cases w with
    | mk n positive bounded =>
      change n = 64 at bits
      subst n
      rfl
  subst w
  exact ⟨typed, _, known, by simp only [show w64.bits = 64 by rfl, runtime_mask64]⟩

private theorem constantName (s : VeIR.Output) (forms : RuntimeConstantForms s) (declared : ConstantsDeclared s)
    {r : Ref} {v : UInt64} (h : s.constants[(64, v)]? = some r) : ∃ tail : String, r.name = "%k" ++ tail := by
  obtain ⟨_, raw, member, _⟩ := constantOperand s declared h
  obtain ⟨tail, _, _, eq⟩ := forms (.bind r.name (.const w64 raw)) member
  exact ⟨tail, (Instruction.bind.inj eq).1⟩

private theorem differentPrefix (a b : Char) (s t : String) (h : a ≠ b) :
    "%" ++ String.singleton a ++ s ≠ "%" ++ String.singleton b ++ t := by
  intro eq
  have c := congrArg (fun n : String => n.toList[1]?) eq
  simp [String.toList_append] at c
  exact h c

private theorem tempNotConstant (temp : Nat) (tail : String) : s!"%v{temp}" ≠ "%k" ++ tail :=
  differentPrefix 'v' 'k' _ _ (by decide)

private theorem guardDefinition (g : RegionGuardCode) : g.block.definitions = (List.finRange 7).map g.names := rfl

private theorem guardInjective (g : RegionGuardCode) (distinct : g.block.definitions.Nodup) : Function.Injective g.names := by
  rw [guardDefinition] at distinct
  intro a b eq
  apply Fin.ext
  apply distinct.eq_of_getElem_eq (i := a.val) (j := b.val) (by simp) (by simp)
  simp only [List.getElem_map, List.getElem_finRange]
  exact eq

private theorem acceptDefinitions (g : RegionGuardCode) (a : RegionAcceptCode) :
    (a.block g).definitions = a.dataName :: (a.prefixAdd.toList.map Prod.fst) ++ [a.initName] := by
  cases a
  rename_i d n p
  cases p <;> rfl

private theorem guardAcceptDifferent (g : RegionGuardCode) (a : RegionAcceptCode) : g.block ≠ a.block g := by
  intro eq
  have sizes := congrArg (fun b : VeIRCore.Block => b.body.size) eq
  cases a
  rename_i data init add
  cases add <;> simp [RegionGuardCode.block, RegionAcceptCode.block, RegionAcceptCode.body] at sizes

private theorem lowerRegion_constants {setup : VeIR.Output} {r : MemRegion} {i off : Nat}
    {layout : MemoryLayout} {phase : VeIR.Output} (row : RegionDraftAt layout r i off phase)
    (declared : ConstantsDeclared setup)
    (cached : ∀ (key : Nat × UInt64) (ref : Ref), phase.constants[key]? = some ref → setup.constants[key]? = some ref) :
    EntryConstant setup row.guard.base w64 r.base ∧ EntryConstant setup row.guard.size w64 r.size.toUInt64 :=
  ⟨constantOperand _ declared (cached _ _ row.base), constantOperand _ declared (cached _ _ row.size)⟩

private theorem nameSecond (head tail : String) (c : Char) (h : head.toList[1]? = some c) :
    (head ++ tail).toList[1]? = some c := by
  rw [String.toList_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

private theorem differentSecond {a b : String} {c d : Char} (h₁ : a.toList[1]? = some c)
    (h₂ : b.toList[1]? = some d) (different : c ≠ d) : a ≠ b := by
  intro eq
  rw [eq, h₂] at h₁
  exact different (Option.some.inj h₁.symm)

private theorem tempPreservedName {n : String} (temp : ∃ i : Nat, n = s!"%v{i}") {name : String}
    (safe : RuntimePointerName name ∨ name ∈ accessInputNames) : n ≠ name := by
  obtain ⟨i, rfl⟩ := temp
  have starts := nameSecond "%v" (toString i) 'v' rfl
  rcases safe with fixed | arg
  · rcases fixed with small | ⟨j, slot | flag | region⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at small
      rcases small with rfl | rfl | rfl | rfl
      · exact differentSecond starts (show "%arena".toList[1]? = some 'a' by rfl) (by decide)
      · exact differentSecond starts (show "%local_init".toList[1]? = some 'l' by rfl) (by decide)
      · exact differentSecond starts (show "%trace".toList[1]? = some 't' by rfl) (by decide)
      · exact differentSecond starts (show "%byte_init".toList[1]? = some 'b' by rfl) (by decide)
    · subst name; exact differentSecond starts (nameSecond "%slot" (toString j) 's' rfl) (by decide)
    · subst name; exact differentSecond starts (nameSecond "%slot_init" (toString j) 's' rfl) (by decide)
    · subst name; exact differentSecond starts (nameSecond "%r" (toString j) 'r' rfl) (by decide)
  · simp only [accessInputNames, List.mem_cons, List.not_mem_nil, or_false] at arg
    rcases arg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact differentSecond starts (show "%address".toList[1]? = some 'a' by rfl) (by decide)
    · exact differentSecond starts (show "%data".toList[1]? = some 'd' by rfl) (by decide)
    · exact differentSecond starts (show "%width".toList[1]? = some 'w' by rfl) (by decide)
    · exact differentSecond starts (show "%little".toList[1]? = some 'l' by rfl) (by decide)
    · exact differentSecond starts (show "%op".toList[1]? = some 'o' by rfl) (by decide)
    · exact differentSecond starts (show "%resume".toList[1]? = some 'r' by rfl) (by decide)

private theorem numeric_repr_not_e (n : Nat) : n.repr.toList[0]? ≠ some 'e' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 10
    · rw [Nat.repr_of_lt small]
      simp only [String.toList_singleton, List.getElem?_cons_zero, ne_eq, Option.some.injEq, Nat.digitChar_eq_e]
      omega
    · rw [Nat.repr_of_ge (by omega), String.toList_append, List.getElem?_append_left]
      · apply ih
        omega
      · exact (show 0 < (n / 10).repr.length from Nat.length_repr_pos)

/-- The emitted region loop supplies both static region certificates. The
    flat offsets and literal operands come from the corresponding builder
    runs. Global SSA uniqueness provides separation between blocks. -/
theorem veir_region_certificates (layout : MemoryLayout) (setup before phase : VeIR.Output)
    (total : Nat) (m : VeIRModule) (blocks : Blocks) (start trap : VeIRCore.Block)
    (regions : (forIn layout.regions.zipIdx 0 (emitRegion layout)).run before = .ok (total, phase))
    (map : buildBlockMap m.blocks = .ok blocks) (global : (m.blocks.toList.flatMap VeIRCore.Block.definitions).Nodup)
    (retains : ∀ b : VeIRCore.Block, runtimeDraft b ∈ phase.blocks → blocks[b.label]? = some b)
    (declared : ConstantsDeclared setup) (forms : RuntimeConstantForms setup)
    (cached : ∀ (key : Nat × UInt64) (ref : Ref), phase.constants[key]? = some ref → setup.constants[key]? = some ref)
    (startAt : blocks["accessStart"]? = some start) (startArgs : start.args = [VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"])
    (trapAt : blocks["trap"]? = some trap) (trapArgs : trap.args = []) :
    ∃ guards accepts,
      RegionChainCode setup layout blocks guards (fun i => (accepts i).block (guards i)) trap ∧
      RegionResolveCode setup layout blocks guards accepts start ∧
      ∀ n, RuntimePointerName n ∨ n ∈ accessInputNames →
        (∀ i < layout.regions.length, ∀ j, (guards i).names j ≠ n) ∧
        (∀ i < layout.regions.length, n ∉ (accepts i).writes) := by
  classical
  let atRow (i : Nat) (h : i < layout.regions.length) :
      RegionDraftAt layout layout.regions[i] i (regionInitOffset layout i) phase :=
    Classical.choice (veir_regionLoop_shape layout before phase total regions i _ (List.getElem?_eq_getElem h))
  let guards (i : Nat) : RegionGuardCode := if h : i < layout.regions.length then (atRow i h).guard else
    ⟨fun _ => "", VeIR.intRef "", VeIR.intRef "", i, "trap"⟩
  let accepts (i : Nat) : RegionAcceptCode := if h : i < layout.regions.length then (atRow i h).accept else ⟨"", "", none⟩
  have guardEq {i : Nat} (h : i < layout.regions.length) : guards i = (atRow i h).guard := dite_eq_left h
  have acceptEq {i : Nat} (h : i < layout.regions.length) : accepts i = (atRow i h).accept := dite_eq_left h
  have idx (i : Nat) (h : i < layout.regions.length) : (guards i).index = i := (congrArg RegionGuardCode.index (guardEq h)).trans (atRow i h).indexEq
  have guardAt (i : Nat) (h : i < layout.regions.length) : blocks[(guards i).checkLabel]? = some (guards i).block := by
    rw [guardEq h]
    exact retains _ (atRow i h).guardAt
  have acceptAt (i : Nat) (h : i < layout.regions.length) :
      blocks[(guards i).acceptLabel]? = some ((accepts i).block (guards i)) := by
    rw [guardEq h, acceptEq h]
    exact retains _ (atRow i h).acceptAt
  have guardUnique (i : Nat) (h : i < layout.regions.length) : (guards i).block.definitions.Nodup :=
    blockDefinitions_nodup global (mapMember map (guards i).block (guardAt i h))
  have acceptUnique (i : Nat) (h : i < layout.regions.length) : ((accepts i).block (guards i)).definitions.Nodup :=
    blockDefinitions_nodup global (mapMember map ((accepts i).block (guards i)) (acceptAt i h))
  have temp (i : Nat) (h : i < layout.regions.length) (j : Fin 7) : ∃ n : Nat, (guards i).names j = s!"%v{n}" :=
    guardEq h ▸ (atRow i h).temp j
  have dataTemp (i : Nat) (h : i < layout.regions.length) : ∃ n : Nat, (accepts i).dataName = s!"%v{n}" :=
    acceptEq h ▸ (atRow i h).dataTemp
  have initTemp (i : Nat) (h : i < layout.regions.length) : ∃ n : Nat, (accepts i).initName = s!"%v{n}" :=
    acceptEq h ▸ (atRow i h).initTemp
  have zeroOrAdd (i : Nat) (h : i < layout.regions.length) :
      match (accepts i).prefixAdd with
      | none => regionInitOffset layout i = 0
      | some (name, ref) => (∃ n : Nat, name = s!"%v{n}") ∧ phase.constants[(64, (regionInitOffset layout i).toUInt64)]? = some ref :=
    acceptEq h ▸ (atRow i h).add
  have constForm (n : String) (w : Width) (v : UInt64) (known : Instruction.bind n (.const w v) ∈ setup.constantDecls.toList) :
      ∃ tail : String, n = "%k" ++ tail := by
    obtain ⟨tail, _, _, equal⟩ := forms (.bind n (.const w v)) known
    exact ⟨tail, (Instruction.bind.inj equal).1⟩
  have tempDifferent {v n : String} (hv : ∃ i : Nat, v = s!"%v{i}") (hn : ∃ tail : String, n = "%k" ++ tail) : v ≠ n := by
    obtain ⟨i, rfl⟩ := hv
    obtain ⟨tail, rfl⟩ := hn
    exact tempNotConstant i tail
  refine ⟨guards, accepts, ⟨trapAt, trapArgs, idx, guardAt, acceptAt, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨startAt, startArgs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i h
    have hrow := (atRow i h).fallback
    rw [guardEq h]
    rw [hrow]
    split
    · rename_i next
      rw [RegionGuardCode.checkLabel, idx _ next]
    · rfl
  · intro i h a b eq
    exact guardInjective _ (guardUnique i h) eq
  · intro i h j member
    have a := constantName setup forms declared (cached _ _ (atRow i h).base)
    have b := constantName setup forms declared (cached _ _ (atRow i h).size)
    rw [guardEq h] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with addr | width | base | size
    · exact tempPreservedName ((atRow i h).temp j) (.inr (by simp [accessInputNames, addrRef, VeIR.intRef])) addr
    · exact tempPreservedName ((atRow i h).temp j) (.inr (by simp [accessInputNames, widthRef, VeIR.intRef])) width
    · exact tempDifferent ((atRow i h).temp j) a base
    · exact tempDifferent ((atRow i h).temp j) b size
  · intro i r h
    obtain ⟨hi, same⟩ := List.getElem?_eq_some_iff.mp h
    rw [guardEq hi, ← same]
    exact lowerRegion_constants (atRow i hi) declared cached
  · exact fun i h j n w v known => tempDifferent (temp i h j) (constForm n w v known)
  · intro i h eq
    have unique := acceptUnique i h
    rw [acceptDefinitions] at unique
    exact (List.nodup_cons.mp unique).1 (by simp [eq])
  · intro i h eq
    have ga := mapMember map (guards i).block (guardAt i h)
    have ac := mapMember map ((accepts i).block (guards i)) (acceptAt i h)
    apply separateBlockDefinitions global ga ac (guardAcceptDifferent _ _) (n := (guards i).names 0)
    · rw [guardDefinition]
      exact List.mem_map_of_mem (List.mem_finRange 0)
    · rw [acceptDefinitions, ← eq]
      exact List.mem_cons_self
  · exact fun i h => tempPreservedName (dataTemp i h) (.inl (.inl (by simp)))
  · intro i h
    have add := zeroOrAdd i h
    cases form : (accepts i).prefixAdd with
    | none => simpa only [form, regionInitOffset] using add
    | some pair =>
      obtain ⟨key, ref⟩ := pair
      rw [form] at add
      refine ⟨?_, tempPreservedName add.1 (.inl (.inl (by simp))),
        tempDifferent (dataTemp i h) (constantName setup forms declared (cached _ _ add.2)),
        constantOperand _ declared (cached _ _ add.2)⟩
      have unique := acceptUnique i h
      rw [acceptDefinitions, form] at unique
      intro eq
      exact (List.nodup_cons.mp unique).1 (by simp [← eq])
  · exact fun i h j k => tempPreservedName (temp i h j) (.inl (.inr ⟨k, Or.inr (Or.inr rfl)⟩))
  · exact fun i h j => tempPreservedName (temp i h j) (.inl (.inl (by simp)))
  · intro i h n w v known
    have name := constForm n w v known
    have d := (tempDifferent (dataTemp i h) name).symm
    have p := (tempDifferent (initTemp i h) name).symm
    obtain ⟨tail, eq⟩ := name
    have r₁ : n ≠ "%resolved" := by rw [eq]; exact differentPrefix 'k' 'r' tail "esolved" (by decide)
    have r₂ : n ≠ "%resolvedInit" := by rw [eq]; exact differentPrefix 'k' 'r' tail "esolvedInit" (by decide)
    have add := zeroOrAdd i h
    cases form : (accepts i).prefixAdd with
    | none => simp [RegionAcceptCode.writes, form, d, p, r₁, r₂]
    | some pair =>
      obtain ⟨key, ref⟩ := pair
      rw [form] at add
      have diff := (tempDifferent add.1 ⟨tail, eq⟩).symm
      simp [RegionAcceptCode.writes, form, d, p, r₁, r₂, diff]
  · intro n safe
    refine ⟨fun i h j => tempPreservedName (temp i h j) safe, ?_⟩
    intro i h
    have d := (tempPreservedName (dataTemp i h) safe).symm
    have p := (tempPreservedName (initTemp i h) safe).symm
    have add := zeroOrAdd i h
    -- Resolution introduces these two pointer arguments. They are outside the
    -- fixed-pointer and access-argument names carried by the incoming state.
    have nr : n ≠ "%resolved" ∧ n ≠ "%resolvedInit" := by
      rcases safe with fixed | arg
      · rcases fixed with small | ⟨j, slot | flag | region⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at small
          rcases small with rfl | rfl | rfl | rfl <;> decide
        · subst n
          have p := nameSecond "%slot" (toString j) 's' rfl
          exact ⟨differentSecond p (show "%resolved".toList[1]? = some 'r' by rfl) (by decide),
            differentSecond p (show "%resolvedInit".toList[1]? = some 'r' by rfl) (by decide)⟩
        · subst n
          have p := nameSecond "%slot_init" (toString j) 's' rfl
          exact ⟨differentSecond p (show "%resolved".toList[1]? = some 'r' by rfl) (by decide),
            differentSecond p (show "%resolvedInit".toList[1]? = some 'r' by rfl) (by decide)⟩
        · subst n
          have digit (rhs : String) (h : rhs.toList[2]? = some 'e') : s!"%r{j}" ≠ rhs := by
            intro eq
            have chars := congrArg (fun s : String => s.toList[2]?) eq
            have left : (s!"%r{j}").toList[2]? = j.repr.toList[0]? := by
              rw [String.toList_append]
              rfl
            rw [left, h] at chars
            exact numeric_repr_not_e j chars
          exact ⟨digit _ rfl, digit _ rfl⟩
      · simp only [accessInputNames, List.mem_cons, List.not_mem_nil, or_false] at arg
        rcases arg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    cases form : (accepts i).prefixAdd with
    | none => simp [RegionAcceptCode.writes, form, d, p, nr.1, nr.2]
    | some pair =>
      obtain ⟨key, ref⟩ := pair
      rw [form] at add
      simp [RegionAcceptCode.writes, form, d, p, nr.1, nr.2, (tempPreservedName add.1 safe).symm]

/-- Derive nonempty-region routing certificates from successful lowering.
    The runtime is present when the preceding activation lowering supplied
    continuations. The destination is the actual first block of `memoryLoop`. -/
theorem veir_lower_region_certificates (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (m : VeIRModule) (blocks : Blocks) (lowered : VeIR.lower p layout calls cap = .ok m)
    (map : buildBlockMap m.blocks = .ok blocks) :
    ∃ (setup body beforeMemory : VeIR.Output),
      Nonempty (RuntimeExitCode layout calls.length cap setup blocks m.returnCount) ∧
      VeIR.firstReturnSlot + calls.length ≤ body.nextSlot ∧ layout.totalSize < 2^63 ∧
      (beforeMemory.resumes.isEmpty = false → layout.regions.isEmpty = false →
        ∃ guards accepts start trap,
          blocks["access"]? = some (accessEntry layout) ∧
          RegionChainCode setup layout blocks guards (fun i => (accepts i).block (guards i)) trap ∧
          RegionResolveCode setup layout blocks guards accepts start ∧
          ∃ zero : Ref, EntryConstant setup zero w64 0 ∧
            start = ⟨"accessStart", [VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"], #[],
              .br ⟨"byteLoop", [zero, zero]⟩⟩ ∧
            ∀ n, RuntimePointerName n ∨ n ∈ accessInputNames →
              (∀ i < layout.regions.length, ∀ j, (guards i).names j ≠ n) ∧
              (∀ i < layout.regions.length, n ∉ (accepts i).writes)) := by
  obtain ⟨setup, body, beforeMemory, _, exits, forms, slots, total, _, retains, parts⟩ :=
    veir_lower_memory_parts p layout calls cap m blocks lowered map
  obtain ⟨_, _, _, global, _⟩ := veir_lower_namespace p layout calls cap m lowered
  refine ⟨setup, body, beforeMemory, exits, slots, total, ?_⟩
  intro used nonempty
  obtain ⟨_, access, pieces⟩ := parts used
  obtain ⟨entryEnd, regionEnd, loopEnd, _, offset, regions, loop, _, regionOut, loopOut, _, regionCache, loopCache, _, _⟩ :=
    pieces nonempty
  obtain ⟨exit⟩ := exits
  obtain ⟨zero, startDraft, zeroCached⟩ := veir_memoryLoop_start_emitted regionEnd loopEnd loop
  let start : VeIRCore.Block := ⟨"accessStart", [VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"], #[],
    .br ⟨"byteLoop", [zero, zero]⟩⟩
  have startAt : blocks["accessStart"]? = some start := retains loopEnd start loopOut startDraft
  have trapArgs : exit.trap.args = [] := by rw [exit.trapCode]
  obtain ⟨guards, accepts, chain, resolve, frame⟩ := veir_region_certificates layout setup entryEnd regionEnd offset
    m blocks start exit.trap regions map global (fun b => retains regionEnd b regionOut) exit.declared forms regionCache
    startAt rfl exit.trapAt trapArgs
  exact ⟨guards, accepts, start, exit.trap, access, chain, resolve, zero,
    constantOperand _ exit.declared (loopCache _ _ zeroCached), rfl, frame⟩

/-- Resolve an address in the actual lowered nonempty memory runtime.
    A miss reaches the application trap. A hit enters the actual `accessStart`
    block with both resolved pointers, without changing any allocation. -/
theorem veir_lower_region_steps (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (m : VeIRModule) (blocks : Blocks) (lowered : VeIR.lower p layout calls cap = .ok m)
    (map : buildBlockMap m.blocks = .ok blocks) :
    ∃ (setup body beforeMemory : VeIR.Output),
      beforeMemory.resumes.isEmpty = false → layout.regions.isEmpty = false →
        ∃ start trap, blocks["access"]? = some (accessEntry layout) ∧
          blocks["accessStart"]? = some start ∧ blocks["trap"]? = some trap ∧
          ∀ (st : VeIRCore.State) (addr : UInt64) (width : Nat),
            0 < width → width ≤ 8 → st.integer w64 addrRef = .ok addr → st.integer w64 widthRef = .ok width.toUInt64 →
            ConstantsLive setup st → RuntimeFixed setup layout body.nextSlot (VeIR.firstReturnSlot + calls.length) cap st →
            let found := layout.regions.findIdx? (·.contains addr width)
            ∃ fuel next, Steps blocks m.returnCount ⟨accessEntry layout, 0, st⟩ fuel
              ⟨if found.isSome then start else trap, 0, next⟩ ∧
              (∀ i, found = some i → ∃ r, layout.regions[i]? = some r ∧ r.contains addr width = true ∧
                next.values["%resolved"]? = some (.ptr ⟨.region i, ((addr - r.base).toNat : Int)⟩) ∧
                next.values["%resolvedInit"]? = some (.ptr ⟨.byteInit,
                  ((regionInitOffset layout i + (addr - r.base).toNat : Nat) : Int)⟩)) ∧
              next.memory = st.memory ∧ ConstantsLive setup next ∧
              RuntimeFixed setup layout body.nextSlot (VeIR.firstReturnSlot + calls.length) cap next := by
  obtain ⟨setup, body, beforeMemory, _, _, total, certs⟩ := veir_lower_region_certificates p layout calls cap m blocks lowered map
  refine ⟨setup, body, beforeMemory, ?_⟩
  intro used nonempty
  obtain ⟨guards, accepts, start, trap, entry, chain, resolve, _, _, _, frame⟩ := certs used nonempty
  refine ⟨start, trap, entry, resolve.startAt, chain.trapAt, ?_⟩
  intro st addr width pos small address span live fixed
  have hasRegion : 0 < layout.regions.length := by
    cases h : layout.regions with
    | nil => simp [h] at nonempty
    | cons _ _ => simp
  obtain ⟨fuel, next, ran, pointers, heap, afterLive, names⟩ := veir_access_resolve_steps setup layout blocks
    m.returnCount guards accepts start trap chain resolve st addr width hasRegion total pos (by omega)
    address span live body.nextSlot (VeIR.firstReturnSlot + calls.length) cap fixed
  have afterFixed := runtime_fixed_values fixed (t := next)
    (fun n h => names n (frame n (.inl h)).1 (frame n (.inl h)).2) heap
  exact ⟨fuel, next, by simpa only [accessEntry, nonempty, Bool.false_eq_true, ite_false] using ran,
    pointers, heap, afterLive, afterFixed⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
