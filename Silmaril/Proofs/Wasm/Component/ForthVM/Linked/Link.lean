module

public import Silmaril.Wasm.Component.ForthVM.Linked.Defs
import Silmaril.Wasm.Component.Reference.Engine.Core3.Typed.Defs
import Silmaril.Wasm.Component.Reference.HostMap.Thms
import Silmaril.Wasm.Execution.ForthLinked.Thms
import Silmaril.Wasm.Verify.Kernel.Defs

/-! # From a provider's Core preparation to a typed direct wire -/

public section
namespace Silmaril.Wasm.ForthVMComponent.Linked.Proofs
open Component Component.Reference Component.Reference.DirectLift
open Engine Runtime Instantiate Execution Execution.Core
open Silmaril.Proofs.Wasm.Component.Reference

theorem read_iff (bytes : ByteArray) :
    (Dictionary.read? bytes).isSome ↔ ∃ d : Dictionary, Wasm.Binary.Core.decode? bytes = some d.module := by
  constructor
  · intro h
    obtain ⟨⟨d, h⟩, _⟩ := Option.isSome_iff_exists.mp h
    exact ⟨d, h⟩
  · rintro ⟨d, hm⟩
    unfold Dictionary.read?
    rw [hm]
    simp only [d.noImports, ↓reduceDIte]
    split
    · rename_i s i hp
      cases Option.some.inj (hp.symm.trans d.prepared)
      split
      · rename_i a he
        cases Option.some.inj (he.symm.trans d.exported)
        simp [d.typed]
      · rename_i impossible
        exact (impossible _ d.exported).elim
    · rename_i impossible
      exact (impossible _ _ d.prepared).elim

variable (d : Dictionary) (H : Type)

private theorem provide :
    Core3.prepareE? {} d.module [] = some (Store.mapH (Empty.elim : Empty → H) d.store, d.inst, none) := by
  obtain ⟨mt, f, st, hv, hx, hi, hm, hs⟩ := Core3.Typed.prepareE?_inv d.prepared
  have hh := instantiateOnce?_mapH (Empty.elim : Empty → H) {} d.module []
  rw [hi] at hh
  have nil : mt.imports = [] := by cases h : mt.imports <;> simp [externAddrsOk?, h] at hx ⊢
  have none : st = none := by
    cases st with
    | none => rfl
    | some x =>
      have h := d.prepared
      simp [Core3.prepareE?, hv, hx, hi] at h
  subst st
  unfold Core3.prepareE?
  rw [hv]
  dsimp only
  rw [nil]
  change instantiateOnce? ({} : Store H) d.module [] = _ at hh
  rw [hh]
  simp [externAddrsOk?, hm]

private theorem wordTyped : externAddrType? (Store.mapH (Empty.elim : Empty → H) d.store)
    (.func d.word) = some (.func ForthLinked.wordType) := by
  simpa [externAddrType?, Store.mapH, FuncInst.mapH, Option.map_map, Function.comp_def] using d.typed

private theorem validates : Wasm.Validation.validate? ForthLinked.module = some ForthLinked.moduleType := by
  kernel_rfl

private theorem consume :
    Core3.prepareE? (Store.mapH (Empty.elim : Empty → H) d.store) ForthLinked.module [.func d.word] =
      some (d.state H, ForthLinked.modInst d.word d.entry, none) := by
  unfold Core3.prepareE?
  rw [validates]
  dsimp only
  have ht : externAddrsOk? (Store.mapH (Empty.elim : Empty → H) d.store)
      [.func d.word] ForthLinked.moduleType.imports = true := by
    simp only [ForthLinked.moduleType, externAddrsOk?, externAddrOk?, wordTyped]
    rfl
  rw [ht]
  have alloc (s : Store H) (a : Nat) :
      instantiateOnce? s ForthLinked.module [.func a] =
        some (ForthLinked.linked s a, { module := ForthLinked.modInst a s.funcs.length }, none) := rfl
  rw [alloc]
  simp [Store.mapH, Dictionary.entry, Dictionary.state]

private theorem noImports : Core3.importTypesE d.module = [] := by
  unfold Core3.importTypesE
  split <;> simp [d.noImports]

private theorem imports : Core3.importTypesE ForthLinked.module = [("dict", "word", wordType)] := by
  kernel_rfl

private theorem resolve (P : Numerics.Profile) :
    coreImportsFor? (Store.mapH (Empty.elim : Empty → CanonHost (core3P P)) d.store)
      ForthLinked.module [("dict", 0)] ((wire d.module).providerFrame (P := P) d.inst) =
      some [.func d.word] := by
  let s := Store.mapH (Empty.elim : Empty → CanonHost (core3P P)) d.store
  have ht : Core3.externTypeE? s (.func d.word) = some wordType := by
    unfold Core3.externTypeE?
    rw [wordTyped]
    rfl
  unfold coreImportsFor?
  rw [show (core3P P).importTypes ForthLinked.module = [("dict", "word", wordType)] from imports]
  have one : coreImportFor? s [("dict", 0)] ((wire d.module).providerFrame (P := P) d.inst)
      ("dict", "word", wordType) = some (.func d.word) := by
    unfold coreImportFor?
    change ((lookupExport? (Core3.instExports d.inst) "word").bind _) = _
    rw [d.exported]
    change ((Core3.externTypeE? s (.func d.word)).bind _) = _
    rw [ht]
    rfl
  erw [List.mapM_cons, one]
  rfl

noncomputable def prepared (P : Numerics.Profile) :
    (wire d.module).Prepared P (d.state (CanonHost (core3P P))) d.entry where
  providerStore := Store.mapH Empty.elim d.store
  providerInst := d.inst
  consumerInst := ForthLinked.modInst d.word d.entry
  resolvedImports := [.func d.word]
  providerImports := noImports d
  provide := provide d _
  resolve := resolve d P
  consume := by
    rw [show (core3P P).prepare? (H := CanonHost (core3P P)) = Core3.prepareE? from rfl]
    exact consume d _
  lookup := rfl

theorem state_mapH (g : H → Nat) : Store.mapH g (d.state H) = d.state Nat := by
  have rename : FuncInst.mapH g ∘ FuncInst.mapH (Empty.elim : Empty → H) =
      FuncInst.mapH (Empty.elim : Empty → Nat) := by
    funext f
    rcases f with ⟨ty, mi, _ | h⟩
    · rfl
    · exact h.elim
  simp only [Dictionary.state, ForthLinked.linked, Store.mapH, List.map_append, List.map_map,
    List.map_cons, List.map_nil, List.length_map, rename]
  rfl

theorem installed : ForthLinked.Installed (d.state Nat) d.word d.entry := by
  have typed := wordTyped d Nat
  unfold externAddrType? at typed
  obtain ⟨fi, atWord, _⟩ := Option.map_eq_some_iff.mp typed
  simpa only [Dictionary.state, Dictionary.entry, Store.mapH, List.length_map] using
    ForthLinked.installed atWord

private theorem wellFormed : d.scalar.WellFormed (d.state Nat) := by
  obtain ⟨ok, _, ⟨ps, hp, wp⟩, _⟩ :=
    Core3.Typed.prepareE?_typed (Core3.Typed.empty_ok Nat).1 (provide d Nat)
  obtain ⟨valid, _, ⟨cs, hc, wc⟩, _⟩ := Core3.Typed.prepareE?_typed ok (consume d Nat)
  refine ⟨valid, rfl, ?_, ?_⟩
  · intro j
    change Fin 1 at j
    cases Fin.eq_zero j
    exact ⟨_, (installed d).entryAt, .mk (fin := true) (sups := .nil) rfl⟩
  · intro a fi h atAddr code
    have mem := List.mem_of_getElem? atAddr
    rw [hc, hp] at mem
    rcases List.mem_append.mp mem with old | new
    · obtain ⟨_, wasm⟩ := wp fi old
      rw [code] at wasm
      cases wasm
    · obtain ⟨_, wasm⟩ := wc fi new
      rw [code] at wasm
      cases wasm

theorem boundary (P : Numerics.Profile) (code input : BitVec 32) :
    Boundary d.scalar (d.state (CanonHost (core3P P))) Wrapper.evalExport
      (Wrapper.args code input) (d.question code input) where
  wellFormed := by rw [state_mapH]; exact wellFormed d
  noImports := rfl
  signature := rfl
  arguments := rfl
  typed := rfl
  floatFreeParams := rfl
  floatFreeResults := rfl
  flatParams := by decide
  oneResult := by decide
  flatResults := by decide

theorem examplePrepared (e : ForthLinked.Example) :
    Core3.prepareE? {} e.module [] = some (e.store Empty, ForthLinked.exampleInst, none) := by
  cases e <;> kernel_rfl

end Silmaril.Wasm.ForthVMComponent.Linked.Proofs
