module

public import Silmaril.Wasm.Component.ForthEngine.Surface.Defs
import Silmaril.Wasm.Verify.Kernel.Defs

/-! # Preparing the Forth Component frame and direct lifts -/

public section
namespace Silmaril.Wasm.ForthEngineComponent.Proofs
open Component Component.Runtime Component.Reference.DirectLift
open Execution.ForthEngine
open Silmaril.Proofs.Wasm.Component.Reference (liftedFt)

variable {registered : Bool} {e : Method} {addr : Method → Nat}

theorem methodExports_lookup (h : e ∈ Method.all registered) :
    (methodExports registered).lookup e.name = some ⟨e.ordinal⟩ := by
  cases e with
  | call m => cases m <;> cases registered <;> rfl
  | «initialize» =>
    cases registered
    · contradiction
    · rfl

theorem methodFuncs_get (h : e ∈ Method.all registered) :
    (methodFuncs registered addr)[e.ordinal]? =
      some (.lifted (addr e) (liftedFt e.export_) {} ⟨0⟩) := by
  cases e with
  | call m => cases m <;> cases registered <;> rfl
  | «initialize» =>
    cases registered
    · contradiction
    · rfl

theorem lookup_func {mi : Execution.Core.ModuleInst} {name : String} {a : Nat}
    (h : Game.Accept.exportFunc? mi name = some a) :
    Instantiate.lookupExport? (Engine.Core3.instExports mi) name = some (.func a) := by
  unfold Game.Accept.exportFunc? at h
  unfold Instantiate.lookupExport? Engine.Core3.instExports
  generalize mi.exports = es at *
  induction es with
  | nil => cases h
  | cons x xs ih =>
    by_cases he : x.name = name
    · simp [he] at h ⊢
      cases ha : x.addr <;> simp [ha] at h
      simp [h]
    · simp [he] at h
      have hn : (name == x.name) = false := by simpa using Ne.symm he
      simp [List.lookup_cons, hn, ih h]

private structure Shape (s : Root.State) (mods insts : Nat) : Prop where
  modules : s.frame.coreModules.length = mods
  instances : s.frame.coreInstances.length = insts
  coreFuncs : s.frame.coreFuncs = []
  types : s.frame.types = []
  funcs : s.frame.funcs = []
  arena : s.funcs = []
  exports : s.exports = []

private def Growth (d : Syntax.Definition Wasm.Module) (mods insts : Nat) : Prop :=
  ∀ {args s t n k}, Root.step? args s d = some t → Shape s n k → Shape t (n + mods) (k + insts)

private theorem typeShape (ty) : Growth (.coreType ty) 0 0 := by
  intro _ _ _ _ _ h hs
  cases h
  exact ⟨hs.modules, hs.instances, hs.coreFuncs, hs.types, hs.funcs, hs.arena, hs.exports⟩

private theorem importShape (n i) : Growth (.import_ n (.coreModule i)) 1 0 := by
  intro _ _ _ _ _ h hs
  simp only [Root.step?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · cases h
    exact ⟨by simp [hs.modules], hs.instances, hs.coreFuncs, hs.types, hs.funcs, hs.arena, hs.exports⟩
  · cases h

private theorem instanceShape (i ws) : Growth (.coreInstance (.instantiate i ws)) 0 1 := by
  intro _ _ _ _ _ h hs
  simp only [Root.step?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, h⟩ := h
  split at h
  · cases h
    exact ⟨hs.modules, by simp [hs.instances], hs.coreFuncs, hs.types, hs.funcs, hs.arena, hs.exports⟩
  · cases h

variable {args : Root.Args} {s t : Root.State}

private theorem mapShape {α : Type} {xs : List α} {f : α → Syntax.Definition Wasm.Module}
    {a b n k} (run : (xs.map f).foldlM (Root.step? args) s = some t)
    (hs : Shape s n k) (hg : ∀ x, Growth (f x) a b) :
    Shape t (n + xs.length * a) (k + xs.length * b) := by
  induction xs generalizing s n k with
  | nil => cases run; simpa using hs
  | cons x xs ih =>
    simp only [List.map_cons, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, head, tail⟩ := run
    simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih tail (hg x head hs)

private theorem dictionaryShape {ws : Words.Table} (h : Root.prepare? (dictionaries ws) args = some s) :
    Shape s (providers ws).length (providers ws).length := by
  simp only [Root.prepare?, dictionaries, List.foldlM_append, List.mapIdx_eq_zipIdx_map,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, ⟨_, ht, hm⟩, hi⟩ := h
  have zero : Shape {} 0 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have types := mapShape ht zero fun _ => typeShape _
  have mods := mapShape hm types fun _ => importShape _ _
  have insts := mapShape hi mods fun _ => instanceShape _ _
  simpa using insts

variable {ws : Words.Table} {m : Wasm.Module} {imports : List Execution.Core.ExternAddr}
  {shared : Execution.Core.Store (CanonHost Root.engine)} {mi : Execution.Core.ModuleInst}

private theorem installShape
    (hp : Root.prepare? (dictionaries ws) args = some s)
    (hw : Instantiate.coreImportsFor? (E := Root.engine) s.shared m (wires ws) s.frame = some imports)
    (hm : Engine.Core3.prepareE? s.shared m imports = some (shared, mi, none)) :
    ∃ t, Root.prepare? (install ws m) args = some t ∧ t.shared = shared ∧
      Shape t ((providers ws).length + 1) ((providers ws).length + 1) ∧
      t.frame.coreInstance? (providers ws).length = some (Engine.Core3.instExports mi) := by
  have hs := dictionaryShape hp
  let mod : Root.engine.Module := m
  let u := { s with frame.coreModules := s.frame.coreModules ++ [mod] }
  let t := { u with frame.coreInstances := u.frame.coreInstances ++ [Root.engine.exports mi], shared }
  refine ⟨t, ?_, rfl, ?_, ?_⟩
  · unfold Root.prepare? install
    rw [List.foldlM_append]
    change (Root.prepare? (dictionaries ws) args).bind _ = _
    rw [hp]
    have hmod : u.frame.coreModule? (providers ws).length = some mod := by
      simp [u, Instantiate.Frame.coreModule?, ← hs.modules]
    change (Root.step? args u (.coreInstance (.instantiate (providers ws).length (wires ws)))).bind _ = _
    simp only [Root.step?, hmod, Option.bind_eq_bind, Option.bind_some]
    change ((Instantiate.coreImportsFor? (E := Root.engine) s.shared m (wires ws) s.frame).bind _).bind _ = _
    rw [hw]
    change ((Engine.Core3.prepareE? s.shared m imports).bind _).bind _ = _
    rw [hm]
    rfl
  · exact ⟨by simp [t, u, hs.modules], by simp [t, u, hs.instances], hs.coreFuncs,
      hs.types, hs.funcs, hs.arena, hs.exports⟩
  · simp [t, u, Instantiate.Frame.coreInstance?, ← hs.instances]
    rfl

private theorem aliases {addr : Method → Root.engine.FuncAddr} (ms : List Method) {i : Nat}
    (hi : s.frame.coreInstance? i = some (Root.engine.exports mi))
    (ha : ∀ e ∈ ms, Game.Accept.exportFunc? mi e.name = some (addr e)) :
    (ms.map fun e => Syntax.Definition.alias (.coreExport i e.name .func)).foldlM
      (Root.step? args) s = some { s with frame.coreFuncs := s.frame.coreFuncs ++ ms.map addr } := by
  induction ms generalizing s with
  | nil => rcases s with ⟨⟨⟩, _, _, _⟩; simp
  | cons e ms ih =>
    have step : Root.step? args s (.alias (.coreExport i e.name .func)) =
        some { s with frame.coreFuncs := s.frame.coreFuncs ++ [addr e] } := by
      simp only [Root.step?, hi, Option.bind_eq_bind, Option.bind_some]
      have hv : Instantiate.lookupExport? (Root.engine.exports mi) e.name =
          some (Execution.Core.ExternAddr.func (addr e)) := lookup_func (ha _ List.mem_cons_self)
      rw [hv]
      rfl
    simp only [List.map_cons, List.foldlM_cons, step, Option.bind_eq_bind, Option.bind_some]
    rw [ih (s := { s with frame.coreFuncs := s.frame.coreFuncs ++ [addr e] }) hi
      (fun x hx => ha _ (List.mem_cons_of_mem _ hx))]
    simp

private def lifts (registered : Bool) : Reference.Core3Component :=
  let ms := Method.all registered
  (ms.map fun m => .type (.func (Conformance.ToRef.funcType m.signature))) ++
  (ms.map fun m => .canon (.lift m.ordinal [] m.ordinal)) ++
  (ms.map fun m => .export_ { name := m.name } ⟨.func, m.ordinal⟩ none)

private def aliased (s : Root.State) (registered : Bool) (addr : Method → Nat) : Root.State :=
  { frame := { s.frame with coreFuncs := (Method.all registered).map addr, types := [], funcs := [] },
    shared := s.shared }

private def lifted (s : Root.State) (registered : Bool) (addr : Method → Nat) : Root.State :=
  let exports := methodExports registered
  let ids := exports.map Prod.snd
  { frame := { (aliased s registered addr).frame with
      types := (Method.all registered).map fun e => .func (liftedFt e.export_)
      funcs := ids ++ ids }
    shared := s.shared, funcs := methodFuncs registered addr, exports }

private theorem lift_methods :
    (lifts registered).foldlM (Root.step? args) (aliased s registered addr) =
      some (lifted s registered addr) := by
  cases registered <;> kernel_rfl

theorem prepare_surface {p : Root.State}
    (hp : Root.prepare? (dictionaries ws) args = some p)
    (hw : Instantiate.coreImportsFor? (E := Root.engine) p.shared m (wires ws) p.frame = some imports)
    (hm : Engine.Core3.prepareE? p.shared m imports = some (shared, mi, none))
    (ha : ∀ e ∈ Method.all registered, Game.Accept.exportFunc? mi e.name = some (addr e)) :
    ∃ s, Root.prepare? (component ws registered m) args = some s ∧
      s.shared = shared ∧ s.exports = methodExports registered ∧ s.funcs = methodFuncs registered addr := by
  obtain ⟨s, prep, store, layout, lookup⟩ := installShape hp hw hm
  refine ⟨lifted s registered addr, ?_, store, rfl, rfl⟩
  let xs := (Method.all registered).map fun e =>
    Syntax.Definition.alias (M := Wasm.Module) (.coreExport (providers ws).length e.name .func)
  have has : xs.foldlM (Root.step? args) s = some (aliased s registered addr) := by
    have h := aliases (args := args) (addr := addr) (Method.all registered) lookup ha
    simpa [xs, aliased, layout.coreFuncs, layout.funcs, layout.types, layout.arena, layout.exports] using h
  have split : surface (providers ws).length registered = xs ++ lifts registered := by
    simp only [surface, xs, lifts, List.append_assoc]
  unfold Root.prepare? component
  rw [split, List.foldlM_append]
  change (Root.prepare? (install ws m) args).bind _ = _
  simp only [prep, Option.bind_some, List.foldlM_append, Option.bind_eq_bind, has, lift_methods]

end Silmaril.Wasm.ForthEngineComponent.Proofs
