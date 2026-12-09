module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Thms
import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead

open Silmaril.Cerberus Core Core.Dynamics
open Bmc Bmc.Preexec Bmc.GlobalScalarInit Bmc.GlobalScalarInit.BodyRead Bmc.InitializedPointers

variable {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Env}

theorem loadBody_iff (loc : Loc) (marker : Option Nat) (body : Body) (l : Load) :
    loadBody loc marker body = some l ↔
      l.procedureLoc = loc ∧ l.marker = marker ∧ body = l.body := by
  constructor
  · intro h
    unfold loadBody at h
    split at h
    next => cases h; exact ⟨rfl, rfl, rfl⟩
    next => contradiction
  · rcases l with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem select_iff (file : TypedFile) (fn : Sym) (l : Load) :
    BodyRead.select file fn = some l ↔ BodyRead.Matches file fn l := by
  constructor
  · intro h
    unfold BodyRead.select at h
    split at h
    next hsig =>
      obtain ⟨hcc, hinfo⟩ := Bool.and_eq_true_iff.mp hsig
      split at h
      next hd =>
        obtain ⟨hloc, hm, hb⟩ := (loadBody_iff _ _ _ _).mp h
        exact ⟨beq_iff_eq.mp hcc, hinfo, by simpa [Load.declaration, hloc, hm, ← hb] using hd⟩
      next => contradiction
    next => contradiction
  · rintro ⟨hcc, hinfo, hd⟩
    simp only [BodyRead.select, hcc, hinfo, beq_self_eq_true, Bool.and_self, ite_true]
    rw [hd]
    exact (loadBody_iff _ _ _ _).mpr ⟨rfl, rfl, rfl⟩

private theorem insert_alias (env : Env) (s k : Sym) (v : Val) (h : s.key = k.key) :
    (env.insert k v).lookup s = some v := by
  have he := congrArg (fun key => Finmap.lookup key (env.insert k v)) h
  exact he.trans (Map.lookup_insert _ _ _)

theorem entry_lookup (g : Projected) (ambient : Env) (s : Sym) :
    (entryEnv g ambient).lookup s =
      if s.key = g.sourceDecl.name.key then some (value g) else ambient.lookup s := by
  change (ambient.insert g.sourceDecl.name (value g)).lookup s = _
  split
  next h => exact insert_alias _ _ _ _ h
  next h => exact Map.lookup_insert_of_key_ne _ _ h

theorem bind_globs (g : Projected) (h : GlobalScalarInit.Matches file conversion g.sourceDecl)
    (ambient : Env) (program : Program) (fuel : Nat) :
    ∃ ptrBinds intBinds,
      matchPattern (pointerPattern g) (value g) = some ptrBinds ∧
      matchPattern (literalPattern g) (DirectScalarCandidate.specifiedInt g.sourceDecl.shape.literal) = some intBinds ∧
      evalUpdate ∅ (fuel + 1) program (returned g) (extendEnv intBinds (extendEnv ptrBinds ambient)) = .ok (value g) ∧
      (entryEnv g ambient).lookup g.sourceDecl.name = some (value g) := by
  have hv := of_decide_eq_true (Bool.and_eq_true_iff.mp h.2.1).1
  have hret : g.sourceDecl.shape.returned.key = g.sourceDecl.shape.pointer.key := hv.2.2.2.2.2.2.1
  have hne : g.sourceDecl.shape.returned.key ≠ g.sourceDecl.shape.value.key := hret ▸ hv.2.2.1
  refine ⟨[(g.sourceDecl.shape.pointer, value g)],
    [(g.sourceDecl.shape.value, DirectScalarCandidate.specifiedInt g.sourceDecl.shape.literal)], rfl, rfl, ?_, ?_⟩
  · have hlookup : ((ambient.insert g.sourceDecl.shape.pointer (value g)).insert g.sourceDecl.shape.value
        (DirectScalarCandidate.specifiedInt g.sourceDecl.shape.literal)).lookup g.sourceDecl.shape.returned = some (value g) :=
      (Map.lookup_insert_of_key_ne _ _ hne).trans (insert_alias _ _ _ _ hret)
    exact (InitializedPointerEnv.eval_symbol_iff _ _ program fuel (fields g)).mpr
      ((InitializedPointerEnv.snapshot_iff _ _ _).mpr hlookup)
  · simp [entry_lookup]

theorem read_pointer_iff (g : Projected) (l : Load) (env : Env) (f : ObjectFields) :
    readPointer g l env = some f ↔
      l.Keys g ∧ env.lookup l.globalRef = some (value g) ∧ f = fields g := by
  rw [show env.lookup l.globalRef = some (value g) ↔
      InitializedPointerEnv.snapshot env l.globalRef.key = some (.objectPointer (fields g)) from
    (InitializedPointerEnv.snapshot_iff env l.globalRef (fields g)).symm]
  by_cases hk : l.Keys g
  · cases hs : InitializedPointerEnv.snapshot env l.globalRef.key with
    | none => simp [readPointer, hk, resolve, hs]
    | some b =>
      cases b with
      | other => simp [readPointer, hk, resolve, hs]
      | objectPointer field =>
        by_cases he : field = fields g <;> simp [readPointer, hk, resolve, hs, he, eq_comm]
  · simp [readPointer, hk]

theorem actual_load (p : Prepared file conversion fn o ambient) (program : Program) (fuel : Nat) :
    file.funs.lookup fn = some p.load.declaration ∧
    Bmc.CoreVariadic.occurrences [] p.load.body = [([1], p.load.action)] ∧
    CoreActionMetadata.Classifies p.id p.load.action (p.load.entry p.id) ∧ p.load.Keys p.global ∧
    (∃ binds,
      evalUpdate ∅ (fuel + 1) program (.mk p.load.globalAnn () (.sym p.load.globalRef)) (entryEnv p.global ambient) =
        .ok (value p.global) ∧ matchPattern p.load.pattern (value p.global) = some binds ∧
      evalUpdate ∅ (fuel + 1) program (.mk p.load.pointerAnn () (.sym p.load.pointer))
        (extendEnv binds (entryEnv p.global ambient)) = .ok (value p.global)) ∧
    p.span = p.global.span ∧ p.site = some ⟨.int, p.global.pointer.2.index,
      p.global.observed.lo, p.global.observed.hi⟩ := by
  obtain ⟨hk, hv, he⟩ := (read_pointer_iff _ _ _ _).mp p.checked
  refine ⟨((select_iff _ _ _).mp p.selected).2.2, ?_, .load .., hk, ?_, ?_, ?_⟩
  · simp [Load.body, Bmc.CoreVariadic.occurrences, CoreAdapter.child]
  · refine ⟨[(p.load.binder, value p.global)], ?_, rfl, ?_⟩
    · exact (InitializedPointerEnv.eval_symbol_iff _ _ program fuel (fields p.global)).mpr
        ((InitializedPointerEnv.snapshot_iff _ _ _).mpr hv)
    · have hl : (extendEnv [(p.load.binder, value p.global)] (entryEnv p.global ambient)).lookup p.load.pointer =
          some (value p.global) := insert_alias _ _ _ _ hk.2.1
      exact (InitializedPointerEnv.eval_symbol_iff _ _ program fuel (fields p.global)).mpr
        ((InitializedPointerEnv.snapshot_iff _ _ _).mpr hl)
  · simp [Prepared.span, he, Cell.addressSpan, fields, target, Projected.pointer, Projected.span, Int.add_sub_assoc]
  · simp [Prepared.site, he, Cell.site, fields, target]

theorem carrier (p : Prepared file conversion fn o ambient) (thread : Nat) :
    (p.preexec thread).initialActions = [p.global.action .create] ∧
    (p.preexec thread).actions = [p.global.action .store, p.bodyAction] ∧
    (p.preexec thread).po = [(p.global.aid .store, p.id)] := by
  have hf : p.global.fresh (p.tail thread) := by
    intro a ha
    rw [Prepared.tail] at ha
    cases List.mem_singleton.mp ha
    exact p.fresh
  obtain ⟨hi, ho⟩ := p.global.partition (thread + 1) (p.tail thread) (Nat.succ_ne_zero thread) hf
  refine ⟨hi, ho, ?_⟩
  have hne : p.global.aid .store ≠ p.global.aid .create := p.global.checked.1.symm
  simp [Prepared.preexec, Prepared.tail, Projected.source, Projected.walk, Fragment.seq, cartesian,
    SourceInput.build, Prepared.bodyAction, Load.entry, Projected.action, Projected.entry,
    hne, p.fresh.1]

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead
