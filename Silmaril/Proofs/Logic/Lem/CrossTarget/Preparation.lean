module

public import Silmaril.Logic.Lem.Standard.Defs

/-! Target-dependent empty-representation hints are invisible to datatype allocation. -/

namespace Silmaril.Logic.Lem.CrossTarget.Proofs
open Core Elaboration Datatype.Adapter

private abbrev hint (s : Scope) (ks : List Key) := {s with undefinedKeys := ks}
private def update {α} (ks : List Key) (p : α × Scope) := (p.1, hint p.2 ks)

variable {I : TypeModel} {heads : List TypeCtor} (t u : Surface.Target) (ks : List Key)

private theorem hint_modules (s : Scope) (a : Surface.ModuleAction) (ms : List Namespace) :
    (hint s ks).useModules a ms = hint (s.useModules a ms) ks := by
  have eq : ms.foldl Scope.publish (hint s ks) = hint (ms.foldl Scope.publish s) ks := by
    induction ms generalizing s with
    | nil => rfl
    | cons x xs ih => exact ih (s.publish x)
  cases a <;> first | rfl | simp only [Scope.useModules, eq]

private theorem scopes (n : Nat) (p : Protected I heads) (s : Scope) (ds : List Surface.Decl) :
    scanScope Scan.plain u n p (hint s ks) ds = (scanScope Scan.plain t n p s ds).map (update ks) := by
  induction n generalizing p s ds with
  | zero => cases ds <;> rfl
  | succ n ih =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      rcases d with ⟨l, node⟩
      cases node <;> try exact ih p s ds
      case moduleDef x body =>
        simp only [scanScope]
        rw [show (hint s ks).enter x.val = hint (s.enter x.val) ks from rfl, ih]
        cases scanScope Scan.plain t n p (s.enter x.val) body with
        | error e => rfl
        | ok q => exact ih q.1 (s.leave x.val q.2) ds
      case modules a paths =>
        simp only [scanScope, action, active]
        cases moduleGroup s.visible paths with
        | error e => rfl
        | ok q =>
          change scanScope Scan.plain u n p ((hint s ks).useModules a q.val) ds = _
          rw [hint_modules]
          exact ih p (s.useModules a q.val) ds
      case moduleAlias x y =>
        simp only [scanScope, action, active]
        split
        · rfl
        · rename_i m _ _
          split
          · exact ih p (s.putModule x.val m) ds
          · rfl
      case types defs =>
        simp only [scanScope]
        cases defs.head? with
        | none => rfl
        | some x =>
          cases Datatype.Source.elaborate s.path (environment p.plan.ledger s.visible defs) defs with
          | error _ =>
            cases p.plan.elaborateIndexed s.path (environment p.plan.ledger s.visible defs) defs with
            | error e =>
              dsimp only
              rw [show p.iterated? (hint s ks) defs = p.iterated? s defs by
                rcases defs with _ | ⟨d, _ | ⟨y, ys⟩⟩ <;> try rfl
                simp only [Protected.iterated?]
                cases (Datatype.Nested.check s.path (environment p.plan.ledger s.visible [d]) d).toOption <;> rfl]
              cases p.iterated? s defs with
              | none => rfl
              | some pair =>
                obtain ⟨q, pub⟩ := pair
                dsimp only
                rw [show availableTypes (hint s ks) defs = availableTypes s defs from rfl,
                    show pub.valid (hint s ks) = pub.valid s from rfl]
                split
                · rw [show (hint s ks).install pub (.types defs) = hint (s.install pub (.types defs)) ks by
                    unfold Scope.install; cases pub.pending <;> rfl]
                  exact ih q (s.install pub (.types defs)) ds
                · rfl
            | ok b =>
              dsimp only
              rw [show availableTypes (hint s ks) defs = availableTypes s defs from rfl,
                  show (indexedPublication b.val).valid (hint s ks) = (indexedPublication b.val).valid s from rfl]
              split
              · exact ih (p.advanceIndexed s (s.key x.name.val) defs b)
                  (s.install (indexedPublication b.val) (.types defs)) ds
              · rfl
          | ok b =>
            dsimp only
            rw [show availableTypes (hint s ks) defs = availableTypes s defs from rfl,
                show (publication b).valid (hint s ks) = (publication b).valid s from rfl]
            split
            · exact ih (p.advance s (s.key x.name.val) defs b) (s.install (publication b) (.types defs)) ds
            · rfl

private theorem files (cs : List TypeCtor) (n : Nat) (p : Protected I heads) (reg : Registry)
    (fs : List Surface.File) : prepareFiles u cs n p reg fs = prepareFiles t cs n p reg fs := by
  induction n generalizing p reg fs with
  | zero => cases fs <;> rfl
  | succ n ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      simp only [prepareFiles, scanFiles]
      cases pick reg (f :: fs) with
      | none => rfl
      | some r =>
        dsimp only
        cases moduleName r.file with
        | none => rfl
        | some name =>
          dsimp only
          let start (a : Surface.Target) :=
            fileScope reg (World.start {target := a, builtins := cs, typeBindings := p.plan.mixedBuiltins}
              p.plan.types) r.file name
          have eq : start u = hint (start t) (start u).undefinedKeys := rfl
          rw [show fileScope reg _ r.file name = _ from eq, scopes t u]
          cases scanScope Scan.plain t (4 * r.file.source.utf8ByteSize + 1) p (start t) r.file.decls with
          | error e => rfl
          | ok q => exact ih q.1 _ _

public theorem prepareOver_eq (fs : List Surface.File) (cs : List TypeCtor) (external : Datatype.Source.Env) :
    prepareOver u I fs heads cs external = prepareOver t I fs heads cs external := by
  simp only [prepareOver, files t u]

open Indreln.Source.Adapter (Layouts)
variable {target : Surface.Target} {full : Option ((D : TypeModel) → Standard.Predicates D)}
    {rr : Option (Standard.RealModel target)} {profile : Standard.Profile target}

private theorem map_inv {α β : Type _} {f : α → β} {x : Check α} {v} (h : x.map f = .ok v) :
    ∃ i, x = .ok i ∧ f i = v := by
  cases x <;> cases h; exact ⟨_, rfl, rfl⟩

private theorem prepared_layouts {fs} {p : Standard.Prepared target}
    (pre : Standard.prepare target fs full rr profile = .ok p) :
    Layouts.prepare target fs = .ok p.layouts := by
  unfold Standard.prepare at pre
  dsimp only at pre
  split at pre
  · cases pre
  · cases h : Layouts.prepare target fs with
    | error e => rw [h] at pre; cases pre
    | ok ls =>
      rw [h] at pre
      simp only [Except.bind] at pre
      split at pre
      · obtain ⟨_, _, eq⟩ := map_inv pre
        cases eq; rfl
      · cases pre

public theorem prepared_same {fs t u} {p : Standard.Prepared t} {q : Standard.Prepared u}
    {a : Standard.Profile t} {b : Standard.Profile u} {f g r s}
    (left : Standard.prepare t fs f r a = .ok p)
    (right : Standard.prepare u fs g s b = .ok q)
    (eq : p.layouts = q.layouts) (words : a.words? = b.words?) :
    p.types = q.types ∧ HEq p.results? q.results? := by
  cases a; cases b; cases words
  have hl := prepared_layouts left
  have il := prepared_layouts right
  rw [← eq] at il
  generalize p.layouts = ls at hl il
  unfold Standard.prepare at left right
  dsimp only at left right
  split at left
  · cases left
  split at right
  · cases right
  rw [hl] at left
  rw [il] at right
  simp only [Except.bind] at left right
  rw [prepareOver_eq t u] at right
  split at left
  · rename_i plan ok
    simp only [ok] at right
    obtain ⟨x, hx, rfl⟩ := map_inv left
    rw [hx] at right
    cases right
    exact ⟨rfl, .rfl⟩
  · cases left

end Silmaril.Logic.Lem.CrossTarget.Proofs
