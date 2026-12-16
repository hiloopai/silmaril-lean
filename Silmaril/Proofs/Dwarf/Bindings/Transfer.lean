module

public import Silmaril.Dwarf.Bindings.Transfer.Defs
import Silmaril.Dwarf.Bindings.Projection.Thms
import Silmaril.Dwarf.Location.Thms
import Silmaril.Dwarf.Info.Thms

public section
namespace Silmaril.Proofs.Dwarf.Bindings.Transfer
open Silmaril.Dwarf Silmaril.Dwarf.Bindings Silmaril.Dwarf.Bindings.Transfer

private theorem bind_ok {α β ε : Type} (r : Except ε α) (f : α → Except ε β) (v : β) :
    (r >>= f) = .ok v ↔ ∃ x, r = .ok x ∧ f x = .ok v := by
  cases r <;> simp [bind, Except.bind]

private theorem mapError_ok {α ε δ : Type} (r : Except ε α) (f : ε → δ) (v : α) :
    r.mapError f = .ok v ↔ r = .ok v := by
  cases r <;> simp [Except.mapError]

private theorem ite_ok {α ε : Type} (p : Prop) [Decidable p] (yes no : Except ε α) (v : α) :
    (if p then yes else no) = .ok v ↔
      (p ∧ yes = .ok v) ∨ (¬p ∧ no = .ok v) := by
  split <;> simp_all

private theorem pure_ok {α ε : Type} (x y : α) :
    (pure x : Except ε α) = .ok y ↔ x = y := by
  change Except.ok x = Except.ok y ↔ _
  simp

variable {s : Snapshot} {t : Info.Target} {site : CallSite}

theorem scalar_sound {a : Info.Attribute} {v : Nat} (ok : scalar s t a = .ok v) :
    ScalarTrue s t a v := by
  simp [scalar, ite_ok, bind_ok, throw] at ok
  obtain ⟨form, ok⟩ := ok
  split at ok
  next bs bytes =>
    simp only [bind_ok, mapError_ok] at ok
    obtain ⟨ctx, hctx, d, hd, ok⟩ := ok
    refine ⟨bs, ctx, form, bytes, hctx, ?_⟩
    split at ok
    next e => exact .inl ⟨e, hd, (mapError_ok ..).mp ok⟩
    next r =>
      split at ok
      next allow => exact .inr ⟨allow, r, hd, (mapError_ok ..).mp ok⟩
      next => contradiction
    all_goals contradiction
  next => contradiction

private theorem targetAttribute_sound {a : Info.Attribute} (ok : targetAttribute t = .ok a) :
    (t.die.attribute 0x83 = some a ∧ t.die.attribute 0x84 = none) ∨
    (t.die.attribute 0x83 = none ∧ t.die.attribute 0x84 = some a) := by
  cases ha : t.die.attribute 0x83 <;> cases hb : t.die.attribute 0x84 <;>
    simp_all [targetAttribute]

theorem recoverCallee_sound {o : CallOrigin} {c : Callee}
    (ok : recoverCallee s t o = .ok c) : CalleeTrue s t o c := by
  cases o with
  | direct id =>
    simp only [recoverCallee, ite_ok, reduceCtorEq, and_false, or_false, Except.ok.injEq] at ok
    obtain ⟨attrs, rfl⟩ := ok
    exact ⟨rfl, attrs⟩
  | indirect _ | missing =>
    simp only [recoverCallee, bind_ok, mapError_ok, ite_ok, pure_ok, throw, reduceCtorEq,
      false_and, exists_false, and_false, false_or] at ok
    obtain ⟨a, ha, addr, hv, bound, eq⟩ := ok
    subst c
    exact ⟨by simp, rfl, by omega, a, targetAttribute_sound ha, scalar_sound hv⟩

theorem formal_sound {cat : Info.Catalog} {id : DieId}
    (ok : formal cat t = .ok (some id)) :
    ∃ a r f, t.die.attribute 0x80 = some a ∧ a.reference? = some r ∧
      Info.Resolved cat t.owner.header.id r f ∧ f.owner.header.id.space = .info ∧
      f.die.tag = 0x05 ∧ Projection.identity f = id := by
  unfold formal at ok
  split at ok
  next a ha =>
    split at ok
    next r hr =>
      simp only [bind_ok, mapError_ok, ite_ok, pure_ok, throw, reduceCtorEq,
        false_and, exists_false, and_false, false_or, Option.some.injEq] at ok
      obtain ⟨f, hf, space, tag, _, _, eq⟩ := ok
      exact ⟨a, r, f, ha, hr, Info.resolve_iff.mp hf, Classical.byContradiction space,
        Classical.byContradiction tag, eq⟩
    next => contradiction
  next => cases ok

private theorem checkValue_sound {v : Nat} (ok : checkValue s t v = .ok ()) :
    ∀ a, t.die.attribute 0x7e = some a → ScalarTrue s t a v := by
  intro a ha
  simp [checkValue, ha, bind_ok, ite_ok, throw, pure_ok] at ok
  exact scalar_sound ok

theorem checkPassed_sound {arg : Argument} (ok : checkPassed s site t arg = .ok ()) :
    ArgumentTrue s site t arg := by
  simp only [checkPassed, bind_ok, mapError_ok, ite_ok, throw, reduceCtorEq,
    false_and, exists_false, and_false, or_false] at ok
  obtain ⟨tag, _, _, f, hf, ⟨id, form⟩, ok⟩ := ok
  split at ok
  next layout hl =>
    simp only [ite_ok, bind_ok, reduceCtorEq, false_and, exists_false, and_false,
      or_false] at ok
    obtain ⟨physical, ok⟩ := ok
    split at ok
    next a ha =>
      simp only [bind_ok, mapError_ok, ite_ok, reduceCtorEq, false_and, exists_false,
        and_false, or_false] at ok
      obtain ⟨ls, hls, agree, verified, yes, hv⟩ := ok
      subst agree
      exact ⟨tag, id, form ▸ hf, checkValue_sound hv, layout, a, ls, hl, physical, ha, hls,
        (Location.verifyAtPC_iff ..).mp verified⟩
    next => contradiction
  next => contradiction

theorem checkArgument_sound {arg : Argument} (ok : checkArgument s site t arg = .ok ()) :
    ArgumentTrue s site t arg := by
  unfold checkArgument at ok
  split at ok
  · contradiction
  · exact checkPassed_sound ok

theorem checkArguments_sound {ts : List Info.Target} {args : List Argument}
    (ok : checkArguments s site ts args = .ok ()) : ArgumentsTrue s site ts args := by
  induction ts generalizing args with
  | nil => cases args <;> first | exact .nil | cases ok
  | cons t ts ih =>
    cases args with
    | nil => cases ok
    | cons arg args =>
      obtain ⟨_, head, rest⟩ := (bind_ok ..).mp ok
      exact .cons (checkArgument_sound head) (ih rest)

theorem argument_ids {ts : List Info.Target} {args : List Argument}
    (ok : ArgumentsTrue s site ts args) : args.map Argument.die = ts.map Projection.identity := by
  induction ok with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h.2.1, ih]

theorem validate_sound {profile : Info.Profile} {ids : List DieId} {key : CallKey}
    {truth : Result Event} (ok : Transfer.validate s profile ids key truth = .ok ()) :
    Transfer.Correct s profile ids key truth := by
  simp only [Transfer.validate, validateUsing, bind_ok, mapError_ok, ite_ok, throw, reduceCtorEq, false_and,
    exists_false, and_false, false_or, or_false] at ok
  obtain ⟨event, he, site, found, _, agrees, t, ht, size, callee, hc, eq, args⟩ := ok
  obtain ⟨rows, hp, valid, unique⟩ := (lookupCall_iff ..).mp found
  obtain ⟨well, _, order, all⟩ := projectCalls_sound hp
  exact ⟨well, event, rows, site, t, he, order, valid, all, unique, agrees,
    Projection.target_sound ht, size, eq ▸ recoverCallee_sound hc, checkArguments_sound args⟩

end Silmaril.Proofs.Dwarf.Bindings.Transfer
end
