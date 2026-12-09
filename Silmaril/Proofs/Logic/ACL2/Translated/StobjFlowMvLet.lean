module

public import Silmaril.Logic.ACL2.Translated.StobjFlow.MvLet.Defs
public import Silmaril.Logic.ACL2.Translated.StobjFlow.Mv.Thms
public import Silmaril.Proofs.Logic.ACL2.Translated.StobjFlow

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.Translated.StobjFlow

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Translated Silmaril.Logic.ACL2.Translated.Guards
open Silmaril.Logic.ACL2.Translated.StobjFlow Silmaril.Logic.ACL2.Standard

variable {S : Signature} (M : Interpretation S) (G : GuardTable S) (T : FlowTable S) (MT : MvTable S)
  (stobjs : List Name) (R : Name → Object → Bool) (mvNth : Name)

theorem mvCall_sound (law : TableLaw M G T R) (mvLaw : MvTableLaw M G T MT R) {scope : List Name} :
    ∀ {raw : Raw} (c : Checked S scope raw) (env : Fin scope.length → Object)
      (outs : List (Option Name)) (value : Object),
      mvCall stobjs T MT c = some outs → Recognized stobjs R env → guarded M G env c = some value →
      MvResult R outs value
  | _, .call (.external declared) args, env, outs, value, hc, hr, hg => by
    simp only [mvCall] at hc
    split at hc
    · rename_i declaredOuts hmt
      split at hc
      · rename_i hcond
        cases hc
        simp only [Bool.and_eq_true] at hcond
        cases hv : guardedArgs M G env args <;> simp only [guarded, hv, Option.bind_eq_bind,
          Option.bind_none, Option.bind_some, reduceCtorEq] at hg
        rename_i values
        split at hg
        · rename_i hguard
          cases hg
          exact mvLaw _ values _ hmt hguard
            (flowArgs_sound M G T stobjs R law args env _ values hcond.1.2 hr hv)
        · cases hg
      · cases hc
    · cases hc
  | _, .call (.primitive _ _ _) _, _, _, _, hc, _, _ => by simp [mvCall] at hc
  | _, .var _ _, _, _, _, hc, _, _ => by simp [mvCall] at hc
  | _, .quote _ _, _, _, _, hc, _, _ => by simp [mvCall] at hc
  | _, .ite _ _ _, _, _, _, hc, _, _ => by simp [mvCall] at hc
  | _, .lambda _ _ _ _, _, _, _, hc, _, _ => by simp [mvCall] at hc

theorem mvCallArgs_sound (law : TableLaw M G T R) (mvLaw : MvTableLaw M G T MT R) {scope : List Name} :
    ∀ {raw : RawArgs} (args : CheckedArgs S scope raw) (env : Fin scope.length → Object)
      (outs : List (Option Name)) (values : Fin raw.arity → Object),
      mvCallArgs stobjs T MT args = some outs → Recognized stobjs R env →
      guardedArgs M G env args = some values → ∀ i, MvResult R outs (values i)
  | _, .nil, _, _, _, hc, _, _, _ => by simp [mvCallArgs] at hc
  | _, .cons call .nil, env, outs, values, hc, hr, hv, i => by
    simp only [mvCallArgs] at hc
    cases hh : guarded M G env call with
    | none => simp [guardedArgs, hh, Option.bind] at hv
    | some v =>
    simp only [guardedArgs, hh, Option.bind_eq_bind, Option.bind, Option.pure_def] at hv
    have hv := Option.some.inj hv
    subst hv
    match i with
    | ⟨0, _⟩ => exact mvCall_sound M G T MT stobjs R law mvLaw call env outs v hc hr hh
  | _, .cons _ (.cons _ _), _, _, _, hc, _, _, _ => by simp [mvCallArgs] at hc

theorem projectionArgs_sound {scope : List Name} :
    ∀ {raw : RawArgs} (args : CheckedArgs S scope raw) (env : Fin scope.length → Object) (j : Nat)
      (values : Fin raw.arity → Object),
      projectionArgs j args = true → guardedArgs M G env args = some values →
      ∃ two : raw.arity = 2, values (Fin.cast two.symm 0) = Object.integer j ∧
        ∃ slot, values (Fin.cast two.symm 1) = env slot
  | _, .nil, _, _, _, hp, _ => by simp [projectionArgs] at hp
  | _, .cons index rest, env, j, values, hp, hv => by
    simp only [projectionArgs, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hq, hl⟩ := hp
    cases index with
    | quote value _ =>
      simp only [quoted?, Option.some.injEq] at hq
      subst hq
      cases rest with
      | nil => simp [lastLocal] at hl
      | cons loc more =>
        cases more with
        | cons _ _ => simp [lastLocal] at hl
        | nil =>
          cases loc with
          | var slot _ =>
            simp only [guardedArgs, guarded, Option.bind_eq_bind, Option.bind, Option.pure_def] at hv
            have hv := Option.some.inj hv
            subst hv
            exact ⟨rfl, rfl, slot, rfl⟩
          | quote _ _ => simp [lastLocal, isLocal] at hl
          | ite _ _ _ => simp [lastLocal, isLocal] at hl
          | call _ _ => simp [lastLocal, isLocal] at hl
          | lambda _ _ _ _ => simp [lastLocal, isLocal] at hl
    | var _ _ => simp [quoted?] at hq
    | ite _ _ _ => simp [quoted?] at hq
    | call _ _ => simp [quoted?] at hq
    | lambda _ _ _ _ => simp [quoted?] at hq

theorem projection_sound (nth : NthLaw M mvNth) {scope : List Name} :
    ∀ {raw : Raw} (c : Checked S scope raw) (env : Fin scope.length → Object) (j : Nat) (value : Object),
      projection mvNth j c = true → guarded M G env c = some value →
      ∃ slot, value = (Object.integer j).mvNth (env slot)
  | _, .call (name := name) (.external declared) args, env, j, value, hp, hg => by
    simp only [projection, Bool.and_eq_true, decide_eq_true_eq] at hp
    cases hv : guardedArgs M G env args <;> simp only [guarded, hv, Option.bind_eq_bind,
      Option.bind_none, Option.bind_some, reduceCtorEq] at hg
    rename_i values
    split at hg
    · cases hg
      obtain ⟨two, hj, slot, hslot⟩ := projectionArgs_sound M G args env j values hp.2 hv
      obtain ⟨_, heval⟩ := nth ⟨name, declared⟩ values hp.1
      exact ⟨slot, heval.trans (by rw [hj, hslot])⟩
    · cases hg
  | _, .call (.primitive _ _ _) _, _, _, _, hp, _ => by simp [projection] at hp
  | _, .var _ _, _, _, _, hp, _ => by simp [projection] at hp
  | _, .quote _ _, _, _, _, hp, _ => by simp [projection] at hp
  | _, .ite _ _ _, _, _, _, hp, _ => by simp [projection] at hp
  | _, .lambda _ _ _ _, _, _, _, hp, _ => by simp [projection] at hp

theorem projections_sound (nth : NthLaw M mvNth) {scope : List Name} :
    ∀ (j : Nat) {raw : RawArgs} (args : CheckedArgs S scope raw) (env : Fin scope.length → Object)
      (values : Fin raw.arity → Object),
      projections mvNth j args = true → guardedArgs M G env args = some values →
      ∀ k : Fin raw.arity, ∃ slot, values k = (Object.integer ((j + k.val : Nat) : Int)).mvNth (env slot)
  | _, _, .nil, _, _, _, _, k => k.elim0
  | j, _, .cons head tail, env, values, hp, hv, k => by
    simp only [projections, Bool.and_eq_true] at hp
    cases hh : guarded M G env head with
    | none => simp [guardedArgs, hh, Option.bind] at hv
    | some v =>
    cases ht : guardedArgs M G env tail with
    | none => simp [guardedArgs, hh, ht, Option.bind] at hv
    | some vs =>
    simp only [guardedArgs, hh, ht, Option.bind_eq_bind, Option.bind, Option.pure_def] at hv
    have hv := Option.some.inj hv
    subst hv
    refine Fin.cases ?_ (fun k => ?_) k
    · simpa using projection_sound M G mvNth nth head env j v hp.1 hh
    · obtain ⟨slot, h⟩ := projections_sound nth (j + 1) tail env vs hp.2 ht k
      refine ⟨slot, ?_⟩
      simp only [Fin.cases_succ, Fin.val_succ, h]
      congr 3
      omega

theorem bindsOuts_get : ∀ (outs : List (Option Name)) (binders : List Name),
    bindsOuts stobjs outs binders = true →
    ∀ k : Fin binders.length, binders.get k ∈ stobjs → outs[k.val]? = some (some (binders.get k))
  | [], [], _, k, _ => k.elim0
  | some s :: outs, binder :: binders, h, k, mem => by
    simp only [bindsOuts, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    refine Fin.cases ?_ (fun k mem => ?_) k mem
    · intro _
      rfl
    · simpa using bindsOuts_get outs binders h k mem
  | none :: outs, binder :: binders, h, k, mem => by
    simp only [bindsOuts, Bool.and_eq_true, decide_eq_true_eq] at h
    refine Fin.cases ?_ (fun k mem => ?_) k mem
    · intro mem
      exact absurd mem h.1
    · simpa using bindsOuts_get outs binders h.2 k mem
  | [], _ :: _, h, _, _ => by simp [bindsOuts] at h
  | _ :: _, [], h, _, _ => by simp [bindsOuts] at h

theorem mvBinding_sound (law : TableLaw M G T R) (nth : NthLaw M mvNth) (outs : List (Option Name))
    {scope : List Name} :
    ∀ {raw : Raw} (c : Checked S scope raw) (env : Fin scope.length → Object) (kind : Option Name)
      (value : Object),
      mvBinding stobjs T MT mvNth outs c = some kind → (∀ slot, MvResult R outs (env slot)) →
      guarded M G env c = some value → ∀ s, kind = some s → R s value = true
  | _, .lambda (formals := binders) _ arity body args, env, kind, value, h, hres, hg => by
    simp only [mvBinding] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨hb, hp⟩, _⟩ := hcond
      cases hflow : flow stobjs T body with
      | none => simp [hflow] at h
      | some bodyKind =>
        simp only [hflow] at h
        split at h
        · cases h
          cases hv : guardedArgs M G env args <;> simp only [guarded, hv, Option.bind_eq_bind,
            Option.bind_none, Option.bind_some, reduceCtorEq] at hg
          rename_i values
          refine flow_sound M G T stobjs R law body _ _ value hflow ?_ hg
          intro i mem
          obtain ⟨slot, hslot⟩ := projections_sound M G mvNth nth 0 args env values hp hv (i.cast arity)
          have hout := bindsOuts_get stobjs outs binders hb i mem
          show R (binders.get i) (values (Fin.cast arity i)) = true
          rw [hslot]
          simpa using mvNth_recognized R (hres slot) i.val hout
        · cases h
    · cases h
  | _, .var _ _, _, _, _, h, _, _ => by simp [mvBinding] at h
  | _, .quote _ _, _, _, _, h, _, _ => by simp [mvBinding] at h
  | _, .ite _ _ _, _, _, _, h, _, _ => by simp [mvBinding] at h
  | _, .call _ _, _, _, _, h, _, _ => by simp [mvBinding] at h

theorem mvLet_sound (law : TableLaw M G T R) (mvLaw : MvTableLaw M G T MT R) (nth : NthLaw M mvNth)
    {scope : List Name} :
    ∀ {raw : Raw} (c : Checked S scope raw) (env : Fin scope.length → Object) (kind : Option Name)
      (value : Object),
      mvLet stobjs T MT mvNth c = some kind → Recognized stobjs R env → guarded M G env c = some value →
      ∀ s, kind = some s → R s value = true
  | _, .lambda _ arity inner args, env, kind, value, h, hr, hg => by
    simp only [mvLet] at h
    split at h
    · rename_i outs hcall
      cases hv : guardedArgs M G env args <;> simp only [guarded, hv, Option.bind_eq_bind,
        Option.bind_none, Option.bind_some, reduceCtorEq] at hg
      rename_i values
      exact mvBinding_sound M G T MT stobjs R mvNth law nth outs inner _ kind value h
        (fun slot => mvCallArgs_sound M G T MT stobjs R law mvLaw args env outs values hcall hr hv _) hg
    · cases h
  | _, .var _ _, _, _, _, h, _, _ => by simp [mvLet] at h
  | _, .quote _ _, _, _, _, h, _, _ => by simp [mvLet] at h
  | _, .ite _ _ _, _, _, _, h, _, _ => by simp [mvLet] at h
  | _, .call _ _, _, _, _, h, _, _ => by simp [mvLet] at h

theorem flowCaller_sound (law : TableLaw M G T R) (mvLaw : MvTableLaw M G T MT R) (nth : NthLaw M mvNth)
    {scope : List Name} {raw : Raw} (c : Checked S scope raw) (env : Fin scope.length → Object)
    (kind : Option Name) (value : Object) (h : flowCaller stobjs T MT mvNth c = some kind)
    (hr : Recognized stobjs R env) (hg : guarded M G env c = some value) :
    ∀ s, kind = some s → R s value = true := by
  simp only [flowCaller] at h
  cases hlet : mvLet stobjs T MT mvNth c with
  | some k =>
    simp only [hlet, Option.some.injEq] at h
    subst h
    exact mvLet_sound M G T MT stobjs R mvNth law mvLaw nth c env k value hlet hr hg
  | none =>
    simp only [hlet] at h
    split at h
    · exact flow_sound M G T stobjs R law c env kind value h hr hg
    · cases h

end Silmaril.Proofs.Logic.ACL2.Translated.StobjFlow
