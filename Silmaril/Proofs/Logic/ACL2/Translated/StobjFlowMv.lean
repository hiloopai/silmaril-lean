module

public import Silmaril.Logic.ACL2.Translated.StobjFlow.Mv.Defs
public import Silmaril.Proofs.Logic.ACL2.Translated.StobjFlow

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.Translated.StobjFlow

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Translated Silmaril.Logic.ACL2.Translated.Guards
open Silmaril.Logic.ACL2.Translated.StobjFlow Silmaril.Logic.ACL2.Standard

variable {S : Signature} (M : Interpretation S) (G : GuardTable S) (T : FlowTable S)
  (stobjs : List Name) (R : Name → Object → Bool)

theorem element_sound (law : TableLaw M G T R) {scope : List Name} {raw : Raw} (c : Checked S scope raw)
    (env : Fin scope.length → Object) (expected : Option Name) (value : Object)
    (h : element stobjs T expected c = true) (hr : Recognized stobjs R env)
    (hg : guarded M G env c = some value) : ∀ s, expected = some s → R s value = true := by
  intro s hs
  subst hs
  simp only [element, Bool.and_eq_true, decide_eq_true_eq] at h
  exact flow_sound M G T stobjs R law c env _ value h.2 hr hg s rfl

mutual
  theorem flowList_sound (law : TableLaw M G T R) {scope : List Name} : ∀ (outs : List (Option Name))
      {raw : Raw} (c : Checked S scope raw) (env : Fin scope.length → Object) (value : Object),
      flowList stobjs T outs c = true → Recognized stobjs R env → guarded M G env c = some value →
      MvResult R outs value
    | outs, _, .quote v _, env, value, hf, _, hg => by
      simp only [flowList, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      simp only [guarded, Option.some.injEq] at hg
      exact hg.symm
    | outs, _, .call (.primitive .cons _ binary) args, env, value, hf, hr, hg => by
      simp only [flowList] at hf
      cases hv : guardedArgs M G env args <;> simp only [guarded, hv, Option.bind_eq_bind,
        Option.bind_none, Option.bind_some, reduceCtorEq] at hg
      rename_i values
      split at hg
      · simp only [Option.some.injEq] at hg
        subst hg
        exact flowCons_sound law outs args env values binary hf hr hv
      · cases hg
    | _, _, .call (.primitive .equal _ _) _, _, _, hf, _, _ => by simp [flowList] at hf
    | _, _, .call (.primitive .binaryAdd _ _) _, _, _, hf, _, _ => by simp [flowList] at hf
    | _, _, .var _ _, _, _, hf, _, _ => by simp [flowList] at hf
    | _, _, .ite _ _ _, _, _, hf, _, _ => by simp [flowList] at hf
    | _, _, .call (.external _) _, _, _, hf, _, _ => by simp [flowList] at hf
    | _, _, .lambda _ _ _ _, _, _, hf, _, _ => by simp [flowList] at hf

  theorem flowCons_sound (law : TableLaw M G T R) {scope : List Name} : ∀ (outs : List (Option Name))
      {raw : RawArgs} (args : CheckedArgs S scope raw) (env : Fin scope.length → Object)
      (values : Fin raw.arity → Object) (binary : raw.arity = 2),
      flowCons stobjs T outs args = true → Recognized stobjs R env →
      guardedArgs M G env args = some values →
      MvResult R outs (Primitive.cons.eval fun i => values (i.cast binary.symm))
    | [], _, _, _, _, _, hf, _, _ => by simp [flowCons] at hf
    | _ :: _, _, .nil, _, _, _, hf, _, _ => by simp [flowCons] at hf
    | _ :: _, _, .cons _ .nil, _, _, _, hf, _, _ => by simp [flowCons] at hf
    | expected :: rest, _, .cons head (.cons tail .nil), env, values, _, hf, hr, hv => by
      simp only [flowCons, Bool.and_eq_true] at hf
      cases hh : guarded M G env head with
      | none => simp [guardedArgs, hh, Option.bind] at hv
      | some h =>
      cases ht : guarded M G env tail with
      | none => simp [guardedArgs, hh, ht, Option.bind] at hv
      | some t =>
      simp only [guardedArgs, hh, ht, Option.bind_eq_bind, Option.bind, Option.pure_def] at hv
      have hv := Option.some.inj hv
      subst hv
      exact ⟨h, t, rfl, element_sound M G T stobjs R law head env expected h hf.1 hr hh,
        flowList_sound law rest tail env t hf.2 hr ht⟩
    | _ :: _, _, .cons _ (.cons _ (.cons _ _)), _, _, _, hf, _, _ => by simp [flowCons] at hf
end

theorem flowMv_sound (law : TableLaw M G T R) {scope : List Name} (outs : List (Option Name)) :
    ∀ {raw : Raw} (c : Checked S scope raw) (env : Fin scope.length → Object) (value : Object),
      flowMv stobjs T outs c = true → Recognized stobjs R env → guarded M G env c = some value →
      MvResult R outs value
  | _, .ite test yes no, env, value, hf, hr, hg => by
    simp only [flowMv, Bool.and_eq_true, decide_eq_true_eq] at hf
    cases hgt : guarded M G env test <;> simp only [guarded, hgt, Option.bind_eq_bind,
      Option.bind_none, Option.bind_some, reduceCtorEq] at hg
    split at hg
    · exact flowMv_sound law outs no env value hf.2 hr hg
    · exact flowMv_sound law outs yes env value hf.1.2 hr hg
  | _, .lambda (formals := formals) _ arity body args, env, value, hf, hr, hg => by
    simp only [flowMv, Bool.and_eq_true] at hf
    cases hv : guardedArgs M G env args <;> simp only [guarded, hv, Option.bind_eq_bind,
      Option.bind_none, Option.bind_some, reduceCtorEq] at hg
    rename_i values
    refine flowMv_sound law outs body _ value hf.2 ?_ hg
    intro j mem
    refine bindArgs_sound M G T stobjs R law args env _ values hf.1 hr hv (j.cast arity) (formals.get j) ?_
    show varKind stobjs (formals.get ((j.cast arity).cast arity.symm)) = some (formals.get j)
    have back : (j.cast arity).cast arity.symm = j := Fin.ext rfl
    rw [back]
    exact ite_eq_left_of_eq_true _ _ (eq_true mem)
  | _, .quote v d, env, value, hf, hr, hg =>
    flowList_sound M G T stobjs R law outs (.quote v d) env value hf hr hg
  | _, .call callee args, env, value, hf, hr, hg =>
    flowList_sound M G T stobjs R law outs (.call callee args) env value hf hr hg
  | _, .var _ _, _, _, hf, _, _ => by simp [flowMv] at hf

end Silmaril.Proofs.Logic.ACL2.Translated.StobjFlow
