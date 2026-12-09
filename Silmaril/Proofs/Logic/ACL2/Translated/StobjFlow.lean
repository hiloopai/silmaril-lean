module

public import Silmaril.Logic.ACL2.Translated.StobjFlow.Defs

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.Translated.StobjFlow

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Translated Silmaril.Logic.ACL2.Translated.Guards
open Silmaril.Logic.ACL2.Translated.StobjFlow Silmaril.Logic.ACL2.Standard

variable {S : Signature} (M : Interpretation S) (G : GuardTable S) (T : FlowTable S)
  (stobjs : List Name) (R : Name → Object → Bool)

mutual
  theorem flow_sound (law : TableLaw M G T R) {scope : List Name} : ∀ {raw : Raw} (c : Checked S scope raw)
      (env : Fin scope.length → Object) (kind : Option Name) (value : Object),
      flow stobjs T c = some kind → Recognized stobjs R env → guarded M G env c = some value →
      ∀ s, kind = some s → R s value = true
    | _, .var slot bound, env, kind, value, hf, hr, hg, s, hk => by
      simp only [flow, Option.some.injEq] at hf
      simp only [guarded, Option.some.injEq] at hg
      subst hf hg
      simp only [varKind] at hk
      split at hk
      · rename_i mem
        cases hk
        exact hr slot mem
      · cases hk
    | _, .quote _ _, _, kind, _, hf, _, _, s, hk => by
      simp only [flow, Option.some.injEq] at hf
      subst hf
      cases hk
    | _, .ite test yes no, env, kind, value, hf, hr, hg, s, hk => by
      cases ht : flow stobjs T test <;> cases hy : flow stobjs T yes <;> cases hn : flow stobjs T no <;>
        simp only [flow, ht, hy, hn, Option.bind_eq_bind, Option.bind_none, Option.bind_some,
          reduceCtorEq] at hf
      rename_i kt ky kn
      split at hf
      · rename_i hcond
        simp only [Option.some.injEq] at hf
        subst hf
        cases hgt : guarded M G env test <;> simp only [guarded, hgt, Option.bind_eq_bind,
          Option.bind_none, Option.bind_some, reduceCtorEq] at hg
        split at hg
        · exact flow_sound law no env kn value hn hr hg s (hcond.2.trans hk)
        · exact flow_sound law yes env ky value hy hr hg s hk
      · cases hf
    | _, .call (.primitive _ _ _) args, _, kind, _, hf, _, _, s, hk => by
      simp only [flow] at hf
      split at hf
      · simp only [Option.some.injEq] at hf
        subst hf
        cases hk
      · cases hf
    | _, .call (.external declared) args, env, kind, value, hf, hr, hg, s, hk => by
      simp only [flow] at hf
      split at hf
      · rename_i hargs
        simp only [Option.some.injEq] at hf
        subst hf
        cases hv : guardedArgs M G env args <;> simp only [guarded, hv, Option.bind_eq_bind,
          Option.bind_none, Option.bind_some, reduceCtorEq] at hg
        rename_i values
        split at hg
        · rename_i hguard
          simp only [Option.some.injEq] at hg
          subst hg
          exact law _ values s hk hguard fun i t ht =>
            flowArgs_sound law args env _ values hargs hr hv i t ht
        · cases hg
      · cases hf
    | _, .lambda (formals := formals) _ arity body args, env, kind, value, hf, hr, hg, s, hk => by
      simp only [flow] at hf
      split at hf
      · rename_i hbind
        cases hv : guardedArgs M G env args <;> simp only [guarded, hv, Option.bind_eq_bind,
          Option.bind_none, Option.bind_some, reduceCtorEq] at hg
        rename_i values
        refine flow_sound law body _ kind value hf ?_ hg s hk
        intro j mem
        refine bindArgs_sound law args env _ values hbind hr hv (j.cast arity) (formals.get j) ?_
        show varKind stobjs (formals.get ((j.cast arity).cast arity.symm)) = some (formals.get j)
        have back : (j.cast arity).cast arity.symm = j := Fin.ext rfl
        rw [back]
        exact ite_eq_left_of_eq_true _ _ (eq_true mem)
      · cases hf

  theorem flowArgs_sound (law : TableLaw M G T R) {scope : List Name} : ∀ {raw : RawArgs}
      (args : CheckedArgs S scope raw) (env : Fin scope.length → Object)
      (expected : Fin raw.arity → Option Name) (values : Fin raw.arity → Object),
      flowArgs stobjs T args expected = true → Recognized stobjs R env →
      guardedArgs M G env args = some values → ∀ i t, expected i = some t → R t (values i) = true
    | _, .nil, _, _, _, _, _, _, i, _, _ => i.elim0
    | _, .cons head tail, env, expected, values, hf, hr, hg, i, t, ht => by
      simp only [flowArgs, Bool.and_eq_true] at hf
      cases hh : guarded M G env head <;> cases htl : guardedArgs M G env tail <;>
        simp only [guardedArgs, hh, htl, Option.bind_eq_bind, Option.bind_none, Option.bind_some,
          Option.pure_def, reduceCtorEq] at hg
      rename_i v vs
      have hg := Option.some.inj hg
      subst hg
      cases i using Fin.cases with
      | zero =>
        have h0 := hf.1
        rw [show expected (Fin.mk 0 (Nat.succ_pos _)) = some t from ht] at h0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
        exact flow_sound law head env _ v h0.2 hr hh t rfl
      | succ i => exact flowArgs_sound law tail env _ vs hf.2 hr htl i t ht

  theorem bindArgs_sound (law : TableLaw M G T R) {scope : List Name} : ∀ {raw : RawArgs}
      (args : CheckedArgs S scope raw) (env : Fin scope.length → Object)
      (expected : Fin raw.arity → Option Name) (values : Fin raw.arity → Object),
      bindArgs stobjs T args expected = true → Recognized stobjs R env →
      guardedArgs M G env args = some values → ∀ i t, expected i = some t → R t (values i) = true
    | _, .nil, _, _, _, _, _, _, i, _, _ => i.elim0
    | _, .cons head tail, env, expected, values, hf, hr, hg, i, t, ht => by
      simp only [bindArgs, Bool.and_eq_true, decide_eq_true_eq] at hf
      cases hh : guarded M G env head <;> cases htl : guardedArgs M G env tail <;>
        simp only [guardedArgs, hh, htl, Option.bind_eq_bind, Option.bind_none, Option.bind_some,
          Option.pure_def, reduceCtorEq] at hg
      rename_i v vs
      have hg := Option.some.inj hg
      subst hg
      cases i using Fin.cases with
      | zero => exact flow_sound law head env _ v hf.1 hr hh t ht
      | succ i => exact bindArgs_sound law tail env _ vs hf.2 hr htl i t ht
end

end Silmaril.Proofs.Logic.ACL2.Translated.StobjFlow
