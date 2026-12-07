module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesCallElab

/-! # Production direct-call elaboration, against an explicit signature lookup

This is the call step of per-body elaboration for the `ktreesAst` profile (`Task.lowerKTrees`). It
holds for **any** module environment `env` in which the callee's name is a function of signature
`kSig t = (T, T) → T`. The driver's environment `kEnvAt fs T0 T1 Ls` (`collectEnv_ktreesAstAt`,
`kEnvAt_functions_eq`) is one such environment. The statements are about production
`Elab.elabAt` under the production configuration `Elab.configWith fr false`, for every `fr` (the
driver's `funcRefsOf m false` included). No dispatcher is replaced.

**The call step** (`elabAt_call`). Take a call `f(a, b)` whose callee is the plain name `f`, with
these premises:
* `f` is not a local (`s.locals.lookup f.desc = none`);
* `env.functions.lookup f.desc = some (kSig t)`;
* the call carries no `targets` hint;
* neither argument is labelled;
* production check position elaborates `a` from `s` to `(a', s1)`, then `b` from `s1` to
  `(b', s2)`, both at `kVal t` and at fuel `n`.

Then the dispatcher at fuel `n + 1` returns exactly
`.call (.get f with no cells) [a', b']`, annotated with the single cell `s2.store.nodes.size`. The
call node keeps its location and hints, and the callee keeps its own. The state is `s2` with one
fresh root holding `.valtype (kVal t)`, and nothing else changes. Every lane registered before the
calls lane declines without touching the state.

**Check position** (`elabCheckedAt_settled`). No production check mode claims an argument of a
`KTree` call shape (`KCallArg`: a parameter read, an infix operator, a call, a literal, a negation
or an ascription), as `checked_decline` shows. If
`elabAt` at fuel `n` gives it a single cell whose type (`Store.get`, read through the union-find
root) is already a numeric `T`, then `elabCheckedAt` at fuel `n + 1` returns the same tree and
the same state: the check against `T` changes nothing.

**Both arguments checked** (`elabAt_call_settled`). This combines the two. If `a` and `b`
synthesize at fuel `n` to single cells holding `kVal t`, the call at fuel `n + 2` returns the
typed direct call above. **Fuel:** a call level costs two dispatcher units (`elabAt`, then
`elabCheckedAt` for each argument), and an infix operator level costs one.

**Not covered here.** The recursion over whole `KTree` bodies, the function entry
(`elabFuncWith`), literals and `rotl`/`rotr` arguments, and lowering of the typed call. -/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- No production check mode claims an argument of a `KTree` call shape. -/
theorem checked_decline (fr : List (String × String × Bool)) (h : Hooks) (e : IValType)
    (d : InstrDesc Loc) (info : Loc) (hints : Hints) (env : ModuleEnv) (s : State)
    (hd : KCallArg d) :
    ∀ ck ∈ (configWith fr false).checked,
      ((ck h e (.mk d info hints)).run env).run s = .ok (none, s) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.checked_decline fr h e d info hints env s
    hd

/-- **Check position on a settled operand.** -/
theorem elabCheckedAt_settled (fr : List (String × String × Bool)) (n : Nat) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (x : Instr Loc) (env : ModuleEnv) (s s' : State)
    (x' : TypedInstr) (c : Cell)
    (hck : ∀ h, ∀ ck ∈ (configWith fr false).checked, ((ck h T x).run env).run s = .ok (none, s))
    (hx : ((elabAt (configWith fr false) n x).run env).run s = .ok (x', s'))
    (hc : x'.info.cells = #[c]) (ht : s'.store.get c = .valtype T) :
    ((elabCheckedAt (configWith fr false) (n + 1) T x).run env).run s = .ok (x', s') :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.elabCheckedAt_settled fr n T hT x env s s'
    x' c hck hx hc ht

/-- **The direct-call step**, with both argument checks as explicit premises. -/
theorem elabAt_call (fr : List (String × String × Bool)) (n : Nat) (f : Ident) (cinfo : Loc)
    (chints : Hints) (a b : Instr Loc) (info : Loc) (hints : Hints) (env : ModuleEnv)
    (s s1 s2 : State) (t : Silmaril.Wasm.IntType) (a' b' : TypedInstr)
    (hloc : s.locals.lookup f.desc = none) (hsig : env.functions.lookup f.desc = some (kSig t))
    (htg : hints.targets = none)
    (ha : ((elabCheckedAt (configWith fr false) n (kVal t) a).run env).run s = .ok (a', s1))
    (hb : ((elabCheckedAt (configWith fr false) n (kVal t) b).run env).run s1 = .ok (b', s2))
    (hla : ∀ x y, a.desc ≠ .labelled x y) (hlb : ∀ x y, b.desc ≠ .labelled x y) :
    ((elabAt (configWith fr false) (n + 1)
        (.mk (.call (.mk (.get f) cinfo chints) [a, b]) info hints)).run env).run s =
      .ok (.mk (.call (.mk (.get f) ⟨#[], cinfo⟩ chints) [a', b']) ⟨#[s2.store.nodes.size], info⟩
          hints, { s2 with store := (s2.store.make (.valtype (kVal t))).2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.elabAt_call fr n f cinfo chints a b info
    hints env s s1 s2 t a' b' hloc hsig htg ha hb hla hlb

/-- **The direct-call step with both arguments checked.** -/
theorem elabAt_call_settled (fr : List (String × String × Bool)) (n : Nat) (f : Ident)
    (cinfo : Loc) (chints : Hints) (a b : Instr Loc) (info : Loc) (hints : Hints)
    (env : ModuleEnv) (s s1 s2 : State) (t : Silmaril.Wasm.IntType) (a' b' : TypedInstr)
    (ca cb : Cell)
    (hloc : s.locals.lookup f.desc = none) (hsig : env.functions.lookup f.desc = some (kSig t))
    (htg : hints.targets = none) (hpa : KCallArg a.desc) (hpb : KCallArg b.desc)
    (ha : ((elabAt (configWith fr false) n a).run env).run s = .ok (a', s1))
    (hca : a'.info.cells = #[ca]) (hta : s1.store.get ca = .valtype (kVal t))
    (hb : ((elabAt (configWith fr false) n b).run env).run s1 = .ok (b', s2))
    (hcb : b'.info.cells = #[cb]) (htb : s2.store.get cb = .valtype (kVal t)) :
    ((elabAt (configWith fr false) (n + 2)
        (.mk (.call (.mk (.get f) cinfo chints) [a, b]) info hints)).run env).run s =
      .ok (.mk (.call (.mk (.get f) ⟨#[], cinfo⟩ chints) [a', b']) ⟨#[s2.store.nodes.size], info⟩
          hints, { s2 with store := (s2.store.make (.valtype (kVal t))).2 }) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesCallElab.elabAt_call_settled fr n f cinfo chints a b
    info hints env s s1 s2 t a' b' ca cb hloc hsig htg hpa hpb ha hca hta hb hcb htb

end Silmaril.Wasm.Wax.Full.Decompile.Param
