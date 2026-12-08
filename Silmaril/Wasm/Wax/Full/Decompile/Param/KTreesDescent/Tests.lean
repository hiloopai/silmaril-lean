module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesDescent.Thms

/-! # Statement checks for the one-step lemmas

The step lemmas are stated for arbitrary recursions. At fuel `n + 1` the production dispatcher
**is** one step with `ei := elabAt cfg n` and `ec := elabCheckedAt cfg n`, so each lemma
specializes to production `elabAt` / `elabCheckedAt` with no further proof (checked below for a
literal, a direct call and a checked argument). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesDescentTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

example (cfg : Config) (n : Nat) (s : String) (info : Loc) (hints : Hints) (env : ModuleEnv)
    (st : State) (v : InferredType) (ht : Literal.intType s = v)
    (hv : v = .number ∨ v = .largeInt) :
    ((elabAt cfg (n + 1) (.mk (.int s) info hints)).run env).run st =
      .ok (.mk (.int s) ⟨#[st.store.nodes.size], info⟩ hints,
        { st with store := (st.store.make v).2 }) :=
  descStep_int cfg (elabAt cfg n) (elabCheckedAt cfg n) s info hints env st v ht hv

example (fr : List (String × String × Bool)) (n : Nat) (f : Ident) (cinfo : Loc)
    (chints : Hints) (a b : Instr Loc) (info : Loc) (hints : Hints) (env : ModuleEnv)
    (s s1 s2 : State) (t : Silmaril.Wasm.IntType) (a' b' : TypedInstr)
    (hloc : s.locals.lookup f.desc = none) (hsig : env.functions.lookup f.desc = some (kSig t))
    (htg : hints.targets = none)
    (ha : ((elabCheckedAt (configWith fr false) n (kVal t) a).run env).run s = .ok (a', s1))
    (hb : ((elabCheckedAt (configWith fr false) n (kVal t) b).run env).run s1 = .ok (b', s2))
    (hla : ∀ x y, a.desc ≠ .labelled x y) (hlb : ∀ x y, b.desc ≠ .labelled x y) :
    ((elabAt (configWith fr false) (n + 1)
        (.mk (.call (.mk (.get f) cinfo chints) [a, b]) info hints)).run env).run s =
      .ok (.mk (.call (.mk (.get f) ⟨#[], cinfo⟩ chints) [a', b'])
          ⟨#[s2.store.nodes.size], info⟩ hints,
        { s2 with store := (s2.store.make (.valtype (kVal t))).2 }) :=
  descStep_call fr (elabAt (configWith fr false) n) (elabCheckedAt (configWith fr false) n) f
    cinfo chints a b info hints env s s1 s2 t a' b' hloc hsig htg ha hb hla hlb

example (fr : List (String × String × Bool)) (n : Nat) (T : IValType)
    (hT : T.typ = .i32 ∨ T.typ = .i64) (x : Instr Loc) (env : ModuleEnv) (s s' : State)
    (x' : TypedInstr) (c : Nat) (hx0 : KCallArg x.desc)
    (hx : ((elabAt (configWith fr false) n x).run env).run s = .ok (x', s'))
    (hc : x'.info.cells = #[c]) (ht : TorFlex T (s'.store.get c)) :
    ((elabCheckedAt (configWith fr false) (n + 1) T x).run env).run s =
      .ok (x', { s' with store := if s'.store.get c = .valtype T then s'.store
                                  else s'.store.set c (.valtype T) }) :=
  checkedDescStep_flex fr (elabAt (configWith fr false) n) (elabCheckedAt (configWith fr false) n)
    T hT x env s s' x' c hx0 hx hc ht

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesDescentTests
