module

public import Silmaril.Cerberus.Bmc.DirectScalarCandidate.Defs

@[expose] public section
namespace Silmaril.Proofs.Cerberus.Bmc.DirectScalarCandidate
open Silmaril.Cerberus Core Core.Dynamics
open Bmc.CoreDirectData Bmc.DirectScalarCandidate

theorem named_lookup (s t : Sym) (z : Int) (env : Env) :
    (extendEnv [(s, specifiedInt z)] env).lookup t =
      if t.key = s.key then some (specifiedInt z) else env.lookup t := by
  change (env.insert s (specifiedInt z)).lookup t = _
  split
  next hk =>
    have he : (env.insert s (specifiedInt z)).lookup t = (env.insert s (specifiedInt z)).lookup s :=
      congrArg (fun key => Finmap.lookup key (env.insert s (specifiedInt z))) hk
    rw [he, Map.lookup_insert]
  next hk => exact Map.lookup_insert_of_key_ne _ _ hk

theorem store_after_bind {a : Type} {keys : InputKeys} {s : Sym} {l r : TypedExpr Codec.wireModel a}
    (hl : Link keys s l r) {p : Bmc.CoreAdapter.Path} {act : Bmc.CoreStoreValue.StoreSyntax a}
    (hr : (p, act) ∈ Bmc.CoreVariadic.occurrences p r)
    (ann : List Annot) (file : Program) (env : Env) (z : Int) :
    BoundOperand (.mk ann (.base (some s, .loaded .integer))) file env act z := by
  unfold Link at hl
  split at hl
  next hload hstore =>
    obtain ⟨_, hk, _, _, _⟩ := hl
    unfold storeShape at hstore
    split at hstore
    · rename_i locAnn pol loc aAnn locking ta ca rank pa ptr va value mo
      have he := Option.some.inj hstore
      have hv := congrArg (fun shape : IntegerBaseType × Sym × Sym => shape.2.2.key) he
      rw [Bmc.CoreVariadic.occurrences] at hr
      have ha := congrArg Prod.snd (List.mem_singleton.mp hr)
      simp only at ha
      subst act
      let body := extendEnv [(s, specifiedInt z)] env
      let rhs : PE := .mk va () (.sym value)
      have hev (fuel : Nat) : evalUpdate ∅ (fuel + 1) file rhs body = .ok (specifiedInt z) := by
        have hkey : value.key = s.key := hv.trans hk
        simp [evalUpdate, rhs, body, named_lookup, hkey]
        rfl
      refine ⟨body, rhs, rfl, rfl, hev, ?_⟩
      change (match evalUpdate ∅ 1 file rhs body with
        | .ok (.loaded (.specified (.integer n))) => some n | _ => none) = some z
      rw [hev 0]
    · contradiction
  next => contradiction

end Silmaril.Proofs.Cerberus.Bmc.DirectScalarCandidate
