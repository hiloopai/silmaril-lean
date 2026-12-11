module

public import Silmaril.Logic.Lem.ToHOL.Model.Defs

public section

namespace Silmaril.Logic.Lem.ToHOL.Proofs

open Core

variable {tm : TypeModel}

variable {F G : Fragment} {n k : Nat} {l : Layout n} (b : Binding F l)
  (M : Model F) (δ : TyEnv n) {r : Ref F n}

private theorem constant_heq (hr : b.refs[k]? = some r)
    (s : HOLLight.Scheme) (hs : l.sig.consts[k]? = some s) (args : List HOLLight.Carrier.{0}) :
    HEq ((b.model M δ).constant k s hs args) (repr tm δ r.type (r.eval M δ)) := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hr
  exact (cast_heq _ _).trans
    (encode_heq tm δ (HOLLight.Carrier.assignment args) (b.covers (List.getElem_mem hk)) _)

theorem model_map (f : Hom F G) (N : Model G) (δ : TyEnv n) :
    (b.map f).model N δ = b.model (N.reduct f) δ := by
  apply congrArg (HOLLight.Model.mk (typeModel tm l.types δ))
  funext k s hs args
  let r := b.refs[k]'(b.bound hs)
  have hr : b.refs[k]? = some r := List.getElem?_eq_getElem (b.bound hs)
  have hr' : (b.map f).refs[k]? = some (r.map f) := by
    simp only [Binding.map, List.getElem?_map, hr, Option.map_some]
  exact eq_of_heq ((constant_heq _ N δ hr' s hs args).trans
    (constant_heq b (N.reduct f) δ hr s hs args).symm)

theorem model_reduct {l' : Layout n} (c : Binding G l') (f : Hom F G)
    (types : l.types = l'.types) (slots : (b.map f).refs <+: c.refs)
    (inc : l.sign ≤ l'.sign) (M : Model F) (N : Model G) (δ : TyEnv n)
    (ok : ∀ r ∈ b.refs, (r.map f).eval N δ = r.eval M δ) :
    Institution.Metatheory.HOL.Model.reduct inc (c.model N δ) = b.model M δ := by
  cases l; cases l'; cases types
  apply congrArg (HOLLight.Model.mk _)
  funext k s hs args
  let r := b.refs[k]'(b.bound hs)
  have hit : b.refs[k]? = some r := List.getElem?_eq_getElem (b.bound hs)
  have mapped : c.refs[k]? = some (r.map f) :=
    Institution.Metatheory.HOL.lookup_of_prefix slots (by simp only [Binding.map, List.getElem?_map, hit, Option.map_some])
  have same := constant_heq c N δ mapped s (Institution.Metatheory.HOL.lookup_of_prefix inc.2 hs) args
  rw [ok r (List.mem_of_getElem? hit)] at same
  exact eq_of_heq (same.trans (constant_heq b M δ hit s hs args).symm)

private theorem const_convert {sig : HOLLight.Signature} {N : HOLLight.Model.{0} sig}
    {ρ : HOLLight.TypeValuation} {c : HOLLight.Const} {a a' : HOLLight.Ty}
    {x : HOLLight.Value N ρ a} {y : HOLLight.Value N ρ a'} (e : HOLLight.ConstEval N ρ c a x)
    (ha : a = a') (hx : HEq x y) : HOLLight.ConstEval N ρ c a' y := by
  cases ha
  cases hx
  exact e

theorem eval_global (ρ : HOLLight.TypeValuation.{0}) (hr : b.refs[k]? = some r) :
    HOLLight.ConstEval (b.model M δ) ρ (.user k []) (ty l.types r.type)
      (encode tm δ ρ (b.covers (List.mem_of_getElem? hr)) (r.eval M δ)) := by
  have hs := b.lookup hr
  refine const_convert (.user hs (l.valid.lookup hs) rfl (by simp)) (ground _ _) ?_
  exact (cast_heq _ _).trans ((constant_heq b M δ hr _ hs []).trans
    (encode_heq tm δ ρ (b.covers (List.mem_of_getElem? hr)) (r.eval M δ)).symm)

end Silmaril.Logic.Lem.ToHOL.Proofs
