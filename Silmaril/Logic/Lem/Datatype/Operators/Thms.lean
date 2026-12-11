module

public import Silmaril.Logic.Lem.Datatype.Operators.Defs
public import Silmaril.Logic.Lem.Datatype.Model.Thms
public import Silmaril.Logic.Lem.Core.Curried.Thms
public import Silmaril.Logic.Lem.Core.Thms

/-! # Introduction, elimination and specialization of generated symbols -/

public section

namespace Silmaril.Logic.Lem.Datatype
open Core

namespace Payload
variable {I : TypeModel} {n k : Nat} (δ : TyEnv n) (ts : Fin k → Ty n)

@[simp] theorem decode_encode (xs : Curried.Args δ ts) : decode δ ts (encode δ ts xs) = xs := by
  cases k with
  | zero => exact funext fun i => i.elim0
  | succ _ => exact (equiv δ ts).symm_apply_apply xs

theorem encode_decode (h : k ≠ 0) (x : Val δ (type ts)) : encode δ ts (decode δ ts x) = x := by
  cases k with
  | zero => exact (h rfl).elim
  | succ _ => exact (equiv δ ts).apply_symm_apply x

theorem eq_decode (h : k ≠ 0) (xs : Curried.Args δ ts) (y : Val δ (type ts)) :
    xs = decode δ ts y ↔ encode δ ts xs = y :=
  ⟨fun e => by rw [e, encode_decode _ _ h], fun e => by rw [← e, decode_encode]⟩

end Payload

namespace Group
variable {H : Header} {G : Group H} {I : TypeModel} (h : G.Realizes I)
  {ν : Sizes H.lengths} {i : H.Index} {c : G.Tag i} {a : Ty H.params}
  {n d : Nat} {Γ : Ctx n d}

theorem Op.eval_term (o : G.Op ν i c a) (σ : Fin H.params → Ty n) (δ : TyEnv n) (ρ : Env δ Γ) :
    HEq ((o.term σ).eval h.model δ ρ) (h.evalOp (fun j => (σ j).denote δ) o) :=
  (o.ref σ).eval_term rfl h.model δ ρ

theorem ctor_type (σ : Fin H.params → Ty n) :
    (Op.ref (G := G) (ν := ν) (i := i) (c := c) .ctor σ).type =
      Ty.arrows (fun j => (G.args ν i c j).subst σ) (.named (H.head i) ν σ) := by
  change (Ty.arrows (G.args ν i c) (H.self ν i)).subst σ = _
  simp only [Ty.subst_arrows, Header.self, Ty.subst, mappedArgs_eq]

namespace Realizes
variable (ν) (δ : TyEnv H.params) (i) (c) (xs : Curried.Args δ (G.args ν i c))

@[simp] theorem ctor_eq :
    Curried.uncurry δ _ _ (h.model _ (.op ν i c .ctor) δ) xs = h.make ν δ i c xs :=
  Curried.uncurry_curry δ _ _ _ _

/-- Pattern introduction and the curried constructor produce exactly the same value. -/
theorem payload_ctor :
    h.model _ (.op ν i c .make) δ (Payload.encode δ _ xs) =
      Curried.uncurry δ _ _ (h.model _ (.op ν i c .ctor) δ) xs := by
  rw [ctor_eq]
  exact congrArg (h.make ν δ i c) (Payload.decode_encode δ _ xs)

theorem literal_ctor (hz : (G.layout i c).arity = 0) :
    h.model _ (.op ν i c (.literal hz)) δ =
      Curried.uncurry δ _ _ (h.model _ (.op ν i c .ctor) δ) xs := by
  rw [ctor_eq]
  exact congrArg (h.make ν δ i c) (funext fun j => (j.cast hz).elim0)

variable (x : Val δ (H.self ν i))

theorem literal_iff (hz : (G.layout i c).arity = 0) :
    h.test ν δ i c x = true ↔ x = h.model _ (.op ν i c (.literal hz)) δ := by
  change _ ↔ x = h.make ν δ i c _
  rw [h.make_iff]
  exact ⟨fun ht => ⟨ht, funext fun j => (j.cast hz).elim0⟩, And.left⟩

theorem payload_iff (hn : (G.layout i c).arity ≠ 0) (y : Val δ (G.payload ν i c)) :
    x = h.model _ (.op ν i c .make) δ y ↔
      h.model _ (.op ν i c .test) δ x = true ∧ h.model _ (.op ν i c .select) δ x = y := by
  change x = h.make ν δ i c (Payload.decode δ _ y) ↔
    h.test ν δ i c x = true ∧ Payload.encode δ _ (h.select ν δ i c x) = y
  rw [h.make_iff, Payload.eq_decode _ _ hn]

end Realizes
end Group
end Silmaril.Logic.Lem.Datatype
