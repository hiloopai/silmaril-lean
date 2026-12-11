module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Model
public import Silmaril.Logic.Lem.Datatype.Operators.Identity.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Family

/-! # Curried constructors and pattern methods on the W-type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Labels
open Core
variable {H : Header} {G : Group H} {P : Profiles} {C : Description P} (L : Labels G C)

abbrev Op (i : H.Index) (ν : Sizes (P.site H i).lengths) (c : G.Tag i) :=
  Method ((P.site H i).self ν i) (L.argsAt i ν c)

inductive Sym : Scheme → Type
  | op (i : H.Index) (ν : Sizes (P.site H i).lengths) (c : G.Tag i) {a} (m : L.Op i ν c a) : Sym ⟨(P.site H i).params, a⟩

def fragment : Fragment := ⟨L.Sym⟩

variable {L}

def Sym.code : {s : Scheme} → L.Sym s → List Nat × Nat × Nat × Group.Action
  | _, .op i ν c m => (List.ofFn ν, i.val, c.val, Group.methodAction m)

theorem Sym.code_inj {s t} (x : L.Sym s) (y : L.Sym t) (e : s = t) (h : x.code = y.code) : HEq x y := by
  cases x; cases y; simp only [Sym.code, Prod.mk.injEq] at h
  cases Fin.ext h.2.1; cases List.ofFn_injective h.1; cases Fin.ext h.2.2.1
  cases eq_of_heq (Scheme.mk.inj e).2; cases eq_of_heq (Group.methodAction_inj h.2.2.2); rfl

instance {s} : DecidableEq (L.Sym s) := fun x y =>
  decidable_of_iff (x.code = y.code) ⟨fun h => eq_of_heq (x.code_inj y rfl h), congrArg Sym.code⟩

variable (L) (i : H.Index) (c : G.Tag i)

def ctorScheme : Numeric.Scheme (P.site H i).params (P.site H i).lengths :=
  ⟨[], Template.arrows (fun j => C.template (L.slot i c j)) ((P.site H i).symbolic i)⟩

theorem erase_ctorScheme (ν : Sizes (P.site H i).lengths) :
    (L.ctorScheme i c).body.erase ν = Ty.arrows (L.argsAt i ν c) ((P.site H i).self ν i) := by
  rw [ctorScheme, Template.erase_arrows]
  exact congrArg (fun xs => Ty.arrows xs _) (funext fun j => C.erased (L.slot i c j) ν)

def ctorFamily : Numeric.Family L.fragment where
  arity := (P.site H i).params
  lengths := (P.site H i).lengths
  scheme := L.ctorScheme i c
  hom
    | _, .mk ns _ => (L.erase_ctorScheme i c ns).symm ▸ Sym.op i ns c .ctor

variable {L i c}
namespace Realizes
variable [Carriers C] [View C] {D : TypeModel} (h : L.Realizes D)

def model : Model L.fragment
  | _, .op i ν c m, δ => m.eval δ (h.makeAt i ν δ c) (h.testAt i ν δ c) (h.selectAt i ν δ c)

variable (i : H.Index) (ν : Sizes (P.site H i).lengths) (c : G.Tag i) (δ : TyEnv (P.site H i).params)

theorem ctor_eq (xs : Curried.Args δ (L.argsAt i ν c)) :
    Curried.uncurry δ _ _ (h.model _ (.op i ν c .ctor) δ) xs = h.makeAt i ν δ c xs :=
  Curried.uncurry_curry δ _ _ _ xs

theorem literal (hz : (G.layout i c).arity = 0) (x : Val δ ((P.site H i).self ν i)) :
    h.testAt i ν δ c x = true ↔ x = h.model _ (.op i ν c (.literal hz)) δ := by
  change _ ↔ x = h.makeAt i ν δ c _
  rw [h.match_iffAt]
  exact ⟨fun ht => ⟨ht, funext fun j => (j.cast hz).elim0⟩, And.left⟩

theorem payload (hn : (G.layout i c).arity ≠ 0) (x : Val δ ((P.site H i).self ν i)) (y : Val δ (Payload.type (L.argsAt i ν c))) :
    x = h.model _ (.op i ν c .make) δ y ↔
      h.model _ (.op i ν c .test) δ x = true ∧ h.model _ (.op i ν c .select) δ x = y :=
  (h.match_iffAt i ν δ c _ x).trans (and_congr Iff.rfl (Payload.eq_decode _ _ hn _ _))

theorem ctorFamily_eval (ok : Numeric.Satisfies (L.ctorScheme i c).ranges ν) :
    HEq (h.model _ ((L.ctorFamily i c).symbol ν ok) δ) (Curried.curry δ _ _ (h.makeAt i ν δ c)) :=
  Group.model_congr h.model δ (L.erase_ctorScheme i c ν)
    (eqRec_heq (φ := fun a => L.Sym ⟨_, a⟩) (L.erase_ctorScheme i c ν).symm (Sym.op i ν c .ctor))

end Realizes
end Silmaril.Logic.Lem.Datatype.Positive.Branching.Labels
