module

public import Silmaril.Logic.Lem.Datatype.Indexed.Thms
public import Silmaril.Logic.Lem.Datatype.Operators.Identity.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Family

/-! # Curried Core constructors and total observations at a member instance -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Labels
open Core
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor} (L : Labels G heads)
  (i : H.Index) (c : G.Tag i) (ν : Sizes (heads i).numArity)

abbrev ctorTy := Ty.arrows (L.args i ν c) (self (heads i) ν)

def ctorScheme : Numeric.Scheme (heads i).arity (heads i).numArity :=
  ⟨[], Template.arrows (fun j => (L.slot i c j).template) (.named (heads i) NumExpr.var Numeric.Ty.param)⟩

theorem erase_ctorScheme : (L.ctorScheme i c).body.erase ν = L.ctorTy i c ν := by
  rw [ctorScheme, Template.erase_arrows]; rfl

/-- The member, tag and numeric instance together determine the Core scheme. -/
inductive Sym : Scheme → Type
  | op (i : H.Index) (c : G.Tag i) (ν : Sizes (heads i).numArity) {a}
      (m : Method (self (heads i) ν) (L.args i ν c) a) : Sym ⟨_, a⟩

abbrev Sym.ctor {L : Labels G heads} (i : H.Index) (c : G.Tag i) (ν : Sizes (heads i).numArity) :
    L.Sym ⟨_, L.ctorTy i c ν⟩ := .op i c ν .ctor

def Sym.code {L : Labels G heads} : {s : Scheme} → L.Sym s → Nat × Nat × List Nat × Group.Action
  | _, .op k t ns m => (k.val, t.val, List.ofFn ns, Group.methodAction m)

theorem Sym.code_inj {L : Labels G heads} {s t} (x : L.Sym s) (y : L.Sym t) (e : s = t) (h : x.code = y.code) : HEq x y := by
  cases x; cases y; simp only [Sym.code, Prod.mk.injEq] at h
  cases Fin.ext h.1; cases Fin.ext h.2.1; cases List.ofFn_injective h.2.2.1
  cases eq_of_heq (Scheme.mk.inj e).2; cases eq_of_heq (Group.methodAction_inj h.2.2.2); rfl

instance {s : Scheme} : DecidableEq (L.Sym s) := fun x y =>
  decidable_of_iff (x.code = y.code) ⟨fun h => eq_of_heq (x.code_inj y rfl h), congrArg Sym.code⟩

def fragment : Fragment := ⟨L.Sym⟩

def ctorFamily : Numeric.Family L.fragment where
  arity := (heads i).arity
  lengths := (heads i).numArity
  scheme := L.ctorScheme i c
  hom
    | _, .mk ns _ => (L.erase_ctorScheme i c ns).symm ▸ Sym.ctor i c ns

namespace Realizes
variable {L i c ν} {I : TypeModel} (h : L.Realizes I)
  (i : H.Index) (q : Instance (heads i)) (c : G.Tag i)

def test (x : Val q.2 (self (heads i) q.1)) : Bool := decide ((h.out i q x).1 = c)

/-- A wrong tag has a total result but no inverse law. -/
def select (x : Val q.2 (self (heads i) q.1)) : Curried.Args q.2 (L.args i q.1 c) :=
  let p := h.out i q x
  if e : p.1 = c then e ▸ p.2 else fun j => ((L.args i q.1 c j).denote q.2).point

def model : Model L.fragment
  | _, .op k t ns m, δ => m.eval δ (h.make k (ns, δ) t) (h.test k (ns, δ) t) (h.select k (ns, δ) t)

theorem ctor_eq (xs : Curried.Args q.2 (L.args i q.1 c)) :
    Curried.uncurry q.2 _ _ (h.model _ (.ctor i c q.1) q.2) xs = h.make i q c xs :=
  Curried.uncurry_curry q.2 _ _ _ xs

variable (x : Val q.2 (self (heads i) q.1)) (xs : Curried.Args q.2 (L.args i q.1 c))

@[simp] theorem test_make (d : G.Tag i) : h.test i q d (h.make i q c xs) = decide (c = d) := by
  simp [test]

@[simp] theorem select_make : h.select i q c (h.make i q c xs) = xs := by
  unfold select; rw [out_make]; simp

theorem make_select (hit : h.test i q c x = true) : h.make i q c (h.select i q c x) = x := by
  have e : (h.out i q x).1 = c := of_decide_eq_true hit
  subst c; simp [select, make]

theorem match_iff : x = h.make i q c xs ↔ h.test i q c x = true ∧ h.select i q c x = xs :=
  ⟨fun e => by simp [e], fun ⟨ht, hs⟩ => hs ▸ (h.make_select i q c x ht).symm⟩

variable (j : G.Slot i c) (v : Val q.2 (L.args i q.1 c j))

def update : Val q.2 (self (heads i) q.1) :=
  h.make i q c (Function.update (h.select i q c x) j v)

@[simp] theorem get_update : h.select i q c (h.update i q c x j v) j = v := by simp [update]

theorem get_update_other (k : G.Slot i c) (ne : k ≠ j) :
    h.select i q c (h.update i q c x j v) k = h.select i q c x k := by simp [update, ne]

theorem update_get (single : ∀ d, d = c) : h.update i q c x j (h.select i q c x j) = x := by
  simp [update, h.make_select i q c x (decide_eq_true (single _))]

end Realizes

theorem ctorFamily_eval {D : TypeModel} (h : L.Realizes D) (δ : TyEnv (heads i).arity)
    (ok : Numeric.Satisfies (L.ctorScheme i c).ranges ν) :
    HEq (h.model _ ((L.ctorFamily i c).symbol ν ok) δ)
      (Curried.curry δ _ _ (h.make i (ν, δ) c)) :=
  Group.model_congr h.model δ (L.erase_ctorScheme i c ν)
    (eqRec_heq (φ := fun a => L.Sym ⟨_, a⟩) (L.erase_ctorScheme i c ν).symm (Sym.ctor i c ν))

end Silmaril.Logic.Lem.Datatype.Indexed.Labels
