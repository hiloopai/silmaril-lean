module

public import Silmaril.Logic.Lem.Datatype.Simple.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Simple.Proofs
open Core
open Core.Datatype (Decl)

variable (D : Decl) {I : TypeModel} (δ : TyEnv D.params)

theorem arrows (m : Nat) {k : Nat} (ps : Fin k → Fin D.params) (b : Ty D.params) :
    Ty.arrows (fun j => (fields D m ps j).type Fin.elim0) b =
      Ty.arrows (fun j => .param (ps j)) (Ty.arrows (fun _ : Fin m => D.self Ty.param) b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Ty.arr (.param (ps 0)) _ = Ty.arr (.param (ps 0)) _
    exact congrArg (Ty.arr (.param (ps 0))) (ih (fun j => ps j.succ))

private theorem join_inj {m k : Nat} {xs ys : Fin m → @Value D I δ}
    (ps : Fin k → Fin D.params) {p q : Values D δ ps}
    (e : join D δ xs ps p = join D δ ys ps q) : p = q ∧ xs = ys := by
  induction k with
  | zero => exact ⟨funext fun j => j.elim0, e⟩
  | succ k ih =>
    have z : p 0 = q 0 := congrFun e (0 : Fin ((m+k)+1))
    have t := ih (fun j => ps j.succ) (p := fun j => p j.succ) (q := fun j => q j.succ)
      (funext fun j => congrFun e j.succ)
    exact ⟨funext (Fin.cases z (congrFun t.1)), t.2⟩

theorem encode_injective (h : (group D).Realizes I) : Function.Injective (encode D δ h) := by
  intro x
  refine D.inductionOn (fun x => ∀ y, encode D δ h x = encode D δ h y → x = y) ?_ x
  intro i p xs ih y he
  rcases y with ⟨⟨j,q⟩,ys⟩
  change h.make _ _ _ (tag D i) _ = h.make _ _ _ (tag D j) _ at he
  have eq : tag D i = tag D j := by
    by_contra ne
    exact h.make_disjoint Fin.elim0 δ (root D) _ _ _ ne _ he
  have ij : i = j := Fin.ext (congrArg (fun t : (group D).Tag (root D) => t.val) eq)
  subst j
  obtain ⟨rfl, ee⟩ := join_inj D δ _ (h.make_injective _ _ _ _ he)
  exact congrArg (D.node i p) (funext fun j => ih j _ (congrFun ee j))

variable (h : (group D).Realizes I)

private def Image : (s : Field (header D)) → Val δ (s.type Fin.elim0) → Prop
  | .member _, v => ∃ t, HEq (encode D δ h t) v
  | _, _ => True

private theorem join_image {m k : Nat} (ps : Fin k → Fin D.params)
    (ys : Curried.Args δ (fun j => (fields D m ps j).type Fin.elim0))
    (all : ∀ j, Image D δ h (fields D m ps j) (ys j)) :
    ∃ (p : Values D δ ps) (xs : Fin m → D.Tree δ), join D δ (encode D δ h ∘ xs) ps p = ys := by
  induction k with
  | zero =>
    have pick (j : Fin m) : ∃ t, encode D δ h t = ys j := by
      obtain ⟨t, ht⟩ := all j
      exact ⟨t, eq_of_heq ht⟩
    exact ⟨fun j => j.elim0, fun j => (pick j).choose, funext fun j => (pick j).choose_spec⟩
  | succ k ih =>
    obtain ⟨p,xs,e⟩ := ih (fun j => ps j.succ) (fun j => ys j.succ) (fun j => all j.succ)
    exact ⟨Fin.cases (ys 0) p, xs, funext (Fin.cases rfl (congrFun e))⟩

private theorem all_image {s : Field (header D)}
    (t : (group D).Tree ((header D).values I Fin.elim0 δ) s) :
    Image D δ h s (h.fieldEquiv Fin.elim0 δ s t) := by
  induction t with
  | atom | pair | many => trivial
  | node i c xs ih =>
    have ei : i = root D := Fin.eq_zero i
    subst i
    let k : D.Index := c.cast (List.length_map _)
    let ys := fun j => h.fieldEquiv Fin.elim0 δ _ (xs j)
    obtain ⟨p,ts,e⟩ := join_image D δ h (D.ctor k).fields.get ys ih
    refine ⟨D.node k p ts, heq_of_eq ?_⟩
    change h.make Fin.elim0 δ (root D) c (join D δ (encode D δ h ∘ ts) _ p) = _
    rw [e]
    exact congrArg (fun zs => h.fieldEquiv Fin.elim0 δ (.member (root D)) (.node _ c zs))
      (funext fun j => (h.fieldEquiv Fin.elim0 δ _).symm_apply_apply (xs j))

theorem encode_surjective : Function.Surjective (encode D δ h) := by
  intro v
  let e := h.fieldEquiv Fin.elim0 δ (.member (root D))
  obtain ⟨t, ht⟩ := all_image D δ h (e.symm v)
  exact ⟨t, (eq_of_heq ht).trans (e.apply_symm_apply v)⟩

end Silmaril.Logic.Lem.Datatype.Simple.Proofs
