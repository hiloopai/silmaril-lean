module

public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Source
public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Library
public import Silmaril.Logic.Lem.Standard.Defs

/-! # Installing a structural predicate in a shared linker policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Predicate
open Core Elaboration

private local instance {n : Nat} {α : Fin n → Type} [∀ i, DecidableEq (α i)] :
    DecidableEq ((i : Fin n) → α i) :=
  fun f g => decidable_of_iff (∀ i, f i = g i) funext_iff.symm

deriving instance DecidableEq for Subject, Program

/-- Only a realized schema has a fold. Identity includes the clauses,
not just the scheme or the set of children. -/
def basis (D : TypeModel) : Basis D where
  frag := ⟨fun s => {p : Program // p.foldScheme = s ∧ p.subject.group.Realizes D}⟩
  symbolEq := .ofDecidable (fun s => (inferInstance :
    DecidableEq {p : Program // p.foldScheme = s ∧ p.subject.group.Realizes D}))
  reference s c := c.property.1 ▸ fun δ => c.val.run δ c.property.2

variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {w : World} {k : Elaboration.Key}
  {p : Program} {D : TypeModel}

def Layout.publication {s d} (x : Layout P t s d) : Publication :=
  { values := [x.name] }

def rules (P : Datatype.Adapter.Prepared) (t : Surface.Target) : Elaboration.Rules where
  target := t
  basis := basis
  declaration w s d pub v := ∃ x : Layout P t s d.val,
    pub = x.publication ∧ w.lookup (s.key x.name) = none ∧ w.familyAt (s.key x.name) = none ∧
    x.program.subject.imported w ∧ Nonempty (Checked w) ∧
    Nonempty (Argument w x.program.prior) ∧ Nonempty (Exports v (s.key x.name) x.program)

def body (m : Hom (basis D).frag w.frag) (h : p.subject.group.Realizes D) (a : Argument w.frame p.prior) :
    Elaboration.Body w.frag p.scheme :=
  .app (Indreln.Binders.global (m _ ⟨p, rfl, h⟩)) a.term

theorem body_value {hd : w.types = D}
    (i : @Pattern.Includes D _ _ (w.runtimeAt hd) (basis D).reference)
    (h : p.subject.group.Realizes D) (a : Argument w.frame p.prior) (δ : TyEnv 0) :
    @Term.value _ w.types _ _ w.runtime (body i.hom h a) δ =
      p.run (I := w.types) δ (hd.symm ▸ h) (a.value δ) := by
  subst D
  let _ := w.types
  let sym := i.hom _ ⟨p, rfl, h⟩
  exact congrArg₂ (fun (f : Val δ p.helper → Val δ p.type) g => f g)
    ((eq_of_heq ((Ref.mk _ sym Ty.param).eval_term p.foldScheme.body.subst_id w.runtime δ _)).trans
      (congrFun (congrFun (congrFun i.agrees _) ⟨p, rfl, h⟩) δ)) (a.term_value δ)

theorem Argument.add_value {prior s} (a : Argument w.frame prior) (free : w.lookup k = none)
    (b : Elaboration.Body w.frag s) (δ : TyEnv 0) :
    (a.after (Extension.add w k s b free)).value δ = a.value δ := by cases a <;> rfl

def exports {hd : w.types = D}
    (i : @Pattern.Includes D _ _ (w.runtimeAt hd) (basis D).reference)
    (h : p.subject.group.Realizes D) (free : w.lookup k = none) (g : Checked w.frame)
    (a : Argument w.frame p.prior) :
    Exports (w.extend k p.scheme (body i.hom h a)).frame k p where
  h := hd.symm ▸ h
  fn := .inr .fresh
  found := ite_eq_left rfl
  library := ⟨g.val.after (Extension.add w k p.scheme (body i.hom h a) free), g.property⟩
  prior := a.after (Extension.add w k p.scheme (body i.hom h a) free)
  equations δ :=
    let code := body i.hom h a
    letI := w.types
    let m : p.subject.group.Realizes w.types := hd.symm ▸ h
    have eqn := p.equations δ m (a.value δ)
    have args := congrArg₂ (p.Equations δ m) g.property (a.add_value free code δ)
    (congrArg₂ (fun (pred : Val δ p.type → Prop) x => pred x) args (body_value (D := D) i h a δ)).mpr eqn

variable {r : Elaboration.Rules}

def hooks (P : Datatype.Adapter.Prepared) (inc : Component (rules P t) r P.types) : Hooks (some r) P.types where
  plan target s d := (layout? P target s d.val).map fun x => .ok x.publication
  install w hr hd s d pub _ := (layout? P t s d.val).map fun (x : Layout P t s d.val) => do
    if ok : pub = x.publication ∧ w.lookup (s.key x.name) = none ∧ w.familyAt (s.key x.name) = none ∧
        x.program.subject.imported w.frame then
      let some g := library? w (by simp [hr]) | reject d.span "cannot certify List.all and Bool.&&"
      let some a := argument? w x.program.prior | reject d.span "expected an earlier predicate at the declared field type"
      letI := P.types
      let i := inc.includes hr hd
      let h := x.realizes P
      let e := Extension.add w (s.key x.name) x.program.scheme (body i.hom h a) ok.2.1
      return ⟨_, e, _, hr, inc.rules.2.2.1 _ _ _ _ _ ⟨x, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2,
        ⟨g⟩, ⟨a⟩, ⟨exports i h ok.2.1 g a⟩⟩⟩
    else reject d.span "conflicting recursive predicate or constructor imports"

def extend (q : Standard.Prepared t) (eq : t = r.target) (base : Adapter r q.types) :
    Adapter ((rules q.groups t).union r eq) q.types :=
  fun _ inc =>
    (hooks q.groups ((Component.left (a := rules q.groups t) eq).trans inc)).orElse
      (base _ ((Component.right (a := rules q.groups t) eq).trans inc))

def adapter (q : Standard.Prepared t) : Adapter ((rules q.groups t).union q.rules rfl) q.types :=
  extend q rfl q.adapter

end Silmaril.Logic.Lem.Recursion.Nominal.Predicate
