module

public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Source
public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Library
public import Silmaril.Logic.Lem.Standard.Defs

/-! # Installing a structural collector in a shared linker policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Collect
open Core Elaboration

private local instance {n : Nat} {α : Fin n → Type} [∀ i, DecidableEq (α i)] :
    DecidableEq ((i : Fin n) → α i) :=
  fun f g => decidable_of_iff (∀ i, f i = g i) funext_iff.symm

deriving instance DecidableEq for Variant, Program

/-- Only a realized schema has a fold. Identity includes the clauses,
not just the scheme or the set of children. -/
def basis (D : TypeModel) : Basis D where
  frag := ⟨fun s => {p : Program // p.scheme = s ∧ p.variant.group.Realizes D}⟩
  symbolEq := .ofDecidable (fun s => (inferInstance :
    DecidableEq {p : Program // p.scheme = s ∧ p.variant.group.Realizes D}))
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
    x.program.variant.imported w ∧ Nonempty (Checked w) ∧ Nonempty (Exports v (s.key x.name) x.program)

def body {F : Fragment} (m : Hom (basis D).frag F) (h : p.variant.group.Realizes D) :
    Elaboration.Body F p.scheme :=
  Indreln.Binders.global (m _ ⟨p, rfl, h⟩)

theorem body_value {hd : w.types = D}
    (i : @Pattern.Includes D _ _ (w.runtimeAt hd) (basis D).reference)
    (h : p.variant.group.Realizes D) (δ : TyEnv 0) :
    @Term.value _ w.types _ _ w.runtime (body i.hom h) δ = p.run (I := w.types) δ (hd.symm ▸ h) := by
  subst D
  let _ := w.types
  exact (eq_of_heq ((Ref.mk _ (i.hom _ ⟨p, rfl, h⟩) Ty.param).eval_term p.type.subst_id w.runtime δ _)).trans
    (congrFun (congrFun (congrFun i.agrees _) ⟨p, rfl, h⟩) δ)

def Symbols.after {z : World} (s : Symbols w.frame) (e : Extension w z) : Symbols z.frame :=
  ⟨e.hom _ s.map, e.hom _ s.concat, e.hom _ s.append, e.lookup s.mapped, e.lookup s.flattened, e.lookup s.appended⟩

def exports {hd : w.types = D}
    (i : @Pattern.Includes D _ _ (w.runtimeAt hd) (basis D).reference)
    (h : p.variant.group.Realizes D) (free : w.lookup k = none) (g : Checked w.frame) :
    Exports (w.extend k p.scheme (body i.hom h)).frame k p where
  h := hd.symm ▸ h
  fn := .inr .fresh
  found := ite_eq_left rfl
  library := ⟨g.val.after (Extension.add w k p.scheme (body i.hom h) free), g.property⟩
  equations δ :=
    letI := w.types
    have eqn := p.equations δ (hd.symm ▸ h)
    (congrArg₂ (p.Equations δ (hd.symm ▸ h)) g.property (body_value i h δ)).mpr eqn

variable {r : Elaboration.Rules}

def hooks (P : Datatype.Adapter.Prepared) (inc : Component (rules P t) r P.types) : Hooks (some r) P.types where
  plan target s d := (layout? P target s d.val).map fun x => .ok x.publication
  install w hr hd s d pub _ := (layout? P t s d.val).map fun (x : Layout P t s d.val) => do
    if ok : pub = x.publication ∧ w.lookup (s.key x.name) = none ∧ w.familyAt (s.key x.name) = none ∧
        x.program.variant.imported w.frame then
      let some g := library? w (by simp [hr]) | reject d.span "cannot certify List.map, concat and append"
      letI := P.types
      let i := inc.includes hr hd
      let h := x.realizes P
      let e := Extension.add w (s.key x.name) x.program.scheme (body i.hom h) ok.2.1
      return ⟨_, e, _, hr, inc.rules.2.2.1 _ _ _ _ _ ⟨x, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2,
        ⟨g⟩, ⟨exports i h ok.2.1 g⟩⟩⟩
    else reject d.span "conflicting recursive collector or constructor imports"

def extend (q : Standard.Prepared t) (eq : t = r.target) (base : Adapter r q.types) :
    Adapter ((rules q.groups t).union r eq) q.types :=
  fun _ inc =>
    (hooks q.groups ((Component.left (a := rules q.groups t) eq).trans inc)).orElse
      (base _ ((Component.right (a := rules q.groups t) eq).trans inc))

def adapter (q : Standard.Prepared t) : Adapter ((rules q.groups t).union q.rules rfl) q.types :=
  extend q rfl q.adapter

end Silmaril.Logic.Lem.Recursion.Nominal.Collect
