module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Thms
public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Methods
public import Silmaril.Logic.Lem.Recursion.Nominal.Standard

/-! # Publishing a constrained fold with its checked class note -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary
open Core Elaboration
open Classes.Adapter (Inventory inventory)

def Fold (D : TypeModel) (s : Scheme) :=
  {z : Tree × Ty 1 // (⟨1, z.1.foldTy z.2⟩ : Scheme) = s ∧ z.1.group.Realizes D}
  deriving DecidableEq

def basis (D : TypeModel) : Elaboration.Basis D where
  frag := ⟨Fold D⟩
  symbolEq := .ofDecidable fun s => (inferInstance : DecidableEq (Fold D s))
  reference _ u := u.property.1 ▸ fun δ => u.val.1.run u.property.2 δ u.val.2

variable {t : Surface.Target} {P : Datatype.Adapter.Prepared} {r : Elaboration.Rules}
  {w : World} {info : Inventory} {s : Scope} {a : Tree} {c : Clause}

namespace Methods
variable (m : Methods w info s a c)

abbrev scheme := (m.profile.qualified a).lower
abbrev type := m.profile.dict.arr (a.self.arr m.profile.result)

def body {D : TypeModel} (i : Hom (basis D).frag w.frag) (h : a.group.Realizes D) :
    Elaboration.Body w.frag m.scheme :=
  .lam (.app (.app (Indreln.Binders.global (i _ ⟨(a, m.profile.result), rfl, h⟩)) m.leaf.val) m.node.val)

variable (δ : TyEnv 1) (dm : @Val 1 w.types δ m.profile.dict)

def read {y} (u : Term w.frag (one m.profile.dict) y) : @Val 1 w.types δ y :=
  letI := w.types
  u.eval w.runtime δ ((emptyEnv δ).push dm)

def Correct (h : a.group.Realizes w.types) (f : ∀ δ, @Val 1 w.types δ m.type) : Prop :=
  ∀ δ dm, a.Equations h δ m.profile.result (m.read δ dm m.leaf.val) (m.read δ dm m.node.val) (f δ dm)

theorem body_value {D : TypeModel} {hd : w.types = D}
    (i : @Pattern.Includes D _ _ (w.runtimeAt hd) (basis D).reference) (h : a.group.Realizes D) :
    @Term.value _ w.types _ _ w.runtime (m.body i.hom h) δ dm =
      a.run (hd.symm ▸ h) δ m.profile.result (m.read δ dm m.leaf.val) (m.read δ dm m.node.val) := by
  subst D
  let _ := w.types
  exact congrFun (congrFun (read_through i ⟨(a, m.profile.result), rfl, h⟩ ((emptyEnv δ).push dm))
    (m.read δ dm m.leaf.val)) (m.read δ dm m.node.val)

theorem correct {D : TypeModel} {hd : w.types = D}
    (i : @Pattern.Includes D _ _ (w.runtimeAt hd) (basis D).reference) (h : a.group.Realizes D) :
    m.Correct (hd.symm ▸ h) (@Term.value _ w.types _ _ w.runtime (m.body i.hom h)) :=
  fun δ dm => (m.body_value δ dm i h).symm ▸ a.equations _ _ _ _ _

end Methods

def Layout.publication {d} (x : Layout P t s d) : Publication :=
  if s.promised x.clause.fn then {values := [x.clause.fn]} else Classes.Adapter.definitionNames x.clause.fn

def Imports (v : Elaboration.Frame) (a : Tree) : Prop :=
  (v.lookup (a.path ++ [a.leaf])).map Sigma.fst = some ⟨1, Tree.param.arr a.self⟩ ∧
  (v.lookup (a.path ++ [a.node])).map Sigma.fst = some ⟨1, a.self.arr (a.self.arr a.self)⟩

/-- The rule accepts any body satisfying the independent equations with
the two operations translated in the preceding class environment. -/
inductive Installs (P : Datatype.Adapter.Prepared) (t : Surface.Target) :
    Elaboration.Frame → Scope → Surface.Decl → Publication → Elaboration.Frame → Prop where
  | mk {r s d} (w : World) (hr : w.rules = some r) (cls : Component (Classes.Adapter.rules t) r P.types)
      (x : Layout P t s d.val) (h : x.tree.group.Realizes w.types)
      (m : Methods w (inventory (cls.readNotes hr) s.visible) s x.tree x.clause)
      (u : Elaboration.Body w.frag m.scheme) :
      Imports w.frame x.tree → w.lookup (s.key x.clause.fn) = none → w.familyAt (s.key x.clause.fn) = none →
      m.Correct h (@Term.value _ w.types _ _ w.runtime u) →
      Installs P t w.frame s d x.publication
        ((w.extend (s.key x.clause.fn) m.scheme u).prepend
          (cls.note hr (.definition (s.key x.clause.fn) (m.profile.qualified x.tree)))).frame

def rules (P : Datatype.Adapter.Prepared) (t : Surface.Target) : Elaboration.Rules where
  target := t
  basis
  declaration := Installs P t

def hooks (inc : Component (rules P t) r P.types) (cls : Component (Classes.Adapter.rules t) r P.types) :
    Hooks (some r) P.types where
  plan target s d := (layout? P target s d.val).map fun x => .ok x.publication
  install w hr hd s d pub _ := (layout? P t s d.val).map fun (x : Layout P t s d.val) => do
    let k := s.key x.clause.fn
    (methods w (inventory (cls.readNotes hr) s.visible) s x.tree x.clause).bind fun m => do
      letI : Decidable (Imports w.frame x.tree) := by unfold Imports; infer_instance
      if ok : pub = x.publication ∧ Imports w.frame x.tree ∧ w.lookup k = none ∧ w.familyAt k = none then
        letI := P.types
        let i := inc.includes hr hd
        let h := x.realizes P
        let u := m.body i.hom h
        let note := cls.note hr (.definition k (m.profile.qualified x.tree))
        let ext := (Extension.add w k m.scheme u ok.2.2.1).comp (.note (w.extend k m.scheme u) note)
        return ⟨_, ext, _, hr, inc.rules.2.2.1 _ _ _ _ _ (ok.1.symm ▸
          Installs.mk w hr cls x (hd.symm ▸ h) m u ok.2.1 ok.2.2.1 ok.2.2.2 (m.correct i h))⟩
      else reject d.span "conflicting binary fold or constructor profile"

variable (p : Standard.Prepared t)

def extend (std : Component p.rules r p.types) (base : Adapter r p.types) :
    Adapter ((rules p.groups t).union r std.rules.1) p.types :=
  fun _ inc =>
    let left := (Component.left (a := rules p.groups t) std.rules.1).trans inc
    let right := (Component.right (a := rules p.groups t) std.rules.1).trans inc
    (hooks left ((p.classes.trans std).trans right)).orElse (base _ right)

def adapter : Adapter ((rules p.groups t).union p.rules rfl) p.types :=
  extend p (.refl p.rules) p.adapter

end Silmaril.Logic.Lem.Recursion.Nominal.Binary
