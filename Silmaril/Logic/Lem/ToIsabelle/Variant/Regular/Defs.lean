module

public import Silmaril.Logic.Lem.Datatype.Induction.Thms
public import Silmaril.Logic.Lem.Datatype.Operators.Thms
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Variant.Regular.Tree

/-! # Simultaneous regular datatypes at one Isabelle/HOL specialization

Keep constructor fields in their declared order. A field containing a
product or list is one argument. Only external leaves need coordinates.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Regular

open Datatype Core
variable {H : Header} (G : Group H) (V : H.Atom → Type)

abbrev Member (i : H.Index) := G.Tree V (.member i)
abbrev Value (s : Field H) := s.Result V (Member G V)
abbrev Args (i : H.Index) (c : G.Tag i) := (j : G.Slot i c) → Value G V (G.field i c j)

/-- Expose ordinary products and lists down to the next recursive member. -/
def unpack : (s : Field H) → G.Tree V s ≃ Value G V s
  | .atom a => Group.Tree.atomEquiv a
  | .member _ => Equiv.refl _
  | .prod a b => (Group.Tree.pairEquiv a b).trans ((unpack a).prodCongr (unpack b))
  | .list a => (Group.Tree.manyEquiv a).trans (List.equivSigmaTuple.symm.trans (unpack a).listEquivOfEquiv)

def out (i : H.Index) : Member G V i ≃ Σ c, Args G V i c :=
  (Group.Tree.nodeEquiv i).trans (Equiv.sigmaCongrRight fun c =>
    Equiv.piCongrRight fun j => unpack G V (G.field i c j))

def ctor (i : H.Index) (c : G.Tag i) (xs : Args G V i c) : Member G V i :=
  (out G V i).symm ⟨c, xs⟩

universe u

/-- The branch vector precedes the scrutinee, as in the HOL datatype case operator. -/
def cases (i : H.Index) {Y : Type u} (b : ∀ c, Args G V i c → Y) (x : Member G V i) : Y :=
  let p := out G V i x
  b p.1 p.2

variable {G V} {W : H.Atom → Type}

theorem map_inverse (e : ∀ a, V a ≃ W a) {s : Field H} (x : G.Tree V s) :
    (x.map (fun a => e a)).map (fun a => (e a).symm) = x := by
  rw [Proofs.compose]
  exact (congrArg (fun f => x.map f) (funext fun a => funext (e a).symm_apply_apply)).trans (Proofs.identity x)

def relabel (e : ∀ a, V a ≃ W a) (s : Field H) : G.Tree V s ≃ G.Tree W s :=
  ⟨Group.Tree.map (fun a => e a), Group.Tree.map (fun a => (e a).symm),
    map_inverse e, map_inverse (fun a => (e a).symm)⟩

theorem relabel_refl (s : Field H) :
    relabel (G := G) (fun a => Equiv.refl (V a)) s = Equiv.refl _ :=
  Equiv.ext Proofs.identity

theorem relabel_trans {U : H.Atom → Type} (e : ∀ a, V a ≃ W a) (f : ∀ a, W a ≃ U a) (s : Field H) :
    (relabel (G := G) e s).trans (relabel f s) = relabel (fun a => (e a).trans (f a)) s :=
  Equiv.ext (Proofs.compose (fun a => e a) (fun a => f a))

/-- On a recursive result the leaf change acts only on nonrecursive data. -/
def results {R : H.Index → Type} (e : ∀ a, V a ≃ W a) :
    (s : Field H) → s.Result V R ≃ s.Result W R
  | .atom a => e a
  | .member _ => Equiv.refl _
  | .prod a b => (results e a).prodCongr (results e b)
  | .list a => (results e a).listEquivOfEquiv

def branches {R : H.Index → Type} (e : ∀ a, V a ≃ W a) (b : G.Algebra W R) : G.Algebra V R :=
  fun i c xs => b i c (fun j => results e (G.field i c j) (xs j))

variable {D : TypeModel} (h : G.Realizes D) {ν : Sizes H.lengths} {δ : TyEnv H.params}
  (e : ∀ a, H.values D ν δ a ≃ V a)

/-- The old type interpretation, parameters and widths are fixed only for this instance. -/
def coordinates : (s : Field H) → Val δ (s.type ν) ≃ Value G V s
  | .atom a => e a
  | .member i => (h.fieldEquiv ν δ (.member i)).symm.trans (relabel e (.member i))
  | .prod a b => (coordinates a).prodCongr (coordinates b)
  | .list a => (coordinates a).listEquivOfEquiv

def args (i : H.Index) (c : G.Tag i) : Curried.Args δ (G.args ν i c) ≃ Args G V i c :=
  Equiv.piCongrRight fun j => coordinates h e (G.field i c j)

end Silmaril.Logic.Lem.ToIsabelle.Variant.Regular
