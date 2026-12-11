module

public import Silmaril.Logic.Lem.Datatype.Nested.Mutual.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Nested.Mutual.Substitution

/-! # Interpretation at every pointed parameter assignment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Mutual
open Core
open Positive.Branching (Labels)
variable {H : Header} {G : Group H} {L : Labels G nested} {V W : Fin H.params → Type}

theorem cut_join (σ : Shape.Sub H) (f : ∀ k, W k ≃ Tree L V (σ k)) {e} (t : Tree L W e) :
    Tree.cut σ f e (Tree.join σ f t) rfl = t := Proofs.cut_join σ f t

theorem join_cut (σ : Shape.Sub H) (f : ∀ k, W k ≃ Tree L V (σ k)) (e) (t : Tree L V (Shape.sub σ e)) :
    Tree.join σ f (Tree.cut σ f e t rfl) = t := Proofs.join_cut σ f t e rfl

/-- Replace parameter leaves by their entire trees. Cutting uses the
original shape, so even repeated or equal substitutions are invertible. -/
def Tree.substEquiv (σ : Shape.Sub H) (f : ∀ k, W k ≃ Tree L V (σ k))
    (e : Shape H) : Tree L W e ≃ Tree L V (Shape.sub σ e) where
  toFun := Tree.join σ f
  invFun t := Tree.cut σ f e t rfl
  left_inv := cut_join σ f
  right_inv := join_cut σ f e

abbrev values (δ : TyEnv H.params) := fun k => (δ k).carrier

instance : Labels.Carriers nested where
  member L _ _ δ i := Tree L (values δ) (.root i)

/-- Sufficient, not necessary, evidence of inhabitation at every
assignment. An empty constructor satisfies this condition too. -/
structure Base (L : Labels G nested) (i : H.Index) where
  tag : G.Tag i
  param : G.Slot i tag → Fin H.params
  eqn : ∀ j, slot L i tag j = .var (param j)

variable (D : TypeModel) (base : ∀ i, Base L i)

def meaning (i : H.Index) : (H.head i).Meaning := fun _ δ =>
  let b := base i
  ⟨Tree L (values δ) (.root i), .node i Shape.var b.tag
    (fun j => (b.eqn j).symm ▸ Tree.leaf (b.param j) (δ (b.param j)).point)⟩

@[instance_reducible] def install := bindHeads D H.head (meaning base)

theorem agrees (ok : G.Checked) : Agrees H.old (install D base) D :=
  fun c hc => bindHeads_other D H.head _ c fun i e => ok.fresh i (e ▸ hc)

theorem realizes (ok : G.Checked) : L.Realizes (install D base) := by
  intro ν δ i
  change ((install D base).interpret (H.head i) ν δ).carrier = Tree L (values δ) (.root i)
  rw [install, bindHeads_at _ _ _ (fun {_ _} => ok.distinct _ _)]; rfl

variable {D} (h : L.Realizes D) (ν : Sizes H.lengths) (δ : TyEnv H.params)

def arguments (D : TypeModel) (ν : Sizes H.lengths) (δ : TyEnv H.params) (σ : Shape.Sub H) : TyEnv H.params :=
  fun k => (Shape.type ν (σ k)).denote δ

def member (i : H.Index) : Val δ (H.self ν i) ≃ Tree L (values δ) (.root i) :=
  Equiv.cast (h ν δ i)

/-- The recursion follows the finite written type, not a recursive
interpretation of the group's heads. -/
def expand : (e : Shape H) → Val δ (e.type ν) ≃ Tree L (values δ) e
  | .var k => (Tree.leafEquiv (L := L) (V := values δ) k).symm
  | .app i σ => (member h ν (arguments D ν δ σ) i).trans
      (Tree.substEquiv σ (fun k => expand (σ k)) (.root i))

/-- Expose the same field in the substituted tree and in the actual
constructor's parameter environment. -/
def child (σ : Shape.Sub H) (e : Shape H) :
    Val (arguments D ν δ σ) (e.type ν) ≃ Tree L (values δ) (Shape.sub σ e) :=
  (expand h ν (arguments D ν δ σ) e).trans (Tree.substEquiv σ (fun k => expand h ν δ (σ k)) e)

def field (e : Shape H) : Val δ (e.type ν) ≃ Tree L (values δ) (Shape.sub Shape.var e) :=
  (expand h ν δ e).trans (Equiv.cast (congrArg (Tree L (values δ)) e.sub_id.symm))

instance : Labels.View nested where
  unfold {_ _ L _} h ν δ i :=
    ((member h ν δ i).trans (Tree.nodeEquiv i Shape.var)).trans
      (Equiv.sigmaCongrRight fun c => Equiv.piCongrRight fun j => (field h ν δ (slot L i c j)).symm)

theorem member_make (i : H.Index) (c : G.Tag i) (xs : Curried.Args δ (L.args ν i c)) :
    member h ν δ i (h.make ν δ i c xs) = .node i Shape.var c (fun j => field h ν δ (slot L i c j) (xs j)) :=
  (member h ν δ i).apply_symm_apply _

/-- Change from the constructor's assignment to the surrounding
assignment while retaining the entire child tree. -/
def rebase (σ : Shape.Sub H) (e : Shape H) :
    Val (arguments D ν δ σ) (e.type ν) ≃ Val δ ((Shape.sub σ e).type ν) :=
  (child h ν δ σ e).trans (expand h ν δ (Shape.sub σ e)).symm

abbrev Predicate (D : TypeModel) (ν : Sizes H.lengths) (δ : TyEnv H.params) :=
  (e : Shape H) → Val δ (e.type ν) → Prop

def Closed (P : Predicate D ν δ) : Prop :=
  (∀ k x, P (.var k) x) ∧
  ∀ i σ c xs, (∀ j, P _ (rebase h ν δ σ (slot L i c j) (xs j))) →
    P (.app i σ) (h.make ν (arguments D ν δ σ) i c xs)

end Silmaril.Logic.Lem.Datatype.Nested.Mutual
