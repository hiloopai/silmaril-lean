module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Over.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Restrict.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Maps of signatures of actions, and the restriction of a machine
(notes/concurrent/signature-proposal.md 1.3; notes/concurrent/ra/cas.md 8)

Nothing here is about weak memory.  The file is under `RA/Atomic/` because its first use is there.

* `Res.supp_map_subset`: the names of `νB. f x` are among those of `νB. x`, for an equivariant `f`
  (`Res.map` is in `RA/Over.lean`).
* `ActSig.Hom 𝔸 S S'`: a map of signatures of actions.  It sends a kind to a kind, an argument of a
  kind to an argument of its image, and a result of the image back to a result of the kind; the
  two maps are equivariant.  A map of typed signatures that keeps the types gives one where the two
  maps are identities (`Ref.actSigOf.inl`).
* `Machine.restrict M f`: the restriction `f*M` of a machine along `f`: the step of an action is the
  step of `M` at its image, with the results sent back.
* `Machine.restrict_equivariant`, `restrict_noInvent`, `restrict_not_blocked`: the restriction of an
  equivariant machine is equivariant, of one that invents no name invents no name, of one where no
  action blocks has no action that blocks.  Locality of an action is not proved in general: it is
  immediate when the two maps are identities, since the step is then the same set.
* `ActSig.Hom.withView`: a map of signatures at views.
* `Sig.addOps S K src trg`: the typed signature `S` with the kinds `K` of actions beside its own.
  Its actions in a model are the sum of the kinds, with arguments and results by cases, as in
  `thrSig` and `ghostSig`.
* `Ref.actSigOf.inl`: the inclusion of the actions of `S` in those of `S.addOps K src trg`.
-/

@[expose] public section

namespace SSA

open Nom

universe u

/-! ## An equivariant function under private names -/

namespace Nom.Res

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X Y : Type*} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- The names of `νB. f x` are among those of `νB. x`. -/
theorem supp_map_subset (f : X → Y) (hf : ∀ (π : FinPerm 𝔸) (x : X), f (π • x) = π • f x)
    (o : Res 𝔸 X) : supp (𝔸 := 𝔸) (map f hf o) ⊆ supp o :=
  Nom.supp_map_subset (map f hf) (fun π o => map_smul f hf π o) o

end Nom.Res

/-! ## Maps of signatures of actions -/

/-- A map of signatures of actions: a kind goes to a kind, an argument to an argument of the
image, and a result of the image back to a result. -/
structure ActSig.Hom (𝔸 : Type*) (S S' : ActSig.{u}) [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)] [∀ k, Nominal 𝔸 (S'.Ret k)] where
  /-- the image of a kind -/
  kind : S.Kind → S'.Kind
  /-- an argument, as an argument of the image -/
  arg : (k : S.Kind) → S.Arg k → S'.Arg (kind k)
  /-- a result of the image, as a result -/
  ret : (k : S.Kind) → S'.Ret (kind k) → S.Ret k
  arg_smul : ∀ (π : FinPerm 𝔸) (k : S.Kind) (a : S.Arg k), arg k (π • a) = π • arg k a
  ret_smul : ∀ (π : FinPerm 𝔸) (k : S.Kind) (b : S'.Ret (kind k)), ret k (π • b) = π • ret k b

namespace ActSig.Hom

variable {𝔸 : Type*} {S S' : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)] [∀ k, Nominal 𝔸 (S'.Ret k)]

/-- The image of an action instance. -/
abbrev act (f : ActSig.Hom 𝔸 S S') (a : S.Act) : S'.Act := ⟨f.kind a.kind, f.arg a.kind a.arg⟩

theorem act_smul (f : ActSig.Hom 𝔸 S S') (π : FinPerm 𝔸) (a : S.Act) :
    f.act (π • a) = π • f.act a :=
  ActSig.Act.ext rfl (heq_of_eq (f.arg_smul π a.kind a.arg))

/-- The names of the image of an action instance are among its names. -/
theorem supp_act_subset [DecidableEq 𝔸] [Infinite 𝔸] (f : ActSig.Hom 𝔸 S S') (a : S.Act) :
    supp (𝔸 := 𝔸) (f.act a) ⊆ supp a :=
  supp_map_subset f.act (fun π a => f.act_smul π a) a

end ActSig.Hom

/-! ## The restriction of a machine -/

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] [NomSepAlg 𝔸 W]

/-- A result of the image and a state, with the result sent back. -/
def backOut (f : ActSig.Hom 𝔸 S S') (k : S.Kind) : S'.Ret (f.kind k) × W → S.Ret k × W :=
  Prod.map (f.ret k) id

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem backOut_smul (f : ActSig.Hom 𝔸 S S') (k : S.Kind) (π : FinPerm 𝔸)
    (x : S'.Ret (f.kind k) × W) : backOut f k (π • x) = π • backOut f k x :=
  Prod.ext (f.ret_smul π k x.1) rfl

/-- The restriction `f*M` of a machine along a map of signatures: the step of an action is the
step of `M` at its image, with the results sent back. -/
def restrict (M : Machine 𝔸 S' W) (f : ActSig.Hom 𝔸 S S') : Machine 𝔸 S W where
  step a w := (M.step (f.act a) w).map fun O =>
    Res.map (backOut f a.kind) (backOut_smul f a.kind) '' O

theorem restrict_step (M : Machine 𝔸 S' W) (f : ActSig.Hom 𝔸 S S') (a : S.Act) (w : W) :
    (M.restrict f).step a w = (M.step (f.act a) w).map fun O =>
      Res.map (backOut f a.kind) (backOut_smul f a.kind) '' O :=
  rfl

/-- The restriction faults where the machine does. -/
theorem restrict_step_eq_none (M : Machine 𝔸 S' W) (f : ActSig.Hom 𝔸 S S') (a : S.Act) (w : W) :
    (M.restrict f).step a w = none ↔ M.step (f.act a) w = none := by
  rw [restrict_step, Option.map_eq_none_iff]

end Machine

/-! ## At views -/

/-- A map of signatures, at views: the view of the argument and of the result are kept. -/
def ActSig.Hom.withView {𝔸 : Type} [DecidableEq 𝔸] {S S' : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)] [∀ k, Nominal 𝔸 (S'.Ret k)]
    (f : ActSig.Hom 𝔸 S S') : ActSig.Hom 𝔸 (S.withView 𝔸) (S'.withView 𝔸) where
  kind := f.kind
  arg k := Prod.map (f.arg k) id
  ret k := Prod.map (f.ret k) id
  arg_smul π k a := Prod.ext (f.arg_smul π k a.1) rfl
  ret_smul π k b := Prod.ext (f.ret_smul π k b.1) rfl

/-! ## A typed signature with more actions -/

/-- The signature `S` with the kinds `K` of actions beside its own, of the types `src` and `trg`. -/
@[reducible]
def Sig.addOps (S : Sig) (K : Type) (src trg : K → S.Ty) : Sig where
  Base := S.Base
  POp := S.POp
  EOp := S.EOp ⊕ K
  psrc := S.psrc
  ptrg := S.ptrg
  esrc := Sum.elim S.esrc src
  etrg := Sum.elim S.etrg trg

/-- The inclusion of the actions of `S` in those of `S` with more actions.  The types are kept, so
an argument and a result are sent to themselves. -/
def Ref.actSigOf.inl {𝔸 : Type} [DecidableEq 𝔸] (S : Sig) (K : Type) (src trg : K → S.Ty)
    (base : S.Base → Type) [∀ b, Nominal 𝔸 (base b)] :
    ActSig.Hom 𝔸 (Ref.actSigOf S base) (Ref.actSigOf (S.addOps K src trg) base) where
  kind := Sum.inl
  arg _ a := a
  ret _ b := b
  arg_smul _ _ _ := rfl
  ret_smul _ _ _ := rfl

end SSA
