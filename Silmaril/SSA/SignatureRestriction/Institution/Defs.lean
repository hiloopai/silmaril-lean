module

public import Silmaril.Logic.Institution.Room
public import Silmaril.SSA.SignatureRestriction.Safety.Thms
public import Silmaril.SSA.SignatureRestriction.Runs.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Bisim.Thms

/-! Supported comparisons are sentences independent of the choice of machine. -/

@[expose] public section

namespace SSA.SignatureRestriction

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] [Nominal 𝔸 X] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {sem : F → Set (Part 𝔸 W F)}

open Silmaril.Logic.Institution CategoryTheory

variable {V : ActSig.{u}} [∀ k, Nominal 𝔸 (V.Arg k)] [∀ k, Nominal 𝔸 (V.Ret k)]
  {g : ActSig.Hom 𝔸 U V} (hg : g.RetBij)

/-- Action arguments run forwards and replies run backwards. -/
def compose (f : ActSig.Hom 𝔸 S U) (g : ActSig.Hom 𝔸 U V) : ActSig.Hom 𝔸 S V where
  kind := g.kind ∘ f.kind
  arg k x := g.arg _ (f.arg k x)
  ret k x := f.ret k (g.ret _ x)
  arg_smul π k x := by rw [f.arg_smul, g.arg_smul]
  ret_smul π k x := by rw [g.ret_smul, f.ret_smul]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
include hf hg in
theorem composeReplies : (compose f g).RetBij := fun k => (hf k).comp (hg _)

def identity (𝔸 : Type u) (S : ActSig.{u})
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] : ActSig.Hom 𝔸 S S :=
  ⟨id, fun _ => id, fun _ => id, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem identityReplies : (identity 𝔸 S).RetBij := fun _ => Function.bijective_id

variable (𝔸 W F X S) in
/-- A comparison at a part, with the allowed names and stops, read by one of the two orders. -/
structure Comparison where
  runs : Bool
  known : Finset 𝔸
  stop : Finset 𝔸 → Set (Part 𝔸 W F)
  part : Part 𝔸 W F
  left : Tree (thrSigF 𝔸 F S).R X
  right : Tree (thrSigF 𝔸 F S).R X
  left_support : Supports (↑known : Set 𝔸) left
  right_support : Supports (↑known : Set 𝔸) right

noncomputable def translate (j : Comparison 𝔸 W F X S) : Comparison 𝔸 W F X U :=
  ⟨j.runs, j.known, j.stop, j.part, Tree.relabel f hf j.left, Tree.relabel f hf j.right,
    Tree.relabel_supports j.left_support, Tree.relabel_supports j.right_support⟩

variable (X S sem) in
/-- All machines on the action signature, as a discrete category. -/
def room : Room.{u,u,u} where
  Sen := Comparison 𝔸 W F X S
  Mod := Cat.of (Discrete (Machine 𝔸 S W))
  Sat m j := if j.runs then LeR m.as sem j.stop j.known j.left j.right j.part
    else LeSRev m.as sem j.stop j.known j.left j.right j.part

/-- A corridor in the existing institution library. No machine laws are assumed. -/
noncomputable def corridor : room X S sem ⟶ room X U sem where
  sen := translate hf
  mod := Discrete.functor (fun m : Machine 𝔸 U W => Discrete.mk (m.restrict f))
  sat m j := by
    change (if j.runs then _ else _) ↔ (if j.runs then _ else _)
    split <;> first | erw [leR_iff hf] | erw [le_iff hf]
    all_goals exact ⟨fun h => ⟨j.left_support, j.right_support, h⟩, fun h => h.2.2⟩

end SSA.SignatureRestriction
