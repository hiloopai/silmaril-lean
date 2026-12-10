module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Institution.Thms

/-!
# Institutions of realizable program meanings

A sentence compares two realizable functions of the model and common input.
Its truth is pointwise in that model. The two languages provide their own
functions. No sentence is evaluated by compiling it into the other language.
Equality of these functions quotients *programs* by all their observations.
-/

@[expose] public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy

open CategoryTheory Silmaril.Elgot Silmaril.Logic.Institution Comparison
open Silmaril.SSA.LambdaRTL.Institution
  (Sig LawfulModel lawfulReductFunctor lawfulReductFunctor_id lawfulReductFunctor_comp)

variable (V K : Type) (M : Type → Type) [Monad M] (α D : Type)

/-- The complete meaning at one alphabet. -/
abbrev Behavior (F : Type) := PairModel F M α → (V → α) → D

/-- A language of programs whose meanings commute with instruction renaming. -/
structure Presentation where
  Prog : Type → Type
  eval : {F : Type} → Prog F → Behavior V M α D F
  rename : {F G : Type} → (F → G) → Prog F → Prog G
  natural : ∀ {F G} (h : F → G) a m σ,
    eval (rename h a) m σ = eval a (LawfulModel.reduct h m) σ

namespace Presentation

variable {V M α D} (P : Presentation V M α D) {F G : Type}

/-- The image keeps exactly the meanings realizable by this syntax. -/
abbrev Image (F : Type) := {b : Behavior V M α D F // ∃ a, P.eval a = b}

def of (a : P.Prog F) : P.Image F := ⟨P.eval a, a, rfl⟩

/-- Change the alphabet by precomposing with model reduct. -/
def map (h : F → G) (b : P.Image F) : P.Image G :=
  ⟨fun m σ => b.val (LawfulModel.reduct h m) σ, by
    obtain ⟨a, ha⟩ := b.property
    exact ⟨P.rename h a, funext fun m => funext fun σ => by rw [P.natural, ha]⟩⟩

def room (Q : D → D → Prop) (S : Sig) : Room.{0, 0, 0} where
  Sen := P.Image S.ops × P.Image S.ops
  Mod := Cat.of (Discrete (LawfulModel M α S.ops))
  Sat m pair := ∀ σ, Q (pair.1.val m.as σ) (pair.2.val m.as σ)

def institution (Q : D → D → Prop) : Inst.{1, 0, 0, 0, 0} where
  Sign := Sig
  I :=
    { obj := P.room Q
      map h := ⟨fun x => (P.map h x.1, P.map h x.2), lawfulReductFunctor h, fun _ _ => Iff.rfl⟩
      map_id S := Room.hom_ext rfl (lawfulReductFunctor_id S.ops)
      map_comp h k := Room.hom_ext rfl (lawfulReductFunctor_comp h k) }

end Presentation

variable [DecidableEq V] [DecidableEq K] [Iterate M]

/-- Two readings of the raw program languages, with adequacy witnesses.
Faithfulness is needed to identify the images with the native *exact*
observational quotients. It can be checked just at the public exit type. -/
structure Reading where
  read : M (K × α) → D
  faithful : Function.Injective read
  rtl : {F : Type} → CFG V K F → Behavior V M α D F
  ssa : {F : Type} → LexicalGraph V K F → Behavior V M α D F
  rtl_eq : ∀ {F} (g : CFG V K F) m σ, rtl g m σ = read (rtlObserve m g σ)
  ssa_eq : ∀ {F} (g : LexicalGraph V K F) m σ, ssa g m σ = read (ssaObserve m g σ)

variable [LawfulMonad M]

namespace Reading

variable {V K M α D} (E : Reading V K M α D)

def mutable : Presentation V M α D where
  Prog := CFG V K
  eval := E.rtl
  rename := CFG.mapOp
  natural h a m σ := (E.rtl_eq _ m σ).trans
    ((congrArg E.read (Institution.rtlObserve_mapOp h m a σ)).trans (E.rtl_eq a _ σ).symm)

def lexical : Presentation V M α D where
  Prog := fun F => LexicalGraph V K F
  eval := E.ssa
  rename := Institution.renameLexical
  natural h a m σ := (E.ssa_eq _ m σ).trans
    ((congrArg E.read (Institution.ssaObserve_rename h m a σ)).trans (E.ssa_eq a _ σ).symm)

variable {F : Type}

/-- Map a transfer-machine class to its unique realizable meaning. -/
def rtlMeaning (p : RTLClass V K F M α) : E.mutable.Image F :=
  ⟨fun m σ => E.read (rtlClassObserve m p σ),
    Quotient.inductionOn p fun g => ⟨g, funext fun m => funext (E.rtl_eq g m)⟩⟩

def ssaMeaning (p : SSAClass V K F M α) : E.lexical.Image F :=
  ⟨fun m σ => E.read (ssaClassObserve m p σ),
    Quotient.inductionOn p fun g => ⟨g, funext fun m => funext (E.ssa_eq g m)⟩⟩

/-- Comparison of the public observations on the native machine side. -/
def compare (Q : D → D → Prop) (a b : M (K × α)) : Prop := Q (E.read a) (E.read b)

end Reading

/-- The denotational reading solves the block equations independently on
each side. Its adequacy fields use the change of iteration boundary. -/
def blocks [LawfulElgotMonad M] : Reading V K M α (M (K × α)) where
  read := id
  faithful := Function.injective_id
  rtl g m σ := obs <$> denoteRTL m.val g σ
  ssa g m σ := denoteSSA m.val g.graph (fun x => σ x.1)
  rtl_eq _ _ _ := by rw [denoteRTL_eq_run]; rfl
  ssa_eq _ _ _ := by rw [denoteSSA_eq_run]; rfl

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy
