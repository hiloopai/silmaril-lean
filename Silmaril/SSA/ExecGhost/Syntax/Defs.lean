module

public import Silmaril.SSA.Krishnaswami.Conc.Term.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Strengthen.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Ren.Thms

/-!
# Computational contexts for Neel Krishnaswami's threaded λ_lab

New Silmaril implementation of decisions 40, 44 and 45 of *ssa-v2*,
notes/concurrent/ghost.md. See NOTICES/KrishnaswamiSSA. This traversal
extends the domain of the pinned strengthening operation to threads
and locks. It does not change the syntax or the older erasure.
-/

@[expose] public section

namespace SSA.ExecGhost

open Nom Ref

variable {S : Sig}

/-- The first context is the full context. The second retains only
computational variables. Assertions can still refer to both classes. -/
inductive Scope : Ctx S → Ctx S → Type
  | all (Γ : Ctx S) : Scope Γ Γ
  | keep {Γ Δ : Ctx S} {A : S.Ty} : Scope Γ Δ → Scope (A :: Γ) (A :: Δ)
  | ghost {Γ Δ : Ctx S} {A : S.Ty} : Scope Γ Δ → Scope (A :: Γ) Δ

def Scope.embed : {Γ Δ : Ctx S} → Scope Γ Δ → Ren Δ Γ
  | _, _, .all Γ => Ren.id Γ
  | _, _, .keep s => s.embed.lift
  | _, _, .ghost s => s.embed.comp Ren.wk

def Scope.drop : {Γ Δ : Ctx S} → Scope Γ Δ → PRen Γ Δ
  | _, _, .all _ => fun _ v => some v
  | _, _, .keep s => s.drop.lift
  | _, _, .ghost s => fun _ v => (PRen.str v).bind (fun w => s.drop w)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- Reuse the pinned syntax and denotation with a singleton for the
fork and lock annotations. Only the two name types are used at run time.
No resource semantics on this model is invoked. -/
@[reducible] def unmarked (T : ThrModel I) : ThrModel I where
  Fml := Unit
  sem := fun _ => ∅
  sem_smul := fun _ _ _ h => h.elim
  lvl := fun _ => 0
  lvl_smul := fun _ _ => rfl
  tid := T.tid
  tidN := T.tidN
  lck := T.lck
  lckN := T.lckN

def unmarkedSlot (T : ThrModel I) {Γ : Ctx S} : FmlIn (unmarked T) Γ :=
  ⟨fun _ => (), fun _ _ => rfl, 0, fun _ => rfl⟩

/-- Every pure operand is strengthened by the partial renaming. The
only ghost binder is observe. A fork checks both the child and parent.
No action is erased or tested for executability here. -/
def eraseScoped : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTm T Γ l P →
    {Δ : Ctx S} → Scope Γ Δ → Option (CTm (unmarked T) Δ l P)
  | _, _, _, .stoup, _, _ => some .stoup
  | _, _, _, .fst t, _, s => (eraseScoped t s).map .fst
  | _, _, _, .snd t, _, s => (eraseScoped t s).map .snd
  | _, _, _, .pair t u, _, s => (eraseScoped t s).bind fun a => (eraseScoped u s).map (.pair a)
  | _, _, _, .top, _, _ => some .top
  | _, _, _, .lam r, _, s => (eraseScoped r s.keep).map .lam
  | _, _, _, .fix t u, _, s => (eraseScoped t s).bind fun a => (eraseScoped u s).map (.fix a)
  | _, _, _, .app t v, _, s => (eraseScoped t s).bind fun a => (v.pren s.drop).map (.app a)
  | _, _, _, .let_ v r, _, s => (v.pren s.drop).bind fun a => (eraseScoped r s.keep).map (.let_ a)
  | _, _, _, .op f v r, _, s => (v.pren s.drop).bind fun a => (eraseScoped r s.keep).map (.op f a)
  | _, _, _, .letpair v r, _, s =>
      (v.pren s.drop).bind fun a => (eraseScoped r s.keep.keep).map (.letpair a)
  | _, _, _, .case v r t, _, s => (v.pren s.drop).bind fun a =>
      (eraseScoped r s.keep).bind fun b => (eraseScoped t s.keep).map (.case a b)
  | _, _, _, .abort v, _, s => (v.pren s.drop).map .abort
  | _, _, _, .slet t u, _, s => (eraseScoped t s).bind fun a => (eraseScoped u s).map (.slet a)
  | _, _, _, .inhale _ _ _, _, _ | _, _, _, .exhale _ _ _, _, _ | _, _, _, .new _, _, _ => none
  | _, _, _, .observe _ _ r, _, s => eraseScoped r s.ghost
  | _, _, _, .fork _ _ c r, _, s => (eraseScoped c s).bind fun a =>
      (eraseScoped r s.keep).map (.fork (unmarkedSlot T) (unmarkedSlot T) a)
  | _, _, _, .join v r, _, s => (v.pren s.drop).bind fun a => (eraseScoped r s).map (.join a)
  | _, _, _, .detach v r, _, s => (v.pren s.drop).bind fun a => (eraseScoped r s).map (.detach a)
  | _, _, _, .newlock _ r, _, s => (eraseScoped r s.keep).map (.newlock (unmarkedSlot T))
  | _, _, _, .acquire v r, _, s => (v.pren s.drop).bind fun a => (eraseScoped r s).map (.acquire a)
  | _, _, _, .release v r, _, s => (v.pren s.drop).bind fun a => (eraseScoped r s).map (.release a)
  | _, _, _, .destroy v r, _, s => (v.pren s.drop).bind fun a => (eraseScoped r s).map (.destroy a)

/-- A value has a typing in the computational context. -/
def Computational {Γ Δ : Ctx S} {A : S.Ty} (s : Scope Γ Δ) (v : Tm S .pure Γ A) : Prop :=
  ∃ w : Tm S .pure Δ A, w.ren s.embed = v

/-- Independent of the erasure algorithm. The assertions and formulas
have no restriction on which variables they can mention. -/
def Separated : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTm T Γ l P →
    {Δ : Ctx S} → Scope Γ Δ → Prop
  | _, _, _, .stoup, _, _ | _, _, _, .top, _, _ => True
  | _, _, _, .fst t, _, s | _, _, _, .snd t, _, s => Separated t s
  | _, _, _, .pair t u, _, s | _, _, _, .fix t u, _, s | _, _, _, .slet t u, _, s =>
      Separated t s ∧ Separated u s
  | _, _, _, .lam r, _, s | _, _, _, .newlock _ r, _, s => Separated r s.keep
  | _, _, _, .app t v, _, s => Separated t s ∧ Computational s v
  | _, _, _, .let_ v r, _, s | _, _, _, .op _ v r, _, s => Computational s v ∧ Separated r s.keep
  | _, _, _, .letpair v r, _, s => Computational s v ∧ Separated r s.keep.keep
  | _, _, _, .case v r t, _, s => Computational s v ∧ Separated r s.keep ∧ Separated t s.keep
  | _, _, _, .abort v, _, s => Computational s v
  | _, _, _, .inhale _ _ _, _, _ | _, _, _, .exhale _ _ _, _, _ | _, _, _, .new _, _, _ => False
  | _, _, _, .observe _ _ r, _, s => Separated r s.ghost
  | _, _, _, .fork _ _ c r, _, s => Separated c s ∧ Separated r s.keep
  | _, _, _, .join v r, _, s | _, _, _, .detach v r, _, s
  | _, _, _, .acquire v r, _, s | _, _, _, .release v r, _, s | _, _, _, .destroy v r, _, s =>
      Computational s v ∧ Separated r s

/-- Syntactic generator test. All thread operations are runnable.
Use True for observations when testing exec, False to also require real.
The retired ghost formers fail either test. -/
def Admits (act : S.EOp → Prop) (obs : Prop) :
    {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTm T Γ l P → Prop
  | _, _, _, .stoup | _, _, _, .top | _, _, _, .abort _ => True
  | _, _, _, .fst t | _, _, _, .snd t | _, _, _, .lam t | _, _, _, .app t _
  | _, _, _, .let_ _ t | _, _, _, .letpair _ t | _, _, _, .join _ t | _, _, _, .detach _ t
  | _, _, _, .newlock _ t | _, _, _, .acquire _ t | _, _, _, .release _ t | _, _, _, .destroy _ t =>
      Admits act obs t
  | _, _, _, .pair t u | _, _, _, .fix t u | _, _, _, .slet t u
  | _, _, _, .case _ t u | _, _, _, .fork _ _ t u => Admits act obs t ∧ Admits act obs u
  | _, _, _, .op f _ t => act f ∧ Admits act obs t
  | _, _, _, .observe _ _ t => obs ∧ Admits act obs t
  | _, _, _, .inhale _ _ _ | _, _, _, .exhale _ _ _ | _, _, _, .new _ => False

end SSA.ExecGhost
