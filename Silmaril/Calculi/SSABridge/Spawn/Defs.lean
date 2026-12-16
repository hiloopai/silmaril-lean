module

public import Silmaril.Calculi.SSABridge.Refinement.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Spawn.Thms

/-! # Neel Krishnaswami's spawning regions as nested native LetParIter programs

A child computation is a typed block with one fewer level available for
nested spawning. Its argument captures the values in scope at the spawn.
Feedback runs inside a block and has no bound on the number of turns.
-/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Spawn

open Parallel (Typed extended tupleTy)
open Isotope.LetParIter
open Isotope.Institution (InstrSig)
open SSA.Ref (STm)

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W)

/-- Either run an ordinary region or start a unit-valued child. Both
instructions receive a tuple of values from the caller. -/
inductive Call (Child : SSA.Ctx S → Type) where
  | region {Γ A} (a : Typed (extended I) Γ A)
  | start {Γ} (child : Child Γ)

instance {Child : SSA.Ctx S → Type} : HasTy (Call I Child) (Ty S.Base) where
  src
    | .region (Γ := Γ) _ | .start (Γ := Γ) _ => typeCode (tupleTy Γ)
  trg
    | .region (A := A) _ => typeCode A
    | .start _ => .unit

instance {Child : SSA.Ctx S → Type} : HasEff (Call I Child) Bool where
  eff _ := true

/-- The instruction cannot name a child at level zero. -/
def Child : Nat → SSA.Ctx S → Type
  | 0, _ => Empty
  | k + 1, Γ => Typed (InstrSig.mk (Call I (Child k))) Γ .unit

abbrev signature (k : Nat) : Parallel.Signature S := InstrSig.mk (Call I (Child I k))

/-- Construct the environment tuple using native projections and products. -/
def frame (Q : Parallel.Signature S) : (Γ : SSA.Ctx S) → Typed Q Γ (tupleTy Γ)
  | [] => ⟨_, .unit⟩
  | _ :: Γ => ⟨_, .pair (Typing.lift (frame Q Γ).typing) (.bv (i := 0))⟩

variable {Γ : SSA.Ctx S} {A : S.Ty} {L : S.LTy}

def region (k : Nat) (a : Typed (extended I) Γ A) : Typed (signature I k) Γ A :=
  .op (P := signature I k) (Call.region a) (frame (signature I k) Γ)

def start (k : Nat) (a : Typed (signature I k) Γ .unit) : Typed (signature I (k + 1)) Γ .unit :=
  .op (P := signature I (k + 1)) (Call.start (Γ := Γ) a) (frame (signature I (k + 1)) Γ)

/-- Only entering a spawned child consumes a level. -/
def depth : {Γ : SSA.Ctx S} → {L : S.LTy} → STm I Γ L → Nat
  | _, _, .lift _ => 0
  | _, _, .spawn e s => max (depth e + 1) (depth s)
  | _, _, .seq s t | _, _, .case _ s t => max (depth s) (depth t)
  | _, _, .par r s t => max (max (depth r) (depth s)) (depth t)
  | _, _, .iter _ s => depth s

def emit : {Γ : SSA.Ctx S} → {L : S.LTy} → (t : STm I Γ L) →
    (k : Nat) → depth I t ≤ k → Typed (signature I k) Γ L.erase
  | _, _, .lift r, k, _ => region I k (Parallel.compile I r)
  | _, _, .spawn _ _, 0, h => False.elim (Nat.not_succ_le_zero _ (max_le_iff.mp h).1)
  | _, _, .spawn e s, k + 1, h =>
    let child := emit e k (Nat.le_of_succ_le_succ (max_le_iff.mp h).1)
    let body := emit s (k + 1) (max_le_iff.mp h).2
    ⟨_, .let₁ (start I k child).typing (Typing.lift body.typing)⟩
  | _, _, .seq s t, k, h => .let₁ (emit s k (max_le_iff.mp h).1) (emit t k (max_le_iff.mp h).2)
  | _, _, .par r s t, k, h =>
    let hs := max_le_iff.mp (max_le_iff.mp h).1
    .let₂ (.par (emit r k hs.1) (emit s k hs.2)) (emit t k (max_le_iff.mp h).2)
  | _, _, .case v s t, k, h =>
    .case (h := hasCase) (region I k ((Parallel.enriched I).value v))
      (emit s k (max_le_iff.mp h).1) (emit t k (max_le_iff.mp h).2)
  | _, _, .iter v s, k, h =>
    .iter (h := rfl) (region I k ((Parallel.enriched I).value v)) (emit s k h)

def compile (t : STm I Γ L) : Typed (signature I (depth I t)) Γ L.erase :=
  emit I t (depth I t) (Nat.le_refl _)

open SSA (Tree)
open SSA.Machine (Sched)
open Isotope.Semantics (InstructionModel BoundEnv)

/-- A result is paired with the finitely supported residual thread. -/
abbrev Threads (X : Type) := I.T (X × I.Th)

/-- Supply the interpreter operations directly. No associativity of
scheduler-sensitive sequencing is required. -/
@[instance_reducible] noncomputable def threadMonad : Monad (Threads I) where
  pure a := Sched.lift N (Tree.ret a)
  bind := I.sch.seqS

attribute [local instance] SSA.Machine.instNominalPUnit

noncomputable def control : Isotope.Parallel.Control .iter (Ty.denote I.base) (Threads I) where
  sum _ _ _ := Equiv.refl _
  zero _ := Equiv.refl _
  loop _ {_} {_} c x := I.sch.iterS c (x, Tree.fs N (Tree.ret PUnit.unit))

noncomputable def eval {Φ : Type} [HasTy Φ (Ty S.Base)]
    (J : InstructionModel (Ty.denote I.base) Φ (Threads I))
    {n : Nat} {β : Isotope.BoundCtx (Ty S.Base) n} {t : Tm Empty Φ n} {X : Ty S.Base}
    (d : Isotope.Parallel.Derivation Φ .nil β t X) (ρ : BoundEnv (Ty.denote I.base) β) :
    Threads I (Ty.denote I.base X) :=
  letI := threadMonad I
  d.denote (Ty.denote I.base) J I.sch.joinP (control I) (fun x => x.elim) ρ

def capture (Γ : SSA.Ctx S) (x : Ty.denote I.base (typeCode (tupleTy Γ))) : I.env Γ :=
  Parallel.unpack I Γ (cast (Parallel.carrier I (tupleTy Γ)).symm x)

noncomputable def calls {C : SSA.Ctx S → Type}
    (child : ∀ {Γ}, C Γ → I.env Γ → Threads I PUnit) :
    InstructionModel (Ty.denote I.base) (Call I C) (Threads I) where
  eval
    | .region (Γ := Γ) a, x =>
      Sched.lift N (Parallel.packTree I (Parallel.run I a (capture I Γ x)))
    | .start (Γ := Γ) t, x => Sched.spawnR N (Sched.close (child t (capture I Γ x)))

/-- Interpret child instructions by running their native blocks. -/
noncomputable def model : (k : Nat) →
    InstructionModel (Ty.denote I.base) (Call I (Child I k)) (Threads I)
  | 0 => calls I (fun e _ => Empty.elim e)
  | k + 1 => calls I (fun {Γ} (a : Typed (signature I k) Γ .unit) γ =>
      eval I (model k) a.typing (Parallel.environment I γ))

noncomputable def run {k : Nat} (a : Typed (signature I k) Γ A) (γ : I.env Γ) : Threads I (I.ty A) :=
  cast (congrArg (Threads I) (Parallel.carrier I A)).symm
    (eval I (model I k) a.typing (Parallel.environment I γ))

/-- Simultaneously substitute pure values in the source syntax. The spawning
layer has no additional label binder visible to the child. -/
def subst : {Γ Δ : SSA.Ctx S} → {L : S.LTy} → STm I Γ L → SSA.Subst Γ Δ → STm I Δ L
  | _, _, _, .lift r, σ => .lift (r.subst σ)
  | _, _, _, .spawn e s, σ => .spawn (subst e σ) (subst s σ)
  | _, _, _, .seq s t, σ => .seq (subst s σ) (subst t σ.lift)
  | _, _, _, .par r s t, σ => .par (subst r σ) (subst s σ) (subst t σ.lift.lift)
  | _, _, _, .case v s t, σ => .case (v.subst σ) (subst s σ.lift) (subst t σ.lift)
  | _, _, _, .iter v s, σ => .iter (v.subst σ) (subst s σ.lift)

def images (k : Nat) {Δ : SSA.Ctx S} : {Γ : SSA.Ctx S} → SSA.Subst Γ Δ → (i : Fin Γ.length) →
    Institution.Expr (signature I k) (.nil : Isotope.Ctx Empty _) (context Δ) ((context Γ).get i)
  | [], _, i => Fin.elim0 i
  | _ :: _, σ, i =>
    Fin.cases (region I k ((Parallel.enriched I).value (σ .z))) (images k (fun _ x => σ (.s x))) i

/-- Native bound substitution at the same level as the original expression. -/
def substitute {Δ : SSA.Ctx S} {k : Nat} (σ : SSA.Subst Γ Δ) (a : Typed (signature I k) Γ A) :
    Typed (signature I k) Δ A :=
  ⟨_, Typing.bsubst (fun i => (images I k σ i).typing) a.typing⟩

/-- The source safety test on a native block, including its residual threads. -/
def holds {k : Nat} (K : SSA.Ref.LTyR I Γ L) (a : Typed (signature I k) Γ L.erase)
    (p : SSA.Ref.Assn I Γ) : Prop :=
  ∀ γ, ∀ w ∈ p.sat γ, ∀ D : Finset N, SSA.Nom.supp γ ⊆ D →
    I.M.Safe {SSA.SepAlg.emp} D (run I a γ) w (SSA.Machine.spawnPost I.M {SSA.SepAlg.emp} fun _ => K.post γ)

end Silmaril.Calculi.SSABridge.Spawn
