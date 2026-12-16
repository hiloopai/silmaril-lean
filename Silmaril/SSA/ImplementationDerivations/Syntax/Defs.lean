module

public import Silmaril.SSA.ImplementationMaps.Model.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Thms

/-!
# Syntactic implementation maps for threads

Neel Krishnaswami, *ssa-v2*, notes/lab-assertions-theory.md §7 and
notes/concurrent/theorems.md §6.4. New extension of his concurrent calculus.
See NOTICES/KrishnaswamiSSA for provenance and the pinned revision.
-/

@[expose] public section

namespace SSA.Ref.ImplementationDerivations

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- Change ordinary transitions while keeping the interpretation of data,
the states, and the two branches of the scheduler instruction. -/
structure Runtime (I : Model 𝔸 S W) where
  machine : Machine 𝔸 (actSigOf S I.base) W
  choice : ∀ w, machine.step I.sched.ch w = I.mach.step I.sched.ch w

namespace Runtime

abbrev same (I : Model 𝔸 S W) : Runtime I := ⟨I.mach, fun _ => rfl⟩

abbrev model (B : Runtime I) : Model 𝔸 S W :=
  { I with
    mach := B.machine
    sched := { I.sched with step_eq := fun w => (B.choice w).trans (I.sched.step_eq w) } }

/-- The sequential atomic pullback is one possible runtime. -/
noncomputable abbrev atomic (F : ImplementationMaps.Syntax I)
    (keep : F.body I.sched.ch.kind = none) : Runtime I :=
  ⟨(ImplementationMaps.reduct F keep).mach, fun w =>
    ((ImplementationMaps.reduct F keep).sched.step_eq w).trans (I.sched.step_eq w).symm⟩

abbrev reverse (B : Runtime I) : Runtime B.model := ⟨I.mach, fun w => (B.choice w).symm⟩

abbrev threads (B : Runtime I) (T : ThrModel I) : ThrModel B.model :=
  { T with
    tidN := ⟨T.tidN.of, T.tidN.nm, T.tidN.of_smul, T.tidN.nm_smul, T.tidN.nm_of⟩
    lckN := ⟨T.lckN.of, T.lckN.nm, T.lckN.of_smul, T.lckN.nm_smul, T.lckN.nm_of⟩ }

def assertion (B : Runtime I) {Γ} (P : Assn I Γ) : Assn B.model Γ :=
  ⟨P.sat, P.smul_mem⟩

def formula (B : Runtime I) {T : ThrModel I} {Γ} (P : FmlIn T Γ) : FmlIn (B.threads T) Γ :=
  ⟨P.at, P.at_smul, P.lv, P.lvl_at⟩

end Runtime

variable {T : ThrModel I} {B : Runtime I} {Γ : Ctx S} {l : S.LTy}

abbrev Body (T : ThrModel I) (f : S.EOp) := CTm T [S.esrc f] (.arr (S.etrg f)) .reg

/-- A simultaneous substitution. Inserted code has a private return
label and one argument, with no access to the specification ghost. -/
structure Translation (T : ThrModel I) (B : Runtime I) where
  body : (f : S.EOp) → Option (Body (B.threads T) f)

def call {f : S.EOp} (t : Option (Body T f)) (v : Tm S .pure Γ (S.esrc f))
    (r : CTm T (S.etrg f :: Γ) l .reg) : CTm T Γ l .reg :=
  match t with
  | none => .op f v r
  | some c => .slet (.lam r) (c.subst (ImplementationMaps.argument v))

namespace Translation

/-- Keep every primitive when changing only its interpretation. -/
def retain (T : ThrModel I) (B : Runtime I) : Translation T B := ⟨fun _ => none⟩

variable (F : Translation T B)

/-- Traverse both labels and regions, including fork children and lock
annotations. The value language and the meanings of assertions are fixed. -/
def term : {Γ : Ctx S} → {l : S.LTy} → {p : S.CTy} → CTm T Γ l p → CTm (B.threads T) Γ l p
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (term t)
  | _, _, _, .snd t => .snd (term t)
  | _, _, _, .pair t u => .pair (term t) (term u)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (term r)
  | _, _, _, .fix s t => .fix (term s) (term t)
  | _, _, _, .app t v => .app (term t) v
  | _, _, _, .let_ v r => .let_ v (term r)
  | _, _, _, .op f v r => call (F.body f) v (term r)
  | _, _, _, .letpair v r => .letpair v (term r)
  | _, _, _, .case v r s => .case v (term r) (term s)
  | _, _, _, .abort v => .abort v
  | _, _, _, .slet t u => .slet (term t) (term u)
  | _, _, _, .inhale A P r => .inhale A (B.assertion P) (term r)
  | _, _, _, .exhale A P r => .exhale A (B.assertion P) (term r)
  | _, _, _, .observe A P r => .observe A (B.assertion P) (term r)
  | _, _, _, .new r => .new (term r)
  | _, _, _, .fork P Q c r => .fork (B.formula P) (B.formula Q) (term c) (term r)
  | _, _, _, .join v r => .join v (term r)
  | _, _, _, .detach v r => .detach v (term r)
  | _, _, _, .newlock Q r => .newlock (B.formula Q) (term r)
  | _, _, _, .acquire v r => .acquire v (term r)
  | _, _, _, .release v r => .release v (term r)
  | _, _, _, .destroy v r => .destroy v (term r)

end Translation

end SSA.Ref.ImplementationDerivations
