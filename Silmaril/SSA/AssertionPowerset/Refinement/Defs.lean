module

public import Silmaril.SSA.AssertionPowerset.Requirement.Thms
public import Silmaril.SSA.Krishnaswami.Lab.SemSubst.Thms

/-! # Refined λ_lab in the full predicate meta-logic

Neel Krishnaswami, *λ_lab with assertions: the calculus, powerset version*,
§§2–3 and 6. The data language, stoup, binders and substitutions are
Krishnaswami's original intrinsically typed syntax.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

universe u

/-- Evaluate code and calculate derivable preconditions independently,
sharing the same environment and pure values. -/
@[reducible] def joint (K J : SSA.IndexedElgotFreyd.{u} (Type u)) :
    SSA.IndexedElgotFreyd.{u} (Type u) where
  Hom D X := K.Hom D X × J.Hom D X
  pure f := (K.pure f, J.pure f)
  reidx f g := (K.reidx f g.1, J.reidx f g.2)
  bind f g := (K.bind f.1 g.1, J.bind f.2 g.2)
  case f g := (K.case f.1 g.1, J.case f.2 g.2)
  abort := (K.abort, J.abort)
  iter f := (K.iter f.1, J.iter f.2)
  reidx_id _ := Prod.ext (K.reidx_id _) (J.reidx_id _)
  reidx_comp _ _ _ := Prod.ext (K.reidx_comp _ _ _) (J.reidx_comp _ _ _)
  reidx_pure _ _ := Prod.ext (K.reidx_pure _ _) (J.reidx_pure _ _)
  pure_bind _ _ := Prod.ext (K.pure_bind _ _) (J.pure_bind _ _)
  bind_pure _ := Prod.ext (K.bind_pure _) (J.bind_pure _)
  bind_assoc _ _ _ := Prod.ext (K.bind_assoc _ _ _) (J.bind_assoc _ _ _)
  reidx_bind _ _ _ := Prod.ext (K.reidx_bind _ _ _) (J.reidx_bind _ _ _)
  inl_case _ _ := Prod.ext (K.inl_case _ _) (J.inl_case _ _)
  inr_case _ _ := Prod.ext (K.inr_case _ _) (J.inr_case _ _)
  case_ext hl hr := Prod.ext (K.case_ext (congrArg Prod.fst hl) (congrArg Prod.fst hr))
    (J.case_ext (congrArg Prod.snd hl) (congrArg Prod.snd hr))
  abort_ext _ _ := Prod.ext (K.abort_ext _ _) (J.abort_ext _ _)
  reidx_iter _ _ := Prod.ext (K.reidx_iter _ _) (J.reidx_iter _ _)
  iter_fix _ := Prod.ext (K.iter_fix _) (J.iter_fix _)
  iter_bind _ _ := Prod.ext (K.iter_bind _ _) (J.iter_bind _ _)
  iter_codiag _ := Prod.ext (K.iter_codiag _) (J.iter_codiag _)
  iter_unif _ _ _ h := Prod.ext (K.iter_unif _ _ _ (congrArg Prod.fst h))
    (J.iter_unif _ _ _ (congrArg Prod.snd h))

/-- Contracts for an existing powerset interpretation. Ghosts never affect execution. -/
structure Spec (H : Type u) (S : SSA.Sig) where
  impl : SSA.Interp S (model H)
  contract (f : S.EOp) : impl.ty (S.esrc f) → Contract H (impl.ty (S.etrg f))

namespace Spec

variable {H : Type u} [SSA.SepAlg H] {S : SSA.Sig} (C : Spec H S)
    {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy}

@[reducible] noncomputable def interp : SSA.Interp S (joint (model H) (Req.indexed H)) where
  base := C.impl.base
  pop := C.impl.pop
  eop f := (C.impl.eop f, fun a => (C.contract f a).req)

abbrev Env (Γ : SSA.Ctx S) := C.interp.ctx Γ

abbrev Exit (L : S.LTy) := C.impl.lty L

@[reducible] def Arg : S.CTy → Type u
  | .lab M => C.Exit M
  | .reg => PUnit

/-- Refining a region gives one assertion. Refining a label type gives
one assertion for each tagged argument. -/
abbrev Refine (Γ : SSA.Ctx S) (P : S.CTy) := C.Env Γ → Post H (C.Arg P)

/-- Subtyping can only compare label types with the same erasure. -/
def Sub {M : S.LTy} (U V : C.Refine Γ (.lab M)) : Prop := V ≤ U

abbrev Result (L : S.LTy) := Beh H (C.Exit L) × Req H (C.Exit L)

def atArg : (P : S.CTy) → C.interp.LSem (C.Env Γ) (C.Exit L) P →
    C.Env Γ → C.Arg P → C.Result L
  | .reg, r, γ, _ => (r.1 γ, r.2 γ)
  | .lab _, t, γ, x => (t.1 (γ, x), t.2 (γ, x))

noncomputable def eval (t : SSA.LTm S Γ L P) : C.Env Γ → C.Arg P → C.Result L :=
  C.atArg P (C.interp.interpL t)

noncomputable abbrev run (t : SSA.LTm S Γ L P) (γ : C.Env Γ) (x : C.Arg P) :=
  (C.eval t γ x).1

noncomputable abbrev need (t : SSA.LTm S Γ L P) (γ : C.Env Γ) (x : C.Arg P) :=
  (C.eval t γ x).2

def action (f : S.EOp) (a : C.impl.ty (S.esrc f)) (e : (C.contract f a).Ghost) : Action H :=
  ⟨_, C.impl.eop f a, (C.contract f a).pre e, (C.contract f a).post e⟩

def actions (ops : Set S.EOp) : Set (Action H) :=
  {k | ∃ f ∈ ops, ∃ a e, C.action f a e = k}

/-- Interpretation requirement I2. -/
def Valid : Prop := ∀ f a e, Triple ((C.contract f a).pre e) (C.impl.eop f a)
  ((C.contract f a).post e)

/-- Actual syntax-directed derivations, specialized at one immutable environment
and input. Pure tests select the reachable branch. A heap ghost realizes the
cover rule in the full predicate meta-logic. Setting `frames` to false removes
the structural frame rule, but retains the local frame of an instruction. -/
inductive Der (frames : Bool) :
    {Γ : SSA.Ctx S} → {L : S.LTy} → {P : S.CTy} → SSA.LTm S Γ L P →
    C.Env Γ → C.Arg P → Set H → Post H (C.Exit L) → Prop
  | stoup {Γ L γ Q x} : Der frames (Γ := Γ) (L := L) .stoup γ x (Q x) Q
  | fst {Γ L M N γ x U Q} {t : SSA.Lbl S Γ L (.prod M N)} :
      Der frames t γ (.inl x) U Q → Der frames (.fst t) γ x U Q
  | snd {Γ L M N γ x U Q} {t : SSA.Lbl S Γ L (.prod M N)} :
      Der frames t γ (.inr x) U Q → Der frames (.snd t) γ x U Q
  | left {Γ L M N γ x U Q} {t : SSA.Lbl S Γ L M} {s : SSA.Lbl S Γ L N} :
      Der frames t γ x U Q → Der frames (.pair t s) γ (.inl x) U Q
  | right {Γ L M N γ x U Q} {t : SSA.Lbl S Γ L M} {s : SSA.Lbl S Γ L N} :
      Der frames s γ x U Q → Der frames (.pair t s) γ (.inr x) U Q
  | lam {Γ L A γ x U Q} {r : SSA.Reg S (A :: Γ) L} :
      Der frames r (γ, x) .unit U Q → Der frames (.lam r) γ x U Q
  | fix {Γ L M N γ x Q} {s : SSA.Lbl S Γ L M} {t : SSA.Lbl S Γ (.prod M N) N}
      (K : Post H (C.Exit M)) (I : Post H (C.Exit N)) :
      (∀ a, Der frames s γ a (K a) Q) → (∀ a, Der frames t γ a (I a) (Sum.elim K I)) →
      Der frames (.fix s t) γ x (I x) Q
  | app {Γ L A γ U Q} {t : SSA.Lbl S Γ L (.arr A)} {v : SSA.Tm S .pure Γ A} :
      Der frames t γ (C.interp.interpP v γ) U Q → Der frames (.app t v) γ .unit U Q
  | let_ {Γ L A γ U Q} {v : SSA.Tm S .pure Γ A} {r : SSA.Reg S (A :: Γ) L} :
      Der frames r (γ, C.interp.interpP v γ) .unit U Q → Der frames (.let_ v r) γ .unit U Q
  | letpair {Γ L A B γ U Q} {v : SSA.Tm S .pure Γ (.prod A B)} {r : SSA.Reg S (B :: A :: Γ) L} :
      Der frames r ((γ, (C.interp.interpP v γ).1), (C.interp.interpP v γ).2) .unit U Q →
      Der frames (.letpair v r) γ .unit U Q
  | caseL {Γ L A B γ x U Q} {v : SSA.Tm S .pure Γ (.sum A B)}
      {t : SSA.Reg S (A :: Γ) L} {s : SSA.Reg S (B :: Γ) L} :
      C.interp.interpP v γ = Sum.inl x → Der frames t (γ, x) .unit U Q →
      Der frames (.case v t s) γ .unit U Q
  | caseR {Γ L A B γ x U Q} {v : SSA.Tm S .pure Γ (.sum A B)}
      {t : SSA.Reg S (A :: Γ) L} {s : SSA.Reg S (B :: Γ) L} :
      C.interp.interpP v γ = Sum.inr x → Der frames s (γ, x) .unit U Q →
      Der frames (.case v t s) γ .unit U Q
  | op {Γ L γ Q f} {v : SSA.Tm S .pure Γ (S.esrc f)} {r : SSA.Reg S (S.etrg f :: Γ) L}
      (e : (C.contract f (C.interp.interpP v γ)).Ghost) (F : Set H) :
      (∀ x, Der frames r (γ, x) .unit (SSA.SepAlg.star ((C.contract f _).post e x) F) Q) →
      Der frames (.op f v r) γ .unit (SSA.SepAlg.star ((C.contract f _).pre e) F) Q
  | slet {Γ L M P γ x U Q} {s : SSA.Lbl S Γ L M} {t : SSA.LTm S Γ M P}
      (K : Post H (C.Exit M)) :
      Der frames t γ x U K → (∀ a, Der frames s γ a (K a) Q) → Der frames (.slet s t) γ x U Q
  | frame {Γ L P γ x U Q} {t : SSA.LTm S Γ L P} (F : Set H) :
      frames = true → Der frames t γ x U Q →
      Der frames t γ x (SSA.SepAlg.star U F) (fun y => SSA.SepAlg.star (Q y) F)
  | conseq {Γ L P γ x U U' Q Q'} {t : SSA.LTm S Γ L P} :
      Der frames t γ x U Q → U' ⊆ U → Q ≤ Q' → Der frames t γ x U' Q'
  | cover {Γ L P γ x U Q} {t : SSA.LTm S Γ L P} :
      (∀ h ∈ U, Der frames t γ x {h} Q) → Der frames t γ x U Q

def Typed (t : SSA.LTm S Γ L P) (U : C.Refine Γ P) (Q : C.Refine Γ (.lab L)) : Prop :=
  ∀ γ x, C.Der true t γ x (U γ x) (Q γ)

def Correct (t : SSA.LTm S Γ L P) (U : C.Refine Γ P) (Q : C.Refine Γ (.lab L)) : Prop :=
  ∀ γ x, Triple (U γ x) (C.run t γ x) (Q γ)

def uses : {Γ : SSA.Ctx S} → {L : S.LTy} → {P : S.CTy} → SSA.LTm S Γ L P → Set S.EOp
  | _, _, _, .stoup | _, _, _, .top | _, _, _, .abort _ => ∅
  | _, _, _, .fst t | _, _, _, .snd t | _, _, _, .lam t | _, _, _, .app t _
  | _, _, _, .let_ _ t | _, _, _, .letpair _ t => uses t
  | _, _, _, .pair t s | _, _, _, .fix t s | _, _, _, .case _ t s
  | _, _, _, .slet t s => uses t ∪ uses s
  | _, _, _, .op f _ t => insert f (uses t)

end Spec
end Silmaril.SSA.AssertionPowerset
