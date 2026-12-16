module

public import Silmaril.SSA.Krishnaswami.Conc.MetaRen.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Eq.Thms
public import Silmaril.SSA.ContextsComparison.Calculus.Defs
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms
import Silmaril.Proofs.SSA.ContextsComparison.Calculus.Labels
import Silmaril.Proofs.SSA.ContextsComparison.Calculus.Branch
import Silmaril.Proofs.SSA.ContextsComparison.Calculus.Havoc
import Silmaril.Proofs.SSA.ContextsComparison.Calculus.Store

/-! # Derived label equations in Neel Krishnaswami’s pinned calculus

Concurrent equations §§4.9 and 4.11. The derivations use the original
rule constructors for either equation flag. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.ContextsComparison.Calculus

open Nom Ref SepAlg
open scoped ProdAlg

section General

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k m : S.LTy} {L : LTyR T.parts Γ l} {b : Bool}

local notation "D" => CDer Sg 𝓔 Ax

variable (cl : CLaw.SubstClosed 𝓔 Ax)

section Labels

variable {A B : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}

include cl

/-- Neither η typing has to be supplied. Weaken both effects before
using η and restore the annotation on the equation. -/
theorem extensional {t u : CTm T Γ l (.lab (.arr A))} {ψ δ : Fx}
    (ht : D (.lab .part L t (.arr A P ψ))) (hu : D (.lab .part L u (.arr A P δ)))
    (eq : D (.eqReg b L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) P)) :
    D (.eqLab b L t u (.arr A P φ)) :=
  Proofs.extensional cl ht hu eq

/-- The meet uses region disjunction at each arrow. Endpoint typings
at the meet can be obtained with CDer.meet. -/
theorem meet {M N : LTyR T.parts Γ k} {t u : CTm T Γ l (.lab k)}
    (ht : D (.lab .part L t (M.meet N))) (hu : D (.lab .part L u (M.meet N)))
    (e : D (.eqLab b L t u M)) (f : D (.eqLab b L t u N)) :
    D (.eqLab b L t u (M.meet N)) :=
  Proofs.meet cl ht hu e f

/-- Exchange the fresh argument and the existential witness. The terms
and stoup are weakenings, so neither can depend on the witness. -/
theorem exists_label {M : LTyR T.parts (B :: Γ) k} {t u : CTm T Γ l (.lab k)}
    (ht : D (.lab .part L t M.ex)) (hu : D (.lab .part L u M.ex))
    (e : D (.eqLab b L.wk t.wk u.wk M)) :
    D (.eqLab b L t u M.ex) :=
  Proofs.exists_label cl ht hu e

/-- With an empty entry domain every pair of labels is equated.
Their bodies need no typing premises. -/
theorem empty_labels {N : LTyR T.parts Γ m} (h : ∀ γ x, N.at γ x = ∅)
    (t u : CTm T Γ l (.lab m)) : D (.eqLab b L t u N) :=
  Proofs.empty_labels cl h t u

/-- Replace an unreachable block of arbitrary shape beside a typed
live label. This gives a derivation at either equation flag. -/
theorem dead_block {M : LTyR T.parts Γ k} {N : LTyR T.parts Γ m} {P : CAssn T Γ}
    {r : CTm T Γ (.prod k m) .reg} {t : CTm T Γ l (.lab k)} {ε : 𝓔.E Γ}
    (hr : D (.reg .part (.prod M N) r P ε)) (ht : D (.lab .part L t M))
    (h : ∀ γ x, N.at γ x = ∅) (u v : CTm T Γ l (.lab m)) :
    D (.eqReg b L (.slet (.pair t u) r) (.slet (.pair t v) r) P) :=
  Proofs.dead_block cl hr ht h u v

end Labels

section Branch

variable {A B : S.Ty} {P : CAssn T Γ} {ε : 𝓔.E Γ}

include cl

/-- A forced left branch needs only the live arm's ordinary case
typing. The other arm is arbitrary. -/
theorem branch {v : Tm S .pure Γ (.sum A B)} {u : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} (s : CTm T (B :: Γ) l .reg)
    (eq : ∀ γ, (P.sat γ).Nonempty → I.val v γ = .inl (I.val u γ))
    (live : D (.reg .part L.wk r (P.wk.and (Assn.inlTop v)) (𝓔.wk ε))) :
    D (.eqReg b L (.case v r s) (r.subst₁ u) P) :=
  Proofs.branch cl s eq live

end Branch

section Havoc

variable {A : S.Ty} {t u : CTm T Γ l (.lab (.arr A))} {P : CAssn T (A :: Γ)}
  {Q Q' : Assn I (A :: Γ)} {φ : Fx}

/-- The label transformer also works as a stoup substitution. -/
theorem hv_ssubst {k : S.LTy} (z : CTm T Γ k (.lab l)) :
    (hv Q t).ssubst z = hv Q (t.ssubst z) :=
  Proofs.hv_ssubst z

/-- Havoc distributes over a pure case split as an identity of trees.
Both branches weaken the footprint. -/
theorem havoc_case {B : S.Ty} (R : Assn I Γ) (v : Tm S .pure Γ (.sum A B))
    (r : CTm T (A :: Γ) l .reg) (s : CTm T (B :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.havoc R (.case v r s)).den γ =
      (CTm.case v (CTm.havoc R.wk r) (CTm.havoc R.wk s)).den γ :=
  Proofs.havoc_case R v r s γ

include cl

/-- A partial label stays partially typed. This statement makes no
read-only or progress claim about the added havoc. -/
theorem hv_typed (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.lab .part L t (.arr A ((liftA T Q).star P) φ))) :
    D (.lab .part L (hv Q t) (.arr A ((liftA T Q).star P) Fx.none)) :=
  Proofs.hv_typed cl hd h

/-- Equal continuations under a restored footprint remain equal
when the footprint is reset on entry. -/
theorem hv_cong (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (e : D (.eqLab b L t u (.arr A ((liftA T Q).star P) φ))) :
    D (.eqLab b L (hv Q t) (hv Q u) (.arr A ((liftA T Q).star P) φ)) :=
  Proofs.hv_cong cl hd e

/-- The label form of havoc idempotence in §4.9. -/
theorem hv_idem (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.lab .part L t (.arr A ((liftA T Q).star P) φ))) :
    D (.eqLab b L (hv Q (hv Q t)) (hv Q t) (.arr A ((liftA T Q).star P) φ)) :=
  Proofs.hv_idem cl hd h

/-- A stronger footprint also determines the split. The receiver
that ignores the larger family still ignores its restriction. -/
theorem ignores_weaken (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) (ent : Q'.Entails Q)
    (h : D (.lab .part L t (.arr A ((liftA T Q).star P) φ)))
    (e : D (.eqLab b L t (hv Q t) (.arr A ((liftA T Q).star P) φ))) :
    D (.eqLab b L t (hv Q' t) (.arr A ((liftA T Q').star P) φ)) :=
  Proofs.ignores_weaken cl hd ent h e

/-- Calling the transformed label havocs exactly the footprint
instantiated by the actual argument. -/
theorem hv_app (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.lab .part L t (.arr A ((liftA T Q).star P) φ))) (v : Tm S .pure Γ A) :
    D (.eqReg b L (.app (hv Q t) v) (CTm.havoc (Q.subst v) (.app t v))
      (((liftA T Q).star P).subst v)) :=
  Proofs.hv_app cl hd h v

/-- Applying a label that ignores a footprint absorbs its instantiated havoc. -/
theorem ignores_app (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.lab .part L t (.arr A ((liftA T Q).star P) φ)))
    (e : D (.eqLab b L t (hv Q t) (.arr A ((liftA T Q).star P) φ))) (v : Tm S .pure Γ A) :
    D (.eqReg b L (.app t v) (CTm.havoc (Q.subst v) (.app t v)) (((liftA T Q).star P).subst v)) :=
  Proofs.ignores_app cl hd h e v

end Havoc

end General

section Store

open SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {A : sig.Ty} {t : CTm (thr 𝔸) Γ k (.lab (.arr A))} {F : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
  {l : Tm sig .pure Γ (.base .loc)}

/-- Both regions are literally substituted at the stoup. There is
no assumption that the untransformed receiver ignores the cell. -/
theorem dead_up_to (w : Tm sig .pure Γ (.base .val)) (v : Tm sig .pure Γ A)
    (ht : D (.lab .part L t (.arr A ((liftA T (ptAny l).wk).star F) φ))) :
    let j : CTm T Γ (.arr A) .reg := .app .stoup v
    let η := hv (ptAny l).wk t
    D (.eqReg b L ((CTm.op SEOp.write (.pair l w) j.wk).ssubst η) (j.ssubst η)
      ((liftA T (ptAny l)).star (F.subst v))) :=
  Proofs.dead_up_to w v ht

end Store

end SSA.ContextsComparison.Calculus
