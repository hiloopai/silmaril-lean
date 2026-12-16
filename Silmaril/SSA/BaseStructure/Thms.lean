module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.Rules
import Silmaril.Proofs.SSA.BaseStructure.Then
import Silmaril.Proofs.SSA.BaseStructure.Model
import Silmaril.Proofs.SSA.BaseStructure.Frame
import Silmaril.Proofs.SSA.BaseStructure.Term
import Silmaril.Proofs.SSA.BaseStructure.NameSubst
import Silmaril.Proofs.SSA.BaseStructure.Value
import Silmaril.Proofs.SSA.BaseStructure.Scope
import Silmaril.Proofs.SSA.BaseStructure.Cut
import Silmaril.Proofs.SSA.BaseStructure.Weak
import Silmaril.Proofs.SSA.BaseStructure.Generation
import Silmaril.Proofs.SSA.BaseStructure.Inv
import Silmaril.Proofs.SSA.BaseStructure.RegBeta
import Silmaril.Proofs.SSA.BaseStructure.LabBeta
import Silmaril.Proofs.SSA.BaseStructure.Arrow
import Silmaril.Proofs.SSA.BaseStructure.Action

/-!
# Base structural metatheory

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/-! ## Restricting the rules of the base judgment -/

/-- Enlarge the set of available rules. -/
theorem mono {R R' : Rule → Prop} {j : Judg I 𝓔}
    (h : On Sg 𝓔 R j) (hR : ∀ c, R c → R' c) : On Sg 𝓔 R' j :=
  Proofs.mono h hR

/-- Forget the rule restriction. -/
theorem toDer {R : Rule → Prop} {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : Der Sg 𝓔 j :=
  Proofs.toDer h

/-- Lift any base derivation, including equations and axiom instances. -/
theorem toOn {j : Judg I 𝓔} (h : Der Sg 𝓔 j) : On Sg 𝓔 (fun _ => True) j :=
  Proofs.toOn h

/-- A step with derivable premises makes a derivation. -/
theorem stepOn {R : Rule → Prop} {c : Rule} {j : Judg I 𝓔} (hc : R c)
    (h : Step Sg 𝓔 (On Sg 𝓔 R) c j) : On Sg 𝓔 R j :=
  Proofs.stepOn hc h

/-! ## S13 for base derivations -/

/-- The first half of what (S13) says of a judgement. -/
theorem original {R : Rule → Prop} {j : Judg I 𝓔} (h : ThenOK Sg R j) :
    On Sg 𝓔 R j :=
  Proofs.original h

/-- (S13), in the form of the induction. -/
theorem thenOK {R : Rule → Prop} (f : ThenLaws 𝓔) (rep : R .thenLab → Represents 𝓔) {j : Judg I 𝓔}
    (h : On Sg 𝓔 R j) : ThenOK Sg (Rule.NoThen R) j :=
  Proofs.thenOK f rep h

/-- Eliminate both then rules throughout a base derivation. -/
theorem noThen {R : Rule → Prop} (f : ThenLaws 𝓔) (rep : R .thenLab → Represents 𝓔)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : On Sg 𝓔 (Rule.NoThen R) j :=
  Proofs.noThen f rep h

/-- S13 for the unrestricted base judgment. -/
theorem der_iff_noThen (f : ThenLaws 𝓔) (rep : Represents 𝓔) {j : Judg I 𝓔} :
    Der Sg 𝓔 j ↔ On Sg 𝓔 (fun c => c ≠ .thenReg ∧ c ≠ .thenLab) j :=
  Proofs.der_iff_noThen f rep

/-! ## The heap effect table -/

/-- The standard heap algebra represents all three-predicate meanings. -/
theorem heap_represents (N : Type) [DecidableEq N] [Infinite N] :
    Represents (HeapTypicality.effects N) :=
  Proofs.heap_represents N

/-- S13 applies to the standard heap effect table. -/
theorem heap_then (N : Type) [DecidableEq N] [Infinite N] :
    ThenLaws (HeapTypicality.effects N) :=
  Proofs.heap_then N

theorem heap_frame (N : Type) [DecidableEq N] [Infinite N] :
    FrameLaw (HeapTypicality.effects N) :=
  Proofs.heap_frame N

/-! ## S5 and simultaneous elimination -/

/-- (S5), in the form of the induction. -/
theorem frameOK {R : Rule → Prop} {j : Judg I 𝓔}
    (f : FrameLaw 𝓔)
    (h : On Sg 𝓔 R j) : FrameOK Sg (Rule.NoFrame R) j :=
  Proofs.frameOK f h

/-- S5 preserves every other rule restriction exactly. -/
theorem noFrame {R : Rule → Prop} {j : Judg I 𝓔} (f : FrameLaw 𝓔)
    (h : On Sg 𝓔 R j) : On Sg 𝓔 (Rule.NoFrame R) j :=
  Proofs.noFrame f h

/-- All four base frame rules can be removed at once. -/
theorem der_iff_noFrame (f : FrameLaw 𝓔) {j : Judg I 𝓔} :
    Der Sg 𝓔 j ↔ On Sg 𝓔 (Rule.NoFrame (fun _ => True)) j :=
  Proofs.der_iff_noFrame f

/-- Neither elimination reintroduces the other's excluded rules. -/
theorem der_iff_noThen_noFrame (f : ThenLaws 𝓔) (rep : Represents 𝓔) (g : FrameLaw 𝓔)
    {j : Judg I 𝓔} :
    Der Sg 𝓔 j ↔ On Sg 𝓔 (Rule.NoFrame (fun c => c ≠ .thenReg ∧ c ≠ .thenLab)) j :=
  Proofs.der_iff_noThen_noFrame f rep g

/-! ## Substitutions on base terms -/

/-- A renaming is a substitution. -/
theorem subst_ofRen {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} (t : RTm I Γ l P) (ρ : Ren Γ Δ) :
    t.subst (Subst.ofRen ρ) = t.ren ρ :=
  Proofs.subst_ofRen t ρ

/-- Substitutions compose. -/
theorem subst_subst {Γ Δ Θ : Ctx S} {l : S.LTy} {P : S.CTy} (t : RTm I Γ l P) (σ : Subst Γ Δ)
    (τ : Subst Δ Θ) : (t.subst σ).subst τ = t.subst (σ.comp τ) :=
  Proofs.subst_subst t σ τ

/-- Weakening as a substitution. -/
theorem wk_eq_subst {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : RTm I Γ l P) :
    t.wk (A := A) = t.subst (Subst.ofRen Ren.wk) :=
  Proofs.wk_eq_subst t

/-- `t.wk[σ↑] = t[σ].wk` -/
theorem subst_wk {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : RTm I Γ l P)
    (σ : Subst Γ Δ) : (t.wk (A := A)).subst σ.lift = (t.subst σ).wk :=
  Proofs.subst_wk t σ

/-- Substitution for the stoup commutes with a substitution of values. -/
theorem ssubst_subst {Γ Δ : Ctx S} {l₀ l : S.LTy} {P : S.CTy} (u : RTm I Γ l P)
    (θ : RTm I Γ l₀ (.lab l)) (σ : Subst Γ Δ) :
    (u.ssubst θ).subst σ = (u.subst σ).ssubst (θ.subst σ) :=
  Proofs.ssubst_subst u θ σ

/-- Substitution for the stoup commutes with weakening. -/
theorem ssubst_wk {Γ : Ctx S} {l₀ l : S.LTy} {P : S.CTy} {A : S.Ty} (u : RTm I Γ l P)
    (θ : RTm I Γ l₀ (.lab l)) : (u.ssubst θ).wk (A := A) = u.wk.ssubst θ.wk :=
  Proofs.ssubst_wk u θ

/-- Substitution commutes with a single substitution. -/
theorem subst_subst₁ {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (r : RTm I (A :: Γ) l P)
    (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (r.subst₁ v).subst σ = (r.subst σ.lift).subst₁ (v.subst σ) :=
  Proofs.subst_subst₁ r v σ

/-- Substitution commutes with a substitution for two variables. -/
theorem subst_subst₂ {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : RTm I (B :: A :: Γ) l P) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) (σ : Subst Γ Δ) :
    (r.subst₂ v w).subst σ = (r.subst σ.lift.lift).subst₂ (v.subst σ) (w.subst σ) :=
  Proofs.subst_subst₂ r v w σ

/-- Substitution commutes with `substTop`. -/
theorem subst_substTop {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A A' : S.Ty}
    (r : RTm I (A' :: Γ) l P) (h : Tm S .pure (A :: Γ) A') (σ : Subst Γ Δ) :
    (r.substTop h).subst σ.lift = (r.subst σ.lift).substTop (h.subst σ.lift) :=
  Proofs.subst_substTop r h σ

/-- Substitution commutes with the substitution of a pair of variables for a variable. -/
theorem subst_pair {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : RTm I (.prod A B :: Γ) l P) (σ : Subst Γ Δ) :
    (r.subst Subst.pair).subst σ.lift.lift = (r.subst σ.lift).subst Subst.pair :=
  Proofs.subst_pair r σ

theorem subst_ren_swap {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : RTm I (B :: A :: Γ) l P) (σ : Subst Γ Δ) :
    (r.ren Ren.swap).subst σ.lift.lift = (r.subst σ.lift.lift).ren Ren.swap :=
  Proofs.subst_ren_swap r σ

theorem subst_ren_wk_lift {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy} {A B : S.Ty}
    (r : RTm I (B :: Γ) l P) (σ : Subst Γ Δ) :
    (r.ren (Ren.wk (A := A)).lift).subst σ.lift.lift = (r.subst σ.lift).ren Ren.wk.lift :=
  Proofs.subst_ren_wk_lift r σ

theorem subst_havoc {Γ Δ : Ctx S} {l : S.LTy} (Q : Assn I Γ) (r : RTm I Γ l .reg)
    (σ : Subst Γ Δ) : (RTm.havoc Q r).subst σ = RTm.havoc (Q.substS σ) (r.subst σ) :=
  Proofs.subst_havoc Q r σ

/-- Composition on label assertions, including their bound parameter. -/
theorem subst_type_comp {Δ Θ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (σ : Subst Γ Δ)
    (τ : Subst Δ Θ) : (L.substS σ).substS τ = L.substS (σ.comp τ) :=
  Proofs.subst_type_comp L σ τ

theorem subst_set {Δ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (σ : Subst Γ Δ) (φ : Fx) :
    (L.set φ).substS σ = (L.substS σ).set φ :=
  Proofs.subst_set L σ φ

theorem subst_set_eq {Δ : Ctx S} {l : S.LTy} {L L' : LTyR I Γ l} {φ : Fx}
    (h : L.set φ = L'.set φ) (σ : Subst Γ Δ) : (L.substS σ).set φ = (L'.substS σ).set φ :=
  Proofs.subst_set_eq h σ

/-! ## Substitution and freshness -/

variable {R : Rule → Prop} {Δ : Ctx S} {A B C : S.Ty}

theorem admissible_lift {σ : Subst Γ Δ} (hg : Admissible I R σ) :
    Admissible I R (σ.lift (A := A)) :=
  Proofs.admissible_lift hg

theorem admissible_single (v : Tm S .pure Γ A) :
    Admissible I R ((Subst.id Γ).cons v) :=
  Proofs.admissible_single v

theorem subst_fresh₂ (σ : Subst Γ Δ) (hs : ∀ δ : I.env Δ, supp (𝔸 := 𝔸) (I.substEnv σ δ) = supp δ) :
    (Assn.fresh₂ : Assn I (B :: A :: Γ)).substS σ.lift.lift = Assn.fresh₂ :=
  Proofs.subst_fresh₂ σ hs

theorem subst_swap (P : Assn I (A :: B :: Γ)) (σ : Subst Γ Δ) :
    (P.ren Ren.swap).substS σ.lift.lift = (P.substS σ.lift.lift).ren Ren.swap :=
  Proofs.subst_swap P σ

theorem subst_skip (P : Assn I (A :: B :: Γ)) (σ : Subst Γ Δ) :
    (P.ren (Ren.wk (A := C)).lift.lift).substS σ.lift.lift.lift =
      (P.substS σ.lift.lift).ren Ren.wk.lift.lift :=
  Proofs.subst_skip P σ

theorem subst_thr {l : S.LTy} {r : RTm I Γ l .reg} (ht : r.Thr) (σ : Subst Γ Δ) :
    (r.subst σ).Thr :=
  Proofs.subst_thr ht σ

theorem subst_valEq {v v' : Tm S .pure Γ A} (h : I.ValEq v v') (σ : Subst Γ Δ) :
    I.ValEq (v.subst σ) (v'.subst σ) :=
  Proofs.subst_valEq h σ

theorem subst_room {P : Assn I Γ} {Q : Assn I (A :: Γ)} (h : P.Room Q) (σ : Subst Γ Δ) :
    (P.substS σ).Room (Q.substS σ.lift) :=
  Proofs.subst_room h σ

theorem subst_noChoice {Q : Assn I (A :: B :: Γ)} (h : NoChoice Q) (σ : Subst Γ Δ) :
    NoChoice (Q.substS σ.lift.lift) :=
  Proofs.subst_noChoice h σ

theorem map_pred (g : EffectSubst 𝓔) (π : Pred) (σ : Subst Γ Δ) (ε : 𝓔.E Γ) :
    𝓔.pred π (g.map σ ε) ↔ 𝓔.pred π ε :=
  Proofs.map_pred g π σ ε

/-! ## S2 and S3 on base derivations -/

/-- (S3), in the form of the induction. -/
theorem substOK (g : EffectSubst 𝓔) {R : Rule → Prop} (hq : R .conseq)
    (hq' : R .congNew → R .conseqEq)
    {j : Judg I 𝓔}
    (h : On Sg 𝓔 R j) : SubstOK g Sg R j :=
  Proofs.substOK g hq hq' h

/-- Simultaneous substitution with both sides of sub-effect reindexed. -/
theorem on_subst (g : EffectSubst 𝓔) {R : Rule → Prop} (hq : R .conseq)
    (hq' : R .congNew → R .conseqEq) {j : Judg I 𝓔} (h : On Sg 𝓔 R j)
    {Δ : Ctx S} (σ : Subst (ctx j) Δ) (hg : Admissible I R σ) :
    On Sg 𝓔 R (subst g j σ) :=
  Proofs.on_subst g hq hq' h σ hg

/-- Unrestricted derivations admit every support-preserving substitution. -/
theorem der_subst (g : EffectSubst 𝓔) {j : Judg I 𝓔} (h : Der Sg 𝓔 j) {Δ : Ctx S}
    (σ : Subst (ctx j) Δ) (hs : ∀ δ : I.env Δ, supp (𝔸 := 𝔸) (I.substEnv σ δ) = supp δ) :
    Der Sg 𝓔 (subst g j σ) :=
  Proofs.der_subst g h σ hs

/-- S3. Removing the last variable needs no freshness assumption and permits all 123 rules. -/
theorem der_single (g : EffectSubst 𝓔) {j : Judg I 𝓔} (h : Der Sg 𝓔 j)
    {A : S.Ty} (e : ctx j = A :: Γ) (v : Tm S .pure Γ A) :
    Der Sg 𝓔 (subst g j (e.symm ▸ (Subst.id Γ).cons v)) :=
  Proofs.der_single g h e v

/-- S2 for a derivation omitting `replace`. No support condition on the added variable. -/
theorem on_wk (g : EffectSubst 𝓔) {R : Rule → Prop} (hq : R .conseq)
    (hq' : R .congNew → R .conseqEq) (hn : ¬ R .replace)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) (A : S.Ty) :
    On Sg 𝓔 R (subst g j (Subst.ofRen (Ren.wk (A := A)))) :=
  Proofs.on_wk g hq hq' hn h A

/-! ## Sequencing on the active stoup -/

/-- The local restriction never adds a base typing. -/
theorem scoped_der {suffix : Prop} {j : Judg I 𝓔} (h : Scoped Sg 𝓔 suffix j) : Der Sg 𝓔 j :=
  Proofs.scoped_der h

/-- Global exclusion of `roInv` implies the local restriction. -/
theorem on_scoped {R : Rule → Prop} (hn : ¬ R .roInv) {j : Judg I 𝓔}
    (h : On Sg 𝓔 R j) : AtStoup Sg True j :=
  Proofs.on_scoped hn h

/-- S13 with the same local stoup restriction as S4. -/
theorem scopedThen (f : ThenLaws 𝓔) (rep : Represents 𝓔) {j : Judg I 𝓔}
    (h : Scoped Sg 𝓔 True j) : ScopedThen Sg j :=
  Proofs.scopedThen f rep h

/-! ## Substitution at the active stoup -/

/-- forget-↓, to a mode below. -/
theorem toMode_reg {μ μ' : Mode} {l : S.LTy} {L : LTyR I Γ l} {r : RTm I Γ l .reg}
    {P : Assn I Γ} {ε : 𝓔.E Γ} (h : Der Sg 𝓔 (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    Der Sg 𝓔 (.reg μ' L r P ε) :=
  Proofs.toMode_reg h hμ

/-- forget-↓, to a mode below, for a label term. -/
theorem toMode_lab {μ μ' : Mode} {l k : S.LTy} {L : LTyR I Γ l}
    {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k} (h : Der Sg 𝓔 (.lab μ L t M))
    (hμ : Mode.Below μ' μ) : Der Sg 𝓔 (.lab μ' L t M) :=
  Proofs.toMode_lab h hμ

/-- Weakening in the native syntax of the base rules. -/
theorem weaken (g : EffectSubst 𝓔) {R : Rule → Prop} (hq : R .conseq)
    (hq' : R .congNew → R .conseqEq) (hn : ¬ R .replace)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) (A : S.Ty) : On Sg 𝓔 R (wk A j) :=
  Proofs.weaken g hq hq' hn h A

theorem mode_insert {μ μ' : Mode} {l k : S.LTy} {L : LTyR I Γ l}
    {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : On Sg 𝓔 NoReplace (.lab μ L t M)) (hμ : Mode.Below μ' μ) :
    On Sg 𝓔 NoReplace (.lab μ' L t M) :=
  Proofs.mode_insert h hμ

theorem wk_insert (g : EffectSubst 𝓔) {μ : Mode} {l k : S.LTy} {L : LTyR I Γ l}
    {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k} {F : Assn I Γ}
    (ht : On Sg 𝓔 NoReplace (.lab μ L t (M.star F))) (A : S.Ty) :
    On Sg 𝓔 NoReplace (.lab μ (L.wk (A := A)) t.wk (M.wk.star F.wk)) :=
  Proofs.wk_insert g ht A

theorem wk_inhale_seq (g : EffectSubst 𝓔) {A : S.Ty} (ε : 𝓔.E Γ) :
    𝓔.wk (A := A) (𝓔.seq 𝓔.inhale ε) = 𝓔.seq 𝓔.inhale (𝓔.wk ε) :=
  Proofs.wk_inhale_seq g ε

/-- S4 for both modes, with an arbitrary separating frame at the cut. -/
theorem stoupOK (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) {j : Judg I 𝓔}
    (h : Scoped Sg 𝓔 False j) : StoupOK Sg j :=
  Proofs.stoupOK g f h

variable {μ μ' : Mode} {l₀ l k : S.LTy} {L : LTyR I Γ l₀} {M : LTyR I Γ l}
  {t : RTm I Γ l₀ (.lab l)}

/-- S4 at the active stoup. The region keeps its effect, including the exits. -/
theorem ssubst_reg (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) (a : ThenLaws 𝓔) (rep : Represents 𝓔)
    {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (hr : Scoped Sg 𝓔 True (.reg μ M r P ε)) (hm : Mode.Below μ' μ)
    (ht : On Sg 𝓔 NoReplace (.lab μ' L t M)) : Der Sg 𝓔 (.reg μ' L (r.ssubst t) P ε) :=
  Proofs.ssubst_reg g f a rep hr hm ht

/-- S4 at a label, with the output type unchanged. -/
theorem ssubst_lab (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) (a : ThenLaws 𝓔) (rep : Represents 𝓔)
    {s : RTm I Γ l (.lab k)} {K : LTyR I Γ k}
    (hs : Scoped Sg 𝓔 True (.lab μ M s K)) (hm : Mode.Below μ' μ)
    (ht : On Sg 𝓔 NoReplace (.lab μ' L t M)) : Der Sg 𝓔 (.lab μ' L (s.ssubst t) K) :=
  Proofs.ssubst_lab g f a rep hs hm ht

/-- **(S4) Substitution for the stoup, for equations**, in a region.  From `t = t' : M` and
`r = r' : P`, with the typings of the four terms: `r[t/k'] = r'[t'/k'] : P`.  The typings are
hypotheses: a derivation of an equation does not give them, since an equation does not depend on
the effects of its label types (the rule `eff`). -/
theorem ssubst_eqReg (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) (a : ThenLaws 𝓔) (rep : Represents 𝓔)
    {t' : RTm I Γ l₀ (.lab l)} {r r' : RTm I Γ l .reg}
    {P : Assn I Γ} {ε ε' : 𝓔.E Γ} (ht : On Sg 𝓔 NoReplace (.lab .part L t M))
    (ht' : On Sg 𝓔 NoReplace (.lab .part L t' M)) (hr : Scoped Sg 𝓔 True (.reg .part M r P ε))
    (hr' : Scoped Sg 𝓔 True (.reg .part M r' P ε')) (et : Der Sg 𝓔 (.eqLab L t t' M))
    (er : Der Sg 𝓔 (.eqReg M r r' P)) :
    Der Sg 𝓔 (.eqReg L (r.ssubst t) (r'.ssubst t') P) :=
  Proofs.ssubst_eqReg g f a rep ht ht' hr hr' et er

/-- **(S4) Substitution for the stoup, for equations**, in a label term.  From `t = t' : M` and
`s = s' : K`, with the typings of the four terms: `s[t/k'] = s'[t'/k'] : K`. -/
theorem ssubst_eqLab (g : EffectSubst 𝓔) (f : FrameLaw 𝓔) (a : ThenLaws 𝓔) (rep : Represents 𝓔)
    {t' : RTm I Γ l₀ (.lab l)} {s s' : RTm I Γ l (.lab k)}
    {K : LTyR I Γ k} (ht : On Sg 𝓔 NoReplace (.lab .part L t M))
    (ht' : On Sg 𝓔 NoReplace (.lab .part L t' M)) (hs : Scoped Sg 𝓔 True (.lab .part M s K))
    (hs' : Scoped Sg 𝓔 True (.lab .part M s' K)) (et : Der Sg 𝓔 (.eqLab L t t' M))
    (es : Der Sg 𝓔 (.eqLab M s s' K)) :
    Der Sg 𝓔 (.eqLab L (s.ssubst t) (s'.ssubst t') K) :=
  Proofs.ssubst_eqLab g f a rep ht ht' hs hs' et es

/-! ## Scope of weakening -/

/-- Omitting the two equality-based effect changes suffices in a typing. -/
theorem typing_noReplace {R : Rule → Prop} (hr : ¬ R .eqEffectReg) (hl : ¬ R .eqEffectLab)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : IsTyping j → On Sg 𝓔 NoReplace j :=
  Proofs.typing_noReplace hr hl h

/-- Weakening by a sort carrying no names allows even `replace`. -/
theorem weaken_nameFree (g : EffectSubst 𝓔) {j : Judg I 𝓔} (h : Der Sg 𝓔 j)
    (A : S.Ty) (hA : ∀ a : I.ty A, supp (𝔸 := 𝔸) a = ∅) : Der Sg 𝓔 (wk A j) :=
  Proofs.weaken_nameFree g h A hA

/-- An old exit's freshness need not imply freshness for an extended environment.
Use the same supported value as the new variable and the promised witness. -/
theorem fresh₂_not_preserved {A B : S.Ty} (γ : I.env Γ) (a : I.ty A) (y : I.ty B) (w : W)
    (hy : (supp (𝔸 := 𝔸) y).Nonempty) (hf : Disjoint (supp (𝔸 := 𝔸) y) (supp γ)) :
    ¬ ((Assn.fresh₂ : Assn I (B :: A :: Γ)).substS
      (Subst.ofRen (Ren.wk (A := B))).lift.lift).Entails Assn.fresh₂ :=
  Proofs.fresh₂_not_preserved γ a y w hy hf

/-! ## Generation by a finite tree of structural rules -/

theorem heap_order (N : Type) [DecidableEq N] [Infinite N] :
    OrderLaws (HeapTypicality.effects N) :=
  Proofs.heap_order N

theorem step_mono {X Y : Judg I 𝓔 → Prop} (hX : ∀ j, X j → Y j) {c : Rule} {j : Judg I 𝓔}
    (h : Step Sg 𝓔 X c j) : Step Sg 𝓔 Y c j :=
  Proofs.step_mono hX h

theorem induction_step {R : Rule → Prop} {motive : Judg I 𝓔 → Prop}
    (hstep : ∀ c j, R c → Step Sg 𝓔 (fun j => On Sg 𝓔 R j ∧ motive j) c j → motive j)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : motive j :=
  Proofs.induction_step hstep h

theorem le_wk (g : EffectSubst 𝓔) {A : S.Ty} {P : Assn I Γ} {ε ε' : 𝓔.E Γ}
    (h : 𝓔.le P ε ε') : 𝓔.le (P.wk (A := A)) (𝓔.wk ε) (𝓔.wk ε') :=
  Proofs.le_wk g h

/-- forget-↓, to a mode below, for the derivations with a set of rules. -/
theorem onMode_reg {R : Rule → Prop} (hf : R .forgetReg) {μ μ' : Mode} {l : S.LTy}
    {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : On Sg 𝓔 R (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    On Sg 𝓔 R (.reg μ' L r P ε) :=
  Proofs.onMode_reg hf h hμ

theorem onMode_lab {R : Rule → Prop} (hf : R .forgetLab) {μ μ' : Mode} {l k : S.LTy}
    {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : On Sg 𝓔 R (.lab μ L t M)) (hμ : Mode.Below μ' μ) : On Sg 𝓔 R (.lab μ' L t M) :=
  Proofs.onMode_lab hf h hμ

/-- The block after a rule, for a region: forget-↓, the narrowing of the stoup, `conseq` and
`sub-effect`. -/
theorem block_reg {R : Rule → Prop} (hS : ∀ c, c.isGen = true → R c) {μ μ₀ : Mode}
    {l : S.LTy} {L L₀ : LTyR I Γ l} {r : RTm I Γ l .reg} {P P₀ : Assn I Γ} {ε ε₀ : 𝓔.E Γ}
    (h : On Sg 𝓔 R (.reg μ₀ L₀ r P₀ ε₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hP : P.Entails P₀) (hle : 𝓔.le P ε₀ ε) : On Sg 𝓔 R (.reg μ L r P ε) :=
  Proofs.block_reg hS h hμ hL hP hle

/-- The block after a rule, for a label term: forget-↓, the narrowing of the stoup and `sub`. -/
theorem block_lab {R : Rule → Prop} (hS : ∀ c, c.isGen = true → R c) {μ μ₀ : Mode}
    {l k : S.LTy} {L L₀ : LTyR I Γ l} {t : RTm I Γ l (.lab k)} {M M₀ : LTyR I Γ k}
    (h : On Sg 𝓔 R (.lab μ₀ L₀ t M₀)) (hμ : Mode.Below μ μ₀) (hL : SubD L L₀)
    (hM : SubD M₀ M) : On Sg 𝓔 R (.lab μ L t M) :=
  Proofs.block_lab hS h hμ hL hM

/-- `⊥`, then `sub-effect` and `conseq`: a region has every type that entails `⊥`. -/
theorem of_bot (o : OrderLaws 𝓔) {R : Rule → Prop} (hS : ∀ c, c.isGen = true → R c) {μ : Mode}
    {l : S.LTy} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (hP : P.Entails .bot) : On Sg 𝓔 R (.reg μ L r P ε) :=
  Proofs.of_bot o hS hP

variable {R : Rule → Prop} {X : Judg I 𝓔 → Prop} {l k : S.LTy}

/-- `conseq` and `sub-effect` after the block.  The inequation is at the stronger assertion; it
goes to the leaves. -/
theorem reg_subEffect (g : EffectSubst 𝓔) (o : OrderLaws 𝓔) {μ : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg R X μ L r P ε) :
    ∀ {P' : Assn I Γ} {ε' : 𝓔.E Γ}, P'.Entails P → 𝓔.le P' ε ε' → GenReg Sg R X μ L r P' ε' :=
  Proofs.reg_subEffect g o h

/-- `conseq` after the block. -/
theorem reg_conseq (g : EffectSubst 𝓔) (o : OrderLaws 𝓔) {μ : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P P' : Assn I Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg R X μ L r P ε) (hP : P'.Entails P) : GenReg Sg R X μ L r P' ε :=
  Proofs.reg_conseq g o h hP

/-- The narrowing of the stoup after the block. -/
theorem reg_narrow {μ : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg R X μ L r P ε) :
    ∀ {L' : LTyR I Γ l}, SubD L' L → GenReg Sg R X μ L' r P ε :=
  Proofs.reg_narrow h

/-- forget-↓ after the block. -/
theorem reg_toMode {μ : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg R X μ L r P ε) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenReg Sg R X μ' L r P ε :=
  Proofs.reg_toMode h

/-- More rules and more premises. -/
theorem reg_mono {R' : Rule → Prop} {Y : Judg I 𝓔 → Prop} (hR : ∀ c, R c → R' c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR I Γ l} {r : RTm I Γ l .reg} {P : Assn I Γ}
    {ε : 𝓔.E Γ} (h : GenReg Sg R X μ L r P ε) : GenReg Sg R' Y μ L r P ε :=
  Proofs.reg_mono hR hX h

/-- The converse of generation: the block is derivable. -/
theorem reg_toOn (o : OrderLaws 𝓔) (hS : ∀ c, c.isGen = true → R c) {μ : Mode} {L : LTyR I Γ l}
    {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : GenReg Sg R (On Sg 𝓔 R) μ L r P ε) : On Sg 𝓔 R (.reg μ L r P ε) :=
  Proofs.reg_toOn o hS h

/-- `sub` after the block. -/
theorem lab_sub {μ : Mode} {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)} {M M' : LTyR I Γ k}
    (h : GenLab Sg R X μ L t M) (hM : SubD M M') : GenLab Sg R X μ L t M' :=
  Proofs.lab_sub h hM

/-- The narrowing of the stoup after the block. -/
theorem lab_narrow {μ : Mode} {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : GenLab Sg R X μ L t M) :
    ∀ {L' : LTyR I Γ l}, SubD L' L → GenLab Sg R X μ L' t M :=
  Proofs.lab_narrow h

/-- forget-↓ after the block. -/
theorem lab_toMode {μ : Mode} {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : GenLab Sg R X μ L t M) :
    ∀ {μ' : Mode}, Mode.Below μ' μ → GenLab Sg R X μ' L t M :=
  Proofs.lab_toMode h

/-- More rules and more premises. -/
theorem lab_mono {R' : Rule → Prop} {Y : Judg I 𝓔 → Prop} (hR : ∀ c, R c → R' c)
    (hX : ∀ j, X j → Y j) {μ : Mode} {L : LTyR I Γ l} {t : RTm I Γ l (.lab k)}
    {M : LTyR I Γ k} (h : GenLab Sg R X μ L t M) : GenLab Sg R' Y μ L t M :=
  Proofs.lab_mono hR hX h

/-- The converse of generation: the block is derivable. -/
theorem lab_toOn (hS : ∀ c, c.isGen = true → R c) {μ : Mode} {L : LTyR I Γ l}
    {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k}
    (h : GenLab Sg R (On Sg 𝓔 R) μ L t M) : On Sg 𝓔 R (.lab μ L t M) :=
  Proofs.lab_toOn hS h

theorem gen_mono {R' : Rule → Prop} {Y : Judg I 𝓔 → Prop} (hR : ∀ c, R c → R' c)
    (hX : ∀ j, X j → Y j) {j : Judg I 𝓔} (h : Gen Sg R X j) : Gen Sg R' Y j :=
  Proofs.gen_mono hR hX h

theorem gen_toOn (o : OrderLaws 𝓔) (hS : ∀ c, c.isGen = true → R c) {j : Judg I 𝓔}
    (h : Gen Sg R (On Sg 𝓔 R) j) : On Sg 𝓔 R j :=
  Proofs.gen_toOn o hS h

/-- Generation, for a set of rules without `frame`, `then`, `ro-inv` and `eq-effect`: by induction
on the derivation.  The rule of a former is a leaf; a structural rule is added to the block. -/
theorem gen_reduced (g : EffectSubst 𝓔) (o : OrderLaws 𝓔)
    (hR : ∀ c, R c → c ≠ .frameReg ∧ c ≠ .frameLab ∧ c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv ∧
      c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab)
    {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : Gen Sg R (On Sg 𝓔 R) j :=
  Proofs.gen_reduced g o hR h

/-- **(S6) Generation.**  With a set of rules that has the structural rules of the block and
neither `ro-inv` nor `eq-effect`, a derivable typing is the conclusion of the block of structural
rules after instances of the rule of its former, whose premises are derivable.  By (S5) and (S13)
the rules `frame` and `then` are first taken out of the derivation; a typing without `eq-effect`
has no equation in its derivation, so nothing is asked of the laws. -/
theorem generation (g : EffectSubst 𝓔) (o : OrderLaws 𝓔) (f : FrameLaw 𝓔)
    (a : ThenLaws 𝓔) (rep : R .thenLab → Represents 𝓔)
    (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg)
    (hE' : ¬ R .eqEffectLab) {j : Judg I 𝓔} (h : On Sg 𝓔 R j) :
    Gen Sg R (On Sg 𝓔 R) j :=
  Proofs.generation g o f a rep hS hI hE hE' h

/-- Base §1.7 for the largest permitted set of rules, in both directions. -/
theorem regular_iff_gen (g : EffectSubst 𝓔) (o : OrderLaws 𝓔) (f : FrameLaw 𝓔)
    (a : ThenLaws 𝓔) (rep : Represents 𝓔) {j : Judg I 𝓔} :
    On Sg 𝓔 Regular j ↔ Gen Sg Regular (On Sg 𝓔 Regular) j :=
  Proofs.regular_iff_gen g o f a rep

/-! ## Base syntax rule inversion -/

variable {X : Judg I 𝓔 → Prop} {c : Rule} {μ : Mode} {l : S.LTy} {L : LTyR I Γ l}

theorem stoup_inv (hc : c.isStr = false) {M : LTyR I Γ l}
    (h : Step Sg 𝓔 X c (.lab μ L .stoup M)) : M = L :=
  Proofs.stoup_inv hc h

theorem fst_inv (hc : c.isStr = false) {k k' : S.LTy} {t : RTm I Γ l (.lab (.prod k k'))}
    {M : LTyR I Γ k} (h : Step Sg 𝓔 X c (.lab μ L (.fst t) M)) :
    ∃ M₂ : LTyR I Γ k', X (.lab μ L t (.prod M M₂)) :=
  Proofs.fst_inv hc h

theorem snd_inv (hc : c.isStr = false) {k k' : S.LTy} {t : RTm I Γ l (.lab (.prod k k'))}
    {M : LTyR I Γ k'} (h : Step Sg 𝓔 X c (.lab μ L (.snd t) M)) :
    ∃ M₁ : LTyR I Γ k, X (.lab μ L t (.prod M₁ M)) :=
  Proofs.snd_inv hc h

theorem pair_inv (hc : c.isStr = false) {k k' : S.LTy} {t : RTm I Γ l (.lab k)}
    {s : RTm I Γ l (.lab k')} {M : LTyR I Γ (.prod k k')}
    (h : Step Sg 𝓔 X c (.lab μ L (.pair t s) M)) :
    ∃ M₁ M₂, M = .prod M₁ M₂ ∧ X (.lab μ L t M₁) ∧ X (.lab μ L s M₂) :=
  Proofs.pair_inv hc h

/-- `⇒-intro` -/
theorem lam_inv (hc : c.isStr = false) {A : S.Ty} {r : RTm I (A :: Γ) l .reg}
    {M : LTyR I Γ (.arr A)} (h : Step Sg 𝓔 X c (.lab μ L (.lam r) M)) :
    ∃ (P : Assn I (A :: Γ)) (ε : 𝓔.E (A :: Γ)),
      M = .arr A P (𝓔.fx ε) ∧ X (.reg μ L.wk r P ε) :=
  Proofs.lam_inv hc h

/-- `fix`: the rule of the partial mode, or that of the total mode. -/
theorem fix_inv (hc : c.isStr = false) {k k' : S.LTy} {s : RTm I Γ l (.lab k)}
    {t : RTm I Γ (.prod k k') (.lab k')} {M : LTyR I Γ k'}
    (h : Step Sg 𝓔 X c (.lab μ L (.fix s t) M)) :
    (μ = .part ∧ ∃ K : LTyR I Γ k, X (.lab .part L s K) ∧ X (.lab .part (.prod K M) t M)) ∨
    (μ = .tot ∧ ∃ (O : S.Ty) (K : LTyR I Γ k) (M₀ : LTyR I (O :: Γ) k')
        (ρ : I.ty O → I.ty O → Prop)
        (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)),
      WellFounded ρ ∧ M = M₀.ex ∧ X (.lab .tot L s K) ∧
        X (.lab .tot (.prod K.wk (M₀.lower ρ hρ)) t.wk M₀)) :=
  Proofs.fix_inv hc h

/-- `stoup-let`, for a label term. -/
theorem sletLab_inv (hc : c.isStr = false) {k k' : S.LTy} {t : RTm I Γ l (.lab k)}
    {s : RTm I Γ k (.lab k')} {K : LTyR I Γ k'}
    (h : Step Sg 𝓔 X c (.lab μ L (.slet t s) K)) :
    ∃ M : LTyR I Γ k, X (.lab μ L t M) ∧ X (.lab μ M s K) :=
  Proofs.sletLab_inv hc h

/-- `jump` -/
theorem app_inv (hc : c.isStr = false) {A : S.Ty} {t : RTm I Γ l (.lab (.arr A))}
    {v : Tm S .pure Γ A} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : Step Sg 𝓔 X c (.reg μ L (.app t v) P ε)) :
    ∃ (P' : Assn I (A :: Γ)) (φ : Fx),
      P = P'.subst v ∧ φ.le (𝓔.fx ε) ∧ X (.lab μ L t (.arr A P' φ)) :=
  Proofs.app_inv hc h

theorem let_inv (hc : c.isStr = false) {A : S.Ty} {v : Tm S .pure Γ A}
    {r : RTm I (A :: Γ) l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : Step Sg 𝓔 X c (.reg μ L (.let_ v r) P ε)) :
    X (.reg μ L.wk r (P.wk.and (Assn.eqTop v)) (𝓔.wk ε)) :=
  Proofs.let_inv hc h

theorem letpair_inv (hc : c.isStr = false) {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : RTm I (B :: A :: Γ) l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : Step Sg 𝓔 X c (.reg μ L (.letpair v r) P ε)) :
    X (.reg μ L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) (𝓔.wk (𝓔.wk ε))) :=
  Proofs.letpair_inv hc h

theorem case_inv (hc : c.isStr = false) {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : RTm I (A :: Γ) l .reg} {r₂ : RTm I (B :: Γ) l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : Step Sg 𝓔 X c (.reg μ L (.case v r₁ r₂) P ε)) :
    ∃ ε₁ ε₂ : 𝓔.E Γ, ε = 𝓔.join ε₁ ε₂ ∧
      X (.reg μ L.wk r₁ (P.wk.and (Assn.inlTop v)) (𝓔.wk ε₁)) ∧
      X (.reg μ L.wk r₂ (P.wk.and (Assn.inrTop v)) (𝓔.wk ε₂)) :=
  Proofs.case_inv hc h

theorem abort_inv (hc : c.isStr = false) {v : Tm S .pure Γ .zero} {P : Assn I Γ}
    {ε : 𝓔.E Γ} (h : Step Sg 𝓔 X c (.reg μ L (.abort v) P ε)) : ε = 𝓔.one :=
  Proofs.abort_inv hc h

/-- `stoup-let`, for a region. -/
theorem sletReg_inv (hc : c.isStr = false) {k : S.LTy} {t : RTm I Γ l (.lab k)}
    {r : RTm I Γ k .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : Step Sg 𝓔 X c (.reg μ L (.slet t r) P ε)) :
    ∃ M : LTyR I Γ k, X (.lab μ L t M) ∧ X (.reg μ M r P ε) :=
  Proofs.sletReg_inv hc h

/-- `op`: the precondition is `Pre_f[v, e] ∗ F`, and the rest has the type `Post_f[v, e, x] ∗ F`;
for an action that returns fresh names the rest may also have `x # Γ`. -/
theorem op_inv (hc : c.isStr = false) {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {r : RTm I (S.etrg f :: Γ) l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : Step Sg 𝓔 X c (.reg μ L (.op f v r) P ε)) :
    ∃ (e : Tm S .pure Γ (Sg.sp f).G) (F : Assn I Γ) (ε₀ : 𝓔.E Γ),
      P = ((Sg.sp f).preAt v e).star F ∧ ε = 𝓔.seq (𝓔.act f v) ε₀ ∧
      (X (.reg μ L.wk r (((Sg.sp f).postAt v e).star F.wk) (𝓔.wk ε₀)) ∨
        (Sg.fresh f ∧ X (.reg μ L.wk r
          ((((Sg.sp f).postAt v e).star F.wk).and Assn.fresh) (𝓔.wk ε₀)))) :=
  Proofs.op_inv hc h

/-! ## Region β contractions -/

/-- All the structural hypotheses are simultaneously realized on heap effects. -/
theorem heap_structural (N : Type) [DecidableEq N] [Infinite N] :
    Nonempty (Structural (HeapTypicality.effects N)) :=
  Proofs.heap_structural N

theorem heap_arrowBounds (N : Type) [DecidableEq N] [Infinite N] :
    ArrowBounds (HeapTypicality.effects N) :=
  Proofs.heap_arrowBounds N

theorem regular_gen (s : Structural 𝓔) {j : Judg I 𝓔} (h : On Sg 𝓔 Regular j) :
    Gen Sg Regular (On Sg 𝓔 Regular) j :=
  Proofs.regular_gen s h

theorem regular_insert {j : Judg I 𝓔} (h : On Sg 𝓔 Regular j) (ht : IsTyping j) :
    On Sg 𝓔 NoReplace j :=
  Proofs.regular_insert h ht

theorem regular_scoped {j : Judg I 𝓔} (h : On Sg 𝓔 Regular j) :
    AtStoup Sg True j :=
  Proofs.regular_scoped h

theorem map_cons (g : EffectSubst 𝓔) {Δ : Ctx S} {A : S.Ty}
    (σ : Subst Γ Δ) (v : Tm S .pure Δ A) (ε : 𝓔.E Γ) :
    g.map (σ.cons v) (𝓔.wk ε) = g.map σ ε :=
  Proofs.map_cons g σ v ε

theorem subst₁_wk {l : S.LTy} {A B : S.Ty} (r : RTm I (A :: Γ) l .reg)
    (v : Tm S .pure Γ A) :
    (r.ren (Ren.wk (A := B)).lift).subst₁ (v.ren Ren.wk) = (r.subst₁ v).wk :=
  Proofs.subst₁_wk r v

theorem subst₂_wk {l : S.LTy} {A B C : S.Ty} (r : RTm I (B :: A :: Γ) l .reg)
    (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    (r.ren (Ren.wk (A := C)).lift.lift).subst₂ (v.ren Ren.wk) (w.ren Ren.wk) = (r.subst₂ v w).wk :=
  Proofs.subst₂_wk r v w

variable {μ : Mode} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {ε : 𝓔.E Γ}

theorem regBeta_wk {r t : RTm I Γ l .reg} (h : RegBeta r t) (A : S.Ty) :
    RegBeta (r.wk (A := A)) t.wk :=
  Proofs.regBeta_wk h A

theorem beta_one (g : EffectSubst 𝓔) {A : S.Ty} {r : RTm I (A :: Γ) l .reg}
    {Q : Assn I (A :: Γ)} (v : Tm S .pure Γ A) (hp : P.Entails (Q.subst v))
    (h : Der Sg 𝓔 (.reg μ L.wk r (P.wk.and Q) (𝓔.wk ε))) :
    Der Sg 𝓔 (.reg μ L (r.subst₁ v) P ε) :=
  Proofs.beta_one g v hp h

theorem beta_two (g : EffectSubst 𝓔) {A B : S.Ty} {r : RTm I (B :: A :: Γ) l .reg}
    (v : Tm S .pure Γ A) (w : Tm S .pure Γ B)
    (h : Der Sg 𝓔 (.reg μ L.wk.wk r (P.wk.wk.and (Assn.pairTop (.pair v w))) (𝓔.wk (𝓔.wk ε)))) :
    Der Sg 𝓔 (.reg μ L (r.subst₂ v w) P ε) :=
  Proofs.beta_two g v w h

theorem regBeta_step (s : Structural 𝓔) {r t : RTm I Γ l .reg} (b : RegBeta r t)
    {c : Rule} (hc : c.isStr = false) (h : Step Sg 𝓔 (On Sg 𝓔 Regular) c (.reg μ L r P ε)) :
    Der Sg 𝓔 (.reg μ L t P ε) :=
  Proofs.regBeta_step s b hc h

/-- S7 for let, product, both injections and region stoup-let, with the original effect. -/
theorem reg_beta (s : Structural 𝓔) {r t : RTm I Γ l .reg} (b : RegBeta r t)
    (h : On Sg 𝓔 Regular (.reg μ L r P ε)) : Der Sg 𝓔 (.reg μ L t P ε) :=
  Proofs.reg_beta s b h

/-- The second typing premise in the corresponding equations is redundant. -/
theorem reg_beta_eq (s : Structural 𝓔) {r t : RTm I Γ l .reg} (b : RegBeta r t)
    (h : On Sg 𝓔 Regular (.reg .part L r P ε)) : Der Sg 𝓔 (.eqReg L r t P) :=
  Proofs.reg_beta_eq s b h

/-! ## Label β contractions -/

variable {μ : Mode} {l k : S.LTy} {L : LTyR I Γ l} {M : LTyR I Γ k}

theorem regular_rules (c : Rule) (h : c.isGen = true) : Regular c :=
  Proofs.regular_rules c h

/-- Invert pair introduction through all permitted structural rules. -/
theorem pair_typing (s : Structural 𝓔) {k' : S.LTy} {t : RTm I Γ l (.lab k)}
    {u : RTm I Γ l (.lab k')} {M' : LTyR I Γ k'}
    (h : On Sg 𝓔 Regular (.lab μ L (.pair t u) (.prod M M'))) :
    On Sg 𝓔 Regular (.lab μ L t M) ∧ On Sg 𝓔 Regular (.lab μ L u M') :=
  Proofs.pair_typing s h

theorem labBeta_wk {t u : RTm I Γ l (.lab k)} (h : LabBeta t u) (A : S.Ty) :
    LabBeta (t.wk (A := A)) u.wk :=
  Proofs.labBeta_wk h A

theorem labBeta_step (s : Structural 𝓔) {t u : RTm I Γ l (.lab k)} (b : LabBeta t u)
    {c : Rule} (hc : c.isStr = false) {μ₀ : Mode} (hm : Mode.Below μ μ₀)
    (h : Step Sg 𝓔 (On Sg 𝓔 Regular) c (.lab μ₀ L t M)) : Der Sg 𝓔 (.lab μ L u M) :=
  Proofs.labBeta_step s b hc hm h

/-- Label β preserves the type through intersections, existential closure and subtyping. -/
theorem lab_beta (s : Structural 𝓔) {t u : RTm I Γ l (.lab k)} (b : LabBeta t u)
    (h : On Sg 𝓔 Regular (.lab μ L t M)) : Der Sg 𝓔 (.lab μ L u M) :=
  Proofs.lab_beta s b h

/-- Each corresponding base equation needs only the typing of its left side. -/
theorem lab_beta_eq (s : Structural 𝓔) {t u : RTm I Γ l (.lab k)} (b : LabBeta t u)
    (h : On Sg 𝓔 Regular (.lab .part L t M)) : Der Sg 𝓔 (.eqLab L t u M) :=
  Proofs.lab_beta_eq s b h

/-- In the pinned judgment one unfolding preserves totality without transitivity
of the variant order. This strengthens §1.8 for the restricted derivations. -/
theorem fix_beta_total (s : Structural 𝓔) {k' : S.LTy}
    {t : RTm I Γ l (.lab k')} {u : RTm I Γ (.prod k' k) (.lab k)}
    (h : On Sg 𝓔 Regular (.lab .tot L (.fix t u) M)) :
    Der Sg 𝓔 (.lab .tot L (u.ssubst (.pair t (.fix t u))) M) :=
  Proofs.fix_beta_total s h

/-! ## Function β and effect bounds -/

variable {μ : Mode} {l k : S.LTy} {L : LTyR I Γ l}

variable {A : S.Ty} {r : RTm I (A :: Γ) l .reg} {v : Tm S .pure Γ A} {P : Assn I Γ} {ε : 𝓔.E Γ}

/-- S7 for ⇒-β. Every predicate requested by the jump holds of the reduct's effect. -/
theorem arr_beta (s : Structural 𝓔) (z : ArrowBounds 𝓔)
    (h : On Sg 𝓔 Regular (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ d, Der Sg 𝓔 (.reg μ L (r.subst₁ v) P d) ∧ (𝓔.fx d).le (𝓔.fx ε) :=
  Proofs.arr_beta s z h

/-- If meanings reflect the order at the precondition, retain the original effect. -/
theorem arr_beta_exact (s : Structural 𝓔) (z : ArrowBounds 𝓔)
    (he : ∀ d, (𝓔.fx d).le (𝓔.fx ε) → 𝓔.le P d ε)
    (h : On Sg 𝓔 Regular (.reg μ L (.app (.lam r) v) P ε)) :
    Der Sg 𝓔 (.reg μ L (r.subst₁ v) P ε) :=
  Proofs.arr_beta_exact s z he h

/-- ⇒-β needs only the left typing, even without order reflection. -/
theorem arr_beta_eq (s : Structural 𝓔) (z : ArrowBounds 𝓔)
    (h : On Sg 𝓔 Regular (.reg .part L (.app (.lam r) v) P ε)) :
    Der Sg 𝓔 (.eqReg L (.app (.lam r) v) (r.subst₁ v) P) :=
  Proofs.arr_beta_eq s z h

/-! ## Finite disjunction for action generation -/

variable {μ : Mode} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {ε : 𝓔.E Γ}

/-- The finite disjunction in §1.7. The empty list covers only impossible states. -/
theorem op_generation (g : EffectSubst 𝓔) (o : OrderLaws 𝓔) (fr : FrameLaw 𝓔)
    (a : ThenLaws 𝓔) (rep : Represents 𝓔) {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {r : RTm I (S.etrg f :: Γ) l .reg} (h : On Sg 𝓔 Regular (.reg μ L (.op f v r) P ε)) :
    ∃ qs : List (Assn I Γ), (∀ Q ∈ qs, OpInstance Sg 𝓔 μ f L v r Q) ∧
      (∀ γ w, w ∈ P.sat γ → ∃ Q ∈ qs, w ∈ Q.sat γ) :=
  Proofs.op_generation g o fr a rep h

end SSA.BaseStructure
