module

public import Silmaril.SSA.RefinedConcurrent.Defs
import Silmaril.Proofs.SSA.RefinedConcurrent.Read
import Silmaril.Proofs.SSA.RefinedConcurrent.Stoup
import Silmaril.Proofs.SSA.RefinedConcurrent.Positive
import Silmaril.Proofs.SSA.RefinedConcurrent.Sub
import Silmaril.Proofs.SSA.RefinedConcurrent.Fork
import Silmaril.Proofs.SSA.RefinedConcurrent.Transport
import Silmaril.Proofs.SSA.RefinedConcurrent.Reindex
import Silmaril.Proofs.SSA.RefinedConcurrent.Eta
import Silmaril.Proofs.SSA.RefinedConcurrent.Separate

/-!
# Substitution and local value replacement in the concurrent calculus

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

public section

namespace SSA.RefinedConcurrent

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

/-! ## S4. Failure of unrestricted syntactic stoup substitution -/

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem weakRead_valid (f : Std.SEOp) : ((weakRead 𝔸).sp f).Valid ((weakRead 𝔸).fresh f) :=
  Proofs.weakRead_valid f

variable {Γ Δ : Ctx Std.sig} {l k : Std.sig.LTy} {P : Std.sig.CTy}

variable {𝓔 : CEffAlg (Std.thr 𝔸)} {Ax : CAx (Std.thr 𝔸)}

/-- A typing at a state requires enough cells for each consecutive read. -/
theorem read_bound {r : CTm (Std.thr 𝔸) Γ l .reg} {μ : Mode} {Q : CAssn (Std.thr 𝔸) Γ}
    {L : LTyR (Std.thr 𝔸).parts Γ l} {ε : 𝓔.E Γ}
    (h : CDer (weakRead 𝔸) 𝓔 Ax (.reg μ L r Q ε))
    {γ : (Std.model 𝔸).env Γ} {z : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸)} (hz : z ∈ Q.sat γ) :
    reads r ≤ z.1.1.dom.card :=
  Proofs.read_bound h hz

/-- With valid triples and no custom equations, unrestricted (S4) fails
    even from two total typings. The result cannot be typed at any effect. -/
theorem stoup_fails (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
    let T := Std.thr 𝔸
    let Sg := weakRead 𝔸
    let 𝓔 := Std.eff 𝔸
    let Ax : CAx T := fun _ _ _ _ => False
    let L := LTyR.arr (I := T.parts) .unit .top Fx.one
    let r := readJump (𝔸 := 𝔸) v
    let t := CTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
    let Q := owned (𝔸 := 𝔸) v
    ∃ M ε, CDer Sg 𝓔 Ax (.reg .tot M r Q ε) ∧ CDer Sg 𝓔 Ax (.lab .tot L t M) ∧
      (∀ μ δ, ¬ CDer Sg 𝓔 Ax (.reg μ L (r.ssubst t) Q δ)) ∧
      (∀ b s, ¬ CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) s Q)) :=
  Proofs.stoup_fails 𝔸

/-- Abstracting the first read refutes the label version as well. -/
theorem label_stoup_fails (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
    let T := Std.thr 𝔸
    let Sg := weakRead 𝔸
    let 𝓔 := Std.eff 𝔸
    let Ax : CAx T := fun _ _ _ _ => False
    let L := LTyR.arr (I := T.parts) .unit .top Fx.one
    let r := readJump (𝔸 := 𝔸) v
    let t := CTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
    let Q := owned (𝔸 := 𝔸) v
    let u := CTm.lam (A := .unit) r.wk
    ∃ M φ, CDer Sg 𝓔 Ax (.lab .tot M u (.arr .unit Q.wk φ)) ∧ CDer Sg 𝓔 Ax (.lab .tot L t M) ∧
      (∀ μ ψ, ¬ CDer Sg 𝓔 Ax (.lab μ L (u.ssubst t) (.arr .unit Q.wk ψ))) ∧
      (∀ b s ψ, ¬ CDer Sg 𝓔 Ax (.eqLab b L (u.ssubst t) s (.arr .unit Q.wk ψ))) :=
  Proofs.label_stoup_fails 𝔸

end

/-! ## S4. Checked read-only invariants -/

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}
  {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} {μ ν : Mode} {Q : CAssn T Γ} {ε : 𝓔.E Γ}

theorem eliminate_ro {j : CJudg T 𝓔} (h : Checked Sg 𝓔 Ax j) :
    CDerOn Sg 𝓔 Ax (· ≠ .roInv) j :=
  Proofs.eliminate_ro h

theorem check_no_ro {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax (· ≠ .roInv) j) :
    Checked Sg 𝓔 Ax j :=
  Proofs.check_no_ro h

theorem subst_region (hA : CLaw.SubstClosed 𝓔 Ax) (hm : Mode.Below ν μ)
    {r : CTm T Γ k .reg} (ht : CDer Sg 𝓔 Ax (.lab ν L t M)) (hr : Checked Sg 𝓔 Ax (.reg μ M r Q ε)) :
    CDer Sg 𝓔 Ax (.reg ν L (r.ssubst t) Q ε) :=
  Proofs.subst_region hA hm ht hr

theorem subst_label (hA : CLaw.SubstClosed 𝓔 Ax) (hm : Mode.Below ν μ)
    {m : S.LTy} {K : LTyR T.parts Γ m} {s : CTm T Γ k (.lab m)}
    (ht : CDer Sg 𝓔 Ax (.lab ν L t M)) (hs : Checked Sg 𝓔 Ax (.lab μ M s K)) :
    CDer Sg 𝓔 Ax (.lab ν L (s.ssubst t) K) :=
  Proofs.subst_label hA hm ht hs

theorem subst_eq_region (hA : CLaw.SubstClosed 𝓔 Ax) {b : Bool} {t' : CTm T Γ l (.lab k)}
    {r r' : CTm T Γ k .reg} {δ : 𝓔.E Γ}
    (ht : CDer Sg 𝓔 Ax (.lab .part L t M)) (ht' : CDer Sg 𝓔 Ax (.lab .part L t' M))
    (hr : Checked Sg 𝓔 Ax (.reg .part M r Q ε)) (hr' : Checked Sg 𝓔 Ax (.reg .part M r' Q δ))
    (et : CDer Sg 𝓔 Ax (.eqLab b L t t' M)) (er : CDer Sg 𝓔 Ax (.eqReg b M r r' Q)) :
    CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') Q) :=
  Proofs.subst_eq_region hA ht ht' hr hr' et er

theorem subst_eq_label (hA : CLaw.SubstClosed 𝓔 Ax) {b : Bool} {t' : CTm T Γ l (.lab k)}
    {m : S.LTy} {K : LTyR T.parts Γ m} {s s' : CTm T Γ k (.lab m)}
    (ht : CDer Sg 𝓔 Ax (.lab .part L t M)) (ht' : CDer Sg 𝓔 Ax (.lab .part L t' M))
    (hs : Checked Sg 𝓔 Ax (.lab .part M s K)) (hs' : Checked Sg 𝓔 Ax (.lab .part M s' K))
    (et : CDer Sg 𝓔 Ax (.eqLab b L t t' M)) (es : CDer Sg 𝓔 Ax (.eqLab b M s s' K)) :
    CDer Sg 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  Proofs.subst_eq_label hA ht ht' hs hs' et es

end

/-! ## S4. Semantic substitution -/

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {𝓔 : CEffAlg T} {Es : EffSem I} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
  {μ : Mode} {t : CTm T Γ l (.lab k)} {Q : CAssn T Γ} {ε : 𝓔.E Γ}

/-- Semantic substitution keeps safety in the given mode and all the
    predicates of the given effect, including across read-only invariants. -/
theorem valid_region (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {r : CTm T Γ k .reg} (ht : (CJudg.lab (𝓔 := 𝓔) μ L t M).Valid Es)
    (hr : (CJudg.reg μ M r Q ε).Valid Es) :
    (CJudg.reg μ L (r.ssubst t) Q ε).Valid Es :=
  Proofs.valid_region hE hW ht hr

theorem valid_label (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    {m : S.LTy} {K : LTyR T.parts Γ m} {s : CTm T Γ k (.lab m)}
    (ht : (CJudg.lab (𝓔 := 𝓔) μ L t M).Valid Es)
    (hs : (CJudg.lab (𝓔 := 𝓔) μ M s K).Valid Es) :
    (CJudg.lab (𝓔 := 𝓔) μ L (s.ssubst t) K).Valid Es :=
  Proofs.valid_label hE hW ht hs

end

/-! ## S7. Agreement under binders -/

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {ν : Mode} {D : CAssn T Γ}

/-- Unchanged inhale annotations need no global availability test here. -/
theorem agree_self (r : CTm T Γ l P) : Agree ν D r r :=
  Proofs.agree_self r

variable {E : CAssn T Δ} {σ τ : Subst Γ Δ}

theorem agree_wk {r s : CTm T Γ l P} (a : Agree ν D r s) (A : S.Ty) :
    Agree ν (D.wk (A := A)) r.wk s.wk :=
  Proofs.agree_wk a A

theorem agree_subst (r : CTm T Γ l P) (ha : ν = .tot → Available r)
    (h : ∀ δ, (E.sat δ).Nonempty → I.substEnv σ δ = I.substEnv τ δ) :
    Agree ν E (r.subst σ) (r.subst τ) :=
  Proofs.agree_subst r ha h

theorem agree_values {A : S.Ty} (r : CTm T (A :: Γ) l P) {v w : Tm S .pure Γ A}
    (ha : ν = .tot → Available r) (hv : EqualAt D v w) :
    Agree ν D (r.subst₁ v) (r.subst₁ w) :=
  Proofs.agree_values r ha hv

theorem agree_reindex {r s : CTm T Γ l P} (a : Agree ν D r s) (σ : Subst Γ Δ) :
    Agree ν (D.substS σ) (r.subst σ) (s.subst σ) :=
  Proofs.agree_reindex a σ

theorem noInhale_available {r : CTm T Γ l P} (h : NoInhale r) : Available r :=
  Proofs.noInhale_available h

/-- A substitution can change the environment condition if its images
    stay in the old condition. -/
theorem agree_pullback {r s : CTm T Γ l P} (a : Agree ν D r s) (σ : Subst Γ Δ)
    (h : ∀ δ, (E.sat δ).Nonempty → (D.sat (I.substEnv σ δ)).Nonempty) :
    Agree ν E (r.subst σ) (s.subst σ) :=
  Proofs.agree_pullback a σ h

/-- Precise pointwise meaning of local replacement, independent of typing. -/
theorem den_equal {A : S.Ty} (r : CTm T (A :: Γ) l P) {v w : Tm S .pure Γ A}
    (hv : EqualAt D v w) (γ : I.env Γ) (hd : (D.sat γ).Nonempty) :
    (r.subst₁ v).den γ = (r.subst₁ w).den γ :=
  Proofs.den_equal r hv γ hd

theorem agree_mono {r s : CTm T Γ l P} {F : CAssn T Γ} (a : Agree ν D r s)
    (h : ∀ γ, (F.sat γ).Nonempty → (D.sat γ).Nonempty) : Agree ν F r s :=
  Proofs.agree_mono a h

end
/-! ## S7. Pure facts at a fork -/

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}
  {share eqfx : Bool} {μ : Mode} {U V : CAssn T Γ} {r : CTm T Γ l .reg} {ε δ : 𝓔.E Γ}

/-- Apply any inherited rule to revised premises. -/
theorem inherit_step {c : CRule} {j : CJudg T 𝓔}
    (st : CStep Sg 𝓔 Ax (Updated Sg 𝓔 Ax share eqfx) c j) (hc : inherited eqfx c) :
    Updated Sg 𝓔 Ax share eqfx j :=
  Proofs.inherit_step st hc

theorem consequence (h : Updated Sg 𝓔 Ax share eqfx (.reg μ L r U ε)) (hu : V.Entails U) :
    Updated Sg 𝓔 Ax share eqfx (.reg μ L r V ε) :=
  Proofs.consequence h hu

theorem sub_effect (h : Updated Sg 𝓔 Ax share eqfx (.reg μ L r U ε)) (hu : 𝓔.le U ε δ) :
    Updated Sg 𝓔 Ax share eqfx (.reg μ L r U δ) :=
  Proofs.sub_effect h hu

theorem ceil_pure (U : CAssn T Γ) : (ceil U).IsPure :=
  Proofs.ceil_pure U

theorem ceil_universal (hp : V.IsPure) : (ceil U).Entails V ↔ U.Entails V :=
  Proofs.ceil_universal hp

theorem ceil_subst (U : CAssn T Γ) (σ : Subst Γ Δ) : (ceil U).substS σ = ceil (U.substS σ) :=
  Proofs.ceil_subst U σ

variable {B Q : FmlIn T Γ} {F Φ : CAssn T Γ} {φ : Fx} {b : Bool}
  {c c' : CTm T Γ (.arr .unit) .reg} {p p' : CTm T (.base T.tid :: Γ) l .reg} {εc : 𝓔.E Γ}

theorem child_pure (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ) :
    (child true B Q F).Entails ((child false B Q F).and Φ) :=
  Proofs.child_pure hp he

/-- Krishnaswami's fork rule with a chosen pure consequence. -/
theorem fork_pure (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ)
    (hB : ∀ γ, ((B.assn.star F).sat γ).Nonempty → Precise T.sem (B.at γ))
    (hc : Updated Sg 𝓔 Ax true eqfx (.reg .part (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ)
      c ((child false B Q F).and Φ) εc))
    (hr : Updated Sg 𝓔 Ax true eqfx (.reg .part L.wk p ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Updated Sg 𝓔 Ax true eqfx (.reg .part L (.fork B Q c p) (B.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  Proofs.fork_pure hp he hB hc hr

/-- Krishnaswami's total rule retains the no-held check and the exact exit lockset. -/
theorem forkTotal_pure (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ)
    (hB : ∀ γ, ((B.assn.star F).sat γ).Nonempty → Precise T.sem (B.at γ))
    (hH : ∀ γ, ((B.assn.star F).sat γ).Nonempty → ∀ w ∈ T.sem (B.at γ), NoHeld w)
    (hc : Updated Sg 𝓔 Ax true eqfx (.reg .tot (.arr .unit ((Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ)
      c ((child false B Q F).and Φ) εc))
    (hr : Updated Sg 𝓔 Ax true eqfx (.reg .tot L.wk p ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Updated Sg 𝓔 Ax true eqfx (.reg .tot L (.fork B Q c p) (B.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) :=
  Proofs.forkTotal_pure hp he hB hH hc hr

theorem cong_fork (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ)
    (hB : ∀ γ, ((B.assn.star F).sat γ).Nonempty → Precise T.sem (B.at γ))
    (hc : Updated Sg 𝓔 Ax true eqfx (.eqReg b (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ)
      c c' ((child false B Q F).and Φ)))
    (hr : Updated Sg 𝓔 Ax true eqfx (.eqReg b L.wk p p' ((handle (.var .z) Q.wk).star F.wk))) :
    Updated Sg 𝓔 Ax true eqfx (.eqReg b L (.fork B Q c p) (.fork B Q c' p') (B.assn.star F)) :=
  Proofs.cong_fork hp he hB hc hr

/-- A context with its hole in the child. The parent is unchanged. -/
theorem child_hole (hp : Φ.IsPure) (he : (B.assn.star F).Entails Φ)
    (hB : ∀ γ, ((B.assn.star F).sat γ).Nonempty → Precise T.sem (B.at γ))
    (hc : Updated Sg 𝓔 Ax true eqfx (.eqReg b (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ)
      c c' ((child false B Q F).and Φ)))
    (hr : Updated Sg 𝓔 Ax true eqfx (.reg .part L.wk p ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Updated Sg 𝓔 Ax true eqfx (.eqReg b L (.fork B Q c p) (.fork B Q c' p) (B.assn.star F)) :=
  Proofs.child_hole hp he hB hc hr

/-- Adding the pure fact to the child premise preserves every derivation. -/
theorem enable_sharing {j : CJudg T 𝓔} (d : Updated Sg 𝓔 Ax false eqfx j) :
    Updated Sg 𝓔 Ax true eqfx j :=
  Proofs.enable_sharing d

theorem enable_eq_effect {j : CJudg T 𝓔} (d : Updated Sg 𝓔 Ax share false j) :
    Updated Sg 𝓔 Ax share true j :=
  Proofs.enable_eq_effect d

/-- In the child's resource only the observation and the transfer are
    required. The parent resource is existentially quantified separately. -/
theorem child_at (γ : I.env Γ) (z : LPart 𝔸 W T.Fml) :
    z ∈ (child true B Q F).sat γ ↔
      z ∈ ((Ref.obsA T Γ Q.lv ∅).star B.assn).sat γ ∧ ((B.assn.star F).sat γ).Nonempty :=
  Proofs.child_at γ z

theorem child_frame (G : CAssn T Γ) : (child true B Q (F.star G)).Entails (child true B Q F) :=
  Proofs.child_frame G

/-- Krishnaswami's local equality of assertions suffices for equality
    beside the same separating frame. -/
theorem star_congr (h : ∀ γ, (F.sat γ).Nonempty → U.sat γ = V.sat γ) : U.star F = V.star F :=
  Proofs.star_congr h

end
/-! ## S7. Local value replacement -/

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}

variable {D : CAssn T Γ} {ν : Mode}

variable {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k} {μ : Mode} {U : CAssn T Γ}
  {ε : 𝓔.E Γ} {r s : CTm T Γ l .reg} {t u : CTm T Γ l (.lab k)}

/-- Restrict both ends of a region typing to the environments of agreement. -/
theorem restrict_region (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    (h : Updated Sg 𝓔 Ax true false (.reg μ L r U ε)) (a : Agree ν D r s) :
    Updated Sg 𝓔 Ax true false (.reg ν (L.and (ceil D)) s (U.and (ceil D)) ε) :=
  Proofs.restrict_region hC hm h a

theorem restrict_label (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    (h : Updated Sg 𝓔 Ax true false (.lab μ L t M)) (a : Agree ν D t u) :
    Updated Sg 𝓔 Ax true false (.lab ν (L.and (ceil D)) u (M.and (ceil D))) :=
  Proofs.restrict_label hC hm h a

/-- Local agreement in the frame suffices for the framed result. -/
theorem frame_region (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    (h : Updated Sg 𝓔 Ax true false (.reg μ L r U ε)) (a : Agree ν D r s) :
    Updated Sg 𝓔 Ax true false (.reg ν (L.star D) s (U.star D) ε) :=
  Proofs.frame_region hC hm h a

theorem frame_label (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    (h : Updated Sg 𝓔 Ax true false (.lab μ L t M)) (a : Agree ν D t u) :
    Updated Sg 𝓔 Ax true false (.lab ν (L.star D) u (M.star D)) :=
  Proofs.frame_label hC hm h a

theorem replace_assuming (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    (h : Updated Sg 𝓔 Ax true false (.reg μ L r U ε)) (a : Agree ν D r s) (hd : U.Entails (ceil D)) :
    Updated Sg 𝓔 Ax true false (.reg ν L s U ε) :=
  Proofs.replace_assuming hC hm h a hd

theorem replace_region (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    (h : Updated Sg 𝓔 Ax true false (.reg μ L r U ε)) (a : Agree ν U r s) :
    Updated Sg 𝓔 Ax true false (.reg ν L s U ε) :=
  Proofs.replace_region hC hm h a

theorem replace_label (hC : 𝓔.ThreadCongr) (hm : ν = .tot → μ = .tot)
    (h : Updated Sg 𝓔 Ax true false (.lab μ L t M)) (a : Agree ν D t u) (hd : Promises M (ceil D)) :
    Updated Sg 𝓔 Ax true false (.lab ν L u M) :=
  Proofs.replace_label hC hm h a hd

variable {A : S.Ty} {v w : Tm S .pure Γ A} {b : Bool}

/-- Local replacement keeps the exact effect. Partial mode never needs
    availability, even when the input contains total subderivations. -/
theorem rewrite_typing (hC : 𝓔.ThreadCongr) (body : CTm T (A :: Γ) l .reg)
    (ha : μ = .tot → Available body) (hv : EqualAt U v w)
    (h : Updated Sg 𝓔 Ax true false (.reg μ L (body.subst₁ v) U ε)) :
    Updated Sg 𝓔 Ax true false (.reg μ L (body.subst₁ w) U ε) :=
  Proofs.rewrite_typing hC body ha hv h

theorem rewrite_label (hC : 𝓔.ThreadCongr) (body : CTm T (A :: Γ) l (.lab k))
    (ha : μ = .tot → Available body) (hv : EqualAt D v w) (hd : Promises M (ceil D))
    (h : Updated Sg 𝓔 Ax true false (.lab μ L (body.subst₁ v) M)) :
    Updated Sg 𝓔 Ax true false (.lab μ L (body.subst₁ w) M) :=
  Proofs.rewrite_label hC body ha hv hd h

/-- Derive the equation from the left typing alone. -/
theorem rewrite_left (hC : 𝓔.ThreadCongr) (body : CTm T (A :: Γ) l .reg) (hv : EqualAt U v w)
    (h : Updated Sg 𝓔 Ax true false (.reg .part L (body.subst₁ v) U ε)) :
    Updated Sg 𝓔 Ax true false (.eqReg b L (body.subst₁ v) (body.subst₁ w) U) :=
  Proofs.rewrite_left hC body hv h

theorem rewrite_framed_label (hC : 𝓔.ThreadCongr) (body : CTm T (A :: Γ) l (.lab k))
    (ha : μ = .tot → Available body) (hv : EqualAt D v w)
    (h : Updated Sg 𝓔 Ax true false (.lab μ L (body.subst₁ v) M)) :
    Updated Sg 𝓔 Ax true false (.lab μ (L.star D) (body.subst₁ w) (M.star D)) :=
  Proofs.rewrite_framed_label hC body ha hv h

end
/-! ## S7. Value substitution in revised typings -/

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}

theorem child_subst (B Q : FmlIn T Γ) (F : CAssn T Γ) (σ : Subst Γ Δ) :
    (child true B Q F).substS σ = child true (B.subst σ) (Q.subst σ) (F.substS σ) :=
  Proofs.child_subst B Q F σ

variable {μ : Mode} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k} {r : CTm T Γ l .reg}
  {U : CAssn T Γ} {ε : 𝓔.E Γ}

theorem reindex_region (d : Updated Sg 𝓔 Ax true false (.reg μ L r U ε)) (σ : Subst Γ Δ) :
    Updated Sg 𝓔 Ax true false (.reg μ (L.substS σ) (r.subst σ) (U.substS σ) (𝓔.subst σ ε)) :=
  Proofs.reindex_region d σ

theorem reindex_label {t : CTm T Γ l (.lab k)} (d : Updated Sg 𝓔 Ax true false (.lab μ L t M))
    (σ : Subst Γ Δ) :
    Updated Sg 𝓔 Ax true false (.lab μ (L.substS σ) (t.subst σ) (M.substS σ)) :=
  Proofs.reindex_label d σ

theorem weaken_region (d : Updated Sg 𝓔 Ax true false (.reg μ L r U ε)) (A : S.Ty) :
    Updated Sg 𝓔 Ax true false (.reg μ (L.wk (A := A)) r.wk U.wk (𝓔.wk ε)) :=
  Proofs.weaken_region d A

end
/-! ## S7. Value eta -/

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {μ ν : Mode}
  {A B : S.Ty} {L : LTyR T.parts Γ l} {U D : CAssn T Γ} {ε : 𝓔.E Γ}

/-- Product η in both directions with the exact effect. -/
theorem prod_eta (hC : 𝓔.ThreadCongr) (v : Tm S .pure Γ (.prod A B))
    (r : CTm T (.prod A B :: Γ) l .reg) (ha : μ = .tot → Available r) :
    Updated Sg 𝓔 Ax true false (.reg μ L (.letpair v (r.subst Subst.pair)) U ε) ↔
      Updated Sg 𝓔 Ax true false (.reg μ L (r.subst₁ v) U ε) :=
  Proofs.prod_eta hC v r ha

/-- Sum η in both directions. Existentially close each branch and
    use the disjoint cases of the scrutinee. -/
theorem sum_eta (hC : 𝓔.ThreadCongr) (v : Tm S .pure Γ (.sum A B))
    (r : CTm T (.sum A B :: Γ) l .reg) (ha : μ = .tot → Available r) :
    Updated Sg 𝓔 Ax true false (.reg μ L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) U ε) ↔
      Updated Sg 𝓔 Ax true false (.reg μ L (r.subst₁ v) U ε) :=
  Proofs.sum_eta hC v r ha

/-- Either partial typing suffices to derive the product equation. -/
theorem prod_equation (hC : 𝓔.ThreadCongr) (v : Tm S .pure Γ (.prod A B))
    (r : CTm T (.prod A B :: Γ) l .reg) {b : Bool}
    (h : Updated Sg 𝓔 Ax true false (.reg .part L (.letpair v (r.subst Subst.pair)) U ε) ∨
      Updated Sg 𝓔 Ax true false (.reg .part L (r.subst₁ v) U ε)) :
    Updated Sg 𝓔 Ax true false (.eqReg b L (.letpair v (r.subst Subst.pair)) (r.subst₁ v) U) :=
  Proofs.prod_equation hC v r h

/-- Either partial typing suffices to derive the sum equation. -/
theorem sum_equation (hC : 𝓔.ThreadCongr) (v : Tm S .pure Γ (.sum A B))
    (r : CTm T (.sum A B :: Γ) l .reg) {b : Bool}
    (h : Updated Sg 𝓔 Ax true false (.reg .part L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) U ε) ∨
      Updated Sg 𝓔 Ax true false (.reg .part L (r.subst₁ v) U ε)) :
    Updated Sg 𝓔 Ax true false (.eqReg b L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v) U) :=
  Proofs.sum_equation hC v r h

end
/-! ## S7. Counterexamples for fork and inhale -/

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {share eqfx : Bool}

/-- In total mode even the revised rules test inhale availability at
    environments excluded by the precondition. -/
theorem total_rewrite_fails (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) :
    let B : S.Ty := .sum .unit .unit
    ∃ (v w : Tm S .pure [B] B) (r : CTm T [B, B] (.arr .unit) .reg)
      (U : CAssn T [B]) (ε : 𝓔.E [B]),
      (∃ γ, (U.sat γ).Nonempty) ∧ EqualAt U v w ∧
      Updated Sg 𝓔 Ax true false (.reg .tot (.arr .unit .top Fx.one) (r.subst₁ v) U ε) ∧
      ∀ eqfx L δ, ¬ Updated Sg 𝓔 Ax true eqfx (.reg .tot L (r.subst₁ w) U δ) :=
  Proofs.total_rewrite_fails Sg 𝓔 Ax

variable {Γ₀ : Ctx Std.sig}

/-- Local checks alone lose the frame's pure facts in a fork.
    Sharing those facts types both instances at exactly the same effect. -/
theorem fork_separates (Sg : Specs (Std.model 𝔸)) (𝓔 : CEffAlg (Std.thr 𝔸)) (Ax : CAx (Std.thr 𝔸))
    (hC : 𝓔.ThreadCongr) :
    let B : Std.sig.Ty := .sum .unit .unit
    let L := LTyR.arr (I := (Std.thr 𝔸).parts) .unit .top Fx.one
    ∃ (v w : Tm Std.sig .pure [B] B) (r : CTm (Std.thr 𝔸) [B, B] (.arr .unit) .reg)
      (U : CAssn (Std.thr 𝔸) [B]) (ε : 𝓔.E [B]),
      (∃ γ, (U.sat γ).Nonempty) ∧ EqualAt U v w ∧
      (∀ share, Updated Sg 𝓔 Ax share false (.reg .part L (r.subst₁ v) U ε)) ∧
      (∀ eqfx μ K δ, ¬ Updated Sg 𝓔 Ax false eqfx (.reg μ K (r.subst₁ w) U δ)) ∧
      Updated Sg 𝓔 Ax true false (.reg .part L (r.subst₁ w) U ε) :=
  Proofs.fork_separates Sg 𝓔 Ax hC

end
end SSA.RefinedConcurrent
