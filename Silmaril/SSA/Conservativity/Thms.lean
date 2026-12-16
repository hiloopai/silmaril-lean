module

public import Silmaril.SSA.Conservativity.Choice
public import Silmaril.SSA.Conservativity.Elimination
public import Silmaril.SSA.Conservativity.Ghosts
public import Silmaril.SSA.Conservativity.Uniformity
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqAt.Thms
import Silmaril.Proofs.SSA.Conservativity.Annotated
import Silmaril.Proofs.SSA.Conservativity.Availability
import Silmaril.Proofs.SSA.Conservativity.Choice
import Silmaril.Proofs.SSA.Conservativity.Conway
import Silmaril.Proofs.SSA.Conservativity.Erase
import Silmaril.Proofs.SSA.Conservativity.Reflection
import Silmaril.Proofs.SSA.Conservativity.Typing
import Silmaril.Proofs.SSA.Conservativity.Elimination
import Silmaril.Proofs.SSA.Conservativity.Frames
import Silmaril.Proofs.SSA.Conservativity.Havoc
import Silmaril.Proofs.SSA.Conservativity.Sequential
import Silmaril.Proofs.SSA.Conservativity.Simulation
import Silmaril.Proofs.SSA.Conservativity.Uniformity

/-!
# Comparison with λ_lab and removal of ghost code

New proofs for Neel Krishnaswami's *ssa-v2* (S8), (S9) and (S12).
See the Conservativity guide for the scope of the two directions.
-/

public section

namespace SSA.Conservativity

open Ref Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {p : S.CTy} {b : Bool}

section Lifting

variable {L : LTyR T.parts Γ l} {M : Refinement T Γ p} {u v : LTm S Γ l p}

/-- Forgetting the allowed-rule predicate gives a derivation in the pinned calculus. -/
theorem LEqvOn.leqv {R : LRule → Prop} (h : LEqvOn R u v) : LEqv u v :=
  Proofs.on_leqv h

/-- Allowing all rules recovers every λ_lab derivation. -/
theorem leqv_on (h : LEqv u v) : LEqvOn (fun _ => True) u v :=
  Proofs.leqv_on h

/-- Forgetting the binder annotations gives a λ_lab equation. -/
theorem Annotated.leqv (h : Annotated Sg 𝓔 Ax L u v M) : LEqv u v :=
  Proofs.annotated_leqv h

/-- Replay a calculation at its declared refinement, for either thread flag. -/
theorem Annotated.cder (h : Annotated Sg 𝓔 Ax L u v M) : CEq Sg 𝓔 Ax b (equation L u v M) :=
  Proofs.annotated_cder h

/-- Trivial exit refinements are stable under weakening. -/
theorem plain_wk (T : ThrModel I) (Γ : Ctx S) (l : S.LTy) (A : S.Ty) :
    (plain T Γ l).wk (A := A) = plain T (A :: Γ) l :=
  Proofs.plain_wk T Γ l A

/-- A region has some effect at unrestricted exits, even at a stronger input assertion. -/
theorem type_reg (h : FreePre Sg) (u : Reg S Γ l) (P : CAssn T Γ) :
    ∃ ε, CDer Sg 𝓔 Ax (.reg .part (plain T Γ l) (u.emb T) P ε) :=
  Proofs.type_reg h u P

/-- At trivial exit refinements all intermediate labels have a partial typing. -/
theorem type_lab (h : FreePre Sg) (u : Lbl S Γ l k) :
    CDer Sg 𝓔 Ax (.lab .part (plain T Γ l) (u.emb T) (plain T Γ k)) :=
  Proofs.type_lab h u

/-- Construct binder annotations for all the rules except fix-uniformity. -/
theorem Conway.annotated (h : FreePre Sg) {u v : LTm S Γ l p} (a : Conway u v) :
    Annotated Sg 𝓔 Ax (plain T Γ l) u v (result T Γ p) :=
  Proofs.conway_annotated h a

/-- Lift arbitrary-length calculations with value changes and Conway loop equations. -/
theorem Conway.cder (h : FreePre Sg) {u v : LTm S Γ l p} (a : Conway u v) :
    CEq Sg 𝓔 Ax b (plainEq T u v) :=
  Proofs.conway_cder h a

/-- Lift a commuting square by a decreasing variant for the target loop.
No purity or termination of the source loop is required. -/
theorem measured_uniformity {m n : S.LTy} (fp : FreePre Sg) (s : Lbl S Γ l k)
    (h : Lbl S Γ n m) (t : Lbl S Γ (.prod k m) m) (t' : Lbl S Γ (.prod k n) n)
    (square : Annotated Sg 𝓔 Ax (plain T Γ (.prod k n))
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') (plain T Γ m))
    {O : S.Ty} (M : LTyR T.parts (O :: Γ) m) (covers : M.ex = plain T Γ m)
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (equi : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y)) (wf : WellFounded ρ)
    (dec : CDer Sg 𝓔 Ax (.lab .part (.prod (plain T Γ k).wk (M.lower ρ equi)) (t.emb T).wk M)) :
    CEq Sg 𝓔 Ax b (plainEq T (.fix s t) (h.ssubst (.fix s t'))) :=
  Proofs.measured_uniformity fp s h t t' square M covers ρ equi wf dec

end Lifting

/-- Reflect embedded endpoints of a structural derivation even with non-real intermediates. -/
theorem structural_reflects {u v : LTm S Γ l p} {L : LTyR T.parts Γ l} {M : Refinement T Γ p}
    (h : CDerOn Sg 𝓔 Ax Structural ((equation L u v M).judg b)) : LEqv u v :=
  Proofs.structural_reflects h

namespace Choice

/-- The only action specification is valid under every frame. -/
theorem valid (f : sig.EOp) : (specs.sp f).Valid (specs.fresh f) :=
  Proofs.choice_valid f

/-- All preconditions admit the empty heap. -/
theorem freePre : FreePre specs :=
  Proofs.choice_free

/-- The threaded effect algebra required by the witness exists. -/
theorem effects_exist : Nonempty (CEffAlg threads) :=
  Proofs.choice_effects

/-- The jumps are equal by stoup, application and value rewrite alone. -/
theorem equal (E : CEffAlg threads) :
    CDerOn specs E noAx jumpRules ((plainEq threads computed literal).judg false) :=
  Proofs.choice_equal E

/-- A relational λ_lab model interprets the pure instruction differently. -/
theorem separate : ¬ LEqv computed literal :=
  Proofs.choice_separate

/-- Failure of conservativity on real regions with trivial specifications and no axioms. -/
theorem nonconservative :
    ∃ E : CEffAlg threads, CDerOn specs E noAx jumpRules
      ((plainEq threads computed literal).judg false) ∧ ¬ LEqv computed literal := by
  obtain ⟨E⟩ := effects_exist
  exact ⟨E, equal E, separate⟩

end Choice

section Removal

variable {L : LTyR T.parts Γ l} {P : CAssn T Γ} {r s : CTm T Γ l .reg}

/-- Successful erasure commutes with simultaneous substitution of values. -/
theorem erase_subst {Δ : Ctx S} {r : CTm T Γ l p} {u : LTm S Γ l p}
    (h : r.erase = some u) (σ : Subst Γ Δ) : (r.subst σ).erase = some (u.subst σ) :=
  ConcurrentSyntax.erase_subst h σ

/-- Successful erasure commutes with renaming. -/
theorem erase_ren {Δ : Ctx S} {r : CTm T Γ l p} {u : LTm S Γ l p}
    (h : r.erase = some u) (ρ : Ren Γ Δ) : (r.ren ρ).erase = some (u.ren ρ) :=
  ConcurrentSyntax.erase_ren h ρ

/-- Every context preserves equality of partial erasures. -/
theorem erase_plug {Δ : Ctx S} {r s : CTm T Γ l .reg} (C : CCtx T Γ l Δ k p)
    (he : r.erase = s.erase) : (C.plug r).erase = (C.plug s).erase :=
  Proofs.erase_plug C he

/-- Each local deletion preserves the partial erasure. -/
theorem Deletes.erase (h : Deletes P r s) : r.erase = s.erase :=
  Proofs.deletes_erase h

/-- Compose deletions and lift them through typed contexts. -/
theorem Removes.sound (h : Removes Sg 𝓔 Ax L r s P) :
    r.erase = s.erase ∧ CDer Sg 𝓔 Ax (.eqReg b L r s P) :=
  Proofs.removes_sound h

/-- If a deletion sequence reaches real code, this is precisely the erasure. -/
theorem Removes.erasure (u : Reg S Γ l) (h : Removes Sg 𝓔 Ax L r (u.emb T) P) :
    r.erase = some u ∧ CDer Sg 𝓔 Ax (.eqReg b L r (u.emb T) P) :=
  Proofs.erasure u h

/-- A deletion under a label context likewise computes and justifies erasure. -/
theorem erasure_in_label {Δ : Ctx S} {m : S.LTy} {K : LTyR T.parts Δ k} {M : LTyR T.parts Δ m}
    {C : CCtx T Γ l Δ k (.lab m)} {u : Lbl S Δ k m} {R : CRule → Prop}
    (hs : CLaw.SubstClosed 𝓔 Ax) (hc : CCtxDer Sg 𝓔 Ax R L P (.lab K C M))
    (h : Removes Sg 𝓔 Ax L r s P) (hu : C.plug s = u.emb T) :
    (C.plug r).erase = some u ∧ CDer Sg 𝓔 Ax (.eqLab b K (C.plug r) (u.emb T) M) :=
  Proofs.erasure_in_label hs hc h hu

end Removal

/-- Agreement with a stoup jump at top forces the first inhale to be available. -/
theorem avail_of_teq {A B : S.Ty} {Q : Assn I (A :: Γ)}
    {r : CTm T (A :: Γ) (.arr B) .reg} {L : LTyR T.parts Γ (.arr B)} {v : Tm S .pure Γ B}
    (h : TEqAt L (.inhale A Q r) (.app .stoup v) .top) : Q.Avail :=
  Proofs.avail_of_teq h

/-- Syntactic erasure never checks availability. -/
theorem probe_erase {A : S.Ty} (Q : Assn I (A :: Γ)) :
    (probe T Q).erase = some done :=
  Proofs.probe_erase Q

/-- The immediate return is typed even at a stronger precondition. -/
theorem done_typed (P : CAssn T Γ) :
    CDer Sg 𝓔 Ax (.reg .part (plain T Γ (.arr .unit)) (done.emb T) P 𝓔.inhale) :=
  Proofs.done_typed P

/-- Even without availability, the matched pair is partially typed. -/
theorem probe_typed {A : S.Ty} {Q : Assn I (A :: Γ)}
    (hd : ∀ δ, ((Q.wk (A := .unit)).fam δ).Determinate) :
    CDer Sg 𝓔 Ax (.reg .part (plain T Γ (.arr .unit)) (probe T Q) .top
      (𝓔.seq 𝓔.inhale (𝓔.seq 𝓔.exhale 𝓔.inhale))) :=
  Proofs.probe_typed hd

/-- In the standard inner calculus availability is necessary and sufficient here. -/
theorem probe_iff {Γ : Ctx Std.sig} {A : Std.sig.Ty} {Q : Assn (Std.model 𝔸) (A :: Γ)}
    (hd : ∀ δ, ((Q.wk (A := .unit)).fam δ).Determinate) :
    CDer (Std.specs 𝔸) (Std.eff 𝔸) (Std.ax 𝔸)
      (.eqReg false (plain (Std.thr 𝔸) Γ (.arr .unit)) (probe (Std.thr 𝔸) Q)
        (done.emb (Std.thr 𝔸)) .top) ↔ Q.Avail :=
  Proofs.probe_iff hd

/-- Inhaling false cannot be erased by any inner equation in the standard model. -/
theorem blocked_not_equal :
    ¬ CDer (Std.specs ℕ) (Std.eff ℕ) (Std.ax ℕ)
      (.eqReg false (plain (Std.thr ℕ) [] (.arr .unit)) (probe (Std.thr ℕ) (A := .unit) .bot)
        (done.emb (Std.thr ℕ)) .top) :=
  Proofs.blocked_not_equal

/-- Determinacy also holds at false, so the negative test has two typed sides. -/
theorem bot_determinate {A : S.Ty} (δ : I.env (A :: Γ)) :
    (((Assn.bot : Assn I (A :: Γ)).wk (A := .unit)).fam δ).Determinate :=
  fun _ _ _ _ _ _ _ _ _ h _ => h.elim

/-- Carry a common resource through the threaded proof, then change the exit refinement. -/
theorem Conway.framed_reg (fp : FreePre Sg) {r s : Reg S Γ l} (he : Conway r s)
    {L : LTyR T.parts Γ l} {P : CAssn T Γ} (F : CAssn T Γ) (hin : P.Entails (Assn.top.star F))
    (hout : ∀ γ e, (Assn.top.star F).sat γ ⊆ L.at γ e) :
    CDer Sg 𝓔 Ax (.eqReg b L (r.emb T) (s.emb T) P) :=
  Sequential.Proofs.conway_framed_reg fp he F hin hout

/-- Carry a common resource through the threaded proof, then change the exit refinement. -/
theorem Conway.framed_lab (fp : FreePre Sg) {t u : Lbl S Γ l k} (he : Conway t u)
    {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k} (F : CAssn T Γ)
    (hin : ∀ γ e, M.at γ e ⊆ (Assn.top.star F).sat γ)
    (hout : ∀ γ e, (Assn.top.star F).sat γ ⊆ L.at γ e) :
    CDer Sg 𝓔 Ax (.eqLab b L (t.emb T) (u.emb T) M) :=
  Sequential.Proofs.conway_framed_lab fp he F hin hout

/-! ## The sequential calculus with fix-simulation -/

namespace Sequential

variable {E : EffAlg I}

/-- Real code embeds naturally under renaming. -/
theorem embed_ren {Δ : Ctx S} (u : LTm S Γ l p) (ρ : Ren Γ Δ) :
    embed I (u.ren ρ) = (embed I u).ren ρ :=
  Proofs.embed_ren u ρ

/-- The sequential embedding respects simultaneous value substitution. -/
theorem embed_subst {Δ : Ctx S} (u : LTm S Γ l p) (σ : Subst Γ Δ) :
    embed I (u.subst σ) = (embed I u).subst σ :=
  Proofs.embed_subst u σ

/-- The sequential embedding respects substitution for the stoup. -/
theorem embed_ssubst (u : LTm S Γ l p) (t : Lbl S Γ k l) :
    embed I (u.ssubst t) = (embed I u).ssubst (embed I t) :=
  Proofs.embed_ssubst u t

/-- Erasure retracts the inclusion of real code. -/
theorem erase_embed (u : LTm S Γ l p) : erase (embed I u) = some u :=
  Proofs.erase_embed u

/-- The sufficient effect conditions have an instance on every model. -/
theorem coarse_grades (I : Model 𝔸 S W) : Grades (coarse I) :=
  Proofs.coarse_grades I

/-- Derive a partial typing for arbitrary real regions. -/
theorem type_reg (fp : FreePre Sg) (g : Grades E) (r : Reg S Γ l) :
    Der Sg E (.reg .part (exits I Γ Fx.none l) (embed I r) .top E.inhale) :=
  Proofs.type_reg fp g r

/-- Derive a partial typing for arbitrary real labels. -/
theorem type_lab (fp : FreePre Sg) (g : Grades E) (t : Lbl S Γ l k) :
    Der Sg E (.lab .part (exits I Γ Fx.none l) (embed I t) (exits I Γ Fx.none k)) :=
  Proofs.type_lab fp g t

/-- Pure comparison maps are total and deterministic even with nontrivial specifications. -/
theorem pure_lab (g : Grades E) {t : Lbl S Γ l k} (h : t.Pure) :
    Der Sg E (.lab .tot (exits I Γ Fx.one l) (embed I t) (exits I Γ Fx.one k)) :=
  Proofs.pure_lab g h

/-- One axiom at any common partial region type. -/
theorem ax_reg {L : LTyR I Γ l} {P : Assn I Γ} {r s : Reg S Γ l} {ε ε' : E.E Γ}
    (a : LAx r s) (hr : Der Sg E (.reg .part L (embed I r) P ε))
    (hs : Der Sg E (.reg .part L (embed I s) P ε')) :
    Der Sg E (.eqReg L (embed I r) (embed I s) P) :=
  Proofs.ax_reg a hr hs

/-- One axiom at any common partial label type. -/
theorem ax_lab {L : LTyR I Γ l} {M : LTyR I Γ k} {t u : Lbl S Γ l k}
    (a : LAx t u) (ht : Der Sg E (.lab .part L (embed I t) M))
    (hu : Der Sg E (.lab .part L (embed I u) M)) :
    Der Sg E (.eqLab L (embed I t) (embed I u) M) :=
  Proofs.ax_lab a ht hu

/-- All λ_lab equations, including conditional pure uniformity, lift to trivial refinements. -/
theorem lift (fp : FreePre Sg) (g : Grades E) {u v : LTm S Γ l p} (a : LEqv u v) :
    Der Sg E (judgement E u v) :=
  Proofs.lift fp g a

/-- Value equality in the fixed model already enters through application congruence. -/
theorem choice_equal (E : EffAlg Choice.model) :
    Der Choice.specs E (judgement E Choice.computed Choice.literal) :=
  Proofs.choice_equal E

/-- Nonconservativity in the sequential calculus, without invoking simulation or any axiom. -/
theorem nonconservative :
    Der Choice.specs (coarse Choice.model) (judgement (coarse Choice.model) Choice.computed Choice.literal) ∧
      ¬ LEqv Choice.computed Choice.literal :=
  ⟨choice_equal _, Choice.separate⟩

/-- Lift the full λ_lab theory when the input guarantees a frame accepted at all exits. -/
theorem framed_reg (fp : FreePre Sg) (g : Grades E) {r s : Reg S Γ l} (he : LEqv r s)
    {L : LTyR I Γ l} {P : Assn I Γ} (F : Assn I Γ) (hin : P.Entails (Assn.top.star F))
    (hout : ∀ γ e, (Assn.top.star F).sat γ ⊆ L.at γ e) :
    Der Sg E (.eqReg L (embed I r) (embed I s) P) :=
  Proofs.framed_reg fp g he F hin hout

/-- Lift the full λ_lab theory when the input guarantees a frame accepted at all exits. -/
theorem framed_lab (fp : FreePre Sg) (g : Grades E) {t u : Lbl S Γ l k} (he : LEqv t u)
    {L : LTyR I Γ l} {M : LTyR I Γ k} (F : Assn I Γ)
    (hin : ∀ γ e, M.at γ e ⊆ (Assn.top.star F).sat γ)
    (hout : ∀ γ e, (Assn.top.star F).sat γ ⊆ L.at γ e) :
    Der Sg E (.eqLab L (embed I t) (embed I u) M) :=
  Proofs.framed_lab fp g he F hin hout

section Deletions

variable {L : LTyR I Γ l} {P : Assn I Γ} {r s : RTm I Γ l .reg}

/-- Successful sequential erasure respects simultaneous substitution. -/
theorem erase_subst {Δ : Ctx S} {r : RTm I Γ l p} {u : LTm S Γ l p}
    (h : erase r = some u) (σ : Subst Γ Δ) : erase (r.subst σ) = some (u.subst σ) :=
  Proofs.erase_subst h σ

/-- Successful sequential erasure respects renaming. -/
theorem erase_ren {Δ : Ctx S} {r : RTm I Γ l p} {u : LTm S Γ l p}
    (h : erase r = some u) (ρ : Ren Γ Δ) : erase (r.ren ρ) = some (u.ren ρ) :=
  Proofs.erase_ren h ρ

/-- A deletion preserves successful erasure of its right side. -/
theorem Delete.erases {u : Reg S Γ l} (h : Delete Sg E L r s P) (he : erase s = some u) :
    erase r = some u :=
  Proofs.delete_erase h he

/-- Each local deletion is a derivable equation when both sides type. -/
theorem Delete.der {ε ε' : E.E Γ} (h : Delete Sg E L r s P) (hr : Der Sg E (.reg .part L r P ε))
    (hs : Der Sg E (.reg .part L s P ε')) : Der Sg E (.eqReg L r s P) :=
  Proofs.delete_der h hr hs

/-- A recursive certificate computes the erasure and proves equality to its embedding. -/
theorem Eliminates.sound {t : RTm I Γ l p} {u : LTm S Γ l p} {M : Result I Γ p}
    (h : Eliminates Sg E L t u M) : erase t = some u ∧ Der Sg E (comparison E L t u M) :=
  Proofs.eliminates h

end Deletions

/-- Agreement with immediate return forces determinately exhaled resources to be unique. -/
theorem exact_of_agree (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {Q : Assn I Γ} (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : AgreeReg (RTm.havoc Q (embed I done)) (embed I done) (Q.star .emp)) :
    ∀ γ, (Q.sat γ).Subsingleton :=
  Proofs.exact_of_agree hE hI hW hd h

/-- With the soundness hypotheses and two typings, strict exactness characterizes deletion. -/
theorem havoc_iff (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hW' : NomSepAlg.W2 𝔸 W)
    (sp : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (ax : ∀ {Δ k} (L : LTyR I Δ k) r s P, Sg.ax L r s P → EqReg L r s P)
    {Q : Assn I Γ} (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    {L : LTyR I Γ (.arr .unit)} {ε δ : E.E Γ}
    (hr : Der Sg E (.reg .part L (RTm.havoc Q (embed I done)) (Q.star .emp) ε))
    (hs : Der Sg E (.reg .part L (embed I done) (Q.star .emp) δ)) :
    Der Sg E (.eqReg L (RTm.havoc Q (embed I done)) (embed I done) (Q.star .emp)) ↔
      ∀ γ, (Q.sat γ).Subsingleton :=
  Proofs.havoc_iff hE hI hW hW' sp ax hd hr hs

/-- Syntactic erasure of a havoc succeeds independently of exactness. -/
theorem havoc_erase (Q : Assn I Γ) (r : Reg S Γ l) :
    erase (RTm.havoc Q (embed I r)) = some r :=
  Proofs.havoc_erase Q r

/-- A trivial exit admits the immediate return. -/
theorem done_typed (P : Assn I Γ) :
    Der Sg (coarse I) (.reg .part (exits I Γ Fx.none (.arr .unit)) (embed I done) P Fx.none) :=
  Proofs.done_typed P

/-- Determinate exhale suffices for typing the probe. -/
theorem havoc_typed {Q : Assn I Γ} (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    Der Sg (coarse I) (.reg .part (exits I Γ Fx.none (.arr .unit))
      (RTm.havoc Q (embed I done)) (Q.star .emp) Fx.none) :=
  Proofs.havoc_typed hd

/-- For the standard heap, the two typings and soundness hypotheses are automatic. -/
theorem std_havoc_iff {Γ : Ctx Std.sig} {Q : Assn (Std.model 𝔸) Γ}
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    Der (Std.specs 𝔸) (coarse (Std.model 𝔸))
      (.eqReg (exits (Std.model 𝔸) Γ Fx.none (.arr .unit))
        (RTm.havoc Q (embed _ done)) (embed _ done) (Q.star .emp)) ↔
      ∀ γ, (Q.sat γ).Subsingleton :=
  Proofs.std_havoc_iff hd

/-- One cell with unspecified contents gives a determinate exhale. -/
theorem cell_determinate {Γ : Ctx Std.sig} (v : Tm Std.sig .pure Γ (.base .loc))
    (γ : (Std.model 𝔸).env Γ) :
    (((Std.ptAny v).wk (A := .unit)).fam γ).Determinate :=
  Proofs.cell_determinate v γ

/-- An unspecified cell can be refilled differently. Its havoc is not erasable. -/
theorem cell_not_equal :
    let I := Std.model ℕ
    let Q : Assn I [.base .loc] := Std.ptAny (.var .z)
    ¬ Der (Std.specs ℕ) (coarse I) (.eqReg (exits I _ Fx.none (.arr .unit))
      (RTm.havoc Q (embed I done)) (embed I done) (Q.star .emp)) :=
  Proofs.cell_not_equal

end Sequential

namespace Uniformity

/-- Basic machine and separation hypotheses all hold in the counterexample. -/
theorem machine :
    model.mach.Equivariant ∧ model.mach.NoInvent ∧
    (∀ a, model.mach.LocalAct a) ∧ NomSepAlg.W1 ℕ PUnit ∧ NomSepAlg.W2 ℕ PUnit :=
  Proofs.machine

theorem valid (f : Choice.sig.EOp) : (specs.sp f).Valid (specs.fresh f) := Proofs.valid f

theorem free : FreePre specs := Proofs.free

theorem effects : Nonempty (CEffAlg threads) := Proofs.effects

/-- λ_lab proves equality by uniformity with a pure projection. -/
theorem equal_lab : LEqv one two := Proofs.equal_lab

/-- Both closed loops have exactly the same partial type, even the same effect. -/
theorem typed (E : CEffAlg threads) :
    ∃ ε, CDer specs E noAx (.reg .part .top (one.emb threads) .top ε) ∧
         CDer specs E noAx (.reg .part .top (two.emb threads) .top ε) :=
  Proofs.typed E

/-- Both closed loops admit every input assertion at the same effect. -/
theorem typed_at (E : CEffAlg threads) (P : CAssn threads []) :
    ∃ ε, CDer specs E noAx (.reg .part .top (one.emb threads) P ε) ∧
         CDer specs E noAx (.reg .part .top (two.emb threads) P ε) := by
  obtain ⟨ε, h, k⟩ := typed E
  exact ⟨ε, .conseq _ h (fun _ _ _ => trivial), .conseq _ k (fun _ _ _ => trivial)⟩

/-- In the pinned inner calculus the dead-component equation holds exactly at false inputs. -/
theorem equation_iff (E : CEffAlg threads) (P : CAssn threads []) :
    CDer specs E noAx (.eqReg false .top (one.emb threads) (two.emb threads) P) ↔
      P.Entails .bot :=
  Proofs.equation_iff E P

/-- One application of the proposed rule suffices, with a pinned proof of its square. -/
theorem enabled (E : CEffAlg threads) (P : CAssn threads []) :
    ConcurrentSyntax.Der specs E noAx true
      (.eqReg false .top (one.emb threads) (two.emb threads) P) :=
  Proofs.enabled E P

/-- Exact effect of the uniformity switch in the shared extension (thread laws remain disabled). -/
theorem extension_iff (E : CEffAlg threads) (P : CAssn threads []) (b : Bool) :
    ConcurrentSyntax.Der specs E noAx b (.eqReg false .top (one.emb threads) (two.emb threads) P)
      ↔ b = true ∨ P.Entails .bot := by
  cases b
  · simpa [ConcurrentSyntax.disabled_iff] using equation_iff E P
  · exact ⟨fun _ => .inl rfl, fun _ => enabled E P⟩

/-- Negative answer to S8 in the pinned inner calculus. All its rules are available. -/
theorem separate (E : CEffAlg threads) :
    ¬ CDer specs E noAx (.eqReg false .top (one.emb threads) (two.emb threads) .top) :=
  Proofs.separate E

/-- The pure uniformity rule is independent of the other pinned λ_lab rules. -/
theorem independent : ¬ Conway one two := by
  obtain ⟨E⟩ := effects
  exact fun h => separate E (Conway.cder (𝓔 := E) (Ax := noAx) (b := false) free h)

/-- Sequential simulation proves exactly the equation separated by the inner rules. -/
theorem sequential :
    Der specs (Sequential.coarse model) (Sequential.judgement (Sequential.coarse model) one two) :=
  Sequential.lift free (Sequential.coarse_grades model) equal_lab

/-- Neither theory contains the other on closed real regions in a single fixed model. -/
theorem incomparable (E : CEffAlg threads) :
    (¬ ∀ {l} (u v : Reg Choice.sig [] l), LEqv u v →
      CEq specs E noAx false (plainEq threads u v)) ∧
    (¬ ∀ {l} (u v : Reg Choice.sig [] l), CEq specs E noAx false (plainEq threads u v) →
      LEqv u v) :=
  ⟨fun h => separate E (h one two equal_lab),
    fun h => Choice.separate (h _ _ (Proofs.jumps E).toCDer)⟩

end Uniformity

end SSA.Conservativity
