module

public import Silmaril.SSA.Conservativity.Choice
public import Silmaril.SSA.Conservativity.Ghosts
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqAt.Thms
import Silmaril.Proofs.SSA.Conservativity.Annotated
import Silmaril.Proofs.SSA.Conservativity.Availability
import Silmaril.Proofs.SSA.Conservativity.Choice
import Silmaril.Proofs.SSA.Conservativity.Conway
import Silmaril.Proofs.SSA.Conservativity.Erase
import Silmaril.Proofs.SSA.Conservativity.Reflection
import Silmaril.Proofs.SSA.Conservativity.Typing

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
  Proofs.erase_subst h σ

/-- Successful erasure commutes with renaming. -/
theorem erase_ren {Δ : Ctx S} {r : CTm T Γ l p} {u : LTm S Γ l p}
    (h : r.erase = some u) (ρ : Ren Γ Δ) : (r.ren ρ).erase = some (u.ren ρ) :=
  Proofs.erase_ren h ρ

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

end SSA.Conservativity
