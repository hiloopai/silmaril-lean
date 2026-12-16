module

public import Silmaril.SSA.ThreadS7.Defs
public import Silmaril.SSA.ConcurrentSyntax.Thms
public import Silmaril.SSA.OuterSoundness.Thms
import Silmaril.Proofs.SSA.ThreadS7.Inner
import Silmaril.Proofs.SSA.ThreadS7.Labels
import Silmaril.Proofs.SSA.ThreadS7.Handles
import Silmaril.Proofs.SSA.ThreadS7.Delay
import Silmaril.Proofs.SSA.ThreadS7.Fresh
import Silmaril.Proofs.SSA.ThreadS7.Names
import Silmaril.Proofs.SSA.ThreadS7.Availability
import Silmaril.Proofs.SSA.ThreadS7.Cells
import Silmaril.Proofs.SSA.ThreadS7.Actions
import Silmaril.Proofs.SSA.ThreadS7.Values
import Silmaril.Proofs.SSA.ThreadS7.Allocation
import Silmaril.Proofs.SSA.ThreadS7.Writes

/-! # Directional preservation in Neel Krishnaswami's threaded SSA

New Silmaril proofs about the pinned *ssa-v2* rules. See
`docs/projects/compilers/ssa-thread-s7.md` for the constructor index
and `NOTICES/KrishnaswamiSSA` for source attribution.
-/

public section
noncomputable section

namespace SSA.ThreadS7

section Inner

open Nom SepAlg Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {A B : S.Ty} {μ : Mode} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {ε : E.E Γ}

/-- For an inner law and a typed left side, finding any typing of
the right side in the desired mode suffices to recover the original
effect. The source and target modes can differ. -/
theorem inner_right_iff {r s : CTm T Γ l .reg} {ν : Mode}
    (law : CLaw E Ax (CDer Sg E Ax) false L r s P)
    (d : CDer Sg E Ax (.reg ν L r P ε)) :
    CDer Sg E Ax (.reg μ L s P ε) ↔ ∃ δ, CDer Sg E Ax (.reg μ L s P δ) :=
  Arguments.inner_right_iff law d

/-- The corresponding rewrite test starting on the right. -/
theorem inner_left_iff {r s : CTm T Γ l .reg} {ν : Mode}
    (law : CLaw E Ax (CDer Sg E Ax) false L r s P)
    (d : CDer Sg E Ax (.reg ν L s P ε)) :
    CDer Sg E Ax (.reg μ L r P ε) ↔ ∃ δ, CDer Sg E Ax (.reg μ L r P δ) :=
  Arguments.inner_left_iff law d

/-- Contract an arrow application with its exact original effect. -/
theorem arrow_beta {r : CTm T (A :: Γ) l .reg} {v : Tm S .pure Γ A}
    (bound : E.WkBound) (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.app (.lam r) v) P ε)) :
    CDer Sg E Ax (.reg μ L (r.subst₁ v) P ε) :=
  Arguments.arrow_beta bound d

/-- The reverse of new-inhale. The body works at every location, hence also at a fresh one. -/
theorem inhale_to_new {r : CTm T (.base I.loc :: Γ) l .reg} (names : Function.Surjective I.ofName)
    (d : CDer Sg E Ax (.reg μ L (.inhale (.base I.loc) Assn.emp r) P ε)) :
    CDer Sg E Ax (.reg μ L (.new r) P ε) :=
  Arguments.inhale_to_new names d

/-- Introduce a fresh name unused by the continuation. -/
theorem new_discard_expand {r : CTm T Γ l .reg}
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r P ε)) :
    CDer Sg E Ax (.reg μ L (.new r.wk) P ε) :=
  Arguments.new_discard_expand d

/-- Exchange two determinate removals under the environment order hypothesis. -/
theorem exhale_exchange {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg} (env : E.LeEnv)
    (hq : ∀ γ, (Q.fam γ).Determinate) (hr : ∀ γ, (R.fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.exhale A Q (.exhale B (R.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.exhale B R (.exhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε) :=
  Arguments.exhale_exchange env hq hr d

/-- Move a fresh binder after an independent, determinate exhale. -/
theorem new_exhale_exchange {Q : Assn I (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (env : E.LeEnv) (hq : ∀ γ, (Q.fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.new (.exhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.exhale A Q (.new (r.ren Ren.swap))) P ε) :=
  Arguments.new_exhale_exchange env hq d

/-- Undo the swap of the removals and recover the original body. -/
theorem exhale_exchange_back {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg} (env : E.LeEnv)
    (hq : ∀ γ, (Q.fam γ).Determinate) (hr : ∀ γ, (R.fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv
      (.reg μ L (.exhale B R (.exhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε)) :
    CDer Sg E Ax (.reg μ L (.exhale A Q (.exhale B (R.ren Ren.wk.lift) r)) P ε) :=
  Arguments.exhale_exchange_back env hq hr d

/-- Reintroduce an available transfer without an environment restriction on the effect order. -/
theorem cancellation_expand {r : CTm T Γ l .reg} {Q : Assn I (A :: Γ)}
    (ha : Q.Avail) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale A Q (.exhale .unit Q.wk r.wk.wk)) P ε) :=
  Arguments.cancellation_expand ha hd d

/-- Factor a havoc typing through a residual frame. The body accepts
*every* compatible refill, which includes the original removed part. -/
theorem havoc_body {Q : Assn I Γ} {r : CTm T Γ l .reg} (env : E.LeEnv)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (CTm.havoc Q r) P ε)) :
    ∃ F, P.Entails ((liftA T Q).star F) ∧
      CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r ((liftA T Q).star F) ε) :=
  Arguments.havoc_body env d

/-- Remove the leading havoc, for S7 typing only. In particular this
contracts both havocIdem and havocAbsorb. -/
theorem havoc_contract {Q : Assn I Γ} {r : CTm T Γ l .reg} (env : E.LeEnv)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (CTm.havoc Q r) P ε)) :
    CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r P ε) :=
  Arguments.havoc_contract env d

/-- A body typed at the whole refill domain admits a havoc prefix. -/
theorem havoc_frame {r : CTm T Γ l .reg} {Q : Assn I Γ} {F : CAssn T Γ}
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (ha : μ = .tot → (Q.wk (A := .unit)).Avail)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r ((liftA T Q).star F) ε)) :
    CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (CTm.havoc Q r) ((liftA T Q).star F)
      (E.seq E.exhale (E.seq E.inhale ε))) :=
  Arguments.havoc_frame hd ha d

/-- Reintroduce a terminating read-only computation whose result is
unused. Read-only invariance carries the original input to the continuation.
Law closure is used for weakening the unrestricted continuation. -/
theorem discard_expand {c : CTm T Γ (.arr A) .reg} {Q : CAssn T (A :: Γ)} {δ : E.E Γ}
    {r : CTm T Γ l .reg} (closed : CLaw.SubstClosed E Ax)
    (child : CDer Sg E Ax (.reg .tot (.arr A Q Fx.one) c P δ)) (ro : E.pred .ro δ)
    (d : CDer Sg E Ax (.reg μ L r P ε)) :
    CDer Sg E Ax (.reg μ L (.slet (.lam r.wk) c) P ε) :=
  Arguments.discard_expand closed child ro d

end Inner

section Labels

open Nom SepAlg Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {A B : S.Ty} {μ : Mode} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {ε : E.E Γ}

open ConcurrentSyntax (dead)

/-- Every threaded label admits a total typing with empty entry domains,
even when it contains feedback. No uniform bound on live inputs follows. -/
theorem dead_total (t : CTm T Γ l (.lab k)) : CDer Sg E Ax (.lab .tot L t (dead T Γ k)) :=
  Arguments.dead_total t

/-- The discarded branch needs no typing premise, in either mode. -/
theorem and_beta1_expand {m : S.LTy} {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (s : CTm T Γ l (.lab m)) (d : CDer Sg E Ax (.lab μ L t M)) :
    CDer Sg E Ax (.lab μ L (.fst (.pair t s)) M) :=
  Arguments.and_beta1_expand s d

/-- Introduce an arbitrary first branch while projecting the second. -/
theorem and_beta2_expand {m : S.LTy} {t : CTm T Γ l (.lab k)} {M : LTyR T.parts Γ k}
    (s : CTm T Γ l (.lab m)) (d : CDer Sg E Ax (.lab μ L t M)) :
    CDer Sg E Ax (.lab μ L (.snd (.pair s t)) M) :=
  Arguments.and_beta2_expand s d

/-- Either endpoint of top η is typable at every refinement of top. -/
theorem top_any (t : CTm T Γ l (.lab .top)) (M : LTyR T.parts Γ .top) :
    CDer Sg E Ax (.lab μ L t M) :=
  Arguments.top_any t M

/-- Arrow contraction at an arbitrary domain, including bottom, in either mode. -/
theorem arrow_contract {t : CTm T Γ l (.lab (.arr A))} {Q : CAssn T (A :: Γ)} {φ : Fx}
    (d : CDerOn Sg E Ax CRule.NoRoInv (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A Q φ))) :
    CDer Sg E Ax (.lab μ L t (.arr A Q φ)) :=
  Arguments.arrow_contract d

/-- Expansion without a representing effect for the requested predicates.
The input may use read-only invariance. -/
theorem arrow_expand {t : CTm T Γ l (.lab (.arr A))} {Q : CAssn T (A :: Γ)} {φ : Fx}
    (d : CDerOn Sg E Ax CRule.NoEqEffect (.lab μ L t (.arr A Q φ))) :
    CDer Sg E Ax (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A Q φ)) :=
  Arguments.arrow_expand d

/-- Unfold a loop while retaining the typing mode, even for measured
total feedback. The full entry refinement is unchanged. -/
theorem fix_beta {m : S.LTy} {s : CTm T Γ l (.lab m)} {t : CTm T Γ (.prod m k) (.lab k)}
    {M : LTyR T.parts Γ k} (closed : CLaw.SubstClosed E Ax)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.lab μ L (.fix s t) M)) :
    CDer Sg E Ax (.lab μ L (t.ssubst (.pair s (.fix s t))) M) :=
  Arguments.fix_beta closed d

end Labels

section Handles

open Nom SepAlg Ref SSA.Std
open DeterministicRule (unitExit)
open OuterSoundness (whole roundTrip)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy}
  {μ : Mode} {L : LTyR (thr 𝔸).parts Γ l} {P : CAssn (thr 𝔸) Γ} {ε : Fx}
  {v w : Tm sig .pure Γ (.base .tid)} {r : CTm (thr 𝔸) Γ l .reg}

/-- No derivation can start with a join on a missing handle, even through effect transfer. -/
theorem join_requires (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.join v r) P ε))
    {γ : (model 𝔸).env Γ} {q : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml} (h : q ∈ P.sat γ) :
    q.1.2.1.val ((model 𝔸).val v γ) ≠ none :=
  Arguments.join_requires d h

/-- Detach also needs the handle at the start. -/
theorem detach_requires (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.detach v r) P ε))
    {γ : (model 𝔸).env Γ} {q : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml} (h : q ∈ P.sat γ) :
    q.1.2.1.val ((model 𝔸).val v γ) ≠ none :=
  Arguments.detach_requires d h

/-- The first join returns the second handle. Exchanging the joins loses
typability at every grade, even if total mode is weakened to partial. -/
theorem join_join_fails (γ : (model 𝔸).env Γ) (ne : (model 𝔸).val w γ ≠ (model 𝔸).val v γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.join v (.join w (CTm.retUnit (thr 𝔸) Γ))) (input v w) Fx.none) ∧
    ∀ μ δ, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ)
      (.join w (.join v (CTm.retUnit (thr 𝔸) Γ))) (input v w) δ) :=
  Arguments.join_join_fails γ ne

/-- Moving a detach to the left of the join returning its handle fails.
This is right-to-left in the pinned `detachJoin` constructor. -/
theorem detach_join_back_fails (γ : (model 𝔸).env Γ) (ne : (model 𝔸).val w γ ≠ (model 𝔸).val v γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.join v (.detach w (CTm.retUnit (thr 𝔸) Γ))) (input v w) Fx.none) ∧
    ∀ μ δ, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ)
      (.detach w (.join v (CTm.retUnit (thr 𝔸) Γ))) (input v w) δ) :=
  Arguments.detach_join_back_fails γ ne

/-- A whole lock can protect a detachable handle. Neither acquisition
nor destruction can be moved after the detach. -/
theorem protected_handle (a : Tm sig .pure Γ (.base .lck)) (w : Tm sig .pure Γ (.base .tid))
    (γ : (model 𝔸).env Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.acquire a (.detach w (CTm.retUnit (thr 𝔸) Γ))) (whole a (relay w)) Fx.none) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.destroy a (.detach w (CTm.retUnit (thr 𝔸) Γ))) (whole a (relay w)) Fx.nbOnly) ∧
    ∀ μ δ s, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ)
      (.detach w s) (whole a (relay w)) δ) :=
  Arguments.protected_handle a w γ

/-- The first acquisition supplies the second lock, at a strictly
lower level. Reversing the order even in partial mode loses ownership. -/
theorem acquire_acquire_fails (a b : Tm sig .pure Γ (.base .lck)) (γ : (model 𝔸).env Γ)
    (ne : (model 𝔸).val b γ ≠ (model 𝔸).val a γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.acquire a (.acquire b (CTm.retUnit (thr 𝔸) Γ))) (whole a (nestedLock b)) Fx.none) ∧
    ∀ μ δ, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ)
      (.acquire b (.acquire a (CTm.retUnit (thr 𝔸) Γ))) (whole a (nestedLock b)) δ) :=
  Arguments.acquire_acquire_fails a b γ ne

/-- Admit a whole-lock round trip where the level is new to the lockset.
In total mode it must also respect the caller's level bounds. -/
theorem acquire_release_expand {a : Tm sig .pure Γ (.base .lck)} {R : FmlIn (thr 𝔸) Γ}
    {m : WithTop ℕ} {O : Finset ℕ} {F : CAssn (thr 𝔸) Γ}
    (fresh : R.lv ∉ O) (level : μ = .tot → Below R.lv m O)
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L r
      (((Ref.obsA (thr 𝔸) Γ m O).star (lockA 1 one_pos (le_refl 1) a R)).star F) ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.acquire a (.release a r))
      (((Ref.obsA (thr 𝔸) Γ m O).star (lockA 1 one_pos (le_refl 1) a R)).star F) Fx.none) :=
  Arguments.acquire_release_expand fresh level d

/-- S7 grade classification for the S11 witness. In either mode the
expanded return admits exactly the grades promising no predicate. -/
theorem round_trip_iff (a : Tm sig .pure Γ (.base .lck)) (R : FmlIn (thr 𝔸) Γ) (γ : (model 𝔸).env Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ) (roundTrip a) (whole a R) ε) ↔
      Fx.none.le ε :=
  Arguments.round_trip_iff a R γ

/-- Inserting a lock allocation and destruction is possible when the
caller supplies the protected resource. The prefix promises only nb. -/
theorem newlock_destroy_expand {R : FmlIn (thr 𝔸) Γ} {F : CAssn (thr 𝔸) Γ}
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L r (R.assn.star F) ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.newlock R (.destroy (.var .z) r.wk))
      (R.assn.star F) (Fx.nbOnly.both ε)) :=
  Arguments.newlock_destroy_expand d

/-- Even a precise invariant can be absent. On empty input the return
is total, while no newlock with this invariant can type. -/
theorem newlock_destroy_fails (w : Tm sig .pure Γ (.base .tid)) (γ : (model 𝔸).env Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (CTm.retUnit (thr 𝔸) Γ) .emp Fx.one) ∧
    ∀ μ δ s, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ)
      (.newlock (relay w) s) .emp δ) :=
  Arguments.newlock_destroy_fails w γ

/-- The unit return meets the local, total child requirement of fork-first
for any unchanged transfer formula. -/
theorem return_child (Q : FmlIn (thr 𝔸) Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .tot (.arr .unit ((Ref.obsA (thr 𝔸) (.unit :: Γ) Q.lv ∅).star Q.wk.assn) Fx.one)
        (CTm.retUnit (thr 𝔸) Γ) ((Ref.obsA (thr 𝔸) Γ Q.lv ∅).star Q.assn) Fx.one) :=
  Arguments.return_child Q

/-- Both serial right sides of fork-join and fork-first are total.
Neither expansion with the specified transfer can start. -/
theorem fork_expansions_fail (w : Tm sig .pure Γ (.base .tid)) (γ : (model 𝔸).env Γ) :
    let c := CTm.retUnit (thr 𝔸) Γ
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.slet (.lam c.wk) c) .emp Fx.one) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ)
      (.slet (.lam (CTm.wk (.slet (.lam c.wk) c))) c) .emp Fx.one) ∧
    ∀ μ δ s, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (unitExit (thr 𝔸) Γ)
      (.fork (relay w) (relay w) c s) .emp δ) :=
  Arguments.fork_expansions_fail w γ

/-- Contracting a whole-lock trip can fail even with an inhabited
input and an inhabited, precise invariant. The invariant and the
frame demand the same cell. The post-acquire domain is impossible. -/
theorem acquire_release_contract_fails (a : Tm sig .pure Γ (.base .lck))
    (x : Tm sig .pure Γ (.base .loc)) (γ : (model 𝔸).env Γ) :
    let R := (BodyIn.pt (𝔸 := 𝔸) x (numT 0)).fml 0
    let P := ((Ref.obsA (thr 𝔸) Γ ⊤ ∅).star (lockA 1 one_pos (le_refl 1) a R)).star R.assn
    let L := LTyR.arr (I := (thr 𝔸).parts) (Γ := Γ) .unit .bot Fx.one
    (P.sat γ).Nonempty ∧ (R.assn.sat γ).Nonempty ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L (roundTrip a) P Fx.none) ∧
    ∀ μ ε, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (CTm.retUnit (thr 𝔸) Γ) P ε) :=
  Arguments.acquire_release_contract_fails a x γ

/-- A level-zero caller can return with a whole lock but cannot add
an acquisition in total mode, even if all guarantees are dropped. -/
theorem acquire_release_total_fails (a : Tm sig .pure Γ (.base .lck)) (γ : (model 𝔸).env Γ) :
    let R := BodyIn.emp.fml (𝔸 := 𝔸) (Γ := Γ) 0
    let P := ((Ref.obsA (thr 𝔸) Γ 0 ∅).star (lockA 1 one_pos (le_refl 1) a R)).star .emp
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ) (CTm.retUnit (thr 𝔸) Γ) P Fx.one) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part (unitExit (thr 𝔸) Γ) (roundTrip a) P Fx.none) ∧
    ∀ ε, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ) (roundTrip a) P ε) :=
  Arguments.acquire_release_total_fails a γ

/-- The fork supplies its child with a level token. In partial mode
the parent needs none to join, but the serial acquisition requires one. -/
theorem fork_join_contract_fails (a : Tm sig .pure Γ (.base .lck)) (γ : (model 𝔸).env Γ) :
    let Q := nestedLock (𝔸 := 𝔸) a
    let r := CTm.retUnit (thr 𝔸) Γ
    let L := unitExit (thr 𝔸) Γ
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L (.fork Q Q (roundTrip a) (.join (.var .z) r.wk)) Q.assn Fx.none) ∧
    ∀ μ ε, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.slet (.lam r.wk) (roundTrip a)) Q.assn ε) :=
  Arguments.fork_join_contract_fails a γ

end Handles

section Delay

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy}
  {Sg : Specs (model 𝔸)} {Ax : CAx (thr 𝔸)} {μ : Mode}
  {L : LTyR (thr 𝔸).parts Γ l} {P : CAssn (thr 𝔸) Γ} {ε : Fx}
  {v : Tm sig .pure Γ (.base .tid)} {s t : CTm (thr 𝔸) Γ l .reg}

/-- Postpone a detach past any of the seven prefixes at the original
mode, grade and rule selection. Only the left endpoint is needed. -/
theorem delay (i : Delay v s t) (d : CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L (.detach v s) P ε)) :
    CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L t P ε) :=
  Arguments.delay i d

/-- The exchange is precisely a permitted pinned outer law. -/
theorem delay_law (i : Delay v s t) :
    CLaw (eff 𝔸) Ax (CDer Sg (eff 𝔸) Ax) true L (.detach v s) t P :=
  Arguments.delay_law i

/-- A single typing also suffices to derive the outer equation. -/
theorem delay_eq (i : Delay v s t) (d : CDerOn Sg (eff 𝔸) Ax CRule.NoRoInv (.reg μ L (.detach v s) P ε)) :
    CDer Sg (eff 𝔸) Ax (.eqReg true L (.detach v s) t P) :=
  Arguments.delay_eq i d

end Delay

section Fresh

open Nom SepAlg Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {A B : S.Ty} {μ : Mode} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {ε : E.E Γ}

/-- Even read-only invariance and inner effect transfer cannot discard
a witness of the empty assertion from this direct exit. -/
theorem inhale_jump_requires {φ : Fx} {H : CAssn T (A :: Γ)}
    (d : CDer Sg E Ax (.reg μ (.arr A H φ) (.inhale A Assn.emp (.app .stoup (.var .z))) P ε)) :
    P.wk.Entails H :=
  Arguments.inhale_jump_requires d

/-- A name already in the environment separates new from empty inhale
at a fresh exit. Under surjectivity of ofName this instantiates newInhale.
Both endpoint tests range over the complete pinned rule set. -/
theorem new_inhale_fails (γ : T.parts.env Γ) (a : T.parts.ty (.base I.loc))
    (overlap : ¬ Disjoint (supp (𝔸 := 𝔸) a) (supp γ)) :
    CDer Sg E Ax (.reg .tot (.arr (.base I.loc) Assn.fresh Fx.one)
      (.new (.app .stoup (.var .z))) (.top : CAssn T Γ) (E.seq E.new E.one)) ∧
    ∀ μ δ, ¬ CDer Sg E Ax (.reg μ (.arr (.base I.loc) Assn.fresh Fx.one)
      (.inhale (.base I.loc) Assn.emp (.app .stoup (.var .z))) (.top : CAssn T Γ) δ) :=
  Arguments.new_inhale_fails γ a overlap

end Fresh

section Names

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

/-- Moving a fresh binder before an independent empty inhale loses
the guarantee that the two names differ, even in a closed context. -/
theorem new_comm_inhale_back_fails (γ : (model 𝔸).env Γ) :
    let L := apartExit (𝔸 := 𝔸) Γ
    let r : CTm (thr 𝔸) (.base .loc :: .base .loc :: Γ) (.arr (.prod (.base .loc) (.base .loc))) .reg :=
      .app .stoup (.pair (.var (.s .z)) (.var .z))
    let s := CTm.new (.inhale (.base SBase.loc) Assn.emp r)
    let t := CTm.inhale (.base SBase.loc) Assn.emp (.new (r.ren Ren.swap))
    CLaw (eff 𝔸) (ax 𝔸) (CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)) false L s t .emp ∧
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg .tot L t .emp Fx.none) ∧
    ∀ μ ε, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L s .emp ε) :=
  Arguments.new_comm_inhale_back_fails γ

end Names

section Availability

open Nom SepAlg Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {A B : S.Ty} {μ : Mode} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {ε : E.E Γ}

/-- Exchange independent inhales in either mode. No external availability
proof is required, even for an empty context sort or impossible input. -/
theorem swap_inhales {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg}
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.inhale A Q (.inhale B (R.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale B R (.inhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε) :=
  Arguments.swap_inhales d

/-- Undo the exchange at exactly the old mode and grade. -/
theorem unswap_inhales {Q : Assn I (A :: Γ)} {R : Assn I (B :: Γ)}
    {r : CTm T (B :: A :: Γ) l .reg}
    (d : CDerOn Sg E Ax CRule.NoRoInv
      (.reg μ L (.inhale B R (.inhale A (Q.ren Ren.wk.lift) (r.ren Ren.swap))) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale A Q (.inhale B (R.ren Ren.wk.lift) r)) P ε) :=
  Arguments.unswap_inhales d

/-- Move a fresh binder after an independent inhale, inferring availability. -/
theorem delay_new {Q : Assn I (A :: Γ)} {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (.new (.inhale A (Q.ren Ren.wk.lift) r)) P ε)) :
    CDer Sg E Ax (.reg μ L (.inhale A Q (.new (r.ren Ren.swap))) P ε) :=
  Arguments.delay_new d

/-- A fresh binder does not localize the total availability check in
the pinned rules. One inhabited input forces global availability. -/
theorem fresh_inhale_requires {Q : Assn I (A :: .base I.loc :: Γ)}
    {r : CTm T (A :: .base I.loc :: Γ) l .reg}
    (d : CDer Sg E Ax (.reg .tot L (.new (.inhale A Q r)) P ε))
    (h : ∃ γ, (P.sat γ).Nonempty) : Q.Avail :=
  Arguments.fresh_inhale_requires d h

/-- Exact criterion for expanding a fresh cancellation at the original
grade. The condition also follows from a typing at *any* grade. -/
theorem fresh_cancellation_iff {r : CTm T Γ l .reg} {Q : Assn I (A :: .base I.loc :: Γ)}
    (ha : Q.AvailNu) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L r P ε)) :
    CDer Sg E Ax (.reg μ L (.new (.inhale A Q (.exhale .unit Q.wk r.wk.wk.wk))) P ε) ↔
      (μ = .tot → (∃ γ, (P.sat γ).Nonempty) → Q.Avail) :=
  Arguments.fresh_cancellation_iff ha hd d

/-- Necessary even for unrestricted typings at an arbitrary grade. -/
theorem havoc_requires {Q : Assn I Γ} {r : CTm T Γ l .reg}
    (d : CDer Sg E Ax (.reg μ L (CTm.havoc Q r) P ε)) :
    P.Entails ((liftA T Q).star .top) ∧
      (μ = .tot → (∃ γ, (P.sat γ).Nonempty) → (Q.wk (A := .unit)).Avail) :=
  Arguments.havoc_requires d

/-- Expand havoc-absorb exactly when the stronger removal is supplied
and, at a live total input, its refill is globally available. -/
theorem havoc_absorb_iff {r : CTm T Γ l .reg} {Q Q' : Assn I Γ} (env : E.LeEnv)
    (ent : Q'.Entails Q) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (CTm.havoc Q r) P ε)) :
    CDer Sg E Ax (.reg μ L (CTm.havoc Q' (CTm.havoc Q r)) P ε) ↔
      P.Entails ((liftA T Q').star .top) ∧
        (μ = .tot → (∃ γ, (P.sat γ).Nonempty) → (Q'.wk (A := .unit)).Avail) :=
  Arguments.havoc_absorb_iff env ent hd d

/-- Repetition needs no extra availability proof. -/
theorem havoc_idem_expand {r : CTm T Γ l .reg} {Q : Assn I Γ} (env : E.LeEnv)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (d : CDerOn Sg E Ax CRule.NoRoInv (.reg μ L (CTm.havoc Q r) P ε)) :
    CDer Sg E Ax (.reg μ L (CTm.havoc Q (CTm.havoc Q r)) P ε) :=
  Arguments.havoc_idem_expand env hd d

end Availability

section Cells

open Nom SepAlg Ref SSA.Std
open DeterministicRule (unitExit)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

/-- A precise cell at a fresh name can be introduced and removed in
partial mode at the return grade. Total mode fails at every grade. -/
theorem fresh_cell (v : Tm sig .pure Γ (.base .val)) (γ : (model 𝔸).env Γ) :
    let Q := (pt (𝔸 := 𝔸) (.var .z) v.wk).wk (A := .unit)
    let c := CTm.retUnit (thr 𝔸) Γ
    let s := CTm.new (.inhale .unit Q (.exhale .unit Q.wk c.wk.wk.wk))
    Q.AvailNu ∧ (∀ δ, ((Q.wk (A := .unit)).fam δ).Determinate) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ) c .emp Fx.one) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part (unitExit (thr 𝔸) Γ) s .emp Fx.one) ∧
    ∀ ε, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (unitExit (thr 𝔸) Γ) s .emp ε) :=
  Arguments.fresh_cell v γ

/-- Entailment of the weaker footprint is insufficient for reverse
absorption. Bottom entails emp but cannot be removed from a live input. -/
theorem havoc_absorb_fails (γ : (model 𝔸).env Γ) :
    let c := CTm.havoc .emp (CTm.retUnit (thr 𝔸) Γ)
    let L := unitExit (thr 𝔸) Γ
    CLaw (eff 𝔸) (ax 𝔸) (CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)) false L (CTm.havoc .bot c) c .emp ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L c .emp Fx.none) ∧
    ∀ μ ε, ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (CTm.havoc .bot c) .emp ε) :=
  Arguments.havoc_absorb_fails γ

end Cells

section Actions

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy}
  {μ : Mode} {L : LTyR (thr 𝔸).parts Γ l} {P : CAssn (thr 𝔸) Γ} {ε : Fx}

/-- A standard read and observation of the cell have identical typings,
including both modes, the exact grade and arbitrary threaded continuations. -/
theorem read_observe_iff (a : Tm sig .pure Γ (.base .loc)) (r : CTm (thr 𝔸) (.base .val :: Γ) l .reg) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.op SEOp.read a r) P ε) ↔
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.observe (.base .val) (pt a.wk (.var .z)) r) P ε) :=
  Arguments.read_observe_iff a r

/-- Standard free and determinate removal of a cell have identical
typings. The unit result may be used by the continuation. -/
theorem free_exhale_iff (a : Tm sig .pure Γ (.base .loc)) (r : CTm (thr 𝔸) (.unit :: Γ) l .reg) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.op SEOp.free a r) P ε) ↔
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.exhale .unit (ptAny a).wk r) P ε) :=
  Arguments.free_exhale_iff a r

/-- Read and observation can also be exchanged while keeping the S6 rule selection. -/
theorem read_observe_on (a : Tm sig .pure Γ (.base .loc)) (r : CTm (thr 𝔸) (.base .val :: Γ) l .reg) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.read a r) P ε) ↔
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.observe (.base .val) (pt a.wk (.var .z)) r) P ε) :=
  Arguments.read_observe_on a r

/-- The S6 rule selection suffices for both directions of free-exhale. -/
theorem free_exhale_on (a : Tm sig .pure Γ (.base .loc)) (r : CTm (thr 𝔸) (.unit :: Γ) l .reg) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.free a r) P ε) ↔
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.exhale .unit (ptAny a).wk r) P ε) :=
  Arguments.free_exhale_on a r

/-- A justified read folds to a value substitution without losing the S6 restrictions. -/
theorem read_contract {a : Tm sig .pure Γ (.base .loc)} {w : Tm sig .pure Γ (.base .val)}
    {r : CTm (thr 𝔸) (.base .val :: Γ) l .reg} (owns : P.Entails ((liftA (thr 𝔸) (pt a w)).star .top))
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.read a r) P ε)) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (r.subst₁ w) P ε) :=
  Arguments.read_contract owns d

end Actions

section Values

open Nom SepAlg Ref
open ConcurrentSyntax (bit checks check_typing splitSum)
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T}
  {Γ Δ : Ctx S} {l : S.LTy} {A B : S.Ty} {μ : Mode}
  {P : CAssn T Γ} {ε : E.E Γ}

/-- Substitution can turn the observation into a functional one. -/
theorem agree_subst (u v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (agree T u v).subst σ = agree T (u.subst σ) (v.subst σ) :=
  Arguments.agree_subst u v σ

/-- When the check passes, the observation is typed on every input, in total mode. -/
theorem agree_total {u v : Tm S .pure Γ A} (eq : ∀ γ, I.val u γ = I.val v γ) :
    CDer Sg E Ax (.reg .tot (.arr .unit .top Fx.one) (agree T u v) P (E.seq E.observe E.one)) :=
  Arguments.agree_total eq

/-- A single live input forces global agreement, at any mode, exit and grade. -/
theorem agree_requires {u v : Tm S .pure Γ A} {L : LTyR T.parts Γ (.arr .unit)}
    (d : CDer Sg E Ax (.reg μ L (agree T u v) P ε)) (live : ∃ γ, (P.sat γ).Nonempty) :
    ∀ γ, I.val u γ = I.val v γ :=
  Arguments.agree_requires d live

/-- The same specialized observation refutes five reverse directions.
Both branches of the sum use the same body. The observation expansion
uses an independently functional and available witness. -/
theorem binder_expansions_fail (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) :
    let v : Tm S .pure [] (bit S) := .inl .unit
    let r := agree T (.var .z) v.wk
    let L := LTyR.arr (I := T.parts) (Γ := []) .unit .top Fx.one
    CLaw E Ax (CDer Sg E Ax) false L (.observe (bit S) (Assn.eqTop v) r) (r.subst₁ v) .top ∧
    CDer Sg E Ax (.reg .tot L (r.subst₁ v) .top (E.seq E.observe E.one)) ∧
    ∀ μ ε, ¬ CDer Sg E Ax (.reg μ L (.app (.lam r) v) .top ε) ∧
      ¬ CDer Sg E Ax (.reg μ L (.let_ v r) .top ε) ∧
      ¬ CDer Sg E Ax (.reg μ L (.case (.inl v) r r) .top ε) ∧
      ¬ CDer Sg E Ax (.reg μ L (.case (.inr v) r r) .top ε) ∧
      ¬ CDer Sg E Ax (.reg μ L (.observe (bit S) (Assn.eqTop v) r) .top ε) :=
  Arguments.binder_expansions_fail Sg E Ax

/-- Even duplicating a constant read-only jump can lose all typings.
The two distinct binders make the global observation test fail. -/
theorem duplicate_expand_fails (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) :
    let c : CTm T [] (.arr (bit S)) .reg := .app .stoup (.inl .unit)
    let r : CTm T [bit S, bit S] (.arr .unit) .reg := agree T (.var .z) (.var (.s .z))
    let L := LTyR.arr (I := T.parts) (Γ := []) .unit .top Fx.one
    let s := CTm.slet (.lam (.slet (.lam r) c.wk)) c
    let t := CTm.slet (.lam (r.subst₁ (.var .z))) c
    CLaw E Ax (CDer Sg E Ax) false L s t .top ∧
    CDer Sg E Ax (.reg .tot L t .top (E.seq E.observe E.one)) ∧
    ∀ μ ε, ¬ CDer Sg E Ax (.reg μ L s .top ε) :=
  Arguments.duplicate_expand_fails Sg E Ax

/-- The same pair match is the left endpoint of product β and product η. -/
theorem pair_expansions_fail (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) :
    let b : Tm S .pure [] (bit S) := .inl .unit
    let v := Tm.pair b .unit
    let r := agree T (.var .z) v.wk
    let L := LTyR.arr (I := T.parts) (Γ := []) .unit .top Fx.one
    (r.subst Subst.pair).subst₂ b .unit = r.subst₁ v ∧
    CDer Sg E Ax (.reg .tot L (r.subst₁ v) .top (E.seq E.observe E.one)) ∧
    ∀ μ ε, ¬ CDer Sg E Ax (.reg μ L (.letpair v (r.subst Subst.pair)) .top ε) :=
  Arguments.pair_expansions_fail Sg E Ax

/-- Sum η expansion exposes unused values in the selected summand. -/
theorem split_expansion_fails (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) :
    let v : Tm S .pure [] (.sum (bit S) .unit) := .inl (.inl .unit)
    let r := agree T (.var .z) v.wk
    let L := LTyR.arr (I := T.parts) (Γ := []) .unit .top Fx.one
    CDer Sg E Ax (.reg .tot L (r.subst₁ v) .top (E.seq E.observe E.one)) ∧
    ∀ μ ε, ¬ CDer Sg E Ax (.reg μ L (splitSum v r) .top ε) :=
  Arguments.split_expansion_fails Sg E Ax

/-- A single input restriction separates the two sides of sum η contraction
and of local value replacement. Both sources are total. -/
theorem split_contraction_fails (Sg : Specs I) (E : CEffAlg T) (Ax : CAx T) :
    let v : Tm S .pure [bit S] (bit S) := .var .z
    let b : Tm S .pure [bit S] (bit S) := .inl .unit
    let r := agree T (.var .z) b.wk
    let Q : CAssn T [bit S] := Assn.eq v b
    let L := LTyR.arr (I := T.parts) (Γ := [bit S]) .unit .top Fx.one
    (∃ γ, (Q.sat γ).Nonempty) ∧ (∀ γ, (Q.sat γ).Nonempty → I.val v γ = I.val b γ) ∧
    CDer Sg E Ax (.reg .tot L (splitSum v r) Q (E.join (E.seq E.observe E.one) E.one)) ∧
    CDer Sg E Ax (.reg .tot L (r.subst₁ b) Q (E.seq E.observe E.one)) ∧
    ∀ μ ε, ¬ CDer Sg E Ax (.reg μ L (r.subst₁ v) Q ε) :=
  Arguments.split_contraction_fails Sg E Ax

/-- Reading a known cell specializes the continuation. Reintroducing
the read exposes another possible value to a global observation check. -/
theorem read_expansion_fails {Ξ : Ctx Std.sig} (a : Tm Std.sig .pure Ξ (.base .loc))
    (γ : (Std.model 𝔸).env Ξ) :
    let T := Std.thr 𝔸
    let P := liftA T (Std.pt a (Std.numT 0))
    let r := agree T (.var .z) (Std.numT 0)
    let L := LTyR.arr (I := T.parts) (Γ := Ξ) .unit .top Fx.one
    Std.ax 𝔸 L (.op Std.SEOp.read a r) (r.subst₁ (Std.numT 0)) P ∧
    CDer (Std.specs 𝔸) (Std.eff 𝔸) (Std.ax 𝔸)
      (.reg .tot L (r.subst₁ (Std.numT 0)) P (Fx.one.both Fx.one)) ∧
    ∀ μ ε, ¬ CDer (Std.specs 𝔸) (Std.eff 𝔸) (Std.ax 𝔸) (.reg μ L (.op Std.SEOp.read a r) P ε) :=
  Arguments.read_expansion_fails a γ

end Values

section Allocation

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy}
  {μ : Mode} {L : LTyR (thr 𝔸).parts Γ l} {P : CAssn (thr 𝔸) Γ} {ε : Fx}

/-- A transfer to a specified cell is never globally available in a live context.
Even the fresh binder does not relax the pinned inhaleTotal rule. -/
theorem no_total_alloc_new (v : Tm sig .pure Γ (.base .val))
    (s : CTm (thr 𝔸) (.unit :: .base .loc :: Γ) l .reg) (live : ∃ γ, (P.sat γ).Nonempty) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L (.new (.inhale .unit (pt (.var .z) v.wk).wk s)) P ε) :=
  Arguments.no_total_alloc_new v s live

/-- No leading unspecified-cell havoc on a live input admits a total
typing. This applies in particular to havoc-free. -/
theorem no_total_cell_havoc (a : Tm sig .pure Γ (.base .loc)) (r : CTm (thr 𝔸) Γ l .reg)
    (live : ∃ γ, (P.sat γ).Nonempty) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot L (CTm.havoc (ptAny a) r) P ε) :=
  Arguments.no_total_cell_havoc a r live

/-- The framed allocation rule starts with this cell at the result location. -/
theorem alloc_post (v : Tm sig .pure Γ (.base .val)) (e : Tm sig .pure Γ .unit) :
    ((specs 𝔸).sp SEOp.alloc).postAt v e = pt (.var .z) v.wk :=
  Arguments.alloc_post v e

/-- Expand a heap allocation at the same grade in partial mode. -/
theorem alloc_new {v : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) (.base .loc :: Γ) l .reg}
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.alloc v r) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part L (.new (.inhale .unit (pt (.var .z) v.wk).wk r.wk)) P ε) :=
  Arguments.alloc_new d

/-- Recover a heap allocation from its ghost presentation, preserving mode and grade. -/
theorem new_alloc {v : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) (.base .loc :: Γ) l .reg}
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.new (.inhale .unit (pt (.var .z) v.wk).wk r.wk)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.op SEOp.alloc v r) P ε) :=
  Arguments.new_alloc d

/-- Introducing an unused allocation and immediately freeing its cell
preserves the grade by the inner heap law, even in total mode. -/
theorem alloc_free_expand (v : Tm sig .pure Γ (.base .val)) {r : CTm (thr 𝔸) Γ l .reg}
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L r P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.op SEOp.alloc v (.op SEOp.free (.var .z) r.wk.wk)) P ε) :=
  Arguments.alloc_free_expand v d

/-- Contract allocation followed by free, keeping both mode and the inversion rules.
A name fresh for the input heap witnesses the residual frame. -/
theorem alloc_free_contract {v : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) Γ l .reg}
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.op SEOp.alloc v (.op SEOp.free (.var .z) r.wk.wk)) P ε)) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L r P ε) :=
  Arguments.alloc_free_contract d

end Allocation

section Writes

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l : sig.LTy}
  {μ : Mode} {L : LTyR (thr 𝔸).parts Γ l} {P F : CAssn (thr 𝔸) Γ} {ε : Fx}
  {r : CTm (thr 𝔸) Γ l .reg} {a : Tm sig .pure Γ (.base .loc)} {v w : Tm sig .pure Γ (.base .val)}

/-- Factor an unused-result write through a residual frame. The
continuation accepts the replacement cell beside every such frame. -/
theorem write_body (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
    (.reg μ L (.op SEOp.write (.pair a v) r.wk) P ε)) :
    ∃ F, P.Entails ((liftA (thr 𝔸) (ptAny a)).star F) ∧
      CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L r ((liftA (thr 𝔸) (pt a v)).star F) ε) :=
  Arguments.write_body d

/-- Remove a write before a second write at the same address. -/
theorem write_write_contract
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.op SEOp.write (.pair a v) (.op SEOp.write (.pair a.wk w.wk) r.wk.wk)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (.op SEOp.write (.pair a w) r.wk) P ε) :=
  Arguments.write_write_contract d

/-- Insert a write before a second write at the same address. -/
theorem write_write_expand (v : Tm sig .pure Γ (.base .val))
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.op SEOp.write (.pair a w) r.wk) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (.op SEOp.write (.pair a v) (.op SEOp.write (.pair a.wk w.wk) r.wk.wk)) P ε) :=
  Arguments.write_write_expand v d

/-- Remove a write before free at the same address. -/
theorem write_free_contract
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.op SEOp.write (.pair a v) (.op SEOp.free a.wk r.wk.wk)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (.op SEOp.free a r.wk) P ε) :=
  Arguments.write_free_contract d

/-- Insert a write before free at the same address. -/
theorem write_free_expand (v : Tm sig .pure Γ (.base .val))
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.op SEOp.free a r.wk) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (.op SEOp.write (.pair a v) (.op SEOp.free a.wk r.wk.wk)) P ε) :=
  Arguments.write_free_expand v d

/-- Remove a write before cell havoc at the same address. -/
theorem write_havoc_contract
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.op SEOp.write (.pair a v) (CTm.havoc (ptAny a.wk) r.wk)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (CTm.havoc (ptAny a) r) P ε) :=
  Arguments.write_havoc_contract d

/-- Insert a write before cell havoc at the same address. -/
theorem write_havoc_expand (v : Tm sig .pure Γ (.base .val))
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (CTm.havoc (ptAny a) r) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (.op SEOp.write (.pair a v) (CTm.havoc (ptAny a.wk) r.wk)) P ε) :=
  Arguments.write_havoc_expand v d

/-- A free tolerates any refill. Inserting the reset keeps the original
effect but only promises partial mode. -/
theorem havoc_free_expand
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.free a r.wk) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part L (CTm.havoc (ptAny a) (.op SEOp.free a r.wk)) P ε) :=
  Arguments.havoc_free_expand d

/-- Contract a redundant write without regrading the result. -/
theorem write_same_contract (owns : P.Entails ((liftA (thr 𝔸) (pt a v)).star .top))
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.write (.pair a v) r.wk) P ε)) :
    CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L r P ε) :=
  Arguments.write_same_contract owns d

/-- Introduce a redundant write from an unrestricted typing. The
specified value uniquely determines the part to put back. -/
theorem write_same_expand (owns : P.Entails ((liftA (thr 𝔸) (pt a v)).star .top))
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L r P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.op SEOp.write (.pair a v) r.wk) P ε) :=
  Arguments.write_same_expand owns d

/-- Initialize a fresh cell to its final value, retaining the bound of an
allocation followed by a write. The continuation may use the address. -/
theorem alloc_write_contract {s : CTm (thr 𝔸) (.base .loc :: Γ) l .reg}
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv
      (.reg μ L (.op SEOp.alloc v (.op SEOp.write (.pair (.var .z) w.wk) s.wk)) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (.op SEOp.alloc w s) P ε) :=
  Arguments.alloc_write_contract d

/-- Separating allocation from initialization also preserves the mode and grade. -/
theorem alloc_write_expand (v : Tm sig .pure Γ (.base .val)) {s : CTm (thr 𝔸) (.base .loc :: Γ) l .reg}
    (d : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoRoInv (.reg μ L (.op SEOp.alloc w s) P ε)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ L (.op SEOp.alloc v (.op SEOp.write (.pair (.var .z) w.wk) s.wk)) P ε) :=
  Arguments.alloc_write_expand v d

end Writes

end SSA.ThreadS7
