module

public import Silmaril.SSA.RestrictiveExits.HavocDepth.Thms
public import Silmaril.SSA.RestrictiveExits.Partial.Defs
public import Silmaril.SSA.RestrictiveExits.Outer.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Witness
import Silmaril.Proofs.SSA.RestrictiveExits.HavocOuter.Rules

/-! Eliminate the schedules from the statements about the original response. -/

public section

namespace SSA.HavocOuter.Proofs

open Ref SSA.Std Nom SepAlg HavocDerivations Silmaril.SSA.RestrictiveExits
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
local notation "Selected" => Outer.Der (specs 𝔸) (eff 𝔸) (ax 𝔸)
local notation "Loc" => Ty.base SBase.loc

variable {A : Outer.Law → Prop} {Q P : Assn (model 𝔸) Γ} {w : Tm sig .pure Γ (.base .val)}
  {L : LTyR (thr 𝔸).parts Γ (.arr Loc)} {R : CAssn (thr 𝔸) Γ}
  {p : Placement} {γ : (model 𝔸).env Γ} {u g : Heap 𝔸} {c : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml}

theorem needs_forks (ne : p ≠ .after)
    (d : ((Q.wk (A := .unit)).fam γ).Determinate) (hc : c ∈ R.sat γ) (ht : c.1.2 = emp)
    (hu : u ∈ Q.sat γ) (j : Join u g c.1.1) (big : 1 < u.dom.card)
    (h : Selected A (.eqReg true L (p.region Q SEOp.alloc w (response Loc))
      (Placement.after.region Q SEOp.alloc w (response Loc)) R)) :
    (A .forkJoin ∨ A .forkFirst) ∧ (A .forkFork ∨ A .forkPast) := by
  have fails (eager) (i : ∀ a, A a → HeapTest.Locks.allowed eager a) : False :=
    (Nat.not_le.mpr big) (HeapTest.Depth.bound ne d hc hu j (fun _ => ht)
      (HeapTest.Depth.outer (h.mono i)))
  constructor
  · by_contra f
    exact fails false fun _ ha => ⟨fun e => f (.inl (e ▸ ha)), fun e => f (.inr (e ▸ ha))⟩
  · by_contra f
    exact fails true fun _ ha => ⟨fun e => f (.inl (e ▸ ha)), fun e => f (.inr (e ▸ ha))⟩

variable (sel : (∀ a, A a → Partial.withoutForkCancellation a) ∨
    (∀ a, A a → Partial.withoutForkMotion a))
  (ne : p ≠ .after) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
  (sub : P.Entails Q)

include sel ne hd sub

theorem response_iff :
    Selected A (.eqReg true (resultType Q SEOp.alloc w .unit)
      (p.region Q SEOp.alloc w (response Loc)) (Placement.after.region Q SEOp.alloc w (response Loc))
      (liftA T P)) ↔ ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ 1 := by
  constructor
  · intro h γ u hu
    by_contra! big
    obtain ⟨x, y⟩ := needs_forks (c := stPart T u) (R := liftA T P)
      ne (hd γ) ⟨hu, rfl, rfl⟩ rfl (sub γ hu) (join_emp u) big h
    rcases sel with k | k
    · exact x.elim (fun i => (k _ i).1 rfl) (fun i => (k _ i).2 rfl)
    · exact y.elim (fun i => (k _ i).1 rfl) (fun i => (k _ i).2 rfl)
  · exact fun small => .base ((HavocDepth.response_iff ne hd sub).mpr small)

local notation "post" => Spec.postAt (Specs.sp (specs 𝔸) SEOp.alloc)

theorem suffix_iff :
    (∀ (F : CAssn T Γ) (k : sig.LTy) (K : LTyR (thr 𝔸).parts Γ k) (r : CTm T (Loc :: Γ) k .reg) (ε : Fx),
      D (.reg .part K.wk r (input Q.wk (post w .unit) F.wk) ε) →
      Selected A (.eqReg true K (p.region Q SEOp.alloc w r) (Placement.after.region Q SEOp.alloc w r)
        ((liftA T P).star F))) ↔ ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ 1 := by
  constructor
  · intro all
    have e := all .emp _ _ _ _ (HavocAllocation.response_typed (w := w))
    rw [star_emp] at e
    exact (response_iff sel ne hd sub).mp e
  · exact fun small _ _ _ _ _ h => .base (alloc_small (b := false) p hd sub small h)

theorem private_iff :
    Selected A (.eqReg true (resultType Q SEOp.alloc w .unit) (.new (HavocAllocation.body p Q w (response Loc)))
      (.new (HavocAllocation.body .after Q w (response Loc))) (liftA T P)) ↔
    ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ 1 := by
  have expand (a : Placement) : D (.eqReg false (resultType Q SEOp.alloc w .unit)
      (a.region Q SEOp.alloc w (response Loc)) (.new (HavocAllocation.body a Q w (response Loc)))
      (liftA T P)) := by
    have e := HavocAllocation.expand (b := false) hd (HavocAllocation.response_typed (w := w)) a
    rw [star_emp] at e
    exact e.eqConseq (liftA_mono sub)
  constructor
  · intro h
    apply (response_iff (w := w) sel ne hd sub).mp
    refine Outer.Der.close (c := .transReg) (by intro e; cases e) (.transReg (.base (expand p)) ?_)
    exact Outer.Der.close (c := .transReg) (by intro e; cases e) (.transReg h (.base (expand .after).symmReg))
  · intro small
    have e := (HavocDepth.response_iff (w := w) ne hd sub).mpr small
    exact .base ((expand p).symmReg.transReg (e.transReg (expand .after)))

end SSA.HavocOuter.Proofs
