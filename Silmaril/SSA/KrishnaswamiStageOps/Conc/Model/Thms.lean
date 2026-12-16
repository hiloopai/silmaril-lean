module

public import Silmaril.SSA.KrishnaswamiErasure.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.Obs.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Model.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]

variable {𝒩 : S.ThrDes} {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {Γ : Ctx S}

/-! ## Lockset-free assertions (notes/concurrent/syntax.md 1.6) -/

/-- `Γ ⊢ F lockset-free`: at each environment, the meaning of the assertion does not read the
lockset of the obligation token.  The premise of `ro-inv` in the partial mode (syntax.md 3.9). -/
def CAssn.LocksetFree (F : CAssn T Γ) : Prop := ∀ γ, _root_.SSA.NoLockset (F.sat γ)

namespace CAssn.LocksetFree

variable {P Q : CAssn T Γ}

theorem top : CAssn.LocksetFree (Assn.top : CAssn T Γ) := fun _ => _root_.SSA.NoLockset.univ

theorem bot : CAssn.LocksetFree (Assn.bot : CAssn T Γ) := fun _ => _root_.SSA.NoLockset.empty

theorem and (hP : P.LocksetFree) (hQ : Q.LocksetFree) : CAssn.LocksetFree (P.and Q) :=
  fun γ => (hP γ).inter (hQ γ)

theorem or (hP : P.LocksetFree) (hQ : Q.LocksetFree) : CAssn.LocksetFree (P.or Q) :=
  fun γ => (hP γ).union (hQ γ)

/-- `∃y : A. P`, at each value of `y`. -/
theorem ex {A : S.Ty} {P : CAssn T (A :: Γ)} (hP : P.LocksetFree) : CAssn.LocksetFree P.ex :=
  fun γ q O ⟨a, ha⟩ => ⟨a, hP (γ, a) q O ha⟩

/-- `emp`: the part with no obligation token. -/
theorem emp : CAssn.LocksetFree (Assn.emp : CAssn T Γ) := fun _ =>
  _root_.SSA.NoLockset.of_none fun q hq => by rw [Set.mem_singleton_iff.1 hq]; rfl

theorem star (hP : P.LocksetFree) (hQ : Q.LocksetFree) : CAssn.LocksetFree (P.star Q) :=
  fun γ => (hP γ).star (hQ γ)

/-- An assertion that does not depend on the part. -/
theorem of_isPure (hP : P.IsPure) : P.LocksetFree := fun γ q _ hq => hP γ q _ hq

theorem pure (φ : I.env Γ → Prop) (hφ : ∀ (π : FinPerm 𝔸) γ, φ γ → φ (π • γ)) :
    CAssn.LocksetFree (Assn.pure φ hφ : CAssn T Γ) := fun _ _ _ h => h

/-- `⌈P⌉`, for every `P`. -/
theorem ceil (P : CAssn T Γ) : CAssn.LocksetFree P.ceil := fun _ _ _ h => h

theorem eq {A : S.Ty} (v w : Tm S .pure Γ A) : CAssn.LocksetFree (Assn.eq v w : CAssn T Γ) :=
  fun _ _ _ h => h

theorem fresh {A : S.Ty} : CAssn.LocksetFree (Assn.fresh : CAssn T (A :: Γ)) := fun _ _ _ h => h

theorem eqTop {A : S.Ty} (v : Tm S .pure Γ A) :
    CAssn.LocksetFree (Assn.eqTop v : CAssn T (A :: Γ)) := fun _ _ _ h => h

theorem pairTop {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) :
    CAssn.LocksetFree (Assn.pairTop v : CAssn T (B :: A :: Γ)) := fun _ _ _ h => h

theorem inlTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) :
    CAssn.LocksetFree (Assn.inlTop v : CAssn T (A :: Γ)) := fun _ _ _ h => h

theorem inrTop {A B : S.Ty} (v : Tm S .pure Γ (.sum A B)) :
    CAssn.LocksetFree (Assn.inrTop v : CAssn T (B :: Γ)) := fun _ _ _ h => h

/-- Reindexing: the condition is at each environment.  Substitution (`Assn.substS`) and renaming
(`Assn.ren`) are cases. -/
theorem map {Δ : Ctx S} (f : I.env Δ → I.env Γ) (hf : ∀ (π : FinPerm 𝔸) δ, f (π • δ) = π • f δ)
    (hP : P.LocksetFree) : CAssn.LocksetFree (Assn.map (I := T.parts) f hf P) := fun δ => hP (f δ)

theorem wk {A : S.Ty} (hP : P.LocksetFree) : CAssn.LocksetFree (P.wk (A := A)) := fun γ => hP γ.1

/-- `P[v/x]` -/
theorem subst {A : S.Ty} {P : CAssn T (A :: Γ)} (hP : P.LocksetFree) (v : Tm S .pure Γ A) :
    CAssn.LocksetFree (P.subst v) := fun γ => hP (γ, T.parts.val v γ)

/-- An assertion about the state. -/
theorem liftA (P : Assn I Γ) : (liftA T P).LocksetFree := fun _ => _root_.SSA.NoLockset.liftS _

/-- The meaning of a formula. -/
theorem assn (Q : FmlIn T Γ) : Q.assn.LocksetFree := fun _ => _root_.SSA.NoLockset.liftP _

theorem handle (v : Tm S .pure Γ (.base T.tid)) (Q : FmlIn T Γ) : (handle v Q).LocksetFree :=
  fun _ => _root_.SSA.NoLockset.of_none fun _ h => h.2

/-- `lock_q(v, R)` and `held_q(v, R)`. -/
theorem cellA (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool) (v : Tm S .pure Γ (.base T.lck))
    (R : FmlIn T Γ) : (cellA q hq hq' s v R).LocksetFree :=
  fun _ => _root_.SSA.NoLockset.of_none fun _ h => h.2.1

/-- `obs(_)`: a token, at any lockset. -/
theorem obsAny : (obsAny T Γ).LocksetFree :=
  fun _ _ _ h => ⟨h.1, fun e => h.2 (Obs.set_eq_none.1 e)⟩

end CAssn.LocksetFree

/-- `obs(m, O)` is not lockset-free, over a context that has an environment. -/
theorem CAssn.not_locksetFree_obsA (γ : I.env Γ) (m : WithTop ℕ) {O O' : Finset ℕ}
    (hO : O ≠ O') : ¬ (obsA T Γ m O).LocksetFree :=
  fun h => not_noLockset_obsL m hO (h γ)

end Ref

end SSA.Designated
