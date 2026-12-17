module

public import Silmaril.SSA.FittingLocalTotal.Defs
public import Silmaril.SSA.KrishnaswamiTotalSound.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryLaws.Conc.TotClLaws.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrder.Thms

/-! Independent proofs for Neel Krishnaswami's *ssa-v2* P6.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.FittingEnds.Proofs

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}

theorem spin_den (T : ThrModel I.toInterpretation N) {Γ : Ctx S} (ξ : Comp Γ) (γ : I.env Γ) :
    (spin T Γ ξ).den γ = ⊥ := by
  let c : Unit → T.Tr (Unit ⊕ Unit) := fun u => Tree.ret (.inr u)
  change Tree.bind (Tree.dagger c ()) Tree.ret = ⊥
  rw [Tree.bind_ret]
  exact bot_unique (Tree.dagger_le c (φ := fun _ => ⊥)
    (fun _ => by simp [Tree.dagF, c, Tree.ret_bind]) _)

end SSA.FittingEnds.Proofs

namespace SSA.FittingEnds.Proofs.Counter

open SSA.FittingEnds.Counter
open Nom SepAlg Designated Designated.Ref Designated.SC.Std RunEffects.Starts
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

theorem den_left (γ : (model A).env context) :
    (term (A := A)).den (γ, .inl ()) = ⊥ := by
  simp only [term, CTm.den, Tm.lg, Tm.ren, Comp.incl, Ren.lift, Interpretation.val, Interpretation.var]
  exact spin_den _ _ _

theorem den_right (γ : (model A).env context) :
    (term (A := A)).den (γ, .inr ()) = Tree.ret () := by
  simp only [term, CTm.den, Tm.lg, Tm.ren, Comp.incl, Ren.lift, Interpretation.val, Interpretation.var]

theorem guard_iff (ℓ a b : A) (i : Unit ⊕ Unit) (q : LPart A (Heap A) (thr A).Fml) :
    q ∈ (guard (A := A)).sat (((((), b), a), ℓ), i) ↔ a = b ∨ i = .inr () := by
  simp only [SSA.FittingEnds.Counter.guard, Assn.eq, Assn.pure, Assn.or, Set.mem_union, Set.mem_ofPred_eq,
    Interpretation.val, Interpretation.var]

private theorem entry {ℓ a b : A} {i : Unit ⊕ Unit} {q : LPart A (Heap A) (thr A).Fml}
    (hq : q ∈ (ownsWithLock (A := A)).assn.sat ((((), b), a), ℓ)) (g : a = b ∨ i = .inr ()) :
    (q.1, Obs.obs (resource (A := A)).lv ∅) ∈ (pre (A := A)).sat (((((), b), a), ℓ), i) :=
  ⟨⟨(emp, _), (q.1, Obs.none), ⟨rfl, rfl⟩, ⟨hq.1, rfl⟩,
    join_comm (join_emp q.1), Obs.join_none_right _⟩, (guard_iff ℓ a b i _).2 g⟩

theorem left_no_start (D : Finset A) {γ : (model A).env context}
    {q : LPart A (Heap A) (thr A).Fml} (hq : q ∈ (pre (A := A)).sat (γ, .inl ())) :
    ¬ Pool.HasStart (model A).sig Unit (thr A).sem D q.1 := by
  rcases γ with ⟨⟨⟨⟨⟩, b⟩, a⟩, ℓ⟩
  rcases hq with ⟨⟨o, p, ho, h, hj, _⟩, he⟩
  have eq : q.1 = p.1 := join_func hj (ho.1.symm ▸ join_comm (join_emp p.1))
  rw [eq]
  rcases (guard_iff ℓ a b _ q).1 he with e | e
  · exact fun hs => (assertion_start_iff D h).1 hs e
  · cases e

theorem fitting_input (ℓ a b : A) (hd : a ≠ b) :
    ∃ q ∈ (pre (A := A)).sat (((((), b), a), ℓ), .inr ()),
      ∀ D : Finset A, Pool.HasStart (model A).sig Unit (thr A).sem D q.1 := by
  obtain ⟨q, hq⟩ := (ownsWithLock_nonempty ℓ a b).1
  exact ⟨_, entry hq (Or.inr rfl), fun D => (assertion_start_iff D hq).2 hd⟩

/-- The same unit return is a total upper witness at every supported input. -/
theorem valid : (SSA.Ref.scTotCl (thr A)).ValidReg exitTy term pre := by
  intro γ q hq D hg hp
  have hu : supp (𝔸 := A) () ⊆ D := supp_subset (fun _ _ => rfl)
  have hr : (SSA.Ref.scTotCl (thr A)).safe (exitTy.at γ) D (Tree.ret ()) q :=
    SSA.Ref.scTotCl_ret hu hp hq.1
  rcases γ with ⟨γ, ⟨⟩ | ⟨⟩⟩
  · apply SSA.Ref.scTotCl_sub_leRet Heap.w1 hp _ hr
    refine Pool.LeR.of_not_hasStart (left_no_start D hq) ?_ ?_
    · exact (CTm.supports_den term _).mono (Finset.coe_subset.mpr hg)
    · exact Tree.supports_ret_iff.2 (fun _ _ => rfl)
  · rw [den_right]
    exact hr

/-- The term also meets the standard run-effect clause for the full unit effect. -/
theorem effect : V4b3f8f5b.SC.CEffRegR (exitTy (A := A)) term pre .one := by
  rintro π tag ⟨γ, ⟨⟩ | ⟨⟩⟩ q _ D _ _
  · rw [den_left]
    exact V4b3f8f5b.SC.EffAtR.bot
  · rw [den_right]
    exact V4b3f8f5b.SC.EffAtR.ret (supp_subset (fun _ _ => rfl)) tag

/-- For every name type, even a program with fitting inputs can violate
the universal certificate at another supported precondition member. -/
theorem failure (ℓ a : A) :
    ∃ (γ : (model A).env Γ) (q : LPart A (Heap A) (thr A).Fml) (D : Finset A),
      q ∈ (pre (A := A)).sat γ ∧ supp γ ⊆ D ∧ supp q.1 ⊆ D ∧
      ¬ Pool.HasStart (model A).sig Unit (thr A).sem D q.1 ∧
      ∀ lvl Q Sp m O, ¬ (model A).Mt.SafeDTotRev True (thr A).sem lvl Q Sp D
        ((term (A := A)).den γ) q.1 m O := by
  let γ : (model A).env Γ := (((((), a), a), ℓ), .inl ())
  obtain ⟨p, hp⟩ := (ownsWithLock_nonempty ℓ a a).1
  let q := (p.1, Obs.obs (resource (A := A)).lv ∅)
  have mem : q ∈ (pre (A := A)).sat γ := entry hp (Or.inl rfl)
  exact ⟨γ, q, supp γ ∪ supp q.1, mem, Finset.subset_union_left, Finset.subset_union_right,
    left_no_start _ mem, fun _ _ _ _ _ h => h.unfold.bot (den_left _) trivial⟩

/-- The endpoint test in Neel Krishnaswami’s P6 fails at this local child. -/
theorem not_totEnds : ¬ Vaa55df56.Ref.CTotEnds (term (A := A)) pre := by
  intro h
  obtain ⟨ℓ, a, _⟩ := exists_pair_ne A
  obtain ⟨γ, q, D, hq, hg, hp, _, bad⟩ := failure ℓ a
  obtain ⟨lvl, Q, Sp, m, O, total⟩ := h γ q hq D hg hp
  exact bad lvl Q Sp m O total

end SSA.FittingEnds.Proofs.Counter
