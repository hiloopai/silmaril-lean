module

public import Silmaril.SSA.UniformTotal.Meet.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4 at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.TotalBounds.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m m' : WithTop ℕ} {O : Finset ℕ}

variable {R : F} {ℓ : A}

omit [(k : S.Kind) → Nominal A (S.Arg k)] [Nominal A X] in
/-- Two pool steps restore the original table, physical part and observer.
A larger name reservation is allowed. -/
theorem restore_path {T : Tbl A W F} {t : A} {o : Option F} {E : Env A W F X} {q : E.Q}
    (mem : emp ∈ sem R) (part : p = cell W ℓ (LCell.full true R))
    (fit : Fits sem (Cfg.one T t (releaseN ℓ (acquireN ℓ c)) p o) (E.part q)) :
    ∃ K, D ⊆ K ∧ (sys M sem E).SReach (D, Cfg.one T t (releaseN ℓ (acquireN ℓ c)) p o, q)
      (K, Cfg.one T t c p o, q) := by
  subst p
  let h := cell W ℓ (LCell.full true R)
  let f := cell W ℓ (LCell.full false R)
  obtain ⟨z, fit⟩ := fit
  have ht : (Cfg.one T t (releaseN ℓ (acquireN ℓ c)) h o).pool.val t =
      some (releaseN ℓ (acquireN ℓ c), h) := FMap.val_single_self ..
  obtain ⟨_, _, j⟩ := Cfg.take_thr fit.prod ht
  have key := cell_full_sub (Sub.of_join_left j)
  have agree : z.2.2.1.val ℓ = (T.lk.val ℓ).map fun e => LCell.full e.2.isHeld e.1 :=
    fit.agree.cells ℓ
  have here : T.lk.val ℓ = some (R, .held) := by
    rw [key] at agree
    cases e : T.lk.val ℓ with
    | none => rw [e] at agree; cases agree
    | some entry =>
      rw [e] at agree
      obtain ⟨F', mode⟩ := entry
      have same : LCell.full true R = LCell.full mode.isHeld F' := Option.some.inj agree
      obtain rfl : R = F' := congrArg LCell.fml same
      cases mode with
      | held => rfl
      | free r => cases congrArg LCell.held same
  have give : TAct sem T h (.release ℓ emp) (T.lkIns ℓ (R, .free emp)) f :=
    .release ℓ (LCell.full true R) emp rfl (join_comm (join_emp h)) here mem
      (join_emp emp) (join_comm (join_emp f))
  have take : TAct sem (T.lkIns ℓ (R, .free emp)) f (.acquire ℓ emp) T h := by
    have a := TAct.acquire (sem := sem) (T := T.lkIns ℓ (R, .free emp))
      ℓ (LCell.full false R) emp rfl (join_comm (join_emp f))
      (FMap.val_insert_self ..) (join_comm (join_emp h)) (join_emp h)
    erw [Tbl.lkIns_lkIns, Tbl.lkIns_self here] at a
    exact a
  have s := Step.release (M := M) (g := E.part q) ht give
  obtain ⟨z', fit'⟩ := s.fits ⟨z, fit⟩
  have e₁ := EStep.mk (D := D) fit s (Finset.disjoint_empty_left _)
  unfold Cfg.one at fit' e₁
  rw [one_setThr] at fit' e₁
  have s' := Step.acquire (M := M) (g := E.part q)
    (σ := Cfg.one (T.lkIns ℓ (R, .free emp)) t (acquireN ℓ c) f o)
    (FMap.val_single_self ..) take
  have e₂ := EStep.mk (D := D ∪ ∅ ∪ supp z.1) fit' s' (Finset.disjoint_empty_left _)
  unfold Cfg.one at e₂
  rw [one_setThr] at e₂
  exact ⟨_, Finset.subset_union_left.trans (Finset.subset_union_left.trans
    (Finset.subset_union_left.trans Finset.subset_union_left)),
    (Relation.ReflTransGen.single e₁).tail e₂⟩

/-- If both sides are valid, every observation of the continuation is
available after releasing and reacquiring the whole lock. -/
theorem restore_le (hW : NomSepAlg.W1 A W) (he : M.Equivariant)
    (hs : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    (mem : emp ∈ sem R) (part : p = cell W ℓ (LCell.full true R))
    (hc : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hb : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (releaseN ℓ (acquireN ℓ c)) p) :
    LeRet M sem D c (releaseN ℓ (acquireN ℓ c)) p := by
  have cmp (E : Env A W F X) [MulAction (FinPerm A) E.Q] (K : Finset A)
      (q : E.Q) (t : A) (T : Tbl A W F) (o : Option F) (sub : D ⊆ K)
      (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
      PoolLeR M sem E K (Cfg.one T t c p o) (Cfg.one T t (releaseN ℓ (acquireN ℓ c)) p o) q := by
    obtain ⟨_, le, path⟩ := restore_path (M := M) (D := K) (c := c) mem part (fits_one_iff.mp fit)
    exact PoolLeR.of_sreach hW he hs (st.known (hc.mono sub).sup) (st.known (hb.mono sub).sup) le path
  exact ⟨hc, hb, showsLeS_iff.mpr fun E _ K q t T o sub st _ fit => (cmp E K q t T o sub st fit).le,
    fun E _ K q t T o sub st _ fit => (cmp E K q t T o sub st fit).stuck⟩

/-- Release erases the level. A successful reacquisition inserts it even
when it was absent initially. The empty invariant gives back exactly the input part. -/
theorem restore_total {x : X} {Q : PostT A W F X} (inv : sem R = {emp})
    (part : p = cell W ℓ (LCell.full true R)) (known : ℓ ∈ D)
    (hx : Supports (↑D : Set A) (Tree.ret x : Tree (thrSigF A F S).R X))
    (low : Below (lvl R) m (O.erase (lvl R)))
    (post : (x, p) ∈ Q (insert (lvl R) O) D) :
    M.SafeDTotRev True sem lvl Q (fun _ _ => ∅) D (releaseN ℓ (acquireN ℓ (Tree.ret x))) p m O := by
  subst p
  have precise : Precise sem R := fun _ a b ma mb _ _ => by
    rw [inv] at ma mb
    exact ma.trans mb.symm
  have beginRead := supports_acquireN (s := (↑D : Set A)) known hx
  refine Machine.safeDTot_releaseRev (cl := LCell.full true R)
    (supports_releaseN known beginRead) rfl precise (join_comm (join_emp _))
    (show emp ∈ sem R by rw [inv]; rfl) (join_emp emp) (fun _ => noHeld_emp) ?_
  intro f j
  obtain rfl : f = cell W ℓ (LCell.full false R) := join_func j (join_comm (join_emp _))
  refine Machine.safeDTot_acquireRev (cl := LCell.full false R) beginRead rfl (join_comm (join_emp _))
    (fun _ => low) ?_
  intro v hv r t jr jt
  change v ∈ sem R at hv
  rw [inv] at hv
  obtain rfl : v = emp := hv
  obtain rfl : r = cell W ℓ (LCell.full true R) := join_func jr (join_comm (join_emp _))
  obtain rfl := join_func jt (join_emp _)
  change M.SafeDTotRev True sem lvl Q _ (D ∪ supp (emp : Part A W F)) (Tree.ret x) _ m
    (insert (lvl R) (O.erase (lvl R)))
  rw [NomSepAlg.supp_emp, Finset.union_empty]
  have eq : insert (lvl R) (O.erase (lvl R)) = insert (lvl R) O := by ext; simp
  rw [eq]
  exact Machine.safeDTot_retRev hx post

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
/-- A held whole lock fits an observer even without a resource in the lock table. -/
theorem held_start (prec : Precise sem R) :
    HasStart S X sem D (cell W ℓ (LCell.full true R)) := by
  let p := cell W ℓ (LCell.full true R)
  let T : Tbl A W F := ⟨FMap.single ℓ (R, .held), FMap.empty⟩
  let K := insert ℓ (D ∪ supp p ∪ supp R)
  have cover : D ⊆ K ∧ supp p ⊆ K ∧ supp R ⊆ K := by
    have sub : D ∪ supp p ∪ supp R ⊆ K := Finset.subset_insert ℓ _
    simpa only [Finset.union_subset_iff, and_assoc] using sub
  have key : ℓ ∈ K := Finset.mem_insert_self ..
  have known : Supports (↑K : Set A) T :=
    Tbl.supports_iff.mpr ⟨FMap.supports_single key
      (supports_pair (supports_iff_supp.mpr cover.2.2) (fun _ _ => rfl)), FMap.supports_empty⟩
  let σ := Cfg.one T ℓ (⊥ : Tree (thrSigF A F S).R X) p none
  have st : Start (Env.quiet A W F X) K T ℓ p none (emp : Part A W F) :=
    ⟨Env.quiet_named K, key, known, cover.2.1, fun _ h => (nomatch h),
      fun π _ => (show π • (emp : Part A W F) = emp from NomSepAlg.smul_emp π)⟩
  refine HasStart.of_start cover.1 st (show Fits sem σ emp from ?_)
  have th : σ.pool.val ℓ = some (⊥, p) := FMap.val_single_self ..
  have lk : σ.lk.val ℓ = some (R, .held) := FMap.val_single_self ..
  have slots : σ.slots = insert Slot.rest (insert Slot.env (insert (Slot.lock ℓ) {Slot.thr ℓ})) := by
    ext i
    simp [σ, Cfg.slots, Cfg.one, T, tokOne]
    tauto
  have product : BigJoin (σ.part emp) σ.slots p := by
    rw [slots]
    have a := BigJoin.singleton (σ.part emp) (Slot.thr ℓ)
    rw [Cfg.part_thr_of th] at a
    have b := BigJoin.insert (i := Slot.lock ℓ) (by simp) a (by rw [Cfg.part_lock_of lk]; exact join_comm (join_emp p))
    have c := BigJoin.insert (i := Slot.env) (by simp) b (join_comm (join_emp p))
    exact BigJoin.insert (i := Slot.rest) (by simp) c (join_comm (join_emp p))
  let T₀ : Tbl A W F := ⟨FMap.empty, FMap.empty⟩
  have agree : T₀.Agree emp := ⟨fun _ => rfl, fun _ => rfl, fun _ _ h => (nomatch h),
    fun _ _ _ h => (nomatch h)⟩
  have good : T₀.Good sem := ⟨fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h),
    fun _ _ h => (nomatch h)⟩
  exact ⟨_, product, agree.lkIns ℓ R .held, good.lkIns ℓ (R, .held) prec (fun _ h => by cases h),
    Finset.disjoint_empty_right _⟩

end SSA.Pool.TotalBounds.Proofs
