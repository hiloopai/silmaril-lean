module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyInf.Thms
public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
import Silmaril.Proofs.SSA.Refinement.TypedEndpoints.Finite

/-!
# From segment equality to the five observations of an open pool

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.4
and `theorems.md` P7 and P9(a), revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
See `NOTICES/KrishnaswamiSSA`. These proofs extend his four-clause bridges
to the proposed observation of a joint stuck state.
-/

public section

namespace SSA.Refinement.TypedEndpoints

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c d : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  (hI0 : ∀ a w, M.step a w ≠ some ∅)

include hW hE hsem in
/-- After reaching a renamed start, replay a stuck suffix at the exact original
observer endpoint. The runs can know different names at the splice. -/
theorem splice_stuck {σ τ : Cfg A S W F X} {K L : Finset A} {q q₁ q₂ : E.Q} {π : FinPerm A}
    (hk : Known E D σ q) (sub : D ⊆ K) (src : Known E K τ q₁)
    (fixes : ∀ a ∈ D, π a = a)
    (pre : (sys M sem E).Reach (D, σ, q) (L, π • τ, π • q₁))
    (h : StuckAt M sem E K τ q₁ q₂) : StuckAt M sem E D σ q q₂ :=
  Proofs.splice hW hE hsem hk sub src fixes pre h

omit [MulAction (FinPerm A) E.Q] in
include hI0 in
/-- Under I0, every stuck witness from a good singleton passes through a
first-segment end. The suffix may have length zero. -/
theorem stuck_through_end {σ : Cfg A S W F X} {q q' : E.Q} {t : A}
    (one : σ.pool.dom = {t}) (good : GoodRev M sem D σ (E.part q))
    (h : StuckAt M sem E D σ q q') :
    ∃ K τ r, (segSys M sem E t).Reach (D, σ, q) (K, τ, r) ∧ τ.AtEnd t ∧
      StuckAt M sem E K τ r q' :=
  Proofs.through_end hI0 one good h

include hW hE hI hsem hI0 in
/-- P9(a), directed version with identical segment ends, including suspended
thread nodes. Neither persistence nor monotonicity of the stop post is needed. -/
theorem order_of_cut (hc : M.SafeDRev sem (fun _ => Set.univ) Sp s c p)
    (hd : M.SafeDRev sem (fun _ => Set.univ) Sp s d p)
    (href : M.RefNom s (Tree.cut c) (Tree.cut d) p.1) :
    Observations.Order M sem {Observations.dead} Sp s c d p :=
  Proofs.of_cut hW hE hI hsem hI0 hc hd href

include hW hE hI hsem hI0 in
/-- P9(a). The token component of the part is arbitrary. Specialize
`Sp` to the constantly empty set for the return-only statement. -/
theorem equiv_of_agreeNom {a b : Tree S.R X} (hp : supp p ⊆ s)
    (ha : Supports (↑s : Set A) a) (hb : Supports (↑s : Set A) b)
    (hc : M.SafeDRev sem (fun _ => Set.univ) Sp s (Tree.thrF a) p)
    (hd : M.SafeDRev sem (fun _ => Set.univ) Sp s (Tree.thrF b) p)
    (hag : M.AgreeNom s a b p.1) :
    NoFault.EquivS M sem Sp s (Tree.thrF a) (Tree.thrF b) p :=
  Proofs.of_agreeNom hW hE hI hsem hI0 hp ha hb hc hd hag

include hW hM hE hI hsem in
/-- A common thread head preserves the five clauses when its continuations
compare on every part it gives. This includes both fork modes and does not use I0. -/
theorem order_of_thr (hs : Monotone Sp) {k : ThrKind.{u}} {v : ThrKind.ArgF A F k}
    {f g : ThrKind.Ret A k → Tree (thrSigF A F S).R X}
    (hc : M.SafeDRev sem (fun _ => Set.univ) Sp s
      (Tree.node (⟨.inr k, v⟩ : (thrSigF A F S).Act) f) p)
    (hd : M.SafeDRev sem (fun _ => Set.univ) Sp s
      (Tree.node (⟨.inr k, v⟩ : (thrSigF A F S).Act) g) p)
    (cmp : ∀ r m G u, Gives sem s p k v r m G u →
      Observations.Order M sem {Observations.dead} (m.stop sem Sp) G (f r) (g r) u) :
    Observations.Order M sem {Observations.dead} Sp s
      (Tree.node (⟨.inr k, v⟩ : (thrSigF A F S).Act) f)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF A F S).Act) g) p :=
  Proofs.node hW hM hE hI hsem hs hc hd cmp

omit [∀ k, Nominal A (S.Arg k)] in
/-- For the stuck observation alone, it suffices to check all positive
thread-node truncations. This requires neither safety nor machine laws. -/
theorem showsStuckS_of_trunc
    (h : ∀ n, ShowsStuckS M sem Sp s (Tree.trunc (n + 1) c) (Tree.trunc (n + 1) d) p) :
    ShowsStuckS M sem Sp s c d p :=
  Proofs.of_trunc h

include hW hM hE hI hsem hI0 in
/-- P7, the additional finite clause. No depth bound or termination
hypothesis is imposed on either tree. -/
theorem showsStuckS_of_teq (hQ : Monotone Q) (hSp : Monotone Sp)
    (h : M.TEqRev sem Q Sp s c d p) : ShowsStuckS M sem Sp s c d p :=
  Proofs.typed hW hM hE hI hsem hI0 hQ hSp h

include hW hM hE hI hsem hI0 in
/-- Combine the new clause with Krishnaswami's P7 on the safety domain. -/
theorem order_of_teq (hQ : Monotone Q) (hSp : Monotone Sp)
    (h : M.TEqRev sem Q Sp s c d p) :
    Observations.Order M sem {Observations.dead} Sp s c d p :=
  OpenLock.Correspondence.order_iff.mpr ⟨(h.equivS hW hM hE hI hsem hQ hSp).1,
    showsStuckS_of_teq hW hM hE hI hsem hI0 hQ hSp h⟩

include hW hM hE hI hsem hI0 in
/-- P7, both directions in the proposed five-clause no-fault order. -/
theorem equiv_of_teq (hQ : Monotone Q) (hSp : Monotone Sp)
    (h : M.TEqRev sem Q Sp s c d p) : NoFault.EquivS M sem Sp s c d p :=
  ⟨NoFault.of_observations (order_of_teq hW hM hE hI hsem hI0 hQ hSp h),
    NoFault.of_observations (order_of_teq hW hM hE hI hsem hI0 hQ hSp h.symm)⟩

/-- Read either bridge at exactly the same endpoint of the same observer.
Hidden final configurations and known names need not coincide. -/
theorem stuckAt_iff {q q' : E.Q} {t : A} {T : Tbl A W F} {o : Option F}
    (h : NoFault.EquivS M sem Sp s c d p) (sub : s ⊆ D) (start : Start E D T t p o q)
    (stop : StopOk sem Sp o) (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    StuckAt M sem E D (Cfg.one T t c p o) q q' ↔ StuckAt M sem E D (Cfg.one T t d p o) q q' :=
  ⟨(h.1.pool E D q t T o sub start stop fit).extra _ rfl q',
    (h.2.pool E D q t T o sub start stop (fits_one_iff.mp fit)).extra _ rfl q'⟩

include hW hM hE hI hsem in
/-- In a named, fitting pool with any number of live siblings, replace one
equivalent thread. Only the original whole pool must be known fault-free.
Apply P3 in reverse first to derive fault freedom of the new pool. -/
theorem stuckAt_setThr_iff {σ : Cfg A S W F X} {t : A} {q q' : E.Q}
    (eq : NoFault.EquivS M sem Sp s c d p) (sub : s ⊆ D) (slot : σ.pool.val t = some (c, p))
    (known : Known E D σ q) (fit : Fits sem σ (E.part q))
    (free : NoFault.Free M sem E (D, σ, q)) (stop : StopOk sem Sp (σ.tok.val t)) :
    StuckAt M sem E D σ q q' ↔ StuckAt M sem E D (σ.setThr t d p) q q' :=
  Proofs.stuckAt_setThr_iff hW hM hE hI hsem eq sub slot known fit free stop

end SSA.Refinement.TypedEndpoints
