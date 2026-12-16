module

public import Silmaril.Proofs.SSA.Refinement.TypedEndpoints.Sync
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeNode.Thms
public import Silmaril.SSA.Refinement.NoFault.Bridge.Fork.Thms
public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms

/-!
# Stuck endpoints at a common thread node

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.4,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. Adapts his
`LeSRev.thr` and uses Silmaril's five-clause fork congruence.
-/

public section

namespace SSA.Refinement.TypedEndpoints.Proofs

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

include hW hM hE hI hsem in
theorem node (hs : Monotone Sp) {k : ThrKind.{u}} {v : ThrKind.ArgF A F k}
    {f g : ThrKind.Ret A k → Tree (thrSigF A F S).R X}
    (hc : M.SafeDRev sem (fun _ => Set.univ) Sp s
      (Tree.node (⟨.inr k, v⟩ : (thrSigF A F S).Act) f) p)
    (hd : M.SafeDRev sem (fun _ => Set.univ) Sp s
      (Tree.node (⟨.inr k, v⟩ : (thrSigF A F S).Act) g) p)
    (cmp : ∀ r m G u, Gives sem s p k v r m G u →
      Observations.Order M sem {Observations.dead} (m.stop sem Sp) G (f r) (g r) u) :
    Observations.Order M sem {Observations.dead} Sp s
      (Tree.node (⟨.inr k, v⟩ : (thrSigF A F S).Act) f)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF A F S).Act) g) p := by
  by_cases fork : k = .fork
  · subst k
    obtain ⟨P, R⟩ : F × F := v
    apply (NoFault.on_safe hc hd).mp
    exact NoFault.LeS.fork hW hM hE hI hsem (.of_safe hc) (.of_safe hd)
      (fun a ha pc pp hpc join => NoFault.of_observations (cmp (.inr PUnit.unit) (.child R)
        (insert a s) pc ⟨pc, pp, hpc, join, a, ha, rfl, .inl ⟨rfl, rfl, rfl⟩⟩))
      (fun a ha pc pp pp' hpc join handle => NoFault.of_observations (cmp (.inl a) .main
        (insert a s) pp' ⟨pc, pp, hpc, join, a, ha, rfl, .inr ⟨rfl, rfl, handle⟩⟩))
  refine OpenLock.Correspondence.order_iff.mpr
    ⟨LeSRev.thr hW hM hE hI hsem (fun _ _ h => hs h) hc hd
      (fun r m G u h => (cmp r m G u h).base), ?_⟩
  -- The shadow returns the reply on the right. Its post records exactly
  -- the parts and known names allowed by the node's Gives clause.
  let a : (thrSigF A F S).Act := ⟨.inr k, v⟩
  let mark : ThrKind.Ret A k → Tree (thrSigF A F S).R (X ⊕ ThrKind.Ret A k) :=
    fun x => Tree.ret (.inr x)
  let shadow := Tree.bind (Tree.op (R := (thrSigF A F S).R) a) mark
  let post := fun D => {e : (X ⊕ ThrKind.Ret A k) × Part A W F | ∃ z, e.1 = Sum.inr z ∧
    (z, e.2) ∈ givesPost sem s p k v D}
  have shadowSafe : M.SafeDRev sem post Sp s shadow p := by
    have hm : FunSupports (↑(∅ : Finset A) : Set A) mark :=
      fun π _ x => by simp only [mark, Tree.smul_ret, Sum.smul_inr]
    exact Machine.SafeDRev.bind hm (Finset.empty_subset s) (safeD_op_givesRev fork hc)
      (fun _ z _ _ hz h => Machine.safeD_retRev (Machine.supports_ret_inr.mpr hz) ⟨z, rfl, h⟩)
  have mon : Monotone post := fun _ _ sub _ ⟨z, eq, ok⟩ =>
    ⟨z, eq, givesPost_mono _ _ sub ok⟩
  have fill (e : ThrKind.Ret A k → Tree (thrSigF A F S).R X) :
      Tree.bind shadow (Sum.elim Tree.ret e) = Tree.node a e := by
    unfold shadow
    erw [Tree.bind_assoc, Tree.op, Tree.bind_node]
    simp only [mark, Tree.ret_bind]
    rfl
  change ShowsStuckS M sem Sp s (Tree.node a f) (Tree.node a g) p
  rw [← fill f, ← fill g]
  rw [← fill f] at hc
  intro E _ D q t T o sub start stop fit q' hit
  have state := SyncRev.one (d' := g) (shadowSafe.weaken sub (fun _ _ h => mon h)
    (fun _ _ h => hs h)) (hc.weaken sub (fun _ _ _ => subset_rfl) (fun _ _ h => hs h)) stop fit
  refine sync_stuck hW hM hE hI hsem ?_ ?_ state (start.known (hc.supports.mono sub))
    start.id (by change StopOk sem Sp ((tokOne t o).val t); rwa [tokOne_val_self]) hit
  · rintro K L incl _ ⟨sub, sup, hm⟩
    exact ⟨sub.trans incl, supports_mono incl sup, mon incl hm⟩
  · rintro K r u ⟨_, _, x, e, G, incl, hg⟩
    obtain rfl : r = x := Sum.inr.inj e
    obtain ⟨base, extra⟩ := OpenLock.Correspondence.order_iff.mp (cmp r .main G u hg)
    exact ⟨base.mono (fun _ _ h => hs h) incl, extra.mono incl⟩

end SSA.Refinement.TypedEndpoints.Proofs
