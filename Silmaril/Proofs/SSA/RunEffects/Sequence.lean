module

public import Silmaril.SSA.RunEffects.Bounds.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Conc.RoRuns.Thms

/-!
# Sequencing a read-only prefix

Silmaril proof of the read-only sequencing proposal in Neel Krishnaswami's
`notes/concurrent/invariant-safety.md` §6 (M5), using his sequencing laws.
-/

public section

namespace SSA.RunEffects

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  {Mid : Set (X × Part A W F)}
include hw he hs

namespace Proofs

theorem matchPost (ro : Ro M sem (fun _ => ∅) D c p)
    (v : ValidRuns M sem (fun _ => Mid) (fun _ => ∅) D c p) :
    (∃ x, (x,p) ∈ Mid ∧ LeRet M sem D c (Tree.ret x) p) ∨ LeRet M sem D c ⊥ p := by
  rcases ro with ⟨x, le⟩ | le
  · by_cases post : (x,p) ∈ Mid
    · exact .inl ⟨x, post, le⟩
    -- Otherwise no named, fitting start exists. Use the bottom bound.
    have back := NoFault.Order.return_rigid hw he hs Observations.dead_laws.2
      (Refinement.RunOrder.of_leR le)
    have rev := (Refinement.RunOrder.leR_iff le.valid' le.valid).mpr back
    have vx := rev.validRuns hw (fun _ _ _ _ _ _ h => h) v
    have impossible : ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] K q t T o,
        D ⊆ K → Start E K T t p o q → ¬ Fits sem (Cfg.one T t c p o) (E.part q) := by
      intro E _ K q t T o sub start fit
      obtain ⟨z, f⟩ : Fits sem (Cfg.one T t (Tree.ret x : Tree (thrSigF A F S).R X) p o)
        (E.part q) := fits_one_iff.mp fit
      have h := vx.valid hw sub start (stopOk_empty o) ⟨z,f⟩
      exact post (h.ret_out f (FMap.val_single_self _ _)).2
    right
    refine ⟨le.valid, .bot _ _ _ _, showsLeS_iff.mpr ?_, ?_⟩
    · exact fun E _ K q t T o sub start _ fit => (impossible E K q t T o sub start fit).elim
    · exact fun E _ K q t T o sub start _ fit => (impossible E K q t T o sub start fit).elim
  · exact .inr le

variable (hp : ∀ a, M.PersAct a) (hi : M.NoInvent)
  {Y : Type u} [Nominal A Y] {k : X → Tree (thrSigF A F S).R Y}
  {π : Pred} {Q : Set (Y × Part A W F)}
include hp hi

theorem bind_ro (hk : FunSupports (↑D : Set A) k)
    (ro : Ro M sem (fun _ => ∅) D c p)
    (v : ValidRuns M sem (fun _ => Mid) (fun _ => ∅) D c p)
    (next : ∀ x, Supports (↑D : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) → (x,p) ∈ Mid →
      Holds M sem (fun _ => ∅) D (k x) p π ∧ ValidRuns M sem (fun _ => Q) (fun _ => ∅) D (k x) p) :
    Holds M sem (fun _ => ∅) D (c.bind k) p π ∧
      ValidRuns M sem (fun _ => Q) (fun _ => ∅) D (c.bind k) p := by
  have lift : ∀ b : Tree (thrSigF A F S).R X, LeRet M sem D c b p →
      ValidRuns M sem (fun _ => Q) (fun _ => ∅) D (c.bind k) p →
      ValidRuns M sem (fun _ => Q) (fun _ => ∅) D (b.bind k) p →
      LeRet M sem D (c.bind k) (b.bind k) p :=
    fun _ le h h' => LeRet.bind_left hw hp he hi hs hk (Finset.Subset.refl _) le
      (h.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
      (h'.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
  rcases matchPost hw he hs ro v with ⟨x, post, le⟩ | le
  · obtain ⟨fx, valid⟩ := next x le.valid'.sup post
    have vc : ValidRuns M sem (fun _ => {(x,p)}) (fun _ => ∅) D c p :=
      le.validRuns hw (fun _ _ _ _ _ _ h => h) (.ret le.valid'.sup fun _ _ => rfl)
    have vb : ValidRuns M sem (fun _ => Q) (fun _ => ∅) D (c.bind k) p := by
      apply ValidRuns.bind hw hp he hi hs hk (Finset.Subset.refl _) vc
      intro K y r sub _ eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact valid.mono sub
    have bound := lift _ le vb (by rwa [Tree.ret_bind])
    rw [Tree.ret_bind] at bound
    exact ⟨Holds.lower bound fx, vb⟩
  · have vc : ValidRuns M sem (fun _ => ∅) (fun _ => ∅) D c p :=
      le.validRuns hw (fun _ _ _ _ _ _ h => h) (.bot _ _ _ _)
    have vb : ValidRuns M sem (fun _ => Q) (fun _ => ∅) D (c.bind k) p :=
      ValidRuns.bind hw hp he hi hs hk (Finset.Subset.refl _) vc (fun _ _ _ _ _ h => h.elim)
    have bound := lift _ le vb (by rw [Tree.bot_bind]; exact .bot _ _ _ _)
    rw [Tree.bot_bind] at bound
    exact ⟨Holds.lower bound (Ro.bot.holds π), vb⟩

end Proofs
end SSA.RunEffects
