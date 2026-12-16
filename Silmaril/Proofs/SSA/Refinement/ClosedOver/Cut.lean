module

public import Silmaril.SSA.Refinement.ClosedOver.Defs
public import Silmaril.Proofs.SSA.Refinement.ClosedOver.Products

public section

namespace SSA.Refinement.ClosedOver.Proofs

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem W Fml X : Type}
  [NomSepAlg 𝔸 Mem] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

open ClosedOutcomes (Related)

-- The initialization and the node argument adapt Neel Krishnaswami's
-- RA/Inv.lean. The action premise now comes from the actual SC cut.
theorem init {s : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    {τ : Tok 𝔸 Fml} {m : Mem} {V : RA.View 𝔸}
    (hv : ValidRuns M sem Post (fun _ => ∅) s c k) (hsub : s ⊆ D)
    (hs : Start (Pool.Env.still X g) D Tbl.nil t₀ k none .unit)
    (hf : FitsAt sem (Cfg.closed t₀ c k) g (R.erase m, τ)) (hc : R.CurAt V k.1 m) :
    Linked R sem Post t₀ g D (St.init (Tree.forget c), Views.init V) m (Cfg.closed t₀ c k) := by
  refine ⟨Related.init R.sc_w1 hv hsub hs hf, ⟨?_, ?_, ?_⟩, Finset.mem_singleton_self _⟩
  · intro t c' p h
    have ht : t ∈ ({t₀} : Finset 𝔸) := FMap.mem_dom_of_eq_some h
    rw [Finset.mem_singleton] at ht
    subst t
    have e : some (c, k) = some (c', p) := (FMap.val_single_self _ _).symm.trans h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    rw [untid_self]
    exact hc
  · intro _ _ _ h; cases h
  · intro _ _ _ h; cases h

variable {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}

theorem local_ok {y : St 𝔸 S X} {w : W} (h : Related M sem Post t₀ g D y w σ)
    {t : 𝔸} {tr : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t = some (tr, p)) : ¬ ThrFault M sem D tr p (σ.tok.val t) :=
  fun bad => h.ok.nofault ⟨t, tr, p, ht, bad⟩

theorem fault_erases (inv : Linked R sem Post t₀ g D c m σ)
    (bad : RPoolFault R.MR c m) : M.PoolFault c.1 (R.erase m) := by
  obtain ⟨y, v⟩ := c
  rcases bad.cases R with sc | ⟨i, k, a, κ, node, race, _⟩
  · exact sc
  obtain ⟨a', f, p, ht, rfl, _⟩ := inv.rel.corr.node node (fun h => nomatch h)
  have enabled := not_thrFault_step (local_ok inv.rel ht)
  have cur := inv.cur.thr _ _ _ ht
  rw [untid_tid inv.rel.corr (St.mem_threads.mpr ⟨_, node⟩)] at cur
  obtain ⟨pm, ⟨rest, split⟩, eq, hc⟩ := cur
  exact (R.act_safe k a' hc (join_comm split) (by rwa [eq]) race).elim

-- The same argument preserves the idle frame *as an RA memory*, even
-- without a freshness restriction on this step (RA/Forward.lean).
theorem step_frame (inv : Linked R sem Post t₀ g D c m σ) (hs : RPoolStep R.MR c m B c' m')
    {q : Mem} (hq : Sub q m) (hg : Sub (R.erase q) g.1) : Sub q m' := by
  obtain ⟨τ, fit⟩ := inv.rel.whole
  cases hs with
  | @base y v i k a κ _ _ _ b V' node act _ _ =>
    obtain ⟨a', f, p, ht, hv, _⟩ := inv.rel.corr.node node (fun h => nomatch h)
    obtain rfl : a = a' := hv.symm
    have ui := untid_tid inv.rel.corr (St.mem_threads.mpr ⟨_, node⟩)
    obtain ⟨E, hE, split⟩ := others fit ht
    exact inv.cur.base_sub ht split.1 (not_thrFault_step (local_ok inv.rel ht))
      (by rw [ui]; exact act) hq (hg.trans (sub_env_of_others hE))
  | _ => exact hq

-- Use the supports of the continuations on the *extended run*. This
-- avoids imposing support or monotonicity on the indexed Post.
theorem next {y y' : St 𝔸 S X} {w w' : W} {σ' : Cfg 𝔸 S W Fml X}
    {t : 𝔸} {N : Finset 𝔸} (hr : Related M sem Post t₀ g D y w σ)
    (st : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp w))
    (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : (∀ t tr p, σ'.pool.val t = some (tr, p) → Supports (↑(D ∪ N ∪ supp w) : Set 𝔸) tr) →
      Corr t₀ (D ∪ N ∪ supp w) y' σ') :
    Related M sem Post t₀ g (D ∪ N ∪ supp w) y' w' σ' := by
  obtain ⟨_, fit⟩ := hr.whole
  exact hr.of_step st hd hw (hc (hr.future (RunG.single (.mk fit st hd))).2)

end SSA.Refinement.ClosedOver.Proofs
