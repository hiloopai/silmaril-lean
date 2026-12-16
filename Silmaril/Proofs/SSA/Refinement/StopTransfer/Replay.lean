module

public import Silmaril.Proofs.SSA.Refinement.StopTransfer.Steps
public import Silmaril.Proofs.SSA.Refinement.StopTransfer.Probe

/-! Finite replay and collection of a stopped part in Neel Krishnaswami's pool model.
Independent proof for *ssa-v2*, invariant-safety §§1.1, 4, 5. -/

@[expose] public section

namespace SSA.Refinement.StopTransfer.Proofs

open Nom SepAlg Pool Filter
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] {S : ActSig.{u}}

variable [Infinite A] [NomSepAlg A W] [Nominal A F]
  {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {t a i : A} {φ : F} {p r g z : Part A W F}
  {c : Tree (thrSigF A F S).R X}

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {E : Pool.Env A W F X} {u v : Finset A × Cfg A S W F X × E.Q}
  {D K : Finset A} {q : E.Q}

/-- Add just the fresh id to the knowledge component. -/
def embed (t a : A) (φ : F) (u : Finset A × Cfg A S W F X × E.Q) :
    Finset A × Cfg A S W F X × (probe E t a φ).Q :=
  (insert a u.1, relay t a φ u.2.1, .inl u.2.2)

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] in
private theorem no_stop (l : MvLbl A W F X) :
    ∀ᶠ a in cofinite, ∀ r, l ≠ .node (.stop a r) := by
  by_cases h : ∃ i r, l = .node (.stop i r)
  · obtain ⟨i, r, rfl⟩ := h
    exact (eventually_cofinite_ne i).mono fun a ha _ he =>
      ha (Lbl.stop.inj (MvLbl.node.inj he)).1.symm
  · exact .of_forall fun a r he => h ⟨a, r, he⟩

/-- The forbidden ids form a finite set since the prefix is finite.
In particular there is no restriction on the original observer's moves. -/
theorem replay (hr : (sys M sem E).Reach u v) (known : t ∈ u.1)
    (token : u.2.1.tok.val t = some φ) (live : t ∈ v.2.1.pool.dom) :
    ∀ᶠ a in cofinite, (sys M sem (probe E t a φ)).Reach (embed t a φ u) (embed t a φ v) := by
  induction hr with
  | refl => exact .of_forall fun _ => .refl _
  | tail run tr ih =>
    rcases tr with st | ⟨acc, mv⟩
    · cases st with
      | @mk D σ τ q i B N z hf st fresh =>
        have no := Finset.disjoint_right.mp fresh (Finset.mem_union_left _ (reach_names run known))
        have ht := (Finset.mem_union.mp (st.pool_dom live)).resolve_right no
        have hk := (NoFault.live_token known run ht).trans token
        filter_upwards [ih ht, relay_fit hf ht hk, step st hf ht hk live,
          B.eventually_cofinite_notMem] with a prev fit lifted ha
        apply prev.tail
        left
        have fr : Disjoint B (insert a D ∪ supp z.1) := by simpa [ha] using fresh
        have tr := EStep.mk (part := (probe E t a φ).part) (q := .inl q)
          (D := insert a D) fit.1 lifted fr
        simpa only [sys, embed, pad, Finset.insert_union] using tr
    · cases mv with
      | @mk D σ τ q q' B N l z hf hm mv after fresh =>
        have ht := mv.pool_eq ▸ live
        have hk := (NoFault.live_token known run ht).trans token
        obtain ⟨w, hw⟩ := after
        filter_upwards [ih ht, relay_fit hf ht hk, move mv hf hw ht hk,
          relay_fit hw live ((mv.tok_of hf.out ht).trans hk),
          B.eventually_cofinite_notMem, no_stop l] with a prev fit lifted next ha safe
        apply prev.tail
        right
        refine ⟨acc, ?_⟩
        have fr : Disjoint B (insert a D ∪ supp z.1) := by simpa [ha] using fresh
        have tr := EMove.mk (part := (probe E t a φ).part)
          (mv := fun q B N l q' => (probe E t a φ).move q B N l acc q')
          (q := .inl q) (q' := .inl q') (D := insert a D)
          fit.1 (Record.follow hm safe) lifted ⟨_, next.1⟩ fr
        simpa only [sys, embed, pad, Finset.insert_union] using tr

/-- The join consumes the new handle and returns the part left in the table. -/
private theorem collect (h : Fits sem σ (pad t a φ (E.part q)))
    (tab : σ.th.val a = some (φ, .stopped r)) {b : Part A W F}
    (hb : Join (E.part q) (runTok W t φ) b)
    (hj : Join b (hdl W a φ) (pad t a φ (E.part q))) :
    ∃ g, Covers M sem (probe E t a φ) D σ (.inl q) (.inr (r, g)) := by
  obtain ⟨z, hf⟩ := h
  obtain ⟨_, _, _, he, _, hg⟩ :=
    hf.prod.take2 Cfg.env_mem_slots (Cfg.ent_mem_slots.mpr (FMap.mem_dom_of_eq_some tab)) (by simp)
  rw [Cfg.part_ent_of tab] at he
  obtain ⟨_, hv, _⟩ := join_assoc' hg he
  obtain ⟨g, hr, _⟩ := join_assoc (join_comm hj) hv
  have ha := TAct.join (sem := sem) a φ r hj tab hr
  have hm := Move.node (σ := σ) (l := .join a r) (.node trivial ha) (Finset.disjoint_empty_left _)
  have fit := ha.fitsAt_env trivial hf
  have mv := EMove.mk (part := (probe E t a φ).part)
    (mv := fun q B N l q' => (probe E t a φ).move q B N l false q')
    (D := D) (q := .inl q) (q' := .inr (r, g)) hf (Record.collect hb hr) hm fit
    (Finset.disjoint_empty_left _)
  exact ⟨g, _, _, (Sys.Reach.refl _).tail (.inr ⟨false, mv⟩)⟩

variable {κ : (thrSigF A F S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF A F S).R X}

/-- In the probe the last stop is always attached, even if in the
original pool the principal had been detached. -/
theorem finish (hf : FitsAt sem σ (E.part q) z)
    (node : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, r))
    (tok : σ.tok.val t = some φ) (hm : r ∈ sem φ) (D : Finset A) :
    ∀ᶠ a in cofinite, ∃ g,
      Covers M sem (probe E t a φ) (insert a D) (relay t a φ σ) (.inl q) (.inr (r, g)) := by
  filter_upwards [relay_fit hf (FMap.mem_dom_of_eq_some node) tok] with a fit
  have hi := here node t a φ
  rw [Equiv.swap_apply_left] at hi
  have hk : (relay t a φ σ).tok.val a = some φ := by simpa [relay, rekey] using tok
  have st := Step.stop (M := M) (g := pad t a φ (E.part q)) hi hk (FMap.val_insert_self ..) hm
  have tr := EStep.mk (part := (probe E t a φ).part) (D := insert a D)
    (q := .inl q) fit.1 st (Finset.disjoint_empty_left _)
  obtain ⟨_, hb, hj⟩ := fit.2
  obtain ⟨g, K, τ, run⟩ := collect (M := M) (D := insert a D ∪ ∅ ∪ supp z.1)
    (st.fits ⟨_, fit.1⟩) (FMap.val_insert_self ..) hb hj
  exact ⟨g, K, τ, ((Sys.Reach.refl _).tail (.inl tr)).trans run⟩

end SSA.Refinement.StopTransfer.Proofs
