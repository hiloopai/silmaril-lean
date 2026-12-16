module

public import Silmaril.SSA.ClosedPoolSafety.Segments.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms
import Silmaril.Proofs.SSA.ClosedPoolSafety.Segments.Laws

/-!
# All-runs nonblocking implies Krishnaswami's segment predicate

After an arbitrary prefix with a moving environment, keep that environment
still. If no finite exit exists, the continuations without a finite exit
form a divergence witness. The choice of fresh representatives adapts
Neel Krishnaswami's `Machine.exists_step`.
-/

public section

universe u

namespace SSA.ClosedPoolSafety.Proofs

open Nom SepAlg Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]
  {D : Finset 𝔸} {c : Tree S.R X} {h : W} {E : Env 𝔸 W} {q : E.Q}

private theorem stillEnd (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    (hc : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) (hn : mustNb M X D c h) (hfit : E.Fits h q) :
    (∃ B x h', M.AExits E D c h q B ∅ x h' q) ∨ M.ADiv E.still D c h q := by
  by_cases he : ∃ B x h', M.AExits E D c h q B ∅ x h' q
  · exact .inl he
  right
  refine ADiv.coind (fun D c h q => (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) ∧ mustNb M X D c h ∧ E.Fits h q ∧
    ¬ ∃ B x h', M.AExits E D c h q B ∅ x h' q) ⟨hc, hn, hfit, he⟩ ?_
  rintro D c h q ⟨⟨s, hs⟩, hn, ⟨w, hj⟩, he⟩
  rcases c.cases with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact .inl rfl
  · exact (he ⟨∅, _, _, .ret _ _ _ _⟩).elim
  right
  have hok : ¬ obstruction M a h := fun e => hn ⟨_, _, _, _, .refl _ _, rfl, e⟩
  cases hst : M.step a w with
  | none => exact ((hP a).safe (fun e => hok (.inl e)) hj hst).elim
  | some O =>
    have hne : O ≠ ∅ := fun e => hok (.inr ⟨_, _, hj, hst.trans (congrArg some e)⟩)
    obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 hne
    obtain ⟨B, ⟨b, w'⟩, rfl, hd⟩ := Res.exists_rep_disjoint o (s ∪ supp w ∪ D)
    rw [← Res.mk_inter_supp] at ho
    let B' := B ∩ supp (𝔸 := 𝔸) (b, w')
    have hd' : Disjoint B' (s ∪ supp w ∪ D) := hd.mono_left Finset.inter_subset_left
    obtain ⟨hsw, hD⟩ := Finset.disjoint_union_right.1 hd'
    obtain ⟨hbs, hbw⟩ := Finset.disjoint_union_right.1 hsw
    have ht : M.Step (Tree.node a κ) w B' (κ b) w' :=
      ⟨a, κ, O, b, rfl, hst, ho, Finset.inter_subset_right, ⟨s, hs, hbs⟩, hbw, rfl⟩
    obtain ⟨v, hv, hn'⟩ := mustNb_step hW hP (D' := D ∪ B') hn hj ht
    obtain ⟨_, ht'⟩ := ht.stepN
    refine ⟨_, _, _, _, _, hj, ht, hv, hD, ⟨_, ht'.supports hs⟩, hn', ⟨_, hv⟩, ?_⟩
    rintro ⟨_, _, _, hx⟩
    exact he ⟨_, _, _, .step hj ht hv hD hx⟩

private theorem runInvariant (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {B N : Finset 𝔸} {c' : Tree S.R X} {h' : W} {q' : E.Q}
    (hr : M.ARuns E D c h q B N c' h' q')
    (hc : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) (hn : mustNb M X D c h) :
    (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c') ∧ mustNb M X (D ∪ B ∪ N) c' h' := by
  induction hr with
  | refl => exact ⟨hc, hn⟩
  | move _ _ _ _ _ ih => exact ih hc hn
  | step hj ht hv _ _ ih =>
    obtain ⟨_, hv', hn'⟩ := mustNb_step hW hP (D' := ∅) hn hj ht
    obtain rfl := join_cancel hv' hv
    obtain ⟨_, hs⟩ := hc
    obtain ⟨_, hst⟩ := ht.stepN
    exact ih ⟨_, hst.supports hs⟩ hn'

theorem mustNb_psiNb (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    (hc : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) (hn : mustNb M X D c h) : M.psiNb X D c h := by
  intro g w hj
  have laws := mustNb_laws hE hW hP
  have hw := laws.frame hn hj
  refine ⟨laws.safe hw, ?_⟩
  intro E _ D' q q' _ _ _ hfit B N t v hr
  obtain ⟨ht, hv⟩ := runInvariant hW hP hr hc hw
  rcases stillEnd hW hP ht hv (hr.fits hfit) with ⟨_, _, _, hx⟩ | hd
  · exact .inl ⟨_, _, _, _, (hr.trans hx.runs).exits rfl⟩
  · exact .inr ⟨_, _, _, _, hr, hd⟩

end SSA.ClosedPoolSafety.Proofs
