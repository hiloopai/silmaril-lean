module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkPast.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Principal

/-! New joint-deadlock argument for Neel Krishnaswami's SC pool. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable {a t : 𝔸} {Q : Fml} {σ τ : Cfg 𝔸 S W Fml X} {pp pp' pq ps : Part 𝔸 W Fml}
  {cs ct : Tree (thrSigF 𝔸 Fml S).R X}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem commute {τ' : Cfg 𝔸 S W Fml X} {g g' l}
    (m : Move sem τ g l τ' g') (before : τ.th.val a = some (Q, .running))
    (after : τ'.th.val a = some (Q, .running)) (out : τ.out.val a = none) :
    Move sem (τ.stopThr a Q pq) g l (τ'.stopThr a Q pq) g' := by
  cases m with
  | quiet eq => exact .quiet eq
  | @node _ l T act hd =>
    have off : l.thrOf ≠ some a := by
      cases act with
      | fork b _ hn _ =>
        intro e
        obtain rfl := Option.some.inj e
        rw [hn.fork_inv.1] at before
        cases before
      | stop b _ _ _ _ st =>
        intro e
        obtain rfl := Option.some.inj e
        cases st
        have bad := (FMap.val_insert_self _ _ _).symm.trans after
        cases (Prod.mk.inj (Option.some.inj bad)).2
      | gone b _ _ _ hn _ =>
        intro e
        obtain rfl := Option.some.inj e
        rw [hn] at before
        cases before
      | node ok st =>
        cases st with
        | fork | stop => exact ok.elim
        | join | detach =>
          intro e
          obtain rfl := Option.some.inj e
          have bad := (FMap.val_erase_self _ _).symm.trans after
          cases bad
        | newlock | acquire | release | destroy => exact fun e => nomatch e
    have st := (act.thSet off (some (Q, .stopped pq))).1
    have sub : (τ.stopThr a Q pq).pool.dom ∪ (τ.stopThr a Q pq).out.dom ⊆ τ.pool.dom ∪ τ.out.dom :=
      Finset.union_subset_union_left (Finset.erase_subset ..)
    exact Move.node (σ := τ.stopThr a Q pq) st (hd.mono_right sub)
  | @cont _ i x p r ent hj j =>
    have ne : i ≠ a := fun eq => by subst i; rw [out] at ent; cases ent
    have eq : (τ.stopThr a Q pq).tok.val i = τ.tok.val i := FMap.val_erase_of_ne _ ne
    have both : ((τ.dropOut i).dropTok i).stopThr a Q pq =
        (((τ.stopThr a Q pq).dropOut i).dropTok i) :=
      drops (((τ.withTbl (τ.toTbl.thIns a (Q, .stopped pq))).dropThr a).dropOut i) i a
    rw [both, ← eq]
    exact Move.cont (σ := τ.stopThr a Q pq) ent (by simpa only [Cfg.tokPart, eq] using hj) j

variable [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {q : E.Q}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem move_stopped (h : FJThr a t Q cs ct (stopN κs) pp pp' pq ps σ τ)
    (fit : Fits sem (τ.stopThr a Q pq) (E.part q)) (named : E.Named D) (ha : a ∈ D)
    {acc v} (mv : (sys M sem E).move (D, σ, q) acc v) :
    ∃ w, (sys M sem E).move (D, τ.stopThr a Q pq, q) acc w := by
  obtain ⟨z, hF⟩ := fit
  obtain ⟨z₁, z', hFσ, e₁, hFτ, _, _⟩ := h.fits_stopped hF
  cases mv with
  | @mk _ _ σ₁ _ q' B N l z₀ hf env move fit' fresh =>
    obtain rfl := hf.prod.func hFσ.prod
    have off : a ∉ l.made := fun hm =>
      Finset.disjoint_left.mp fresh (named.fresh _ _ _ _ _ _ env hm) (Finset.mem_union_left _ ha)
    obtain ⟨τ₁, m, pair⟩ := h.move_up hFτ move off
    have ms := commute (pq := pq) m h.fj.th_a pair.fj.th_a (h.fj.out ▸ h.fj.no_out)
    obtain ⟨_, hF₁, _, _, haz⟩ := h.fits_down hFτ
    obtain ⟨_, hF₂⟩ := fit'
    obtain ⟨_, hF₂', _⟩ := pair.fits_up hF₂ (move.no_run hF₁ hF₂.prod haz off)
    have mem : pq ∈ sem Q := hF.good.stopped a Q pq (FMap.val_insert_self ..)
    have stop := Step.stop (M := M) (g := E.part q') pair.thr_a pair.fj.tok_a pair.fj.th_a mem
    exact ⟨_, .mk hF env ms (stop.fits ⟨_, hF₂'⟩) (by rwa [← e₁])⟩

end SSA.Refinement.Reorder.Proofs
