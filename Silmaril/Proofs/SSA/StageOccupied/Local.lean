module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.StageOccupied.Family.Thms
import Silmaril.SSA.StageOccupied.Quiet.Thms
import Silmaril.SSA.StageForward.Entry.Move.Thms

/-! Local table fragment of Neel Krishnaswami's split transitions. -/

public section

universe u

namespace SSA.Pool.StageOccupied.Proofs

open Nom SepAlg
open SSA.Vf590ad4c.SC.Pool (FwdAtW FwdAt FwdMoveTo)
open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.SC.Pool (LibSt)
open SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {D B N : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
  {lb : MvLbl 𝔸 W Fml Zr} {z : Part 𝔸 W Fml}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}

private theorem stopPrivate (h : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (occ : q.1.pool ≠ FMap.empty) (tokens : x.pool.tok.dom ⊆ x.priv)
    {a : 𝔸} {p : Part 𝔸 W Fml}
    (work : BsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) q B N (.node (.stop a p)) q') :
    θ a ∈ x.priv := by
  have tok : a ∈ q.1.tok.dom := by
    cases work with | mk st _ =>
    cases st with
    | stop _ val _ | stopRest _ val _ _ => exact FMap.mem_dom_of_eq_some val
    | node _ lab _ => cases lab
  have active : θ a ∈ (θ • q.1).tok.dom := Finset.mem_map_of_mem _ tok
  have eq : (θ • q.1).tok = (bdPerm pre • x.pool).tok := h.rest.tok
  rw [eq] at active
  obtain ⟨i, mem, hi⟩ := Finset.mem_map.mp active
  have priv := tokens mem
  rcases h.phase with ⟨idle, _⟩ | ⟨_, _, inv⟩
  · exact (occ idle).elim
  · have fixed := h.proph.fix (inv.seenPriv priv) (Finset.disjoint_left.mp inv.privWait priv)
    exact (fixed.symm.trans hi) ▸ priv

theorem noOld {o o' : LibSt 𝔸 S W Fml Y E.Q} {t : MvLbl 𝔸 W Fml Y}
    (idle : o.pool.pool = FMap.empty) (old : SSA.SC.Pool.LbThr M sem E o B N t o') : False := by
  cases old with
  | out step _ _ _ =>
    dsimp only at idle
    cases step <;> simp only [idle, FMap.val_empty, reduceCtorEq] at *
  | own step _ _ _ =>
    have has := step.mem_pool
    dsimp only at idle
    rw [idle] at has
    exact Finset.notMem_empty _ has

/-- The copy and payload guards for these moves are automatic. -/
theorem move (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    (h : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (no : NoNode E) (inside : Inside (E := E) x)
    (locality : LocalTarget θ l.2.1 lb)
    (hf : FitsAt sem σ q.2.1 z) (obs : (Env.goOn M sem E F d).move q B N lb acc q')
    (mv : Move sem σ q.2.1 lb σ' q'.2.1) (fit : Fits sem σ' q'.2.1)
    (fresh : Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1))
    (good : ∀ s y p, σ.out.val s = some (y, p) → Jr y p)
    (out : q'.1.out = FMap.empty) (keep : q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty)
    (after : q'.1.pool ≠ FMap.empty → σ'.out = FMap.empty) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σ', q') l := by
  have dis (s : Finset 𝔸) : Disjoint s x.env.free := by
    rw [inside.2.1]; exact Finset.disjoint_empty_right _
  by_cases empty : q.1.pool = FMap.empty
  · exact StageForward.Entry.move H h empty hf obs mv fit fresh (fun _ _ _ => dis _)
      (fun _ _ _ _ => dis _) good after
  have retired : σ.out = FMap.empty := h.phase.elim (fun idle => (empty idle.1).elim) (·.2.1)
  rcases obs with ⟨worker, mark⟩|⟨t, rel, side⟩
  · cases worker with
    | resume _ _ _ =>
      cases mv with | cont e _ _ => rw [retired] at e; cases e
    | thr rel work =>
      refine restMove H h empty locality rel work mark hf mv fit fresh ?_ out (keep empty)
      intro a p eq
      subst lb
      cases rel
      exact stopPrivate h.toFwdAtW empty inside.2.2 work
  · have oldIdle : q.2.2.pool.pool = FMap.empty := by
      have eq : θ • q.2.2.pool.pool = FMap.empty := by
        have env : x.env = θ • q.2.2 := h.env
        exact (congrArg (fun u => u.pool.pool) env).symm.trans inside.1
      rw [← inv_smul_smul θ q.2.2.pool.pool, eq, FMap.smul_empty]
    have save := side
    obtain ⟨ρ, g, o⟩ := q
    obtain ⟨ρ', g', o'⟩ := q'
    cases side with
    | take _ e _ _ _ =>
      have eq : ρ.out = FMap.empty := h.restOut
      rw [eq] at e
      cases e
    | env act _ _ _ =>
      rcases act with ⟨old, _⟩|⟨lower, fr, pv⟩
      · exact (noOld oldIdle old).elim
      · cases rel with
        | quiet =>
          exact afterQuiet E fz own G Rs F τz d Jr H θ pre gh x D σ σ' _ _ B N .quiet z l acc
            h hf .quiet save lower fr pv mv fit fresh empty
        | node lab =>
          obtain ⟨_, _, _, _, _⟩ := o
          obtain ⟨_, _, _, _, _⟩ := o'
          cases lower with | env step _ _ _ => exact (no _ _ _ _ _ _ step).elim
        | cont _ _ _ bad => exact bad.elim

end SSA.Pool.StageOccupied.Proofs
