module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.SSA.StageOccupied.Round.Thms
import Silmaril.SSA.StageOccupied.Response.Thms
public import Silmaril.SSA.StageForward.Transfer.Thms

/-! Active suffixes after the visible round has retired. Independent extension
of Neel Krishnaswami's split simulation. The segment argument adapts
Silmaril StageForward's proof of gated_inf. -/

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
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

open StageForward (RealSt LazySt RestSt Rel Responses)

variable {A X : Type u} [Nominal 𝔸 A] [Nominal 𝔸 X]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → X}
  {R : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {f : Y ⊕ X → Y} {post : Y ⊕ A → Part 𝔸 W Fml → Prop}

open StagePrefix (flagged)
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open SSA.Ve2a996fe.SC.Pool.Env (lazyOf)
variable {r₀ : RealSt S E A} {l₀ : LazySt S E X} {t : 𝔸}
  {u₀ : StageForward.Full S (SSA.SC.Pool.Env.liberal M sem E (fun _ => False))}

private theorem lift_inf {α β : Type u} {P : Sys α} {L : Sys β} {I : α → β → Prop}
    (step : ∀ r l r', I r l → P.step r r' → P.Inf r' → ∃ l', L.Reach l l' ∧ I r' l')
    (move : ∀ r l r' b, I r l → P.move r b r' → P.Inf r' →
      ∃ s l', L.move l b s ∧ L.Reach s l' ∧ I r' l')
    {r : α} {l : β} (rel : I r l) (hi : P.Inf r) : L.Inf l := by
  have walk {u v : α} {w : β} (h : P.Reach u v) (inf : P.Inf v) (src : I u w) :
      ∃ w', L.Reach w w' ∧ I v w' := by
    induction h with
    | refl => exact ⟨w, .refl _, src⟩
    | tail _ tr ih =>
      obtain ⟨w₁, path, dst⟩ := ih (.of_reach (.single tr) inf)
      rcases tr with hs | ⟨a, hm⟩
      · obtain ⟨w₂, steps, rel⟩ := step _ _ _ dst hs inf
        exact ⟨w₂, path.trans steps, rel⟩
      · obtain ⟨s, w₂, first, rest, rel⟩ := move _ _ _ a dst hm inf
        exact ⟨w₂, (path.trans (.move first)).trans rest, rel⟩
  refine ⟨fun v => ∃ x y, L.Reach v y ∧ I x y ∧ P.Inf x, ⟨r, l, .refl _, rel, hi⟩, ?_⟩
  rintro _ ⟨_, _, pre, src, inf⟩
  obtain ⟨r₁, r₂, path, tick, tail⟩ := inf.unfold
  obtain ⟨w₁, steps, mid⟩ := walk path (.of_move tick tail) src
  obtain ⟨s, w₂, mark, rest, dst⟩ := move _ _ _ _ mid tick tail
  exact ⟨w₁, s, pre.trans steps, mark, r₂, w₂, rest, dst, tail⟩

/-- If the real round has no workers and the rest is occupied, its
outbox is empty. Regardless of the code of the continuation, the
strict lazy gate admits an infinite marked suffix from either flag. -/
theorem suffix
    (hf : FwdHyp M sem E f own G R (fun _ => False) (Sum.map id τ) (Tree.go c) post)
    (no : NoNode E)
    (pair : FwdAt M sem E own G R (fun _ => False) (Sum.map id τ) (Tree.go c) θ pre gh x r₀ l₀)
    (loc : Local (M := M) (sem := sem) (E := E) (G := G) (Rs := R) (F := fun _ => False) l₀)
    (retired : r₀.2.1.pool = FMap.empty) (occ : r₀.2.2.1.pool ≠ FMap.empty) (b : Bool) :
    let H := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
    let P := goOn M sem E (fun _ => False) (Tree.go c)
    let L := lazyOf M sem E G R (fun _ => False)
    BRel sem H (Tree.go c) r₀ u₀ →
    Valid M sem H (fun _ => Set.univ) (fun _ => ∅) t u₀ →
    StageForward.Active M sem H t u₀ →
    (sys M sem P).Inf r₀ → (sys M sem (L.gate fun _ => False)).Inf (flagged l₀ b) := by
  intro H P L br valid active inf
  have src : Paired M sem E own G R τ c θ pre gh x r₀ l₀ := by
    refine ⟨pair, loc, ?_⟩
    intro a tree r e
    have eq := pair.round.pool a
    have empty : (θ • r₀.2.1).pool = FMap.empty := by
      change θ • r₀.2.1.pool = _
      rw [retired, FMap.smul_empty]
    rw [empty, e] at eq
    cases eq
  let K := L.gate (fun _ => False)
  let I := fun (r : RealSt S E A) (v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × K.Q) =>
    (sys M sem P).Reach r₀ r ∧ r.2.1.pool = FMap.empty ∧ r.2.2.1.pool ≠ FMap.empty ∧
      ∃ θ pre gh x l b, v = flagged l b ∧ Paired M sem E own G R τ c θ pre gh x r l
  refine lift_inf (I := I) ?_ ?_ ⟨.refl _, retired, occ, θ, pre, gh, x, l₀, b, rfl, src⟩ inf
  · rintro _ _ _ ⟨_, absent, _⟩ hs _
    cases hs with | mk _ hs _ =>
    have has := hs.mem_pool
    dsimp only at absent
    rw [absent] at has
    exact (Finset.notMem_empty _ has).elim
  · rintro r _ u b ⟨path, empty, busy, π, bs, ghost, y, l, flag, rfl, h⟩ hm hi
    have out : r.2.1.out = FMap.empty := h.1.phase.elim (fun bad => (busy bad.1).elim) (·.2.1)
    have next := path.trans (.move hm)
    have pool : u.2.1.pool = FMap.empty := by
      cases hm with | mk _ _ mv _ _ => exact mv.pool_eq.trans empty
    have box : u.2.1.out = FMap.empty := by
      cases hm with | mk _ _ mv _ _ =>
      dsimp only at out
      cases mv with
      | quiet | node => exact out
      | cont v _ _ => rw [out] at v; cases v
    obtain ⟨clear, _⟩ := StageForward.live_rest hf.back.w1 hf.back.pers br valid active next hi
    have stays : u.2.2.1.pool ≠ FMap.empty := by
      obtain ⟨v, path', dst⟩ := (resume_merge hf.back.w1 hf.back.pers).reach br (reach_resume_iff.mp next)
      have tail := (resume_merge hf.back.w1 hf.back.pers).inf dst (Sys3.inf_apart_false_iff.mp (inf_resume_iff.mp hi))
      rcases dst.pool_cases (active v path' tail) with bad|hit
      · rw [pool, box, FMap.dom_empty, FMap.dom_empty, Finset.union_empty] at bad
        exact (Finset.notMem_empty t bad).elim
      · intro idle
        rw [idle] at hit
        exact Finset.notMem_empty _ hit
    obtain ⟨ψ, cs, k, z, s, w, first, tail, ag, dst⟩ := (responses hf no).move _ _ _ _ _ _ _ _ h hm
      (fun _ _ _ e => by rw [out] at e; cases e) clear (fun _ => stays) (fun _ => box)
    have real : (sys M sem (P.gate fun _ => False)).move (flagged r flag) b (flagged u (flag || b)) :=
      StagePrefix.gate_move_iff.mpr ⟨hm, .inr (.inr (by intro _ _ _ e; rw [out] at e; cases e))⟩
    obtain ⟨matchEdge, rest⟩ := StagePrefix.gate_response h.1.toFwdAtW dst.1.toFwdAtW ag real first tail
    exact ⟨_, _, matchEdge, Relation.ReflTransGen.mono (fun _ _ e => Or.inr ⟨false, e⟩) _ _ rest,
      next, pool, stays, ψ, cs, k, z, w, flag || b, rfl, dst⟩
end SSA.Pool.StageOccupied.Proofs
