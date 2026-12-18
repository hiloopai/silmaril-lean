module

public import Silmaril.SSA.StageForward.Rest.Thms
public import Silmaril.SSA.StagePrefix.Split.Thms
import Silmaril.SSA.StageValid.Collection.Thms

/-! Match the strict gate throughout an infinite marked run.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-forward.md`. -/

public section

universe u

namespace SSA.Pool.StageForward

open Nom SepAlg
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {t : 𝔸}
  {E : Env 𝔸 W Fml Y}

open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open SSA.Ve2a996fe.SC.Pool.Env (lazyOf)

variable [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {Rs : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {τ : A → X} {own : W → Finset 𝔸}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

open StagePrefix (flagged)
variable {R : Rel S E A X} {r₀ : RealSt S E A} {l₀ : LazySt S E X}
  {u₀ : Full S (SSA.SC.Pool.Env.liberal M sem E (fun _ => False))}

namespace Proofs

-- Lift only the segments ending in marked infinite suffixes. An
-- unmarked tail after a match belongs to the next finite segment.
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

private theorem walk_moves {α : Type u} {L : Sys α} {s l : α}
    (h : Relation.ReflTransGen (fun v w => L.move v false w) s l) : L.Reach s l :=
  Relation.ReflTransGen.mono (fun _ _ hm => Or.inr ⟨false, hm⟩) _ _ h

private abbrev forget {Q : Type u} (v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Q × Bool) :=
  (v.1, v.2.1, v.2.2.1)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [Nominal 𝔸 A] in
private theorem flag_step {H : Env 𝔸 W Fml (Y ⊕ A)} {ok : H.Q → Prop}
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × H.Q} (b : Bool)
    (hs : (sys M sem H).step u v) :
    (sys M sem (H.gate ok)).step (flagged u b) (flagged v b) := by
  cases hs with
  | @mk _ _ _ q _ _ _ _ fit step fresh =>
    exact EStep.mk (part := (H.gate ok).part) (q := (q, b)) fit step fresh

/-- Strict gated transfer with guarded responses. Only marked suffixes need
activity in the merged pool. -/
theorem gated_inf (hw : NomSepAlg.W1 𝔸 W) (hp : ∀ a, M.PersAct a)
    (resp : Responses M sem E own G Rs τ c Jr R)
    (good : ∀ K z p, G ⊆ K → (z, p) ∈ sumPost Set.univ (J K) → Jr z p)
    (ht : t ∈ r₀.1) (idle : r₀.2.2.1.pool = FMap.empty)
    (src : ∃ θ bs gh x, R θ bs gh x r₀ l₀) :
    let H := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
    let P := goOn M sem E (fun _ => False) (Tree.go c)
    let L := lazyOf M sem E G Rs (fun _ => False)
    BRel sem H (Tree.go c) r₀ u₀ →
    Valid M sem H (fun _ => Set.univ) (fun _ => ∅) t u₀ →
    Valid M sem P (fun K => sumPost Set.univ (J K)) (fun _ => ∅) t r₀ →
    Sound M sem L l₀ →
    (∀ u, (sys M sem H).Reach u₀ u → (sys M sem H).Inf u → t ∈ u.2.1.pool.dom) →
    (sys M sem (P.gate (fun _ => False))).Inf (flagged r₀ false) →
    (sys M sem (L.gate (fun _ => False))).Inf (flagged l₀ false) := by
  intro H P L br hv rv lv live hi
  let RG := P.gate (fun _ => False)
  let LG := L.gate (fun _ => False)
  let I := fun (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × RG.Q)
      (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × LG.Q) =>
    (sys M sem P).Reach r₀ (forget r) ∧ (sys M sem L).Reach l₀ (forget l) ∧
    r.2.2.2 = l.2.2.2 ∧ ∃ θ bs gh x, R θ bs gh x (forget r) (forget l)
  have out {v : RealSt S E A} (path : (sys M sem P).Reach r₀ v)
      (gone : Gone t v) : v.2.1.out = FMap.empty :=
    FMap.ext_val (funext ((rv.reach path).noOut gone v (.refl _)))
  have occ {v : RealSt S E A} (path : (sys M sem P).Reach r₀ v) :
      v.2.2.1.pool ≠ FMap.empty → Gone t v :=
    occupied (E := H) (d := Tree.go c) path ht idle rv
  refine lift_inf (I := I) ?_ ?_ ⟨.refl _, .refl _, rfl, src⟩ hi
  · rintro r l v ⟨path, left, same, θ, bs, gh, x, rel⟩ hs _
    obtain ⟨_, step, rfl⟩ := (gate_sim (E₀ := P) (fun _ => False)).step _ _ _ rfl hs
    have edge := Sys.Reach.step step
    have next := path.trans edge
    obtain ⟨θ', gh', w, tick, dst⟩ := resp.step _ _ _ _ _ _ _ rel step
      (StageValid.sound_safeActs (L := L) (w := forget l) lv left) (fun h => out next ((occ path h).reach edge))
    exact ⟨flagged w l.2.2.2, .step (flag_step l.2.2.2 tick), next,
      left.trans (.step tick), (gate_step_flag hs).trans same, θ', bs, gh', x, dst⟩
  · rintro r l v b ⟨path, left, same, θ, bs, gh, x, rel⟩ hm inf
    have start := resp.weak _ _ _ _ _ _ rel
    have flag := gate_move_flag hm
    have real : (sys M sem RG).move (flagged (forget r) r.2.2.2) b
        (flagged (forget v) (r.2.2.2 || b)) := by rw [← flag]; exact hm
    have mv := (StagePrefix.gate_move_iff (H := P)).mp real |>.1
    have edge := Sys.Reach.move mv
    have next := path.trans edge
    have tail : (sys M sem P).Inf (forget v) := (gate_sim (fun _ => False)).inf rfl inf
    obtain ⟨empty, active⟩ := live_rest hw hp br hv live next tail
    obtain ⟨θ', bs', gh', x', s, w, m, rest, eq, dst⟩ := resp.move _ _ _ _ _ _ _ _ rel mv
      (fun i z p h => good _ z p start.gKnown ((rv.reach path).here.2.out i z p h).2)
      empty (fun h => active ((occ path h).reach edge)) (fun h => out next (occ next h))
    obtain ⟨first, more⟩ := StagePrefix.gate_response start (resp.weak _ _ _ _ _ _ dst) eq real m rest
    rw [same] at first more flag
    exact ⟨_, _, first, walk_moves more, next, (left.trans (.move m)).trans (walk_moves rest),
      flag, θ', bs', gh', x', dst⟩

end Proofs

end SSA.Pool.StageForward
