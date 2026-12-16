module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Match
public import Silmaril.SSA.AssertionCompleteness.Targets.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

variable {S : ActSig} {X Y Z : Type} {p : Selector S.R} {m : X → Tree S.R Z}
    {t : Tree S.R (Y ⊕ X)} {i j k : ℕ} {x : X} {y : Y} {z : Z}

private theorem right_path : Path p ((m x).bind (fun z => Tree.ret (.inr z : Y ⊕ Z))) i (some (.inr z)) j ↔
    Path p (m x) i (some z) j := by
  simp only [bind_exits, ret_iff, Option.some.injEq, Sum.inr.injEq]
  grind

private theorem hat_exit : Path p (t.bind (Machine.hat m)) i (some (.inl y)) j ↔
    Path p t i (some (.inl y)) j := by
  rw [bind_exits]
  constructor
  · rintro ⟨w | a, k, q, r⟩
    · obtain ⟨h, rfl⟩ := ret_iff.mp r
      obtain rfl := Sum.inl.inj (Option.some.inj h)
      exact q
    · obtain ⟨_, _, _, he⟩ := bind_exits.mp r
      cases (ret_iff.mp he).1
  · exact fun h => ⟨_, _, h, .ret ..⟩

private theorem hat_step : Path p (t.bind (Machine.hat m)) i (some (.inr z)) j ↔
    ∃ a k, Path p t i (some (.inr a)) k ∧ Path p (m a) k (some z) j := by
  rw [bind_exits]
  constructor
  · rintro ⟨w | a, k, q, r⟩
    · cases (ret_iff.mp r).1
    · exact ⟨a, k, q, right_path.mp r⟩
  · rintro ⟨a, k, q, r⟩; exact ⟨.inr a, k, q, right_path.mpr r⟩

private theorem no_stop {t : Tree S.R X} (r : Path p t i (some x) j) : ¬ Stops p t i := by
  rintro ⟨_, q⟩; cases (det q r).1

/-- A mediator can shift the clock. At a bounded clock it has only
finitely many inputs. Determinism of the selected path bounds its
output clock, without bounding the number of loop rounds. -/
private theorem bounded {P : X → ℕ → Prop}
    (fin : ∀ n, ∃ s : Finset X, ∀ a i, P a i → i ≤ n → a ∈ s) (n : ℕ) :
    ∃ l, ∀ x i z j, P x i → Path p (m x) i (some z) j → i ≤ n → j ≤ l := by
  classical
  obtain ⟨s, hs⟩ := fin n
  let cost (a : X × ℕ) :=
    if h : ∃ k z, Path p (m a.1) a.2 (some z) k then h.choose else 0
  refine ⟨(s ×ˢ (Finset.range (n + 1))).sup cost, fun x i z j hx q h => ?_⟩
  let a : X × ℕ := (x, i)
  have ex : ∃ k z, Path p (m a.1) a.2 (some z) k := ⟨j, z, q⟩
  have hcost : cost a = j := by
    rw [show cost a = ex.choose by simp only [cost, dite_eq_left ex]]
    exact (det ex.choose_spec.choose_spec q).2
  rw [← hcost]
  exact Finset.le_sup (Finset.mem_product.mpr ⟨hs _ _ hx h, Finset.mem_range.mpr (Nat.lt_succ_of_le h)⟩)

variable {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {P : X → ℕ → Prop}

theorem loop_sim
    (fin : ∀ n, ∃ s : Finset X, ∀ a i, P a i → i ≤ n → a ∈ s)
    (inv : ∀ x i a j, P x i → Path p (c x) i (some (.inr a)) j → P a j)
    (total : ∀ x i, P x i → ∃ z j, Path p (m x) i (some z) j)
    (eq : ∀ x i, P x i → Same p ((c x).bind (Machine.hat m)) ((m x).bind d) i)
    (hx : P x i) : Same p (Tree.dagger c x) ((m x).bind (Tree.dagger d)) i := by
  let link := fun x i z j => P x i ∧ Path p (m x) i (some z) j
  have h : Matches p c d link := by
    constructor
    · rintro x i z j ⟨hx, q⟩ y k
      exact hat_exit.symm.trans (((eq x i hx).exits ..).trans (after q))
    · rintro x i z j ⟨hx, q⟩
      have ha : Stops p ((c x).bind (Machine.hat m)) i ↔ Stops p (c x) i := by
        rw [bind_stops]
        refine ⟨fun h => ?_, Or.inl⟩
        rcases h with stop | ⟨a | b, k, r, stop⟩
        · exact stop
        · exact (no_stop (.ret ..) stop).elim
        · obtain ⟨_, _, ret⟩ := total b k (inv _ _ _ _ hx r)
          exact (no_stop (right_path.mpr ret) stop).elim
      exact ha.symm.trans ((eq x i hx).stops.trans (exists_congr fun _ => after q))
    · rintro x i z j ⟨hx, q⟩ a k r
      have ha := inv _ _ _ _ hx r
      obtain ⟨b, l, q'⟩ := total a k ha
      exact ⟨b, l, ⟨ha, q'⟩, (after q).mp (((eq x i hx).exits ..).mp (hat_step.mpr ⟨a, k, r, q'⟩))⟩
    · rintro x i z j ⟨hx, q⟩ b l r
      obtain ⟨a, k, r', q'⟩ := hat_step.mp (((eq x i hx).exits ..).mpr ((after q).mpr r))
      exact ⟨a, k, ⟨inv _ _ _ _ hx r', q'⟩, r'⟩
    · intro n
      obtain ⟨l, hl⟩ := bounded (p := p) (m := m) fin n
      exact ⟨l, fun _ _ _ _ h => hl _ _ _ _ h.1 h.2⟩
    · exact fun n => ⟨n, fun _ _ _ _ r => le_trans (mono r.2)⟩
  obtain ⟨z, j, q⟩ := total x i hx
  have r : link x i z j := ⟨hx, q⟩
  constructor
  · intro y k
    rw [after q]
    exact ⟨h.returned r, h.symm.returned r⟩
  · simp only [Stops, after q]
    exact ⟨h.stopped r, h.symm.stopped r⟩

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
