module

public import Silmaril.Numeric.Expansion.Linear.Defs
import Silmaril.Numeric.Expansion.Thms
import Silmaril.Proofs.Numeric.Expansion.Linear.Arithmetic
import Silmaril.Proofs.Numeric.Expansion.Linear.Shape

/-! A priori nonoverlap on disjoint incoming streams, including zero
product residuals. The carry itself need not be separated from the stream.
-/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear

open Silmaril.Numeric.Expansion Silmaril.Numeric.Expansion.Linear

variable {α : Type} {o : Ops α} {f : Fast α} {b : Bands α} {xs ys zs ws : List α}
variable {a q x : α} {p : Pair α}

private def Pass (o : Ops α) (b : Bands α) (q : α) (xs zs : List α) : Prop :=
  Disjoint o b xs → Normal o b zs ∧
    ∀ k, (o.val q ≠ 0 → k ≤ b.low q) →
      (∀ x ∈ xs, o.val x ≠ 0 → k ≤ b.low x) → ∀ z ∈ zs, k ≤ b.low z

private theorem finish : Pass o b q [] (emit o q []) := by
  intro _
  refine ⟨emit_normal o b q, ?_⟩
  unfold emit
  split <;> simp_all

private theorem advance (hp : Separated o b q x p) (hz : o.val x = 0 → o.val p.lo = 0)
    (ht : Pass o b p.hi xs zs) : Pass o b q (x :: xs) (emit o p.lo zs) := by
  intro hd
  obtain ⟨hbelow, htail⟩ := List.pairwise_cons.mp hd
  obtain ⟨hn, hf⟩ := ht htail
  obtain ⟨hi, lo, gap⟩ := hp
  constructor
  · unfold emit
    split
    · exact hn
    · rename_i hl
      obtain ⟨_, hh, hx⟩ := gap hl
      refine normal_cons.mpr ⟨hl, hf _ (fun _ => hh) ?_, hn⟩
      exact fun y hy hn => hx.trans (hbelow y hy (mt hz hl) hn)
  · intro k hq hxs
    obtain ⟨hx, hrest⟩ := List.forall_mem_cons.mp hxs
    have hout := hf k (inherits hi hq hx) hrest
    unfold emit
    split
    · exact hout
    · rename_i hl
      exact List.forall_mem_cons.mpr ⟨inherits lo hq hx hl, hout⟩

theorem fastGaps_separated (g : FastGaps o f b) : SumSeparated (upOps o f) b := by
  intro q x p h
  obtain ⟨hm, hp⟩ := call_iff.mp h
  obtain ⟨hh, hl, hg⟩ := g _ _ _ hm hp
  change Separated o b q x p
  refine ⟨hh.imp_right Or.symm, hl.imp_right Or.symm, ?_⟩
  intro hn
  obtain ⟨hnz, h1, h2⟩ := hg hn
  exact ⟨hnz, h1.le, h2.le⟩

private theorem advance_fast (g : SumSeparated (upOps o f) b) (hp : call? o f x q = some p)
    (ht : Pass o b p.hi xs zs) : Pass o b q (x :: xs) (emit o p.lo zs) := by
  have hs : Separated o b q x p := g q x p hp
  refine advance hs ?_ ht
  intro hx
  have hq : o.val q = 0 := by simpa [hx] using (call_iff.mp hp).1
  simpa [Inherits, hx, hq] using hs.2.1

private theorem grow_pass (s : SumSeparated o b) (z : SumZero o)
    (h : grow? o xs q = some zs) : Pass o b q xs zs := by
  induction xs generalizing q zs with
  | nil => cases h; exact finish
  | cons x xs ih =>
    obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    exact advance (s _ _ _ hp) (fun hx => z _ _ _ hx hp) (ih hs)

theorem fastSumRaw_normal (s : SumSeparated o b) (z : SumZero o)
    (g : SumSeparated (upOps o f) b) (hd : Disjoint o b (merge o xs ys).tail)
    (h : fastSumRaw? o f xs ys = some zs) : Normal o b zs := by
  unfold fastSumRaw? at h
  generalize merge o xs ys = ts at h hd
  match ts with
  | [] => cases h; exact normal_nil o b
  | [x] => cases h; exact emit_normal o b x
  | x :: y :: ts =>
    obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨us, hu, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    exact (advance_fast g hp (grow_pass s z hu) hd).1

private theorem scaleFrom_pass (s : SumSeparated o b) (z : SumZero o)
    (g : SumSeparated (upOps o f) b)
    (h : scaleFrom? o f a q xs = some zs) :
    ∃ ws, components? o a xs = some ws ∧ Pass o b q ws zs := by
  induction xs generalizing q zs with
  | nil => cases h; exact ⟨[], rfl, finish⟩
  | cons x xs ih =>
    obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, hr, ht⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨ts, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    obtain ⟨ws, hw, hpass⟩ := ih hs
    exact ⟨p.lo :: p.hi :: ws, by simp [components?, hp, hw],
      advance (s _ _ _ hr) (fun hx => z _ _ _ hx hr) (advance_fast g hu hpass)⟩

theorem scaleRaw_normal (s : SumSeparated o b) (z : SumZero o)
    (g : SumSeparated (upOps o f) b)
    (hd : ∀ ws, components? o a xs = some ws → Disjoint o b ws)
    (h : scaleRaw? o f xs a = some zs) : Normal o b zs := by
  cases xs with
  | nil => cases h; exact normal_nil o b
  | cons x xs =>
    obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    obtain ⟨ws, hw, hpass⟩ := scaleFrom_pass s z g hs
    have hsep := hd (p.lo :: p.hi :: ws) (by simp [components?, hp, hw])
    obtain ⟨hbelow, hrest⟩ := List.pairwise_cons.mp hsep
    obtain ⟨hn, hf⟩ := hpass (List.pairwise_cons.mp hrest).2
    unfold emit
    split
    · exact hn
    · rename_i hl
      exact normal_cons.mpr ⟨hl, hf _ (hbelow p.hi (by simp) hl)
        (fun y hy => hbelow y (List.mem_cons_of_mem _ hy) hl), hn⟩

end Silmaril.Proofs.Numeric.Expansion.Linear
