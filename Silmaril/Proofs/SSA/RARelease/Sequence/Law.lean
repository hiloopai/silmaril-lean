module

public import Silmaril.SSA.RARelease.Sequence.Readback.Defs
import Silmaril.Proofs.SSA.RARelease.Sequence.Gap
import Silmaril.Proofs.SSA.RARelease.Sequence.Soundness

/-! DKL write-read elimination in the concrete model. Simulate each
primitive seed, replay all its rewrites, then account for the suffix
from the substituted return by Stutter and Forward. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Proofs

open RADKL Traces
variable {n : ℕ} {V X : Type} {s t : Trace n V} {i : Fin n} {v : V}

theorem valid_close {R} {P : Traces.Beh n V X} {x : X} (r : Traces.Close R P t x) : t.Valid := by
  cases r with
  | seed ok _ => exact ok
  | step _ _ ok => exact ok

private theorem store_back (st : store i v t ()) : (readback i v).concrete t v := by
  classical
  generalize () = x at st
  induction st with
  | @seed t _ ok hit =>
    obtain ⟨μ, m, steps, new, rfl, rfl, eq, update⟩ := hit
    obtain ⟨a, _, b⟩ := t
    dsimp at steps eq update
    subst b
    subst_vars
    have h := ok.mem (μ, extend μ m) (by simp [extend])
    have wr : Publishes μ a m := ⟨new,
      (ok.bound (μ, extend μ m) (by simp [extend]) m in_extend new).2.2, update, h.2.1⟩
    have rd : Eval (extend μ m) (.load m.loc) m.view m.view m.val := by
      refine .ask m in_extend rfl le_rfl ?_
      rw [sup_idem]; exact .ret
    have r : Run (readback m.loc m.val) μ a (extend μ m) m.view m.val := .put m wr (.get rd .ret)
    exact (r.sound h.1 (ok.first (μ, extend μ m) (by simp [extend]))).2
  | step _ rule ok ih => exact .step ih rule ok

private theorem add_passive {P : Traces.Beh n V X} {x : X} {a b : View n}
    {xs : List (Transition n V)} (tr : Traces.Close Rule P ⟨a, xs, b⟩ x)
    (ys : List (Mem n V)) {w} (le : b ≤ w)
    (ok : (Trace.mk a (xs ++ ys.map (fun μ => (μ, μ))) w).Valid) :
    Traces.Close Rule P ⟨a, xs ++ ys.map (fun μ => (μ, μ)), w⟩ x := by
  induction ys generalizing xs with
  | nil =>
    simp only [List.map_nil, List.append_nil] at ok ⊢
    exact .step tr (.forward le) ok
  | cons μ ys ih =>
    let zs := xs ++ [(μ, μ)]
    have eq : xs ++ (μ :: ys).map (fun m => (m, m)) = zs ++ ys.map (fun m => (m, m)) := by
      simp [zs]
    rw [eq] at ok ⊢
    apply ih _ ok
    have pre := valid_close tr
    have mid : (Trace.mk a zs b).Valid := by
      obtain ⟨u, hit, down⟩ := pre.last
      refine ⟨fun _ h => ok.mem _ (List.mem_append_left _ h),
        (List.pairwise_append.mp ok.grows).1, fun _ h => ok.first _ (List.mem_append_left _ h),
        ⟨u, List.mem_append_left _ hit, down⟩, pre.order, ?_⟩
      intro s hs m hm no
      rcases List.mem_append.mp hs with old | new
      · exact pre.bound _ old m hm no
      · cases List.mem_singleton.mp new
        exact (no hm).elim
    exact .step tr (by simpa [zs] using Rule.stutter (xs := xs) (ys := []) (μ := μ) (a := a) (w := b)) mid

theorem write_read (i : Fin n) (v : V) :
    Incl (forward i v).concrete (readback i v).concrete := by
  intro t x tr
  induction tr with
  | @seed t x ok hit =>
    obtain ⟨s, u, ⟨⟩, st, ret, le, rfl⟩ := hit
    have eq := ret_value ret
    subst x
    obtain ⟨a, xs, b, rfl, h⟩ := ret
    have order := (Abstract.valid (.seed h)).order
    exact add_passive (store_back st) xs (le.trans order) ok
  | step _ rule ok ih => exact .step ih rule ok

end SSA.RARelease.Sequence.Proofs
