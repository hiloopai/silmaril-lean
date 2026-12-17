module

public import Silmaril.Proofs.SSA.RAInterference.Rules

/-! Extract placements from the closed denotation, including rewrites internal to bind. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

open RARelease.Traces

theorem closed_placed {P : RARelease.Traces.Beh n V X} {t : Trace n V}
    (seed : ∀ t x, t.Valid → P t x → Placed t.last x p t.first t.steps)
    (tr : RARelease.Traces.Close Rule P t x) : t.Valid ∧ Placed t.last x p t.first t.steps := by
  induction tr with
  | seed ok hit => exact ⟨ok, seed _ _ ok hit⟩
  | step _ r ok ih => exact ⟨ok, rules r ih.1 ok ih.2⟩

theorem idle (us : List (Mem n V)) (h : Placed w x p a xs) :
    Placed w x p a (us.map (fun μ => (μ, μ)) ++ xs) := by
  induction us with
  | nil => exact h
  | cons _ _ ih => exact .skip ih

theorem load_eval {i : Fin n} {v : V} (rd : Eval μ (.load i) a b v) :
    ∃ m ∈ μ, m.loc = i ∧ m.val = v ∧ a i ≤ m.time ∧ a ⊔ m.view = b := by
  cases rd with
  | ask m hm key can tail => cases tail; exact ⟨m, hm, key, rfl, can, rfl⟩

theorem reads_eval {code : Code n V X} {t : Trace n V} (h : reads code t x) :
    t.Valid ∧ ∃ us μ b, t.steps = (us ++ [μ]).map (fun μ => (μ, μ)) ∧
      Eval μ code t.first b x ∧ b ≤ t.last := by
  obtain ⟨a, us, w, rfl, hit⟩ := h
  have v := Abstract.valid (.seed hit)
  have ne : us ≠ [] := by rintro rfl; simpa [diagonal] using v.last
  rw [← List.dropLast_append_getLast ne] at hit
  obtain ⟨_, b, ev, le⟩ := trace_iff.mp hit
  exact ⟨v, us.dropLast, us.getLast ne, b, by rw [List.dropLast_append_getLast]; rfl, ev, le⟩

private theorem store_placed {i : Fin n} {v : V} {t : Trace n V} {y : Unit} (st : store i v t y) :
    Placed t.last y (.put i v (.ret ())) t.first t.steps := by
  refine (closed_placed ?_ st).2
  rintro t ⟨⟩ ok ⟨μ, m, eq, new, rfl, rfl, view, _⟩
  rw [eq]
  exact .put m new (ok.order.trans_eq view.symm) (.skip (.done view.le))

theorem necessary {t : Trace n V} (tr : p.concrete t x) :
    t.Valid ∧ Placed t.last x p t.first t.steps := by
  induction p generalizing t x with
  | ret r =>
    obtain ⟨v, us, μ, b, eq, ev, le⟩ := reads_eval tr
    cases ev
    refine ⟨v, ?_⟩
    rw [eq, List.map_append]
    exact idle us (.skip (.done le))
  | get i k ih =>
    refine closed_placed ?_ tr
    rintro _ x _ ⟨s, t, y, h, nxt, cmp, rfl⟩
    obtain ⟨_, us, μ, b, eq, ev, le⟩ := reads_eval h
    obtain ⟨m, hit, rfl, rfl, can, rfl⟩ := load_eval ev
    have get : Placed s.last m.val (.get m.loc .ret) s.first s.steps := by
      rw [eq, List.map_append]
      exact idle us (.get m hit can (.skip (.done le)))
    exact append (k := k) get (ih _ nxt).2 cmp
  | put i v k ih =>
    refine closed_placed ?_ tr
    rintro _ x _ ⟨s, t, y, st, nxt, cmp, rfl⟩
    exact append (k := fun _ => k) (store_placed st) (ih nxt).2 cmp

end SSA.RAInterference.Proofs
