module

public import Silmaril.Proofs.SSA.RADKL.Transport

/-! Characterize the least closed denotations by running at the last snapshot.
Every read can be postponed since messages persist and no read publishes one. -/

@[expose] public section

namespace SSA.RADKL.Proofs

variable {n : ℕ} {V X : Type} {μ θ : Mem n V} {a b w : View n}
  {xs ys : List (Mem n V)} {p : Code n V X} {r : X} {P : Beh n V X}

theorem singleton (hm : ValidMem μ) (ha : Down μ a) (hw : Down μ w) (le : a ≤ w) :
    Valid a [μ] w := by
  exact ⟨by simpa, by simp, by simpa, ⟨μ, by simp, hw⟩, le⟩

theorem valid (h : Close P a xs w r) : Valid a xs w := by
  cases h <;> assumption

theorem valid_den (h : denote p a xs w r) : Valid a xs w := by
  cases p <;> exact valid h

theorem step_den {z} (h : denote p a xs w r) (rw : Rewrite a xs w b ys z)
    (ht : Valid b ys z) : denote p b ys z r := by
  cases p <;> exact Close.step h rw ht

private theorem bound (g : (xs ++ [μ]).Pairwise (· ⊆ ·)) {θ} (mem : θ ∈ xs ++ [μ]) :
    θ ⊆ μ := by
  rcases List.mem_append.mp mem with m | m
  · exact (List.pairwise_append.mp g).2.2 θ m μ (by simp)
  · simp [List.mem_singleton.mp m]

theorem closing (ht : Valid a xs w) :
    ∃ ys μ, xs = ys ++ [μ] ∧ Down μ w ∧ ∀ θ ∈ xs, θ ⊆ μ := by
  obtain ⟨θ, mem, down⟩ := ht.last
  have ne : xs ≠ [] := by rintro rfl; simp at mem
  generalize hx : xs.dropLast = ys
  generalize hm : xs.getLast ne = μ
  have eq : xs = ys ++ [μ] := by rw [← hx, ← hm, List.dropLast_append_getLast]
  subst xs
  exact ⟨ys, μ, rfl, down_mono (bound ht.grows mem) down, fun _ m => bound ht.grows m⟩

def Witness (p : Code n V X) : Beh n V X :=
  fun a xs w r => ∃ μ ∈ xs, ∃ b, Eval μ p a b r ∧ b ≤ w

private theorem mapped {f : View n → View n} {g : Mem n V → Mem n V}
    (ht : Valid a xs w) (h : Witness p a xs w r)
    (sim : ∀ μ ∈ xs, Matches f μ (g μ)) : Witness p (f a) (xs.map g) (f w) r := by
  obtain ⟨_, θ, eq, hw, large⟩ := closing ht
  have mem : θ ∈ xs := by simp [eq]
  obtain ⟨μ, hit, b, run, low⟩ := h
  have ev := extend run (large μ hit)
  have hm := ht.mem θ mem
  have ha := ht.first θ mem
  obtain ⟨z, moved, le⟩ := transport ev hm (sim θ mem) ha le_rfl
  exact ⟨g θ, List.mem_map.mpr ⟨θ, mem, rfl⟩, z, moved,
    le.trans (fun i => (sim θ mem).ordered (finish ev hm ha).1 hw i (low i))⟩

private theorem rewritten {z} (ht : Valid a xs w) (rule : Rewrite a xs w b ys z)
    (ht' : Valid b ys z) (h : Witness p a xs w r) : Witness p b ys z r := by
  cases rule with
  | loosen e d key val _ time le =>
    exact mapped (f := id) ht h fun _ _ => replaced [d] (by simp) key val time le
  | expel d e _ =>
    exact mapped (f := id) ht h fun _ _ =>
      replaced (d := e) [d, e] (by simp) rfl rfl rfl le_rfl
  | condense d e dov val present =>
    exact mapped ht h fun μ m => condensed dov val (present μ m) (ht.mem μ m)
      (ht'.mem _ (List.mem_map.mpr ⟨μ, m, rfl⟩))
  | stutter =>
    obtain ⟨μ, mem, ev⟩ := h
    exact ⟨μ, by simp_all only [List.mem_append, List.mem_cons]; tauto, ev⟩
  | mumble =>
    obtain ⟨μ, mem, ev⟩ := h
    exact ⟨μ, by simpa only [List.mem_append, List.mem_cons, ← or_assoc, or_self] using mem, ev⟩
  | rewind le =>
    obtain ⟨μ, mem, v, ev, up⟩ := h
    obtain ⟨u, ev', low⟩ := earlier ev (ht.mem μ mem) (ht.first μ mem) le
    exact ⟨μ, mem, u, ev', low.trans up⟩
  | forward le =>
    obtain ⟨μ, mem, u, ev, low⟩ := h
    exact ⟨μ, mem, u, ev, low.trans le⟩

theorem close_witness (h : Close P a xs w r)
    (seed : ∀ a xs w, Valid a xs w → P a xs w r → Witness p a xs w r) :
    Witness p a xs w r := by
  induction h with
  | seed ht s => exact seed _ _ _ ht s
  | step h rule ht ih => exact rewritten (valid h) rule ht (ih seed)

theorem read_witness {i : Fin n} {v : V} (h : read i a xs w v) :
    Witness (Code.load i) a xs w v := by
  refine close_witness h ?_
  rintro a xs w ht ⟨μ, m, rfl, hit, key, time, rfl, rfl⟩
  obtain ⟨d, hd, dk, dt, low⟩ := ht.first μ (by simp) i
  have eq := unique (ht.mem μ (by simp)) hit hd (key.trans dk.symm) (time.trans dt.symm)
  exact ⟨μ, by simp, _, .ask m hit key time.ge .ret, sup_le le_rfl (eq ▸ low)⟩

theorem witness (h : denote p a xs w r) : Witness p a xs w r := by
  induction p generalizing a xs w with
  | ret x =>
    refine close_witness h ?_
    rintro a xs w _ ⟨μ, rfl, rfl, rfl⟩
    exact ⟨μ, by simp, _, .ret, le_rfl⟩
  | ask i k ih =>
    refine close_witness h ?_
    rintro a xs w ht ⟨ys, zs, b, c, v, rfl, rd, bc, rest⟩
    obtain ⟨μ, hit, d, first, le⟩ := read_witness rd
    obtain ⟨θ, mem, t, ev, up⟩ := ih v rest
    have sub := (List.pairwise_append.mp ht.grows).2.2 μ hit θ mem
    have ok := valid_den rest
    obtain ⟨u, ev', low⟩ := earlier ev (ok.mem θ mem) (ok.first θ mem) (le.trans bc)
    cases first with
    | ask m hm key can done =>
      cases done
      exact ⟨θ, List.mem_append_right _ mem, _, .ask m (sub hm) key can ev', low.trans up⟩

theorem read_sound {i : Fin n} (hm : ValidMem μ) (ha : Down μ a)
    (m : Msg n V) (hit : m ∈ μ) (key : m.loc = i) (can : a i ≤ m.time) :
    read i a [μ] (a ⊔ m.view) m.val := by
  have hd := down_sup ha (hm.causal m hit)
  have same : m.time = (a ⊔ m.view) i := by
    subst i
    exact (max_eq_right can).symm
  have raw : read i (a ⊔ m.view) [μ] (a ⊔ m.view) m.val :=
    Close.seed (singleton hm hd hd le_rfl) ⟨_, m, rfl, hit, key, same, rfl, rfl⟩
  exact Close.step raw (.rewind le_sup_left) (singleton hm ha hd le_sup_left)

theorem seq_one {Y : Type} {K : X → Beh n V Y} {z : Y}
    (left : P a [μ] b r) (right : K r b [μ] w z)
    (hm : ValidMem μ) (ha : Down μ a) (hw : Down μ w) (le : a ≤ w) :
    seq P K a [μ] w z := by
  have two : Valid a [μ, μ] w := ⟨by simpa, by simp, by simpa, ⟨μ, by simp, hw⟩, le⟩
  have joined : seq P K a [μ, μ] w z :=
    Close.seed two ⟨[μ], [μ], b, b, r, rfl, left, le_rfl, right⟩
  exact Close.step joined (.mumble (xs := []) (ys := [])) (singleton hm ha hw le)

theorem sound (ev : Eval μ p a b r) (hm : ValidMem μ) (ha : Down μ a) :
    denote p a [μ] b r := by
  induction ev with
  | ret => exact Close.seed (singleton hm ha ha le_rfl) ⟨_, rfl, rfl, rfl⟩
  | ask m hit key can rest ih =>
    have hd := down_sup ha (hm.causal m hit)
    obtain ⟨hb, le⟩ := finish rest hm hd
    exact seq_one (read_sound hm ha m hit key can) (ih hd) hm ha hb (le_sup_left.trans le)

private theorem pad (ht : Valid a (xs ++ [μ]) w) (hw : Down μ w) (h : Close P a [μ] w r) :
    Close P a (xs ++ [μ]) w r := by
  induction xs with
  | nil => exact h
  | cons θ xs ih =>
    have tail : Valid a (xs ++ [μ]) w :=
      ⟨fun _ m => ht.mem _ (.tail θ m), (List.pairwise_cons.mp ht.grows).2,
        fun _ m => ht.first _ (.tail θ m), ⟨μ, by simp, hw⟩, ht.order⟩
    exact Close.step (ih tail) (.stutter (xs := [])) ht

theorem trace_iff : denote p a (xs ++ [μ]) w r ↔
    Valid a (xs ++ [μ]) w ∧ ∃ b, Eval μ p a b r ∧ b ≤ w := by
  constructor
  · intro h
    have ht := valid_den h
    obtain ⟨θ, m, b, ev, le⟩ := witness h
    exact ⟨ht, b, extend ev (bound ht.grows m), le⟩
  · rintro ⟨ht, b, ev, le⟩
    obtain ⟨θ, m, down⟩ := ht.last
    have hw := down_mono (bound ht.grows m) down
    have hm := ht.mem μ (by simp)
    have ha := ht.first μ (by simp)
    have last := step_den (sound ev hm ha) (.forward le) (singleton hm ha hw ht.order)
    cases p <;> exact pad ht hw last

/-- Any least closure realizing each exact single-transition trace and
admitting only bounded evaluations equals the decision tree denotation. -/
theorem same_den
    (real : ∀ μ a b r, ValidMem μ → Down μ a → Eval μ p a b r → Close P a [μ] b r)
    (obs : ∀ a xs w r, Close P a xs w r → Witness p a xs w r) : denote p = Close P := by
  funext a xs w r
  apply propext
  constructor
  · intro tr
    obtain ⟨ys, μ, rfl, hw, _⟩ := closing (valid_den tr)
    obtain ⟨ht, b, ev, le⟩ := trace_iff.mp tr
    have hm := ht.mem μ (by simp)
    have ha := ht.first μ (by simp)
    exact pad ht hw (Close.step (real μ a b r hm ha ev) (.forward le) (singleton hm ha hw ht.order))
  · intro tr
    have ht := valid tr
    obtain ⟨ys, μ, rfl, _, large⟩ := closing ht
    obtain ⟨θ, m, b, ev, le⟩ := obs _ _ _ _ tr
    exact trace_iff.mpr ⟨ht, b, extend ev (large θ m), le⟩

theorem included_iff {q : Code n V X} : Included p q ↔
    ∀ μ a b r, ValidMem μ → Down μ a → Eval μ p a b r → ∃ c, Eval μ q a c r ∧ c ≤ b := by
  constructor
  · intro inc μ a b r hm ha ev
    exact ((trace_iff (xs := [])).mp (inc _ _ _ _ (sound ev hm ha))).2
  · intro sim a xs w r tr
    obtain ⟨ys, μ, rfl, _⟩ := closing (valid_den tr)
    obtain ⟨ht, b, ev, le⟩ := trace_iff.mp tr
    obtain ⟨c, run, cmp⟩ := sim μ a b r (ht.mem μ (by simp)) (ht.first μ (by simp)) ev
    exact trace_iff.mpr ⟨ht, c, run, cmp.trans le⟩

end SSA.RADKL.Proofs
