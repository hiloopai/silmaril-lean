module

public import Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Path

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

variable {Act X Y : Type} {R : Act → Type} {p : Selector R}
    {c d e : Tree R X} {i j k : ℕ} {z u : Option X}

theorem ret_iff {x : X} : Path p (.ret x) i z j ↔ z = some x ∧ j = i := by
  constructor
  · generalize h : Tree.ret x = t
    intro q
    cases q with
    | ret y => exact ⟨congrArg _ (Tree.ret_inj h).symm, rfl⟩
    | bot => exact (Tree.bot_ne_ret _ h.symm).elim
    | node => exact (Tree.ret_ne_node _ _ _ h).elim
  · rintro ⟨rfl, rfl⟩; exact .ret ..

theorem bot_iff : Path p (⊥ : Tree R X) i z j ↔ z = none ∧ j = i := by
  constructor
  · generalize h : (⊥ : Tree R X) = t
    intro q
    cases q with
    | ret => exact (Tree.bot_ne_ret _ h).elim
    | bot => exact ⟨rfl, rfl⟩
    | node => exact (Tree.bot_ne_node _ _ h).elim
  · rintro ⟨rfl, rfl⟩; exact .bot ..

theorem node_iff {a : Act} {κ : R a → Tree R X} : Path p (.node a κ) i z j ↔
    ∃ b k, p a i = some (b, k) ∧ Path p (κ b) (i + k + 1) z j := by
  constructor
  · generalize h : Tree.node a κ = t
    intro q
    cases q with
    | ret => exact (Tree.ret_ne_node _ _ _ h.symm).elim
    | bot => exact (Tree.bot_ne_node _ _ h.symm).elim
    | node sel path =>
      obtain rfl := Tree.node_act_inj h
      obtain rfl := Tree.node_inj h
      exact ⟨_, _, sel, path⟩
  · rintro ⟨_, _, sel, path⟩; exact .node sel path

theorem mono (q : Path p c i z j) : i ≤ j := by
  induction q with
  | ret | bot => rfl
  | node _ _ ih => omega

theorem charged {x : X} (q : Path p c i (some x) j) (h : c ≠ Tree.ret x) : i < j := by
  cases q with
  | ret => exact (h rfl).elim
  | node _ path => have := mono path; omega

theorem det (q : Path p c i z j) (r : Path p c i u k) : z = u ∧ j = k := by
  induction q with
  | ret => obtain ⟨rfl, rfl⟩ := ret_iff.mp r; exact ⟨rfl, rfl⟩
  | bot => obtain ⟨rfl, rfl⟩ := bot_iff.mp r; exact ⟨rfl, rfl⟩
  | node sel _ ih =>
    obtain ⟨_, _, h, r'⟩ := node_iff.mp r
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (sel.symm.trans h))
    exact ih r'

variable {f g : X → Tree R Y} {v : Option Y}

theorem bind_iff : Path p (c.bind f) i v k ↔
    (Path p c i none k ∧ v = none) ∨
    ∃ x j, Path p c i (some x) j ∧ Path p (f x) j v k := by
  constructor
  · generalize h : c.bind f = t
    intro q
    induction q generalizing c with
    | ret y n =>
      rcases c.cases with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
      · rw [Tree.bot_bind] at h; exact (Tree.bot_ne_ret _ h).elim
      · rw [Tree.ret_bind] at h
        exact .inr ⟨x, n, .ret .., h.symm ▸ Path.ret ..⟩
      · rw [Tree.bind_node] at h; exact (Tree.ret_ne_node _ _ _ h.symm).elim
    | bot n =>
      rcases c.cases with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
      · exact .inl ⟨.bot .., rfl⟩
      · rw [Tree.ret_bind] at h
        exact .inr ⟨x, n, .ret .., h.symm ▸ Path.bot ..⟩
      · rw [Tree.bind_node] at h; exact (Tree.bot_ne_node _ _ h.symm).elim
    | @node a κ n b _ _ _ sel q ih =>
      rcases c.cases with rfl | ⟨x, rfl⟩ | ⟨a', κ', rfl⟩
      · rw [Tree.bot_bind] at h; exact (Tree.bot_ne_node _ _ h).elim
      · rw [Tree.ret_bind] at h
        exact .inr ⟨x, n, .ret .., h.symm ▸ Path.node sel q⟩
      · rw [Tree.bind_node] at h
        obtain rfl := Tree.node_act_inj h
        rcases ih (congrFun (Tree.node_inj h) b) with ⟨q, he⟩ | ⟨x, j, q, r⟩
        · exact .inl ⟨.node sel q, he⟩
        · exact .inr ⟨x, j, .node sel q, r⟩
  · have lift {c : Tree R X} {i j z} (q : Path p c i z j) :
        Path p (z.elim ⊥ f) j v k → Path p (c.bind f) i v k := by
      induction q with
      | bot => rw [Tree.bot_bind]; exact id
      | ret => rw [Tree.ret_bind]; exact id
      | node sel _ ih => rw [Tree.bind_node]; exact fun h => .node sel (ih h)
    rintro (⟨h, rfl⟩ | ⟨_, _, h, r⟩)
    · exact lift h (.bot k)
    · exact lift h r

theorem after {x : X} (q : Path p c i (some x) j) :
    Path p (c.bind f) i v k ↔ Path p (f x) j v k := by
  rw [bind_iff]
  constructor
  · rintro (⟨r, _⟩ | ⟨_, _, r, h⟩)
    · cases (det q r).1
    · obtain ⟨h₁, rfl⟩ := det q r
      obtain rfl := Option.some.inj h₁
      exact h
  · exact fun h => .inr ⟨_, _, q, h⟩

theorem bind_exits {y : Y} : Path p (c.bind f) i (some y) k ↔
    ∃ x j, Path p c i (some x) j ∧ Path p (f x) j (some y) k := by
  simp [bind_iff]

theorem bind_stops : Stops p (c.bind f) i ↔
    Stops p c i ∨ ∃ x j, Path p c i (some x) j ∧ Stops p (f x) j := by
  simp only [Stops, bind_iff, and_true]
  grind

theorem refl : Same p c c i := ⟨fun _ _ => Iff.rfl, Iff.rfl⟩

theorem symm (h : Same p c d i) : Same p d c i :=
  ⟨fun x j => (h.exits x j).symm, h.stops.symm⟩

theorem trans (h : Same p c d i) (r : Same p d e i) : Same p c e i :=
  ⟨fun x j => (h.exits x j).trans (r.exits x j), h.stops.trans r.stops⟩

theorem bind (h : Same p c d i)
    (cont : ∀ x j, Path p c i (some x) j → Same p (f x) (g x) j) :
    Same p (c.bind f) (d.bind g) i := by
  constructor
  · intro y k
    simp only [bind_exits, ← h.exits]
    exact exists_congr fun x => exists_congr fun j =>
      and_congr_right fun q => (cont x j q).exits y k
  · simp only [bind_stops, ← h.exits, ← h.stops]
    exact or_congr Iff.rfl (exists_congr fun x => exists_congr fun j =>
      and_congr_right fun q => (cont x j q).stops)

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
