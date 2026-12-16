module

public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Feedback

/-! Read-only sequences preserve the record as well as the heap. Adapted from Cycles/Behavior. -/

@[expose] public section
namespace SSA.HeapTest.Refill

variable {𝔸 X Y : Type} [DecidableEq 𝔸] {s t : State 𝔸}

def Above (s t : State 𝔸) := s.1.names ⊆ t.1.names ∧ s.2 = t.2

theorem Above.self : Above s s := ⟨Set.Subset.rfl, rfl⟩
theorem Above.trans {u : State 𝔸} (h : Above s t) (i : Above t u) : Above s u :=
  ⟨h.1.trans i.1, h.2.trans i.2⟩

def Same (s : State 𝔸) (f g : Cmd 𝔸 X) := ∀ t, Above s t → f t = g t

def emptyC : Cmd 𝔸 X := fun _ => ⟨fun _ _ => False, False⟩

def quiet : Option X → Cmd 𝔸 X
  | none => emptyC
  | some x => pureC x

def Has (f : Cmd 𝔸 X) (s : State 𝔸) := (f s).mark ∨ ∃ b x, (f s).out b x

def Safe (P : X → State 𝔸 → Prop) (s : State 𝔸) (f : Cmd 𝔸 X) :=
  ∀ b x t, (f s).out b (x, t) → P x t

/-- Totality requires a mark or an outcome. For a read-only grade the entire answer
reduces uniformly on larger worlds to the same optional pure result. -/
structure Good (total ro : Prop) (P : X → State 𝔸 → Prop) (Q : X → Prop)
    (s : State 𝔸) (f : Cmd 𝔸 X) : Prop where
  safe : Safe P s f
  has : total → Has f s
  read : ro → ∃ v, Same s f (quiet v) ∧ ∀ x, v = some x → P x s ∧ Q x

variable {P P' : X → State 𝔸 → Prop} {Q Q' : X → Prop} {f f' : Cmd 𝔸 X}
  {U : Y → State 𝔸 → Prop} {V : Y → Prop} {g g' : X → Cmd 𝔸 Y} {a b c d : Prop}

theorem pure_has (x : X) : Has (pureC x) s := by
  obtain ⟨E, j⟩ := s.1.next
  exact .inr ⟨false, (x, E, s.2), pure_out.mpr ⟨rfl, j, rfl, rfl⟩⟩

theorem Good.mono (h : Good a b P Q s f) (i : c → a) (j : d → b)
    (p : ∀ x t, P x t → P' x t) (q : ∀ x, d → Q x → Q' x) : Good c d P' Q' s f := by
  refine ⟨fun k x t z => p x t (h.safe k x t z), fun k => h.has (i k), ?_⟩
  intro k
  obtain ⟨v, e, l⟩ := h.read (j k)
  exact ⟨v, e, fun x m => ⟨p x s (l x m).1, q x k (l x m).2⟩⟩

theorem Good.down (h : Good a b P Q s f) (j : d → b) : Good a d P Q s f :=
  h.mono id j (fun _ _ => id) (fun _ _ => id)

theorem Good.transfer (h : Good a b P Q s f) (e : Same s f f') (i : Good c d P Q s f') :
    Good a d P Q s f := by
  refine ⟨h.safe, h.has, fun k => ?_⟩
  obtain ⟨v, j, u⟩ := i.read k
  exact ⟨v, fun t ht => (e t ht).trans (j t ht), u⟩

theorem Safe.seq (h : Safe P s f) (j : ∀ x t, P x t → Safe U t (g x)) : Safe U s (seq f g) := by
  rintro _ y t ⟨b, c, ⟨x, u⟩, p, q, _⟩
  exact j x u (h b x u p) c y t q

theorem Safe.cong (h : Safe P s f) (j : ∀ x t, P x t → g x t = g' x t) :
    Refill.seq f g s = Refill.seq f g' s :=
  Ans.congrBind fun b ⟨x, t⟩ k => j x t (h b x t k)

theorem Has.seq (h : Has f s) (j : ∀ b x t, (f s).out b (x, t) → Has (g x) t) :
    Has (seq f g) s := by
  rcases h with i | ⟨b, ⟨x, t⟩, i⟩
  · exact .inl (.inl i)
  rcases j b x t i with k | ⟨c, y, k⟩
  · exact .inl (.inr ⟨b, (x, t), i, k⟩)
  · exact .inr ⟨_, y, b, c, (x, t), i, k, rfl⟩

@[simp] theorem empty_seq (g : X → Cmd 𝔸 Y) : seq emptyC g = emptyC := by
  ext <;> simp [seq, emptyC, Ans.bind]

@[simp] theorem wait_quiet (v : Option X) : wait (quiet (𝔸 := 𝔸) v) = quiet v := by
  cases v with
  | none => ext <;> simp [wait, seq, pureC, run, Ans.bind, quiet, emptyC]
  | some x => exact wait_run ..

theorem Same.after {x} (h : Same s f (pureC x)) (i : Same s (g x) (g' x)) :
    Same s (seq f g) (seq (pureC x) g') := by
  intro t j
  simp only [seq, h t j]
  apply Ans.congrBind
  rintro b ⟨y, u⟩ p
  obtain ⟨_, k, rfl, e⟩ := pure_out.mp p
  exact i u (j.trans ⟨k.1, e.symm⟩)

theorem Same.use {x} (h : Same s f (pureC x)) (i : wait (g x) = g x) :
    Same s (seq f g) (g x) := by
  have j := h.after (g := g) (g' := g) (fun _ _ => rfl)
  rwa [pure_seq, i] at j

theorem Same.none (h : Same s f emptyC) (g : X → Cmd 𝔸 Y) : Same s (seq f g) emptyC := by
  intro t j
  rw [← empty_seq g, seq, h t j]
  rfl

theorem Good.seq (h : Good a b P Q s f)
    (k : ∀ x t, P x t → Good a (Q x) U V t (g x)) : Good a b U V s (seq f g) := by
  refine ⟨h.safe.seq (fun x t j => (k x t j).safe),
    fun i => (h.has i).seq (fun c x t j => (k x t (h.safe c x t j)).has i), ?_⟩
  intro i
  obtain ⟨_|x, e, j⟩ := h.read i
  · exact ⟨none, e.none g, by simp⟩
  obtain ⟨p, q⟩ := j x rfl
  obtain ⟨v, l, m⟩ := (k x s p).read q
  have u := e.after (g := g) (g' := fun _ => quiet v) l
  rw [pure_seq, wait_quiet] at u
  exact ⟨v, u, m⟩

end SSA.HeapTest.Refill
