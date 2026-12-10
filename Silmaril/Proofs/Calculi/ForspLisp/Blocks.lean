module

public import Silmaril.Calculi.ForspLisp.Program
public import Silmaril.Calculi.Forsp.Thms

/-! # Simulation of the Forsp instruction abbreviations -/

@[expose] public section
namespace Silmaril.Calculi.ForspLisp.Proofs
open Host

abbrev Exec (p : Profile) (code : Obj) (ρ : Bindings) (xs : Stack) (n : Nat) (r : Result) :=
  Forsp.Runs rules (Forsp.graph (handler p)) n (.start code ρ xs ()) r

def self : Obj := .closure body bindings

def initial : Bindings := (.self, self) :: bindings

def Ready (ρ : Bindings) : Prop :=
  Forsp.lookup .self ρ = some self ∧ ∀ a, Forsp.lookup (.prim a) ρ = some (.prim a)

theorem primitives (a : Prim) : Forsp.lookup (.prim a) bindings = some (.prim a) := by
  cases a with
  | word w => cases w <;> rfl
  | _ => rfl

theorem ready : Ready initial := by
  refine ⟨rfl, fun a => ?_⟩
  simpa [initial, Forsp.lookup] using primitives a

variable {p : Profile} {ρ σ : Bindings} {xs ys zs : Stack} {v rest : Obj} {r : Result}
variable {n : Nat} {x : Name} {a : Prim}

theorem finish : Exec p .nil ρ xs 1 (.done ⟨ρ, xs, ()⟩) := .done .done

theorem quoted (h : Exec p rest ρ (v :: xs) n r) :
    Exec p (quote v rest) ρ xs (n + 1) r :=
  .step .quote h

theorem thunk {c : Obj} (spine : c.isSpine = true)
    (h : Exec p rest ρ (.closure c ρ :: xs) n r) :
    Exec p (.pair c rest) ρ xs (n + 1) r :=
  .step (.thunk spine) h

theorem prim (ha : Forsp.lookup (.prim a) ρ = some (.prim a))
    (ht : handler p a ⟨ρ, xs, ()⟩ = (.next, ⟨σ, ys, ()⟩))
    (h : Exec p rest σ ys n r) : Exec p (call (.prim a) rest) ρ xs (n + 2) r :=
  .step (.resolve (by simp [rules]) ha) (.step (.next ht) h)

theorem saved (ha : Forsp.lookup (.prim .pop) ρ = some (.prim .pop))
    (h : Exec p rest ((x, v) :: ρ) xs n r) : Exec p (pop x rest) ρ (v :: xs) (n + 3) r :=
  quoted (prim ha rfl h)

theorem loaded (ha : Forsp.lookup (.prim .push) ρ = some (.prim .push))
    (hv : Forsp.lookup x ρ = some v) (h : Exec p rest ρ (v :: xs) n r) :
    Exec p (push x rest) ρ xs (n + 3) r :=
  quoted (prim ha (by simp [handler, Forsp.pushName, hv]) h)

theorem invoked {c : Obj} {τ : Bindings} (hx : x ≠ .quote)
    (hv : Forsp.lookup x ρ = some (.closure c σ))
    (h : Exec p c σ xs n (.done ⟨τ, ys, ()⟩)) :
    Exec p (call x .nil) ρ xs (n + 3) (.done ⟨ρ, ys, ()⟩) :=
  .step (.resolve hx hv) (.step .call ((h.returnTo .nil ρ []).append finish))

theorem spine (b : Block) : b.code.isSpine = true := by cases b <;> rfl

/-- Stack operation of a finite block before the optional recursive call.
This symbolic execution function is only used in the proof. -/
def effect (p : Profile) : Block → Bindings → Stack → Option (Bool × Stack)
  | .stop, _, xs => some (false, xs)
  | .again, _, xs => some (true, xs)
  | .lit c b, ρ, xs => effect p b ρ (.data c :: xs)
  | .save x b, ρ, v :: xs => effect p b ((.var x, v) :: ρ) xs
  | .get x b, ρ, xs => (Forsp.lookup (.var x) ρ).bind fun v => effect p b ρ (v :: xs)
  | .op w b, ρ, xs => (w.apply p xs).bind fun ys => effect p b ρ ys
  | .test t y n, ρ, .data c :: xs =>
    if c.tag = t then effect p y ρ (.data c :: xs) else effect p n ρ (.data c :: xs)
  | _, _, _ => none

theorem chosen {t : Tag} {y z : Block} {c : Cell} (hr : Ready ρ)
    (h : Exec p (if c.tag = t then y else z).code ρ (.data c :: xs) n (.done ⟨σ, ys, ()⟩)) :
    ∃ τ, Exec p (Block.test t y z).code ρ (.data c :: xs) (n + 13) (.done ⟨τ, ys, ()⟩) := by
  let sel : Obj := .closure (if c.tag = t then y else z).code ρ
  have pick : handler p .choose
      ⟨ρ, .closure z.code ρ :: .closure y.code ρ :: .data (.flag (decide (c.tag = t))) ::
           .data c :: xs, ()⟩ = (.next, ⟨ρ, sel :: .data c :: xs, ()⟩) := by
    by_cases hc : c.tag = t <;> simp [handler, hc, sel]
  refine ⟨(.selected, sel) :: ρ, ?_⟩
  exact quoted (prim (hr.2 .hasTag) rfl (thunk (spine y) (thunk (spine z)
    (prim (hr.2 .choose) pick (saved (hr.2 .pop) (invoked (by decide) rfl h))))))

/-- Cost-bounded successful execution with a specified output stack.
The caller's environment is restored by the core call rule. -/
def Returns (p : Profile) (code : Obj) (ρ : Bindings) (xs zs : Stack) (budget : Nat) : Prop :=
  ∃ n ≤ budget, ∃ σ, Exec p code ρ xs n (.done ⟨σ, zs, ()⟩)

theorem simulate {b : Block} {go : Bool} {m : Nat}
    (hr : Ready ρ) (he : effect p b ρ xs = some (go, ys))
    (tail : if go then Returns p body bindings (self :: ys) zs m else ys = zs) :
    Returns p b.code ρ xs zs (m + b.cost) := by
  induction b generalizing ρ xs with
  | stop =>
    cases he
    change _ = zs at tail
    subst zs
    exact ⟨1, by simp [Block.cost], _, finish⟩
  | again =>
    cases he
    obtain ⟨i, hi, _, h⟩ := tail
    exact ⟨i + 6, by simp [Block.cost, hi], _,
      loaded (hr.2 .push) hr.1 (invoked (by decide) hr.1 h)⟩
  | lit c b ih =>
    obtain ⟨i, hi, _, h⟩ := ih hr he
    exact ⟨i + 1, by simp only [Block.cost]; omega, _, quoted h⟩
  | save x b ih =>
    cases xs with
    | nil => cases he
    | cons v xs =>
      have hr' : Ready ((.var x, v) :: ρ) := by simpa [Ready, Forsp.lookup] using hr
      obtain ⟨i, hi, _, h⟩ := ih hr' he
      exact ⟨i + 3, by simp only [Block.cost]; omega, _, saved (hr.2 .pop) h⟩
  | get x b ih =>
    simp only [effect, Option.bind_eq_some_iff] at he
    obtain ⟨_, hv, he⟩ := he
    obtain ⟨i, hi, _, h⟩ := ih hr he
    exact ⟨i + 3, by simp only [Block.cost]; omega, _, loaded (hr.2 .push) hv h⟩
  | op w b ih =>
    simp only [effect, Option.bind_eq_some_iff] at he
    obtain ⟨_, hw, he⟩ := he
    obtain ⟨i, hi, _, h⟩ := ih hr he
    exact ⟨i + 2, by simp only [Block.cost]; omega, _,
      prim (hr.2 (.word w)) (by simp [handler, hw]) h⟩
  | test t y z iy iz =>
    cases xs with
    | nil => cases he
    | cons v xs =>
      cases v with
      | data c =>
        have selected : Returns p (if c.tag = t then y else z).code ρ (.data c :: xs)
            zs (m + max y.cost z.cost) := by
          simp only [effect] at he
          split <;> simp_all only [↓reduceIte]
          · obtain ⟨i, hi, h⟩ := iy hr he
            exact ⟨i, by omega, h⟩
          · obtain ⟨i, hi, h⟩ := iz hr he
            exact ⟨i, by omega, h⟩
        obtain ⟨i, hi, _, h⟩ := selected
        exact ⟨i + 13, by simp only [Block.cost]; omega, chosen hr h⟩
      | _ => cases he

end Silmaril.Calculi.ForspLisp.Proofs
