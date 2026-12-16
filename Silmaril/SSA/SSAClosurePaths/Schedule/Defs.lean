module

public import Silmaril.SSA.SSAClosurePaths.Defs

/-! # Counting the jumps emitted by ANF and strictification -/

@[expose] public section

namespace SSA.Closure.Paths

variable {M : Schema} (I : Runtime M) {Z : Type}

/-- A label with its typed actual argument. -/
inductive Target (I : Runtime M) (L : Ctx M.sig) where
  | mk {A} (l : Var L A) (a : I.val A)

variable {I} {N K L : Ctx M.sig} {X : Type}

def Target.map (ρ : Ren K L) : Target I K → Target I L
  | .mk i a => .mk (ρ i) a

def cat (f : Target I N → X) (g : Target I L → X) : Target I (N ++ L) → X
  | .mk i a => Var.appCases N (motive := fun _ => X) (fun j => f (.mk j a)) (fun j => g (.mk j a)) i

variable (I)

open Process

/-- Schedule a jump to each selected case arm, a jump to its join,
and a transfer on each iteration. Pure bindings take no jumps. -/
noncomputable def term {ε : Eff} {Γ : Ctx M.sig} {A : M.T}
    (t : Tm M.sig ε Γ A) (γ : I.ctx Γ) (k : I.val A → Process I Z) : Process I Z :=
  match t with
  | .var x => k (I.model.var x γ)
  | .unit => k ()
  | .pop p a => term a γ fun x => k (I.pop p x)
  | .eop f a => term a γ fun x => ask ⟨f, x⟩ fun y => k y.val
  | .let_ a b => term a γ fun x => term b (γ, x) k
  | .pair a b => term a γ fun x => term b γ fun y => k (x, y)
  | .letpair a b => term a γ fun x => term b ((γ, x.1), x.2) k
  | .inl a => term a γ fun x => k (.inl x)
  | .inr a => term a γ fun x => k (.inr x)
  | .case a b c => term a γ fun x =>
    tick (Sum.elim (fun y => term b (γ, y) (tick ∘ k)) (fun y => term c (γ, y) (tick ∘ k)) x)
  | .abort a => term a γ fun x => x.elim
  | .iter a b => term a γ (loop fun go x => term b (γ, x) fun y => tick (Sum.elim k go y))

/-- In ANF every case introduces an arm block. In a strict region
a case is part of a terminator and the jump is already explicit. -/
noncomputable def region (split : Bool) {Γ L : Ctx M.sig}
    (r : Rgn M.sig Γ L) (γ : I.ctx Γ) (k : Target I L → Process I Z) : Process I Z :=
  match r with
  | .br i a => term I a γ fun v => k (.mk i v)
  | .let_ a b => term I a γ fun x => region split b (γ, x) k
  | .letpair a b => term I a γ fun x => region split b ((γ, x.1), x.2) k
  | .case a b c => term I a γ fun x =>
    let y := Sum.elim (fun v => region split b (γ, v) k) (fun v => region split c (γ, v) k) x
    if split then tick y else y
  | .wh _ b W => region split b γ (cat (loop (fun go t =>
      match t with
      | .mk i v => region split (W i) (γ, v) (cat go k))) k)

/-- Lexical closures for one group of internal labels. -/
noncomputable def group (split : Bool) {Γ : Ctx M.sig}
    (W : Blocks M.sig Γ L N) (γ : I.ctx Γ) (k : Target I L → Process I Z) :
    Target I N → Process I Z :=
  loop fun go t => match t with
    | .mk i v => region I split (W i) (γ, v) (cat go k)

end SSA.Closure.Paths
