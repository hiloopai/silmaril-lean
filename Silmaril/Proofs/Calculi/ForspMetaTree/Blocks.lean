module

public import Silmaril.Proofs.Calculi.ForspMetaTree.Grouping
public import Silmaril.Calculi.ForspMeta.Thms

/-! # Host execution of the open dispatch certificate -/

@[expose] public section
namespace Silmaril.Calculi.ForspMetaTree.Proofs
open Forsp ForspMeta Elgot
open ForspElgot (classify)
open ForspTyped.Partial (Outcome result)

universe v
variable {S D P W : Type} {m : Type → Type v}

abbrev HEnv (S D P W : Type) := Env Name (Cell S D P W) Op
abbrev Frames (S D P W : Type) := List (HEnv S D P W)

def self : Val S D P W := .closure loop bindings

def caller (b : Val S D P W) : HEnv S D P W := (.fn, .closure b bindings) :: bindings

def block (b : Val S D P W) (xs : List (Val S D P W)) (es : Frames S D P W)
    (e : HEnv S D P W := bindings) : HostConfig S D P W :=
  ⟨.code b, ⟨e, xs, ()⟩, (es ++ [caller loop]).map fun env => (.nil, env)⟩

abbrev Joint (S D P W : Type) := ListConfig S D P W × Frames S D P W

def head (x : Joint S D P W) : HostConfig S D P W :=
  block loop (input 0 x.1 self) x.2

variable [DecidableEq S] (g : Rules S W)
  [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m] (h : GuestHandler m S D P W)
  (xs : List (Val S D P W)) (es : Frames S D P W)

theorem boot (c : ListConfig S D P W) :
    group g h (start c) = pure (.inr (head (c, []))) :=
  advance g h (n := 12) (r := .inl (.inr (head (c, [])))) rfl

theorem returns (e : HEnv S D P W) :
    group g h (block .nil xs es e) = pure (.inl (.ok ⟨caller loop, xs, ()⟩)) := by
  induction es generalizing e with
  | nil => exact advance g h (n := 2) (r := .inl (.inl (.ok ⟨caller loop, xs, ()⟩))) rfl
  | cons e' es ih =>
    exact (advance g h (n := 1) (r := .inr (block .nil xs es e')) rfl).trans (ih e')

theorem again (c : ListConfig S D P W) :
    group g h (block call (self :: input 0 c self) es) =
      pure (.inr (head (c, caller loop :: es))) :=
  advance g h (n := 5) (r := .inl (.inr (head (c, caller loop :: es)))) rfl

theorem branch (b : Bool) (y z : Block) :
    let code := if b then y.object else z.object
    group g h (block (Block.branch y z).object (.data (.bit b) :: xs) es) =
      group g h (block code xs (caller code :: es)) := by
  intro code
  apply advance g h (n := 9) (r := .inr (block code xs (caller code :: es)))
  cases b <;> cases y <;> cases z <;> rfl

theorem word (w : Word) (b : Block) (f : m (List (Val S D P W)))
    (hf : forward g h (.word w) ⟨bindings, xs, ()⟩ =
      f >>= fun ys => pure (.next, ⟨bindings, ys, ()⟩)) :
    group g h (block (Block.word w b).object xs es) =
      f >>= fun ys => group g h (block b.object ys es) := by
  let c : HostConfig S D P W := { block b.object xs es with ctrl := .force (.prim (Op.word w)) b.object }
  have hw : quiet g 1 (block (Block.word w b).object xs es) = some (.inr c) := by
    cases w <;> rfl
  rw [advance g h hw, Sum.elim_inr, groupStep]
  rw [part, partitionStepByTarget, body_eq]
  change (partitionTransfer inner <$> (forward g h (.word w) ⟨bindings, xs, ()⟩ >>=
    fun a => pure (classify (resume b.object c.kont a)))) >>= _ = _
  rw [hf]
  simp only [bind_assoc, pure_bind, bind_map_left]
  congr 1
  funext ys
  cases b <;> rfl

abbrev Move (S D P W : Type) := Outcome S D P W ⊕ ListConfig S D P W

/-- The leaves reached by the open block walk, interpreted in an arbitrary
monad. All replies must have well-formed continuations. -/
inductive Meaning : Exit S D P W → m (Move S D P W) → Prop where
  | ret (v) : Meaning (.ret (answer (result v))) (pure (.inl v))
  | call (c) : Meaning (.call (self :: input 0 c self)) (pure (.inr c))
  | ask {p s k f} (next : ∀ a, Meaning (k a) (f a)) :
      Meaning (.ask p s k) (h p s >>= f)

/-- Both moves project from one computation. Its live states remember
the host's additional tail frames. -/
def Coupled (x : m (Move S D P W)) (y : m (Target S D P W)) : Prop :=
  ∃ z : m (Outcome S D P W ⊕ Joint S D P W),
    Sum.map id Prod.fst <$> z = x ∧ Sum.map encode head <$> z = y

omit [DecidableEq S] [Iterate m] [LawfulElgotMonad m] in
theorem coupledBind {A : Type} {x : A → m (Move S D P W)} {y : A → m (Target S D P W)}
    (f : m A) (k : ∀ a, Coupled (x a) (y a)) : Coupled (f >>= x) (f >>= y) := by
  choose z hx hy using k
  exact ⟨f >>= z, by simp [hx], by simp [hy]⟩

theorem blocks (b : Block) {x : m (Move S D P W)} (hm : Meaning h (walk g b xs) x) :
    Coupled x (group g h (block b.object xs es)) := by
  induction b generalizing xs es x with
  | ret =>
    cases hm with
    | ret v =>
      rw [Block.object, returns]
      exact ⟨pure (.inl v), by simp, by simp [encode, answer, caller]⟩
  | call =>
    cases hm with
    | call c =>
      rw [Block.object, again]
      exact ⟨pure (.inr (c, caller loop :: es)), by simp, by simp⟩
  | branch y z iy iz =>
    simp only [walk] at hm
    split at hm
    · next b tail =>
      rw [branch]
      cases b
      · exact iz _ _ hm
      · exact iy _ _ hm
    · cases hm
  | word w b ih =>
    simp only [walk] at hm
    cases hv : invocation (.word w) xs with
    | none =>
      simp only [hv] at hm
      split at hm
      · next ys ho =>
        rw [word g h xs es w b (pure ys) (by simp [forward, hv, handler, ho]), pure_bind]
        exact ih ys es hm
      · cases hm
    | some req =>
      obtain ⟨p, st, tail⟩ := req
      rw [hv] at hm
      cases hm with
      | ask next =>
        rw [word g h xs es w b ((fun a => replyStack a tail) <$> h p st)
          (by simp [forward, hv]), bind_map_left]
        exact coupledBind (h p st) (fun a => ih _ es (next a))

end Silmaril.Calculi.ForspMetaTree.Proofs
