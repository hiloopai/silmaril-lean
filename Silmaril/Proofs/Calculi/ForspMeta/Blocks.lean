module

public import Silmaril.Proofs.Calculi.ForspMeta.Relation

/-!
# Certificates for words and branches

The finite walk stops before a recursive call. At an invocation it
records a continuation for every possible reply.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspMeta.Proofs
open Forsp

variable {S D P W : Type}

abbrev HEnv (S D P W : Type) := Env Name (Cell S D P W) Op
abbrev HCfg (S D P W : Type) := ListConfig Name (Cell S D P W) Op Unit
abbrev HResult (S D P W : Type) := ListResult Name (Cell S D P W) Op Unit

def self : Val S D P W := .closure Program.loop.object bindings

def caller (body : Val S D P W) : HEnv S D P W :=
  (.fn, .closure body bindings) :: bindings

def outer : HEnv S D P W := caller Program.loop.object

/-- All calls in the interpreter are in tail position. The pending
frames differ only in the environment restored at each return. -/
def atBlock (body : Val S D P W) (xs : List (Val S D P W)) (es : List (HEnv S D P W))
    (env : HEnv S D P W := bindings) : HCfg S D P W :=
  ⟨.code body, ⟨env, xs, ()⟩, (es ++ [outer]).map fun e => (.nil, e)⟩

inductive Exit (S D P W : Type) where
  | ret (xs : List (Val S D P W))
  | call (xs : List (Val S D P W))
  | ask (p : P) (s : ListStore S D P W) (k : Reply S D P W → Exit S D P W)
  | invalid

variable [DecidableEq S] (g : Rules S W) (rel : PrimSpec S D P W)

def walk : Block → List (Val S D P W) → Exit S D P W
  | .ret, xs => .ret xs
  | .call, xs => .call xs
  | .word w b, xs =>
    match invocation (.word w) xs with
    | some (p, s, tail) => .ask p s fun a => walk b (replyStack a tail)
    | none =>
      match operate g (fun _ s => (.next, s)) w xs with
      | some ys => walk b ys
      | none => .invalid
  | .branch y n, xs => match xs with
    | .data (.bit b) :: tail => if b then walk y tail else walk n tail
    | _ => .invalid

/-- Allow one return per pending frame in addition to the block budget. -/
def Matches (body : Val S D P W) (xs : List (Val S D P W)) (cost : Nat)
    (out : HResult S D P W) (goal : Prop) : Prop :=
  ∀ es fuel, cost + es.length + 1 ≤ fuel →
    (Within rules (liftPrim g rel) fuel (atBlock body xs es) out ↔ goal)

def Follows (m : Nat) (out : HResult S D P W) : Exit S D P W → Prop → Prop
  | .ret xs, goal => (.done ⟨outer, xs, ()⟩ = out ↔ goal)
  | .call xs, goal => ∃ body tail, xs = .closure body bindings :: tail ∧
      Matches g rel body tail m out goal
  | .ask p s k, goal => ∃ post : Reply S D P W → Prop,
      (∀ a, rel p s a → Follows m out (k a) (post a)) ∧
      ((∃ a, rel p s a ∧ post a) ↔ goal)
  | .invalid, _ => False

/-- Verify short deterministic host prefixes by reduction, stopping
before any guest request. -/
def quiet : Nat → HCfg S D P W → Option (HCfg S D P W)
  | 0, c => some c
  | n + 1, c =>
    match dispatch rules c with
    | .transition (.more d) => quiet n d
    | .transition _ => none
    | .request p rest =>
      match invocation p c.store.stack with
      | some _ => none
      | none =>
        match resume rest c.kont (handler g (fun _ s => (.next, s)) p c.store) with
        | .more d => quiet n d
        | _ => none

variable {g rel} {out : HResult S D P W} {m n : Nat} {goal : Prop}

theorem afterQuiet {c d : HCfg S D P W} (hq : quiet g n c = some d) :
    Within rules (liftPrim g rel) (m + n) c out ↔ Within rules (liftPrim g rel) m d out := by
  induction n generalizing c with
  | zero => cases Option.some.inj hq; rfl
  | succ n ih =>
    rw [← Nat.add_assoc, unfoldWithin]
    unfold quiet at hq
    split at hq
    · next t hd => rw [hd]; exact ih hq
    · contradiction
    · next p rest hd =>
      split at hq
      · contradiction
      · next hi =>
        split at hq
        · next t he =>
          simp only [hd, liftPrim, hi, exists_eq_left', he]
          exact ih hq
        · contradiction

private theorem returns (xs : List (Val S D P W)) (e : HEnv S D P W)
    (es : List (HEnv S D P W)) (hm : es.length + 2 ≤ m) :
    Within rules (liftPrim g rel) m (atBlock .nil xs es e) out ↔
      .done ⟨outer, xs, ()⟩ = out := by
  induction es generalizing e m with
  | nil =>
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 2 := ⟨m - 2, by omega⟩
    have q : quiet g 1 (atBlock .nil xs [] e) = some (.start .nil outer xs ()) := rfl
    rw [show i + 2 = (i + 1) + 1 from rfl, afterQuiet q, unfoldWithin]
    rfl
  | cons a es ih =>
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    have q : quiet g 1 (atBlock .nil xs (a :: es) e) = some (atBlock .nil xs es a) := rfl
    rw [afterQuiet q, ih _ (by simp only [List.length_cons] at hm; omega)]

omit [DecidableEq S] in
private theorem lookupWord (w : Word) :
    lookup (.op (.word w)) bindings = some (.prim (.word w) : Val S D P W) := by
  cases w <;> rfl

private theorem branchPrefix (y n : Block) (b : Bool) (xs : List (Val S D P W))
    (es : List (HEnv S D P W)) :
    let body := if b then y.object else n.object
    quiet g 9 (atBlock (Block.branch y n).object (.data (.bit b) :: xs) es) =
      some (atBlock body xs (caller body :: es)) := by
  cases y <;> cases n <;> cases b <;> rfl

private theorem wordWithin (w : Word) (b : Block) (xs : List (Val S D P W))
    (es : List (HEnv S D P W)) :
    Within rules (liftPrim g rel) (m + 2) (atBlock (Block.word w b).object xs es) out ↔
      let c := atBlock b.object xs es
      ∃ a, liftPrim g rel (.word w) c.store a ∧
        continues rules (liftPrim g rel) m (resume b.object c.kont a) out := by
  let c := atBlock b.object xs es
  have q : quiet g 1 (atBlock (Block.word w b).object xs es) =
      some { c with ctrl := .force (.prim (.word w)) b.object } := by
    simp [quiet, atBlock, Block.object, dispatch, rules, EnvOps.lookup, lookupWord, c]
  rw [show m + 2 = (m + 1) + 1 from rfl, afterQuiet q, unfoldWithin]
  rfl

theorem executes {b : Block} {xs : List (Val S D P W)}
    (hf : Follows g rel m out (walk g b xs) goal) :
    Matches g rel b.object xs (b.cost + m) out goal := by
  induction b generalizing xs goal with
  | ret =>
    intro es fuel hfuel
    exact (returns xs _ es (by simp only [Block.cost] at hfuel; omega)).trans hf
  | call =>
    obtain ⟨body, tail, rfl, hc⟩ := hf
    intro es fuel hfuel
    simp only [Block.cost] at hfuel
    obtain ⟨i, rfl⟩ : ∃ i, fuel = i + 5 := ⟨fuel - 5, by omega⟩
    have q : quiet g 5 (atBlock Block.call.object (.closure body bindings :: tail) es) =
        some (atBlock body tail (caller body :: es)) := rfl
    rw [afterQuiet q, hc _ _ (by simp only [List.length_cons]; omega)]
  | branch y n iy ineg =>
    simp only [walk] at hf
    split at hf
    · next b tail =>
      intro es fuel hfuel
      simp only [Block.cost] at hfuel
      obtain ⟨i, rfl⟩ : ∃ i, fuel = i + 9 := ⟨fuel - 9, by omega⟩
      rw [afterQuiet (branchPrefix y n b tail es)]
      cases b
      · exact ineg hf _ _ (by simp only [List.length_cons]; omega)
      · exact iy hf _ _ (by simp only [List.length_cons]; omega)
    · contradiction
  | word w b ih =>
    intro es fuel hfuel
    simp only [Block.cost] at hfuel
    obtain ⟨i, rfl⟩ : ∃ i, fuel = i + 2 := ⟨fuel - 2, by omega⟩
    have hi : b.cost + m + es.length + 1 ≤ i := by omega
    rw [wordWithin]
    simp only [walk] at hf
    cases hv : invocation (.word w) xs with
    | none =>
      simp only [hv] at hf
      split at hf
      · next ys ho =>
        simp only [atBlock, liftPrim, hv, handler, ho, exists_eq_left']
        exact ih hf es i hi
      · contradiction
    | some req =>
      obtain ⟨p, s, tail⟩ := req
      rw [hv] at hf
      obtain ⟨post, hk, hp⟩ := hf
      simp only [atBlock, liftPrim, hv]
      rw [← hp]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, hr⟩
        exact ⟨a, ha, (ih (hk a ha) es i hi).mp hr⟩
      · rintro ⟨a, ha, hr⟩
        exact ⟨_, ⟨a, ha, rfl⟩, (ih (hk a ha) es i hi).mpr hr⟩

end Silmaril.Calculi.ForspMeta.Proofs
