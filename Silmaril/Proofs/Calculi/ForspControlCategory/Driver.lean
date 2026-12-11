module

public import Silmaril.Proofs.Calculi.ForspControlCategory.Terms

/-! # The self-application driver and the least relation of finite jumps -/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory.Proofs

open ForspControl ForspTyped.Partial
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval Follow)
open Forsp (lookup)

variable {α Φ W : Type} {rel : Spec α Φ W} {input env : Env α} {instr : Instr α Φ W}
  {A : Approx rel} {e g : Bindings α Φ} {xs : Code α Φ} {s : W} {v : Value α}
  {d k n : Nat} {bs : Fin n → Region Φ} {Q : Effect α Φ W}

def pack (z : Nat × Value α) : Value α := transfer z.1 z.2

def exits (xs : Code α Φ) (R : Nat → Value α → W → Prop) :=
  yields pack xs (fun z => R z.1 z.2)

def Correct (rel : Spec α Φ W) (input : Env α) (instr : Instr α Φ W) (r : Region Φ) : Prop :=
  ∀ (A : Approx rel) {env d e}, Context input env d e → ∀ xs s,
    Rule A (region d r) ⟨e, xs, s⟩ (atEnv e (exits xs (Eval instr env r s)))

def blocks (d : Nat) (bs : Fin n → Region Φ) (i : Fin n) : Code α Φ :=
  bindOne d (region (d + 1) (bs i))

def self (d : Nat) (bs : Fin n → Region Φ) (e : Bindings α Φ) :=
  clos (driver n (blocks d bs)) e

/-- A recursive call can have any caller. It restores that caller on success. -/
def pending (app : Table α Φ W) (f : Object α Φ) (xs : Code α Φ) (s : W) : Effect α Φ W :=
  fun ys t => ∃ g, app f ⟨g, f :: xs, s⟩ (.ok ⟨g, ys, t⟩)

variable (H : Exact rel input instr)
include H

private theorem again {a : Code α Φ} (lib : Library g) (h : lookup (.slot .self) g = some (clos a e)) :
    Rule A recur ⟨g, xs, s⟩ (atEnv g (pending A.app (clos a e) xs s)) := by
  refine (fetch H (lib.prim _) h).seq (symbol (by decide) h ?_ ?_)
  · rintro ⟨g', ys, t⟩ run
    obtain ⟨_, _, eq⟩ := closure_ok.mp (A.unfold _ _ _ run)
    have he : g' = g := congrArg Forsp.Store.env eq
    subst g'
    exact ⟨rfl, g, run⟩
  · rintro ⟨_, ys, t⟩ ⟨rfl, other, run⟩
    have h := A.below _ _ _ run
    rw [calls_fixed rules rel] at h ⊢
    obtain ⟨y, hy, eq⟩ := closure_ok.mp h
    exact closure_ok.mpr ⟨y, hy, by cases eq; rfl⟩

private theorem miss (b : Fin n → Code α Φ) (lib : Library e) (h : n ≤ k) :
    Rule A (dispatch n b) ⟨e, box (transfer k v) :: xs, s⟩
      (atEnv e (atStack (box (transfer (k - n) v) :: xs) s)) := by
  induction n generalizing k e with
  | zero => exact nil.at
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [Nat.succ_sub_succ_eq_sub]
          exact cases_tag H lib false _ (ih _ (lib.local _ _) (by omega))

private theorem hit (b : Fin n → Code α Φ) (ctx : Context input env d e)
    {f : Object α Φ} (hs : lookup (.slot .self) e = some f) (h : k < n)
    (arm : ∀ {g}, Context input env d g → lookup (.slot .self) g = some f →
      Rule A (b ⟨k, h⟩ ++ recur) ⟨g, box v :: xs, s⟩ (atEnv g Q)) :
    Rule A (dispatch n b) ⟨e, box (transfer k v) :: xs, s⟩ (atEnv e Q) := by
  induction n generalizing k e with
  | zero => omega
  | succ n ih =>
      cases k with
      | zero => exact cases_tag H ctx.lib true _ (arm (ctx.test _) hs)
      | succ k =>
          exact cases_tag H ctx.lib false _
            (ih (fun i => b i.succ) (ctx.test _) hs (by omega) arm)

/-- One external transfer, or one block evaluation followed by a recursive
call in the *same* call approximation. -/
def layer (app : Table α Φ W) (d : Nat) (bs : Fin n → Region Φ) (e : Bindings α Φ)
    (instr : Instr α Φ W) (env : Env α) (k : Nat) (v : Value α) (xs : Code α Φ) (s : W) :
    Effect α Φ W :=
  if h : k < n then fun ys u => ∃ z t,
    Eval instr (extend env v) (bs ⟨k, h⟩) s z.1 z.2 t ∧
      pending app (self d bs e) (box (pack z) :: xs) t ys u
  else atStack (box (transfer (k - n) v) :: xs) s

private theorem drive (hb : ∀ i, Correct rel input instr (bs i)) (ctx : Context input env d e) :
    Rule A (driver n (blocks d bs)) ⟨e, self d bs e :: box (transfer k v) :: xs, s⟩
      (atEnv (put e .self (self d bs e)) (layer A.app d bs e instr env k v xs s)) := by
  refine (save H (ctx.lib.prim _) .self _).seq ?_
  unfold layer
  split
  · refine hit H _ (ctx.self _) rfl ‹_› ?_
    intro g c hs
    exact (bind₁ H c.lib v (hb _ A (c.bind v) xs s)).chain (fun _ _ => again H c.lib hs)
  · exact miss H _ (ctx.lib.local _ _) (by omega)

/-- No successful driver call can skip a block or invent a finite exit. -/
private theorem pending_back (hb : ∀ i, Correct rel input instr (bs i))
    (ctx : Context input env d e) {ys t}
    (h : pending (calls rules rel) (self d bs e) (box (transfer k v) :: xs) s ys t) :
    exits xs (Follow instr env bs k v s) ys t := by
  let P : Table α Φ W := fun f st r => ∀ j x tail g a zs u,
    f = self d bs e → st = ⟨g, f :: box (transfer j x) :: tail, a⟩ → r = .ok ⟨g, zs, u⟩ →
      exits tail (Follow instr env bs j x a) zs u
  have bound : Below (calls rules rel) P := by
    apply calls_induction
    rintro B ih _ _ _ run j x tail g a zs u rfl rfl rfl
    obtain ⟨⟨_, _, _⟩, body, eq⟩ := closure_ok.mp run
    cases eq
    obtain ⟨_, step⟩ := (drive (A := B) H hb ctx).back body
    unfold layer at step
    split at step
    · obtain ⟨⟨l, w⟩, t, block, g', more⟩ := step
      obtain ⟨z, follow, hz⟩ := ih _ _ _ more l w tail g' t _ _ rfl rfl rfl
      exact ⟨z, .step ‹_› block follow, hz⟩
    · obtain ⟨rfl, rfl⟩ := step
      exact ⟨(_, x), .exit (by omega), rfl⟩
  obtain ⟨g, run⟩ := h
  exact bound _ _ _ run k v xs g s ys t rfl rfl rfl

private theorem pending_go {l w t} (h : Follow instr env bs k v s l w t)
    (hb : ∀ i, Correct rel input instr (bs i)) (ctx : Context input env d e) :
    pending (calls rules rel) (self d bs e) (box (transfer k v) :: xs) s
      (box (transfer l w) :: xs) t := by
  induction h using Follow.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | br | let₁ | let₂ | case_inl | case_inr | cfg => trivial
  | exit outside =>
      refine ⟨e, ?_⟩
      rw [calls_fixed rules rel]
      refine closure_ok.mpr ⟨⟨_, _, _⟩, (drive (A := full rel) H hb ctx).go ⟨rfl, ?_⟩, rfl⟩
      rw [layer, dite_eq_right (Nat.not_lt.mpr outside)]
      exact ⟨rfl, rfl⟩
  | step inside block _ _ ih =>
      refine ⟨e, ?_⟩
      rw [calls_fixed rules rel]
      refine closure_ok.mpr ⟨⟨_, _, _⟩, (drive (A := full rel) H hb ctx).go ⟨rfl, ?_⟩, rfl⟩
      rw [layer, dite_eq_left inside]
      exact ⟨(_, _), _, block, ih hb ctx⟩

theorem loop_rule (hb : ∀ i, Correct rel input instr (bs i)) (ctx : Context input env d e) :
    Rule A (loop n (blocks d bs)) ⟨e, box (transfer k v) :: xs, s⟩
      (atEnv e (exits xs (Follow instr env bs k v s))) := by
  have enter (B : Approx rel) : Rule B (loop n (blocks d bs)) ⟨e, box (transfer k v) :: xs, s⟩
      (atEnv e (pending B.app (self d bs e) (box (transfer k v) :: xs) s)) :=
    runScope H ctx.lib (((thunk _).seq (save H (ctx.lib.prim _) .self _)).seq
      (again H (ctx.lib.local _ _) rfl))
  constructor
  · intro b out run
    obtain ⟨y, ⟨he, g, hg⟩, rest⟩ := (enter A).split run
    exact ⟨y, ⟨he, pending_back H hb ctx ⟨g, A.below _ _ _ hg⟩⟩, rest⟩
  · rintro b ⟨_, _, _⟩ out ⟨rfl, ⟨l, w⟩, follow, rfl⟩ rest
    exact (enter (full rel)).join ⟨rfl, pending_go H follow hb ctx⟩ rest

end Silmaril.Calculi.ForspControlCategory.Proofs
