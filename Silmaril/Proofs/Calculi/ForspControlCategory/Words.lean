module

public import Silmaril.Proofs.Calculi.ForspControlCategory.Calculus
public import Silmaril.Calculi.ForspControlCategory.Defs

/-! # Contracts for the library and lexical scopes -/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory.Proofs

open ForspControl ForspTyped.Partial
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Forsp (lookup)

variable {α Φ W : Type} {rel : Spec α Φ W} {input env : Env α} {instr : Instr α Φ W}
  {A : Approx rel} {e e' : Bindings α Φ} {xs ys a b : Code α Φ} {s t : W}
  {st out : Store α Φ W} {d : Nat}

theorem handler_exact (op : Op α Φ W) :
    Exact (Forsp.graph (handler input op)) input (fun f a s b t => op f a s = some (b, t)) := by
  refine ⟨handler_supports op, ?_⟩
  intro p st act y h
  unfold Forsp.graph handler at h
  unfold spec
  split at h
  · split at h
    · exact .inl ⟨_, _, ‹_›, h.symm⟩
    · exact .inr ⟨_, (congrArg Prod.fst h).symm⟩
  · exact .inl h

abbrev Effect (α Φ W : Type) := Code α Φ → W → Prop

def atEnv (e : Bindings α Φ) (Q : Effect α Φ W) : Post α Φ W :=
  fun y => y.env = e ∧ Q y.stack y.world

variable {Q : Effect α Φ W}

theorem under {x : Name} {f : Bindings α Φ} (hx : x ≠ .quote)
    (hv : lookup x e = some (clos a e'))
    (body : Rule A a ⟨e', xs, s⟩ (atEnv f Q)) :
    Rule A [.sym x] ⟨e, xs, s⟩ (atEnv e Q) := by
  refine (call (st := ⟨e, xs, s⟩) hx hv body).congr ?_
  rintro ⟨g, zs, u⟩
  constructor
  · rintro ⟨_, ⟨_, h⟩, eq⟩
    cases eq
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨f, zs, u⟩, ⟨rfl, h⟩, rfl⟩

def atStack (ys : Code α Φ) (t : W) : Effect α Φ W := fun zs u => ys = zs ∧ t = u

theorem Rule.at (h : To A a st ⟨e, ys, t⟩) : Rule A a st (atEnv e (atStack ys t)) :=
  h.congr (by rintro ⟨_, _, _⟩; simp [atEnv, atStack, eq_comm])

theorem Rule.to (h : Rule A a st (atEnv e (atStack ys t))) : To A a st ⟨e, ys, t⟩ :=
  h.congr (by rintro ⟨_, _, _⟩; simp [atEnv, atStack, eq_comm])

def never : Effect α Φ W := fun _ _ => False

theorem Rule.dead (h : Rule A a st (atEnv e never)) (b : Code α Φ) :
    Rule A (a ++ b) st (atEnv e' never) := by
  constructor
  · intro c out r
    rw [List.append_assoc] at r
    obtain ⟨_, ⟨_, bad⟩, _⟩ := h.split r
    exact bad.elim
  · exact fun h => h.2.elim

abbrev put (e : Bindings α Φ) (x : Slot) (v : Object α Φ) := (.slot x, v) :: e

/-- Slot bindings can never shadow a primitive or a library word. -/
structure Library (e : Bindings α Φ) : Prop where
  prim : ∀ p, lookup (.op p) e = some (.prim p)
  force : lookup .force e = some (clos forceBody primitives)
  ifWord : lookup .ifWord e = some (clos ifBody withForce)
  endif : lookup .endif e = some (clos endifBody withIf)

theorem Library.local (h : Library e) (x : Slot) (v : Object α Φ) : Library (put e x v) :=
  ⟨h.prim, h.force, h.ifWord, h.endif⟩

structure Context (input env : Env α) (d : Nat) (e : Bindings α Φ) : Prop where
  lib : Library e
  bound : ∀ i, i < d → lookup (.slot (.var (d - (i + 1)))) e = some (box (env i))
  free : ∀ i, d ≤ i → input (i - d) = env i

theorem initial : Context input input 0 (library (Φ := Φ)) :=
  ⟨⟨fun p => by cases p <;> rfl, rfl, rfl, rfl⟩, fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ _ => rfl⟩

theorem Context.test (h : Context input env d e) (v : Object α Φ) :
    Context input env d (put e .test v) := ⟨h.lib.local _ _, h.bound, h.free⟩

theorem Context.self (h : Context input env d e) (v : Object α Φ) :
    Context input env d (put e .self v) := ⟨h.lib.local _ _, h.bound, h.free⟩

theorem Context.bind (h : Context input env d e) (v : Value α) :
    Context input (extend env v) (d + 1) (put e (.var d) (box v)) := by
  refine ⟨h.lib.local _ _, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => simp [lookup, extend]
    | succ j =>
      have ne : d - (j + 1) ≠ d := by omega
      simpa [lookup, put, extend, ne] using h.bound j (by omega)
  · intro i hi
    cases i with
    | zero => omega
    | succ j => simpa [extend] using h.free j (by omega)

variable (H : Exact rel input instr)
include H

theorem primitive {p : Prim} {P : Post α Φ W} (hp : lookup (.op p) st.env = some (.prim p))
    (replies : ∀ act y, spec input instr p st (act, y) →
      (act = .next ∧ P y) ∨ ∃ err, act = .fail err)
    (next : ∀ y, P y → spec input instr p st (.next, y)) :
    Rule A [callOp p] st P := by
  refine symbol (by simp) hp ?_ ?_
  · intro z h
    obtain ⟨act, y, hr, run⟩ := A.unfold _ _ _ h
    rcases H.replies hr with hr | ⟨_, rfl⟩
    · rcases replies _ _ hr with ⟨rfl, hy⟩ | ⟨_, rfl⟩
      · exact Except.ok.inj run ▸ hy
      · cases run
    · cases run
  · intro y hy
    rw [calls_fixed rules rel]
    exact ⟨.next, y, H.supports (next _ hy), rfl⟩

theorem op {p : Prim} (hp : lookup (.op p) e = some (.prim p))
    (eq : ∀ r, spec input instr p ⟨e, xs, s⟩ r ↔ (.next, out) = r) :
    To A [callOp p] ⟨e, xs, s⟩ out := by
  refine primitive H hp ?_ (fun _ h => (eq _).mpr (h ▸ rfl))
  intro act y h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((eq _).mp h)
  exact .inl ⟨rfl, rfl⟩

theorem fails {p : Prim} (hp : lookup (.op p) e = some (.prim p))
    (eq : ∀ r, spec input instr p ⟨e, xs, s⟩ r ↔
      (.fail (.primitive "invalid operand"), ⟨e, xs, s⟩) = r) :
    Rule A [callOp p] ⟨e, xs, s⟩ (atEnv e never) :=
  primitive H hp (fun _ _ h => .inr ⟨_, (congrArg Prod.fst ((eq _).mp h)).symm⟩)
    (fun _ h => h.2.elim)

theorem save (hp : lookup (.op .pop) e = some (.prim .pop)) (x : Slot) (v : Object α Φ) :
    To A (pop x) ⟨e, v :: xs, s⟩ ⟨put e x v, xs, s⟩ :=
  (quoted (.sym (.slot x))).seq (op H hp (fun _ => Iff.rfl))

theorem fetch (hp : lookup (.op .push) e = some (.prim .push)) {x : Name} {v : Object α Φ}
    (hv : lookup x e = some v) : To A (ForspControl.push x) ⟨e, xs, s⟩ ⟨e, v :: xs, s⟩ :=
  (quoted (.sym x)).seq (op H hp (by simp [spec, structural, Forsp.pushName, hv]))

theorem getVar (ctx : Context input env d e) (i : Nat) :
    To A (variableCode d i) ⟨e, xs, s⟩ ⟨e, box (env i) :: xs, s⟩ := by
  unfold variableCode
  split
  · exact fetch H (ctx.lib.prim _) (ctx.bound i ‹_›)
  · rw [← ctx.free i (by omega)]
    exact (literal _).seq (op H (ctx.lib.prim _) (fun _ => Iff.rfl))

theorem force {f : Bindings α Φ} (hf : lookup .force e = some (clos forceBody primitives))
    (h : Rule A a ⟨e', xs, s⟩ (atEnv f Q)) :
    Rule A [.sym .force] ⟨e, clos a e' :: xs, s⟩ (atEnv e Q) :=
  under (by decide) hf ((save H rfl .tmp _).seq (under (by decide) rfl h))

theorem runScope (lib : Library e) (h : Rule A a ⟨e, xs, s⟩ (atEnv e' Q)) :
    Rule A (ForspControl.scope a) ⟨e, xs, s⟩ (atEnv e Q) :=
  (thunk _).seq (force H lib.force h)

theorem bind₁ (lib : Library e) (v : Value α)
    (h : Rule A a ⟨put e (.var d) (box v), xs, s⟩ (atEnv e' Q)) :
    Rule A (bindOne d a) ⟨e, box v :: xs, s⟩ (atEnv e Q) :=
  runScope H lib ((save H (lib.prim _) _ _).seq h)

theorem bind₂ (lib : Library e) (v w : Value α)
    (h : Rule A a ⟨put (put e (.var d) (box v)) (.var (d + 1)) (box w), xs, s⟩ (atEnv e' Q)) :
    Rule A (bindTwo d a) ⟨e, box (.pair v w) :: xs, s⟩ (atEnv e Q) := by
  have unpack : To A [callOp .unpair] ⟨e, box (.pair v w) :: xs, s⟩ ⟨e, box v :: box w :: xs, s⟩ :=
    op H (lib.prim _) (fun _ => Iff.rfl)
  exact runScope H lib (((unpack.seq (save H (lib.prim _) _ _)).seq
    (save H ((lib.local _ _).prim _) _ _)).seq h)

theorem bind₂_bad (lib : Library e) (v : Value α) (bad : ∀ x y, v ≠ .pair x y) :
    Rule A (bindTwo d a) ⟨e, box v :: xs, s⟩ (atEnv e never) := by
  have h : Rule A [callOp .unpair] ⟨e, box v :: xs, s⟩ (atEnv e never) := by
    apply fails H (lib.prim _)
    cases v <;> first | exact (bad _ _ rfl).elim | exact fun _ => Iff.rfl
  exact runScope H lib (h.dead (e' := e) _)

/-- Rearrange the thunks and enter the captured conditional. -/
private theorem choose_body {c : Code α Φ} (lib : Library e)
    (body : Rule A ifBody ⟨withForce, clos c e :: clos a e :: clos b e :: xs, s⟩ (atEnv e' Q)) :
    Rule A (choose c a b) ⟨e, xs, s⟩ (atEnv e Q) := by
  let f := clos b e
  let t := clos a e
  let cond := clos c e
  let fn := clos ifBody (withForce (α := α) (Φ := Φ))
  let g := put (put (put (put withIf .f f) .t t) .c cond) .fn fn
  have permute : Rule A endifBody ⟨withIf, f :: t :: cond :: fn :: xs, s⟩ (atEnv g Q) := by
    unfold endifBody
    simp only [List.append_assoc]
    refine (save H rfl .f f).seq ((save H rfl .t t).seq ((save H rfl .c cond).seq
      ((save H rfl .fn fn).seq ?_)))
    exact (fetch H rfl (v := f) rfl).seq ((fetch H rfl (v := t) rfl).seq
      ((fetch H rfl (v := cond) rfl).seq (under (by decide) rfl body)))
  exact (fetch H (lib.prim _) lib.ifWord).seq ((thunk c).seq ((thunk a).seq
    ((thunk b).seq (under (by decide) lib.endif permute))))

private theorem choose_tag {c : Code α Φ} (lib : Library e) (q : Bool)
    (cond : ∀ tail, To A c ⟨e, tail, s⟩ ⟨e, flag q :: tail, s⟩)
    (branch : Rule A (if q then a else b) ⟨e, xs, s⟩ (atEnv e' Q)) :
    Rule A (choose c a b) ⟨e, xs, s⟩ (atEnv e Q) := by
  let reject := clos (if q then b else a) e
  let keep := clos (if q then a else b) e
  have swap : To A [callOp .cswap] ⟨withForce, flag q :: clos a e :: clos b e :: xs, s⟩
      ⟨withForce, reject :: keep :: xs, s⟩ := op H rfl (by cases q <;> exact fun _ => Iff.rfl)
  exact choose_body H lib ((force H rfl (cond _).at).to.seq
    ((swap.seq (save H rfl .discard reject)).seq (force H rfl branch)))

theorem cases_tag (lib : Library e) (q : Bool) (v : Value α)
    (branch : Rule A (if q then a else b)
      ⟨put e .test (box (if q then .inl v else .inr v)), box v :: xs, s⟩ (atEnv e' Q)) :
    Rule A (casesOnSum a b) ⟨e, box (if q then .inl v else .inr v) :: xs, s⟩ (atEnv e Q) := by
  let tag := box (Φ := Φ) (if q then .inl v else .inr v)
  let g := put e .test tag
  have hg := lib.local .test tag
  have get (tail : Code α Φ) : To A (ForspControl.push (.slot .test)) ⟨g, tail, s⟩
      ⟨g, tag :: tail, s⟩ := fetch H (hg.prim _) rfl
  have cond (tail : Code α Φ) : To A (ForspControl.push (.slot .test) ++ [callOp .isLeft])
      ⟨g, tail, s⟩ ⟨g, flag q :: tail, s⟩ :=
    (get tail).seq (op H (hg.prim _) (by cases q <;> exact fun _ => Iff.rfl))
  have arg : To A (ForspControl.push (.slot .test) ++ [callOp .payload])
      ⟨g, xs, s⟩ ⟨g, box v :: xs, s⟩ :=
    (get xs).seq (op H (hg.prim _) (by cases q <;> exact fun _ => Iff.rfl))
  refine runScope H lib ((save H (lib.prim _) .test tag).seq (choose_tag H hg q cond (e' := e') ?_))
  cases q <;> exact arg.seq branch

theorem cases_bad (lib : Library e) (v : Value α) (hl : ∀ x, v ≠ .inl x) (hr : ∀ x, v ≠ .inr x) :
    Rule A (casesOnSum a b) ⟨e, box v :: xs, s⟩ (atEnv e never) := by
  let g := put e .test (box v)
  have hg := lib.local .test (box v)
  have cond (tail : Code α Φ) : Rule A (ForspControl.push (.slot .test) ++ [callOp .isLeft])
      ⟨g, tail, s⟩ (atEnv g never) := by
    refine (fetch H (hg.prim _) (v := box v) rfl).seq (fails H (hg.prim _) ?_)
    cases v <;> first | exact (hl _ rfl).elim | exact (hr _ rfl).elim | exact fun _ => Iff.rfl
  exact runScope H lib ((save H (lib.prim _) .test _).seq
    (choose_body H hg ((force H rfl (cond _)).dead (e' := withForce) _)))

end Silmaril.Calculi.ForspControlCategory.Proofs
