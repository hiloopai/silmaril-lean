module

public import Silmaril.Calculi.ForspControl.Defs

@[expose] public section
namespace Silmaril.Calculi.ForspControl.Proofs

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)
open Forsp (Runs Step lookup)

variable {α Φ W : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {e e' e'' : Bindings α Φ} {xs ys zs : Code α Φ} {s t u : W} {a b : Code α Φ}

abbrev Prefix := @Fragment α Φ W

theorem Prefix.nil : Prefix rel [] e xs s e xs s := fun _ => ⟨0, .zero⟩

theorem Prefix.seq (ha : Prefix rel a e xs s e' ys t) (hb : Prefix rel b e' ys t e'' zs u) :
    Prefix rel (a ++ b) e xs s e'' zs u := by
  intro rest
  obtain ⟨n, hn⟩ := ha (b ++ rest)
  obtain ⟨m, hm⟩ := hb rest
  rw [List.append_assoc]
  exact ⟨_, hn.append hm⟩

theorem Prefix.finish (ha : Prefix rel a e xs s e' ys t) :
    ∃ n, Runs rules rel n (.start (.list a) e xs s) (.done ⟨e', ys, t⟩) := by
  obtain ⟨n, hn⟩ := ha []
  rw [List.append_nil] at hn
  exact ⟨_, hn.append (.done .done)⟩

theorem data (v : Data α Φ) : Prefix rel [.data v] e xs s e (.data v :: xs) s :=
  fun _ => ⟨1, .step (.literal rfl) .zero⟩

theorem quoted (v : Object α Φ) : Prefix rel [.sym .quote, v] e xs s e (v :: xs) s :=
  fun _ => ⟨1, .step .quote .zero⟩

abbrev clos (a : Code α Φ) (e : Bindings α Φ) : Object α Φ := .closure (.list a) e

theorem thunk (a : Code α Φ) : Prefix rel [.list a] e xs s e (clos a e :: xs) s := by
  have spine : (Forsp.Obj.list a).isSpine = true := by cases a <;> rfl
  exact fun _ => ⟨1, .step (.thunk spine) .zero⟩

theorem call {x : Name} (hx : x ≠ .quote) (hc : lookup x e = some (clos a e'))
    (ha : Prefix rel a e' xs s e'' ys t) : Prefix rel [.sym x] e xs s e ys t := by
  intro rest
  obtain ⟨n, hn⟩ := ha.finish
  exact ⟨_, .step (.resolve hx hc) (.step .call (hn.returnTo (.list rest) e []))⟩

theorem op (H : Supports rel input instr) {p : Prim} (hp : lookup (.op p) e = some (.prim p))
    (h : spec input instr p ⟨e, xs, s⟩ (.next, ⟨e', ys, t⟩)) :
    Prefix rel [callOp p] e xs s e' ys t :=
  fun _ => ⟨2, .step (.resolve (by simp [rules]) hp) (.step (.next (H h)) .zero)⟩

abbrev put (e : Bindings α Φ) (x : Slot) (v : Object α Φ) : Bindings α Φ :=
  (.slot x, v) :: e

theorem save (H : Supports rel input instr) (hp : lookup (.op .pop) e = some (.prim .pop))
    (x : Slot) (v : Object α Φ) : Prefix rel (pop x) e (v :: xs) s (put e x v) xs s :=
  (quoted (.sym (.slot x))).seq (op H hp rfl)

theorem fetch (H : Supports rel input instr) (hp : lookup (.op .push) e = some (.prim .push))
    {x : Name} {v : Object α Φ} (hv : lookup x e = some v) :
    Prefix rel (push x) e xs s e (v :: xs) s :=
  (quoted (.sym x)).seq (op H hp (by simp [spec, structural, Forsp.pushName, hv]))

private theorem define_eval (H : Supports rel input instr)
    (hp : lookup (.op .pop) e = some (.prim .pop)) (x : Name) (body : Code α Φ) :
    Prefix rel (defineWord x body) e xs s ((x, clos body e) :: e) xs s :=
  (thunk body).seq ((quoted (.sym x)).seq (op H hp rfl))

theorem prelude_eval (H : Supports rel input instr) :
    Prefix rel prelude primitives xs s library xs s :=
  ((define_eval H (e := primitives) rfl .force forceBody).seq
    (define_eval H (e := withForce) rfl .ifWord ifBody)).seq
    (define_eval H (e := withIf) rfl .endif endifBody)

/-- Symbols of the library remain available under every local binding. -/
structure Installed (e : Bindings α Φ) : Prop where
  prim : ∀ p, lookup (.op p) e = some (.prim p)
  force : lookup .force e = some (clos forceBody primitives)
  ifWord : lookup .ifWord e = some (clos ifBody withForce)
  endif : lookup .endif e = some (clos endifBody withIf)

theorem installed : Installed (library (α := α) (Φ := Φ)) :=
  ⟨fun p => by cases p <;> rfl, rfl, rfl, rfl⟩

theorem Installed.put (i : Installed e) (x : Slot) (v : Object α Φ) :
    Installed (put e x v) :=
  ⟨i.prim, i.force, i.ifWord, i.endif⟩

theorem force (H : Supports rel input instr)
    (hf : lookup .force e = some (clos forceBody primitives))
    (ha : Prefix rel a e' xs s e'' ys t) :
    Prefix rel [.sym .force] e (clos a e' :: xs) s e ys t := by
  apply call (by decide) hf
  exact (save H rfl .tmp (clos a e')).seq (call (by decide) rfl ha)

theorem runScope (H : Supports rel input instr) (i : Installed e)
    (ha : Prefix rel a e xs s e' ys t) : Prefix rel (scope a) e xs s e ys t :=
  (thunk a).seq (force H i.force ha)

/-- After `cswap` the rejected thunk is on top. Discard it without calling it. -/
private theorem select (H : Supports rel input instr) (q : Bool)
    (ha : Prefix rel (if q then a else b) e xs s e' ys t) :
    ∃ out, Prefix rel ([callOp .cswap] ++ pop .discard ++ [.sym .force]) withForce
      (flag q :: clos a e :: clos b e :: xs) s out ys t := by
  let reject := clos (if q then b else a) e
  let keep := clos (if q then a else b) e
  have swap : Prefix rel [callOp .cswap] withForce (flag q :: clos a e :: clos b e :: xs) s
      withForce (reject :: keep :: xs) s := op H rfl (by cases q <;> rfl)
  exact ⟨_, (swap.seq (save H rfl .discard reject)).seq (force H rfl ha)⟩

/-- The argument permutation is implemented by the article's ordinary
`$f $t $c $fn ^f ^t ^c fn` closure. -/
private theorem permute (H : Supports rel input instr) {f t c : Object α Φ}
    (ha : Prefix rel a e (c :: t :: f :: xs) s e' ys u) :
    ∃ out, Prefix rel endifBody withIf (f :: t :: c :: clos a e :: xs) s out ys u := by
  let out := put (put (put (put withIf .f f) .t t) .c c) .fn (clos a e)
  refine ⟨out, ?_⟩
  unfold endifBody
  simp only [List.append_assoc]
  refine (save H rfl .f f).seq ((save H rfl .t t).seq ((save H rfl .c c).seq
    ((save H rfl .fn (clos a e)).seq ?_)))
  exact (fetch H rfl (v := f) rfl).seq ((fetch H rfl (v := t) rfl).seq
    ((fetch H rfl (v := c) rfl).seq (call (by decide) rfl ha)))

theorem choose_eval (H : Supports rel input instr) (i : Installed e) {c : Code α Φ}
    {q : Bool} (hc : ∀ suffix, Prefix rel c e suffix s e' (flag q :: suffix) t)
    (ha : Prefix rel (if q then a else b) e xs t e'' ys u) :
    Prefix rel (choose c a b) e xs s e ys u := by
  obtain ⟨_, sel⟩ := select H q ha
  have body : Prefix rel ifBody withForce (clos c e :: clos a e :: clos b e :: xs) s _ ys u :=
    (force H rfl (hc _)).seq sel
  obtain ⟨_, finish⟩ := permute H body
  exact (fetch H (i.prim .push) i.ifWord).seq ((thunk c).seq ((thunk a).seq
    ((thunk b).seq (call (by decide) i.endif finish))))

end Silmaril.Calculi.ForspControl.Proofs
