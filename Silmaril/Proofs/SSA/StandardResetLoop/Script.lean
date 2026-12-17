module

public import Silmaril.Proofs.SSA.StandardResetLoop.Quiet

/-! Finite prefixes with a fixed mark and ban. Uses the action classification of StandardReset. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {X Y : Type} {c d : I.T X} {f : X → I.T Y} {T : sig.Ty} {Γ : Ctx sig}
  {i j l : Bool} {ok more : Prop} {w : W}

def Script (c : I.T X) (i : Bool) (ok : Prop) (j : Bool) :=
  (∀ w, ¬ Productive c w) ∧ ∀ w P, May true c w i P ↔ ok ∧ May false c w j P

theorem Script.ret (x : X) (i) : Script (.ret x) i True i := by
  refine ⟨fun _ => not_ret x,?_⟩
  intro w P
  rw [may_ret,may_ret,true_and]

theorem Script.op (a : A) (i) : Script (Tree.op a) i (¬ Banned a) (next a i) := by
  refine ⟨fun _ => not_op a,?_⟩
  intro w P
  rw [←Tree.bind_ret (Tree.op a),←Tree.node_eq_bind,may_node,may_node]
  simp only [may_ret,flag,ban,not_false_eq_true,true_and]

theorem raw_change {P Q} (h : May false c w i P)
    (f : ∀ x v, P i x v → Q j x v) : May false c w j Q := by
  induction h with
  | now h => obtain ⟨x,e,p⟩ := h; exact .now ⟨x,e,f _ _ p⟩
  | node ok s _ ih => exact .node ok s fun y u h => ih y u h f

theorem Script.bind (h : Script c i ok j) (k : ∀ x, Script (f x) j more l) :
    Script (c.bind f) i (ok ∧ more) l := by
  constructor
  · intro w p
    obtain ⟨_,_,_,x,_,u⟩ := scan_exists ((productive_bind.mp p).resolve_left (h.1 w))
    exact (k x).1 _ u
  intro w P
  rw [may_bind,may_bind,h.2]
  constructor
  · rintro ⟨o,q⟩
    have r := may_mono (raw_bit q) (Q := fun _ x v => more ∧ May false (f x) v l P)
      fun _ x v ⟨e,a⟩ => ((k x).2 v P).mp (e ▸ a)
    obtain ⟨_,_,_,_,_,m,_⟩ := scan_exists r
    exact ⟨⟨o,m⟩,raw_change r fun _ _ a => a.2⟩
  · rintro ⟨⟨o,m⟩,q⟩
    exact ⟨o,raw_change q fun x v p => ((k x).2 v P).mpr ⟨m,p⟩⟩

def free (a : A) := ¬ Mark a
def Plain (c : I.T X) := ∀ i, Script c i True i

theorem Plain.ret (x : X) : Plain (.ret x) := Script.ret x

theorem Plain.op {a : A} (h : free a) : Plain (Tree.op a) := by
  intro i
  have s := Script.op a i
  have b : ¬ Banned a := fun l => h l.1
  rwa [eq_true b,show next a i = i from ite_eq_right h] at s

theorem Plain.bind (h : Plain c) (k : ∀ x, Plain (f x)) : Plain (c.bind f) := by
  intro i
  simpa only [and_self] using (h i).bind (fun x => k x i)

theorem Plain.quiet [Nominal ℕ X] (p : Plain c) (w) : Quiet c w :=
  ⟨(p false).1 w,fun i _ Q _ => ((p i).2 w Q).trans (iff_of_eq (true_and _))⟩

theorem Plain.good [Nominal ℕ X] (p : Plain c) (P) : Good c P :=
  fun _ _ _ w _ => p.quiet w

theorem mark_unit (F : Fam ℕ (I.ty U) W) : Mark (inh U F) ↔ Spread (F.sat .unit) := by
  refine ⟨?_,fun h => ⟨F,rfl,h⟩⟩
  rintro ⟨G,e,h⟩
  cases e
  exact h

theorem free_unique {F : Fam ℕ (I.ty T) W} (h : ∀ x, (F.sat x).Subsingleton) :
    free (inh T F) := by
  rintro ⟨G,e,s⟩
  cases congrArg (fun a : A => a.kind) e
  cases e
  exact s.1 (h .unit)

theorem free_exhale (F : Fam ℕ (I.ty T) W) : free (exh T F) := by
  rintro ⟨G,e,_⟩
  cases congrArg (fun a : A => a.kind) e

theorem plain_act (f : sig.EOp) (x : I.ty (sig.esrc f)) : Plain (I.act f x) := by
  apply Plain.op
  rintro ⟨G,e,_⟩
  cases congrArg (fun a : A => a.kind) e

theorem plain_exhale (T : sig.Ty) (F : Fam ℕ (I.ty T) W) : Plain (I.exhale T F) := by
  apply Plain.op
  rintro ⟨_,e,_⟩
  cases congrArg (fun a : A => a.kind) e

theorem plain_new : Plain I.new := by
  apply Plain.op
  rintro ⟨_,e,_⟩
  cases congrArg (fun a : A => a.kind) e

theorem plain_observe (T : sig.Ty) (F : Fam ℕ (I.ty T) W) : Plain (I.observe T F) := by
  apply Plain.op
  rintro ⟨_,e,_⟩
  cases congrArg (fun a : A => a.kind) e

theorem spec_plain (P : Assn I Γ) {R : Assn I (T :: .base I.loc :: Γ)}
    (h : NoChoice R) (γ : I.env Γ) : Plain ((RTm.specTm P R).den γ) := by
  refine Plain.bind (plain_exhale _ _) fun v => Plain.bind plain_new fun n => ?_
  refine Plain.bind (Plain.op (free_unique (T := T) ?_)) (fun _ => Plain.ret _)
  intro x a ha b hb
  let env := I.renEnv (Ren.wk (A := .unit)).lift.lift
    ((((γ,v),I.ofName n),x) : I.env (T :: .base I.loc :: .unit :: Γ))
  exact h.heap env.1 env.2 env.2 a b ha hb

end SSA.StandardResetLoop.Proofs
