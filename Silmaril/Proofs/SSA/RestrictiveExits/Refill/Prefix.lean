module

public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Holds

/-! Lift the standard contracts through the record projection. The continuation rules follow Cycles/Prefix. -/

@[expose] public section
namespace SSA.HeapTest.Refill

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸
variable {γ : (model 𝔸).env Γ} {z : Box 𝔸} {s : State 𝔸} {A : sig.Ty}
  {P Q F : CAssn (thr 𝔸) Γ} {L N : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {x : (model 𝔸).lab l} {a b : Prop} {f g : Cmd 𝔸 ((model 𝔸).lab l)}
def Pre (R : CAssn T (A :: Γ)) (γ : (I).env Γ) (z : Box 𝔸) (x : (I).ty A) :=
  Here (Γ := A :: Γ) (γ, x) z (R.sat (γ, x))

def Prefix (R : CAssn T (A :: Γ)) (γ : (I).env Γ) (z : Box 𝔸) (a b : Prop) :=
  Good a b (Pre R γ z) (fun _ => True)

variable {R : CAssn (thr 𝔸) (A :: Γ)} {u : Cmd 𝔸 ((model 𝔸).ty A)} {μ : Mode}
  {r r' : CTm (thr 𝔸) (A :: Γ) l .reg} {ε : Fx}

theorem Prefix.then_ (h : Prefix R γ z (total μ) b s u) (i : Holds (.reg μ L.wk r R ε)) :
    Valid L γ z (total μ) (b ∧ ε.ro) s (seq u fun x => test r (γ, x) ()) :=
  Good.seq (Good.mono h id And.left (fun _ _ => id) (fun _ k _ => k.2))
    (fun x t p => (i (γ, x) z t p).drop)

theorem Prefix.cong (h : Prefix R γ z a b s u) (i : Holds (.eqReg false L.wk r r' R)) :
    Equal L γ z s (seq u fun x => test r (γ, x) ()) (seq u fun x => test r' (γ, x) ()) :=
  ⟨h.safe.seq (fun x t j => (i rfl (γ, x) z t j).drop.1),
   h.safe.cong (fun x t j => (i rfl (γ, x) z t j).2)⟩

omit [Infinite 𝔸] in
theorem lift_out {X : Type} {r : HeapTest.Step 𝔸 X} {f : Tape 𝔸 → X → Heap 𝔸 → Record 𝔸}
    {c d : Bool} {x : X} {t : State 𝔸} :
    (run c (liftStep r f) s).out d (x, t) ↔
      (HeapTest.run c r (base s)).out d (x, base t) ∧ t.2.log = f s.2 x t.2.heap := by
  unfold run liftStep HeapTest.run base
  grind

omit [Infinite 𝔸] in
theorem quiet_out {X : Type} {v : Option X} {d : Bool} {x : X} {t : State 𝔸} :
    (quiet v s).out d (x, t) ↔
      (HeapTest.quiet v (base s)).out d (x, base t) ∧ t.2.log = s.2.log := by
  cases v with
  | none => simp [quiet, HeapTest.quiet, emptyC, HeapTest.emptyC]
  | some y =>
    simp only [quiet, HeapTest.quiet, pure_out, HeapTest.pure_out, base]
    exact ⟨fun ⟨a, b, c, e⟩ => ⟨⟨a, b, c, congrArg _ e⟩, congrArg _ e⟩,
      fun ⟨⟨a, b, c, e⟩, j⟩ => ⟨a, b, c, tape_eq e j⟩⟩

omit [Infinite 𝔸] in
theorem same_stay {X : Type} {v : Option X} {c : Bool} {r : HeapTest.Step 𝔸 X}
    (k : HeapTest.Same (base s) (HeapTest.run c r) (HeapTest.quiet v)) :
    Same s (run c (stay r)) (quiet v) := by
  intro t h
  have e := k (base t) ⟨h.1, congrArg Tape.heap h.2⟩
  ext d ⟨x, u⟩
  · rw [stay, lift_out, e, quiet_out]
  · cases v <;> rfl

theorem prefix_lift {c : Bool} {r : HeapTest.Step 𝔸 ((I).ty A)}
    {f : Tape 𝔸 → (I).ty A → Heap 𝔸 → Record 𝔸}
    (p : HeapTest.Prefix R γ z a b (base s) (HeapTest.run c r))
    (i : b → f = fun t _ _ => t.log) : Prefix R γ z a b s (run c (liftStep r f)) := by
  refine ⟨fun d x t h => p.safe d x (base t) (lift_out.mp h).1, ?_, ?_⟩
  · intro h
    rcases p.has h with q | ⟨d, ⟨x, E, w⟩, j⟩
    · exact q.elim
    · exact .inr ⟨d, (x, E, ⟨w, f s.2 x w⟩), lift_out.mpr ⟨j, rfl⟩⟩
  · intro h
    obtain ⟨v, e, k⟩ := p.read h
    rw [i h]
    exact ⟨v, same_stay e, k⟩

local notation "Sg" => specs 𝔸

private theorem ro_change {o : SEOp} (v : (I).ty (sig.esrc o)) (h : (actFx o).ro) :
    (fun (w : Tape 𝔸) x (_ : Heap 𝔸) => change o v x w.log) = fun w _ _ => w.log := by
  cases o <;> first | exact rfl | exact h.elim

theorem action {o : SEOp} (v : Tm sig .pure Γ (sig.esrc o)) (e : Tm sig .pure Γ ((Sg).sp o).G)
    (h : Here γ z (((liftA T (((Sg).sp o).preAt v e)).star F).sat γ) s) :
    Prefix ((liftA T (((Sg).sp o).postAt v e)).star F.wk) γ z a (actFx o).ro s
      (run (tick o) (act o ((I).val v γ))) :=
  prefix_lift (HeapTest.action v e h) (ro_change _)

theorem actionFresh {o : SEOp} (v : Tm sig .pure Γ (sig.esrc o)) (e : Tm sig .pure Γ ((Sg).sp o).G)
    (f : (Sg).fresh o) (h : Here γ z (((liftA T (((Sg).sp o).preAt v e)).star F).sat γ) s) :
    Prefix (((liftA T (((Sg).sp o).postAt v e)).star F.wk).and Assn.fresh) γ z a (actFx o).ro s
      (run (tick o) (act o ((I).val v γ))) :=
  prefix_lift (HeapTest.actionFresh v e f h) (ro_change _)

variable {H : Assn (model 𝔸) (A :: Γ)} {v : Tm sig .pure Γ A}

theorem inhale (h : Here γ z (F.sat γ) s) (k : a → H.Avail) :
    Prefix ((liftA T H).star F.wk) γ z a False s (run false (takeIn (H.fam γ))) :=
  prefix_lift (HeapTest.inhale h k) False.elim

theorem exhale (h : Here γ z (((liftA T (H.subst v)).star F).sat γ) s)
    (d : (H.fam γ).Determinate) :
    Prefix (F.wk.and (Assn.eqTop v)) γ z a False s (run false (giveOut (H.fam γ))) :=
  prefix_lift (HeapTest.exhale h d) False.elim

theorem seen (h : Here γ z (((liftA T (H.subst v)).star F).sat γ) s)
    (d : (H.fam γ).Functional) : Same s (run false (see (H.fam γ))) (pureC ((I).val v γ)) :=
  same_stay (v := some _) (HeapTest.seen h d)

theorem observe (h : Here γ z (((liftA T (H.subst v)).star F).sat γ) s)
    (d : (H.fam γ).Functional) :
    Prefix (((liftA T (H.subst v)).star F).wk.and (Assn.eqTop v)) γ z a True s (run false (see (H.fam γ))) :=
  prefix_lift (HeapTest.observe h d) (fun _ => rfl)

theorem new (h : Here γ z (P.sat γ) s) :
    Prefix (A := .base .loc) (P.wk.and Assn.fresh) γ z a False s (run false fresh) :=
  by
  rw [fresh_stay]
  exact prefix_lift (HeapTest.new h) False.elim

end SSA.HeapTest.Refill
