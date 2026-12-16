module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Supply

/-! Splitting off a state footprint and restoring it beside the same resources. -/

@[expose] public section
namespace SSA.HeapTest

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸
variable {γ : (model 𝔸).env Γ} {z : Box 𝔸} {s : State 𝔸} {A : sig.Ty}
  {P Q F : CAssn (thr 𝔸) Γ} {L N : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {x : (model 𝔸).lab l} {a b : Prop} {f g : Cmd 𝔸 ((model 𝔸).lab l)}

theorem Here.heap {U} (h : Here γ z U s) : s.1.Knows s.2 :=
  ((knows_pair ..).mp ((knows_pair ..).mp h.2.1).1).1

theorem Here.split {U} (h : Here γ z (star (liftS U) (F.sat γ)) s) :
    ∃ v ∈ U, ∃ w, Join v w s.2 ∧ Here γ z (F.sat γ) (s.1, w) := by
  obtain ⟨i, k, _, ⟨⟨⟨v, t⟩, o⟩, f, ⟨m, rfl, rfl⟩, n, j⟩, l⟩ := h
  obtain ⟨⟨⟨w, t⟩, o⟩, r, u⟩ := join_assoc j l
  have a : z.tok = t := join_func u.1.2 (join_comm (join_emp t))
  have b : z.obs = o := join_func u.2 (Obs.join_none_left o)
  subst t; subst o
  exact ⟨v, m, w, u.1.1, i, known_part (join_comm u) k, f, n, r⟩

theorem Here.add {U V} {w v} (h : Here γ z V s) (j : Join v s.2 w) (m : v ∈ U) (k : s.1.Knows w) :
    Here γ z (star (liftS U) V) (s.1, w) := by
  obtain ⟨i, d, f, n, l⟩ := h
  have a : Join (stPart T v) (z.full s) (z.full (s.1, w)) :=
    ⟨⟨j, join_comm (join_emp _)⟩, Obs.join_none_left _⟩
  obtain ⟨g, r, u⟩ := join_assoc' a l
  simp only [Box.full, knows_pair] at d
  refine ⟨i, (knows_pair ..).mpr ⟨(knows_pair ..).mpr ⟨k, d.1.2⟩, d.2⟩, g, ?_, u⟩
  exact ⟨_, _, ⟨m, rfl, rfl⟩, n, r⟩

theorem Here.bindVal (v : Tm sig .pure Γ A) (h : Here γ z (F.sat γ) s) :
    Here (Γ := A :: Γ) (γ, (I).val v γ) z ((F.wk.and (Assn.eqTop v)).sat (γ, (I).val v γ)) s :=
  (h.push (knows_val v h.1)).map (fun _ i => ⟨i, ((T).val_eq v γ).symm⟩)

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
theorem nonread {X : Type} {c : Cmd 𝔸 X} {U V} (h : Safe U s c) (i : a → Has c s) :
    Good a False U V s c := ⟨h, i, False.elim⟩

omit [Infinite 𝔸] in
theorem sing {X : Type} {d : Step 𝔸 X} {y : X}
    (p : ∀ B x w, d B s.2 x w ↔ keep y B s.2 x w) : Same s (run false d) (pureC y) := by
  intro t h
  ext
  · simp only [run, pureC, ← h.2, p]
  · rfl

theorem readable {y} (e : Same s u (pureC y)) (h : Pre R γ z y s) : Prefix R γ z a b s u := by
  refine ⟨?_, fun _ => ?_, fun _ => ⟨some y, e, fun _ p => (Option.some.inj p) ▸ ⟨h, trivial⟩⟩⟩
  · intro c x t p
    rw [e _ .self] at p
    obtain ⟨_, i, rfl, j⟩ := pure_out.mp p
    exact Here.up h ⟨i.1, j.symm⟩
  · unfold Has; rw [e _ .self]; exact pure_has _

end SSA.HeapTest
