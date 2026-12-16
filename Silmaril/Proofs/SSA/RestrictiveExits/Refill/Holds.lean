module

public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Evaluation
public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Read
public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Structural
public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Fix

/-! Interpreting judgments with a recorded heap. Adapted from Cycles/Holds. -/

@[expose] public section
namespace SSA.HeapTest.Refill

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

abbrev Here (γ : (I).env Γ) (z : Box 𝔸) (P : Set (Owned 𝔸)) (s : State 𝔸) :=
  HeapTest.Here γ z P (base s)

def arrive (L : LTyR (T).parts Γ l) (γ : (I).env Γ) (z : Box 𝔸) (e : (I).lab l) (s : State 𝔸) :=
  s.1.Knows e ∧ Here γ z (L.at γ e) s

def Valid (L : LTyR (T).parts Γ l) (γ : (I).env Γ) (z : Box 𝔸) (a b : Prop) :=
  Good a b (arrive L γ z) (promise L)

def Equal (L : LTyR (T).parts Γ l) (γ : (I).env Γ) (z : Box 𝔸) (s : State 𝔸)
    (f g : Cmd 𝔸 ((I).lab l)) := Safe (arrive L γ z) s f ∧ f s = g s

/-- Quantify over all frames and known-name sets. Outer equations impose no
requirement here. Only inner equations occur in the effect transfer rules. -/
def Holds : CJudg T (eff 𝔸) → Prop
  | .reg μ L u P ε => ∀ γ z s, Here γ z (P.sat γ) s → Valid L γ z (total μ) ε.ro s (test u γ ())
  | .lab μ L u M => ∀ γ z x s, arrive M γ z x s → Valid L γ z (total μ) (promise M x) s (test u γ x)
  | .eqReg b L u v P => b = false → ∀ γ z s, Here γ z (P.sat γ) s → Equal L γ z s (test u γ ()) (test v γ ())
  | .eqLab b L u v M => b = false → ∀ γ z x s, arrive M γ z x s → Equal L γ z s (test u γ x) (test v γ x)

variable {γ : (model 𝔸).env Γ} {z : Box 𝔸} {s t : State 𝔸} {A : sig.Ty}
  {P Q : Set (Owned 𝔸)} {L N : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {x : (model 𝔸).lab l} {a b : Prop} {f g : Cmd 𝔸 ((model 𝔸).lab l)}

theorem Here.up (p : Here γ z P s) (h : Above s t) : Here γ z P t := by
  exact HeapTest.Here.up p ⟨h.1, congrArg Tape.heap h.2⟩

theorem arrive.up (p : arrive L γ z x s) (h : Above s t) : arrive L γ z x t :=
  ⟨p.1.trans h.1, p.2.up h⟩

theorem arrive.pop {x : (model 𝔸).ty A} {y} (h : arrive L.wk (γ, x) z y s) : arrive L γ z y s := by
  obtain ⟨i, h⟩ := h
  rw [LTyR.at_wk] at h
  exact ⟨i, h.pop⟩

theorem arrive_prod : arrive (.prod L K) γ z = Sum.elim (arrive L γ z) (arrive K γ z) := by
  funext e s
  cases e <;> simp only [arrive, knows_inl, knows_inr, Sum.elim_inl, Sum.elim_inr] <;> rfl

theorem Valid.drop {x : (model 𝔸).ty A} (h : Valid L.wk (γ, x) z a b s f) : Valid L γ z a b s f :=
  Good.mono h id id (fun _ _ j => j.pop) (fun _ _ j => by rwa [promise, LTyR.fx_wk] at j)

theorem Valid.equal (h : Valid L γ z a b s f) (e : f s = g s) : Equal L γ z s f g := ⟨h.safe, e⟩

theorem Equal.drop {x : (model 𝔸).ty A} (h : Equal L.wk (γ, x) z s f g) : Equal L γ z s f g :=
  ⟨fun _ _ _ j => (h.1 _ _ _ j).pop, h.2⟩

theorem Equal.bind {u v : Cmd 𝔸 ((model 𝔸).lab k)} (h : Equal K γ z s u v)
    {r r' : (model 𝔸).lab k → Cmd 𝔸 ((model 𝔸).lab l)}
    (j : ∀ x t, arrive K γ z x t → Equal L γ z t (r x) (r' x)) :
    Equal L γ z s (seq u r) (seq v r') :=
  ⟨h.1.seq (fun x t i => (j x t i).1),
    (h.1.cong (fun x t i => (j x t i).2)).trans (by simp only [seq, h.2])⟩

theorem Equal.map {z'} (h : Equal L γ z s f g)
    (i : ∀ x t, arrive L γ z x t → arrive N γ z' x t) : Equal N γ z' s f g :=
  ⟨fun _ _ _ j => i _ _ (h.1 _ _ _ j), h.2⟩

theorem Valid.narrow (h : Valid L γ z a b s f) (i : SubD N L) : Valid N γ z a b s f :=
  Good.mono h id id (fun x _ j => ⟨j.1, j.2.map (i.sound.1 γ x)⟩) (fun x _ => (i.sound.2 x).1)

theorem stoup (h : arrive L γ z x s) : Valid L γ z a (promise L x) s (pureC x) := by
  refine ⟨?_, fun _ => pure_has _, fun r => ⟨_, fun _ _ => rfl, fun _ e => (Option.some.inj e) ▸ ⟨h, r⟩⟩⟩
  intro c y u p
  obtain ⟨_, i, rfl, e⟩ := pure_out.mp p
  exact h.up ⟨i.1, e.symm⟩

theorem arrive.cast (h : arrive L γ z x s) (i : L.set Fx.none = N.set Fx.none) : arrive N γ z x s := by
  unfold arrive at *
  rwa [← LTyR.at_eq_of_set_eq i]

theorem arrive.sub (h : arrive L γ z x s) (i : SubD N L) : arrive N γ z x s :=
  ⟨h.1, h.2.map (i.sound.1 γ x)⟩

theorem arrive.ex {M : LTyR (T).parts (A :: Γ) l} (h : arrive M.ex γ z x s) :
    ∃ i, arrive M (γ, i) z x s := HeapTest.arrive.ex (s := base s) (M := M) (γ := γ) (z := z) (x := x) h

theorem arrive.unframe {F : CAssn T Γ} (h : arrive (L.star F) γ z x s) :
    ∃ u, Framed F γ z u ∧ arrive L γ u x s := HeapTest.arrive.unframe (s := base s) (L := L) (F := F) (γ := γ) (z := z) (x := x) h

variable {F : CAssn (thr 𝔸) Γ}

theorem Valid.frame {z'} (h : Valid L γ z' a b s f) (i : Framed F γ z z') :
    Valid (L.star F) γ z a b s f :=
  Good.mono h id id (fun _ t a => i.restore (s := base t) a) (fun _ _ u => by rwa [promise, LTyR.fx_star])

theorem Valid.then_ (h : Valid L γ z a b s f) (δ : Fx) : Valid (L.seq δ) γ z a (b ∧ δ.ro) s f :=
  Good.mono h id And.left (fun _ _ u => by rwa [arrive, LTyR.at_seq])
    (fun _ v u => by rw [promise, LTyR.fx_seq_apply]; exact ⟨u, v.2⟩)

theorem Valid.inv (h : Valid L γ z a b s f) (ro : b) (i : Here γ z (F.sat γ) s) :
    Valid (L.and F) γ z a b s f := by
  obtain ⟨v, e, p⟩ := h.read ro
  have out (x) (k : v = some x) : arrive (L.and F) γ z x s ∧ promise (L.and F) x := by
    obtain ⟨⟨m, u, g, w, q, j⟩, r⟩ := p x k
    obtain ⟨_, _, w', l, j'⟩ := i
    have eq := join_cancel j' j
    refine ⟨⟨m, u, g, w, ?_, j⟩, by rwa [promise, LTyR.fx_and]⟩
    rw [LTyR.at_and]
    exact ⟨q, eq ▸ l⟩
  refine ⟨?_, h.has, fun _ => ⟨v, e, out⟩⟩
  intro c x t j
  rw [e _ .self] at j
  cases v with
  | none => exact j.elim
  | some y =>
    obtain ⟨_, l, rfl, k⟩ := pure_out.mp j
    exact (out _ rfl).1.up ⟨l.1, k.symm⟩

theorem stopped : Valid L γ z a False s signal := ⟨fun _ _ _ => False.elim, fun _ => .inl trivial, False.elim⟩

theorem Equal.symm (h : Equal L γ z s f g) : Equal L γ z s g f :=
  ⟨by unfold Safe; rw [← h.2]; exact h.1, h.2.symm⟩

theorem Equal.trans {r} (h : Equal L γ z s f g) (i : Equal L γ z s g r) : Equal L γ z s f r :=
  ⟨h.1, h.2.trans i.2⟩

theorem test_nat {n} (u : CTm T Γ m (.lab k)) (r : CTm T Γ l (.lab m))
    (t : CTm T Γ (.prod k n) (.lab n)) (x : (I).lab n) :
    test (.fix (u.ssubst r) t) γ x =
      test (.fix r (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) γ x := by
  simp only [test, test_ssubst, fixed]
  rw [← seq_assoc, ← loop_nat]
  congr 2
  funext a
  rw [← shift _ _ (test_end t γ a)]
  congr 1
  funext b
  cases b with
  | inl y =>
    simp only [Sum.elim_inl, wait_seq, test_wait]
    exact (map_now _ _ (test_end u γ y)).symm
  | inr => exact wait_now _

theorem test_diag (r : CTm T Γ l (.lab k)) (t : CTm T Γ (.prod (.prod k m) m) (.lab m)) (x : (I).lab m) :
    test (.fix r (.fix .stoup t)) γ x =
      test (.fix r (t.ssubst (.pair .stoup (.snd .stoup)))) γ x := by
  have e : fixed pureC (test t γ) = loop (test t γ) := funext (loop_end _ (test_end t γ))
  simp only [test, test_ssubst, e]
  unfold fixed
  rw [loop_diag]
  congr 2
  funext a
  rw [← map_now _ _ (test_end t γ a)]
  congr 1
  funext b
  cases b <;> rfl

end SSA.HeapTest.Refill
