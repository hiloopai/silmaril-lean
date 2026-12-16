module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Names
public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Read

/-! Refinement and effect obligations for the test, quantified over all frames. -/

@[expose] public section
namespace SSA.HeapTest

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

abbrev Owned (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] := LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml

structure Box (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] where
  tok : Tok 𝔸 (thr 𝔸).Fml
  obs : Obs
  frame : Owned 𝔸

def Box.full (z : Box 𝔸) (s : State 𝔸) : Owned 𝔸 := ((s.2, z.tok), z.obs)

def Here (γ : (I).env Γ) (z : Box 𝔸) (P : Set (Owned 𝔸)) (s : State 𝔸) : Prop :=
  s.1.Knows γ ∧ s.1.Knows (z.full s) ∧ ∃ w ∈ P, Join w z.frame (z.full s)

def arrive (L : LTyR (T).parts Γ l) (γ : (I).env Γ) (z : Box 𝔸) (e : (I).lab l) (s : State 𝔸) :=
  s.1.Knows e ∧ Here γ z (L.at γ e) s

def promise (L : LTyR (T).parts Γ l) (e : (I).lab l) := (L.fx e).ro

def Valid (L : LTyR (T).parts Γ l) (γ : (I).env Γ) (z : Box 𝔸) (a b : Prop) :=
  Good a b (arrive L γ z) (promise L)

def Equal (L : LTyR (T).parts Γ l) (γ : (I).env Γ) (z : Box 𝔸) (s : State 𝔸)
    (f g : Cmd 𝔸 ((I).lab l)) := Safe (arrive L γ z) s f ∧ f s = g s

def total : Mode → Prop | .part => False | .tot => True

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
  have e : z.full s = z.full t := by simp only [Box.full, h.2]
  exact ⟨p.1.trans h.1, e ▸ p.2.1.trans h.1, e ▸ p.2.2⟩

theorem arrive.up (p : arrive L γ z x s) (h : Above s t) : arrive L γ z x t :=
  ⟨p.1.trans h.1, p.2.up h⟩

theorem Here.map (h : Here γ z P s) (i : P ⊆ Q) : Here γ z Q s := by
  obtain ⟨u, v, w, p, j⟩ := h
  exact ⟨u, v, w, i p, j⟩

theorem Here.push (h : Here γ z P s) {x : (model 𝔸).ty A} (i : s.1.Knows x) :
    Here (Γ := A :: Γ) (γ, x) z P s :=
  ⟨(knows_pair ..).mpr ⟨h.1, i⟩, h.2⟩

theorem Here.pop {x : (model 𝔸).ty A} (h : Here (Γ := A :: Γ) (γ, x) z P s) : Here γ z P s :=
  ⟨((knows_pair ..).mp h.1).1, h.2⟩

theorem arrive.pop {x : (model 𝔸).ty A} {y} (h : arrive L.wk (γ, x) z y s) : arrive L γ z y s := by
  obtain ⟨i, h⟩ := h
  rw [LTyR.at_wk] at h
  exact ⟨i, h.pop⟩

theorem arrive_prod : arrive (.prod L K) γ z = Sum.elim (arrive L γ z) (arrive K γ z) := by
  funext e s
  cases e <;> simp only [arrive, knows_inl, knows_inr, Sum.elim_inl, Sum.elim_inr] <;> rfl

theorem promise_prod : promise (.prod L K) = Sum.elim (promise L) (promise K) := by
  funext e; cases e <;> rfl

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

end SSA.HeapTest
