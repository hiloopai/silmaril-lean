module

public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Frame
public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Structural

/-! Equations match the entire instrumented answer. Read-only returns preserve depth. -/

@[expose] public section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸
variable {σ : Schedule}


def land (L : LTyR (T).parts Γ l) (γ : (I).env Γ) (z : Frame 𝔸 σ) (e : Exit 𝔸 l) :=
  arrive L γ z (reply e)

def unchanged (L : LTyR (T).parts Γ l) (n : Meter 𝔸) (x : Exit 𝔸 l) :=
  promise L (reply x) ∧ depth x = n

abbrev Valid (L : LTyR (T).parts Γ l) (γ : (I).env Γ) (z : Frame 𝔸 σ) (n : Meter 𝔸) (a b : Prop) :=
  Good a b (land L γ z) (unchanged L n)

def Equal (L : LTyR (T).parts Γ l) (γ : (I).env Γ) (z : Frame 𝔸 σ) (s : State 𝔸)
    (f g : Cmd 𝔸 (Exit 𝔸 l)) := Safe (land L γ z) s f ∧ f s = g s

/-- Only inner equations are premises of effect transfer. All typings are
tested, including typings of programs containing thread operations. -/
def Holds (σ : Schedule) : CJudg T (eff 𝔸) → Prop
  | .reg μ L u P ε => ∀ γ (z : Frame 𝔸 σ) n s, Start γ z (P.sat γ) s → Valid L γ z n (total μ) ε.ro s (test σ u γ n)
  | .lab μ L u M => ∀ γ (z : Frame 𝔸 σ) x s, land M γ z x s →
      Valid L γ z (depth x) (total μ) (promise M (reply x)) s (test σ u γ x)
  | .eqReg b L u v P => b = false → ∀ γ (z : Frame 𝔸 σ) n s, Start γ z (P.sat γ) s →
      Equal L γ z s (test σ u γ n) (test σ v γ n)
  | .eqLab b L u v M => b = false → ∀ γ (z : Frame 𝔸 σ) x s, land M γ z x s →
      Equal L γ z s (test σ u γ x) (test σ v γ x)

variable {γ : (model 𝔸).env Γ} {z : Frame 𝔸 σ} {s : State 𝔸} {A : sig.Ty}
  {L N : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k} {F : CAssn (thr 𝔸) Γ}
  {x : Exit 𝔸 l} {a b : Prop} {n : Meter 𝔸} {f g : Cmd 𝔸 (Exit 𝔸 l)}

theorem land_prod : land (.prod L K) γ z = Sum.elim (land L γ z) (land K γ z) := by
  funext x s
  cases x <;> simp only [land, reply, Sum.elim_inl, Sum.elim_inr] <;> rw [arrive_prod] <;> rfl

theorem unchanged_prod : unchanged (.prod L K) n = Sum.elim (unchanged L n) (unchanged K n) := by
  funext x; cases x <;> rfl

theorem Valid.drop {x : (I).ty A} (h : Valid L.wk (γ, x) z n a b s f) : Valid L γ z n a b s f :=
  h.mono id id (fun _ _ j => arrive.pop j) (fun _ _ j => by rwa [unchanged, promise, LTyR.fx_wk] at j)

theorem Valid.equal (h : Valid L γ z n a b s f) (e : f s = g s) : Equal L γ z s f g := ⟨h.safe, e⟩

theorem Valid.rebase (h : Valid L γ z n a b s f) (d : Meter 𝔸) :
    Valid L γ z d a (b ∧ n = d) s f :=
  h.mono id And.left (fun _ _ => id) (fun _ i j => ⟨j.1, j.2.trans i.2⟩)

theorem Valid.bind {Δ : Ctx sig} {δ : (I).env Δ} {W : LTyR (T).parts Δ l}
    {u : Cmd 𝔸 (Exit 𝔸 k)} (h : Valid K γ z n a b s u)
    {r : Exit 𝔸 k → Cmd 𝔸 (Exit 𝔸 l)}
    (j : ∀ x t, land K γ z x t → Valid W δ z (depth x) a (promise K (reply x)) t (r x)) :
    Valid W δ z n a b s (seq u r) :=
  h.seq (fun x t i => (j x t i).rebase n)

theorem Equal.drop {x : (I).ty A} (h : Equal L.wk (γ, x) z s f g) : Equal L γ z s f g :=
  ⟨fun _ _ _ j => arrive.pop (h.1 _ _ _ j), h.2⟩

theorem Equal.bind {u v : Cmd 𝔸 (Exit 𝔸 k)} (h : Equal K γ z s u v)
    {r r' : Exit 𝔸 k → Cmd 𝔸 (Exit 𝔸 l)}
    (j : ∀ x t, land K γ z x t → Equal L γ z t (r x) (r' x)) :
    Equal L γ z s (seq u r) (seq v r') :=
  ⟨h.1.seq (fun x t i => (j x t i).1),
    (h.1.cong (fun x t i => (j x t i).2)).trans (by simp only [seq, h.2])⟩

theorem Equal.map {z' : Frame 𝔸 σ} (h : Equal L γ z s f g)
    (i : ∀ x t, land L γ z x t → land N γ z' x t) : Equal N γ z' s f g :=
  ⟨fun _ _ _ j => i _ _ (h.1 _ _ _ j), h.2⟩

theorem Equal.symm (h : Equal L γ z s f g) : Equal L γ z s g f :=
  ⟨by unfold Safe; rw [← h.2]; exact h.1, h.2.symm⟩

theorem Equal.trans {r} (h : Equal L γ z s f g) (i : Equal L γ z s g r) : Equal L γ z s f r :=
  ⟨h.1, h.2.trans i.2⟩

theorem Valid.narrow (h : Valid L γ z n a b s f) (i : SubD N L) : Valid N γ z n a b s f :=
  h.mono id id (fun _ _ j => arrive.sub j i) (fun x _ j => ⟨(i.sound.2 (reply x)).1 j.1, j.2⟩)

theorem Valid.frame {z'} (h : Valid L γ z' n a b s f) (i : Framed F γ z z') :
    Valid (L.star F) γ z n a b s f :=
  h.mono id id (fun _ _ j => i.restore j) (fun _ _ u => by rwa [unchanged, promise, LTyR.fx_star])

theorem Valid.then_ (h : Valid L γ z n a b s f) (δ : Fx) :
    Valid (L.seq δ) γ z n a (b ∧ δ.ro) s f :=
  h.mono id And.left (fun _ _ u => by rwa [land, arrive, LTyR.at_seq])
    (fun _ v u => by rw [unchanged, promise, LTyR.fx_seq_apply]; exact ⟨⟨u.1, v.2⟩, u.2⟩)

theorem stoup (h : land L γ z x s) : Valid L γ z (depth x) a (promise L (reply x)) s (pureC x) := by
  refine ⟨?_, fun _ => pure_has _, fun r => ⟨_, fun _ _ => rfl, fun _ e => (Option.some.inj e) ▸ ⟨h, r, rfl⟩⟩⟩
  intro c y u p
  obtain ⟨_, i, rfl, e⟩ := pure_out.mp p
  exact arrive.up h ⟨i.1, e.symm⟩

theorem stopped : Valid L γ z n a False s signal := ⟨fun _ _ _ => False.elim, fun _ => .inl trivial, False.elim⟩

theorem Valid.inv {z : Frame 𝔸 .stopped} (h : Valid L γ z n a b s f) (ro : b) (i : Start γ z (F.sat γ) s) :
    Valid (L.and F) γ z n a b s f := by
  obtain ⟨v, e, p⟩ := h.read ro
  have out (x) (k : v = some x) : land (L.and F) γ z x s ∧ unchanged (L.and F) n x := by
    obtain ⟨⟨m, u, g, w, q, j⟩, r⟩ := p x k
    obtain ⟨_, _, w', l, j'⟩ := i
    have eq := join_cancel j' j
    refine ⟨⟨m, u, g, w, ?_, j⟩, by rwa [unchanged, promise, LTyR.fx_and]⟩
    rw [LTyR.at_and]
    exact ⟨q, eq ▸ l⟩
  refine ⟨?_, h.has, fun _ => ⟨v, e, out⟩⟩
  intro c x t j
  rw [e _ .self] at j
  cases v with
  | none => exact j.elim
  | some y =>
    obtain ⟨_, l, rfl, k⟩ := pure_out.mp j
    exact arrive.up (out _ rfl).1 ⟨l.1, k.symm⟩

/-- Read-only code has a quiet answer even when every thread former
signals. Reuse that answer with its *same* box to restore an invariant. -/
theorem readonly {r : CTm T Γ l .reg} {eager : Bool} {u : Frame 𝔸 .stopped}
    {v : Frame 𝔸 (.live eager)} (j : Locks.Covers v u)
    (h : Valid L γ u n a b s (test .stopped r γ n)) (hb : b) :
    Valid L γ v n a b s (test (.live eager) r γ n) := by
  obtain ⟨x, e, k⟩ := h.read hb
  have eq : Same s (test .stopped r γ n) (test (.live eager) r γ n) := by
    intro t i
    apply preserved
    rw [e t i]
    cases x <;> exact id
  refine ⟨?_, ?_, fun _ => ⟨x, fun t i => (eq t i).symm.trans (e t i),
    fun y m => ⟨Locks.arrive.of_here j (k y m).1, (k y m).2⟩⟩⟩
  · intro c y t o
    rw [← eq _ .self] at o
    exact Locks.arrive.of_here j (h.safe c y t o)
  · intro i
    unfold Has
    rw [← eq _ .self]
    exact h.has i

end SSA.HeapTest.Depth
