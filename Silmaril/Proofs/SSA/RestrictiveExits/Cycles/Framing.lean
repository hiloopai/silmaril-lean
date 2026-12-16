module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Holds

/-! Frame splitting, existential witnesses and restoration of read-only invariants. -/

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

theorem known_part {v w h : Owned 𝔸} {D : World 𝔸} (j : Join v w h) (k : D.Knows h) : D.Knows v := by
  unfold World.Knows at *
  rw [lpart_W1 Heap.w1 _ _ _ j] at k
  exact fun _ i => k (Finset.mem_union_left _ i)

theorem Here.ex {P : CAssn T (A :: Γ)} (h : Here γ z (P.ex.sat γ) s) :
    ∃ x, Here (Γ := A :: Γ) (γ, x) z (P.sat (γ, x)) s := by
  obtain ⟨u, v, w, ⟨x, p⟩, j⟩ := h
  obtain ⟨π, e, k⟩ := move x ((knows_pair γ w).mpr ⟨u, known_part j v⟩)
  obtain ⟨e, i⟩ := Prod.mk.inj e
  have q := P.smul_mem π (γ, x) w p
  change π • w ∈ P.sat (π • γ, π • x) at q
  rw [i, e] at q
  exact ⟨_, (knows_pair ..).mpr ⟨u, k⟩, v, w, q, j⟩

theorem arrive.ex {M : LTyR (T).parts (A :: Γ) l} (h : arrive M.ex γ z x s) :
    ∃ i, arrive M (γ, i) z x s := by
  obtain ⟨r, u, v, w, p, j⟩ := h
  rw [LTyR.at_ex] at p
  obtain ⟨i, p⟩ := p
  obtain ⟨π, e, k⟩ := move i ((knows_pair γ (x, w)).mpr ⟨u, (knows_pair ..).mpr ⟨r, known_part j v⟩⟩)
  obtain ⟨e, i'⟩ := Prod.mk.inj e
  obtain ⟨f, g⟩ := Prod.mk.inj i'
  have q := LTyR.at_smul_mem π M (γ, i) x w p
  change π • w ∈ M.at (π • γ, π • i) (π • x) at q
  rw [e, f, g] at q
  exact ⟨_, r, (knows_pair ..).mpr ⟨u, k⟩, v, w, q, j⟩

def Framed (F : CAssn T Γ) (γ : (I).env Γ) (z z' : Box 𝔸) :=
  z'.tok = z.tok ∧ z'.obs = z.obs ∧ ∃ v ∈ F.sat γ, Join v z.frame z'.frame

theorem Here.unframe {U : Set (Owned 𝔸)} (h : Here γ z (star U (F.sat γ)) s) :
    ∃ z', Framed F γ z z' ∧ Here γ z' U s := by
  obtain ⟨u, k, _, ⟨w, v, p, q, j⟩, i⟩ := h
  obtain ⟨fr, l, m⟩ := join_assoc j i
  exact ⟨{z with frame := fr}, ⟨rfl, rfl, v, q, l⟩, u, k, w, p, m⟩

theorem arrive.unframe (h : arrive (L.star F) γ z x s) :
    ∃ z', Framed F γ z z' ∧ arrive L γ z' x s := by
  obtain ⟨i, h⟩ := h
  rw [LTyR.at_star] at h
  obtain ⟨z', j, k⟩ := h.unframe
  exact ⟨z', j, i, k⟩

theorem Framed.restore {z'} (i : Framed F γ z z') (h : arrive L γ z' x s) :
    arrive (L.star F) γ z x s := by
  obtain ⟨e, f, v, q, j⟩ := i
  have eq : z'.full s = z.full s := by simp only [Box.full, e, f]
  obtain ⟨m, u, k, w, p, l⟩ := h
  rw [eq] at k l
  obtain ⟨r, a, b⟩ := join_assoc' l j
  refine ⟨m, u, k, r, ?_, b⟩
  rw [LTyR.at_star]
  exact ⟨w, v, p, q, a⟩

theorem Valid.frame {z'} (h : Valid L γ z' a b s f) (i : Framed F γ z z') :
    Valid (L.star F) γ z a b s f :=
  Good.mono h id id (fun _ _ => i.restore) (fun _ _ u => by rwa [promise, LTyR.fx_star])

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

end SSA.HeapTest
