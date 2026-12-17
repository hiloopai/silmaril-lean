module

public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Vault
public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Unmarked
public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Rules

/-! Reassign the deposits when the proof changes its frame. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

def arrive (L : LTyR (T).parts Γ l) (γ : (I).env Γ) (z : Owned 𝔸) (e : (I).lab l) (s : State 𝔸) :=
  s.1.Knows e ∧ At γ z (L.at γ e) s

def Valid (L : LTyR (T).parts Γ l) (γ : (I).env Γ) (z : Owned 𝔸) (a b : Prop) :=
  Good a b (arrive L γ z) (promise L)

def Equal (L : LTyR (T).parts Γ l) (γ : (I).env Γ) (z : Owned 𝔸) (s : State 𝔸)
    (f g : Cmd 𝔸 ((I).lab l)) := Safe (arrive L γ z) s f ∧ f s = g s

def Holds : CJudg T (eff 𝔸) → Prop
  | .reg μ L u P ε => ∀ γ z s, At γ z (P.sat γ) s → Valid L γ z (total μ) ε.ro s (test u γ ())
  | .lab μ L u M => ∀ γ z x s, arrive M γ z x s → Valid L γ z (total μ) (promise M x) s (test u γ x)
  | .eqReg b L u v P => b = false → ∀ γ z s, At γ z (P.sat γ) s → Equal L γ z s (test u γ ()) (test v γ ())
  | .eqLab b L u v M => b = false → ∀ γ z x s, arrive M γ z x s → Equal L γ z s (test u γ x) (test v γ x)

variable {γ : (model 𝔸).env Γ} {z : Owned 𝔸} {s t : State 𝔸} {A : sig.Ty}
  {P Q : Set (Owned 𝔸)} {L N : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {x : (model 𝔸).lab l} {a b : Prop} {f g : Cmd 𝔸 ((model 𝔸).lab l)}

theorem At.up (p : At γ z P s) (h : Above s t) : At γ z P t := by
  obtain ⟨u, i, k⟩ := p
  exact ⟨u, i, k.up h⟩

theorem At.map (h : At γ z P s) (i : P ⊆ Q) : At γ z Q s := by
  obtain ⟨u, j, k⟩ := h
  exact ⟨u, j, k.map i⟩

theorem At.push (h : At γ z P s) {x : (model 𝔸).ty A} (i : s.1.Knows x) :
    At (Γ := A :: Γ) (γ, x) z P s := by
  obtain ⟨u, j, k⟩ := h
  exact ⟨u, j, k.push i⟩

theorem At.pop {x : (model 𝔸).ty A} (h : At (Γ := A :: Γ) (γ, x) z P s) : At γ z P s := by
  obtain ⟨u, j, k⟩ := h
  exact ⟨u, j, k.pop⟩

theorem At.ex {P : CAssn T (A :: Γ)} (h : At γ z (P.ex.sat γ) s) :
    ∃ x, At (Γ := A :: Γ) (γ, x) z (P.sat (γ, x)) s := by
  obtain ⟨u, j, k⟩ := h
  obtain ⟨v, a⟩ := k.ex
  exact ⟨v, u, j, a⟩

theorem At.or (h : At γ z (P ∪ Q) s) : At γ z P s ∨ At γ z Q s := by
  obtain ⟨u, j, k⟩ := h
  exact k.or.imp (fun m => ⟨u, j, m⟩) (fun m => ⟨u, j, m⟩)

theorem At.bot (h : At γ z ∅ s) : False := h.choose_spec.2.bot

theorem At.known (h : At γ z P s) : s.1.Knows γ := h.choose_spec.2.1

theorem arrive.of_here {u : Box 𝔸} (j : Covers z u) (h : HeapTest.arrive L γ u x s) :
    arrive L γ z x s := ⟨h.1, u, j, h.2⟩

theorem arrive.to_here (h : arrive L γ z x s) : ∃ u, Covers z u ∧ HeapTest.arrive L γ u x s := by
  obtain ⟨i, u, j, k⟩ := h
  exact ⟨u, j, i, k⟩

theorem arrive.ex {M : LTyR (T).parts (A :: Γ) l} (h : arrive M.ex γ z x s) :
    ∃ i, arrive M (γ, i) z x s := by
  obtain ⟨u, j, k⟩ := h.to_here
  obtain ⟨v, a⟩ := k.ex
  exact ⟨v, arrive.of_here j a⟩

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

theorem stopped : Valid L γ z a False s signal := ⟨fun _ _ _ => False.elim, fun _ => .inl trivial, False.elim⟩

theorem Equal.symm (h : Equal L γ z s f g) : Equal L γ z s g f :=
  ⟨by unfold Safe; rw [← h.2]; exact h.1, h.2.symm⟩

theorem Equal.trans {r} (h : Equal L γ z s f g) (i : Equal L γ z s g r) : Equal L γ z s f r :=
  ⟨h.1, h.2.trans i.2⟩

variable {F : CAssn (thr 𝔸) Γ}

def Framed (F : CAssn T Γ) (γ : (I).env Γ) (z z' : Owned 𝔸) :=
  ∃ v ∈ F.sat γ, Join v z z'

theorem At.unframe {U : Set (Owned 𝔸)} (h : At γ z (star U (F.sat γ)) s) :
    ∃ z', Framed F γ z z' ∧ At γ z' U s := by
  obtain ⟨u, ⟨o, v, m, n⟩, a⟩ := h
  obtain ⟨w, ⟨e, i, y, p, j⟩, k⟩ := a.unframe
  obtain ⟨r, g, l⟩ := join_assoc' j n
  exact ⟨r, ⟨y, p, g⟩, w, ⟨i.trans o, v, e.symm ▸ m, l⟩, k⟩

theorem Framed.restore {z'} (i : Framed F γ z z') (h : arrive L γ z' x s) :
    arrive (L.star F) γ z x s := by
  obtain ⟨y, p, j⟩ := i
  obtain ⟨w, ⟨o, v, m, n⟩, k⟩ := h.to_here
  obtain ⟨r, g, l⟩ := join_assoc j n
  let u := {w with frame := r}
  have e : HeapTest.Framed F γ u w := ⟨rfl, rfl, y, p, l⟩
  exact arrive.of_here (u := u) ⟨o, v, m, g⟩ (e.restore k)

theorem arrive.unframe (h : arrive (L.star F) γ z x s) :
    ∃ z', Framed F γ z z' ∧ arrive L γ z' x s := by
  obtain ⟨i, h⟩ := h
  rw [LTyR.at_star] at h
  obtain ⟨z', j, k⟩ := h.unframe
  exact ⟨z', j, i, k⟩

theorem Valid.frame {z'} (h : Valid L γ z' a b s f) (i : Framed F γ z z') :
    Valid (L.star F) γ z a b s f :=
  Good.mono h id id (fun _ _ => i.restore) (fun _ _ u => by rwa [promise, LTyR.fx_star])

theorem Valid.then_ (h : Valid L γ z a b s f) (δ : Fx) : Valid (L.seq δ) γ z a (b ∧ δ.ro) s f :=
  Good.mono h id And.left (fun _ _ u => by rwa [arrive, LTyR.at_seq])
    (fun _ v u => by rw [promise, LTyR.fx_seq_apply]; exact ⟨u, v.2⟩)

/-- On a read-only computation the original test is quiet, so its exact
box (including the reserve) can be reused even for an intersection of exits. -/
theorem readonly {r : CTm T Γ l .reg} {u : Box 𝔸}
    (j : Covers z u) (h : HeapTest.Valid L γ u a b s (HeapTest.test r γ ())) (hb : b) :
    Valid L γ z a b s (test r γ ()) := by
  obtain ⟨v, e, n⟩ := h.read hb
  have eq : Same s (HeapTest.test r γ ()) (test r γ ()) := by
    intro t i
    apply preserved
    rw [e t i]
    cases v <;> exact id
  refine ⟨?_, ?_, fun _ => ⟨v, fun t i => (eq t i).symm.trans (e t i),
    fun x m => ⟨arrive.of_here j (n x m).1, (n x m).2⟩⟩⟩
  · intro c x t k
    rw [← eq _ .self] at k
    exact arrive.of_here j (h.safe _ _ _ k)
  · intro i
    unfold Has
    rw [← eq _ .self]
    exact h.has i

end SSA.HeapTest.Locks
