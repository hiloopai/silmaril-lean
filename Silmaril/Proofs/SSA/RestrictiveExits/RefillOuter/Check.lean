module

public import Silmaril.SSA.RestrictiveExits.RefillOuter.Defs
public import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Rules

/-! # Equality without an ambient obligation. Feedback adapts Refill/Fix. -/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Refill.Outer

open Ref SSA.Std Nom SepAlg Silmaril.SSA.RestrictiveExits.Outer
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

/-- In testing outer equations, the ambient resource carries no obligation.
Ordinary judgments, including premises used in effect transfer, remain unrestricted. -/
def Check : CJudg T (eff 𝔸) → Prop
  | .reg μ L u P ε => Holds (.reg μ L u P ε)
  | .lab μ L u M => Holds (.lab μ L u M)
  | .eqReg _ L u v P => ∀ γ z, z.obs = .none → ∀ s, Here γ z (P.sat γ) s →
      Equal L γ z s (test u γ ()) (test v γ ())
  | .eqLab _ L u v M => ∀ γ z, z.obs = .none → ∀ x s, arrive M γ z x s →
      Equal L γ z s (test u γ x) (test v γ x)

theorem restrict {j : CJudg T (eff 𝔸)} (h : Holds (inner j)) : Check j := by
  cases j
  · exact h
  · exact h
  all_goals exact fun γ z _ => h rfl γ z

variable {L : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k} {M : LTyR (thr 𝔸).parts Γ m}
  {s s' : CTm (thr 𝔸) Γ l (.lab k)} {t t' : CTm (thr 𝔸) Γ (.prod k m) (.lab m)}

theorem fix_equal {b : Bool} (hs : Check (.eqLab b L s s' K)) (ht : Check (.eqLab b (.prod K M) t t' M)) :
    Check (.eqLab b L (.fix s t) (.fix s' t') M) := by
  intro γ z i x v p
  have h := ht γ z i
  unfold Equal at h
  rw [arrive_prod] at h
  have safe := fun a u p => (h a u p).1
  have j : Equal K γ z v (loop (test t γ) x) (loop (test t' γ) x) :=
    ⟨loop_safe safe p, loop_eq safe (fun a u p => (h a u p).2) p⟩
  exact j.bind (hs γ z i)

variable {O : sig.Ty} {N : LTyR (thr 𝔸).parts (O :: Γ) m}
  {ρ : (thr 𝔸).parts.ty O → (thr 𝔸).parts.ty O → Prop}
  {eqv : ∀ (π : FinPerm 𝔸) i j, ρ i j → ρ (π • i) (π • j)}
  {γ : (model 𝔸).env Γ} {z : Box 𝔸} {x : (model 𝔸).lab m} {v : State 𝔸} {n : (model 𝔸).ty O}

theorem fix_unique {b : Bool} {r : CTm T Γ l (.lab m)} (wf : WellFounded ρ)
    (ht : Holds (.lab .part (.prod K.wk (N.lower ρ eqv)) t.wk N))
    (hr : Check (.eqLab b L r (t.ssubst (.pair s r)) N.ex)) :
    Check (.eqLab b L r (.fix s t) N.ex) := by
  intro γ z flag x v p
  refine ⟨(hr γ z flag x v p).1, ?_⟩
  obtain ⟨n, h⟩ := p.ex
  clear p
  induction n using wf.induction generalizing x v with
  | h n ih =>
    rw [(hr γ z flag x v h.pack).2, test_ssubst]
    simp only [test]
    rw [unroll]
    have a := ht (γ, n) z x v h
    rw [test_wk] at a
    apply a.safe.cong
    intro y u i
    rw [arrive_prod] at i
    cases y with
    | inl => rfl
    | inr y =>
      obtain ⟨m, j, k⟩ := arrive.lower i
      exact ih m j y u k

theorem under {A : sig.Ty} {R : CAssn T (A :: Γ)} {r r' : CTm T (A :: Γ) l .reg}
    {u : Cmd 𝔸 ((I).ty A)} {w : State 𝔸} {a b : Prop} {c : Bool} (o : z.obs = .none)
    (h : Prefix R γ z a b w u) (i : Check (.eqReg c L.wk r r' R)) :
    Equal L γ z w (seq u fun x => test r (γ, x) ()) (seq u fun x => test r' (γ, x) ()) :=
  ⟨h.safe.seq (fun x t j => (i (γ, x) z o t j).drop.1),
   h.safe.cong (fun x t j => (i (γ, x) z o t j).2)⟩

end SSA.HeapTest.Refill.Outer
