module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Framing

/-! All fixed point rules, including uniqueness on a well-founded variant. -/

@[expose] public section
namespace SSA.HeapTest

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

variable {L : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k} {M : LTyR (thr 𝔸).parts Γ m}
  {s s' : CTm (thr 𝔸) Γ l (.lab k)} {t t' : CTm (thr 𝔸) Γ (.prod k m) (.lab m)}

theorem fix_type (hs : Holds (.lab .part L s K)) (ht : Holds (.lab .part (.prod K M) t M)) :
    Holds (.lab .part L (.fix s t) M) := by
  intro γ z x v p
  have h := ht γ z
  unfold Valid at h
  rw [arrive_prod, promise_prod] at h
  exact Good.seq (loop_good h p) (hs γ z)

theorem fix_equal {b : Bool} (hs : Holds (.eqLab b L s s' K)) (ht : Holds (.eqLab b (.prod K M) t t' M)) :
    Holds (.eqLab b L (.fix s t) (.fix s' t') M) := by
  intro i γ z x v p
  have h := ht i γ z
  unfold Equal at h
  rw [arrive_prod] at h
  have safe := fun a u p => (h a u p).1
  have j : Equal K γ z v (loop (test t γ) x) (loop (test t' γ) x) :=
    ⟨loop_safe safe p, loop_eq safe (fun a u p => (h a u p).2) p⟩
  exact j.bind (hs i γ z)

variable {O : sig.Ty} {N : LTyR (thr 𝔸).parts (O :: Γ) m}
  {ρ : (thr 𝔸).parts.ty O → (thr 𝔸).parts.ty O → Prop}
  {eqv : ∀ (π : FinPerm 𝔸) i j, ρ i j → ρ (π • i) (π • j)}
  {γ : (model 𝔸).env Γ} {z : Box 𝔸} {x : (model 𝔸).lab m} {v : State 𝔸} {n : (model 𝔸).ty O}

theorem arrive.lower (h : arrive (N.lower ρ eqv) (γ, n) z x v) :
    ∃ i, ρ i n ∧ arrive N (γ, i) z x v := by
  obtain ⟨r, u, k, w, p, j⟩ := h
  rw [LTyR.at_lower] at p
  obtain ⟨i, q, p⟩ := p
  obtain ⟨π, e, l⟩ := move i ((knows_pair (γ, n) (x, w)).mpr ⟨u, (knows_pair ..).mpr ⟨r, known_part j k⟩⟩)
  obtain ⟨e, g⟩ := Prod.mk.inj e
  obtain ⟨a, b⟩ := Prod.mk.inj e
  obtain ⟨c, d⟩ := Prod.mk.inj g
  have h := LTyR.at_smul_mem π N (γ, i) x w p
  change π • w ∈ N.at (π • γ, π • i) (π • x) at h
  rw [a, c, d] at h
  exact ⟨_, by rw [← b]; exact eqv π _ _ q, r, (knows_pair ..).mpr ⟨((knows_pair ..).mp u).1, l⟩, k, w, h, j⟩

theorem arrive.pack (h : arrive N (γ, n) z x v) : arrive N.ex γ z x v := by
  refine ⟨h.1, h.2.pop.map ?_⟩
  rw [LTyR.at_ex]
  exact fun _ a => ⟨n, a⟩

theorem fix_total (wf : WellFounded ρ) (hs : Holds (.lab .tot L s K))
    (ht : Holds (.lab .tot (.prod K.wk (N.lower ρ eqv)) t.wk N)) :
    Holds (.lab .tot L (.fix s t) N.ex) := by
  intro γ z x v p
  obtain ⟨n, h⟩ := p.ex
  clear p
  simp only [test, promise, LTyR.fx_ex]
  induction n using wf.induction generalizing x v with
  | h n ih =>
    rw [unroll]
    have a := ht (γ, n) z x v h
    rw [test_wk] at a
    apply Good.seq a
    intro y u i
    rw [arrive_prod] at i
    cases y with
    | inl y =>
      change Good _ (promise K.wk y) _ _ _ _
      rw [promise, LTyR.fx_wk]
      exact hs γ z y u (arrive.pop i)
    | inr y =>
      change Good _ (promise (N.lower ρ eqv) y) _ _ _ _
      rw [promise, LTyR.fx_lower]
      obtain ⟨m, j, k⟩ := arrive.lower i
      exact ih m j y u k

theorem fix_unique {b : Bool} {r : CTm T Γ l (.lab m)} (wf : WellFounded ρ)
    (ht : Holds (.lab .part (.prod K.wk (N.lower ρ eqv)) t.wk N))
    (hr : Holds (.eqLab b L r (t.ssubst (.pair s r)) N.ex)) :
    Holds (.eqLab b L r (.fix s t) N.ex) := by
  intro flag γ z x v p
  refine ⟨(hr flag γ z x v p).1, ?_⟩
  obtain ⟨n, h⟩ := p.ex
  clear p
  induction n using wf.induction generalizing x v with
  | h n ih =>
    rw [(hr flag γ z x v h.pack).2, test_ssubst]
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

end SSA.HeapTest
