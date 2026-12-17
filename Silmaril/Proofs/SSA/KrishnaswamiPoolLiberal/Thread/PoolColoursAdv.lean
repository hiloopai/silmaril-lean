module

public import Silmaril.SSA.KrishnaswamiPoolLiberal.Thread.PoolColoursAdv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolColoursAdv.lean
   Revision c93ed2c83d55637022dc372f55ffaeef75a74928. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

section Adv

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F : E.Q → Prop}
  {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {o : Option Fml} {D₀ : Finset 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {L L' : List (Rd 𝔸 S W Fml Y A E.Q)}

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
/-- The starts of the list before, in their order, are the first starts of the list after. -/
theorem Colours.Adv.proof_starts (h : Colours.Adv M sem E c t u L L') :
    ∃ K : List (RStart 𝔸 S W Fml Y A E.Q), L'.map Prod.fst = L.map Prod.fst ++ K := by
  induction h with
  | refl L => exact ⟨[], by simp⟩
  | @snoc L L'' e x' p' g₁' g₂ _ _ _ _ ih =>
    obtain ⟨K, hK⟩ := ih
    exact ⟨⟨u.1, u.2.1.toTbl, x', p', u.2.1.tok.val t, (u.2.1.sansD16 t, g₂, u.2.2)⟩ :: K,
      by rw [hK]; simp⟩
  | fin _ _ _ => exact ⟨[], by simp⟩

/-- The last element of a list with one more element at its end. -/
theorem proof_mem_getLast?_concat {α : Type*} {L : List α} {x e : α} (h : e ∈ (L ++ [x]).getLast?) :
    e = x := by
  simpa [eq_comm] using h

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hc : FunSupports (↑D₀ : Set 𝔸) c)
  (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) → ∀ q, F q → F (π • q))
  (hSp : StopOk sem Sp o)
  (hk : ∀ D x p, D₀ ⊆ D → Supports (↑D : Set 𝔸) x → (Sum.inr x, p) ∈ Mid D →
    ValidRuns M sem Mid Sp D (c x) p)

include hW hM hE hI hsem hc hFπ hSp hk

/-- The rounds that return at once begin, from a last reading at `ret (inr x)`, until a round of an `x₁` whose
body does not return to the loop at once. -/
theorem Colours.proof_ready_silent {x x₁ : A} (hsil : Tree.Silent c x x₁)
    (hx₁ : ∀ x'', c x₁ ≠ Tree.ret (Sum.inr x'')) :
    ∀ (L : List (Rd 𝔸 S W Fml Y A E.Q)) (e : Rd 𝔸 S W Fml Y A E.Q) (p' : Part 𝔸 W Fml),
      Rounds M sem E c F Mid Sp t o D₀ u (L ++ [e]) → Colours t u (L ++ [e]) →
      e.2.2.1.pool.val t = some (Tree.ret (Sum.inr x), p') →
      ∃ L' : List (Rd 𝔸 S W Fml Y A E.Q), Colours.Adv M sem E c t u (L ++ [e]) L' ∧
        Rounds M sem E c F Mid Sp t o D₀ u L' ∧ Colours t u L' ∧
        ∀ e ∈ L'.getLast?, ∀ r p, e.2.2.1.pool.val t ≠ some (Tree.ret r, p) := by
  have e2 : ∀ (L : List (Rd 𝔸 S W Fml Y A E.Q)) x y, L ++ [x, y] = (L ++ [x]) ++ [y] :=
    fun _ _ _ => by simp
  -- one round begins; then the case of the body of the new round
  have key : ∀ (x : A), (∀ x₂, c x = Tree.ret (Sum.inr x₂) →
      ∀ (L : List (Rd 𝔸 S W Fml Y A E.Q)) (e : Rd 𝔸 S W Fml Y A E.Q) (p' : Part 𝔸 W Fml),
      Rounds M sem E c F Mid Sp t o D₀ u (L ++ [e]) → Colours t u (L ++ [e]) →
      e.2.2.1.pool.val t = some (Tree.ret (Sum.inr x₂), p') →
      ∃ L' : List (Rd 𝔸 S W Fml Y A E.Q), Colours.Adv M sem E c t u (L ++ [e]) L' ∧
        Rounds M sem E c F Mid Sp t o D₀ u L' ∧ Colours t u L' ∧
        ∀ e ∈ L'.getLast?, ∀ r p, e.2.2.1.pool.val t ≠ some (Tree.ret r, p)) →
      ∀ (L : List (Rd 𝔸 S W Fml Y A E.Q)) (e : Rd 𝔸 S W Fml Y A E.Q) (p' : Part 𝔸 W Fml),
      Rounds M sem E c F Mid Sp t o D₀ u (L ++ [e]) → Colours t u (L ++ [e]) →
      e.2.2.1.pool.val t = some (Tree.ret (Sum.inr x), p') →
      ∃ L' : List (Rd 𝔸 S W Fml Y A E.Q), Colours.Adv M sem E c t u (L ++ [e]) L' ∧
        Rounds M sem E c F Mid Sp t o D₀ u L' ∧ Colours t u L' ∧
        ∀ e ∈ L'.getLast?, ∀ r p, e.2.2.1.pool.val t ≠ some (Tree.ret r, p) := by
    intro x hnext L e p' hR hC hs
    obtain ⟨g₁', g₂, ha, hb, hR', hC'⟩ := Colours.snoc hW hM hE hI hsem hc hFπ hSp hk hR hC hs
    rw [e2] at hR' hC'
    have hval : (Cfg.one u.2.1.toTbl t (c x) p' (u.2.1.tok.val t) :
        Cfg 𝔸 S W Fml (Y ⊕ A)).pool.val t = some (c x, p') := FMap.val_single_self _ _
    by_cases hret : ∃ r, c x = Tree.ret r
    · obtain ⟨r, hr⟩ := hret
      replace hval : (Cfg.one u.2.1.toTbl t (c x) p' (u.2.1.tok.val t) :
          Cfg 𝔸 S W Fml (Y ⊕ A)).pool.val t = some (Tree.ret r, p') := by rw [hval, hr]
      cases r with
      | inl y =>
        obtain ⟨g₁'', ha', hb', -, hR'', hC''⟩ := Colours.fin hR' hC' hval
        refine ⟨_, Colours.Adv.snoc (g₂ := g₂) hs ha hb ?_, hR'', hC'', fun e' he' r p => ?_⟩
        · rw [e2]
          exact Colours.Adv.fin hval ha' hb'
        · obtain rfl := proof_mem_getLast?_concat he'
          show ((Cfg.one u.2.1.toTbl t (c x) p' (u.2.1.tok.val t) :
            Cfg 𝔸 S W Fml (Y ⊕ A)).pool.erase t).val t ≠ _
          rw [FMap.val_erase_self]
          exact nofun
      | inr x₂ =>
        obtain ⟨L', hA, hR'', hC'', hl⟩ := hnext x₂ hr _ _ _ hR' hC' hval
        refine ⟨L', Colours.Adv.snoc (g₂ := g₂) hs ha hb ?_, hR'', hC'', hl⟩
        rw [e2]
        exact hA
    · refine ⟨_, Colours.Adv.snoc (g₂ := g₂) hs ha hb (Colours.Adv.refl _), ?_, ?_, fun e' he' r p h => ?_⟩
      · rw [e2]; exact hR'
      · rw [e2]; exact hC'
      · rw [e2] at he'
        obtain rfl := proof_mem_getLast?_concat he'
        have h' := hval.symm.trans h
        exact hret ⟨r, congrArg Prod.fst (Option.some.inj h')⟩
  induction hsil with
  | refl x =>
    exact key x fun x₂ h => (hx₁ x₂ h).elim
  | step h _ ih =>
    exact key _ fun x₂ h' => by
      rw [h] at h'
      obtain rfl := Sum.inr_injective (Tree.ret_inj h')
      exact ih hx₁

/-- **The rounds begin until the thread of the loop is not at `ret` in the last reading**, if it is not at
`⊥` in the state.  A loop whose rounds all return at once is `⊥` (`Tree.dagger_ne_bot`). -/
theorem Colours.proof_ready (hR : Rounds M sem E c F Mid Sp t o D₀ u L) (hC : Colours t u L)
    (hnb : ∀ p, u.2.1.pool.val t ≠ some ((⊥ : Tree (thrSigF 𝔸 Fml S).R Y), p)) :
    ∃ L' : List (Rd 𝔸 S W Fml Y A E.Q), Colours.Adv M sem E c t u L L' ∧
      Rounds M sem E c F Mid Sp t o D₀ u L' ∧ Colours t u L' ∧
      ∀ e ∈ L'.getLast?, ∀ r p, e.2.2.1.pool.val t ≠ some (Tree.ret r, p) := by
  rcases L.eq_nil_or_concat with rfl | ⟨L₀, e, rfl⟩
  · exact ⟨[], Colours.Adv.refl _, hR, hC, fun e he => by simp at he⟩
  rw [List.concat_eq_append] at hR hC ⊢
  by_cases hret : ∃ r p, e.2.2.1.pool.val t = some (Tree.ret r, p)
  · obtain ⟨r, p', hs⟩ := hret
    cases r with
    | inl y =>
      obtain ⟨g₁', ha, hb, -, hR', hC'⟩ := Colours.fin hR hC hs
      refine ⟨_, Colours.Adv.fin hs ha hb, hR', hC', fun e' he' r p => ?_⟩
      obtain rfl := proof_mem_getLast?_concat he'
      show (e.2.2.1.pool.erase t).val t ≠ _
      rw [FMap.val_erase_self]
      exact nofun
    | inr x' =>
      have he : e ∈ L₀ ++ [e] := List.mem_append_right _ (List.mem_singleton_self _)
      obtain ⟨hthr, -⟩ := (hR.rounds e he).ret hR.known hs
      obtain ⟨x₁, hsil, hx₁, -⟩ := Tree.dagger_ne_bot (c := c) (x := x') fun h => by
        rw [h] at hthr
        exact hnb p' hthr
      exact Colours.proof_ready_silent hW hM hE hI hsem hc hFπ hSp hk hsil hx₁ L₀ e p' hR hC hs
  · refine ⟨_, Colours.Adv.refl _, hR, hC, fun e' he' r p h => hret ⟨r, p, ?_⟩⟩
    obtain rfl := proof_mem_getLast?_concat he'
    exact h

/-- **A step of a thread of the pool of the loop.**  First the rounds begin (`Colours.Adv`, at the state
before the step), until the thread that steps is not at `ret` in the last reading; then each reading takes
one transition, as in `Colours.step`. -/
theorem Colours.proof_step_adv {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (hR : Rounds M sem E c F Mid Sp t o D₀ (D, σ, q) L) (hC : Colours t (D, σ, q) L)
    (hF : FitsAt sem σ (E.part q) z) (hst : Step M sem σ (E.part q) s B N σ')
    (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ L₁ L' : List (Rd 𝔸 S W Fml Y A E.Q),
      Colours.Adv M sem E c t (D, σ, q) L L₁ ∧
      Rounds M sem E c F Mid Sp t o D₀ (D, σ, q) L₁ ∧ Colours t (D, σ, q) L₁ ∧
      Rounds M sem E c F Mid Sp t o D₀ (D ∪ N ∪ supp z.1, σ', q) L' ∧
      Colours t (D ∪ N ∪ supp z.1, σ', q) L' ∧
      List.Forall₂ (fun e e' : Rd 𝔸 S W Fml Y A E.Q => e'.1 = e.1 ∧
        (s ∈ e.2.2.1.pool.dom → ∃ σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A),
          e'.2 = (D ∪ N ∪ supp z.1, σ₁', e.2.2.2) ∧ e.2.1 = D ∧
          FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ Step M sem e.2.2.1 e.2.2.2.2.1 s B N σ₁') ∧
        (s ∉ e.2.2.1.pool.dom → ∃ (σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A))
            (x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (l : MvLbl 𝔸 W Fml (Y ⊕ A))
            (l₀ : MvLbl 𝔸 W Fml Y),
          e'.2 = (D ∪ N ∪ supp z.1, σ₁', x') ∧ e.2.1 = D ∧ σ₁'.pool = e.2.2.1.pool ∧
          FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ LRel NoRes l l₀ ∧
          BsThr M sem E e.2.2.2 B N l₀ x' ∧ Move sem e.2.2.1 e.2.2.2.2.1 l σ₁' x'.2.1)) L₁ L' := by
  by_cases hs : s = t
  · subst hs
    obtain ⟨L₁, hA, hR₁, hC₁, hl⟩ :=
      Colours.proof_ready hW hM hE hI hsem hc hFπ hSp hk hR hC fun p h => hst.ne_bot h rfl
    obtain ⟨L', hR', hC', h2⟩ := Colours.step hW hR₁ hC₁ hF hst hd hl
    exact ⟨L₁, L', hA, hR₁, hC₁, hR', hC', h2⟩
  · obtain ⟨L', hR', hC', h2⟩ := Colours.step hW hR hC hF hst hd fun e he r p h =>
      hs ((hR.rounds e (List.mem_of_getLast? he)).valid.ret_id h)
    exact ⟨L, L', Colours.Adv.refl _, hR, hC, hR', hC', h2⟩

end Adv

end SC.Pool

end SSA
