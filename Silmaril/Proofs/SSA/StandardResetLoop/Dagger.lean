module

public import Silmaril.Proofs.SSA.StandardResetLoop.Select

/-! Finite scans of iteration, including arbitrarily many silent back edges. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {X Y : Type} {c : X → I.T (Y ⊕ X)} {w : W} {z i : Bool}

/-- The obligations on a residual round for induction over a finite scan.
A silent back edge contributes no node. -/
theorem inspect_loop {P : Bool → I.T Y → W → Prop} {H : Bool → I.T (Y ⊕ X) → W → Prop}
    (hit : ∀ j t v, P j (t.bind (Sum.elim Tree.ret (Tree.dagger c))) v → H j t v)
    (node : ∀ j a k v, ¬ ban z a → Move a v (fun y u => H (flag z a j) (k y) u) →
      H j (.node a k) v)
    (back : ∀ j x v, H j (c x) v → H j (.ret (.inr x)) v)
    {x : X} (h : Scan z P i (Tree.dagger c x) w) : H i (c x) w := by
  let f := Sum.elim Tree.ret (Tree.dagger c)
  have lift {d v j} (k : Scan z P j d v) : ∀ t, t.bind f = d → H j t v := by
    induction k with
    | now p => exact fun t e => hit _ _ _ (e.symm ▸ p)
    | @node i a k v _ ok s _ ih =>
      have direct (t : I.T (Y ⊕ X)) (eq : t.bind f = .node a k)
          (nt : ∀ x, t ≠ .ret (.inr x)) : H i t v := by
        rcases Tree.cases t with rfl|⟨y|x,rfl⟩|⟨b,l,rfl⟩
        · rw [Tree.bot_bind] at eq
          exact (Tree.bot_ne_node _ _ eq).elim
        · rw [Tree.ret_bind] at eq
          exact (Tree.ret_ne_node _ _ _ eq).elim
        · exact (nt x rfl).elim
        rw [Tree.bind_node] at eq
        obtain rfl := Tree.node_act_inj eq
        obtain rfl := Tree.node_inj eq
        exact node i _ _ v ok (move_mono s fun y u h => ih y u h (l y) rfl)
      intro t eq
      by_cases nt : ∃ x, t = .ret (.inr x)
      swap
      · exact direct t eq (not_exists.mp nt)
      obtain ⟨x,rfl⟩ := nt
      rw [Tree.ret_bind] at eq
      change Tree.dagger c x = Tree.node a k at eq
      obtain ⟨x',silent,nx,e⟩ := Tree.dagger_ne_bot (fun h => Tree.bot_ne_node _ _ (h.symm.trans eq))
      have localHit := direct (c x') ((Tree.dagger_fix c x').symm.trans (e.symm.trans eq)) nx
      have close {x y} (l : Tree.Silent c x y) : H i (c y) v → H i (c x) v := by
        induction l with
        | refl => exact id
        | step e _ ih => rw [e]; exact fun p => back _ _ _ (ih p)
      exact back i x v (close silent localHit)
  exact lift h (c x) (Tree.dagger_fix c x).symm

abbrev Post (X : Type) := Bool → X → W → Prop

def arms (P : Post Y) (Q : Post X) : Post (Y ⊕ X) :=
  fun i b v => Sum.elim (fun y => P i y v) (fun x => Q i x v) b

def returns (z : Bool) (c : X → I.T (Y ⊕ X)) (P : Post Y) : ℕ → Post X
  | 0 => fun _ _ _ => False
  | n+1 => fun i x v => May z (c x) v i (arms P (returns z c P n))

variable [Nominal ℕ X] [Nominal ℕ Y] {D : Finset ℕ} {P : Post Y} {Q : Post X}

theorem stable_arms (p : Stable D P) (q : Stable D Q) : Stable D (arms P Q) := by
  rintro π h i (y|x) v t
  · exact p π h i y v t
  · exact q π h i x v t

theorem stable_returns (s : FunSupports (↑D : Set ℕ) c) (p : Stable D P) (n) :
    Stable D (returns z c P n) := by
  induction n with
  | zero => exact fun _ _ _ _ _ h => h
  | succ n ih =>
    have h := stable_may (z := z) s (stable_arms p ih)
    rwa [Finset.union_self] at h

theorem may_loop (s : FunSupports (↑D : Set ℕ) c) (p : Stable D P) {x} :
    May z (Tree.dagger c x) w i P ↔ ∃ n, returns z c P n i x w := by
  constructor
  · intro h
    let K := arms P (fun i x w => ∃ n, returns z c P n i x w)
    have pack {x w i} (m : May z (c x) w i K) : ∃ n, returns z c P n i x w := by
      obtain ⟨_,y|x',v,j,_,_,q,k⟩ := select m (s.apply x) D
      · exact ⟨1,k _ (stable_arms p (stable_returns s p 0)) q⟩
      obtain ⟨n,q⟩ := q
      exact ⟨n+1,k _ (stable_arms p (stable_returns s p n)) q⟩
    apply pack
    refine inspect_loop (H := fun i t w => May z t w i K) ?_
      (fun _ _ _ _ ok m => may_node.mpr ⟨ok,m⟩) (fun _ _ _ m => may_ret.mpr (pack m)) h
    rintro j t v ⟨y,e,h⟩
    -- A silent chain may also lead directly to a final return.
    have direct (t : I.T (Y ⊕ X)) (e : t.bind (Sum.elim Tree.ret (Tree.dagger c)) = Tree.ret y)
        (nt : ∀ x, t ≠ .ret (.inr x)) : May z t v j K := by
      rcases Tree.cases t with rfl|⟨b|x,rfl⟩|⟨a,k,rfl⟩
      · rw [Tree.bot_bind] at e
        exact (Tree.bot_ne_ret _ e).elim
      · rw [Tree.ret_bind] at e
        obtain rfl := Tree.ret_inj e
        exact may_ret.mpr h
      · exact (nt x rfl).elim
      rw [Tree.bind_node] at e
      exact (Tree.ret_ne_node _ _ _ e.symm).elim
    by_cases b : ∃ x, t = Tree.ret (.inr x)
    swap
    · exact direct t e (not_exists.mp b)
    obtain ⟨x,rfl⟩ := b
    rw [Tree.ret_bind] at e
    change Tree.dagger c x = .ret y at e
    obtain ⟨x',l,nx,r⟩ := Tree.dagger_ne_bot (fun h => Tree.bot_ne_ret _ (h.symm.trans e))
    have close {x y} (l : Tree.Silent c x y) : May z (c y) v j K → May z (c x) v j K := by
      induction l with
      | refl => exact id
      | step e _ ih => rw [e]; exact fun m => may_ret.mpr (pack (ih m))
    exact may_ret.mpr (pack (close l (direct _ ((Tree.dagger_fix ..).symm.trans (r.symm.trans e)) nx)))
  · rintro ⟨n,h⟩
    induction n generalizing i x w with
    | zero => exact h.elim
    | succ n ih =>
      rw [Tree.dagger_fix,may_bind]
      refine may_mono h ?_
      rintro j (y|x) v p
      · exact may_ret.mpr p
      · exact ih p

end SSA.StandardResetLoop.Proofs
