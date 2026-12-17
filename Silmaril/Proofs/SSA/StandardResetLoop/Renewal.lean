module

public import Silmaril.Proofs.SSA.StandardResetLoop.Dagger
public import Silmaril.Proofs.SSA.StandardResetLoop.Productive

/-! Sustained progress across round boundaries. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {X Y : Type} {c : X → I.T (Y ⊕ X)} {x : X} {w : W} {i : Bool}

abbrev Live (c : X → I.T (Y ⊕ X)) (x : X) (w : W) := Productive (Tree.dagger c x) w

def resume (R : X → W → Prop) (P : Post X) : Post (Y ⊕ X) :=
  arms (fun _ _ _ => False) (fun j x v => (j = true ∧ R x v) ∨ P j x v)

/-- Up to n rounds, either productive within a round or reaching R
on a recursive return with at least one new mark. -/
def pulse (c : X → I.T (Y ⊕ X)) (R : X → W → Prop) : ℕ → Post X
  | 0 => fun _ _ _ => False
  | n+1 => fun i x v => Productive (c x) v ∨ May true (c x) v i (resume R (pulse c R n))

theorem live_intro {R : X → W → Prop} (r : R x w)
    (h : ∀ x w, R x w → ∃ n, pulse c R n false x w) : Live c x w := by
  let H := fun (t : I.T Y) v => Productive t v ∨ ∃ x, R x v ∧ t = Tree.dagger c x
  have go {i x w} (n) (l : pulse c R n i x w) :
      Scan true (fun j t v => j = true ∧ H t v) i (Tree.dagger c x) w := by
    induction n generalizing x w i with
    | zero => exact l.elim
    | succ n ih =>
      rw [Tree.dagger_fix]
      rcases l with l|l
      · exact scan_cut (renew_from (productive_left l) i) fun _ _ _ ⟨b,p⟩ => .now ⟨b,.inl p⟩
      refine may_then (may_mono l ?_)
      rintro _ (y|x) v k
      · exact k.elim
      rcases k with ⟨b,r⟩|p
      · exact .now ⟨b,.inr ⟨x,r,rfl⟩⟩
      · exact ih p
  refine ⟨H,.inr ⟨x,r,rfl⟩,?_⟩
  rintro d v (p|⟨x,k,rfl⟩)
  · exact scan_cut (renew p) fun _ _ _ ⟨b,p⟩ => .now ⟨b,.inl p⟩
  obtain ⟨n,p⟩ := h _ _ k
  exact go n p

variable [Nominal ℕ X] [Nominal ℕ Y] {D : Finset ℕ} {R : X → W → Prop}

theorem stable_resume {P : Post X} (r : Stable D (fun _ => R)) (p : Stable D P) :
    Stable D (resume (Y := Y) R P) :=
  stable_arms (fun _ _ _ _ _ h => h)
    (fun π e j x v h => h.imp (fun k => ⟨k.1,r π e j x v k.2⟩) (p π e j x v))

theorem stable_pulse (s : FunSupports (↑D : Set ℕ) c) (r : Stable D (fun _ => R)) (n) :
    Stable D (pulse c R n) := by
  induction n with
  | zero => exact fun _ _ _ _ _ h => h
  | succ n ih =>
    have k := stable_may (z := true) s (stable_resume r ih)
    rw [Finset.union_self] at k
    exact fun π e j x v h => h.imp (stable_live s π e j x v) (k π e j x v)

theorem live_elim (s : FunSupports (↑D : Set ℕ) c) (h : Live c x w) :
    ∃ n, pulse c (Live c) n false x w := by
  have l := stable_live (FunSupports.dagger s)
  let K := resume (Y := Y) (Live c) (fun i x w => ∃ n, pulse c (Live c) n i x w)
  let H := fun i t w => Productive t w ∨ May true t w i K
  have pack {x v i} (m : H i (c x) v) : ∃ n, pulse c (Live c) n i x v := by
    rcases m with m|m
    · exact ⟨1,.inl m⟩
    obtain ⟨_,y|x',v,j,_,_,q,k⟩ := select m (s.apply x) D
    · exact q.elim
    rcases q with a|⟨n,b⟩
    · exact ⟨1,.inr (k _ (stable_resume l (stable_pulse s l 0)) (.inl a))⟩
    · exact ⟨n+1,.inr (k _ (stable_resume l (stable_pulse s l n)) (.inr b))⟩
  apply pack
  refine inspect_loop (H := H) ?_ ?_ (fun _ _ _ m => .inr (may_ret.mpr (.inr (pack m)))) (renew h)
  · rintro _ t v ⟨rfl,k⟩
    rcases productive_bind.mp k with k|k
    · exact .inl k
    right
    refine scan_cut (scan_bit k true) ?_
    rintro _ _ _ ⟨_,rfl,y|x,e,p⟩
    · exact (not_ret y p).elim
    · exact .now ⟨.inr x,e,.inl ⟨rfl,p⟩⟩
  · intro j a k v ok m
    rcases move_or m with a|b
    · exact .inl (productive_node.mpr ⟨ok,a⟩)
    · exact .inr (may_node.mpr ⟨ok,b⟩)

end SSA.StandardResetLoop.Proofs
