module

public import Silmaril.Proofs.SSA.StandardResetLoop.Square

/-! A deterministic total prefix acts by evaluation up to permutations fixing D. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

open Machine
variable {X Y Z : Type} [Nominal ℕ X] [Nominal ℕ Y] [Nominal ℕ Z]
  {c : X → I.T (Y ⊕ X)} {d : Z → I.T (Y ⊕ Z)} {m : X → I.T Z}
  {J : Set (X × W)} {K : Set (Y × W)} {D : Finset ℕ}
  {x : X} {w : W} {i : Bool}

def Link (D : Finset ℕ) (m : X → I.T Z) (x : X) (w : W) (z : Z) (v : W) :=
  ∀ i P, Stable D P → (pull m P i x w ↔ P i z v)

theorem stable_iff {P : Post X} (p : Stable D P) {π} (e : Fixes π D) (i x w) :
    P i (π • x) (π • w) ↔ P i x w := by
  refine ⟨fun h => ?_,p π e i x w⟩
  simpa only [inv_smul_smul] using p π⁻¹ (fun n h => FinPerm.inv_apply_of_fixes (e n h)) _ _ _ h

theorem Link.perm {z v} (l : Link D m x w z v) (s : FunSupports (↑D : Set ℕ) m) {π} (e : Fixes π D) :
    Link D m (π • x) (π • w) (π • z) (π • v) :=
  fun i P p => (stable_iff (stable_pull s p) e i x w).trans ((l i P p).trans (stable_iff p e i z v).symm)

theorem linked (s : FunSupports (↑D : Set ℕ) m) (p : Quiet (m x) w)
    (one : I.M.OneOut (m x) w) (total : ¬ I.M.Diverges (m x) w) : ∃ z v, Link D m x w z v := by
  obtain ⟨_,⟨_,_,_,k,e⟩,_,unique⟩ := one.2.resolve_left fun h => total h.1
  obtain ⟨B,z,v,h,b,f⟩ := k.exists_rep_disjoint hE D
  refine ⟨z,v,fun i P t => (p.2 i _ _ t).trans ⟨?_,raw_of_exit h f t⟩⟩
  intro g
  obtain ⟨_,y,u,_,r,d,⟨rfl,a⟩,_⟩ := select (raw_bit g) (s.apply x) D
  obtain ⟨π,q,l,_⟩ := Res.exists_perm_of_mk_eq ((unique _ ⟨_,_,_,r,rfl⟩).trans (e.trans b)) D d f
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
  exact t π l _ _ _ a

namespace Square

variable (H : Square D c d m K J)
  (map : ∀ x w, Visible J x w → ∃ z v, Link D m x w z v)

def source (J : Set (X × W)) (m : X → I.T Z) (R : Z → W → Prop) (x : X) (w : W) :=
  Visible J x w ∧ pull m (fun _ => R) false x w

include H in
theorem stable_source {R} (r : Stable D (fun _ => R)) : Stable D (fun _ => source J m R) :=
  fun π e j x w h => ⟨stable_visible H.js π e j x w h.1,stable_pull H.ms r π e false x w h.2⟩

include H map in
theorem pulse_eq {R} (r : Stable D (fun _ => R)) (n) {z v} (l : Link D m x w z v) (h : Visible J x w) :
    pulse c (source J m R) n i x w ↔ pulse d R n i z v := by
  induction n generalizing x w z v i with
  | zero => rfl
  | succ n ih =>
    have left := (H.active h).trans (l false _ (stable_live H.ds))
    let Q := fun i z v => (i = true ∧ R z v) ∨ pulse d R n i z v
    have q : Stable D Q := fun π e j z v h =>
      h.imp (fun k => ⟨k.1,r π e j z v k.2⟩) (stable_pulse H.ds r n π e j z v)
    have f : Stable D (fun _ (_ : Y) _ => False) := fun _ _ _ _ _ h => h
    have t := stable_pull H.ds (stable_arms f q)
    refine or_congr left (Iff.trans ?_ ((H.step f q h).trans (l i _ t)))
    obtain ⟨a,g,p,j⟩ := h
    have b := H.stable_source r
    refine retest_iff (H.typed x) (H.cs.apply x) H.qs p j
      (stable_resume b (stable_pulse H.cs b n)) (stable_arms f (stable_pull H.ms q)) ?_
    rintro k (y|x') u w' a b
    · rfl
    have hv : Visible J x' w' := ⟨u,g,a,b⟩
    obtain ⟨z',v',l'⟩ := map x' w' hv
    have eq : source J m R x' w' ↔ R z' v' := (and_iff_right hv).trans (l' false _ r)
    exact (or_congr (and_congr_right fun _ => eq) (ih l' hv)).trans (l' k Q q).symm

include H in
theorem pulse_mono {R S} (s : Stable D (fun _ => S)) (f : ∀ x w, Visible J x w → R x w → S x w)
    (n) (h : Visible J x w) (p : pulse c R n i x w) : pulse c S n i x w := by
  induction n generalizing x w i with
  | zero => exact p
  | succ n ih =>
    rcases p with p|p
    · exact .inl p
    obtain ⟨a,g,b,j⟩ := h
    refine .inr (retest (H.typed x) (H.cs.apply x) H.qs b j p (stable_resume s (stable_pulse H.cs s n)) ?_)
    rintro i (y|x') u v h e k
    · exact k
    have hv : Visible J x' v := ⟨u,g,h,e⟩
    exact k.imp (fun k => ⟨k.1,f _ _ hv k.2⟩) (ih hv)

include H map in
theorem live_eq {z v} (l : Link D m x w z v) (h : Visible J x w) : Live c x w ↔ Live d z v := by
  constructor
  · intro k
    let R := fun z v => ∃ x w, Visible J x w ∧ Live c x w ∧ Link D m x w z v
    have r : Stable D (fun _ => R) := by
      rintro π e j z v ⟨x,w,a,b,k⟩
      exact ⟨π • x,π • w,stable_visible H.js π e j x w a,
        stable_live (FunSupports.dagger H.cs) π e j x w b,k.perm H.ms e⟩
    have cover (x w) (a : Visible J x w) (b : Live c x w) : source J m R x w := by
      obtain ⟨z,v,k⟩ := map x w a
      exact ⟨a,(k false _ r).mpr ⟨x,w,a,b,k⟩⟩
    refine live_intro (R := R) ⟨x,w,h,k,l⟩ ?_
    rintro z v ⟨x,w,a,b,k⟩
    obtain ⟨n,p⟩ := live_elim H.cs b
    exact ⟨n,(H.pulse_eq map r n k a).mp (H.pulse_mono (H.stable_source r) cover n a p)⟩
  · intro k
    have r := stable_live (FunSupports.dagger H.ds)
    refine live_intro (R := source J m (Live d)) ⟨h,(l false _ r).mpr k⟩ ?_
    rintro x w ⟨h,p⟩
    obtain ⟨z,v,l⟩ := map x w h
    obtain ⟨n,q⟩ := live_elim H.ds ((l false _ r).mp p)
    exact ⟨n,(H.pulse_eq map r n l h).mpr q⟩

include H map in
theorem infinite (h : Visible J x w) :
    Productive (Tree.dagger c x) w ↔ Productive ((m x).bind (Tree.dagger d)) w := by
  obtain ⟨z,v,l⟩ := map x w h
  rw [productive_bind,or_iff_right (H.no _ _ h)]
  exact (H.live_eq map l h).trans (l false _ (stable_live (FunSupports.dagger H.ds))).symm

end Square
end SSA.StandardResetLoop.Proofs
