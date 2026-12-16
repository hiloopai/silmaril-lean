module

public import Silmaril.SSA.PowersetC1.Defs
public import Silmaril.SSA.PowersetC1.Contracts

/-! Postcondition insertion with two different ghosts in Krishnaswami's
guarded presentation. The two frames test vacancy of one location. -/

public section

namespace Silmaril.SSA.PowersetC1.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset HeapTheory PowersetComparison.Guarded
open AssertionIdeas AssertionIdeas.Abstract
open CategoryTheory MonoidalCategory CartesianMonoidalCategory

theorem concrete_models {H : Type} [SepAlg H] {S : Sig} (C : Spec H S) (ok : C.Valid) :
    Abstract.Models (concrete H S) (contracts C).theory := by
  apply models_posts
  intro Δ A B i u p q inst
  cases inst with
  | framed f u e F =>
    intro d w hw
    exact wp_subset_raw _ _ (triple_frame (ok f (u d) (e d)) (F d) hw)

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {G : Tests.{u,v,w} V} {O : V → V → Type w}
  {K : Abstract.Contracts G O} {Δ A B E : V}

theorem bind_inter {i : O A B} {a : Δ ⟶ A} {p : G.Pred Δ} {q r : G.Pred (Δ ⊗ B)}
    (h : K.admits i a p q) (j : K.admits i a p r) {s t : Code G O (Δ ⊗ B) E}
    (e : Der K.theory (.gate (q ⊓ r) s) (.gate (q ⊓ r) t)) :
    Der K.theory (.gate p (.bind (.reidx a (.call i)) s))
      (.gate p (.bind (.reidx a (.call i)) t)) := by
  let f : Code G O Δ B := .reidx a (.call i)
  have insert (k : Code G O (Δ ⊗ B) E) :
      Der K.theory (.gate p (.bind f k)) (.gate p (.bind f (.gate (q ⊓ r) k))) :=
    .trans (.given (.step j k)) (.trans (.given (.step h (.gate r k)))
      (.gate p (.bind (.refl f) (.meet q r k))))
  exact .trans (insert s) (.trans (.gate p (.bind (.refl f) e)) (.symm (insert t)))

private theorem pure_same {T : Theory G O} (s t : Δ ⟶ E) :
    Der T (.gate (G.same s t) (.pure s)) (.gate (G.same s t) (.pure t)) := by
  have h : Der T _ _ := Der.subst s t (.pure (𝟙 E))
  have k := Der.trans (.symm (.gate (G.same s t) (.reidx_pure s (𝟙 E))))
    (Der.trans h (.gate (G.same s t) (.reidx_pure t (𝟙 E))))
  simpa only [Category.comp_id] using k

variable (D : Data) [DecidableEq D.Loc] (c : Call D)

private abbrev X := Unit × Input D
private abbrev arg : X D ⟶ Input D := ↾Prod.snd
private abbrev keep : X D × Bit ⟶ Bit := ↾Prod.snd
private abbrev left : X D × Bit ⟶ Bit := ↾fun _ => Sum.inl ()
private abbrev action : Ops D.State (sig D) (Input D) Bit := (none, c)
private noncomputable abbrev theory := (contracts (spec D c)).theory
private abbrev body (v : X D × Bit ⟶ Bit) :
    Code (State.tests D.State) (Ops D.State (sig D)) (X D) Bit :=
  .bind (.reidx (arg D) (.call (action D c))) (.pure v)

private def frame (b : Bool) (x : X D) : Set D.State :=
  {h | h.get x.2.1 = none ↔ b = true}

private def pre (b : Bool) : Set (X D × D.State) := {z | z.2 ∈ frame D b z.1}

private def post (b : Bool) (e : Bit) : Set ((X D × Bit) × D.State) :=
  {z | z.2 ∈ star ((probe D z.1.1.2).post e z.1.2) (frame D b z.1.1)}

private theorem admits (b : Bool) (e : Bit) :
    (contracts (spec D c)).admits (action D c) (arg D) (pre D b) (post D b e) := by
  have h := Instance.framed (C := spec D c) none (arg D) (fun _ => e) (frame D b)
  change Instance (spec D c) _ _ {z | z.2 ∈ star {emp} (frame D b z.1)} _ at h
  simp only [star_comm {emp}, star_emp] at h
  exact h

private theorem intersect (b : Bool) :
    post D b (.inl ()) ∩ post D b (.inr ()) ⊆ (State.tests D.State).same (keep D) (left D) := by
  rintro ⟨⟨x, _ | _⟩, w⟩ ⟨h, k⟩
  · rfl
  · change w ∈ star {emp} (frame D b x) at h
    rw [star_comm, star_emp] at h
    obtain ⟨_, g, rfl, hg, j⟩ := k
    obtain ⟨absent, eq⟩ := Heap.union_cell.mp j
    have bad : w.get x.2.1 = none := h.mpr (hg.mp absent)
    change w = g.put x.2.1 (some x.2.2) at eq
    rw [eq, Heap.get_put] at bad
    cases bad

private theorem split_frame (b : Bool) :
    Der (theory D c) (.gate (pre D b) (body D c (keep D)))
      (.gate (pre D b) (body D c (left D))) := by
  exact bind_inter (admits D c b (.inl ())) (admits D c b (.inr ()))
    (weaken (intersect D b) (pure_same (keep D) (left D)))

omit [DecidableEq D.Loc] in
private theorem cover : pre D true ∪ pre D false = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  by_cases h : z.2.get z.1.2.1 = none
  · exact Or.inl ⟨fun _ => rfl, fun _ => h⟩
  · exact Or.inr ⟨fun k => (h k).elim, fun k => Bool.noConfusion k⟩

private theorem bodies : Der (theory D c) (body D c (keep D)) (body D c (left D)) := by
  have h := Der.union _ _ _ _ (split_frame D c true) (split_frame D c false)
  let p := pre D true ∪ pre D false
  change Der (theory D c) (.gate p _) (.gate p _) at h
  unfold p at h
  rw [cover] at h
  exact .trans (.symm (.top _)) (.trans h (.top _))

private theorem head :
    Der (theory D c)
      (.bind (.pure (arg D)) (.reidx (snd (X D) (Input D)) (.call (action D c))))
      (.reidx (arg D) (.call (action D c))) := by
  exact .trans (.pure_bind _ _) (.symm (.reidx_comp (lift (𝟙 (X D)) (arg D)) (snd _ _) _))

private theorem jump :
    Der (theory D c)
      (.bind (.pure (toUnit (X D × Bit)))
        (.pure (snd (X D × Bit) Unit ≫ Distributive.inl Unit Unit)))
      (.pure (left D)) := by
  exact .trans (.pure_bind _ _) (.reidx_pure _ _)

theorem guarded_der :
    Der (contracts (spec D c)).theory
      ((symbols (spec D c)).label (forward D)) ((symbols (spec D c)).label (constant D)) := by
  have f := Der.bind (head D c) (.refl (.pure (keep D)))
  have g := Der.bind (head D c) (jump D c)
  simp only [Symbols.label, forward, constant, LTm.D, Tm.subst₁, Tm.subst, Subst.cons,
    Tm.up, Symbols.direct, Symbols.proj]
  exact f.trans ((bodies D c).trans g.symm)

end Silmaril.SSA.PowersetC1.Proofs
