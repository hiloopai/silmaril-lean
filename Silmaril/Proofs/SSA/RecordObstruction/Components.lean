module

public import Silmaril.Proofs.SSA.RecordObstruction.Cut

/-! Color each component meeting the exclusive left domain left.
All remaining components may use the right premise. -/

@[expose] public noncomputable section
namespace SSA.RecordObstruction.Proofs
open Nom Ref SepAlg Relation
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} (P Q : Assn I Γ)

private theorem map_path (π : FinPerm 𝔸) (γ : I.env Γ) {p q : W}
    (h : ReflTransGen (Edge (P.sat γ)) p q) :
    ReflTransGen (Edge (P.sat (π • γ))) (π • p) (π • q) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨a, b, _, _, _, j, k⟩ := e
    exact ih.tail ⟨P.smul_mem π _ _ a, P.smul_mem π _ _ b,
      _, _, _, NomSepAlg.join_smul π j, NomSepAlg.join_smul π k⟩

def reached : Assn I Γ where
  sat γ := {q | ∃ p ∈ P.sat γ \ Q.sat γ, ReflTransGen (Edge ((P.or Q).sat γ)) p q}
  smul_mem := by
    rintro π γ _ ⟨p, ⟨a, b⟩, h⟩
    exact ⟨π • p, ⟨P.smul_mem π _ _ a, fun e => b ((Q.mem_smul_iff ..).mp e)⟩,
      map_path (P.or Q) π γ h⟩

abbrev red := P.and (reached P Q)

def blue : Assn I Γ where
  sat γ := Q.sat γ \ (reached P Q).sat γ
  smul_mem := fun π _ _ h =>
    ⟨Q.smul_mem π _ _ h.1, fun e => h.2 (((reached P Q).mem_smul_iff ..).mp e)⟩

theorem cover (h : ∀ γ, ¬ Crosses (P.sat γ) (Q.sat γ)) :
    (P.or Q).Entails ((red P Q).or (blue P Q)) := by
  intro γ q hw
  by_cases hc : q ∈ (reached P Q).sat γ
  · left
    refine ⟨?_, hc⟩
    by_contra hn
    obtain ⟨p, hp, path⟩ := hc
    exact h γ ⟨p, hp, q, ⟨hw.resolve_left hn, hn⟩, path⟩
  · right
    refine ⟨?_, hc⟩
    by_contra hn
    exact hc ⟨q, ⟨hw.resolve_right hn, hn⟩, .refl⟩

private theorem incompatible (γ : I.env Γ) {p q f g w : W}
    (j : Join f p w) (k : Join g q w)
    (hp : p ∈ (red P Q).sat γ) (hq : q ∈ (blue P Q).sat γ) : False := by
  obtain ⟨_, a, path⟩ := hp.2
  exact hq.2 ⟨_, a, path.tail ⟨.inl hp.1, .inr hq.1, _, _, _, j, k⟩⟩

theorem functional (γ : I.env Γ) : ((tags (red P Q) (blue P Q)).fam γ).Functional := by
  rintro _ _ _ _ _ _ _ j k (h | h) (e | e)
  · exact h.2.trans e.2.symm
  · exact (incompatible P Q γ j k h.1 e.1).elim
  · exact (incompatible P Q γ k j e.1 h.1).elim
  · exact h.2.trans e.2.symm

theorem split_iff :
    (∀ γ, ¬ Crosses (P.sat γ) (Q.sat γ)) ↔
    ∃ R T : Assn I Γ, R.Entails P ∧ T.Entails Q ∧ (P.or Q).Entails (R.or T) ∧
      ∀ γ, Disjoint ((R.star .top).sat γ) ((T.star .top).sat γ) := by
  constructor
  · intro h
    refine ⟨red P Q, blue P Q, fun _ _ a => a.1, fun _ _ a => a.1, cover P Q h, ?_⟩
    intro γ
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, _, hp, _, j⟩ ⟨_, _, hq, _, k⟩
    exact incompatible P Q γ (join_comm j) (join_comm k) hp hq
  · rintro ⟨R, T, l, r, c, h⟩ γ ⟨p, hp, q, hq, path⟩
    have reaches {x : W} (a : ReflTransGen (Edge (P.sat γ ∪ Q.sat γ)) p x) : x ∈ R.sat γ := by
      induction a with
      | refl => exact (c γ (.inl hp.1)).resolve_right (fun b => hp.2 (r γ b))
      | tail _ e ih =>
        obtain ⟨_, hw, w, _, _, j, k⟩ := e
        refine (c γ hw).resolve_right fun b => ?_
        have gain : w ∈ (R.star .top).sat γ := ⟨_, _, ih, trivial, join_comm j⟩
        exact Set.disjoint_left.mp (h γ) gain ⟨_, _, b, trivial, join_comm k⟩
    exact hq.2 (l γ (reaches path))

omit [Infinite 𝔸] in
/-- The cell value is constant along edges when the cell is present throughout. -/
theorem different_contents {X Y : Set (Heap 𝔸)} {a : 𝔸} {v w : Val 𝔸}
    (hx : ∀ p ∈ X, p.val a = some v) (hy : ∀ p ∈ Y, p.val a = some w)
    (ne : v ≠ w) : ¬ Crosses X Y := by
  rintro ⟨p, hp, q, hq, path⟩
  have stays {x} (h : ReflTransGen (Edge (X ∪ Y)) p x) : x ∈ X := by
    induction h with
    | refl => exact hp.1
    | tail _ e ih =>
      obtain ⟨_, hw, _, _, _, j, k⟩ := e
      refine hw.resolve_right fun b => ?_
      have left := Heap.join_val (join_comm j) (hx _ ih)
      have right := Heap.join_val (join_comm k) (hy _ b)
      exact ne (Option.some.inj (left.symm.trans right))
  exact hq.2 (stays path)

end SSA.RecordObstruction.Proofs
