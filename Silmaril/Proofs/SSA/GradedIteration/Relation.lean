module

public import Silmaril.SSA.GradedIteration.Outcomes

public section

namespace Silmaril.Proofs.SSA.GradedIteration.Relation

open _root_.SSA.GradedIteration.Outcomes SSA.TypeModel

universe u
variable {X A B : Type u} {q r : Flags}

theorem mono {f : X → Set A} (h : q ≤ r) (hf : bounded q f) : bounded r f :=
  fun x => ⟨fun e => (hf x).1 (bot_unique (h.1.trans_eq e)),
    fun e => (hf x).2 (bot_unique (h.2.trans_eq e))⟩

theorem bind {f : X → Set A} {g : X × A → Set B} (hf : bounded q f) (hg : bounded q g) :
    bounded q (Rel.bind f g) := by
  intro x
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (hf x).1 h
    obtain ⟨b, hb⟩ := (hg (x, a)).1 h
    exact ⟨b, a, ha, hb⟩
  · rintro h b ⟨a, ha, hb⟩ b' ⟨a', ha', hb'⟩
    obtain rfl := (hf x).2 h ha ha'
    exact (hg (x, a)).2 h hb hb'

variable {f : X × A → Set (B ⊕ A)}

theorem run_unique (single : ∀ p, (f p).Subsingleton) {x : X} {a : A} {b b' : B}
    (h : Rel.Run f x a b) (h' : Rel.Run f x a b') : b = b' := by
  induction h generalizing b' with
  | done he =>
    cases h' with
    | done he' => exact Sum.inl.inj (single _ he he')
    | step hc _ => cases single _ he hc
  | step hc _ ih =>
    cases h' with
    | done he => cases single _ hc he
    | step hc' rest =>
      cases Sum.inr.inj (single _ hc hc')
      exact ih rest

theorem iter (hq : loop q = q) (hf : bounded q f) : bounded q (Rel.iter f) := by
  have he : q.1 = true := by
    have h := congrArg Prod.fst hq
    exact (top_unique (le_sup_right.trans_eq h))
  rintro ⟨x, a⟩
  exact ⟨fun h => Bool.noConfusion (he.symm.trans h),
    fun h _ hb _ hb' => run_unique (fun p => (hf p).2 h) hb hb'⟩

theorem iter_of_wellFounded (R : A → A → Prop) (wf : WellFounded R)
    (dec : ∀ x a a', Sum.inr a' ∈ f (x, a) → R a' a)
    (hf : bounded q f) : bounded q (Rel.iter f) := by
  rintro ⟨x, a⟩
  constructor
  · intro h
    induction a using wf.induction with
    | h a ih =>
      obtain ⟨b | a', he⟩ := (hf (x, a)).1 h
      · exact ⟨b, Rel.Run.done he⟩
      · obtain ⟨b, hb⟩ := ih a' (dec x a a' he)
        exact ⟨b, Rel.Run.step he hb⟩
  · exact fun h _ hb _ hb' => run_unique (fun p => (hf p).2 h) hb hb'

/-- No uniform bound may disallow divergence, or lose the input permission
for multiple exits. Both obstructions are already finite-state. -/
theorem necessary (h : ∀ (X A B : Type u) (f : X × A → Set (B ⊕ A)),
    bounded q f → bounded r (Rel.iter f)) : loop q ≤ r := by
  let U := PUnit.{u+1}
  let spin : U × U → Set (PEmpty.{u+1} ⊕ U) := Rel.pure fun p => Sum.inr p.2
  have hs : bounded q spin := fun p => ⟨fun _ => ⟨_, rfl⟩, fun _ => Set.subsingleton_singleton⟩
  have he : r.1 = true := by
    cases e : r.1
    · obtain ⟨b, _⟩ := (h U U PEmpty spin hs (⟨⟩, ⟨⟩)).1 e
      exact b.elim
    · rfl
  have hm : q.2 ≤ r.2 := by
    cases e : q.2
    · exact bot_le
    · cases k : r.2
      · let T := U ⊕ U
        let l : T := .inl ⟨⟩
        let v : T := .inr ⟨⟩
        have hc : bounded q (choose T) := fun _ =>
          ⟨fun _ => ⟨_, l, rfl⟩, fun hk => Bool.noConfusion (e.symm.trans hk)⟩
        have uniq := (h U U T (choose T) hc (⟨⟩, ⟨⟩)).2 k
        have eq : l = v := uniq (.done ⟨l, rfl⟩) (.done ⟨v, rfl⟩)
        unfold l v at eq
        cases eq
      · exact le_rfl
  exact sup_le ⟨he.symm ▸ le_top, hm⟩ ⟨he.symm.le, bot_le⟩

end Silmaril.Proofs.SSA.GradedIteration.Relation
