module

public import Silmaril.Calculi.ForspTypedCategory.Defs
public import Silmaril.Calculi.ForspTyped.Thms
import Silmaril.Proofs.Calculi.ForspTypedCategory.Erasure
import Silmaril.Proofs.Calculi.ForspTypedCategory.Lexical

/-! # Agreement between typed arrows and the core on related inputs -/

public section
namespace Silmaril.Calculi.ForspTypedCategory.Proofs

open CategoryTheory ForspTyped Forsp.Reference

variable {A B C : Interface} {body : Value} {st : State} {x : A.Space}

theorem joint_ext (f g : A ⟶ B) (he : f.erase = g.erase) (ha : f.act = g.act) : f = g := by
  have hp := emit_inj f g he
  cases f
  cases g
  cases hp
  cases ha
  rfl

theorem partial_comp (spec : Forsp.PrimSpec String Int64 Prim World)
    (f : A ⟶ B) (g : B ⟶ C) :
    Partial.denote rules spec (f ≫ g).erase =
      Partial.seq (Partial.denote rules spec f.erase) (Partial.denote rules spec g.erase) := by
  rw [body_eq (f ≫ g), body_eq f, body_eq g, comp_words]
  exact Partial.denote_append (balanced f) _

theorem adequacy (f : A ⟶ B) (hb : Relabel f.erase body) (hx : Related A.ctx A.stack x st) :
    ∃ out, Silent st.world out.world ∧ Related B.ctx B.stack (semantics.map f x) out ∧
      ∀ r, Partial.denote rules (Forsp.graph handler) body st r ↔ r = .ok out := by
  obtain ⟨_, _, p, rfl, rfl⟩ := f
  obtain ⟨out, hw, ho, runs⟩ := ForspTyped.adequacy p hb hx
  exact ⟨out, hw, ho, fun r => Partial.executable.trans (runs r)⟩

theorem ground (f : A ⟶ B) (hb : Relabel f.erase body) (hx : Related A.ctx A.stack x st)
    (hg : B.stack.Ground) (y : B.stack.Meaning) :
    (semantics.map f x).2 = y ↔ Observes body st B.stack y := by
  obtain ⟨_, _, p, rfl, rfl⟩ := f
  exact ForspTyped.ground_iff p hb hx hg y

theorem continuation (f g : A ⟶ B) (k : B ⟶ C)
    (h : Agree B (f.act x) (g.act x)) (hx : Related A.ctx A.stack x st)
    (hg : C.stack.Ground) (y : C.stack.Meaning) :
    Observes (f ≫ k).erase st C.stack y ↔ Observes (g ≫ k).erase st C.stack y := by
  rw [← ground (f ≫ k) (.refl _) hx hg y, ← ground (g ≫ k) (.refl _) hx hg y]
  change (k.act (f.act x)).2 = _ ↔ (k.act (g.act x)).2 = _
  rw [(respects_visible k h).2]

theorem visible_iff (f g : A ⟶ B) (hx : Related A.ctx A.stack x st) (hb : VisibleGround B) :
    Agree B (f.act x) (g.act x) ↔ Indistinguishable f g st := by
  refine ⟨fun h _ k hg y => continuation f g k h hx hg y, fun h => ?_⟩
  have test (D : Interface) (k : B ⟶ D) (hd : D.stack.Ground) :
      (k.act (f.act x)).2 = (k.act (g.act x)).2 := by
    have obs := h D k hd (k.act (g.act x)).2
    rw [← ground (f ≫ k) (.refl _) hx hd, ← ground (g ≫ k) (.refl _) hx hd] at obs
    exact obs.mpr rfl
  refine ⟨?_, test B (𝟙 B) hb.1⟩
  intro key a ref
  let D := B.withStack (.cons a B.stack)
  have eq := test D (present (.get ref)) ⟨hb.2 key a ref, hb.1⟩
  exact congrArg Prod.fst eq

end Silmaril.Calculi.ForspTypedCategory.Proofs
