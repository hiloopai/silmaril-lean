module

public import Silmaril.Prelude.Recognizer.Defs
public import Silmaril.Prelude.Bytes.Tagged.Defs
public import Mathlib.Order.CompleteLatticeIntervals

public section
namespace Silmaril.Recognizer

universe u v w t
variable {α : Type u} {β : Type v} {γ : Type w} {ι : Sort t}
variable {D D' : α → Prop} {E F R S : α → β → Prop} {p : α → Option β}

-- Compatibility with the original byte-list recognizers.

theorem ofParse_eq_graph (parse : List UInt8 → Option β) : ofParse parse = graph parse := rfl

theorem functional_iff (rel : List UInt8 → β → Prop) :
    Functional rel ↔ FunctionalOn (fun _ => True) rel :=
  ⟨fun h _ _ _ _ a b => h a b, fun h _ _ _ a b => h trivial a b⟩

theorem functionalOn_graph (D : α → Prop) (p : α → Option β) : FunctionalOn D (graph p) :=
  fun _ _ _ _ hy hz => Option.some.inj (hy.symm.trans hz)

theorem FunctionalOn.mono (h : FunctionalOn D R) (hd : D' ≤ D) (hr : S ≤ R) :
    FunctionalOn D' S :=
  fun x y z dx hy hz => h (hd x dx) (hr x y hy) (hr x z hz)

theorem functionalOn_restrict_iff :
    FunctionalOn D (restrict D' R) ↔ FunctionalOn (fun x => D x ∧ D' x) R :=
  ⟨fun h _ _ _ dx hy hz => h dx.1 ⟨dx.2, hy⟩ ⟨dx.2, hz⟩,
    fun h _ _ _ dx hy hz => h ⟨dx, hy.1⟩ hy.2 hz.2⟩

-- Implementation obligations are opposite inclusions on the stated domain.

theorem soundOn_iff : SoundOn D R p ↔ restrict D (graph p) ≤ R :=
  ⟨fun h _ _ a => h a.1 a.2, fun h x y d a => h x y ⟨d, a⟩⟩

theorem completeOn_iff : CompleteOn D R p ↔ restrict D R ≤ graph p :=
  ⟨fun h _ _ a => h a.1 a.2, fun h x y d a => h x y ⟨d, a⟩⟩

theorem sound_complete_iff :
    SoundOn D R p ∧ CompleteOn D R p ↔ ∀ x, D x → ∀ y, p x = some y ↔ R x y :=
  ⟨fun h _ d _ => ⟨h.1 d, h.2 d⟩,
    fun h => ⟨fun x y d => (h x d y).mp, fun x y d => (h x d y).mpr⟩⟩

theorem none_iff (h : SoundOn D R p ∧ CompleteOn D R p) {x : α} (d : D x) :
    p x = none ↔ ¬ ∃ y, R x y := by
  simp only [← sound_complete_iff.mp h x d]
  cases p x <;> simp

/-- An explicit guard, unlike an implementation obligation on a domain,
forces rejection outside that domain. -/
theorem restrict_graph (A : α → Prop) [DecidablePred A] (p : α → Option β) :
    restrict A (graph p) = graph (fun x => if A x then p x else none) := by
  funext x y
  by_cases h : A x <;> simp [restrict, graph, h]

theorem SoundOn.mono (h : SoundOn D R p) (hd : D' ≤ D) (hr : R ≤ S) : SoundOn D' S p :=
  fun x y d a => hr x y (h (hd x d) a)

theorem CompleteOn.mono (h : CompleteOn D R p) (hd : D' ≤ D) (hr : S ≤ R) :
    CompleteOn D' S p := fun x y d a => h (hd x d) (hr x y a)

theorem CompleteOn.functionalOn (h : CompleteOn D R p) : FunctionalOn D R :=
  fun _ _ _ d a b => functionalOn_graph D p d (h d a) (h d b)

theorem agree_on {q : α → Option β} (hp : SoundOn D R p ∧ CompleteOn D R p)
    (hq : SoundOn D R q ∧ CompleteOn D R q) {x : α} (dx : D x) : p x = q x :=
  Option.ext fun y => ((sound_complete_iff.mp hp) x dx y).trans
    ((sound_complete_iff.mp hq) x dx y).symm

-- Input and output observations.

theorem FunctionalOn.pull (h : FunctionalOn D R) (g : γ → α) :
    FunctionalOn (D ∘ g) (pull g R) := fun _ _ _ d a b => h d a b

theorem SoundOn.pull (h : SoundOn D R p) (g : γ → α) :
    SoundOn (D ∘ g) (pull g R) (p ∘ g) := fun _ _ d a => h d a

theorem CompleteOn.pull (h : CompleteOn D R p) (g : γ → α) :
    CompleteOn (D ∘ g) (pull g R) (p ∘ g) := fun _ _ d a => h d a

theorem pull_congr (g : γ → α) {x x' : γ} (he : g x = g x') :
    pull g R x = pull g R x' := congrArg R he

/-- Rich witnesses may differ if their canonical observations coincide. -/
theorem functionalOn_project_iff (f : β → γ) :
    FunctionalOn D (project f R) ↔ ∀ x y z, D x → R x y → R x z → f y = f z :=
  ⟨fun h _ y z d a b => h d ⟨y, a, rfl⟩ ⟨z, b, rfl⟩,
    fun h x _ _ d ⟨y, a, e⟩ ⟨z, b, k⟩ => e.symm.trans ((h x y z d a b).trans k)⟩

theorem FunctionalOn.project (h : FunctionalOn D R) (f : β → γ) :
    FunctionalOn D (project f R) :=
  (functionalOn_project_iff f).mpr fun _ _ _ d a b => congrArg f (h d a b)

theorem functionalOn_quotient_iff (s : Setoid β) :
    FunctionalOn D (project (Quotient.mk s) R) ↔ ∀ x y z, D x → R x y → R x z → s.r y z := by
  simp only [functionalOn_project_iff, Quotient.eq]

theorem project_graph (f : β → γ) (p : α → Option β) :
    project f (graph p) = graph (fun x => (p x).map f) := by
  funext x z
  exact propext Option.map_eq_some_iff.symm

theorem SoundOn.project (h : SoundOn D R p) (f : β → γ) :
    SoundOn D (project f R) (fun x => (p x).map f) := by
  intro x z d a
  obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp a
  exact ⟨y, h d hy, he⟩

theorem CompleteOn.project (h : CompleteOn D R p) (f : β → γ) :
    CompleteOn D (project f R) (fun x => (p x).map f) :=
  fun _ _ d ⟨y, hy, he⟩ => Option.map_eq_some_iff.mpr ⟨y, h d hy, he⟩

theorem project_iff_of_injective {f : β → γ} (hf : Function.Injective f) (x : α) (y : β) :
    project f R x (f y) ↔ R x y :=
  ⟨fun ⟨_, h, e⟩ => hf e ▸ h, fun h => ⟨y, h, rfl⟩⟩

-- The full complete lattice is inherited from Mathlib's principal lower interval.
-- In particular, the empty meet is the envelope, not the universal relation.

namespace Profile

theorem le_iff (P Q : Profile E) : P ≤ Q ↔ ∀ x y, P.val x y → Q.val x y := Iff.rfl

theorem functionalOn (P : Profile E) (h : FunctionalOn D E) : FunctionalOn D P.val :=
  h.mono le_rfl P.property

theorem iSup_apply (Ps : ι → Profile E) (x : α) (y : β) :
    (⨆ i, Ps i).val x y ↔ ∃ i, (Ps i).val x y := by
  simp only [Set.Iic.coe_iSup, _root_.iSup_apply, iSup_Prop_eq]

theorem iInf_apply (Ps : ι → Profile E) (x : α) (y : β) :
    (⨅ i, Ps i).val x y ↔ E x y ∧ ∀ i, (Ps i).val x y := by
  simp only [Set.Iic.coe_iInf, Pi.inf_apply, _root_.iInf_apply, iInf_Prop_eq]
  rfl

theorem restrict_le (A : α → Prop) (P : Profile E) : restrict A P ≤ P := fun _ _ h => h.2

theorem cast_le_cast_iff (h : E ≤ F) (P Q : Profile E) : cast h P ≤ cast h Q ↔ P ≤ Q :=
  Iff.rfl

theorem project_mono (f : β → γ) : Monotone (project (E := E) f) :=
  fun _ _ h x _ ⟨y, a, e⟩ => ⟨y, h x y a, e⟩

theorem project_iSup (f : β → γ) (Ps : ι → Profile E) :
    project f (⨆ i, Ps i) = ⨆ i, project f (Ps i) := by
  apply Subtype.ext; funext x z
  simp only [iSup_apply, project, Recognizer.project]
  grind

/-- Reflection inside a functional envelope needs a candidate already in that
envelope on the agreed domain. Outside it a projected witness may be unrelated. -/
theorem project_iff_of_mem (f : β → γ) (P : Profile E) (h : FunctionalOn D E)
    {x : α} {y : β} (d : D x) (e : E x y) :
    (project f P).val x (f y) ↔ P.val x y :=
  ⟨fun ⟨z, a, _⟩ => h d (P.property x z a) e ▸ a, fun a => ⟨y, a, rfl⟩⟩

end Profile
end Silmaril.Recognizer
