module

public import Silmaril.Semantics.SparcTso.Schedule.Defs
public import Silmaril.Semantics.SparcTso.Extension.Thms

/-!
# Moving `δ`s: every TSO-consistent order agrees off `δ` with one satisfying `SkipOp`

Proofs for `Silmaril.Semantics.SparcTso.Schedule.Thms`.

Given `T` TSO-consistent with `P`, `norm T` keeps `T` on pairs of non-`δ` events and
re-places every `δ`:

* after the events that axioms L, F and J require below it (`Req`): reads below it,
  fork points `a₁ < δ, a₃` with `δ ∥ a₃`, and join sources `a₁, a₂ < δ` with `a₁ ∥ a₂`;
* before all its `P`-successors (`SkipOp`).

`req_lt` is the key fact: an event required below `δ` is `T`-below every
`P`-successor of `δ`. So `norm T` adds no order between non-`δ` events
(`norm_iff`), is irreflexive, and is TSO-consistent with `P` from the same state.
Extending it to a total order (Cor. 2.5) keeps `SkipOp` and the non-`δ` order.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Schedule

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Schedule
open Pomset

universe v w

variable {Loc : Type v} {Val : Type w} {P : TPomset Loc Val} {T : P.E → P.E → Prop}
  {σ : Loc → Option Val}

/-- Events that axioms L, F or J require below the `δ` event `d`. -/
def Req (P : TPomset Loc Val) (a d : P.E) : Prop :=
  P.lt a d ∧ ((P.label a).IsRead ∨ (∃ a₃, P.lt a a₃ ∧ P.Incomparable d a₃) ∨
    (∃ a₂, P.lt a₂ d ∧ P.Incomparable a a₂))

/-- Generators of `norm T`. -/
def NEdge (P : TPomset Loc Val) (T : P.E → P.E → Prop) (a b : P.E) : Prop :=
  (P.label a ≠ .skip ∧ P.label b ≠ .skip ∧ T a b) ∨ (P.label a = .skip ∧ P.lt a b) ∨
    (P.label b = .skip ∧ Req P a b)

/-- `T` off `δ`, with every `δ` re-placed. -/
def norm (P : TPomset Loc Val) (T : P.E → P.E → Prop) : P.E → P.E → Prop :=
  Relation.TransGen (NEdge P T)

theorem incomparable_symm {a b : P.E} (h : P.Incomparable a b) : P.Incomparable b a :=
  ⟨h.2, h.1⟩

theorem req_lt (hT : TsoConsistent P T σ) {x d y : P.E} (hr : Req P x d) (hy : P.lt d y) :
    T x y := by
  classical
  obtain ⟨hxd, hr | ⟨a₃, hxa, hda⟩ | ⟨a₂, ha₂, hxa⟩⟩ := hr
  · exact hT.loadOp x y hr (P.lt_trans hxd hy)
  · by_cases h₁ : y = a₃
    · subst h₁; exact absurd (Or.inr hy) hda.1
    by_cases h₂ : P.lt y a₃
    · exact absurd (Or.inr (P.lt_trans hy h₂)) hda.1
    by_cases h₃ : P.lt a₃ y
    · exact hT.trans (hT.fork x d a₃ hxd hxa hda).2 (hT.join d a₃ y hy h₃ hda).2
    · exact (hT.fork x y a₃ (P.lt_trans hxd hy) hxa
        ⟨fun h => h.elim h₁ h₂, fun h => h.elim (fun e => h₁ e.symm) h₃⟩).1
  · exact (hT.join x a₂ y (P.lt_trans hxd hy) (P.lt_trans ha₂ hy) hxa).1

/-- What a path of generators from `s` to `t` guarantees. -/
def Inv (P : TPomset Loc Val) (T : P.E → P.E → Prop) (s t : P.E) : Prop :=
  (P.label s ≠ .skip → P.label t ≠ .skip → T s t) ∧
  (P.label s ≠ .skip → P.label t = .skip →
    ∃ x d, TLe P T s x ∧ Req P x d ∧ P.le d t) ∧
  (P.label s = .skip → P.label t = .skip →
    P.lt s t ∨ ∃ y x d, P.lt s y ∧ TLe P T y x ∧ Req P x d ∧ P.le d t) ∧
  (P.label s = .skip → P.label t ≠ .skip → ∃ y, P.lt s y ∧ TLe P T y t)

theorem tle_trans (hT : TsoConsistent P T σ) {a b c : P.E} (h₁ : TLe P T a b)
    (h₂ : T b c) : T a c := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · exact hT.trans h₁ h₂

theorem le_lt' {a b c : P.E} (h₁ : P.le a b) (h₂ : P.lt b c) : P.lt a c := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · exact P.lt_trans h₁ h₂

theorem inv_edge {s t : P.E} (h : NEdge P T s t) : Inv P T s t := by
  rcases h with ⟨hs, ht, h⟩ | ⟨hs, h⟩ | ⟨ht, h⟩
  · exact ⟨fun _ _ => h, fun _ ht' => absurd ht' ht, fun hs' => absurd hs' hs,
      fun hs' => absurd hs' hs⟩
  · exact ⟨fun hs' => absurd hs hs', fun hs' => absurd hs hs', fun _ _ => Or.inl h,
      fun _ _ => ⟨t, h, Or.inl rfl⟩⟩
  · exact ⟨fun _ ht' => absurd ht ht', fun _ _ => ⟨s, t, Or.inl rfl, h, Or.inl rfl⟩,
      fun _ _ => Or.inl h.1, fun _ ht' => absurd ht ht'⟩

theorem inv_step (hT : TsoConsistent P T σ) {s b c : P.E} (hi : Inv P T s b)
    (h : NEdge P T b c) : Inv P T s c := by
  classical
  obtain ⟨i₁, i₂, i₃, i₄⟩ := hi
  rcases h with ⟨hb, hc, h⟩ | ⟨hb, h⟩ | ⟨hc, h⟩
  · refine ⟨fun hs _ => hT.trans (i₁ hs hb) h, fun _ hc' => absurd hc' hc,
      fun _ hc' => absurd hc' hc, fun hs _ => ?_⟩
    obtain ⟨y, hy, hyb⟩ := i₄ hs hb
    exact ⟨y, hy, Or.inr (tle_trans hT hyb h)⟩
  · refine ⟨fun hs hc => ?_, fun hs _ => ?_, fun hs _ => ?_, fun hs hc => ?_⟩
    · obtain ⟨x, d, hsx, hr, hdb⟩ := i₂ hs hb
      exact tle_trans hT hsx (req_lt hT hr (le_lt' hdb h))
    · obtain ⟨x, d, hsx, hr, hdb⟩ := i₂ hs hb
      exact ⟨x, d, hsx, hr, Or.inr (le_lt' hdb h)⟩
    · rcases i₃ hs hb with h' | ⟨y, x, d, hy, hyx, hr, hdb⟩
      · exact Or.inl (P.lt_trans h' h)
      · exact Or.inr ⟨y, x, d, hy, hyx, hr, Or.inr (le_lt' hdb h)⟩
    · rcases i₃ hs hb with h' | ⟨y, x, d, hy, hyx, hr, hdb⟩
      · exact ⟨c, P.lt_trans h' h, Or.inl rfl⟩
      · exact ⟨y, hy, Or.inr (tle_trans hT hyx (req_lt hT hr (le_lt' hdb h)))⟩
  · refine ⟨fun _ hc' => absurd hc hc', fun hs _ => ?_, fun hs _ => ?_,
      fun _ hc' => absurd hc hc'⟩
    · by_cases hb : P.label b = .skip
      · obtain ⟨x, d, hsx, hr, hdb⟩ := i₂ hs hb
        exact ⟨x, d, hsx, hr, Or.inr (le_lt' hdb h.1)⟩
      · exact ⟨b, c, Or.inr (i₁ hs hb), h, Or.inl rfl⟩
    · by_cases hb : P.label b = .skip
      · rcases i₃ hs hb with h' | ⟨y, x, d, hy, hyx, hr, hdb⟩
        · exact Or.inl (P.lt_trans h' h.1)
        · exact Or.inr ⟨y, x, d, hy, hyx, hr, Or.inr (le_lt' hdb h.1)⟩
      · obtain ⟨y, hy, hyb⟩ := i₄ hs hb
        exact Or.inr ⟨y, b, c, hy, hyb, h, Or.inl rfl⟩

theorem inv_norm (hT : TsoConsistent P T σ) {s t : P.E} (h : norm P T s t) : Inv P T s t := by
  induction h with
  | single h => exact inv_edge h
  | tail _ h ih => exact inv_step hT ih h

theorem norm_irrefl (hT : TsoConsistent P T σ) (a : P.E) : ¬ norm P T a a := fun h => by
  obtain ⟨i₁, -, i₃, -⟩ := inv_norm hT h
  by_cases ha : P.label a = .skip
  · rcases i₃ ha ha with h' | ⟨y, x, d, hy, hyx, hr, hda⟩
    · exact P.lt_irrefl a h'
    · have hxy : T x y := req_lt hT hr (le_lt' hda hy)
      rcases hyx with rfl | hyx
      · exact hT.irrefl _ hxy
      · exact hT.irrefl x (hT.trans hxy hyx)
  · exact hT.irrefl a (i₁ ha ha)

theorem norm_iff (hT : TsoConsistent P T σ) {a b : P.E} (ha : P.label a ≠ .skip)
    (hb : P.label b ≠ .skip) : norm P T a b ↔ T a b :=
  ⟨fun h => (inv_norm hT h).1 ha hb, fun h => .single (Or.inl ⟨ha, hb, h⟩)⟩

theorem nonskip_of_read {a : P.E} (h : (P.label a).IsRead) : P.label a ≠ .skip := by
  intro h'; rw [h'] at h; exact h

theorem nonskip_of_writeTo {a : P.E} {x : Loc} (h : (P.label a).IsWriteTo x) :
    P.label a ≠ .skip := by
  intro h'; rw [h'] at h; exact h

theorem nonskip_of_write {a : P.E} (h : (P.label a).IsWrite) : P.label a ≠ .skip := by
  intro h'; rw [h'] at h; exact h

theorem nonskip_of_label {a : P.E} {l : Act Loc Val} (h : P.label a = l) (hl : l ≠ .skip) :
    P.label a ≠ .skip := h ▸ hl

theorem tle_norm_iff (hT : TsoConsistent P T σ) {a b : P.E} (ha : P.label a ≠ .skip)
    (hb : P.label b ≠ .skip) : TLe P (norm P T) a b ↔ TLe P T a b := by
  unfold TLe; rw [norm_iff hT ha hb]

/-- The two goals of `F`/`J` for one target: `a` must be `norm`-below `b`. -/
theorem norm_of_lt {a b : P.E} (hab : P.lt a b) (hT' : T a b)
    (hreq : P.label b = .skip → Req P a b) : norm P T a b := by
  by_cases ha : P.label a = .skip
  · exact .single (Or.inr (Or.inl ⟨ha, hab⟩))
  by_cases hb : P.label b = .skip
  · exact .single (Or.inr (Or.inr ⟨hb, hreq hb⟩))
  · exact .single (Or.inl ⟨ha, hb, hT'⟩)

theorem norm_tso (hT : TsoConsistent P T σ) : TsoConsistent P (norm P T) σ where
  irrefl := norm_irrefl hT
  trans := Relation.TransGen.trans
  ordering w w' hw hw' hne := by
    rw [norm_iff hT (nonskip_of_write hw) (nonskip_of_write hw'),
      norm_iff hT (nonskip_of_write hw') (nonskip_of_write hw)]
    exact hT.ordering w w' hw hw' hne
  value r x v hr := by
    have hrs : P.label r ≠ .skip := nonskip_of_label hr (by simp)
    rcases hT.value r x v hr with ⟨w, hw, h₁, h₂, h₃⟩ | ⟨w, hw, h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · have hws : P.label w ≠ .skip := nonskip_of_label hw (by simp)
      refine Or.inl ⟨w, hw, (tle_norm_iff hT hws hrs).2 h₁, fun w' hw' h => ?_,
        fun w' hw' h => (tle_norm_iff hT (nonskip_of_writeTo hw') hws).2 (h₃ w' hw' h)⟩
      have hw's := nonskip_of_writeTo hw'
      rw [norm_iff hT hws hw's]
      exact h₂ w' hw' ((tle_norm_iff hT hw's hrs).1 h)
    · have hws : P.label w ≠ .skip := nonskip_of_label hw (by simp)
      exact Or.inr (Or.inl ⟨w, hw, h₁, h₂, (norm_iff hT hrs hws).2 h₃⟩)
    · refine Or.inr (Or.inr ⟨fun w hw h => h₁ w hw ?_, h₂, h₃⟩)
      exact (tle_norm_iff hT (nonskip_of_writeTo hw) hrs).1 h
  loadOp r a hr hlt :=
    norm_of_lt hlt (hT.loadOp r a hr hlt) fun _ => ⟨hlt, Or.inl hr⟩
  storeStore w w' hw hw' hlt := by
    rw [norm_iff hT (nonskip_of_write hw) (nonskip_of_write hw')]
    exact hT.storeStore w w' hw hw' hlt
  fork a₁ a₂ a₃ h₂ h₃ hi :=
    ⟨norm_of_lt h₂ (hT.fork a₁ a₂ a₃ h₂ h₃ hi).1 fun _ =>
        ⟨h₂, Or.inr (Or.inl ⟨a₃, h₃, hi⟩)⟩,
      norm_of_lt h₃ (hT.fork a₁ a₂ a₃ h₂ h₃ hi).2 fun _ =>
        ⟨h₃, Or.inr (Or.inl ⟨a₂, h₂, incomparable_symm hi⟩)⟩⟩
  join a₁ a₂ a₃ h₁ h₂ hi :=
    ⟨norm_of_lt h₁ (hT.join a₁ a₂ a₃ h₁ h₂ hi).1 fun _ =>
        ⟨h₁, Or.inr (Or.inr ⟨a₂, h₂, hi⟩)⟩,
      norm_of_lt h₂ (hT.join a₁ a₂ a₃ h₁ h₂ hi).2 fun _ =>
        ⟨h₂, Or.inr (Or.inr ⟨a₁, h₁, incomparable_symm hi⟩)⟩⟩

theorem norm_skipOp : SkipOp P (norm P T) := fun _ _ hd h =>
  .single (Or.inr (Or.inl ⟨hd, h⟩))

theorem skipOp_mono {T T' : P.E → P.E → Prop} (h : SkipOp P T) (hsub : ∀ a b, T a b → T' a b) :
    SkipOp P T' := fun d a hd hlt => hsub _ _ (h d a hd hlt)

/-- Every total TSO-consistent order on a finite pomset agrees, off `δ`, with a total
TSO-consistent order satisfying `SkipOp`, from the same initial state. -/
theorem exists_skipOp [Finite P.E] (hT : TsoConsistent P T σ)
    (htot : StrictOrderExtension.Total T) :
    ∃ T', TsoConsistent P T' σ ∧ StrictOrderExtension.Total T' ∧ SkipOp P T' ∧
      ∀ a b, P.label a ≠ .skip → P.label b ≠ .skip → (T' a b ↔ T a b) := by
  obtain ⟨T', hT', hsub, htot'⟩ := exists_total_tsoConsistent (norm_tso hT)
  refine ⟨T', hT', htot', skipOp_mono norm_skipOp hsub, fun a b ha hb => ⟨fun h => ?_,
    fun h => hsub _ _ ((norm_iff hT ha hb).2 h)⟩⟩
  by_contra hab
  by_cases he : a = b
  · subst he; exact hT'.irrefl a h
  rcases htot a b he with h' | h'
  · exact hab h'
  · exact hT'.irrefl a (hT'.trans h (hsub _ _ ((norm_iff hT hb ha).2 h')))

end Silmaril.Proofs.Semantics.SparcTso.Schedule
