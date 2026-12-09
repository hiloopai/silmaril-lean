module

public import Silmaril.Semantics.SparcTso.Laws.Defs
public import Silmaril.Semantics.SparcTso.Buffered.Thms
public import Mathlib.Data.Fintype.EquivFin

/-!
# SPARC TSO laws: the algebra of `⊳` and `split` up to isomorphism
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Laws

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe v w

variable {Loc : Type v} {Val : Type w}

/-! ## Set-level relations -/

section Sets

variable {B : Type*}

theorem setSim_refl (S : Set (TPomset Loc Val × B)) : SetSim S S :=
  fun p hp => ⟨p, hp, ⟨Iso.refl _⟩, rfl⟩

theorem setSim_of_subset {S T : Set (TPomset Loc Val × B)} (h : S ⊆ T) : SetSim S T :=
  fun p hp => ⟨p, h hp, ⟨Iso.refl _⟩, rfl⟩

theorem setSim_trans {S T U : Set (TPomset Loc Val × B)} (h₁ : SetSim S T) (h₂ : SetSim T U) :
    SetSim S U := by
  intro p hp
  obtain ⟨q, hq, ⟨e⟩, he⟩ := h₁ p hp
  obtain ⟨r, hr, ⟨f⟩, hf⟩ := h₂ q hq
  exact ⟨r, hr, ⟨e.trans f⟩, he.trans hf⟩

theorem setSim_union {S S' T T' : Set (TPomset Loc Val × B)} (h : SetSim S T)
    (h' : SetSim S' T') : SetSim (S ∪ S') (T ∪ T') := by
  rintro p (hp | hp)
  · obtain ⟨q, hq, e, he⟩ := h p hp
    exact ⟨q, Or.inl hq, e, he⟩
  · obtain ⟨q, hq, e, he⟩ := h' p hp
    exact ⟨q, Or.inr hq, e, he⟩

theorem setEquiv_refl (S : Set (TPomset Loc Val × B)) : SetEquiv S S :=
  ⟨setSim_refl S, setSim_refl S⟩

theorem setEquiv_symm {S T : Set (TPomset Loc Val × B)} (h : SetEquiv S T) : SetEquiv T S :=
  ⟨h.2, h.1⟩

theorem setEquiv_trans {S T U : Set (TPomset Loc Val × B)} (h₁ : SetEquiv S T)
    (h₂ : SetEquiv T U) : SetEquiv S U :=
  ⟨setSim_trans h₁.1 h₂.1, setSim_trans h₂.2 h₁.2⟩

theorem setEquiv_union {S S' T T' : Set (TPomset Loc Val × B)} (h : SetEquiv S T)
    (h' : SetEquiv S' T') : SetEquiv (S ∪ S') (T ∪ T') :=
  ⟨setSim_union h.1 h'.1, setSim_union h.2 h'.2⟩

end Sets

/-! ## `⊳` -/

section Bind

variable {A B C : Type*}

theorem bind_sim {S S' : Set (TPomset Loc Val × A)} {f f' : A → Set (TPomset Loc Val × B)}
    (hS : SetSim S S') (hf : ∀ a, SetSim (f a) (f' a)) : SetSim (bind S f) (bind S' f') := by
  rintro _ ⟨P, a, P', b, hP, hP', rfl⟩
  obtain ⟨⟨Q, a'⟩, hQ, ⟨e⟩, rfl⟩ := hS (P, a) hP
  obtain ⟨⟨Q', b'⟩, hQ', ⟨e'⟩, rfl⟩ := hf a (P', b) hP'
  exact ⟨(seq Q Q', b), ⟨Q, a, Q', b, hQ, hQ', rfl⟩, ⟨seqCongr e e'⟩, rfl⟩

theorem bind_equiv {S S' : Set (TPomset Loc Val × A)} {f f' : A → Set (TPomset Loc Val × B)}
    (hS : SetEquiv S S') (hf : ∀ a, SetEquiv (f a) (f' a)) : SetEquiv (bind S f) (bind S' f') :=
  ⟨bind_sim hS.1 fun a => (hf a).1, bind_sim hS.2 fun a => (hf a).2⟩

theorem bind_assoc (S : Set (TPomset Loc Val × A)) (f : A → Set (TPomset Loc Val × B))
    (g : B → Set (TPomset Loc Val × C)) :
    SetEquiv (bind (bind S f) g) (bind S fun a => bind (f a) g) := by
  constructor
  · rintro _ ⟨_, b, P'', c, ⟨P, a, P', b', hP, hP', he⟩, hP'', rfl⟩
    cases he
    exact ⟨_, ⟨P, a, _, c, hP, ⟨P', b, P'', c, hP', hP'', rfl⟩, rfl⟩, ⟨seqAssoc P P' P''⟩, rfl⟩
  · rintro _ ⟨P, a, _, c, hP, ⟨P', b, P'', c', hP', hP'', he⟩, rfl⟩
    cases he
    exact ⟨_, ⟨_, b, P'', c, ⟨P, a, P', b, hP, hP', rfl⟩, hP'', rfl⟩,
      ⟨(seqAssoc P P' P'').symm⟩, rfl⟩

theorem bind_union_left (S T : Set (TPomset Loc Val × A)) (g : A → Set (TPomset Loc Val × B)) :
    bind (S ∪ T) g = bind S g ∪ bind T g := by
  ext q
  constructor
  · rintro ⟨P, a, P', b, hP | hP, hP', rfl⟩
    · exact Or.inl ⟨P, a, P', b, hP, hP', rfl⟩
    · exact Or.inr ⟨P, a, P', b, hP, hP', rfl⟩
  · rintro (⟨P, a, P', b, hP, hP', rfl⟩ | ⟨P, a, P', b, hP, hP', rfl⟩)
    · exact ⟨P, a, P', b, Or.inl hP, hP', rfl⟩
    · exact ⟨P, a, P', b, Or.inr hP, hP', rfl⟩

theorem bind_union_right (S : Set (TPomset Loc Val × A)) (f g : A → Set (TPomset Loc Val × B)) :
    bind S (fun a => f a ∪ g a) = bind S f ∪ bind S g := by
  ext q
  constructor
  · rintro ⟨P, a, P', b, hP, hP' | hP', rfl⟩
    · exact Or.inl ⟨P, a, P', b, hP, hP', rfl⟩
    · exact Or.inr ⟨P, a, P', b, hP, hP', rfl⟩
  · rintro (⟨P, a, P', b, hP, hP', rfl⟩ | ⟨P, a, P', b, hP, hP', rfl⟩)
    · exact ⟨P, a, P', b, hP, Or.inl hP', rfl⟩
    · exact ⟨P, a, P', b, hP, Or.inr hP', rfl⟩

end Bind

/-! ## Flushing twice is flushing once -/

/-- Equal lists give isomorphic linear pomsets. -/
noncomputable def ofListEq {L : Type*} {l l' : List L} (h : l = l') : Iso (ofList l) (ofList l') :=
  h ▸ Iso.refl _

instance finite_bufPomset (A : Buf Loc Val) : Finite (Buf.pomset A).E :=
  inferInstanceAs (Finite (Fin _))

/-- `A ; B ≅ A ++ B` for flushed buffers. -/
noncomputable def seqBufPomset (A B : Buf Loc Val) :
    Iso (seq (Buf.pomset A) (Buf.pomset B)) (Buf.pomset (A ++ B)) :=
  (seqOfFinite _ _ inferInstance).trans
    ((ofListAppend _ _).symm.trans (ofListEq (List.map_append ..).symm))

/-- `P ≅ P ; []`. -/
noncomputable def seqBufNil (P : TPomset Loc Val) : Iso P (seq P (Buf.pomset [])) :=
  (seqEmpty P).symm.trans (seqCongr (Iso.refl P) Buf.pomsetNil.symm)

theorem split_split (L : Buf Loc Val) : SetEquiv (bind (Buf.split L) Buf.split) (Buf.split L) := by
  constructor
  · rintro _ ⟨P, a, P', b, hP, hP', rfl⟩
    obtain ⟨A, rfl, rfl⟩ := Buf.split_iff.mp hP
    obtain ⟨B, rfl, rfl⟩ := Buf.split_iff.mp hP'
    exact ⟨(Buf.pomset (A ++ B), b), Buf.split_iff.mpr ⟨A ++ B, (List.append_assoc ..).symm, rfl⟩,
      ⟨seqBufPomset A B⟩, rfl⟩
  · rintro ⟨P, b⟩ hP
    obtain ⟨A, rfl, rfl⟩ := Buf.split_iff.mp hP
    exact ⟨(seq (Buf.pomset A) (Buf.pomset []), b),
      ⟨_, b, _, b, hP, Buf.nil_mem_split b, rfl⟩, ⟨seqBufNil _⟩, rfl⟩

/-! ## Families of buffer-indexed sets -/

section Families

variable {B : Type*}

theorem kequiv_refl (f : Buf Loc Val → Set (TPomset Loc Val × B)) : KEquiv f f :=
  fun L => setEquiv_refl (f L)

theorem kequiv_symm {f g : Buf Loc Val → Set (TPomset Loc Val × B)} (h : KEquiv f g) :
    KEquiv g f := fun L => setEquiv_symm (h L)

theorem kequiv_trans {f g h : Buf Loc Val → Set (TPomset Loc Val × B)} (h₁ : KEquiv f g)
    (h₂ : KEquiv g h) : KEquiv f h := fun L => setEquiv_trans (h₁ L) (h₂ L)

theorem kequiv_union {f f' g g' : Buf Loc Val → Set (TPomset Loc Val × B)} (h : KEquiv f f')
    (h' : KEquiv g g') : KEquiv (fun L => f L ∪ g L) (fun L => f' L ∪ g' L) :=
  fun L => setEquiv_union (h L) (h' L)

theorem kcomp_congr {f f' : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    {g g' : Buf Loc Val → Set (TPomset Loc Val × B)} (hf : KEquiv f f') (hg : KEquiv g g') :
    KEquiv (kcomp f g) (kcomp f' g') :=
  fun L => bind_equiv (hf L) hg

theorem kcomp_assoc (f g : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val))
    (h : Buf Loc Val → Set (TPomset Loc Val × B)) :
    KEquiv (kcomp (kcomp f g) h) (kcomp f (kcomp g h)) :=
  fun L => bind_assoc (f L) g h

theorem kcomp_union_left (f g : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val))
    (h : Buf Loc Val → Set (TPomset Loc Val × B)) :
    kcomp (fun L => f L ∪ g L) h = fun L => kcomp f h L ∪ kcomp g h L :=
  funext fun L => bind_union_left (f L) (g L) h

theorem kcomp_union_right (f : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val))
    (g h : Buf Loc Val → Set (TPomset Loc Val × B)) :
    kcomp f (fun L => g L ∪ h L) = fun L => kcomp f g L ∪ kcomp f h L :=
  funext fun L => bind_union_right (f L) g h

end Families

/-! ## Absorbing flushes -/

/-- Flushing before or after `f` changes nothing up to isomorphism. -/
def Absorbing (f : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)) : Prop :=
  KEquiv (kcomp Buf.split f) f ∧ KEquiv (kcomp f Buf.split) f

theorem flushAroundCmd_eq (pb : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)) :
    flushAroundCmd pb = kcomp (kcomp Buf.split pb) Buf.split := rfl

theorem split_split_k : KEquiv (kcomp Buf.split Buf.split) (Buf.split (Loc := Loc) (Val := Val)) :=
  split_split

theorem absorbing_flushAroundCmd (pb : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)) :
    Absorbing (flushAroundCmd pb) := by
  rw [flushAroundCmd_eq]
  constructor
  · refine kequiv_trans (kequiv_symm (kcomp_assoc _ _ _)) (kcomp_congr ?_ (kequiv_refl _))
    refine kequiv_trans (kequiv_symm (kcomp_assoc _ _ _)) (kcomp_congr split_split_k (kequiv_refl _))
  · exact kequiv_trans (kcomp_assoc _ _ _) (kcomp_congr (kequiv_refl _) split_split_k)

theorem flushAroundCmd_of_absorbing {h : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    (hh : Absorbing h) : KEquiv (flushAroundCmd h) h := by
  rw [flushAroundCmd_eq]
  exact kequiv_trans (kcomp_congr hh.1 (kequiv_refl _)) hh.2

theorem absorbing_kcomp {f g : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    (hf : Absorbing f) (hg : Absorbing g) : Absorbing (kcomp f g) :=
  ⟨kequiv_trans (kequiv_symm (kcomp_assoc _ _ _)) (kcomp_congr hf.1 (kequiv_refl _)),
    kequiv_trans (kcomp_assoc _ _ _) (kcomp_congr (kequiv_refl _) hg.2)⟩

theorem absorbing_union {f g : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    (hf : Absorbing f) (hg : Absorbing g) : Absorbing (fun L => f L ∪ g L) := by
  constructor
  · rw [kcomp_union_right]; exact kequiv_union hf.1 hg.1
  · rw [kcomp_union_left]; exact kequiv_union hf.2 hg.2

theorem absorbing_of_kequiv {f g : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    (hf : Absorbing f) (h : KEquiv f g) : Absorbing g :=
  ⟨kequiv_trans (kcomp_congr (kequiv_refl _) (kequiv_symm h)) (kequiv_trans hf.1 h),
    kequiv_trans (kcomp_congr (kequiv_symm h) (kequiv_refl _)) (kequiv_trans hf.2 h)⟩

theorem flushAroundCmd_congr {pb pb' : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    (h : KEquiv pb pb') : KEquiv (flushAroundCmd pb) (flushAroundCmd pb') := by
  rw [flushAroundCmd_eq, flushAroundCmd_eq]
  exact kcomp_congr (kcomp_congr (kequiv_refl _) h) (kequiv_refl _)

end Silmaril.Proofs.Semantics.SparcTso.Laws
