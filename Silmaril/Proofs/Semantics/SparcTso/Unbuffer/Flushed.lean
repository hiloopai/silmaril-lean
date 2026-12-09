module

public import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Invariant

/-!
# Flushing invariants of the Lemma 4.1 pairing

Three properties of the pairing built for `P_T` pomsets, used by the soundness proof
(Kavanagh–Brookes §4.1, Theorem 4.4, axioms F, J and Vb). A *source* of a pairing
`P : L ⟶ L'` is an entry of the initial buffer `L` or a buffer write of `P`. An entry
of `L` lies below every event of `P`, and a buffer write `b` lies below the events
`e` with `b <_P e` (`SrcBelow`).

* `ForkInv`: a source below two incomparable events is flushed in `P`, below both.
* `JoinInv`: a buffer write incomparable with some event `a` is flushed in `P`, and
  its flush lies below every event above both.
* `CompInv`: a source flushed in `P` is flushed at an event comparable with every
  event above the source.

Each is shown separately to be a `PairingInv`: it is preserved by every constructor
of the pairing. Each therefore holds for the pairing of every finite `P_T` pomset.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Unbuffer

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset
open Silmaril.Semantics.SparcTso.BufPairing

universe v w

variable {Loc : Type v} {Val : Type w}

/-- The source `s` lies below the event `e`. -/
def SrcBelow {P : TPomset Loc Val} {n : ℕ} : Fin n ⊕ BW P → P.E → Prop
  | .inl _, _ => True
  | .inr b, e => P.lt b.1 e

/-- Sources below a fork are flushed before it. -/
def Pairing.ForkInv {P : TPomset Loc Val} {L L' : Buf Loc Val} (h : Pairing P L L') : Prop :=
  ∀ s a₂ a₃, P.Incomparable a₂ a₃ → SrcBelow s a₂ → SrcBelow s a₃ →
    ∃ w, h.f s = .inl w ∧ P.lt w.1 a₂ ∧ P.lt w.1 a₃

/-- Buffer writes inside a branch are flushed before the join. -/
def Pairing.JoinInv {P : TPomset Loc Val} {L L' : Buf Loc Val} (h : Pairing P L L') : Prop :=
  ∀ (b : BW P) a, P.Incomparable b.1 a →
    ∃ w, h.f (.inr b) = .inl w ∧ ∀ c, P.lt b.1 c → P.lt a c → P.lt w.1 c

/-- A flush is comparable with every event above its source. -/
def Pairing.CompInv {P : TPomset Loc Val} {L L' : Buf Loc Val} (h : Pairing P L L') : Prop :=
  ∀ s w, h.f s = .inl w → ∀ e, SrcBelow s e → Comparable P w.1 e

/-! ## Linear pomsets -/

theorem not_incomparable_single (a : Act Loc Val) (x y : (Pomset.single a).E) :
    ¬ (Pomset.single a).Incomparable x y :=
  fun h => h.1 (Or.inl (by cases x; cases y; rfl))

theorem not_incomparable_buf (L : Buf Loc Val) (x y : (Buf.pomset L).E) :
    ¬ (Buf.pomset L).Incomparable x y := by
  intro h
  rcases lt_trichotomy (bufEquiv L x) (bufEquiv L y) with hl | he | hl
  · exact h.1 (Or.inr ((buf_lt_iff L x y).2 hl))
  · exact h.1 (Or.inl ((bufEquiv L).injective he))
  · exact h.2 (Or.inr ((buf_lt_iff L y x).2 hl))

theorem comparable_buf (L : Buf Loc Val) (x y : (Buf.pomset L).E) : Comparable _ x y := by
  rcases lt_trichotomy (bufEquiv L x) (bufEquiv L y) with hl | he | hl
  · exact Or.inr (Or.inl ((buf_lt_iff L x y).2 hl))
  · exact Or.inl ((bufEquiv L).injective he)
  · exact Or.inr (Or.inr ((buf_lt_iff L y x).2 hl))

/-! ## `ofIso` -/

section Iso

variable {P Q : TPomset Loc Val} {L L' : Buf Loc Val} (e : Iso P Q) (h : Pairing P L L')

/-- Sources of `Q` as sources of `P`. -/
def isoSrc (s : Fin L.length ⊕ BW Q) : Fin L.length ⊕ BW P := Sum.map id (evIso e _).symm s

theorem ofIso_f (s : Fin L.length ⊕ BW Q) :
    (h.ofIso e).f s = Sum.map (evIso e _) id (h.f (isoSrc e s)) := by
  rcases s with s | s <;> rcases hf : h.f (isoSrc e _) with w | j <;>
    simp [Pairing.ofIso] <;> simp [isoSrc] at hf <;> simp [hf]

theorem srcBelow_iso {s : Fin L.length ⊕ BW Q} {x : Q.E} (hs : SrcBelow s x) :
    SrcBelow (isoSrc e s) (e.toEquiv.symm x) := by
  rcases s with s | s
  · trivial
  · change P.lt (e.toEquiv.symm s.1) (e.toEquiv.symm x)
    rw [← e.lt_iff]; simpa using (show Q.lt s.1 x from hs)

theorem lt_iso {a b : P.E} (hab : P.lt a b) : Q.lt (e.toEquiv a) (e.toEquiv b) := (e.lt_iff a b).2 hab

theorem iso_symm_lt {a b : Q.E} (hab : P.lt (e.toEquiv.symm a) (e.toEquiv.symm b)) : Q.lt a b := by
  have := lt_iso e hab; simpa using this

theorem incomparable_iso_symm {a b : Q.E} (h : Q.Incomparable a b) :
    P.Incomparable (e.toEquiv.symm a) (e.toEquiv.symm b) := by
  constructor
  · rintro (hab | hab)
    · exact h.1 (Or.inl (e.toEquiv.symm.injective hab))
    · exact h.1 (Or.inr (iso_symm_lt e hab))
  · rintro (hab | hab)
    · exact h.2 (Or.inl (e.toEquiv.symm.injective hab))
    · exact h.2 (Or.inr (iso_symm_lt e hab))

theorem Pairing.ForkInv.ofIso {h : Pairing P L L'} (hI : h.ForkInv) : (h.ofIso e).ForkInv := by
  intro s a₂ a₃ hinc h₂ h₃
  obtain ⟨w, hw, l₂, l₃⟩ := hI (isoSrc e s) _ _ (incomparable_iso_symm e hinc)
    (srcBelow_iso e h₂) (srcBelow_iso e h₃)
  refine ⟨evIso e _ w, by rw [ofIso_f, hw]; rfl, ?_, ?_⟩
  · apply iso_symm_lt e; simpa using l₂
  · apply iso_symm_lt e; simpa using l₃

theorem Pairing.JoinInv.ofIso {h : Pairing P L L'} (hI : h.JoinInv) : (h.ofIso e).JoinInv := by
  intro b a hinc
  obtain ⟨w, hw, hc⟩ := hI ((evIso e _).symm b) (e.toEquiv.symm a)
    (by simpa using incomparable_iso_symm e hinc)
  refine ⟨evIso e _ w, by rw [ofIso_f]; simp only [isoSrc, Sum.map_inr] at hw ⊢; rw [hw]; rfl, ?_⟩
  intro c hbc hac
  apply iso_symm_lt e
  simpa using hc (e.toEquiv.symm c) (by rw [← e.lt_iff]; simpa using hbc)
    (by rw [← e.lt_iff]; simpa using hac)

theorem Pairing.CompInv.ofIso {h : Pairing P L L'} (hI : h.CompInv) : (h.ofIso e).CompInv := by
  intro s w hw x hx
  rw [ofIso_f] at hw
  rcases hf : h.f (isoSrc e s) with w₀ | j <;> rw [hf] at hw
  · simp only [Sum.map_inl, Sum.inl.injEq] at hw
    subst hw
    have := Comparable.of_iso e (hI _ _ hf _ (srcBelow_iso e hx))
    simpa using this
  · simp at hw

end Iso

/-! ## `concat` -/

section Concat

variable {P Q : TPomset Loc Val} {L M C : Buf Loc Val} (hP : Pairing P L M) (hQ : Pairing Q M C)

/-- Sources of `P` as sources of `P · Q`. -/
def cSrc : Fin L.length ⊕ BW P → Fin L.length ⊕ BW (Pomset.concat P Q)
  | .inl i => .inl i
  | .inr b => .inr ⟨.inl b.1, b.2⟩

/-- Global writes of `Q` as global writes of `P · Q`. -/
def cGWQ (w : GW Q) : GW (Pomset.concat P Q) := ⟨.inr w.1, w.2⟩

theorem concat_f_src (s : Fin L.length ⊕ BW P) :
    (hP.concat hQ).f (cSrc s) =
      RelIso.sumLexCongr (evConcat P Q Act.IsWrite).symm (RelIso.refl (idxLt C.length))
        ((lexAssoc (evLt P Act.IsWrite) (evLt Q Act.IsWrite) (idxLt C.length)).symm
        (RelIso.sumLexCongr (RelIso.refl (evLt P Act.IsWrite)) hQ.f
          (lexAssoc (evLt P Act.IsWrite) (idxLt M.length) (evLt Q Act.IsBufWrite)
            (Sum.inl (hP.f s))))) := by
  rcases s with i | ⟨b, hb⟩ <;> rfl

theorem concat_f_Q (b : BW Q) :
    (hP.concat hQ).f (.inr ⟨.inr b.1, b.2⟩) = Sum.map (cGWQ (P := P)) id (hQ.f (.inr b)) := by
  have e1 : (hP.concat hQ).f (.inr ⟨.inr b.1, b.2⟩) =
      RelIso.sumLexCongr (evConcat P Q Act.IsWrite).symm (RelIso.refl (idxLt C.length))
        ((lexAssoc (evLt P Act.IsWrite) (evLt Q Act.IsWrite) (idxLt C.length)).symm
        (Sum.inr (hQ.f (.inr b)))) := rfl
  rw [e1]
  rcases hQ.f (.inr b) with w₂ | c <;> rfl

theorem concat_f_P {s : Fin L.length ⊕ BW P} {w : GW P} (hs : hP.f s = .inl w) :
    (hP.concat hQ).f (cSrc s) = .inl ⟨.inl w.1, w.2⟩ := by
  rw [concat_f_src, hs]; rfl

theorem concat_f_M {s : Fin L.length ⊕ BW P} {m : Fin M.length} (hs : hP.f s = .inr m) :
    (hP.concat hQ).f (cSrc s) = Sum.map (cGWQ (P := P)) id (hQ.f (.inl m)) := by
  rw [concat_f_src, hs]
  change RelIso.sumLexCongr (evConcat P Q Act.IsWrite).symm (RelIso.refl (idxLt C.length))
        ((lexAssoc (evLt P Act.IsWrite) (evLt Q Act.IsWrite) (idxLt C.length)).symm
    (Sum.inr (hQ.f (.inl m)))) = _
  rcases hQ.f (.inl m) with w₂ | c <;> rfl

/-- Every source of `P · Q` comes from `P` or is a buffer write of `Q`. -/
theorem concat_src_cases (s : Fin L.length ⊕ BW (Pomset.concat P Q)) :
    (∃ s₀, s = cSrc s₀) ∨ ∃ b : BW Q, s = .inr ⟨.inr b.1, b.2⟩ := by
  rcases s with i | ⟨b | b, hb⟩
  · exact Or.inl ⟨.inl i, rfl⟩
  · exact Or.inl ⟨.inr ⟨b, hb⟩, rfl⟩
  · exact Or.inr ⟨⟨b, hb⟩, rfl⟩

theorem srcBelow_cSrc_inl {s₀ : Fin L.length ⊕ BW P} {x : P.E}
    (h : SrcBelow (cSrc (Q := Q) s₀) (.inl x)) : SrcBelow s₀ x := by
  rcases s₀ with i | b
  · trivial
  · exact h

theorem concat_incomparable {x y : (Pomset.concat P Q).E}
    (h : (Pomset.concat P Q).Incomparable x y) :
    (∃ a b, x = .inl a ∧ y = .inl b ∧ P.Incomparable a b) ∨
      ∃ a b, x = .inr a ∧ y = .inr b ∧ Q.Incomparable a b := by
  rcases x with a | a <;> rcases y with b | b
  · refine Or.inl ⟨a, b, rfl, rfl, ?_, ?_⟩
    · rintro (h' | h'); exacts [h.1 (Or.inl (congrArg _ h')), h.1 (Or.inr h')]
    · rintro (h' | h'); exacts [h.2 (Or.inl (congrArg _ h')), h.2 (Or.inr h')]
  · exact absurd (Or.inr trivial) h.1
  · exact absurd (Or.inr trivial) h.2
  · refine Or.inr ⟨a, b, rfl, rfl, ?_, ?_⟩
    · rintro (h' | h'); exacts [h.1 (Or.inl (congrArg _ h')), h.1 (Or.inr h')]
    · rintro (h' | h'); exacts [h.2 (Or.inl (congrArg _ h')), h.2 (Or.inr h')]

variable {hP hQ}

theorem Pairing.ForkInv.concat (tP : hP.ForkInv) (tQ : hQ.ForkInv) :
    (hP.concat hQ).ForkInv := by
  intro s a₂ a₃ hinc h₂ h₃
  rcases concat_incomparable hinc with ⟨x₂, x₃, rfl, rfl, hx⟩ | ⟨x₂, x₃, rfl, rfl, hx⟩
  · -- Both in `P`: the source comes from `P`.
    rcases concat_src_cases s with ⟨s₀, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨w, hw, l₂, l₃⟩ :=
        tP s₀ x₂ x₃ hx (srcBelow_cSrc_inl h₂) (srcBelow_cSrc_inl h₃)
      exact ⟨_, concat_f_P hP hQ hw, l₂, l₃⟩
    · exact h₂.elim
  · rcases concat_src_cases s with ⟨s₀, rfl⟩ | ⟨b, rfl⟩
    · rcases hs : hP.f s₀ with w | m
      · exact ⟨_, concat_f_P hP hQ hs, trivial, trivial⟩
      · obtain ⟨w, hw, l₂, l₃⟩ := tQ (.inl m) x₂ x₃ hx trivial trivial
        refine ⟨cGWQ w, ?_, l₂, l₃⟩
        rw [concat_f_M hP hQ hs, hw]; rfl
    · obtain ⟨w, hw, l₂, l₃⟩ := tQ (.inr b) x₂ x₃ hx h₂ h₃
      refine ⟨cGWQ w, ?_, l₂, l₃⟩
      rw [concat_f_Q hP hQ b, hw]; rfl

theorem Pairing.JoinInv.concat (tP : hP.JoinInv) (tQ : hQ.JoinInv) :
    (hP.concat hQ).JoinInv := by
  rintro ⟨b | b, hb⟩ a hinc
  · rcases a with a | a
    · obtain ⟨w, hw, hc⟩ := tP ⟨b, hb⟩ a
        ⟨fun h => hinc.1 (by rcases h with h | h; exacts [Or.inl (congrArg _ h), Or.inr h]),
          fun h => hinc.2 (by rcases h with h | h; exacts [Or.inl (congrArg _ h), Or.inr h])⟩
      refine ⟨_, concat_f_P hP hQ (s := .inr ⟨b, hb⟩) hw, ?_⟩
      rintro (c | c) hbc hac
      · exact hc c hbc hac
      · trivial
    · exact absurd (Or.inr trivial) hinc.1
  · rcases a with a | a
    · exact absurd (Or.inr trivial) hinc.2
    · obtain ⟨w, hw, hc⟩ := tQ ⟨b, hb⟩ a
        ⟨fun h => hinc.1 (by rcases h with h | h; exacts [Or.inl (congrArg _ h), Or.inr h]),
          fun h => hinc.2 (by rcases h with h | h; exacts [Or.inl (congrArg _ h), Or.inr h])⟩
      refine ⟨cGWQ w, by rw [concat_f_Q hP hQ ⟨b, hb⟩, hw]; rfl, ?_⟩
      rintro (c | c) hbc hac
      · exact hbc.elim
      · exact hc c hbc hac

theorem Pairing.CompInv.concat (tP : hP.CompInv) (tQ : hQ.CompInv) :
    (hP.concat hQ).CompInv := by
  intro s w hw x hx
  rcases concat_src_cases s with ⟨s₀, rfl⟩ | ⟨b, rfl⟩
  · rcases hs : hP.f s₀ with w₀ | m
    · rw [concat_f_P hP hQ hs, Sum.inl.injEq] at hw
      subst hw
      rcases x with x | x
      · exact (tP s₀ w₀ hs x (srcBelow_cSrc_inl hx)).concat_inl
      · exact Or.inr (Or.inl trivial)
    · rw [concat_f_M hP hQ hs] at hw
      rcases h2 : hQ.f (.inl m) with w₂ | c <;> rw [h2] at hw
      · simp only [Sum.map_inl, Sum.inl.injEq] at hw
        subst hw
        rcases x with x | x
        · exact Or.inr (Or.inr trivial)
        · exact (tQ (.inl m) w₂ h2 x trivial).concat_inr
      · simp at hw
  · rw [concat_f_Q hP hQ b] at hw
    rcases h2 : hQ.f (.inr b) with w₂ | c <;> rw [h2] at hw
    · simp only [Sum.map_inl, Sum.inl.injEq] at hw
      subst hw
      rcases x with x | x
      · exact hx.elim
      · exact (tQ (.inr b) w₂ h2 x hx).concat_inr
    · simp at hw

end Concat

/-! ## `par` -/

section Par

variable {P Q : TPomset Loc Val} {hP : Pairing P [] []} {hQ : Pairing Q [] []}

theorem par_f_inl (b : BW P) :
    (hP.par hQ).f (.inr ⟨.inl b.1, b.2⟩) = .inl ⟨.inl (hP.closed b).1, (hP.closed b).2⟩ := rfl

theorem par_f_inr (b : BW Q) :
    (hP.par hQ).f (.inr ⟨.inr b.1, b.2⟩) = .inl ⟨.inr (hQ.closed b).1, (hQ.closed b).2⟩ := rfl

theorem par_incomparable_inl {x y : P.E} (h : (Pomset.par P Q).Incomparable (.inl x) (.inl y)) :
    P.Incomparable x y :=
  ⟨fun h' => h.1 (by rcases h' with h' | h'; exacts [Or.inl (congrArg _ h'), Or.inr h']),
    fun h' => h.2 (by rcases h' with h' | h'; exacts [Or.inl (congrArg _ h'), Or.inr h'])⟩

theorem par_incomparable_inr {x y : Q.E} (h : (Pomset.par P Q).Incomparable (.inr x) (.inr y)) :
    Q.Incomparable x y :=
  ⟨fun h' => h.1 (by rcases h' with h' | h'; exacts [Or.inl (congrArg _ h'), Or.inr h']),
    fun h' => h.2 (by rcases h' with h' | h'; exacts [Or.inl (congrArg _ h'), Or.inr h'])⟩

theorem comparable_par_inl {x y : P.E} (h : Comparable P x y) :
    Comparable (Pomset.par P Q) (.inl x) (.inl y) := by
  rcases h with h | h | h
  exacts [Or.inl (congrArg _ h), Or.inr (Or.inl h), Or.inr (Or.inr h)]

theorem comparable_par_inr {x y : Q.E} (h : Comparable Q x y) :
    Comparable (Pomset.par P Q) (.inr x) (.inr y) := by
  rcases h with h | h | h
  exacts [Or.inl (congrArg _ h), Or.inr (Or.inl h), Or.inr (Or.inr h)]

theorem Pairing.ForkInv.par (tP : hP.ForkInv) (tQ : hQ.ForkInv) : (hP.par hQ).ForkInv := by
  rintro (i | ⟨b | b, hb⟩) a₂ a₃ hinc h₂ h₃
  · exact isEmptyElim i
  · rcases a₂ with a₂ | a₂ <;> rcases a₃ with a₃ | a₃ <;> try exact (h₂.elim : False).elim
    all_goals try exact (h₃.elim : False).elim
    obtain ⟨w, hw, l₂, l₃⟩ := tP (.inr ⟨b, hb⟩) a₂ a₃ (par_incomparable_inl hinc) h₂ h₃
    rw [hP.f_inr, Sum.inl.injEq] at hw
    subst hw
    exact ⟨_, par_f_inl ⟨b, hb⟩, l₂, l₃⟩
  · rcases a₂ with a₂ | a₂ <;> rcases a₃ with a₃ | a₃ <;> try exact (h₂.elim : False).elim
    all_goals try exact (h₃.elim : False).elim
    obtain ⟨w, hw, l₂, l₃⟩ := tQ (.inr ⟨b, hb⟩) a₂ a₃ (par_incomparable_inr hinc) h₂ h₃
    rw [hQ.f_inr, Sum.inl.injEq] at hw
    subst hw
    exact ⟨_, par_f_inr ⟨b, hb⟩, l₂, l₃⟩

theorem Pairing.JoinInv.par (tP : hP.JoinInv) (tQ : hQ.JoinInv) : (hP.par hQ).JoinInv := by
  rintro ⟨b | b, hb⟩ a hinc
  · refine ⟨_, par_f_inl ⟨b, hb⟩, ?_⟩
    rcases a with a | a
    · obtain ⟨w, hw, hc⟩ := tP ⟨b, hb⟩ a (par_incomparable_inl hinc)
      rw [hP.f_inr, Sum.inl.injEq] at hw
      subst hw
      rintro (c | c) hbc hac
      · exact hc c hbc hac
      · exact hbc.elim
    · rintro (c | c) hbc hac
      · exact hac.elim
      · exact hbc.elim
  · refine ⟨_, par_f_inr ⟨b, hb⟩, ?_⟩
    rcases a with a | a
    · rintro (c | c) hbc hac
      · exact hbc.elim
      · exact hac.elim
    · obtain ⟨w, hw, hc⟩ := tQ ⟨b, hb⟩ a (par_incomparable_inr hinc)
      rw [hQ.f_inr, Sum.inl.injEq] at hw
      subst hw
      rintro (c | c) hbc hac
      · exact hbc.elim
      · exact hc c hbc hac

theorem Pairing.CompInv.par (tP : hP.CompInv) (tQ : hQ.CompInv) : (hP.par hQ).CompInv := by
  rintro (i | ⟨b | b, hb⟩) w hw x hx
  · exact isEmptyElim i
  · rw [par_f_inl ⟨b, hb⟩, Sum.inl.injEq] at hw
    subst hw
    rcases x with x | x
    · exact comparable_par_inl (tP (.inr ⟨b, hb⟩) _ (hP.f_inr _) x hx)
    · exact hx.elim
  · rw [par_f_inr ⟨b, hb⟩, Sum.inl.injEq] at hw
    subst hw
    rcases x with x | x
    · exact hx.elim
    · exact comparable_par_inr (tQ (.inr ⟨b, hb⟩) _ (hQ.f_inr _) x hx)

end Par

/-! ## The three invariants -/

theorem forkInv : PairingInv (Loc := Loc) (Val := Val) Pairing.ForkInv where
  single _ _ _ := fun _ x y hinc => absurd hinc (not_incomparable_single _ x y)
  bufWrite _ _ _ := fun _ x y hinc => absurd hinc (not_incomparable_single _ x y)
  flush L₁ _ := fun _ x y hinc => absurd hinc (not_incomparable_buf L₁ x y)
  ofIso e _ h := h.ofIso e
  concat h₁ h₂ := h₁.concat h₂
  par h₁ h₂ := h₁.par h₂

theorem joinInv : PairingInv (Loc := Loc) (Val := Val) Pairing.JoinInv where
  single _ _ _ := fun b a hinc => absurd hinc (not_incomparable_single _ b.1 a)
  bufWrite _ _ _ := fun b a hinc => absurd hinc (not_incomparable_single _ b.1 a)
  flush L₁ _ := fun b a hinc => absurd hinc (not_incomparable_buf L₁ b.1 a)
  ofIso e _ h := h.ofIso e
  concat h₁ h₂ := h₁.concat h₂
  par h₁ h₂ := h₁.par h₂

theorem compInv : PairingInv (Loc := Loc) (Val := Val) Pairing.CompInv where
  single hw _ _ := fun _ w _ => absurd w.2 hw
  bufWrite _ _ _ := fun _ w _ => absurd w.2 id
  flush L₁ _ := fun _ w _ x _ => comparable_buf L₁ w.1 x
  ofIso e _ h := h.ofIso e
  concat h₁ h₂ := h₁.concat h₂
  par h₁ h₂ := h₁.par h₂

/-! ## The flushes of `ω` -/

section Omega

variable [DecidableEq Loc] {p : Cmd Loc Val} {P : TPomset Loc Val} (h : P ∈ p.ptso)
  (hf : Finite P.E) (ω : Balancing P)

include h hf in
/-- For a finite `P ∈ P_TSO(p)`, `ω` agrees with a closed pairing satisfying the
three invariants. -/
theorem exists_flushed_pairing :
    ∃ g : Pairing P [] [], g.ForkInv ∧ g.JoinInv ∧ g.CompInv ∧
      ∀ b : BW P, g.f (.inr b) = .inl (ω.toIso.toEquiv b) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := inv_ptso (forkInv.and (joinInv.and compInv)) p h hf
  refine ⟨g, h₁, h₂, h₃, fun b => ?_⟩
  have hu := balancing_unique p h hf ω g.balancing
  rw [g.f_inr, hu]
  rfl

include h hf in
/-- A buffer write below two incomparable events is flushed below both. -/
theorem omega_forkFlushed (b : BW P) (a₂ a₃ : P.E) (h₂ : P.lt b.1 a₂) (h₃ : P.lt b.1 a₃)
    (hinc : P.Incomparable a₂ a₃) :
    P.lt (ω.toIso.toEquiv b).1 a₂ ∧ P.lt (ω.toIso.toEquiv b).1 a₃ := by
  obtain ⟨g, hF, -, -, hg⟩ := exists_flushed_pairing h hf ω
  obtain ⟨w, hw, l₂, l₃⟩ := hF (.inr b) a₂ a₃ hinc h₂ h₃
  rw [hg] at hw
  have hw' : (ω.toIso.toEquiv b).1 = w.1 := congrArg Subtype.val (Sum.inl.inj hw)
  rw [hw']
  exact ⟨l₂, l₃⟩

include h hf in
/-- A buffer write `b ∥ a` is flushed below every event above both. -/
theorem omega_joinFlushed (b : BW P) (a c : P.E) (hinc : P.Incomparable b.1 a)
    (hbc : P.lt b.1 c) (hac : P.lt a c) : P.lt (ω.toIso.toEquiv b).1 c := by
  obtain ⟨g, -, hJ, -, hg⟩ := exists_flushed_pairing h hf ω
  obtain ⟨w, hw, hc⟩ := hJ b a hinc
  rw [hg] at hw
  have hw' : (ω.toIso.toEquiv b).1 = w.1 := congrArg Subtype.val (Sum.inl.inj hw)
  rw [hw']
  exact hc c hbc hac

include h hf in
/-- The flush of a buffer write is comparable with every event above the write. -/
theorem omega_comparable (b : BW P) (e : P.E) (hbe : P.lt b.1 e) :
    Comparable P (ω.toIso.toEquiv b).1 e := by
  obtain ⟨g, -, -, hC, hg⟩ := exists_flushed_pairing h hf ω
  exact hC (.inr b) _ (hg b) e hbe

end Omega

end Silmaril.Proofs.Semantics.SparcTso.Unbuffer
