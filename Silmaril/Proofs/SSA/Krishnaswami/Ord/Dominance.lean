module

public import Silmaril.SSA.Krishnaswami.Ord.Dominance.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Dominance.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

theorem proof_exists_enum : (N : Ctx S) → (q : ∀ ⦃A : S.Ty⦄, Var N A → Prop) →
    ∃ (C : Ctx S) (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var N A),
      (∀ ⦃A : S.Ty⦄ (c c' : Var C A), ch c = ch c' → c = c') ∧
      (∀ ⦃A : S.Ty⦄ (c : Var C A), q (ch c)) ∧
      (∀ ⦃A : S.Ty⦄ (x : Var N A), q x → ∃ c : Var C A, ch c = x)
  | [], _ => by
      refine ⟨[], fun _ c => c, ?_, ?_, ?_⟩ <;> intro A c <;> cases c
  | B :: N, q => by
      obtain ⟨C, ch, hinj, hq, hsurj⟩ := proof_exists_enum N fun _ x => q (.s x)
      by_cases hz : q (Var.z : Var (B :: N) B)
      · refine ⟨B :: C, fun _ c => match c with
          | .z => .z
          | .s c => .s (ch c), ?_, ?_, ?_⟩
        · intro A c c' h
          cases c with
          | z =>
            cases c' with
            | z => rfl
            | s c' => cases h
          | s c =>
            cases c' with
            | z => cases h
            | s c' => exact congrArg Var.s (hinj c c' (Var.s.inj h))
        · intro A c
          cases c with
          | z => exact hz
          | s c => exact hq c
        · intro A x hx
          cases x with
          | z => exact ⟨.z, rfl⟩
          | s x =>
            obtain ⟨c, rfl⟩ := hsurj x hx
            exact ⟨.s c, rfl⟩
      · refine ⟨C, fun _ c => .s (ch c), ?_, ?_, ?_⟩
        · intro A c c' h
          exact hinj c c' (Var.s.inj h)
        · intro A c
          exact hq c
        · intro A x hx
          cases x with
          | z => exact absurd hx hz
          | s x =>
            obtain ⟨c, rfl⟩ := hsurj x hx
            exact ⟨c, rfl⟩

namespace Iface

variable {Γ L : Ctx S} (P : Iface S Γ L)

theorem proof_names_scopeName (n : P.Node) {Γs : Ctx S} (ν : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) :
    names (P.scopeName n ν) = names ν ∪ P.flow.bound n := by
  ext ⟨A, v⟩
  constructor
  · intro h
    obtain ⟨x, hx⟩ := mem_names.1 h
    rcases Var.ext_cases (P.bnd n) x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · simp only [scopeName, Var.extSplit_extL] at hx
      rcases Var.app_cases (ent n) y with ⟨e, rfl⟩ | ⟨z, rfl⟩
      · rw [Var.appCases_appL] at hx
        exact .inr (.inr ⟨e, hx⟩)
      · rw [Var.appCases_appR] at hx
        exact .inl ⟨z, hx⟩
    · simp only [scopeName, Var.extSplit_extR] at hx
      exact .inr (.inl ⟨y, hx⟩)
  · intro h
    have h' : (∃ x : Var Γs A, ν x = v) ∨ (∃ y : Var (P.bnd n) A, GVar.bnd n y = v) ∨
        ∃ e : Var (ent n) A, P.entName n e = v := h
    rcases h' with ⟨x, hx⟩ | ⟨y, hy⟩ | ⟨e, he⟩
    · refine ⟨Var.extL (Var.appR (ent n) x), ?_⟩
      change P.scopeName n ν _ = v
      simpa only [scopeName, Var.extSplit_extL, Var.appCases_appR] using hx
    · refine ⟨Var.extR y, ?_⟩
      change P.scopeName n ν _ = v
      simpa only [scopeName, Var.extSplit_extR] using hy
    · refine ⟨Var.extL (Var.appL e), ?_⟩
      change P.scopeName n ν _ = v
      simpa only [scopeName, Var.extSplit_extL, Var.appCases_appL] using he

theorem proof_names_labName {Ks : Ctx S} (C : Ctx S) (ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A)
    (κ : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A) :
    names (P.labName C ch κ) = names κ ∪ names fun _ c => (GLab.blk (ch c) : P.LabName _) := by
  ext ⟨A, w⟩
  constructor
  · intro h
    obtain ⟨x, hx⟩ := mem_names.1 h
    rcases Var.app_cases C x with ⟨c, rfl⟩ | ⟨k, rfl⟩
    · simp only [labName, Var.appCases_appL] at hx
      exact .inr ⟨c, hx⟩
    · simp only [labName, Var.appCases_appR] at hx
      exact .inl ⟨k, hx⟩
  · intro h
    have h' : (∃ k : Var Ks A, κ k = w) ∨ ∃ c : Var C A, GLab.blk (ch c) = w := h
    rcases h' with ⟨k, hk⟩ | ⟨c, hc⟩
    · refine ⟨Var.appR C k, ?_⟩
      change P.labName C ch κ _ = w
      simpa only [labName, Var.appCases_appR] using hk
    · refine ⟨Var.appL c, ?_⟩
      change P.labName C ch κ _ = w
      simpa only [labName, Var.appCases_appL] using hc

variable (keep : Lab P.N → Prop)

variable (par : P.KLab keep → Option (P.KLab keep))

variable {P keep par}

theorem proof_names_children {n : Option (P.KLab keep)} {C : Ctx S}
    {ch : ∀ ⦃A : S.Ty⦄, Var C A → Var P.N A} (hk : ∀ ⦃A : S.Ty⦄ (c : Var C A), keep ⟨A, ch c⟩)
    (hpar : ∀ ⦃A : S.Ty⦄ (c : Var C A), par ⟨⟨A, ch c⟩, hk c⟩ = n)
    (hsurj : ∀ b : P.KLab keep, par b = n → ∃ c : Var C b.1.1, ch c = b.1.2) :
    (names fun _ c => (GLab.blk (ch c) : P.LabName _)) = (P.flowOn keep).lab '' {c | par c = n} := by
  ext ⟨A, w⟩
  constructor
  · intro h
    obtain ⟨c, hc⟩ := mem_names.1 h
    subst hc
    exact ⟨⟨⟨A, ch c⟩, hk c⟩, hpar c, rfl⟩
  · rintro ⟨⟨⟨B, ℓ⟩, hb⟩, hpb, heq⟩
    obtain ⟨c, hc⟩ : ∃ c : Var C B, ch c = ℓ := hsurj _ hpb
    subst hc
    cases heq
    exact ⟨c, rfl⟩

theorem Der.proof_scoped {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A} {Ks : Ctx S}
    {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) : (P.flowOn keep).Scoped par n (names νΓ) (names νK) := by
  induction d with
  | @dom Γs νΓ Ks νK n C ch hk hpar hinj hsurj ρ hρ κ hκ sub ih =>
    have hK : names (P.labName C ch νK) = names νK ∪ (P.flowOn keep).lab '' {c | par c = n} := by
      rw [proof_names_labName, proof_names_children hk hpar hsurj]
    refine .dom ?_ ?_ ?_
    · rintro ⟨A, v⟩ h
      obtain ⟨x, hx⟩ := mem_names.1 h
      exact ⟨ρ x, (hρ x).trans hx⟩
    · rw [← hK]
      rintro ⟨A, w⟩ h
      obtain ⟨x, hx⟩ := mem_names.1 h
      exact ⟨κ x, (hκ x).trans hx⟩
    · rintro ⟨⟨B, ℓ⟩, hb⟩ hpb
      obtain ⟨c, hc⟩ : ∃ c : Var C B, ch c = ℓ := hsurj _ hpb
      subst hc
      have := ih c
      rw [proof_names_scopeName, hK] at this
      exact this

theorem proof_exists_der (h : (P.flowOn keep).IsDer par) :
    Nonempty (P.Der keep par Γ P.inpName L P.exitName none) := by
  have wf : WellFounded fun m n : Option (P.KLab keep) => SAnc par n m :=
    haveI : IsTrans (Option (P.KLab keep)) fun m n => SAnc par n m :=
      ⟨fun _ _ _ h₁ h₂ => h₂.trans h₁⟩
    haveI : Std.Irrefl fun m n : Option (P.KLab keep) => SAnc par n m := ⟨h.rooted.sanc_irrefl⟩
    Finite.wellFounded_of_trans_of_irrefl _
  have key : ∀ n : Option (P.KLab keep), ∀ (Γs : Ctx S)
      (νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A) (Ks : Ctx S)
      (νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A),
      (P.flowOn keep).scope par n ⊆ names νΓ →
      {y | y ∈ (P.flowOn keep).exit ∨ ∃ c, (P.flowOn keep).lab c = y ∧ SAnc par (par c) n} ⊆
        names νK →
      Nonempty (P.Der keep par Γs νΓ Ks νK n) := by
    intro n
    induction n using wf.induction with
    | _ n ih =>
      intro Γs νΓ Ks νK hΓ hK
      obtain ⟨C, ch, hinj, hq, hsurj'⟩ := proof_exists_enum P.N
        fun A x => ∃ hk : keep ⟨A, x⟩, par ⟨⟨A, x⟩, hk⟩ = n
      have hk : ∀ ⦃A : S.Ty⦄ (c : Var C A), keep ⟨A, ch c⟩ := fun A c => (hq c).1
      have hpar : ∀ ⦃A : S.Ty⦄ (c : Var C A), par ⟨⟨A, ch c⟩, hk c⟩ = n := fun A c => (hq c).2
      have hsurj : ∀ b : P.KLab keep, par b = n → ∃ c : Var C b.1.1, ch c = b.1.2 :=
        fun b hb => hsurj' b.1.2 ⟨b.2, hb⟩
      have hK' : names (P.labName C ch νK) =
          names νK ∪ (P.flowOn keep).lab '' {c | par c = n} := by
        rw [proof_names_labName, proof_names_children hk hpar hsurj]
      have hρ : ∀ ⦃A : S.Ty⦄ (x : Var (P.use (n.map Subtype.val)) A),
          ∃ y : Var Γs A, νΓ y = P.useName _ x :=
        fun A x => hΓ (h.scope n (show (⟨A, P.useName _ x⟩ : (A : S.Ty) × P.VarName A) ∈
            names (P.useName (n.map Subtype.val)) from ⟨x, rfl⟩))
      have hκ : ∀ ⦃A : S.Ty⦄ (x : Var (P.jmp (n.map Subtype.val)) A),
          ∃ y : Var (C ++ Ks) A, P.labName C ch νK y = P.jmpName _ x := by
        intro A x
        have hmem : (⟨A, P.jmpName _ x⟩ : (A : S.Ty) × P.LabName A) ∈ names (P.labName C ch νK) := by
          rw [hK']
          rcases h.jump n (show (⟨A, P.jmpName _ x⟩ : (A : S.Ty) × P.LabName A) ∈
              names (P.jmpName (n.map Subtype.val)) from ⟨x, rfl⟩) with hy | ⟨c, hc, hanc⟩
          · exact .inl (hK (.inl hy))
          · rcases hanc.eq_or_sanc with he | hs
            · exact .inr ⟨c, he, hc⟩
            · exact .inl (hK (.inr ⟨c, hc, hs⟩))
        exact hmem
      choose ρ hρ using hρ
      choose κ hκ using hκ
      have hsub : ∀ ⦃A : S.Ty⦄ (c : Var C A),
          Nonempty (P.Der keep par (ext (ent (n.map Subtype.val) ++ Γs) (P.bnd (n.map Subtype.val)))
            (P.scopeName (n.map Subtype.val) νΓ) (C ++ Ks) (P.labName C ch νK)
            (some ⟨⟨A, ch c⟩, hk c⟩)) := by
        intro A c
        refine ih _ (show SAnc par n (some ⟨⟨A, ch c⟩, hk c⟩) from hpar c ▸ Anc.refl _) _ _ _ _ ?_ ?_
        · rw [proof_names_scopeName]
          rintro x (hx | ⟨a, ha, hx⟩)
          · exact .inl (hΓ (.inl hx))
          · have ha' : Anc par a n := hpar c ▸ ha
            rcases ha'.eq_or_sanc with rfl | hs
            · exact .inr hx
            · exact .inl (hΓ (.inr ⟨a, hs, hx⟩))
        · rw [hK']
          rintro y (hy | ⟨c', hc', hanc⟩)
          · exact .inl (hK (.inl hy))
          · have hanc' : Anc par (par c') n := hpar c ▸ hanc
            rcases hanc'.eq_or_sanc with he | hs
            · exact .inr ⟨c', he, hc'⟩
            · exact .inl (hK (.inr ⟨c', hc', hs⟩))
      exact ⟨.dom n C ch hk hpar hinj hsurj ρ hρ κ hκ fun A c => (hsub c).some⟩
  refine key none _ _ _ _ ?_ ?_
  · rintro x (hx | ⟨a, ha, -⟩)
    · exact hx
    · exact ha.elim
  · rintro y (hy | ⟨c, -, hc⟩)
    · exact hy
    · exact hc.elim

theorem proof_derives_iff : P.Derives keep par ↔ (P.flowOn keep).IsDer par :=
  ⟨fun ⟨hroot, ⟨d⟩⟩ => Flow.Derives.isDer ⟨hroot, d.proof_scoped⟩,
    fun h => ⟨h.rooted, proof_exists_der h⟩⟩

theorem Derives.proof_use_sdom (h : P.Derives keep par) (n : Option (P.KLab keep)) {A : S.Ty}
    (x : Var (P.use (n.map Subtype.val)) A) :
    (∃ y : Var Γ A, P.useName _ x = .inp y) ∨
      ∃ p : Option (P.KLab keep), (P.flowOn keep).SDom p n ∧
        ((∃ y : Var (P.bnd (p.map Subtype.val)) A, P.useName _ x = .bnd _ y) ∨
          ∃ e : Var (ent (p.map Subtype.val)) A, P.useName _ x = P.entName _ e) := by
  rcases (proof_derives_iff.1 h).use_sdom
    (show (⟨A, P.useName _ x⟩ : (A : S.Ty) × P.VarName A) ∈
      names (P.useName (n.map Subtype.val)) from ⟨x, rfl⟩) with ⟨y, hy⟩ | ⟨p, hp, hb⟩
  · exact .inl ⟨y, hy.symm⟩
  · refine .inr ⟨p, hp, ?_⟩
    rcases hb with ⟨y, hy⟩ | ⟨e, he⟩
    · exact .inl ⟨y, hy.symm⟩
    · exact .inr ⟨e, he.symm⟩

end Iface

end SSA.Ord
