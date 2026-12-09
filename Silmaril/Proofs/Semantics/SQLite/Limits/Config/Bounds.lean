module

public import Silmaril.Semantics.SQLite.Limits.Config.Defs
public import Silmaril.Semantics.SQLite.Limits.Thms

public section

namespace Silmaril.SQLite.Limits.Proofs

private theorem checkMetric_to_checkEffective {m : Option Nat} {bound : Nat}
    {pol : ZeroPolicy}
    (h : checkMetric m bound = true) :
    checkEffective m (effectiveBound pol bound) = true := by
  cases m with
  | none =>
    cases pol <;> cases bound <;> simp [checkEffective, effectiveBound]
  | some n =>
    simp [checkMetric] at h
    cases pol with
    | zeroIsLiteral => simp [effectiveBound, checkEffective]; exact h
    | zeroDisables =>
      cases bound with
      | zero => simp [effectiveBound, checkEffective]
      | succ k => simp [effectiveBound, checkEffective]; exact h

theorem WithinLimits.toEffective {m : FragmentMetrics} {p : LimitProfile}
    (h : WithinLimits m p) : EffectiveWithinLimits m p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨checkMetric_to_checkEffective h1,
         checkMetric_to_checkEffective h2,
         h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem checkEffective_to_checkMetric {m : Option Nat} {bound : Nat}
    (hpos : 0 < bound)
    (h : checkEffective m (effectiveBound .zeroDisables bound) = true) :
    checkMetric m bound = true := by
  cases m with
  | none => simp [checkMetric]
  | some n =>
    cases bound with
    | zero => omega
    | succ k =>
      simp [effectiveBound, checkEffective] at h
      simp [checkMetric]
      exact h

theorem effectiveWithinLimits_iff_of_pos {m : FragmentMetrics} {p : LimitProfile}
    (h_expr : 0 < p.exprDepth) (h_comp : 0 < p.compoundSelect) :
    EffectiveWithinLimits m p ↔ WithinLimits m p := by
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨checkEffective_to_checkMetric h_expr h1,
           checkEffective_to_checkMetric h_comp h2,
           h3, h4, h5, h6, h7, h8, h9, h10⟩
  · exact WithinLimits.toEffective

private theorem effectiveField_checkEffective_mono
    {m : Option Nat} {wider_val stricter_val : Nat}
    (hrel : effectiveFieldRelaxes wider_val stricter_val)
    (h : checkEffective m (effectiveBound .zeroDisables stricter_val) = true) :
    checkEffective m (effectiveBound .zeroDisables wider_val) = true := by
  obtain ⟨h_zero, h_pos⟩ := hrel
  cases m with
  | none =>
    cases wider_val <;> simp [effectiveBound, checkEffective]
  | some n =>
    cases stricter_val with
    | zero =>
      -- stricter = 0 (unlimited) → wider must be 0 (unlimited)
      have := h_zero rfl; subst this
      simp [effectiveBound, checkEffective]
    | succ k =>
      -- stricter > 0
      simp [effectiveBound, checkEffective] at h
      have hp := h_pos (by omega)
      cases hp with
      | inl hle =>
        cases wider_val with
        | zero => simp [effectiveBound, checkEffective]
        | succ j =>
          simp [effectiveBound, checkEffective]; omega
      | inr hw0 =>
        subst hw0; simp [effectiveBound, checkEffective]

private theorem checkMetric_mono' {m : Option Nat} {a b : Nat}
    (hab : a ≤ b) (h : checkMetric m a = true) : checkMetric m b = true := by
  cases m with
  | none => simp [checkMetric]
  | some n => simp [checkMetric] at h ⊢; exact Nat.le_trans h hab

theorem EffectiveWithinLimits.mono {m : FragmentMetrics}
    {stricter wider : LimitProfile}
    (h : EffectiveWithinLimits m stricter)
    -- The two 0-disabled AST-checked fields
    (h_expr : effectiveFieldRelaxes wider.exprDepth stricter.exprDepth)
    (h_comp : effectiveFieldRelaxes wider.compoundSelect stricter.compoundSelect)
    -- The 8 zeroIsLiteral AST-checked fields (plain ≤)
    (h_func : stricter.functionArg ≤ wider.functionArg)
    (h_join : stricter.hard.joinTableCap ≤ wider.hard.joinTableCap)
    (h_var : stricter.variableNumber ≤ wider.variableNumber)
    (h_col : stricter.column ≤ wider.column) :
    EffectiveWithinLimits m wider := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨effectiveField_checkEffective_mono h_expr h1,
         effectiveField_checkEffective_mono h_comp h2,
         checkMetric_mono' h_func h3,
         checkMetric_mono' h_join h4,
         checkMetric_mono' h_var h5,
         checkMetric_mono' h_col h6,
         checkMetric_mono' h_col h7,
         checkMetric_mono' h_col h8,
         checkMetric_mono' h_col h9,
         checkMetric_mono' h_col h10⟩

private theorem checkSemanticBound_mono {m : Option Nat} {a b : WithTop ℕ}
    (hab : a ≤ b) (h : checkSemanticBound m a = true) :
    checkSemanticBound m b = true := by
  cases m with
  | none =>
    -- none metric always passes regardless of bound
    cases b with
    | top => rfl
    | coe _ => rfl
  | some n =>
    cases b with
    | top =>
      -- ⊤ bound always passes
      rfl
    | coe b' =>
      cases a with
      | top =>
        -- ⊤ ≤ ↑b' is impossible
        exact absurd hab (not_le.mpr (WithTop.coe_lt_top b'))
      | coe a' =>
        simp only [checkSemanticBound, decide_eq_true_eq] at h ⊢
        have hab' : a' ≤ b' := by exact_mod_cast hab
        exact le_trans h hab'

theorem SemanticWithinLimits.mono {m : FragmentMetrics} {t s : SemanticProfile}
    (h : SemanticWithinLimits m t) (rel : s.Relaxes t) :
    SemanticWithinLimits m s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨checkSemanticBound_mono rel.exprDepth h1,
         checkSemanticBound_mono rel.compoundSelect h2,
         checkMetric_mono' rel.functionArg h3,
         checkMetric_mono' rel.joinTableCap h4,
         checkMetric_mono' rel.variableNumber h5,
         checkMetric_mono' rel.column h6,
         checkMetric_mono' rel.column h7,
         checkMetric_mono' rel.column h8,
         checkMetric_mono' rel.column h9,
         checkMetric_mono' rel.column h10⟩

private theorem checkSemanticBound_compileEncode (metric : Option Nat) (n : ℕ) :
    checkSemanticBound metric (compileEncode n)
    = checkEffective metric (effectiveBound .zeroDisables n) := by
  cases n with
  | zero =>
    -- compileEncode 0 = ⊤ = none, effectiveBound .zeroDisables 0 = none
    simp only [compileEncode, effectiveBound, ite_true]
    cases metric with
    | none => rfl
    | some _ => rfl
  | succ k =>
    -- compileEncode (k+1) = some (k+1), effectiveBound (k+1) = some (k+1)
    simp only [compileEncode, effectiveBound, Nat.succ_ne_zero, ite_false]
    cases metric with
    | none => rfl
    | some _ => rfl

theorem semanticWithinLimits_iff_effective (m : FragmentMetrics)
    (p : LimitProfile) :
    SemanticWithinLimits m p.toSemantic ↔ EffectiveWithinLimits m p := by
  unfold SemanticWithinLimits EffectiveWithinLimits
  dsimp only [LimitProfile.toSemantic]
  simp only [checkSemanticBound_compileEncode]

theorem exprDepthLimitRequest_valid {compileMax : ℕ} {s : SemanticProfile}
    (h : ExprDepthValid compileMax s) (req : Option ℕ) :
    ExprDepthValid compileMax (exprDepthLimitRequest compileMax s req) := by
  cases compileMax with
  | zero => exact h
  | succ n =>
    cases req with
    | none => exact h
    | some v => exact exprDepthLimitRequest_le_compileMax (Nat.succ_pos n) s

theorem compileEncode_decode_eq_iff (v : WithTop ℕ) :
    compileEncode (compileDecode v) = v ↔ IsCompileImage v := by
  constructor
  · intro h; cases v with
    | top => exact Or.inl rfl
    | coe n => cases n with
      | zero => simp [compileDecode, compileEncode] at h
      | succ k => exact Or.inr ⟨k+1, Nat.succ_pos k, rfl⟩
  · intro h; rcases h with rfl | ⟨n, hn, rfl⟩
    · exact compileEncode_decode_top
    · exact compileEncode_decode_pos hn

theorem SourceAdmissible_meet {sb : SourceBounds} {a b : LimitProfile}
    (ha : a.SourceAdmissible sb) (hb : b.SourceAdmissible sb) :
    (min a b).SourceAdmissible sb := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12⟩ := hb
  show (LimitProfile.meet a b).SourceAdmissible sb
  exact ⟨Nat.le_min_of_le_of_le ha1 hb1,       -- lengthMin ≤ min(len)
         Nat.le_min_of_le_of_le ha2 hb2,       -- sqlLengthMin ≤ min(sqlLen)
         Nat.le_trans (Nat.min_le_left ..) ha3, -- min(col) ≤ columnMax
         Nat.le_min_of_le_of_le ha4 hb4,       -- compoundSelectMin ≤ min(cs)
         Nat.le_min_of_le_of_le ha5 hb5,       -- vdbeOpMin ≤ min(vdbe)
         Nat.le_trans (Nat.min_le_left ..) ha6, -- min(func) ≤ functionArgMax
         Nat.le_trans (Nat.min_le_left ..) ha7, -- min(att) ≤ attachedMax
         Nat.le_min_of_le_of_le ha8 hb8,       -- likePatternLengthMin ≤ min(like)
         Nat.le_min_of_le_of_le ha9 hb9,       -- variableNumberMin ≤ min(var)
         Nat.le_min_of_le_of_le ha10 hb10,     -- triggerDepthMin ≤ min(trig)
         Nat.le_trans (Nat.min_le_left ..) ha11, -- min(wt) ≤ workerThreadsMax
         Nat.le_min_of_le_of_le               -- cross-field: min(sql) ≤ min(len)
           (Nat.le_trans (Nat.min_le_left ..) ha12)
           (Nat.le_trans (Nat.min_le_right ..) hb12)⟩

theorem SourceAdmissible_join {sb : SourceBounds} {a b : LimitProfile}
    (ha : a.SourceAdmissible sb) (hb : b.SourceAdmissible sb) :
    (max a b).SourceAdmissible sb := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12⟩ := hb
  show (LimitProfile.join a b).SourceAdmissible sb
  exact ⟨Nat.le_trans ha1 (Nat.le_max_left ..),   -- lengthMin ≤ max(len)
         Nat.le_trans ha2 (Nat.le_max_left ..),   -- sqlLengthMin ≤ max(sqlLen)
         Nat.max_le_of_le_of_le ha3 hb3,         -- max(col) ≤ columnMax
         Nat.le_trans ha4 (Nat.le_max_left ..),   -- compoundSelectMin ≤ max(cs)
         Nat.le_trans ha5 (Nat.le_max_left ..),   -- vdbeOpMin ≤ max(vdbe)
         Nat.max_le_of_le_of_le ha6 hb6,         -- max(func) ≤ functionArgMax
         Nat.max_le_of_le_of_le ha7 hb7,         -- max(att) ≤ attachedMax
         Nat.le_trans ha8 (Nat.le_max_left ..),   -- likePatternLengthMin ≤ max(like)
         Nat.le_trans ha9 (Nat.le_max_left ..),   -- variableNumberMin ≤ max(var)
         Nat.le_trans ha10 (Nat.le_max_left ..),  -- triggerDepthMin ≤ max(trig)
         Nat.max_le_of_le_of_le ha11 hb11,       -- max(wt) ≤ workerThreadsMax
         Nat.max_le_of_le_of_le                   -- cross-field: max(sql) ≤ max(len)
           (Nat.le_trans ha12 (Nat.le_max_left ..))
           (Nat.le_trans hb12 (Nat.le_max_right ..))⟩

end Silmaril.SQLite.Limits.Proofs
