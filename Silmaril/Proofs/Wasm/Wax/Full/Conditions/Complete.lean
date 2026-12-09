module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Outcomes

@[expose] public section

/-! # Proofs: from per-atom regions to whole conditions

Proofs of the completeness theorems of `Silmaril.Wasm.Wax.Full.Conditions.Thms`.

* `regionFor` picks, for a value, the region `version_region_complete` /
  `string_region_complete` give; `envConfig` does so for every variable.
* `decode_surj`: every choice of one region per variable is `decode vs k` for some
  `k < combinations vs` (mixed radix).
* `evalCondM_agrees`: by induction on `WellFormed`, `Preprocess.evalCondM` folds every
  well-formed condition to `eval` in `envConfig`, with no diagnostic.
* `scan_spec`: by `Cond.rec`, a successful `scan` makes the condition well-formed against
  its result, and only extends the variables it started from (`Ext`).
* `configurations_complete`: the kept representative of `envConfig`'s outcome vector
  agrees with the evaluator on every scanned condition. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.Complete

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-! ## The region of a value -/

/-- A version value as the triple regions compare. -/
def verOf (a b c : Nat) : Int × Int × Int := ((a : Int), (b : Int), (c : Int))

/-- The region of a value, for a variable's information: the one `version_region_complete`
and `string_region_complete` give (any region of the variable when the kinds differ). -/
noncomputable def regionFor (i : VarInfo) (v : CondValue) : Region :=
  match i.kind, v with
  | .bool, .bool b => .bool b
  | .bool, _ => .bool false
  | .string, .string s =>
    .string (Classical.choose (Silmaril.Proofs.Wasm.Wax.Full.Conditions.string_region_complete
      i.strings s))
  | .string, _ => .string none
  | .version, .version a b c =>
    .version (Classical.choose (Silmaril.Proofs.Wasm.Wax.Full.Conditions.version_region_complete
      i.versions (verOf a b c)))
  | .version, _ => .version .above

theorem regionFor_mem (i : VarInfo) (v : CondValue) : regionFor i v ∈ regions i := by
  obtain ⟨k, ss, vv⟩ := i
  cases k <;> cases v <;> simp only [regionFor, regions]
  all_goals first
    | (simp [stringRegions, versionRegions]; done)
    | exact List.mem_map_of_mem (Classical.choose_spec
        (Silmaril.Proofs.Wasm.Wax.Full.Conditions.string_region_complete _ _)).1
    | exact List.mem_map_of_mem (Classical.choose_spec
        (Silmaril.Proofs.Wasm.Wax.Full.Conditions.version_region_complete _ _)).1

theorem regionFor_bool {i : VarInfo} (h : i.kind = .bool) (b : Bool) :
    regionFor i (.bool b) = .bool b := by
  unfold regionFor; rw [h]

theorem regionFor_string {i : VarInfo} (h : i.kind = .string) (s : List UInt8) :
    ∃ r, regionFor i (.string s) = .string r ∧ ∀ c ∈ i.strings, (r == some c) = (s == c) := by
  refine ⟨_, ?_, (Classical.choose_spec (Silmaril.Proofs.Wasm.Wax.Full.Conditions.string_region_complete
      i.strings s)).2⟩
  unfold regionFor; rw [h]

theorem regionFor_version {i : VarInfo} (h : i.kind = .version) (a b c : Nat) :
    ∃ r, regionFor i (.version a b c) = .version r ∧
      ∀ x ∈ i.versions, compareVersion (verOf a b c) x = compareRegion r x := by
  refine ⟨_, ?_, (Classical.choose_spec (Silmaril.Proofs.Wasm.Wax.Full.Conditions.version_region_complete
      i.versions (verOf a b c))).2⟩
  unfold regionFor; rw [h]

/-! ## Every choice of regions is a numbered combination -/

/-- `decode`'s step. -/
def step (p : Config × Nat) (xi : String × VarInfo) : Config × Nat :=
  let rs := regions xi.2
  (p.1 ++ [(xi.1, rs[p.2 % rs.length]!)], p.2 / rs.length)

theorem decode_eq (vs : Vars) (k : Nat) : decode vs k = (vs.foldl step ([], k)).1 := rfl

theorem prod_eq (vs : Vars) (a : Nat) :
    vs.foldl (fun acc (_, i) => acc * (regions i).length) a =
      a * vs.foldl (fun acc (_, i) => acc * (regions i).length) 1 := by
  induction vs generalizing a with
  | nil => simp
  | cons xi vs ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (1 * _)]
    simp [Nat.mul_assoc]

theorem combinations_cons (xi : String × VarInfo) (vs : Vars) :
    combinations (xi :: vs) = (regions xi.2).length * combinations vs := by
  simp only [combinations, List.foldl_cons]
  rw [prod_eq]
  simp

theorem decode_onto (f : String → VarInfo → Region) (vs : Vars)
    (hf : ∀ xi ∈ vs, f xi.1 xi.2 ∈ regions xi.2) :
    ∀ acc : Config, ∃ k < combinations vs,
      (vs.foldl step (acc, k)).1 = acc ++ vs.map fun xi => (xi.1, f xi.1 xi.2) := by
  induction vs with
  | nil => intro acc; exact ⟨0, by simp [combinations], by simp⟩
  | cons xi vs ih =>
    intro acc
    have hmem : f xi.1 xi.2 ∈ regions xi.2 := hf xi (by simp)
    obtain ⟨k', hk', hfold⟩ := ih (fun xi' h => hf xi' (by simp [h])) (acc ++ [(xi.1, f xi.1 xi.2)])
    let rs := regions xi.2
    let d := rs.idxOf (f xi.1 xi.2)
    have hd : d < rs.length := List.idxOf_lt_length_of_mem hmem
    have hpos : 0 < rs.length := by omega
    refine ⟨d + rs.length * k', ?_, ?_⟩
    · rw [combinations_cons]
      calc d + rs.length * k' < rs.length + rs.length * k' := by omega
        _ = rs.length * (k' + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ rs.length * combinations vs := Nat.mul_le_mul_left _ hk'
    · simp only [List.foldl_cons, List.map_cons]
      have hstep : step (acc, d + rs.length * k') xi = (acc ++ [(xi.1, f xi.1 xi.2)], k') := by
        simp only [step]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.add_mul_div_left _ _ hpos,
          Nat.div_eq_of_lt hd, Nat.zero_add, getElem!_pos rs d hd, List.getElem_idxOf hd]
      rw [hstep, hfold]
      simp

/-- Every choice of one region per variable is `decode vs k` for some `k`. -/
theorem decode_surj (f : String → VarInfo → Region) (vs : Vars)
    (hf : ∀ xi ∈ vs, f xi.1 xi.2 ∈ regions xi.2) :
    ∃ k < combinations vs, decode vs k = vs.map fun xi => (xi.1, f xi.1 xi.2) := by
  obtain ⟨k, hk, h⟩ := decode_onto f vs hf []
  exact ⟨k, hk, by rw [decode_eq, h]; simp⟩

/-! ## A full assignment's configuration agrees with the `-D` evaluator -/

/-- The value `env` gives `x` (`lookupDefine`), or a placeholder. -/
def valueOf (env : List (String × CondValue)) (x : String) : CondValue :=
  (lookupDefine env x).getD (.bool false)

/-- The configuration of a full assignment: each variable in the region of its value. -/
noncomputable def envConfig (vs : Vars) (env : List (String × CondValue)) : Config :=
  vs.map fun xi => (xi.1, regionFor xi.2 (valueOf env xi.1))

theorem lookup_map (vs : Vars) (g : String → VarInfo → Region) (x : String) :
    (vs.map fun xi => (xi.1, g xi.1 xi.2)).lookup x = (vs.lookup x).map (g x) := by
  induction vs with
  | nil => rfl
  | cons xi vs ih =>
    obtain ⟨y, i⟩ := xi
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : x = y
    · subst h; simp
    · have : (x == y) = false := by simpa using h
      simp [this, ih]

theorem envConfig_lookup {vs : Vars} {env : List (String × CondValue)} {x : String}
    {i : VarInfo} (h : vs.lookup x = some i) :
    (envConfig vs env).lookup x = some (regionFor i (valueOf env x)) := by
  have := lookup_map vs (fun x i => regionFor i (valueOf env x)) x
  rw [envConfig, this, h]
  rfl

theorem combineBool_ofBool {op : CmpOp} (hop : op = .eq ∨ op = .ne) (x y : Bool) :
    combineBool op (.ofBool x) (.ofBool y) = .ofBool (cmpBool op x y) := by
  rcases hop with rfl | rfl <;> cases x <;> cases y <;> rfl

theorem evalCmpLit_none (env : List (String × CondValue)) (w : Cond) (op : CmpOp) {a b : Cond}
    (ha : isLiteral a = false) (hb : isLiteral b = false) : evalCmpLit env w op a b = none := by
  cases a <;> cases b <;> simp_all [isLiteral, evalCmpLit]

theorem eval_nonLiteral (vs : Vars) (ρ : Config) (op : CmpOp) {a b : Cond}
    (ha : isLiteral a = false) (hb : isLiteral b = false) :
    eval vs ρ (.cmp op a b) = cmpBool op (eval vs ρ a) (eval vs ρ b) := by
  cases a <;> cases b <;> simp_all [isLiteral, eval]

section
variable {vs : Vars} {env : List (String × CondValue)}

theorem evalAnd_agrees (l : List Cond)
    (h : ∀ c ∈ l, ∀ d, (evalCondM env c).run d = pure (.ofBool (eval vs (envConfig vs env) c), d))
    (d : Array String) :
    (evalAnd env [] l).run d = pure (.ofBool (evalAll vs (envConfig vs env) l), d) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have hc := h c (by simp) d
    have ih' := ih (fun c' hc' => h c' (by simp [hc']))
    simp only [evalAnd, StateT.run_bind, hc, pure_bind, evalAll]
    cases eval vs (envConfig vs env) c <;> simp [CondResult.ofBool, ih']

theorem evalOr_agrees (l : List Cond)
    (h : ∀ c ∈ l, ∀ d, (evalCondM env c).run d = pure (.ofBool (eval vs (envConfig vs env) c), d))
    (d : Array String) :
    (evalOr env [] l).run d = pure (.ofBool (evalAny vs (envConfig vs env) l), d) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have hc := h c (by simp) d
    have ih' := ih (fun c' hc' => h c' (by simp [hc']))
    simp only [evalOr, StateT.run_bind, hc, pure_bind, evalAny]
    cases eval vs (envConfig vs env) c <;> simp [CondResult.ofBool, ih']

/-- **Whole-condition agreement**: under a full assignment of values of the right kinds,
`Preprocess`'s evaluator folds every well-formed condition to a constant, with no
diagnostic, and that constant is `eval` in the assignment's configuration. -/
theorem evalCondM_agrees (hA : Assigns vs env) {c : Cond} (hc : WellFormed vs c)
    (d : Array String) :
    (evalCondM env c).run d = pure (.ofBool (eval vs (envConfig vs env) c), d) := by
  induction hc generalizing d with
  | @var v i hl hk =>
    obtain ⟨val, hv, hkind⟩ := hA _ _ hl
    cases val with
    | bool b =>
      have hval : valueOf env v.desc = .bool b := by simp [valueOf, hv]
      simp [evalCondM, hv, eval, envConfig_lookup hl, hval, regionFor_bool hk]
    | _ => simp [kindOf, hk] at hkind
  | and _ ih => simp only [evalCondM]; rw [evalAnd_agrees _ ih]; rfl
  | or _ ih => simp only [evalCondM]; rw [evalOr_agrees _ ih]; rfl
  | not _ ih =>
    simp only [evalCondM, StateT.run_bind, ih, pure_bind, eval]
    cases eval vs (envConfig vs env) _ <;> rfl
  | @verL op v x y z i hl hk hx =>
    obtain ⟨val, hv, hkind⟩ := hA _ _ hl
    cases val with
    | version a b c =>
      have hval : valueOf env v.desc = .version a b c := by simp [valueOf, hv]
      obtain ⟨r, hr, hcmp⟩ := regionFor_version hk a b c
      simp [evalCondM, evalCmpLit, cmpVersion, hv, eval, envConfig_lookup hl, hval, hr,
        ← hcmp _ hx, verOf]
    | _ => simp [kindOf, hk] at hkind
  | @verR op v x y z i hl hk hx =>
    obtain ⟨val, hv, hkind⟩ := hA _ _ hl
    cases val with
    | version a b c =>
      have hval : valueOf env v.desc = .version a b c := by simp [valueOf, hv]
      obtain ⟨r, hr, hcmp⟩ := regionFor_version hk a b c
      simp [evalCondM, evalCmpLit, cmpVersion, hv, eval, envConfig_lookup hl, hval, hr,
        ← hcmp _ hx, verOf]
    | _ => simp [kindOf, hk] at hkind
  | @strL op v s i hop hl hk hs =>
    obtain ⟨val, hv, hkind⟩ := hA _ _ hl
    cases val with
    | string t =>
      have hval : valueOf env v.desc = .string t := by simp [valueOf, hv]
      obtain ⟨r, hr, hcmp⟩ := regionFor_string hk t
      have := hcmp _ hs
      rcases hop with rfl | rfl <;>
        simp [evalCondM, evalCmpLit, cmpString, hv, eval, envConfig_lookup hl, hval, hr, this, bne]
    | _ => simp [kindOf, hk] at hkind
  | @strR op v s i hop hl hk hs =>
    obtain ⟨val, hv, hkind⟩ := hA _ _ hl
    cases val with
    | string t =>
      have hval : valueOf env v.desc = .string t := by simp [valueOf, hv]
      obtain ⟨r, hr, hcmp⟩ := regionFor_string hk t
      have := hcmp _ hs
      rcases hop with rfl | rfl <;>
        simp [evalCondM, evalCmpLit, cmpString, CmpOp.swap, hv, eval, envConfig_lookup hl, hval,
          hr, this, bne]
    | _ => simp [kindOf, hk] at hkind
  | verVer => simp [evalCondM, evalCmpLit, eval]
  | strStr hop => rcases hop with rfl | rfl <;> simp [evalCondM, evalCmpLit, eval]
  | @bool op a b hop ha hb _ _ iha ihb =>
    have hl : Cond.isLiteral a = false ∧ Cond.isLiteral b = false := by
      cases a <;> cases b <;> simp_all [isLiteral, Cond.isLiteral]
    have hop' : (op == .eq || op == .ne) = true := by rcases hop with rfl | rfl <;> rfl
    simp only [evalCondM, evalCmpLit_none env _ op ha hb, hop', hl.1, hl.2, Bool.not_false,
      Bool.and_self, ite_true, StateT.run_bind, ihb, iha, pure_bind, StateT.run_pure]
    rw [combineBool_ofBool hop, eval_nonLiteral vs _ op ha hb]

end

/-! ## `scan` establishes well-formedness -/

/-- `vs'` keeps every variable of `vs`, at its kind, with at least its constants. -/
def Ext (vs vs' : Vars) : Prop :=
  ∀ x i, vs.lookup x = some i → ∃ i', vs'.lookup x = some i' ∧ i'.kind = i.kind ∧
    (∀ t ∈ i.strings, t ∈ i'.strings) ∧ (∀ t ∈ i.versions, t ∈ i'.versions)

theorem Ext.refl (vs : Vars) : Ext vs vs := fun _ i h => ⟨i, h, rfl, fun _ h => h, fun _ h => h⟩

theorem Ext.trans {a b c : Vars} (h₁ : Ext a b) (h₂ : Ext b c) : Ext a c := by
  intro x i h
  obtain ⟨i', h', hk, hs, hv⟩ := h₁ x i h
  obtain ⟨i'', h'', hk', hs', hv'⟩ := h₂ x i' h'
  exact ⟨i'', h'', hk'.trans hk, fun t ht => hs' t (hs t ht), fun t ht => hv' t (hv t ht)⟩

theorem lookup_append_none (vs : Vars) (x y : String) (i : VarInfo) :
    (vs ++ [(x, i)]).lookup y = match vs.lookup y with
      | some j => some j
      | none => if y = x then some i else none := by
  induction vs with
  | nil =>
    by_cases h : y = x
    · subst h; simp
    · have : (y == x) = false := by simpa using h
      simp [List.lookup_cons, this, h]
  | cons p vs ih =>
    obtain ⟨z, j⟩ := p
    by_cases h : y = z
    · subst h; simp
    · have : (y == z) = false := by simpa using h
      simp [List.lookup_cons, this, ih]

theorem lookup_map_fst (vs : Vars) (f : String × VarInfo → String × VarInfo)
    (hf : ∀ p, (f p).1 = p.1) (y : String) :
    (vs.map f).lookup y = (vs.lookup y).map fun j => (f (y, j)).2 := by
  induction vs with
  | nil => rfl
  | cons p vs ih =>
    obtain ⟨z, j⟩ := p
    have h1 := hf (z, j)
    have hfz : f (z, j) = (z, (f (z, j)).2) := Prod.ext h1 rfl
    rw [List.map_cons, hfz]
    by_cases h : y = z
    · subst h; simp
    · have : (y == z) = false := by simpa using h
      simp [List.lookup_cons, this, ih]

theorem use_spec {vs vs' : Vars} {x : String} {k : Kind} {s : Option (List UInt8)}
    {v : Option (Int × Int × Int)} (h : use vs x k s v = .ok vs') :
    Ext vs vs' ∧ ∃ i, vs'.lookup x = some i ∧ i.kind = k ∧ (∀ t ∈ s, t ∈ i.strings) ∧
      (∀ t ∈ v, t ∈ i.versions) := by
  unfold use at h
  split at h
  · next i hi =>
    split at h
    · cases h
    · next hk =>
      simp only [Except.ok.injEq] at h
      subst h
      have hk' : i.kind = k := by simpa using hk
      refine ⟨fun y j hj => ?_, ?_⟩
      · rw [lookup_map_fst, hj]
        · refine ⟨_, rfl, ?_, ?_, ?_⟩
          · dsimp only; split <;> rfl
          · intro t ht; dsimp only; split <;> simp [ht]
          · intro t ht; dsimp only; split <;> simp [ht]
        · rintro ⟨y, j⟩; dsimp only; split <;> rfl
      · rw [lookup_map_fst, hi]
        · refine ⟨_, rfl, ?_, ?_, ?_⟩
          · simp [hk']
          · intro t ht; simp only [beq_self_eq_true, ite_true]
            exact List.mem_append_right _ (by simpa using ht)
          · intro t ht; simp only [beq_self_eq_true, ite_true]
            exact List.mem_append_right _ (by simpa using ht)
        · rintro ⟨y, j⟩; dsimp only; split <;> rfl
  · next hn =>
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨fun y j hj => ⟨j, ?_, rfl, fun _ h => h, fun _ h => h⟩,
      { kind := k, strings := s.toList, versions := v.toList }, ?_, rfl, ?_, ?_⟩
    · rw [lookup_append_none, hj]
    · rw [lookup_append_none, hn]; simp
    · intro t ht; simpa using ht
    · intro t ht; simpa using ht

theorem WellFormed.mono {vs vs' : Vars} (hx : Ext vs vs') {c : Cond} (h : WellFormed vs c) :
    WellFormed vs' c := by
  induction h with
  | var hl hk =>
    obtain ⟨i', h', hk', _, _⟩ := hx _ _ hl
    exact .var h' (hk'.trans hk)
  | and _ ih => exact .and ih
  | or _ ih => exact .or ih
  | not _ ih => exact .not ih
  | verL hl hk hv =>
    obtain ⟨i', h', hk', _, hvs⟩ := hx _ _ hl
    exact .verL h' (hk'.trans hk) (hvs _ hv)
  | verR hl hk hv =>
    obtain ⟨i', h', hk', _, hvs⟩ := hx _ _ hl
    exact .verR h' (hk'.trans hk) (hvs _ hv)
  | strL hop hl hk hs =>
    obtain ⟨i', h', hk', hss, _⟩ := hx _ _ hl
    exact .strL hop h' (hk'.trans hk) (hss _ hs)
  | strR hop hl hk hs =>
    obtain ⟨i', h', hk', hss, _⟩ := hx _ _ hl
    exact .strR hop h' (hk'.trans hk) (hss _ hs)
  | verVer => exact .verVer
  | strStr hop => exact .strStr hop
  | bool hop ha hb _ _ iha ihb => exact .bool hop ha hb iha ihb

theorem bind_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem scan_spec (c : Cond) :
    ∀ vs vs', scan vs c = .ok vs' → Ext vs vs' ∧ WellFormed vs' c := by
  apply Cond.rec
    (motive_1 := fun c => ∀ vs vs', scan vs c = .ok vs' → Ext vs vs' ∧ WellFormed vs' c)
    (motive_2 := fun l => ∀ vs vs', scanList vs l = .ok vs' →
      Ext vs vs' ∧ ∀ c ∈ l, WellFormed vs' c)
  · intro v vs vs' h
    obtain ⟨hx, i, hl, hk, _, _⟩ := use_spec h
    exact ⟨hx, .var hl hk⟩
  · intro _ vs vs' h; cases h
  · intro _ _ _ vs vs' h; cases h
  · intro l ih vs vs' h
    obtain ⟨hx, hall⟩ := ih vs vs' h
    exact ⟨hx, .and hall⟩
  · intro l ih vs vs' h
    obtain ⟨hx, hall⟩ := ih vs vs' h
    exact ⟨hx, .or hall⟩
  · intro c ih vs vs' h
    obtain ⟨hx, hc⟩ := ih vs vs' h
    exact ⟨hx, .not hc⟩
  · intro op a b iha ihb vs vs' h
    cases a <;> cases b <;> rw [scan.eq_def] at h <;> (try simp only [isLiteral] at h)
    all_goals (try (split at h))
    all_goals first
      | (cases h; done)
      | (rename_i hop; simp at hop; done)
      | (simp at h; done)
      | (simp only [Except.ok.injEq] at h; subst h; exact ⟨Ext.refl _, .verVer⟩)
      | (rename_i hop; simp only [Except.ok.injEq] at h; subst h
         exact ⟨Ext.refl _, .strStr (by simpa using hop)⟩)
      | (obtain ⟨hx, i, hl, hk, _, hv⟩ := use_spec h
         first
           | exact ⟨hx, .verL hl hk (hv _ rfl)⟩
           | exact ⟨hx, .verR hl hk (hv _ rfl)⟩)
      | (rename_i hop; obtain ⟨hx, i, hl, hk, hs, _⟩ := use_spec h
         first
           | exact ⟨hx, .strL (by simpa using hop) hl hk (hs _ rfl)⟩
           | exact ⟨hx, .strR (by simpa using hop) hl hk (hs _ rfl)⟩)
      | (by_cases hop : (op == .eq || op == .ne) = true
         · simp only [hop, Bool.not_false, Bool.and_self, ↓reduceIte] at h
           obtain ⟨vs1, h1, h2⟩ := bind_ok h
           obtain ⟨hx1, ha⟩ := iha vs vs1 h1
           obtain ⟨hx2, hb⟩ := ihb vs1 vs' h2
           exact ⟨hx1.trans hx2, .bool (by simpa using hop) rfl rfl (WellFormed.mono hx2 ha) hb⟩
         · simp [hop] at h)
  · intro vs vs' h
    simp only [scanList, Except.ok.injEq] at h
    subst h
    exact ⟨Ext.refl _, by simp⟩
  · intro c l ihc ihl vs vs' h
    simp only [scanList] at h
    obtain ⟨vs1, h1, h2⟩ := bind_ok h
    obtain ⟨hx1, hc⟩ := ihc vs vs1 h1
    obtain ⟨hx2, hl⟩ := ihl vs1 vs' h2
    refine ⟨hx1.trans hx2, ?_⟩
    intro c' hc'
    simp only [List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    · exact WellFormed.mono hx2 hc
    · exact hl c' hc'

theorem scanList_spec (l : List Cond) (vs vs' : Vars) (h : scanList vs l = .ok vs') :
    Ext vs vs' ∧ ∀ c ∈ l, WellFormed vs' c := by
  induction l generalizing vs with
  | nil =>
    simp only [scanList, Except.ok.injEq] at h
    subst h
    exact ⟨Ext.refl _, by simp⟩
  | cons c l ih =>
    simp only [scanList] at h
    obtain ⟨vs1, h1, h2⟩ := bind_ok h
    obtain ⟨hx1, hc⟩ := scan_spec c vs vs1 h1
    obtain ⟨hx2, hl⟩ := ih vs1 h2
    refine ⟨hx1.trans hx2, ?_⟩
    intro c' hc'
    simp only [List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    · exact WellFormed.mono hx2 hc
    · exact hl c' hc'

theorem foldlM_scan (l : List Cond) (vs : Vars) : l.foldlM scan vs = scanList vs l := by
  induction l generalizing vs with
  | nil => rfl
  | cons c l ih =>
    simp only [List.foldlM_cons, scanList]
    cases scan vs c with
    | error e => rfl
    | ok vs1 => exact ih vs1

/-- The conditions `Pipeline` scans are well-formed against the variables it collects. -/
theorem wellFormed_of_scan {conds : List Cond} {vs : Vars} (h : conds.foldlM scan [] = .ok vs) :
    ∀ c ∈ conds, WellFormed vs c := by
  rw [foldlM_scan] at h
  exact (scanList_spec conds [] vs h).2

/-! ## Completeness -/

/-- A full assignment's configuration is a numbered combination. -/
theorem envConfig_decode (vs : Vars) (env : List (String × CondValue)) :
    ∃ k < combinations vs, decode vs k = envConfig vs env :=
  decode_surj (fun x i => regionFor i (valueOf env x)) vs (fun _ _ => regionFor_mem _ _)

/-- **Completeness of a successful exploration**: for every `-D` assignment giving each
scanned variable a value of its kind, some kept configuration agrees with `Preprocess`'s
evaluator on every condition: the evaluator folds each to that configuration's `eval`,
with no diagnostic. -/
theorem configurations_complete {conds : List Cond} {vs : Vars} {cap budget : Nat}
    {cs : List Config} {env : List (String × CondValue)}
    (hscan : conds.foldlM scan [] = .ok vs) (hA : Assigns vs env)
    (hconf : configurations vs conds cap budget = .ok cs) :
    ∃ ρ ∈ cs, ∀ c ∈ conds, ∀ d, (evalCondM env c).run d = pure (.ofBool (eval vs ρ c), d) := by
  obtain ⟨k, hk, hdec⟩ := envConfig_decode vs env
  obtain ⟨_, hrep, _⟩ := Outcomes.configurations_ok vs conds cap budget cs hconf
  obtain ⟨ρ, hρ, hout⟩ := hrep k hk
  refine ⟨ρ, hρ, fun c hc d => ?_⟩
  have hev : eval vs ρ c = eval vs (envConfig vs env) c := by
    have := List.map_inj_left.mp hout c hc
    rw [this, hdec]
  rw [hev]
  exact evalCondM_agrees hA (wellFormed_of_scan hscan c hc) d

/-! ## `eval` reads only the regions of the condition's variables -/

theorem eval_congr (vs : Vars) (ρ ρ' : Config) (c : Cond) :
    (∀ x ∈ condVars c, ρ.lookup x = ρ'.lookup x) → eval vs ρ c = eval vs ρ' c := by
  apply Cond.rec
    (motive_1 := fun c => (∀ x ∈ condVars c, ρ.lookup x = ρ'.lookup x) →
      eval vs ρ c = eval vs ρ' c)
    (motive_2 := fun l => (∀ x ∈ condVarsList l, ρ.lookup x = ρ'.lookup x) →
      evalAll vs ρ l = evalAll vs ρ' l ∧ evalAny vs ρ l = evalAny vs ρ' l)
  · intro v h; simp [eval, h v.desc (by simp [condVars])]
  · intro _ _; rfl
  · intro _ _ _ _; rfl
  · intro l ih h; exact (ih (by simpa [condVars] using h)).1
  · intro l ih h; exact (ih (by simpa [condVars] using h)).2
  · intro c ih h; simp [eval, ih (by simpa [condVars] using h)]
  · intro op a b iha ihb h
    simp only [condVars, List.mem_append] at h
    have ha := iha (fun x hx => h x (.inl hx))
    have hb := ihb (fun x hx => h x (.inr hx))
    cases a <;> cases b <;> simp_all [eval, condVars]
  · intro _; exact ⟨rfl, rfl⟩
  · intro c l ihc ihl h
    simp only [condVarsList, List.mem_append] at h
    have hc := ihc (fun x hx => h x (.inl hx))
    have hl := ihl (fun x hx => h x (.inr hx))
    simp [evalAll, evalAny, hc, hl.1, hl.2]

theorem evalCond_of_run {env : List (String × CondValue)} {c : Cond} {b : Bool}
    (h : (evalCondM env c).run #[] = pure (.ofBool b, #[])) : evalCond env c = .ok (.ofBool b) := by
  simp only [evalCond]
  rw [h]
  rfl

/-- Every full assignment agrees, on every well-formed condition, with a numbered
combination. -/
theorem eval_complete {vs : Vars} {env : List (String × CondValue)} (hA : Assigns vs env) :
    ∃ k < combinations vs, ∀ c, WellFormed vs c →
      evalCond env c = .ok (.ofBool (eval vs (decode vs k) c)) := by
  obtain ⟨k, hk, hdec⟩ := envConfig_decode vs env
  exact ⟨k, hk, fun c hc => evalCond_of_run (by rw [hdec]; exact evalCondM_agrees hA hc #[])⟩

theorem configurations_complete_evalCond {conds : List Cond} {vs : Vars} {cap budget : Nat}
    {cs : List Config} {env : List (String × CondValue)}
    (hscan : conds.foldlM scan [] = .ok vs) (hA : Assigns vs env)
    (hconf : configurations vs conds cap budget = .ok cs) :
    ∃ ρ ∈ cs, ∀ c ∈ conds, evalCond env c = .ok (.ofBool (eval vs ρ c)) := by
  obtain ⟨ρ, hρ, h⟩ := configurations_complete hscan hA hconf
  exact ⟨ρ, hρ, fun c hc => evalCond_of_run (h c hc #[])⟩

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.Complete
