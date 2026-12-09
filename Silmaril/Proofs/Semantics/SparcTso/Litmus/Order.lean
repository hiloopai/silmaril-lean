module

public import Silmaril.Proofs.Semantics.SparcTso.Execution.Compose
public import Silmaril.Proofs.Semantics.SparcTso.Footprint.Env

/-!
# Proofs: order contradictions behind IRIW and Peterson

Set-level footstep computations, independent of the decomposition results:

* `peterson_chain`: a thread `x̄:=a → x:=a → x=b` with `a ≠ b`, under any
  environment whose foreign writes all precede its global write `x:=a`, has no
  footstep with an empty-buffer requirement. This is the paper's
  `{([x:0],[x:2])} ◁ ⟦x=1⟧ = ∅`, without fixing the initial value.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Litmus

open Silmaril.Semantics Silmaril.Semantics.SparcTso BState Footstep
open Silmaril.Proofs.Semantics.SparcTso.Footprint

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

omit [DecidableEq Loc] in
theorem compat_at {σ τ : BState Loc Val} (h : Compat σ τ) {l : Locs Loc} {p q : Cell Val l}
    (hp : σ l = some p) (hq : τ l = some q) : p = q := h l p q hp hq

theorem envFp_buf {L : List (Loc × Val)} {s : Footstep Loc Val} (h : s ∈ envFp L) (x : Loc) :
    s.1 (.buf x) = none ∧ s.2 (.buf x) = none :=
  envFp_no_buf h x

omit [DecidableEq Loc] in
theorem unit_eq {s : Footstep Loc Val} (h : s ∈ (unitFp : Set (Footstep Loc Val))) :
    s = (empty, empty) := h

theorem peterson_chain (x : Loc) {a b : Val} (hab : a ≠ b) (E₀ E₁ E₃ : List (Loc × Val))
    {s : Footstep Loc Val}
    (hs : s ∈ seqFp (envFp E₀)
      (chainFp [(.bufWrite x a, E₁), (.write x a, []), (.read x b, E₃)]))
    (hz : Zeta s.1) : False := by
  simp only [chainFp, envFp] at hs
  obtain ⟨s₀, h₀, c, hc, -, rfl⟩ := hs
  obtain ⟨X, ⟨bw, hbw, e₁, he₁, -, rfl⟩, c', hc', ok₁, rfl⟩ := hc
  obtain ⟨Y, ⟨w, hw, u, hu, -, rfl⟩, c'', hc'', ok₂, rfl⟩ := hc'
  obtain ⟨Z, ⟨r, hr, e₃, he₃, -, rfl⟩, u', hu', -, rfl⟩ := hc''
  obtain rfl := unit_eq hu
  obtain ⟨v', n, rfl⟩ := hbw
  obtain ⟨v₁, v₂, m, rfl⟩ := hw
  have b₀ := envFp_buf h₀ x
  have b₁ := envFp_buf he₁ x
  -- the requirement holds `x̄ : v'_n`, so `ζ` forces `n = 0`
  have hn : n = 0 := by
    have := hz x (BEntry.mk v' n) (by
      simp [Footstep.seq, b₀.1, b₀.2, bf])
    cases n with
    | zero => rfl
    | succ n => cases this
  subst hn
  -- after `x̄:=a` the buffer holds `a₁`, so `x:=a` flushes it: `v₂ = a`, `m = 0`
  have hm := compat_at ok₁ (l := .buf x) (p := BEntry.mk a 1) (q := BEntry.mk v₂ (m + 1))
    (by simp [Footstep.seq, b₁.2, bf])
    (by simp [Footstep.seq, bf, gl])
  simp only [BEntry.mk] at hm
  obtain ⟨rfl, hm⟩ := BEntry.succ.inj hm
  have hm0 : m = 0 := by omega
  subst hm0
  -- after `x:=a`: `x : a`, `x̄ : v₀`; the read `x=b` needs `x : b` or `x̄ : b_{k+1}`
  rcases hr with rfl | ⟨k, rfl⟩
  · have := compat_at ok₂ (l := .glob x) (p := a) (q := b)
      (by simp [Footstep.seq, bf, gl])
      (by simp [Footstep.seq, bf, gl])
    exact hab this
  · have := compat_at ok₂ (l := .buf x) (p := BEntry.zero) (q := BEntry.mk b (k + 1))
      (by simp [Footstep.seq, bf, gl, BEntry.mk])
      (by simp [Footstep.seq, bf])
    cases this

theorem envFp_glob {L : List (Loc × Val)} {s : Footstep Loc Val} (h : s ∈ envFp L) (x : Loc) :
    s.2 (.glob x) = lastWrite L x ∧ ((s.1 (.glob x)).isSome ↔ x ∈ L.map Prod.fst) :=
  ⟨((SparcTso.mem_envFp_iff L s).1 h).2.2.2 x, ((SparcTso.mem_envFp_iff L s).1 h).2.2.1 x⟩

/-- A read `x=c` executed first after environment writes `E`, from an empty-buffer
requirement, sees `c` as the last write to `x` in `E`, or, if `E` does not write `x`,
requires `x : c` of the initial state. -/
theorem read_env_at {x : Loc} {c : Val} {E : List (Loc × Val)} {S : Set (Footstep Loc Val)}
    {s : Footstep Loc Val} (hs : s ∈ seqFp (envFp E) (seqFp (Act.read x c).footprint S))
    (hz : ∀ e, s.1 (.buf x) = some e → e = .zero) :
    lastWrite E x = some c ∨ (lastWrite E x = none ∧ s.1 (.glob x) = some c) := by
  obtain ⟨e, he, t, ⟨r, hr, q, -, -, rfl⟩, ok, rfl⟩ := hs
  have eb := envFp_buf he x
  obtain ⟨eg, ed⟩ := envFp_glob he x
  rcases hr with rfl | ⟨k, rfl⟩
  · cases hlw : lastWrite E x with
    | some v =>
      left
      have := compat_at ok (l := .glob x) (p := v) (q := c)
        (by simp [eg, hlw]) (by simp [Footstep.seq, gl, bf])
      rw [this]
    | none =>
      right
      refine ⟨rfl, ?_⟩
      have h1 : e.1 (.glob x) = none := by
        cases h : e.1 (.glob x) with
        | none => rfl
        | some _ =>
          have := ed.1 (by simp [h])
          rw [← lastWrite_isSome] at this
          simp [hlw] at this
      simp [Footstep.seq, h1, eg, hlw, gl, bf]
  · have := hz (BEntry.mk c (k + 1)) (by simp [Footstep.seq, eb.1, eb.2, bf])
    cases this

theorem read_env {x : Loc} {c : Val} {E : List (Loc × Val)} {S : Set (Footstep Loc Val)}
    {s : Footstep Loc Val} (hs : s ∈ seqFp (envFp E) (seqFp (Act.read x c).footprint S))
    (hz : Zeta s.1) :
    lastWrite E x = some c ∨ (lastWrite E x = none ∧ s.1 (.glob x) = some c) :=
  read_env_at hs (hz x)

/-- The IRIW reader `y=b → x=c` cannot run from an empty-buffer requirement when the
environment before it ends with `x := a` (`a ≠ c`) and nothing between the two reads
writes `x`. -/
theorem iriw_reader {x y : Loc} (hxy : x ≠ y) {a b c : Val} (hac : a ≠ c)
    (E₀ E₁ E₂ : List (Loc × Val)) (hx : lastWrite E₀ x = some a)
    (hx₁ : x ∉ E₁.map Prod.fst) {s : Footstep Loc Val}
    (hs : s ∈ seqFp (envFp E₀) (chainFp [(.read y b, E₁), (.read x c, E₂)]))
    (hz : Zeta s.1) : False := by
  simp only [chainFp] at hs
  obtain ⟨s₀, h₀, t, ⟨X, ⟨ry, hry, e₁, he₁, -, rfl⟩, c', ⟨Y, ⟨rx, hrx, e₂, -, -, rfl⟩, u, hu,
    -, rfl⟩, -, rfl⟩, ok, rfl⟩ := hs
  obtain rfl := unit_eq hu
  have b₀ := envFp_buf h₀ x
  have b₁ := envFp_buf he₁ x
  obtain ⟨g₀, -⟩ := envFp_glob h₀ x
  obtain ⟨g₁, d₁⟩ := envFp_glob he₁ x
  have hyx : ry.1 (.glob x) = none ∧ ry.1 (.buf x) = none ∧ ry.2 = empty := by
    rcases hry with rfl | ⟨k, rfl⟩ <;> simp [gl, bf, hxy]
  have e₁x : e₁.1 (.glob x) = none := by
    cases h : e₁.1 (.glob x) with
    | none => rfl
    | some _ => exact absurd (d₁.1 (by simp [h])) hx₁
  have l₁ : lastWrite E₁ x = none := by
    cases h : lastWrite E₁ x with
    | none => rfl
    | some _ => exact absurd ((lastWrite_isSome E₁ x).1 (by simp [h])) hx₁
  rcases hrx with rfl | ⟨k, rfl⟩
  · have := compat_at ok (l := .glob x) (p := a) (q := c)
      (by simp [g₀, hx])
      (by simp [Footstep.seq, hyx.1, hyx.2.2, e₁x, g₁, l₁, gl, bf])
    exact hac this
  · have := hz x (BEntry.mk c (k + 1))
      (by simp [Footstep.seq, b₀.1, b₀.2, hyx.2.1, hyx.2.2, b₁.1, b₁.2, bf])
    cases this

/-- The second read `x=c` of a reader `y=b → x=c` (`x ≠ y`), from an empty-buffer
requirement, sees the last write to `x` in the environment before it, or requires
`x : c` initially if that environment does not write `x`. -/
theorem second_read {x y : Loc} (hxy : x ≠ y) {b c : Val} (E₀ E₁ E₂ : List (Loc × Val))
    {s : Footstep Loc Val}
    (hs : s ∈ seqFp (envFp E₀) (chainFp [(.read y b, E₁), (.read x c, E₂)]))
    (hz : Zeta s.1) :
    lastWrite (E₀ ++ E₁) x = some c ∨
      (lastWrite (E₀ ++ E₁) x = none ∧ s.1 (.glob x) = some c) := by
  simp only [chainFp] at hs
  obtain ⟨s₀, h₀, t, ⟨X, ⟨ry, hry, e₁, he₁, -, rfl⟩, c', ⟨Y, ⟨rx, hrx, e₂, -, -, rfl⟩, u, hu,
    -, rfl⟩, okX, rfl⟩, ok, rfl⟩ := hs
  obtain rfl := unit_eq hu
  have b₀ := envFp_buf h₀ x
  have b₁ := envFp_buf he₁ x
  obtain ⟨g₀, d₀⟩ := envFp_glob h₀ x
  obtain ⟨g₁, d₁⟩ := envFp_glob he₁ x
  have hyx : ry.1 (.glob x) = none ∧ ry.1 (.buf x) = none ∧ ry.2 = empty := by
    rcases hry with rfl | ⟨k, rfl⟩ <;> simp [gl, bf, hxy]
  rw [lastWrite_append]
  rcases hrx with rfl | ⟨k, rfl⟩
  · cases l₁ : lastWrite E₁ x with
    | some v =>
      left
      have := compat_at okX (l := .glob x) (p := v) (q := c)
        (by simp [Footstep.seq, hyx.2.2, g₁, l₁]) (by simp [Footstep.seq, gl, bf])
      simp [this]
    | none =>
      have e₁x : e₁.1 (.glob x) = none := by
        cases h : e₁.1 (.glob x) with
        | none => rfl
        | some _ =>
          have := d₁.1 (by simp [h])
          rw [← lastWrite_isSome, l₁] at this
          cases this
      cases l₀ : lastWrite E₀ x with
      | some v =>
        left
        have := compat_at ok (l := .glob x) (p := v) (q := c)
          (by simp [g₀, l₀])
          (by simp [Footstep.seq, hyx.1, hyx.2.2, e₁x, g₁, l₁, gl, bf])
        simp [this]
      | none =>
        right
        have e₀x : s₀.1 (.glob x) = none := by
          cases h : s₀.1 (.glob x) with
          | none => rfl
          | some _ =>
            have := d₀.1 (by simp [h])
            rw [← lastWrite_isSome, l₀] at this
            cases this
        refine ⟨rfl, ?_⟩
        simp [Footstep.seq, e₀x, g₀, l₀, hyx.1, hyx.2.2, e₁x, g₁, l₁, gl, bf]
  · have := hz x (BEntry.mk c (k + 1))
      (by simp [Footstep.seq, b₀.1, b₀.2, hyx.2.1, hyx.2.2, b₁.1, b₁.2, bf])
    cases this

end Silmaril.Proofs.Semantics.SparcTso.Litmus
