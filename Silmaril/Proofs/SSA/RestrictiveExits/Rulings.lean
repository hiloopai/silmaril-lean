module

public import Silmaril.Proofs.SSA.RestrictiveExits.Interpretation
public import Silmaril.Proofs.SSA.RestrictiveExits.Comparison

/-! Dependent refinements and well-founded loop variants in the test interpretation. -/

@[expose] public section
namespace SSA.RestrictiveTest

open Ref Nom SepAlg Answer
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m : S.LTy} {p : S.CTy}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {o : Oracle I}

variable {L : LTyR T.parts Γ l} {P : CAssn T Γ} {γ : I.env Γ} {w : LPart 𝔸 W T.Fml}
  {x y : Answer (I.lab l)} {t r : Prop}

def adm (L : LTyR T.parts Γ l) (γ : I.env Γ) (w : LPart 𝔸 W T.Fml) : I.lab l → Prop :=
  fun e => w ∈ L.at γ e

def read (L : LTyR T.parts Γ l) : I.lab l → Prop := fun e => (L.fx e).ro

def Valid (L : LTyR T.parts Γ l) (γ : I.env Γ) (w : LPart 𝔸 W T.Fml) (t r : Prop) :=
  Good t r (adm L γ w) (read L)

def less (v w : LPart 𝔸 W T.Fml) := ∃ q : LPart 𝔸 W T.Fml, q.1.1 ≠ emp ∧ Join q v w

def Equal (L : LTyR T.parts Γ l) (γ : I.env Γ) (w : LPart 𝔸 W T.Fml)
    (x y : Answer (I.lab l)) := Match (less (T := T)) (adm L γ) w x y

def total : Mode → Prop | .part => False | .tot => True

/-- No equivariant family of thread formulas over an inhabited context. -/
def NoFormula (T : ThrModel I) : Prop := ∀ {Γ}, FmlIn T Γ → I.env Γ → False

def Holds (o : Oracle I) : CJudg T 𝓔 → Prop
  | .reg μ L u P ε => ∀ γ w, w ∈ P.sat γ → Valid L γ w (total μ) (𝓔.pred .ro ε) (test o u γ ())
  | .lab μ L u M => ∀ γ w a, w ∈ M.at γ a → Valid L γ w (total μ) (read M a) (test o u γ a)
  | .eqReg b L u v P => (b = false ∨ NoFormula T) → ∀ γ w, w ∈ P.sat γ → Equal L γ w (test o u γ ()) (test o v γ ())
  | .eqLab b L u v M => (b = false ∨ NoFormula T) → ∀ γ w a, w ∈ M.at γ a → Equal L γ w (test o u γ a) (test o v γ a)

theorem adm_wk {A : S.Ty} (L : LTyR T.parts Γ l) (γ : I.env (A :: Γ)) (w) :
    adm L.wk γ w = adm L γ.1 w := by funext e; simp only [adm, LTyR.at_wk]

theorem read_wk {A : S.Ty} (L : LTyR T.parts Γ l) :
    read (L.wk (A := A)) = read L := by unfold read; rw [LTyR.fx_wk]

theorem adm_prod (L : LTyR T.parts Γ l) (K : LTyR T.parts Γ k) (γ w) :
    adm (.prod L K) γ w = Sum.elim (adm L γ w) (adm K γ w) := by funext x; cases x <;> rfl

theorem read_prod (L : LTyR T.parts Γ l) (K : LTyR T.parts Γ k) :
    read (.prod L K) = Sum.elim (read L) (read K) := by funext x; cases x <;> rfl

theorem Valid.drop {A : S.Ty} {δ : I.env (A :: Γ)} (h : Valid L.wk δ w t r x) :
    Valid L δ.1 w t r x := by simpa only [Valid, adm_wk, read_wk] using h

theorem Equal.drop {A : S.Ty} {δ : I.env (A :: Γ)} (h : Equal L.wk δ w x y) :
    Equal L δ.1 w x y := by
  have e : adm L.wk δ = adm L δ.1 := funext fun _ => adm_wk _ _ _
  simpa only [Equal, e] using h

theorem Valid.down {r' : Prop} (h : Valid L γ w t r x) (k : r' → r) : Valid L γ w t r' x :=
  Good.mono h id k (fun _ => id) (fun _ _ => id)

theorem Valid.narrow {K : LTyR T.parts Γ l} (h : Valid L γ w t r x) (k : SubD K L) :
    Valid K γ w t r x :=
  Good.mono h id id (fun a u => k.sound.1 γ a u) (fun a _ => (k.sound.2 a).1)

theorem Valid.seq (h : Valid L γ w t r x) (δ : Fx) :
    Valid (L.seq δ) γ w t (r ∧ δ.ro) x :=
  Good.mono h id And.left (fun _ u => by rwa [adm, LTyR.at_seq])
    (fun _ v u => by rw [read, LTyR.fx_seq_apply]; exact ⟨u, v.2⟩)

theorem Valid.frame {q z : LPart 𝔸 W T.Fml} {F : CAssn T Γ}
    (h : Valid L γ w t r x) (hq : q ∈ F.sat γ) (j : Join w q z) : Valid (L.star F) γ z t r x :=
  Good.mono h id id (fun _ u => by rw [adm, LTyR.at_star]; exact ⟨w, q, u, hq, j⟩)
    (fun _ _ u => by rwa [read, LTyR.fx_star])

theorem identical (h : Safe (adm L γ w) x) (k : x = y) : Equal L γ w x y :=
  ⟨h, k ▸ .eq _⟩

theorem Valid.equal (h : Valid L γ w t r x) (k : x = y) : Equal L γ w x y := identical h.safe k

theorem Equal.map {K : LTyR T.parts Γ l} (h : Equal L γ w x y)
    (k : ∀ a, L.at γ a ⊆ K.at γ a) : Equal K γ w x y :=
  ⟨Good.mono h.1 id id (fun a h => k a h) (fun _ _ => id),
    h.2.map fun a ⟨v, hv, hp⟩ => ⟨v, hv, k a hp⟩⟩

theorem Equal.frame {q z : LPart 𝔸 W T.Fml} {F : CAssn T Γ}
    (h : Equal L γ w x y) (hq : q ∈ F.sat γ) (j : Join w q z) : Equal (L.star F) γ z x y := by
  have add {v u : LPart 𝔸 W T.Fml} (hu : Join v q u) (a) (hp : adm L γ v a) :
      adm (L.star F) γ u a := by
    rw [adm, LTyR.at_star]; exact ⟨v, q, hp, hq, hu⟩
  refine ⟨Good.mono h.1 id id (add j) (fun _ _ => id), h.2.map ?_⟩
  rintro a ⟨v, ⟨p, ne, hv⟩, hp⟩
  obtain ⟨u, hu, hz⟩ := join_assoc hv j
  exact ⟨u, ⟨p, ne, hz⟩, add hu a hp⟩

theorem Equal.bind {K : LTyR T.parts Γ k} {u v : Answer (I.lab k)} (h : Equal K γ w u v)
    {s s' : I.lab k → Answer (I.lab l)}
    (hs : ∀ z a, z ∈ K.at γ a → Equal L γ z (s a) (s' a)) :
    Equal L γ w (u.thenDo s) (v.thenDo s') := Match.bind h hs

variable {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
  {s s' : CTm T Γ l (.lab k)} {f f' : CTm T Γ (.prod k m) (.lab m)}

theorem fixed (hs : Holds o (𝓔 := 𝓔) (.lab .part L s K))
    (hf : Holds o (𝓔 := 𝓔) (.lab .part (.prod K M) f M)) :
    Holds o (𝓔 := 𝓔) (.lab .part L (.fix s f) M) := by
  intro γ w a ha
  have h := hf γ w
  simp only [Valid, adm_prod, read_prod] at h
  exact (Good.iterate (P := adm M γ w) h a ha).then (hs γ w)

theorem fixed_eq {b : Bool} (hs : Holds o (𝓔 := 𝓔) (.eqLab b L s s' K))
    (hf : Holds o (𝓔 := 𝓔) (.eqLab b (.prod K M) f f' M)) :
    Holds o (𝓔 := 𝓔) (.eqLab b L (.fix s f) (.fix s' f') M) := by
  intro hb γ w a ha
  have prod : adm (.prod K M) γ = fun u => Sum.elim (adm K γ u) (adm M γ u) :=
    funext (adm_prod K M γ)
  have h := hf hb γ
  simp only [Equal, prod] at h
  have e : Equal K γ w (iter (test o f γ) a) (iter (test o f' γ) a) :=
    Match.iterate h a ha
  exact e.bind (hs hb γ)

variable {O : S.Ty} {N : LTyR T.parts (O :: Γ) m}
  {ρ : T.parts.ty O → T.parts.ty O → Prop} {hρ : ∀ (π : FinPerm 𝔸) x y, ρ x y → ρ (π • x) (π • y)}

theorem fixed_total (wf : WellFounded ρ) (hs : Holds o (𝓔 := 𝓔) (.lab .tot L s K))
    (hf : Holds o (𝓔 := 𝓔) (.lab .tot (.prod K.wk (N.lower ρ hρ)) f.wk N)) :
    Holds o (𝓔 := 𝓔) (.lab .tot L (.fix s f) N.ex) := by
  intro γ w a ha
  rw [LTyR.at_ex] at ha
  obtain ⟨n, hn⟩ := ha
  simp only [read, LTyR.fx_ex, test]
  induction n using wf.induction generalizing a with
  | h n ih =>
    rw [unroll]
    have h := hf (γ,n) w a hn
    rw [test_wk] at h
    refine Good.then h (fun x hx => ?_)
    cases x with
    | inl x =>
      change w ∈ K.wk.at (γ,n) x at hx
      rw [LTyR.at_wk] at hx
      change Valid L γ w _ (read (K.wk (A := O)) x) (test o s γ x)
      rw [read_wk]
      exact hs γ w x hx
    | inr x =>
      change w ∈ (N.lower ρ hρ).at (γ,n) x at hx
      rw [LTyR.at_lower] at hx
      obtain ⟨j, hj, hx⟩ := hx
      change Valid L γ w _ (read (N.lower ρ hρ) x) _
      rw [read, LTyR.fx_lower]
      exact ih j hj x hx

theorem fixed_unique {b : Bool} {u : CTm T Γ l (.lab m)} (wf : WellFounded ρ)
    (hf : Holds o (𝓔 := 𝓔) (.lab .part (.prod K.wk (N.lower ρ hρ)) f.wk N))
    (hu : Holds o (𝓔 := 𝓔) (.eqLab b L u (f.ssubst (.pair s u)) N.ex)) :
    Holds o (𝓔 := 𝓔) (.eqLab b L u (.fix s f) N.ex) := by
  intro hb γ w a ha
  refine ⟨(hu hb γ w a ha).1, ?_⟩
  rw [LTyR.at_ex] at ha
  obtain ⟨n, hn⟩ := ha
  induction n using wf.induction generalizing a with
  | h n ih =>
    have e := (hu hb γ w a (by rw [LTyR.at_ex]; exact ⟨n, hn⟩)).2
    apply e.trans
    rw [test_ssubst]
    simp only [test]
    rw [unroll]
    have h := hf (γ,n) w a hn
    rw [test_wk] at h
    refine Agrees.prefix (Good.safe h) (fun x hx => ?_)
    cases x with
    | inl _ => exact .eq _
    | inr x =>
      change w ∈ (N.lower ρ hρ).at (γ,n) x at hx
      rw [LTyR.at_lower] at hx
      obtain ⟨j, hj, hx⟩ := hx
      exact ih j hj x hx

end SSA.RestrictiveTest
