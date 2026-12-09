module

public import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Trace.Defs
import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Thms
import Silmaril.Cerberus.Bmc.CoreVariadic.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedGuardReadout.Trace

open Silmaril.Cerberus Core Core.Dynamics
open Bmc Bmc.CoreAdapter Bmc.CoreVariadic Bmc.InitializedGuardReadout
open Bmc.InitializedPointers Bmc.Preexec Bmc.PreexecCat
open Bmc.DirectScalarCandidate (sequenceSites armSequenceSites)
open Bmc.InitializedPointerEnv (LocalBindings letSites armLetSites)

variable {a : Type} {file : Program} {fuel : Nat} {results : ReadCells}

/-- The same derivation can retain its lexical action data rather than only its IDs. -/
theorem of_collects {env : Env} {p : Path} {e : E Codec.wireModel a} {ids : List Preexec.ActionId}
    (h : Collects file fuel results env p e ids) :
    ∃ rows, Trace file fuel results env p e rows ∧ rows.map (fun r => pathId r.1.1) = ids := by
  refine CollectsWith.rec
    (motive_1 := fun env p e ids _ => ∃ rows, Trace file fuel results env p e rows ∧ rows.map (fun r => pathId r.1.1) = ids)
    (motive_2 := fun env p i es ids _ => ∃ rows, CollectsWithArms file fuel results (fun env o => (o, env)) env p i es rows ∧
      rows.map (fun r => pathId r.1.1) = ids)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intros; exact ⟨[], .pure, rfl⟩
  · intros; exact ⟨[_], .action, rfl⟩
  · intro _ _ _ _ _ _ _ _ he _ ⟨rows, ht, hm⟩
    exact ⟨rows, .branch he ht, hm⟩
  · intro _ _ _ _ _ _ _ _ _ _ he hb _ ⟨rows, ht, hm⟩
    exact ⟨rows, .let_ he hb ht, hm⟩
  · intro _ _ _ _ _ _ _ _ _ he _ _ ⟨l, hl, hm⟩ ⟨r, hr, hn⟩
    exact ⟨l ++ r, .weak he hl hr, by simp [hm, hn]⟩
  · intro _ _ _ _ _ _ _ _ _ he _ _ ⟨l, hl, hm⟩ ⟨r, hr, hn⟩
    exact ⟨l ++ r, .strong he hl hr, by simp [hm, hn]⟩
  · intro _ _ _ _ _ _ ⟨rows, ht, hm⟩
    exact ⟨rows, .bound ht, hm⟩
  · intro _ _ _ _ _ _ ⟨rows, ht, hm⟩
    exact ⟨rows, .par ht, hm⟩
  · intros; exact ⟨[], .nil, rfl⟩
  · intro _ _ _ _ _ _ _ _ _ ⟨l, hl, hm⟩ ⟨r, hr, hn⟩
    exact ⟨l ++ r, .cons hl hr, by simp [hm, hn]⟩

private def Scoped (env : Env) (o : Visit a) (os : List (Occurrence Codec.wireModel a))
    (seqs : List (DirectScalarCandidate.SeqSite Codec.wireModel a))
    (lets : List (InitializedPointerEnv.LetSite Codec.wireModel a)) : Prop :=
  o.1 ∈ os ∧ ∃ binds, o.2 = extendEnv binds env ∧ ∀ b ∈ binds, ∃ pat value bs,
    ((∃ q x y, (q, pat, x, y) ∈ seqs ∧ o.1 ∈ occurrences (child q 1) y) ∨
     (∃ q x, (q, pat, x) ∈ lets ∧ o.1 ∈ occurrences (child q 0) x)) ∧
      matchPattern pat value = some bs ∧ b ∈ bs

private theorem Scoped.mono {env : Env} {o : Visit a} {os os' seqs seqs' lets lets'}
    (h : Scoped env o os seqs lets) (ho : ∀ x ∈ os, x ∈ os')
    (hs : ∀ x ∈ seqs, x ∈ seqs') (hl : ∀ x ∈ lets, x ∈ lets') : Scoped env o os' seqs' lets' := by
  obtain ⟨hm, binds, he, hb⟩ := h
  refine ⟨ho _ hm, binds, he, ?_⟩
  intro b hmem
  obtain ⟨pat, value, bs, hsite, hmatch, hbind⟩ := hb b hmem
  refine ⟨pat, value, bs, ?_, hmatch, hbind⟩
  rcases hsite with ⟨q, x, y, hs', ho'⟩ | ⟨q, x, hl', ho'⟩
  · exact .inl ⟨q, x, y, hs _ hs', ho'⟩
  · exact .inr ⟨q, x, hl _ hl', ho'⟩

private theorem Scoped.extend {env : Env} {o : Visit a} {os seqs lets} {bs : Bindings}
    (h : Scoped (extendEnv bs env) o os seqs lets)
    (hbs : ∀ b ∈ bs, ∃ pat value bs',
      ((∃ q x y, (q, pat, x, y) ∈ seqs ∧ o.1 ∈ occurrences (child q 1) y) ∨
       (∃ q x, (q, pat, x) ∈ lets ∧ o.1 ∈ occurrences (child q 0) x)) ∧
        matchPattern pat value = some bs' ∧ b ∈ bs') : Scoped env o os seqs lets := by
  obtain ⟨ho, binds, he, hf⟩ := h
  exact ⟨ho, binds ++ bs, by simpa [extendEnv, List.foldr_append] using he,
    fun b hb => (List.mem_append.mp hb).elim (hf b) (hbs b)⟩

private theorem sequence_match {p : Path} {env body : Env} {pat : Pattern Sym}
    (h : sequenceEnv results p env pat = some body) :
    body = env ∨ ∃ z bs, results p = some z ∧
      matchPattern pat (DirectScalarCandidate.specifiedInt z) = some bs ∧ body = extendEnv bs env := by
  unfold sequenceEnv at h
  split at h
  · exact .inl (Option.some.inj h).symm
  · rename_i s
    cases hz : results p with
    | none => simp [hz] at h
    | some z =>
      simp only [hz, Option.bind_some] at h
      change some (extendEnv [(s, DirectScalarCandidate.specifiedInt z)] env) = some body at h
      exact .inr ⟨z, _, rfl, rfl, (Option.some.inj h).symm⟩
  · contradiction

private theorem scoped_seq {env body : Env} {p : Path} {pat : Pattern Sym} {x y : E Codec.wireModel a}
    {l r : List (Visit a)} (h : sequenceEnv results p env pat = some body)
    (hl : ∀ o ∈ l, Scoped env o (occurrences (child p 0) x) (sequenceSites (child p 0) x) (letSites (child p 0) x))
    (hr : ∀ o ∈ r, Scoped body o (occurrences (child p 1) y) (sequenceSites (child p 1) y) (letSites (child p 1) y)) :
    ∀ o ∈ l ++ r, Scoped env o (occurrences (child p 0) x ++ occurrences (child p 1) y)
      ((p, pat, x, y) :: (sequenceSites (child p 0) x ++ sequenceSites (child p 1) y))
      (letSites (child p 0) x ++ letSites (child p 1) y) := by
  intro o ho
  rcases List.mem_append.mp ho with ho | ho
  · exact (hl o ho).mono (fun _ => List.mem_append_left _) (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h))
      (fun _ => List.mem_append_left _)
  · have hscope : Scoped body o (occurrences (child p 0) x ++ occurrences (child p 1) y)
        ((p, pat, x, y) :: (sequenceSites (child p 0) x ++ sequenceSites (child p 1) y))
        (letSites (child p 0) x ++ letSites (child p 1) y) :=
      (hr o ho).mono (fun _ => List.mem_append_right _)
      (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) (fun _ => List.mem_append_right _)
    rcases sequence_match h with he | ⟨z, bs, _, hm, he⟩
    · simpa only [he] using hscope
    · rw [he] at hscope
      exact hscope.extend (fun b hb => ⟨pat, _, bs, .inl ⟨p, x, y, List.mem_cons_self, (hr o ho).1⟩, hm, hb⟩)

private theorem scope {env : Env} {p : Path} {e : E Codec.wireModel a} {rows : List (Visit a)}
    (h : Trace file fuel results env p e rows) (o : Visit a) (ho : o ∈ rows) :
    Scoped env o (occurrences p e) (sequenceSites p e) (letSites p e) := by
  refine CollectsWith.rec
    (motive_1 := fun env p e rows _ => ∀ o ∈ rows, Scoped env o (occurrences p e) (sequenceSites p e) (letSites p e))
    (motive_2 := fun env p i es rows _ => ∀ o ∈ rows,
      Scoped env o (armOccurrences p i es) (armSequenceSites p i es) (armLetSites p i es))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h o ho
  · simp
  · intro env p ann act o ho
    cases List.mem_singleton.mp ho
    refine ⟨?_, [], rfl, by simp⟩
    simp [occurrences]
  · intro env p ann cond x y b ids _ _ ih o ho
    rw [occurrences, sequenceSites, letSites]
    cases b
    · exact (ih o ho).mono (fun _ => List.mem_append_right _) (fun _ => List.mem_append_right _) (fun _ => List.mem_append_right _)
    · exact (ih o ho).mono (fun _ => List.mem_append_left _) (fun _ => List.mem_append_left _) (fun _ => List.mem_append_left _)
  · intro env p ann pann s rhs x b bs ids _ hm _ ih o ho
    rw [occurrences, sequenceSites, letSites]
    exact ((ih o ho).mono (fun _ h => h) (fun _ h => h) (fun _ => List.mem_cons_of_mem _)).extend
      (fun c hc => ⟨_, _, bs, .inr ⟨p, x, List.mem_cons_self, (ih o ho).1⟩, hm, hc⟩)
  · intro env body p ann pat x y xs ys hm _ _ hl hr
    rw [occurrences, sequenceSites, letSites]
    exact scoped_seq hm hl hr
  · intro env body p ann pat x y xs ys hm _ _ hl hr
    rw [occurrences, sequenceSites, letSites]
    exact scoped_seq hm hl hr
  · intro env p ann x ids _ ih
    rwa [occurrences, sequenceSites, letSites]
  · intro env p ann xs ids _ ih
    rwa [occurrences, sequenceSites, letSites]
  · simp
  · intro env p i x xs l r _ _ hl hr o ho
    rw [armOccurrences, armSequenceSites, armLetSites]
    rcases List.mem_append.mp ho with ho | ho
    · exact (hl o ho).mono (fun _ => List.mem_append_left _) (fun _ => List.mem_append_left _) (fun _ => List.mem_append_left _)
    · exact (hr o ho).mono (fun _ => List.mem_append_right _) (fun _ => List.mem_append_right _) (fun _ => List.mem_append_right _)

theorem local_bindings {env : Env} {e : E Codec.wireModel a} {rows : List (Visit a)}
    (h : Trace file fuel results env [] e rows) (o : Visit a) (ho : o ∈ rows) :
    o.1 ∈ occurrences [] e ∧ ∃ bs, o.2 = extendEnv bs env ∧ LocalBindings e o.1 bs :=
  scope h o ho

private theorem load_pointer {a : Type} (act : PolarizedAction Codec.wireModel a BaseType Sym)
    (ptr : Sym) (h : CoreDirectData.loadShape (.mk [] (.action act)) = some (.int, ptr)) :
    ∃ ann, pointerExpr act = some (.mk ann (.object .pointer) (.sym ptr)) := by
  generalize he : (Expr.mk [] (.action act) : E Codec.wireModel a) = e at h
  unfold CoreDirectData.loadShape at h
  split at h
  · cases he; cases h; exact ⟨_, rfl⟩
  · contradiction

private theorem store_pointer {a : Type} (act : PolarizedAction Codec.wireModel a BaseType Sym)
    (ptr rhs : Sym) (h : CoreDirectData.storeShape (.mk [] (.action act)) = some (.int, ptr, rhs)) :
    ∃ ann, pointerExpr act = some (.mk ann (.object .pointer) (.sym ptr)) := by
  generalize he : (Expr.mk [] (.action act) : E Codec.wireModel a) = e at h
  unfold CoreDirectData.storeShape at h
  split at h
  · cases he; cases h; exact ⟨_, rfl⟩
  · contradiction

private theorem operand_pointer {a : Type} (act : PolarizedAction Codec.wireModel a BaseType Sym) (ptr : Sym)
    (h : operand act = some (.load ptr) ∨ operand act = some (.store ptr)) :
    ∃ ann, pointerExpr act = some (.mk ann (.object .pointer) (.sym ptr)) := by
  unfold operand at h
  split at h
  · rcases h with h | h <;> cases h
  · dsimp only at h
    split at h
    · rename_i hl
      rcases h with h | h <;> cases h
      exact load_pointer _ _ hl
    · rename_i hs _
      rcases h with h | h <;> cases h
      exact store_pointer _ _ _ hs
    · rcases h with h | h <;> cases h

variable {σ : Type} {param : ScalarParamInit.Parameter} {input : ScalarParamInit.ScalarInputs param}
  {keys : CoreDirectData.InputKeys} {e : E Codec.wireModel a} {p : InitializedCandidate.Profile σ param input keys e}
  {env : Env} {t : TargetInt}

private theorem occurrence_index {o : Occurrence Codec.wireModel a} (hm : o ∈ occurrences [] e) :
    ∃ i : Vertex p.body.metadata.preexec, (occurrences [] e)[i.val]? = some o := by
  let m := p.body.metadata
  have h := (generate_direct_exact _ _ _ p.body.checked).2.1.rows
  change List.Forall₂ RowMatches (occurrences [] e) m.rows at h
  have hlen := (List.forall₂_iff_get.mp h).1
  have hrows : m.rows.length = (ids m.preexec).length := by
    simpa [ids] using congrArg List.length m.aligned
  obtain ⟨i, hi, ho⟩ := List.mem_iff_getElem.mp hm
  exact ⟨⟨i, (hlen.trans hrows) ▸ hi⟩, (List.getElem?_eq_getElem hi).trans (congrArg some ho)⟩

theorem projected_pointer {rows : List (Visit a)}
    (h : Trace file fuel results env [] e rows) (c : Projection p (InitializedPointerEnv.snapshot env) t)
    (obs : WitnessInputs p) (row : Visit a) (hm : row ∈ rows) (ptr : Sym)
    (hp : operand row.1.2 = some (.load ptr) ∨ operand row.1.2 = some (.store ptr)) :
    ∃ (i : Vertex p.body.metadata.preexec) (ann : List Annot) (fields : ObjectFields),
      (occurrences [] e)[i.val]? = some row.1 ∧
      pointerExpr row.1.2 = some (.mk ann (.object .pointer) (.sym ptr)) ∧
      c.cells i = .memory fields ∧
      (c.inputs obs).span i = ⟨fields.address, ⟨fields.address.index + ((t.bytes : Int) - 1)⟩⟩ ∧
      (c.inputs obs).sites i = some ⟨.int, fields.address.index, t.lo, t.hi⟩ ∧
      ∀ depth, evalUpdate ∅ (depth + 1) file (.mk ann () (.sym ptr)) row.2 =
        .ok (.object (.pointer (.allocated fields.provenance fields.address.index))) := by
  obtain ⟨ho, bs, he, hb⟩ := local_bindings h row hm
  obtain ⟨i, hi⟩ := occurrence_index (p := p) ho
  obtain ⟨ann, ha⟩ := operand_pointer _ _ hp
  obtain ⟨f, hc, _, _, hf⟩ := InitializedPointerEnv.retained_resolves c i row.1 ptr hi hp bs hb
  refine ⟨i, ann, f, hi, ha, hc, ?_, ?_, fun depth => ?_⟩
  · simp [Projection.inputs, hc, Cell.addressSpan]
  · simp [Projection.inputs, hc, Cell.site]
  · rw [he]
    exact hf depth file

end Silmaril.Proofs.Cerberus.Bmc.InitializedGuardReadout.Trace
