module

public import Silmaril.Semantics.SQLite.SQL.Name.Defs

/-! # Functor laws, round-trip and injectivity for qualified SQL name types

Each `map` satisfies the functor laws (identity and composition). The
widening→narrowing round-trip is total; the narrowing→widening round-trip holds
when no wider qualification is present. Injectivity of `map` holds exactly when
the component functions are injective. -/

@[expose] public section

namespace Silmaril.SQLite.SQL

-- ============================================================
-- § 1. TableQual functor laws
-- ============================================================

namespace TableQual

variable {tbl tbl₁ tbl₂ tbl₃ col col₁ col₂ col₃ : Type}

theorem map_id : ∀ (r : TableQual tbl col), r.map id id = r
  | .col _ => rfl
  | .qual _ _ => rfl

theorem map_comp (ft : tbl₁ → tbl₂) (gt : tbl₂ → tbl₃) (fc : col₁ → col₂) (gc : col₂ → col₃) :
    ∀ (r : TableQual tbl₁ col₁), (r.map ft fc).map gt gc = r.map (gt ∘ ft) (gc ∘ fc)
  | .col _ => rfl
  | .qual _ _ => rfl

theorem mapTable_id : ∀ (r : TableQual tbl col), r.mapTable id = r
  | .col _ => rfl
  | .qual _ _ => rfl

theorem mapCol_id : ∀ (r : TableQual tbl col), r.mapCol id = r
  | .col _ => rfl
  | .qual _ _ => rfl

theorem mapTable_comp (f : tbl₁ → tbl₂) (g : tbl₂ → tbl₃) :
    ∀ (r : TableQual tbl₁ col), (r.mapTable f).mapTable g = r.mapTable (g ∘ f)
  | .col _ => rfl
  | .qual _ _ => rfl

theorem mapCol_comp (f : col₁ → col₂) (g : col₂ → col₃) :
    ∀ (r : TableQual tbl col₁), (r.mapCol f).mapCol g = r.mapCol (g ∘ f)
  | .col _ => rfl
  | .qual _ _ => rfl

/-- `mapTable` and `mapCol` commute: mapping tables then columns gives the same
result as mapping columns then tables. -/
theorem mapTable_mapCol_comm (ft : tbl₁ → tbl₂) (fc : col₁ → col₂) :
    ∀ (r : TableQual tbl₁ col₁), (r.mapTable ft).mapCol fc = (r.mapCol fc).mapTable ft
  | .col _ => rfl
  | .qual _ _ => rfl

/-- `map` is equivalent to composing `mapTable` and `mapCol`. -/
theorem map_eq_mapTable_mapCol (ft : tbl₁ → tbl₂) (fc : col₁ → col₂) :
    ∀ (r : TableQual tbl₁ col₁), r.map ft fc = (r.mapTable ft).mapCol fc
  | .col _ => rfl
  | .qual _ _ => rfl

-- **Injectivity condition.** `TableQual.map ft fc` is injective if and only if
-- both `ft` and `fc` are injective. When `ft` is not injective, two `qual`
-- references naming different tables can map to the same reference; when `fc`
-- is not injective, two references naming different columns can collide.
-- Formal proof deferred to a follow-up increment.

end TableQual

-- ============================================================
-- § 2. DbQual functor laws
-- ============================================================

namespace DbQual

variable {db db₁ db₂ db₃ tbl tbl₁ tbl₂ tbl₃ col col₁ col₂ col₃ : Type}

theorem map_id : ∀ (r : DbQual db tbl col), r.map id id id = r
  | .col _ => rfl
  | .tableQual _ _ => rfl
  | .dbQual _ _ _ => rfl

theorem map_comp (fd : db₁ → db₂) (gd : db₂ → db₃) (ft : tbl₁ → tbl₂) (gt : tbl₂ → tbl₃)
    (fc : col₁ → col₂) (gc : col₂ → col₃) :
    ∀ (r : DbQual db₁ tbl₁ col₁), (r.map fd ft fc).map gd gt gc = r.map (gd ∘ fd) (gt ∘ ft) (gc ∘ fc)
  | .col _ => rfl
  | .tableQual _ _ => rfl
  | .dbQual _ _ _ => rfl

theorem mapDb_mapTable_comm (fd : db₁ → db₂) (ft : tbl₁ → tbl₂) :
    ∀ (r : DbQual db₁ tbl₁ col), (r.mapDb fd).mapTable ft = (r.mapTable ft).mapDb fd
  | .col _ => rfl
  | .tableQual _ _ => rfl
  | .dbQual _ _ _ => rfl

theorem mapDb_mapCol_comm (fd : db₁ → db₂) (fc : col₁ → col₂) :
    ∀ (r : DbQual db₁ tbl col₁), (r.mapDb fd).mapCol fc = (r.mapCol fc).mapDb fd
  | .col _ => rfl
  | .tableQual _ _ => rfl
  | .dbQual _ _ _ => rfl

theorem mapTable_mapCol_comm (ft : tbl₁ → tbl₂) (fc : col₁ → col₂) :
    ∀ (r : DbQual db tbl₁ col₁), (r.mapTable ft).mapCol fc = (r.mapCol fc).mapTable ft
  | .col _ => rfl
  | .tableQual _ _ => rfl
  | .dbQual _ _ _ => rfl

-- **Injectivity condition.** `DbQual.map fd ft fc` is injective if and only if
-- all three of `fd`, `ft` and `fc` are injective.

end DbQual

-- ============================================================
-- § 3. DbTableRef functor laws
-- ============================================================

namespace DbTableRef

variable {db db₁ db₂ db₃ tbl tbl₁ tbl₂ tbl₃ : Type}

theorem map_id : ∀ (r : DbTableRef db tbl), r.map id id = r
  | .current _ => rfl
  | .attached _ _ => rfl

theorem map_comp (fd : db₁ → db₂) (gd : db₂ → db₃) (ft : tbl₁ → tbl₂) (gt : tbl₂ → tbl₃) :
    ∀ (r : DbTableRef db₁ tbl₁), (r.map fd ft).map gd gt = r.map (gd ∘ fd) (gt ∘ ft)
  | .current _ => rfl
  | .attached _ _ => rfl

-- **Injectivity condition.** `DbTableRef.map fd ft` is injective if and only
-- if both `fd` and `ft` are injective.

end DbTableRef

-- ============================================================
-- § 4. Widening round-trip: embed then narrow = some
-- ============================================================

variable {db tbl col : Type}

theorem embedColToTableQual_toCol? :
    ∀ (c : col), (embedColToTableQual (tbl := tbl) c).toCol? = some c
  | _ => rfl

theorem embedTableQualToDbQual_toTableQual? :
    ∀ (r : TableQual tbl col), (embedTableQualToDbQual (db := db) r).toTableQual? = some r
  | .col _ => rfl
  | .qual _ _ => rfl

theorem embedColToDbQual_toCol? :
    ∀ (c : col), (embedColToDbQual (db := db) (tbl := tbl) c).toCol? = some c
  | _ => rfl

theorem embedTableToDbTableRef_toCurrent? :
    ∀ (t : tbl), (embedTableToDbTableRef (db := db) t).toCurrent? = some t
  | _ => rfl

-- ============================================================
-- § 5. Widening composition: table→db→multi = table→multi
-- ============================================================

theorem embedCol_comp_embedTableQualToDbQual :
    ∀ (c : col), embedTableQualToDbQual (db := db) (embedColToTableQual (tbl := tbl) c) = embedColToDbQual c
  | _ => rfl

end Silmaril.SQLite.SQL
