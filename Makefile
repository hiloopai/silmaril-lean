# Lake owns Lean dependencies and incremental compilation. This file stages tools
# and provides short commands for the release checks.
.DEFAULT_GOAL := tools
LAKE ?= lake
PYTHON ?= python3
CARGO ?= cargo
PROJECT_TARGET = $(or $(CARGO_TARGET_DIR),tools/silmaril-project/target)
WASM_TOOLS := wasm-as wasm-dis wasm-opt wasm-merge wasm-shell wasm-ctor-eval wasm-metadce

.PHONY: compiler-explorer-check compiler-explorer-unit-check compiler-explorer-evidence-check compiler-explorer-serve logic-graph-check lean-ndjson-check tools stage library cache scope check release-check process-check process-gates project-lean project-tool project-registry project-check acceptor-report pages elf-check sqlelf-check demo demo-process demo-sha256 help

tools:
	$(LAKE) build --wfail $(WASM_TOOLS)
	$(MAKE) stage

stage:
	@mkdir -p build/bin
	@for tool in $(WASM_TOOLS); do \
		test -x ".lake/build/bin/$$tool" || { echo "Missing $$tool; run make tools" >&2; exit 1; }; \
	done
	@for tool in $(WASM_TOOLS); do ln -sf "../../.lake/build/bin/$$tool" "build/bin/$$tool"; done
	cp scripts/sil build/bin/sil
	chmod +x build/bin/sil

library:
	$(LAKE) build --wfail Silmaril SilmarilSpecTec SilmarilSpecTecMeta SilmarilWasiWit SilmarilWasmProject SilmarilLogicGraphData

# Everything `make check` builds; a recorded build publishes exactly these. A pull
# request narrows it to what its diff can change (`make scope`).
# The Cerberus tests and executables (docs/projects/cerberus.md).
CERBERUS_TARGETS := CerberusTests cerb-lean ail-lean core-lean core-elab cfront \
	ci_cerberus_genuine_oracle ci_cerberus_elaboration_oracle ci_cerberus_integer_cast \
	ci_cerberus_parameter_call ci_cjson_array_size_context ci_cjson_array_item_context ci_cjson_array_item_machine
# The C compiler's executables (docs/projects/compilers/ccomp.md).
CCOMP_TARGETS := ccomp ccomp-legacy ccomp-verified csem decompile
CHECK_TARGETS ?= sqlite_file_format_compatibility sqlite_lean sqlite_image_lean sqlite_vacuum_lean Silmaril SilmarilSpecTec SilmarilSpecTecMeta SilmarilWasiWit SilmarilWasmProject SilmarilLogicGraphData ProjectSelfTest wasm-pages elf-pages sqlelf-pages wasm-region-map $(WASM_TOOLS) wasm-shell-lean $(CERBERUS_TARGETS) SysVTvExample CompilesToExamples cexplorer-export $(CCOMP_TARGETS)
MULTIPART_JSONL_TARGETS := MultipartJsonlPages MultipartJsonlConcordance \
	+Silmaril.Formats.Multipart.Jsonl.Concordance.Thms \
	+Silmaril.Formats.Multipart.Jsonl.Concordance.Capture
CHECK_TARGETS += $(MULTIPART_JSONL_TARGETS)
# Redis typed choice-trace proofs and executable fixture.
CHECK_TARGETS += +Silmaril.Servers.Redis.Trace.Typed.Thms
CHECK_TARGETS += +Silmaril.Formats.Car.Thms +Silmaril.Formats.Dasl.Car.Thms
CHECK_TARGETS += +Silmaril.Formats.Email.Eml.Audits
CHECK_TARGETS += sqlite-whole-image-regression +Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms
CHECK_TARGETS += +Silmaril.Formats.Sqlite.Integrity.Rootless.Thms
CHECK_TARGETS += sqlite-reports-regression +Silmaril.Formats.Sqlite.Integrity.Report.Thms
CHECK_TARGETS += sqlar-lean +Silmaril.Cli.Spec.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Native.Thms +Silmaril.Apps.Sqlar.Thms
CHECK_TARGETS += sqlite-result-csv-regression +Silmaril.Formats.Sqlite.ResultInterop.Csv.Checks
CHECK_TARGETS += sqlite-result-parquet-regression +Silmaril.Formats.Sqlite.ResultInterop.Parquet.Checks
CHECK_TARGETS += sqlite-result-text-regression +Silmaril.Formats.Sqlite.ResultInterop.Utf8.Checks
CHECK_TARGETS += sqlite-result-text-parquet-regression +Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Checks
CHECK_TARGETS += sqlite-projection-parquet-regression +Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.Checks
CHECK_TARGETS += +Silmaril.X86.PureLeaf.Thms +Silmaril.X86.PureLeaf.CFG.Thms sqlite-pure-propose
X86_ABI_TARGETS := +Silmaril.X86.ABI +Silmaril.X86.ABI.Examples +Silmaril.X86.ABI.Contract.Examples \
	+Silmaril.X86.ABI.Bridge.Examples \
	+Silmaril.X86.ABI.SysV.Examples.Thms +Silmaril.X86.ABI.SysV.Contract.Examples.Thms
X86_ABI_SCOPE := Silmaril +Silmaril.X86.ABI +Silmaril.X86.ABI.% +Silmaril.Proofs.X86.ABI.%
X86_ABI_TESTS := tests/x86/abi-indexed tests/x86/abi-linux tests/x86/abi-sysv
CHECK_TARGETS += +Silmaril.Proofs.Semantics.ModuleTranslation.Link.Checks \
	+Silmaril.Proofs.Elf.Link.Translation.Checks
CHECK_TARGETS += +Silmaril.Elf.Corpus.SqliteJulianDay.Thms
CHECK_TARGETS += +Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Thms
SQLITE_SOURCE_SPEC_TARGETS := +Silmaril.Compiler.C.PureSpec.Sqlite.Thms \
	+Silmaril.Semantics.FunctionBag.Spec.Thms +Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Thms
CHECK_TARGETS += $(SQLITE_SOURCE_SPEC_TARGETS)
SQLITE_NAMED_BAG_TARGET := +Silmaril.Semantics.FunctionBag.Spec.Typed.Defs
CHECK_TARGETS += $(SQLITE_NAMED_BAG_TARGET)
SQLITE_TIMEOUT_SOURCE_TARGET := +Silmaril.Compiler.C.PureSpec.Sqlite.Timeout.Thms
CHECK_TARGETS += $(SQLITE_TIMEOUT_SOURCE_TARGET)
SQLITE_DIAGNOSTIC_PREDICATE_TARGETS := +Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.Thms \
	+Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates.Thms
CHECK_TARGETS += $(SQLITE_DIAGNOSTIC_PREDICATE_TARGETS)
CHECK_TARGETS += +Silmaril.Elf.Corpus.SqliteTranslationRecord.Checks
CHECK_TARGETS += +Silmaril.Elf.LeafBundle.Thms +Silmaril.Elf.LeafBundle.Dasl.Thms
CHECK_TARGETS += +Silmaril.Elf.LeafBundle.Canonical.Checks
CHECK_TARGETS += +Silmaril.Elf.Corpus.SqliteAssembly.Checks +Silmaril.Elf.Corpus.SqliteAssembly.MultiLineChecks
SQLITE_LEMON_ACTIONS_TARGET := +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Thms
SQLITE_LEMON_LOGICAL_TARGET := +Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Thms
SQLITE_LEMON_LOOKAHEAD_TARGET := +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Thms
SQLITE_LEMON_FIRST_TARGET := +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.Thms
SQLITE_LEMON_AUTOMATON_TARGET := +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Thms
SQLITE_LEMON_TARGETS := sqlite-lemon-tables +Silmaril.Formats.Lemon.Runtime.Tests \
	+Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Thms \
	+Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Emitted.Thms \
	+Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Pinned.Thms \
	+Silmaril.Formats.Lemon.Runtime.Execution.Thms +Silmaril.Formats.Lemon.Table.Thms \
	+Silmaril.Formats.Lemon.Table.Runtime.Thms +Silmaril.Formats.Lemon.Table.Runtime.Push.Thms \
	+Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Tests \
	+Silmaril.Formats.Lemon.Semantics.Tests
SQLITE_LEMON_TARGETS += $(SQLITE_LEMON_AUTOMATON_TARGET) $(SQLITE_LEMON_FIRST_TARGET) \
	$(SQLITE_LEMON_LOOKAHEAD_TARGET) $(SQLITE_LEMON_ACTIONS_TARGET) $(SQLITE_LEMON_LOGICAL_TARGET) \
	+Silmaril.Formats.Lemon.Table.Construction.Actions.Tests
CHECK_TARGETS += $(SQLITE_LEMON_TARGETS)
CHECK_TARGETS += +Silmaril.Proofs.Semantics.FunctionBag.Example +Silmaril.Machine.FunctionBag.Defs
CHECK_TARGETS += +Silmaril.Semantics.FunctionBag.Graph.Thms \
	+Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Graph.Examples
CHECK_TARGETS += +Silmaril.Wasm.Execution.Core.MemoryProfile.Thms LetIterPackingImportTests LetIterWeakTreeSoundnessTests PEGCoreTests
CHECK_TARGETS += +Silmaril.Wasm.Link.Relational.Checks +Silmaril.Wasm.Link.JcoRef.Fixture.Thms
CHECK_TARGETS += PEGIRBridgeTests PEGForwardCFGTests
CHECK_TARGETS += DuoidalTests
CHECK_TARGETS += BLCTuringExperiment
CHECK_TARGETS += PeggyDialectTests
CHECK_TARGETS += PeggyEggTests PeggySimpleValidationTests
CHECK_TARGETS += PeggyFieldHeapTests PeggyFieldHeapLinearizeTests
CHECK_TARGETS += +Silmaril.Logic.ACL2.Dependencies.Defs
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Step.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Tests
CHECK_TARGETS += +Silmaril.Languages.DateTime.Tests
CHECK_TARGETS += +Silmaril.Semantics.MaurerMachine.Audits

CHECK_TARGETS += PeggyInstitutionTests PeggySortMapTests
CHECK_TARGETS += PeggyEquationalTests
CHECK_TARGETS += PEGRulesTests
CHECK_TARGETS += PEGCanonicalWhileTests
CHECK_TARGETS += +Silmaril.SSA.Isotope.LetParIter.Refinement.Thms
CHECK_TARGETS += +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Axioms
CHECK_TARGETS += +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.Axioms
CHECK_TARGETS += +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Axioms
CHECK_TARGETS += +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Axioms
CHECK_TARGETS += +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Renaming.Axioms
CHECK_TARGETS += +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.ComparisonAxioms
CHECK_TARGETS += DatetimeFalsehoodClockTests
CHECK_TARGETS += +Silmaril.Formats.Tokenization.Institution.Thms
CHECK_TARGETS += +Silmaril.Formats.Tokenization.Institution.Examples
CHECK_TARGETS += +Silmaril.Formats.Tokenization.Category.Thms
CHECK_TARGETS += +Silmaril.Formats.Tokenization.Examples.SExpr

SQLITE_LEMON_SOURCE_TARGET := +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Thms
SQLITE_LEMON_TARGETS += $(SQLITE_LEMON_SOURCE_TARGET)
SQLITE_LEMON_CONTROL := +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.Thms
SQLITE_LEMON_TARGETS += $(SQLITE_LEMON_CONTROL)
SQLITE_LEMON_TARGETS += +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.SourceLoop.Thms
SQLITE_LEMON_TARGETS += +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.SourceLoop.Sequence.Thms \
	+Silmaril.Formats.Lemon.Semantics.Execution.SourceLoop.Thms
SQLITE_LEMON_TARGETS += +Silmaril.Formats.Lemon.Semantics.Execution.SourceLoop.Acceptance.Thms
SQLITE_LEMON_TARGETS += +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.SourceLoop.Acceptance.Thms
SQLITE_LEMON_TARGETS += +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.GrammarSource.Thms

# Files Lake never reads. Source gates and standalone tool checks are separate.
# tests/lem, tests/hol4 and tests/isabelle hold the Lem, HOL4 and Isabelle fixtures and drivers
# that the project guides (docs/projects/logic) run by hand against pinned external provers; no
# check recipe or workflow runs them, and their .lean files are no Lake module.
SCOPE_EXCLUDE := 'docs/**' '**/*.md' 'scripts/**' 'apps/**' 'problems/**' 'specs/wasm/**' \
	'tools/process-release/**' 'tools/verification-projects/**' 'tools/silmaril-project/**' \
	'tools/c-tv/**' 'tools/x86-lift/**' 'tools/litmus-x86/**' 'tools/litmus-run/**' 'examples/litmus-c/**' \
	'tools/sqlite-call-graph/**' 'references.bib' 'tests/lem/**' 'tests/hol4/**' 'tests/isabelle/**' \
	regions.toml $(foreach dir,$(X86_ABI_TESTS),'$(dir)/**')
# `cov-lake-cache scope --exclude` drops even a file Lake reads, so `make scope` first checks that
# no exclusion covers a Lake configuration file, a module, a `needs` input or a file a module
# names (scripts/check-scope-exclusions.py). Accepted: the wasmComponentsBlobs directory hashes
# its README, which no module reads. policy.toml is not excluded: `sqlelf-check`'s self-test
# reads its standard axioms, so a change to it selects every target.
SCOPE_EXCLUDE_ALLOW := examples/wasm-components/README.md

# Inputs of standalone check recipes that no Lake target reads. A change to them selects
# every target, so the recipe that consumes them runs.
SCOPE_FULL := tests/formats/sqlite-split-leaf corpus/elf/sqlite/x86_64 \
	scripts/multipart-jsonl tools/multipart-jsonl tests/automata/life-universality

# Print CHECK_TARGETS, narrowed to what the change from BASE can affect when BASE is set.
scope:
	@if [ -n "$(BASE)" ] && git diff --quiet "$(BASE)" -- $(SCOPE_FULL); then \
		$(PYTHON) -I scripts/check-scope-exclusions.py $(addprefix --allow ,$(SCOPE_EXCLUDE_ALLOW)) \
			-- $(SCOPE_EXCLUDE) && \
		targets=$$(cov-lake-cache scope --base "$(BASE)" $(addprefix --exclude ,$(SCOPE_EXCLUDE)) -- $(CHECK_TARGETS)) || exit; \
		if ! git diff --quiet "$(BASE)" -- $(X86_ABI_TESTS); then \
			case " $$targets " in *" Silmaril "*|*" +Silmaril.X86.ABI "*) ;; \
				*) targets="$${targets:+$$targets }+Silmaril.X86.ABI" ;; esac; \
		fi; \
		printf '%s\n' "$$targets"; \
	else \
		echo $(CHECK_TARGETS); \
	fi

# With the pool bucket, start from main's published seed (the whole recorded
# build in bulk streams, dependencies included) and build CHECK_TARGETS. Naming
# the targets installs only the mappings they need: 6 s, against 16 s for all.
cache:
	@if [ -n "$(LAKE_CI_BUCKET)" ]; then \
		cov-lake-cache get --seed --repository hiloopai/silmaril-lean -- $(CHECK_TARGETS); \
	else \
		cov-lake-cache dependencies; \
		echo 'No remote artifact bucket configured; public dependencies are ready.'; \
	fi

CHECK_TARGETS += PEGStructuredThetaTests
CHECK_TARGETS += DateTimeFalsehoodsZoneTests
CHECK_TARGETS += arrow_ipc_metadata_tests
CHECK_TARGETS += +Silmaril.Formats.IonTimestamp.Tests
CHECK_TARGETS += DatetimeFalsehoodsTimeScaleTests
CHECK_TARGETS += +Silmaril.Formats.MessagePack.Thms messagepack-timestamp-regression
CHECK_TARGETS += +Silmaril.Wasm.Wax.Tests +Silmaril.Wasm.Wax.Compile.Thms +Silmaril.Wasm.Wax.Fold.Thms +Silmaril.Wasm.Wax.Equiv.Thms wax-lean
CHECK_TARGETS += wax-full-lean
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.PrefixTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.PrefixThmsTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.StackStepTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.FoldTreeTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.ConvertTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.ModuleTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Fragment.Thms +Silmaril.Wasm.Wax.Full.Fragment.Parse.Tests +Silmaril.Wasm.Wax.Full.Fragment.Lower.Thms +Silmaril.Wasm.Wax.Full.Fragment.LowerCheck.Tests +Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Thms
CHECK_TARGETS += +Silmaril.Formats.Parquet.Footer.Thms parquet-footer-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.Page.Thms parquet-page-regression
CHECK_TARGETS += parquet-physical-writer-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.FlatScan.Thms parquet-flat-scan-regression
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Relocate.Thms
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.Thms +Silmaril.Wasm.Wax.Full.Conditions.Traversal.Tests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.TraversalInvariantTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.Tests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.VisitEquationsTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.VisitFirstChildTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.FixedOutcomeAccountingTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.SiblingAccountingTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.ReachableSiblingAccountingTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.ReachableVisitorIntervalTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.PrunedGuaranteesTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.Eval.Tests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.Bridge.Tests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.ExploreGreedyTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.BlockCertificateTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.InstrItemsTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.DashD.Thms +Silmaril.Wasm.Wax.Full.DashD.Tests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.Defines.Tests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Fragment.Literal.Thms +Silmaril.Wasm.Wax.Full.Fragment.Literal.Tests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Thms +Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Tests
CHECK_TARGETS += +Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required.Thms parquet-timestamp-required-lz4-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Thms parquet-timestamp-lz4-dictionary-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Thms parquet-timestamp-lz4-dictionary-v2-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.Thms parquet-timestamp-required-lz4-dictionary-v1-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.Thms parquet-timestamp-required-lz4-dictionary-v2-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.Thms parquet-timestamp-mixed-codec-v2-lz4-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.Thms parquet-timestamp-mixed-lz4-plain-regression
CHECK_TARGETS += +Silmaril.SSA.MLIR.Arith.ModuleTranslation.Checks
CHECK_TARGETS += +Silmaril.SSA.LambdaRTL.ModuleTranslation.Checks
CHECK_TARGETS += +Silmaril.Semantics.RelationSandwich.Checks
CHECK_TARGETS += +Silmaril.Computability.CappedSpace.BinaryCountdown.Examples
CHECK_TARGETS += +Silmaril.Computability.CappedSpace.CountdownHandoff.Examples
CHECK_TARGETS += +Silmaril.Computability.CappedSpace.CountdownDriver.Examples
CHECK_TARGETS += +Silmaril.Computability.CappedSpace.NativeController.Examples
CHECK_TARGETS += +Silmaril.Computability.CappedSpace.Examples
CHECK_TARGETS += +Silmaril.Computability.CappedSpace.TapeWindow.Examples
CHECK_TARGETS += +Silmaril.Computability.CappedSpace.VisitedCells.Examples
CHECK_TARGETS += +Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling.SandwichChecks
CHECK_TARGETS += +Silmaril.Semantics.TranslationCeiling.Thms +Silmaril.Logic.Inst.TranslationCeiling.Thms
CHECK_TARGETS += +Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling.Checks
CHECK_TARGETS += +Silmaril.Proofs.Semantics.PureCallEvidence.Examples
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Thms
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Standard.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.RecordTests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.EnvironmentTests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.TlbTests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.Standard.Pure.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.Standard.BitSelection.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.Standard.FixedWidth.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.Standard.FixedLayout.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Schema.Tests
PROOF_SOLVER_TARGETS := +Silmaril.Logic.Institution.Specification.Examples \
	+Silmaril.Logic.Institution.Solving.Examples +Silmaril.Logic.Institution.Solving.Nonhalting.Examples \
	+Silmaril.Logic.SAT.Carrier.Examples +Silmaril.Logic.SAT.Institution.Examples \
	+Silmaril.Proofs.Logic.SAT.LRAT.Examples +Silmaril.Logic.ATP.LRAT.Examples \
	+Silmaril.ProofFormats.Alethe.Examples +Silmaril.ProofFormats.Alethe.RigidEquality.Examples \
	+Silmaril.ProofFormats.Alethe.Convention.Examples \
	+Silmaril.Logic.Tableau.Propositional.Tests +Silmaril.Logic.Tableau.Propositional.Search.Tests \
	+Silmaril.Logic.Tableau.FirstOrder.Tests +Silmaril.Logic.Smt.Euf.Tests \
	+Silmaril.Logic.Smt.DPLLT.Calculus.Tests +Silmaril.Logic.Smt.DPLLT.Calculus.Search.Tests \
	+Silmaril.Logic.Smt.DPLLT.Calculus.Uflia.Tests +Silmaril.Logic.Smt.DPLLT.Clausification.Tests \
	+Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Tests +Silmaril.Logic.Smt.DPLLT.Clausification.Uflia.Tests \
	+Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Uflia.Examples \
	+Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Uflia.Audits \
	+Silmaril.Logic.Smt.DPLLT.Clausification.Direct.Tests +Silmaril.Logic.Smt.DPLLT.Mixed.Example.Audits \
	+Silmaril.Logic.Temporal.TLA.Smt.Integer.Thms +Silmaril.ProofFormats.TLA.Integer.Audits \
	+Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Thms +Silmaril.ProofFormats.TLA.Integer.Leaf.Audits \
	+Silmaril.Logic.Temporal.TLA.LeafScope.Thms +Silmaril.ProofFormats.TLA.LeafScope.Audits \
	+Silmaril.Logic.Temporal.TLA.Smt.Integer.Profile.Defs +Silmaril.ProofFormats.TLA.Integer.Profile.Audits \
	+Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Thms +Silmaril.ProofFormats.TLA.Integer.Steps.Audits \
	+Silmaril.ProofFormats.TLA.Integer.Suffices.Audits +Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Audits \
	+Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Audits +Silmaril.ProofFormats.TLA.Integer.Case.Audits \
	+Silmaril.ProofFormats.TLA.Integer.Have.Audits +Silmaril.ProofFormats.TLA.Integer.NamedHave.Audits \
	+Silmaril.ProofFormats.TLA.Integer.ExactHave.Audits \
	+Silmaril.Logic.Smt.NelsonOppen +Silmaril.Logic.Smt.NelsonOppen.Examples \
	+Silmaril.Logic.Smt.NelsonOppen.Audits \
	+Silmaril.Logic.LinArith.Integer.Examples +Silmaril.Logic.LinArith.Integer.Audits
CHECK_TARGETS += $(PROOF_SOLVER_TARGETS)
CHECK_TARGETS += +Silmaril.Formats.Tokenization.MonadicThms +Silmaril.Formats.Tokenization.StatefulThms
CHECK_TARGETS += +Silmaril.Formats.Tokenization.MonadicPolyThms +Silmaril.Formats.Tokenization.StatefulRelThms

.PHONY: check-proof-solvers
check-proof-solvers:
	$(MAKE) check CHECK_TARGETS='$(PROOF_SOLVER_TARGETS)'

SQLITE_SEAM_CHECK_TARGETS := \
	+Silmaril.Elf.Corpus.SqliteRead.Checks \
	+Silmaril.Elf.Corpus.SqliteMutex.Checks \
	+Silmaril.Machine.SQLite.CommandProcessor.Checks \
	+Silmaril.Machine.SQLite.CommandProcessor.Execute.Checks \
	+Silmaril.Machine.SQLite.Session.Thms \
	+Silmaril.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Thms \
	+Silmaril.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Examples \
	+Silmaril.Machine.SQLite.Session.WriteAdapter.Checks \
	+Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Checks \
	+Silmaril.Machine.SQLite.Spec.Vfs.Trace.ProgramModels.Thms \
	+Silmaril.Machine.SQLite.Spec.Vfs.Trace.Examples \
	+Silmaril.Machine.SQLite.Spec.Vfs.Trace.Program.Checks \
	+Silmaril.Machine.SQLite.Spec.Vfs.Trace.Integration.Examples \
	+Silmaril.Elf.BindEq.Thms
CHECK_TARGETS += $(SQLITE_SEAM_CHECK_TARGETS)

.PHONY: check-sqlite-seams
check-sqlite-seams:
	$(MAKE) check CHECK_TARGETS='$(SQLITE_SEAM_CHECK_TARGETS)'

# The release suites run when CHECK_TARGETS holds the executables. A change scoped to a library
# that wasm-opt imports puts only wasm-opt in scope, so the other release binaries are built first.
RELEASE_BINARIES := wasm-opt wasm-as wasm-dis wasm-merge wasm-shell wasm-ctor-eval wasm-metadce wasm-shell-lean

# The prove handoff supplies a second makefile after a strict build of CHECK_TARGETS.
check: private override CHECK_BUILD_TARGETS = $(CHECK_TARGETS)
check:
	$(if $(CHECK_GROUPS_SPLIT),,$(MAKE) check-source)
	@if [ -n "$(LAKE_CACHE_RECORD)" ]; then \
		cov-lake-cache build --repository hiloopai/silmaril-lean --record "$(LAKE_CACHE_RECORD)" -- $(CHECK_TARGETS); \
	elif [ -n "$(strip $(CHECK_BUILD_TARGETS))" ]; then \
		$(LAKE) build --wfail $(CHECK_BUILD_TARGETS); \
	fi
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) build --wfail ci_cjson_array_size_context ci_cjson_array_item_context ci_cjson_array_item_machine)
	$(MAKE) check-prebuild
	$(if $(and $(CHECK_GROUPS_SPLIT),$(MULTIPART_JSONL_CHECK)),$(MAKE) multipart-jsonl-build)
	$(MAKE) -j$(CHECK_JOBS) CHECK_GROUP_BUILD=: $(strip $(CHECK_GROUPS))
	$(if $(filter SilmarilLogicGraphData,$(CHECK_TARGETS)),$(MAKE) logic-graph-check)
	$(if $(CHECK_GROUPS_SPLIT),,$(if $(MULTIPART_JSONL_CHECK),$(MAKE) multipart-jsonl-check))

# Opt-in: differential check of Silmaril.Parse.EcmaScript against pinned acorn and
# Test262 (needs node, git and network on first use). Not part of `check`.
.PHONY: ecmascript-differential
ecmascript-differential:
	LAKE="$(LAKE)" tests/parse/ecmascript-differential/run.sh

# Opt-in: Silmaril.Parse.Html.Browser against the pinned WPT html5lib
# tree-construction fixtures (needs git and network on first use). Not part of `check`.
.PHONY: html-browser-conformance
html-browser-conformance:
	LAKE="$(LAKE)" tests/parse/html-browser-conformance/run.sh

.PHONY: check-source
check-source:
	scripts/check-layout.sh
	$(PYTHON) -B tests/acl2/check_dependencies.py
	$(PYTHON) -B tools/acl2-x86isa/check_frontier_dependencies.py
	$(PYTHON) -B tests/acl2/check_frontier_dependencies.py
	$(PYTHON) -I tools/acl2-x86isa/check_closure_dependencies.py
	$(PYTHON) -I tests/acl2/check_closure_dependencies.py
	$(PYTHON) -I tests/acl2/check_logical_schema.py
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_segment_interval.py && \
		$(PYTHON) -I tests/acl2/check_segment_interval.py)
	$(PYTHON) -B tools/acl2-x86isa/check_step.py
	$(PYTHON) -B tests/acl2/check_x86_step.py
	$(PYTHON) -I scripts/check-wasm-spec.py
	$(PYTHON) -I scripts/check-wasm-checkers.py
	node examples/wasm-checkers/test-lrat.mjs
	$(PYTHON) -I scripts/check-wasm-sim.py
	$(PYTHON) -B tools/acl2-x86isa/check_x86_run.py --compare
	$(PYTHON) -B tests/acl2/check_x86_run.py
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_cached_address_result.py && \
		$(PYTHON) -I tests/acl2/check_cached_address_result.py)
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_cache_lookup.py && \
		$(PYTHON) -I tests/acl2/check_cache_lookup.py)
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_cache_key_binder.py && \
		$(PYTHON) -I tests/acl2/check_cache_key_binder.py)
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_translation_key_inputs.py && \
		$(PYTHON) -I tests/acl2/check_translation_key_inputs.py)
	$(PYTHON) -B tools/acl2-x86isa/check_status_accessors.py --compare
	$(PYTHON) -B tests/acl2/check_status_accessors.py
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_address_mode_dispatch.py && \
		$(PYTHON) -I tests/acl2/check_address_mode_dispatch.py)
	$(PYTHON) -B tools/acl2-x86isa/check_object_order.py --compare
	$(PYTHON) -B tests/acl2/check_object_order.py
	$(PYTHON) -B tools/acl2-x86isa/check_environment.py --compare
	$(PYTHON) -B tests/acl2/check_environment.py
	$(PYTHON) -B tools/acl2-x86isa/check_tlb.py --compare
	$(PYTHON) -B tests/acl2/check_tlb.py
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_tlb_key.py && \
		$(PYTHON) -I tests/acl2/check_tlb_key.py)
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_long_mode_candidate.py && \
		$(PYTHON) -I tests/acl2/check_long_mode_candidate.py)
	$(PYTHON) -B tools/acl2-x86isa/check_pure_helpers.py --compare
	$(PYTHON) -B tests/acl2/check_pure_helpers.py
	$(PYTHON) -I tests/logic/acl2/check_bit_selection.py
	$(PYTHON) -I tests/logic/acl2/test_bit_selection.py
	$(PYTHON) -I tests/logic/acl2/check_prefixes.py
	$(PYTHON) -I tests/logic/acl2/test_prefixes.py
	$(PYTHON) -I tests/logic/acl2/check_toy_defstobj.py
	$(PYTHON) -I tests/logic/acl2/test_toy_defstobj.py
	$(if $(filter cexplorer-export CompilesToExamples,$(CHECK_TARGETS)),,$(MAKE) compiler-explorer-unit-check)

# The checks that read the completed build run as groups, CHECK_JOBS at a time. Each group keeps
# its lines in order and owns its outputs. logic-graph-check edits a records file and rebuilds
# its loader, so it runs alone afterwards. Two slots is the overlap `make check` had before.
CHECK_JOBS ?= 2
CHECK_GROUP_BUILD = $(LAKE) build --wfail
MULTIPART_JSONL_CHECK := $(filter MultipartJsonlPages MultipartJsonlConcordance +MultipartJsonlExample.% +Silmaril.Formats.Multipart.%,$(CHECK_TARGETS))
CHECK_INTEGRATION_GROUPS := check-integrations-ssa check-integrations-operational \
	check-integrations-python check-integrations-python-functions check-integrations-tools
# Four slots start the long integration, runtime and TLA groups first. The
# ordering also gives the JSONL scratch replays time to finish while other
# groups are active (PR CI 47648657836). The source checks read the checkout
# and use their own temporary files. They can use a slot in the full suite.
ifneq ($(filter-out 0 1 2 3,$(CHECK_JOBS)),)
CHECK_GROUPS_SPLIT := 1
CHECK_INTEGRATION_GROUPS += check-integrations-lemon-wasm check-integrations-release-core check-integrations-explorer
CHECK_RUNTIME_GROUPS := check-runtime-core check-runtime-tla check-runtime-cerberus check-runtime-rvsdg
# The JSONL regressions build in scratch workspaces after the local no-cache
# build. Run them alongside the other groups, keeping the logic graph edit last.
CHECK_EXTRA_GROUPS := check-source $(if $(MULTIPART_JSONL_CHECK),multipart-jsonl-replay)
CHECK_GROUPS := check-integrations-tools check-runtime-core check-runtime-tla \
	check-integrations-operational check-integrations-explorer $(filter multipart-jsonl-replay,$(CHECK_EXTRA_GROUPS)) \
	check-integrations-ssa check-integrations-lemon-wasm check-runtime-rvsdg \
	check-integrations-python-functions check-runtime-cerberus check-integrations-release-core \
	check-source check-integrations-python
export CHECK_GROUPS_SPLIT
else ifeq ($(CHECK_JOBS),3)
CHECK_RUNTIME_GROUPS := check-runtime-core check-runtime-rvsdg
CHECK_GROUPS := check-runtime-core check-integrations-tools check-integrations-operational \
	check-runtime-rvsdg check-integrations-ssa check-integrations-python-functions check-integrations-python
else
CHECK_RUNTIME_GROUPS := check-runtime
CHECK_GROUPS := check-runtime check-integrations-tools check-integrations-operational \
	check-integrations-ssa check-integrations-python check-integrations-python-functions
endif
ifneq ($(sort $(CHECK_GROUPS)),$(sort $(CHECK_RUNTIME_GROUPS) $(CHECK_INTEGRATION_GROUPS) $(CHECK_EXTRA_GROUPS)))
$(error CHECK_GROUPS must list all check groups)
endif

# Build the groups' explicit prerequisites in one strict Lake invocation. After
# it succeeds, the grouped runs reuse those outputs. Direct group invocations
# and checks that own a build or mutate inputs still run their builds.
check-prebuild:
	@case '$(CHECK_JOBS)' in ''|*[!0-9]*|0*) echo 'CHECK_JOBS must be a positive integer' >&2; exit 1;; esac
	@targets=$$(scripts/check-build-targets.sh $(filter-out $(CHECK_EXTRA_GROUPS),$(CHECK_GROUPS))) || exit; \
	if [ -n "$$targets" ]; then echo $(LAKE) build --wfail $$targets; $(LAKE) build --wfail $$targets; fi

# Runtime observations read the completed build.
.PHONY: check-prebuild check-runtime check-runtime-core check-runtime-tla check-runtime-cerberus check-runtime-rvsdg check-integrations-release check-integrations-lemon-wasm check-integrations $(CHECK_INTEGRATION_GROUPS) tla-import-check tla-acp-source-check
.PHONY: datetime-interop-check
datetime-interop-check:
	$(LAKE) build --wfail +Silmaril.Formats.DatetimeInterop.Thms +Silmaril.Formats.Cbor.Temporal.Thms +Silmaril.Formats.DateInterop.Thms +Silmaril.Formats.ISO8601.Date.Defs
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true --run tests/formats/DatetimeInterop.lean

check-runtime: check-runtime-core
	$(MAKE) check-runtime-rvsdg

# The standalone Linux scripts and C probe are outside Lake's module graph.
.PHONY: x86-abi-check
x86-abi-check:
	$(CHECK_GROUP_BUILD) $(X86_ABI_TARGETS)
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/x86/abi-indexed/Axioms.lean
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/x86/abi-linux/Contract.lean
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true --run tests/x86/abi-linux/Regression.lean
	@set -eu; if [ "$$(uname -sm)" = "Linux x86_64" ]; then \
		d=$$(mktemp -d); trap 'rm -rf "$$d"' EXIT; \
		probe() { $(CC) -std=c11 -O0 -Wall -Wextra -Werror "$$@" tests/x86/abi-sysv/crosscheck.c -o "$$d/probe"; "$$d/probe"; }; \
		probe; echo 'System V native probe passed'; \
		if grep -qw avx512f /proc/cpuinfo; then probe -mavx512f; echo 'System V AVX-512F probe passed'; \
		else echo 'Skipping AVX-512F probe on this CPU'; fi; \
	else echo 'Skipping native System V probe outside Linux x86-64'; fi

check-runtime-core:
	$(MAKE) process-gates
	$(if $(filter $(X86_ABI_SCOPE),$(CHECK_TARGETS)),$(MAKE) x86-abi-check)
	$(if $(filter Silmaril +Silmaril.Servers.Redis.Trace.% +Silmaril.Proofs.Servers.Redis.Trace,$(CHECK_TARGETS)),\
		$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true --run tools/redis-trace/Demo.lean)
	$(if $(filter Silmaril +Silmaril.Servers.Redis.Trace.Typed.% +Silmaril.Proofs.Servers.Redis.Trace.Typed,$(CHECK_TARGETS)),\
		$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true --run tools/redis-trace/TypedDemo.lean)
	examples/layout/gen-lean.sh --check
	$(if $(filter Silmaril +Silmaril.Numeric.TimeZone.% +Silmaril.Proofs.Numeric.TimeZone.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Numeric.TimeZone.Thms +Silmaril.Numeric.TimeZone.Named.Thms +Silmaril.Numeric.TimeZone.Database.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/numeric/datetime-falsehoods/Policy.lean)
	$(if $(filter Silmaril +Silmaril.Numeric.TimeZone.% +Silmaril.Proofs.Numeric.TimeZone.% +Silmaril.Formats.TZif.LocalTypes.% +Silmaril.Formats.TZif.Defs,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Numeric.TimeZone.Policy.Thms +Silmaril.Formats.TZif.LocalTypes.Defs +Silmaril.Data.IncludeBytes && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/numeric/daylight-saving/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Logic.ACL2.Dependencies.Defs,$(CHECK_TARGETS)),\
		$(CHECK_GROUP_BUILD) +Silmaril.Logic.ACL2.X86Run.Source && \
		LAKE="$(LAKE)" $(PYTHON) -B tools/acl2-x86isa/check_dependencies.py --lean)
	$(if $(filter Silmaril +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Defs +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests,$(CHECK_TARGETS)),\
		LAKE="$(LAKE)" $(PYTHON) -B tools/acl2-x86isa/check_frontier_dependencies.py --lean)
	$(if $(filter Silmaril +Silmaril.Logic.ACL2.Packages.% +Silmaril.ProofFormats.ACL2.Packages.%,$(CHECK_TARGETS)),$(MAKE) acl2-package-source-check)
	$(if $(filter Silmaril +Silmaril.ProofFormats.ACL2.Packages.Recursive.% +Silmaril.Proofs.ProofFormats.ACL2.Packages.Recursive,$(CHECK_TARGETS)),$(MAKE) acl2-package-recursive-source-check)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.%,$(CHECK_TARGETS)),$(MAKE) tla-acp-source-check)
	$(if $(filter Silmaril +Silmaril.Logic.Abstraction +Silmaril.Logic.Abstraction.% +Silmaril.Proofs.Logic.Abstraction.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Logic.Abstraction && \
		for suite in Regression Soundness Comparisons; do \
			$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/logic/abstraction/$$suite.lean || exit $$?; \
		done)
	$(if $(filter arrow_ipc_metadata_tests,$(CHECK_TARGETS)),$(MAKE) arrow-ipc-metadata-check)
	$(if $(CHECK_GROUPS_SPLIT),,$(MAKE) check-runtime-tla)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Institution.% +Silmaril.Proofs.SSA.RVSDG.Institution.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Institution.Categorical.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGInstitution.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.% +Silmaril.Proofs.SSA.RVSDG.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDG.lean)
	$(if $(filter Silmaril +Silmaril.Project.Registry.IR.Defs +Silmaril.LogicGraph.Nodes.SSA.MLIR.Defs,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.LogicGraph.Nodes.SSA.MLIR.Defs +Silmaril.SSA.MLIR.Institution.Arith.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/IRRegistry.lean)
	$(if $(filter Silmaril +Silmaril.SSA.SeaOfNodes.Pure.% +Silmaril.Proofs.SSA.SeaOfNodes.Pure.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.SeaOfNodes.Pure.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/SeaOfNodesPure.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.Petri.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Petri.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.NestedTheta.Petri.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGNestedPetri.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Petri.% +Silmaril.Proofs.SSA.RVSDG.Petri.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Petri.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGPetri.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Isomorphism.% +Silmaril.Proofs.SSA.RVSDG.Isomorphism.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Isomorphism.Petri.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGIsomorphism.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.Gamma.Thms +Mathlib.CategoryTheory.Limits.Types.Coproducts && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSA.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Region.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Region.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.Region.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGSingleExit.lean)
	$(if $(filter Silmaril +Silmaril.SSA.Isotope.LambdaSSA.% +Silmaril.Proofs.SSA.Isotope.LambdaSSA.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Thms +Silmaril.SSA.Isotope.LambdaSSA.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/LambdaSSAEffectfulReplacement.lean)
	$(if $(filter Silmaril +Silmaril.SSA.Isotope.LambdaSSA.% +Silmaril.Proofs.SSA.Isotope.LambdaSSA.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Roundtrip.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/LambdaSSANeutralPacking.lean)
	$(if $(filter Silmaril +Silmaril.SSA.Isotope.LambdaSSA.% +Silmaril.Proofs.SSA.Isotope.LambdaSSA.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Feedback.Thms +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Coproducts.Thms +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Example.Thms +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Denotation.Functor.ITree.Reflection.Defs && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/LambdaSSAPaperImports.lean)
	$(if $(filter Silmaril +Silmaril.SSA.Isotope.LambdaSSA.% +Silmaril.Proofs.SSA.Isotope.LambdaSSA.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.UnaryReturn.Thms +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.BoundSimulation.InstructionFree.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/LambdaSSAUnaryReturn.lean)
	$(if $(filter sqlite_file_format_compatibility,$(CHECK_TARGETS)),bash tests/formats/sqlite-tranche/run.sh)
	$(if $(filter sqlite-whole-image-regression,$(CHECK_TARGETS)),$(PYTHON) -I tests/formats/sqlite-whole-image/check.py)
	$(if $(filter sqlite-reports-regression,$(CHECK_TARGETS)),$(PYTHON) -I tests/formats/sqlite-reports/check.py)
	$(if $(filter sqlar-lean,$(CHECK_TARGETS)),bash tests/formats/sqlar/reference.sh)
	$(if $(filter sqlite-result-csv-regression,$(CHECK_TARGETS)),.lake/build/bin/sqlite-result-csv-regression)
	$(if $(filter sqlite-result-parquet-regression,$(CHECK_TARGETS)),.lake/build/bin/sqlite-result-parquet-regression)
	$(if $(filter sqlite-result-text-regression,$(CHECK_TARGETS)),.lake/build/bin/sqlite-result-text-regression)
	$(if $(filter sqlite-result-text-parquet-regression,$(CHECK_TARGETS)),.lake/build/bin/sqlite-result-text-parquet-regression)
	$(if $(filter sqlite-projection-parquet-regression,$(CHECK_TARGETS)),.lake/build/bin/sqlite-projection-parquet-regression)
	$(if $(filter messagepack-timestamp-regression,$(CHECK_TARGETS)),.lake/build/bin/messagepack-timestamp-regression)
	$(if $(filter wax-lean,$(CHECK_TARGETS)),tools/wasm-tools/tests/fetch-pins.sh wasm-tools && $(PYTHON) -I tests/wax-full/harness.py fetch && $(PYTHON) -I tests/wax-full/harness.py candidate --compiler .lake/build/bin/wax-lean --wat --unsupported 'unsupported|^usage: wax-lean' --xfail tests/wax/wax-full.xfail.txt)
	$(if $(filter wax-full-lean,$(CHECK_TARGETS)),tools/wasm-tools/tests/fetch-pins.sh wasm-tools && $(PYTHON) -I tests/wax-full/harness.py fetch && $(PYTHON) -I tests/wax-full/text/stitch.py "$${SIL_TOOLS:-$$HOME/.cache/silmaril-tools}/wax-0.3.0/wax" "$${SIL_TOOLS:-$$HOME/.cache/silmaril-tools}/wasm-tools-1.262.0/wasm-tools" .lake/build/bin/wax-full-lean)
	$(if $(filter Silmaril +Silmaril.Formats.DatetimeInterop.% +Silmaril.Proofs.Formats.DatetimeInterop.% +Silmaril.Formats.Cbor.Temporal.% +Silmaril.Formats.DateInterop.%,$(CHECK_TARGETS)),$(MAKE) datetime-interop-check)
	$(if $(filter parquet-physical-writer-regression,$(CHECK_TARGETS)),(ulimit -s 8192 && .lake/build/bin/parquet-physical-writer-regression))
	$(if $(filter parquet-footer-regression,$(CHECK_TARGETS)),printf '%s\n' '12a618d20a59ee0967fef45e7ec1ff6d451e724838edc1bbeac780ca15e8fcc4  tools/parquet-footer/fixtures/alltypes_plain.parquet' | sha256sum -c - && .lake/build/bin/parquet-footer-regression)
	$(if $(filter parquet-page-regression,$(CHECK_TARGETS)),printf '%s\n' '12a618d20a59ee0967fef45e7ec1ff6d451e724838edc1bbeac780ca15e8fcc4  tools/parquet-footer/fixtures/alltypes_plain.parquet' '44f29191b5fa8cfe0ab848495bd8ef89344ac0d8f87b3dff12e267631e2b5c03  tools/parquet-page/fixtures/datapage_v2.snappy.parquet' | sha256sum -c - && .lake/build/bin/parquet-page-regression)
	$(if $(filter parquet-flat-scan-regression,$(CHECK_TARGETS)),printf '%s\n' '3f7e748761fafc49e50ec4362925c8d6f70f2255bdd352f4a009df1b2f14deeb  tools/parquet-flat-scan/fixtures/flat-plain-v1.parquet' '725a8bd282efdb86d8c01e74a85615c0f05684737757ea003405adc7e120dfc2  tools/parquet-flat-scan/fixtures/flat-plain-v2.parquet' | sha256sum -c - && .lake/build/bin/parquet-flat-scan-regression)
	$(if $(filter parquet-timestamp-required-lz4-regression,$(CHECK_TARGETS)),.lake/build/bin/parquet-timestamp-required-lz4-regression)
	$(if $(filter parquet-timestamp-lz4-dictionary-regression,$(CHECK_TARGETS)),.lake/build/bin/parquet-timestamp-lz4-dictionary-regression)
	$(if $(filter parquet-timestamp-lz4-dictionary-v2-regression,$(CHECK_TARGETS)),.lake/build/bin/parquet-timestamp-lz4-dictionary-v2-regression)
	$(if $(filter parquet-timestamp-required-lz4-dictionary-v1-regression,$(CHECK_TARGETS)),.lake/build/bin/parquet-timestamp-required-lz4-dictionary-v1-regression)
	$(if $(filter parquet-timestamp-required-lz4-dictionary-v2-regression,$(CHECK_TARGETS)),.lake/build/bin/parquet-timestamp-required-lz4-dictionary-v2-regression)
	$(if $(filter parquet-timestamp-mixed-codec-v2-lz4-regression,$(CHECK_TARGETS)),.lake/build/bin/parquet-timestamp-mixed-codec-v2-lz4-regression)
	$(if $(filter parquet-timestamp-mixed-lz4-plain-regression,$(CHECK_TARGETS)),.lake/build/bin/parquet-timestamp-mixed-lz4-plain-regression)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.Isomorphism.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Isomorphism.% +Silmaril.SSA.RVSDG.NestedTheta.Partial.Isomorphism.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Partial.Isomorphism.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.NestedTheta.Partial.Isomorphism.Thms +Silmaril.SSA.RVSDG.NestedTheta.Isomorphism.Terms.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGNestedThetaIsomorphism.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.Petri.Isomorphism.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Petri.Isomorphism.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.NestedTheta.Petri.Isomorphism.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGNestedPetriIsomorphism.lean)
	$(if $(filter sqlite_lean,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Cli.Spec.LeanSqliteShell.Thms && $(PYTHON) -I tests/formats/sqlite-shell/check.py)
	$(if $(filter sqlite_image_lean,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) sqlite_lean sqlite_write_profile_tests && $(PYTHON) -I tests/formats/sqlite-shell/check.py --writer)
	$(if $(filter sqlite_vacuum_lean,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) sqlite_vacuum_lean +Silmaril.Formats.Sqlite.Vacuum.Thms && tests/formats/sqlite-vacuum/run.sh)
	$(if $(filter Silmaril +Silmaril.Formats.Sqlite.VirtualTable.% +Silmaril.Proofs.Formats.Sqlite.VirtualTable.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" tests/formats/sqlite-virtual-table/run.sh)
	$(if $(filter Silmaril +Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks.% +Silmaril.Proofs.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" tests/formats/sqlite-split-leaf/run.sh)
	$(if $(filter Silmaril +Silmaril.Crypto.Blake3.Range.Check.Defs +Silmaril.Containers.Cas.Blake3.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Crypto.Blake3.Range.Check.Defs +Silmaril.Containers.Cas.Blake3.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/crypto/Blake3Range.lean)
	$(if $(filter Silmaril +Silmaril.Crypto.Blake3.Range.Extension.Thms +Silmaril.Crypto.Blake3.Range.Extension.Counterexample.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Crypto.Blake3.Range.Extension.Counterexample.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/crypto/Blake3ObservationExtension.lean)
	$(if $(filter Silmaril +Silmaril.Formats.Blake3Cas.Thms +Silmaril.Containers.Cas.Blake3Wire.Thms +Silmaril.Formats.Iroh.Vectors,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Containers.Cas.Blake3Wire.Thms +Silmaril.Formats.Iroh.Vectors && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/formats/Blake3Cas.lean)
	$(if $(filter Silmaril +Silmaril.Formats.TZif.Database.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Data.IncludeBytes && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/formats/tzif/database/Regression.lean)
	$(if $(filter Silmaril,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/formats/DrislDebug.lean)
	$(if $(filter Silmaril +Silmaril.Formats.Car.Thms +Silmaril.Formats.Dasl.Car.Thms +Silmaril.Formats.Cbor.Drisl.Model.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/formats/Car.lean)
	$(if $(filter Silmaril,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run examples/containers/Stage2.lean)
	$(if $(filter Silmaril +Silmaril.ProofFormats.DaslSyntax.Database.Examples.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/formats/DaslDatabase.lean)
	$(if $(filter Silmaril +Silmaril.Formats.Dasl.IndexSequence.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/formats/DaslIndexSequence.lean)
	$(if $(filter Silmaril +Silmaril.Formats.Tokenization.MonadicThms +Silmaril.Formats.Tokenization.StatefulThms +Silmaril.Formats.Tokenization.MonadicPolyThms +Silmaril.Formats.Tokenization.StatefulRelThms +Silmaril.Proofs.Formats.Tokenization.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Formats.Tokenization.MonadicThms +Silmaril.Formats.Tokenization.StatefulThms +Silmaril.Formats.Tokenization.MonadicPolyThms +Silmaril.Formats.Tokenization.StatefulRelThms && $(LAKE) env lean -DwarningAsError=true --run tests/formats/TokenizationMonadic.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.V1.Intrinsic.Scalar.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/wasm/profiles/V1Intrinsic.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Lime1.Execution.Callout +Silmaril.Wasm.Lime1.Execution.Instantiation +Silmaril.Wasm.Lime1.ToCore,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Lime1.Execution.Callout +Silmaril.Wasm.Lime1.Execution.Instantiation +Silmaril.Wasm.Lime1.ToCore && $(LAKE) env lean -DwarningAsError=true tests/wasm/profiles/LimeFloat.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Validation.Generic.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/wasm/inductive-generic/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Validation.Generic.SSA.Thms +Silmaril.Wasm.Validation.Generic.Signature.Lowering,$(CHECK_TARGETS)),\
		$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Validation.Generic.SSA.Thms +Silmaril.Wasm.Validation.Intrinsic.ReifyThms \
		+Silmaril.Wasm.Validation.Generic.Signature.Lowering +Silmaril.Wasm.SSA.Translate.Thms \
		+Silmaril.Wasm.SSA.Fragment.Thms +Silmaril.SSA.Isotope.Types.Thms && \
		$(LAKE) env lean -DwarningAsError=true tests/wasm/inductive-generic/TypeBoundary.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Profiles.Thms +Silmaril.Wasm.Profiles.Binary,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/wasm/profiles/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Profiles.ISA.Binary +Silmaril.Wasm.Profiles.ISA.Versions,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/wasm/profiles/ISA.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Profiles.Functional.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/wasm/profiles/Functional.lean)
	$(if $(filter Silmaril,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run examples/containers/SyncComponent.lean)
	$(if $(CHECK_GROUPS_SPLIT),,$(MAKE) check-runtime-cerberus)
	$(if $(filter Silmaril +Silmaril.Wasm.Profiles.Injections.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.V1.Validation.Examples && $(LAKE) env lean -DwarningAsError=true tests/wasm/profiles/Injections.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Profiles.Syntax.Thms +Silmaril.Wasm.Profiles.Syntax.LimeScalar.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Profiles.Syntax.LimeScalar.Thms +Silmaril.Wasm.Validation.Intrinsic.Reify +Silmaril.Wasm.Verify.Kernel.Defs +Silmaril.Wasm.Lime1.Execution.Callout +Silmaril.Wasm.Lime1.Execution.Instantiation && $(LAKE) env lean -DwarningAsError=true tests/wasm/profiles/IndexedSyntax.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Sublanguages.Link.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.V1.Validation.Examples +Silmaril.Wasm.Verify.Kernel.Defs && $(LAKE) env lean -DwarningAsError=true tests/wasm/profiles/Sublanguages.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Sublanguages.Strict.Thms +Silmaril.Wasm.Sublanguages.Strict.Link.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Sublanguages.Strict.Link.Thms +Silmaril.Wasm.Verify.Kernel.Defs && $(LAKE) env lean -DwarningAsError=true tests/wasm/profiles/OpenStrict.lean)
	$(if $(filter Silmaril +Silmaril.Formats.PER.EGraph.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/formats/GuardedEGraph.lean)
	$(if $(filter Silmaril +Silmaril.Formats.Dasl.EGraph.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/formats/DaslEGraphBridge.lean)

# The TLA+ source checks and the Cerberus runs of check-runtime-core, in their own order. With
# CHECK_JOBS of 4 or more they are groups of their own; otherwise check-runtime-core runs them in
# place, as before.
check-runtime-tla:
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.Surface.Parser.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-parser/check.py)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.DataElab.Collections.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-collection-binders/check.py)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.DataElab.IntegerSource.% \
		+Silmaril.Logic.Temporal.TLA.DataElab.Tagged.% +Silmaril.Logic.Temporal.TLA.Data.Tagged.Scalars.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-integer-source/check.py)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.DataElab.RealSource.% \
		+Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.% +Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.Reals \
		+Silmaril.Logic.Temporal.TLA.DataElab.Tagged.% +Silmaril.Logic.Temporal.TLA.Data.Tagged.Scalars.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-real-source/check.py)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-named-functions/check.py)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.DataElab.Sequences.% +Silmaril.Logic.Temporal.TLA.Data.Tagged.Sequences.% \
		+Silmaril.Logic.Temporal.TLA.DataElab.Temporal.% \
		+Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-sequence-source/check.py)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.DataElab.Temporal.% \
		+Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.% \
		+Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-temporal-source/check.py)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.Import.% +Silmaril.Logic.Temporal.TLA.Surface.Parser.% +Silmaril.Logic.Temporal.TLA.Elaborator.% +Silmaril.Logic.Temporal.TLA.SortConstraints.% +Silmaril.Proofs.Logic.Temporal.TLA.SortConstraints +Silmaril.Logic.Temporal.TLA.SortInference.% +Silmaril.Proofs.Logic.Temporal.TLA.SortInference +Silmaril.Logic.Temporal.TLA.Kernel.% +Silmaril.Logic.Temporal.TLA.Encoding.% +Silmaril.Proofs.Logic.Temporal.TLA.Encoding +Silmaril.Logic.Temporal.TLA.PassReference.% +Silmaril.Proofs.Logic.Temporal.TLA.PassReference +Silmaril.Proofs.Logic.Temporal.TLA.PassReference.% +Silmaril.Formats.Sqlite.Commit.%,$(CHECK_TARGETS)),$(MAKE) tla-import-check)

check-runtime-cerberus:
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/NullPointerEquality.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/BitwiseRuntime.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/MemberRuntime.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/ShiftRuntime.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonPredicateContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/GnuDefaultVisibility.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/MimallocOsContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/MimallocOsFlagsContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/SqliteBuildQueriesContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/SqliteGlobalVersionExecution.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/SqliteGlobalVersionMachine.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/DarkhttpdLogEncodingContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),.lake/build/bin/ci_cjson_array_size_context)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonSuffixContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_suffix_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonDetachContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonDetachMachine.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/cerberus/CjsonArrayItemObservation.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),.lake/build/bin/ci_cjson_array_item_context)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),.lake/build/bin/ci_cjson_array_item_machine)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_array_item_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/cerberus/CjsonInsertObservation.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonInsertContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonInsertMachine.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_insert_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_array_item_inputs.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonArrayEquivalence.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_array_equivalence_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonDetachEquivalence.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_detach_equivalence_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_detach_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/LoopControl.lean)

# Theta and interprocedural RVSDG regressions read the prebuilt modules.
check-runtime-rvsdg:
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Theta.% +Silmaril.Proofs.SSA.RVSDG.Theta.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Theta.Thms +Silmaril.SSA.RVSDG.Theta.Petri.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGTheta.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Theta.Categorical.% +Silmaril.Proofs.SSA.RVSDG.Theta.Categorical.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Theta.Categorical.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGThetaCategorical.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.NestedTheta.ExplicitRuntime.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGNestedTheta.lean && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGNestedThetaOrderedState.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.Institution.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Institution.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.NestedTheta.Institution.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGNestedThetaInstitution.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.Institution.Partial.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Institution.Partial.% +Silmaril.SSA.RVSDG.NestedTheta.OrderedState.Partial.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.OrderedState.Partial.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.NestedTheta.Institution.Partial.Thms +Silmaril.SSA.RVSDG.NestedTheta.OrderedState.Partial.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGNestedThetaPartialInstitution.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.Institution.Stateless.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Institution.Stateless.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.NestedTheta.Institution.Stateless.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGNestedThetaStatelessInstitution.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.ExplicitRuntime.Partial.Endpoints.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.ExplicitRuntime.Partial.Endpoints.% +Silmaril.SSA.RVSDG.NestedTheta.Institution.Wires.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Institution.Wires.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.NestedTheta.Institution.Wires.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGNestedThetaPartialWires.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Interprocedural.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGInterprocedural.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Isomorphism.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Isomorphism.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Interprocedural.Isomorphism.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGInterproceduralIsomorphism.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Terms.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Terms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Interprocedural.Terms.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGInterproceduralTerms.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGRuntimeIsomorphism.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.%,$(CHECK_TARGETS)),$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGRecursiveIsomorphism.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Linking +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Invocation,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGModuleLinking.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Defs +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Recursive,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGPhiCalls.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.Tail.% +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.Tail.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.Tail.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGRecursiveTail.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.Tail.Prefix.% +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.Tail.Prefix.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.Tail.Prefix.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Runtime.Recursive.Tail.Prefix.% +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.TailCall.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.TailCall.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.Tail.Prefix.Thms +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.TailCall.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGRecursivePrimitivePrefix.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.Descent.ThetaReach.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGRecursiveContinuations.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.Descent.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.Descent.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.Descent.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGRecursiveDescent.lean)
	$(if $(filter Silmaril +Silmaril.Automata.CA.% +Silmaril.Proofs.Automata.CA.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Automata.CA.Life.Universality.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/automata/life-universality/Audit.lean)

.PHONY: acl2-package-source-check
acl2-package-source-check:
	$(CHECK_GROUP_BUILD) +Silmaril.ProofFormats.ACL2.Packages.Defs +Silmaril.ProofFormats.ACL2.Defs +Silmaril.Logic.ACL2.Books.Examples
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true --run tests/acl2/CheckPackages.lean
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true --run tests/acl2/CheckSource.lean

.PHONY: acl2-package-recursive-source-check
acl2-package-recursive-source-check:
	$(CHECK_GROUP_BUILD) +Silmaril.ProofFormats.ACL2.Packages.Recursive.Thms +Silmaril.Logic.ACL2.Standard.Objects.CdrSize
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true --run tests/acl2/CheckPackageRecursion.lean

tla-acp-source-check:
	LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-acp-source-acceptance/check.py

tla-import-check:
	$(CHECK_GROUP_BUILD) +Silmaril.Logic.Temporal.TLA.Import.Defs +Silmaril.Logic.Temporal.TLA.Kernel.Thms +Silmaril.Logic.Temporal.TLA.Encoding.Thms +Silmaril.Logic.Temporal.TLA.Elaborator.Thms +Silmaril.Logic.Temporal.TLA.Elaborator.Examples +Silmaril.Logic.Temporal.TLA.SortConstraints.Examples +Silmaril.Logic.Temporal.TLA.SortInference.Examples +Silmaril.ProofFormats.TLA.SurfaceSExp.Defs +Silmaril.Formats.Sqlite.Commit.Thms \
		+Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms +Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote +Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs \
		+Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Thms +Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Quote \
		+Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Thms +Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Quote \
		+Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Thms +Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Quote \
		+Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Thms +Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Quote \
		+Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Thms +Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Quote \
		+Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Thms +Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Quote
	cd tests/semantics/tla-quint && sha256sum -c SHA256SUMS && sha256sum -c CallFair.sha256
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true --run tests/semantics/tla-quint/Import.lean
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/semantics/tla-quint/Temporal.lean
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/semantics/tla-quint/ServiceCycle.lean
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/semantics/tla-quint/ServiceCycleApply.lean
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/semantics/tla-quint/ServiceCycleSpecApply.lean
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/semantics/tla-quint/CallSpec.lean
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/semantics/tla-quint/CallSpecFair.lean
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/semantics/tla-quint/CallFair.lean
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/semantics/tla-quint/SqliteFileCommit.lean

.PHONY: arrow-ipc-metadata-check
arrow-ipc-metadata-check:
	$(PYTHON) -I tests/formats/arrow-ipc/fixture.py
	.lake/build/bin/arrow_ipc_metadata_tests
	$(CHECK_GROUP_BUILD) +Silmaril.Formats.Arrow.Framing.Thms +Silmaril.Formats.Arrow.Layout.Thms +Silmaril.Formats.Arrow.Body.Thms +Silmaril.Formats.Arrow.Writer.Thms +Silmaril.Formats.Arrow.MetadataWriter.Thms +Silmaril.Formats.Arrow.StreamWriter.Thms
	$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/formats/arrow-ipc/Axioms.lean

check-integrations:
	$(MAKE) -j1 $(CHECK_INTEGRATION_GROUPS)
	$(if $(filter SilmarilLogicGraphData,$(CHECK_TARGETS)),$(MAKE) logic-graph-check)

# RVSDG and LambdaSSA, Wasm component and Cerberus oracle regressions.
check-integrations-ssa:
	$(if $(filter Silmaril +Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.% +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.Axioms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/BrookesLetParIterPureStructuralLaws.lean)
	$(if $(filter Silmaril +Silmaril.SSA.Isotope.LetParIter.Refinement.% +Silmaril.Proofs.SSA.Isotope.LetParIter.Refinement.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.Isotope.LetParIter.Refinement.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/LetParIterRefinement.lean)
	$(if $(filter Silmaril +Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.% +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Axioms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/BrookesLetParIterStructuralLaws.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.ActionScript.% +Silmaril.Proofs.SSA.RVSDG.ActionScript.% +Silmaril.Languages.Rust.ActionScript.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.ActionScript.Thms +Silmaril.Languages.Rust.ActionScript.Defs +Silmaril.SSA.RVSDG.Isomorphism.Defs && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGActionScript.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.OrderedRuntime.% +Silmaril.Proofs.SSA.RVSDG.OrderedRuntime.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.OrderedRuntime.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGOrderedRuntime.lean)
	$(if $(filter ci_cerberus_genuine_oracle,$(CHECK_TARGETS)),$(MAKE) cerberus-oracle)
	$(if $(filter Silmaril +Silmaril.Wasm.Component.Reference.Validation.FunctionPorts.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Component.Reference.Validation.FunctionPorts.Thms && $(LAKE) env lean -DwarningAsError=true tests/wasm/profiles/LimeFunctionPorts.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Profiles.Syntax.Components.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Component.Reference.Litmus.Thms +Silmaril.Wasm.Sublanguages.Thms +Silmaril.Wasm.Validation.Check.ValidateFinal && $(LAKE) env lean -DwarningAsError=true tests/wasm/profiles/ComponentSyntax.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Component.IntrinsicWiring.Thms +Silmaril.Wasm.Component.IntrinsicWiring.Lift.Thms +Silmaril.Wasm.Component.IntrinsicWiring.Lift.Observation.Thms +Silmaril.Wasm.Component.Reference.DirectLift.Init.Thms +Silmaril.Wasm.Institution.DirectLiftTerminal.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) \
		+Silmaril.Wasm.Component.IntrinsicWiring.Lift.Thms +Silmaril.Wasm.Validation.Intrinsic.ReifyThms +Silmaril.Wasm.ModuleParts.Thms \
		+Silmaril.Wasm.Component.Reference.Thms +Silmaril.Wasm.Component.Reference.Embedding.Thms +Silmaril.Wasm.Component.Reference.Example.Defs +Silmaril.Wasm.Component.Reference.DirectLift.Init.Thms \
		+Silmaril.Wasm.Execution.Core.Entry.Thms +Silmaril.Wasm.Execution.Core.Exec.InstantiateIff +Silmaril.Wasm.Execution.Core.Exec.ValCheck \
		+Silmaril.Wasm.Game.Machine.Thms +Silmaril.Wasm.Game.Strategy.Thms +Silmaril.Wasm.Institution.DirectLiftTerminal.Thms \
		+Silmaril.Wasm.SingleThreaded.Exec.CheckedRun +Silmaril.Wasm.Verify.Kernel.Thms && \
		$(LAKE) env lean -DwarningAsError=true tests/wasm/inductive-component/Regression.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.OrderedRuntime.Structured.% +Silmaril.Proofs.SSA.RVSDG.OrderedRuntime.Structured.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.OrderedRuntime.Structured.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGStructuredRuntime.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.OrderedRuntime.Structured.Theta.% +Silmaril.Proofs.SSA.RVSDG.OrderedRuntime.Structured.Theta.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.OrderedRuntime.Structured.Theta.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGStructuredRuntimeTheta.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Component.IntrinsicWiring.Lift.Observation.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Component.Reference.Litmus.Thms +Silmaril.Wasm.Validation.Intrinsic.ReifyThms && $(LAKE) env lean -DwarningAsError=true tests/wasm/inductive-component/Exposure.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Component.Reference.DirectLift.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/wasm/inductive-component/DirectLift.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.TwoBlock.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.TwoBlock.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.TwoBlock.TwoExit.ExplicitRuntime.Thms +Silmaril.SSA.RVSDG.LambdaSSA.TwoBlock.TwoExit.ExplicitRuntime.Partial.Thms +Silmaril.Raw.SSA.Isotope.Semantics.Model && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSATwoExit.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.ThreeBlock.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.ThreeBlock.% +Silmaril.SSA.RVSDG.LambdaSSA.LinearChain.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.LinearChain.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.ThreeBlock.Thms +Silmaril.SSA.RVSDG.LambdaSSA.LinearChain.Categorical.State.Thms +Silmaril.Raw.SSA.Isotope.Semantics.Model && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSAThreeBlock.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Diamond.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Diamond.% +Silmaril.SSA.RVSDG.LambdaSSA.LinearChain.Categorical.Dispatcher.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.Diamond.Categorical.Thms +Silmaril.SSA.RVSDG.LambdaSSA.Diamond.ExplicitRuntime.Thms +Silmaril.SSA.Isotope.LambdaSSA.Kleisli.Thms +Silmaril.Raw.SSA.Isotope.Semantics.Model && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSADiamond.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Acyclic.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Thms +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Categorical.Thms +Mathlib.Tactic.FinCases && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSAAcyclic.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Acyclic.Theta.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Categorical.Thms +Silmaril.Raw.SSA.Isotope.Semantics.Model && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSAAcyclicTheta.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.ExplicitRuntime.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Acyclic.Theta.ExplicitRuntime.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.ExplicitRuntime.Reverse.Renumbered.Thms +Silmaril.SSA.RVSDG.NestedTheta.Partial.Thms +Silmaril.Raw.SSA.Isotope.Semantics.Model && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSAAcyclicToken.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.Categorical.Wires.Thms +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.Flat.Numbered.Recognize.Atomic.Thms +Silmaril.SSA.RVSDG.NestedTheta.Isomorphism.Defs +Silmaril.Raw.SSA.Isotope.Semantics.Model && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSAAcyclicSequentialTheta.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.Flat.Serial.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.Flat.Serial.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.Flat.Serial.Recognize.Thms +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.ExplicitRuntime.Reverse.Thms +Silmaril.Raw.SSA.Isotope.Semantics.Model && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSASerialCuts.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Conditional.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Conditional.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Conditional.Reverse.Thms +Silmaril.SSA.RVSDG.NestedTheta.Isomorphism.Defs +Silmaril.Raw.SSA.Isotope.Semantics.Model && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSAConditionalTheta.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.LoopDiamond.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Acyclic.Theta.LoopDiamond.% +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.Flat.Fork.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.LoopDiamond.Reverse.Thms +Silmaril.SSA.RVSDG.Isomorphism.Defs +Silmaril.Raw.SSA.Isotope.Semantics.Model && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSALoopDiamond.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.OrderedTheta.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.OrderedTheta.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.OrderedTheta.Thms +Silmaril.Raw.SSA.Isotope.Semantics.Model && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSAOrderedTheta.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.TwoBlock.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.TwoBlock.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.TwoBlock.ExplicitRuntime.Thms +Silmaril.Raw.SSA.Isotope.Semantics.Model && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSATwoBlock.lean)

# Wasm operational, semantics and Python core regressions.
check-integrations-operational:
	$(if $(filter Silmaril +Silmaril.Wasm.Execution.Core.Entry.Thms +Silmaril.Wasm.Execution.Core.Entry.Program.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Execution.Core.Exec.InstantiateIff +Silmaril.Wasm.Validation.Intrinsic.Thms +Silmaril.Wasm.Execution.Core.Entry.Program.Thms && $(LAKE) env lean -DwarningAsError=true tests/wasm/module-entry/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Execution.Core.Entry.Program.Versions.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Execution.Core.Exec.InstantiateIff && $(LAKE) env lean -DwarningAsError=true tests/wasm/operational-program/Version.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Execution.Core.Intrinsic.Normalize.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/wasm/intrinsic-machine/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Execution.Core.Intrinsic.LiveLift.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/wasm/intrinsic-machine/LiveLift.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Execution.Core.Intrinsic.Observation.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/wasm/intrinsic-machine/Observation.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Theta.Institution.% +Silmaril.Proofs.SSA.RVSDG.Theta.Institution.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Theta.Institution.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGThetaInstitution.lean)
	$(if $(filter Silmaril +Silmaril.Semantics.Operational.Policy.Thms +Silmaril.Wasm.Execution.Core.Intrinsic.OpSem.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/semantics/operational-policy/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Semantics.Operational.Program.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/semantics/operational-program/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Core.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/languages/python/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.Locals.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/languages/python/integer-local-compiler/Regression.lean && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/integer-local-compiler/check_branches.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Core.Rules.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Logic.Operational.SOS.Marked.Policy.Thms +Silmaril.Logic.Operational.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/languages/python/sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.Closure.Call.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/languages/python/closure-compiler/Call.lean)
	$(if $(filter Silmaril +Silmaril.Logic.Operational.Machines.Thms +Silmaril.X86.OperationalInstitution.Thms +Silmaril.Wasm.Institution.Operational.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Logic.Operational.Machines.Thms +Silmaril.X86.OperationalInstitution.Thms +Silmaril.Wasm.Institution.Operational.Thms && $(LAKE) env lean -DwarningAsError=true tests/semantics/operational-institutions/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallResolution.% +Silmaril.Proofs.Wasm.Institution.Operational.CallResolution.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallResolution.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/direct-call-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.% +Silmaril.Proofs.Wasm.Institution.Operational.CallResolution.Indirect.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/indirect-call-resolution/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Context.% +Silmaril.Proofs.Wasm.Institution.Operational.CallResolution.Indirect.Context.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Context.Resume.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/indirect-call-context/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Source.% +Silmaril.Proofs.Wasm.Institution.Operational.CallResolution.Indirect.Source.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Source.Thms +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Context.Resume.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/indirect-call-source/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.GraphEntry.% +Silmaril.Proofs.Wasm.Institution.Operational.CallResolution.Indirect.GraphEntry.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.GraphEntry.Conditional.Thms +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.GraphEntry.Control.Thms +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.GraphEntry.Loop.Resume.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/indirect-graph-entry/Regression.lean && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/indirect-graph-entry/Nested.lean && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/indirect-graph-entry/Loop.lean && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/indirect-graph-entry/LoopResume.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.MemoryGrow.% +Silmaril.Proofs.Wasm.Institution.Operational.MemoryGrow.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.MemoryGrow.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/memory32-grow-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallFrame.% +Silmaril.Proofs.Wasm.Institution.Operational.CallFrame.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallFrame.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/typed-call-frame-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallContinuation.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/call-continuation-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.StraightLine.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.StraightLine.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallContinuation.StraightLine.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/straight-line-call-continuation/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Declaration.% +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.% +Silmaril.Wasm.Institution.Operational.CallContinuation.StraightLine.Sequence.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.StraightLine.Sequence.% +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.DirectSequence.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.DirectSequence.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallContinuation.StraightLine.Sequence.Native.Thms +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/checked-direct-call-sequence/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.Graph.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/rank-recursive-calls/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.Nested.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.Nested.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallContinuation.Nested.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/nested-call-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/typed-outer-call-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/computed-inner-call-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Sequence.% +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Prefix.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Sequence.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Prefix.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Sequence.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/compositional-call-arguments/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Sequence.Composed.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Sequence.Composed.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Sequence.Composed.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/composed-outer-call-continuation/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.Division.% +Silmaril.Proofs.Wasm.Institution.Operational.Division.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.Division.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/guarded-division-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.MemoryQuery.% +Silmaril.Proofs.Wasm.Institution.Operational.MemoryQuery.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.MemoryQuery.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/memory32-query-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.MemoryWrite.% +Silmaril.Proofs.Wasm.Institution.Operational.MemoryWrite.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.MemoryWrite.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/memory32-write-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.LegacyDivision.% +Silmaril.Proofs.Wasm.Institution.Operational.LegacyDivision.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.LegacyDivision.V1.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/v1-division-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.LegacyDivision.% +Silmaril.Proofs.Wasm.Institution.Operational.LegacyDivision.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.LegacyDivision.Transport.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/lime1-division-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.Locals.% +Silmaril.Proofs.Wasm.Institution.Operational.Locals.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.Locals.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/typed-locals-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.Blocks.% +Silmaril.Proofs.Wasm.Institution.Operational.Blocks.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.Blocks.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/scalar-block-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.Blocks.% +Silmaril.Proofs.Wasm.Institution.Operational.Blocks.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.Blocks.Indexed.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/indexed-block-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.Blocks.% +Silmaril.Proofs.Wasm.Institution.Operational.Blocks.% +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.Blocks.Context.Thms +Silmaril.Wasm.Institution.Operational.Blocks.Native.Thms +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.Graph.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/structured-label-context/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.BranchExit.% +Silmaril.Proofs.Wasm.Institution.Operational.BranchExit.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.BranchExit.Native.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/nested-branch-sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.Loops.% +Silmaril.Proofs.Wasm.Institution.Operational.Loops.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Institution.Operational.Loops.Native.Thms +Silmaril.Wasm.V1.Validation.Instructions && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/wasm/scalar-loop-native/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Semantics.SOS.% +Silmaril.Proofs.Semantics.SOS.% +Silmaril.Logic.Operational.SOS.% +Silmaril.Proofs.Logic.Operational.SOS.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Logic.Operational.SOS.Thms +Silmaril.Logic.Operational.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/semantics/sos/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Logic.Operational.SOS.Marked.% +Silmaril.Proofs.Logic.Operational.SOS.Marked.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Logic.Operational.SOS.Marked.Policy.Thms +Silmaril.Logic.Operational.Thms && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true --run tests/semantics/sos-marked/Regression.lean)
	$(if $(filter Silmaril +Silmaril.RiscV.OperationalInstitution.LPS.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.RiscV.OperationalInstitution.LPS.Thms +Silmaril.X86.OperationalInstitution.Thms +Silmaril.Wasm.Institution.Operational.Thms && $(LAKE) env lean -DwarningAsError=true tests/semantics/rv64-operational/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Machine.AArch64.% +Silmaril.Proofs.Machine.AArch64.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Machine.AArch64.Fixtures.Thms +Silmaril.Machine.AArch64.Litmus.Thms +Silmaril.Machine.AArch64.Rel.Thms +Silmaril.Machine.AArch64.Rel.Examples.Thms +Silmaril.Machine.AArch64.Memory.Examples.Thms +Silmaril.Machine.AArch64.Difftest.Checks +Silmaril.Machine.AArch64.Difftest.Runs.Checks && $(LAKE) env lean -DwarningAsError=true tests/semantics/aarch64/Regression.lean && bash tools/aarch64-difftest/fixtures/build.sh --check-lean && bash tools/aarch64-difftest/litmus/build.sh --check-lean && bash tools/aarch64-difftest/check-vectors.sh)
	$(if $(filter Silmaril +Silmaril.Semantics.Operational.Determinism.Fuel.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/semantics/operational-determinism/Regression.lean)

# The Python source and closure compilers and module entry.
check-integrations-python:
	$(if $(filter Silmaril +Silmaril.Languages.Python.Source.Scope.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/languages/python/source-scope/Regression.lean && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-scope/check_intake.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Source.Closure.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/languages/python/source-closure/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Source.Closure.Frame.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/languages/python/source-frame-layout/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.Closure.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/languages/python/closure-compiler/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.Closure.Body.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/languages/python/closure-compiler/BodyTheorems.lean && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-scope/check_intake.py --closure-bodies)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.Closure.Link.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/languages/python/closure-compiler/Link.lean)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.Closure.CodeNames.Defs +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Languages.Python.Compile.Closure.CodeNames.Defs +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Defs && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/closure-compiler/check_conames.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.Closure.Run.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/languages/python/closure-compiler/RunnerTheorems.lean && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/closure-compiler/check_runs.py && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/closure-compiler/check_freevars.py && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/closure-compiler/check_cellvars.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.Closed.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/languages/python/closed-source/Regression.lean && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-scope/check_intake.py --closed-compiler)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.ModuleEntry.Thms,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-module-entry/check_intake.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.ModuleEntry.Run.Thms,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-module-entry/check_run.py)

# Python module-entry functions.
check-integrations-python-functions:
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Thms,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-module-entry/check_functions.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-module-entry/check_function_run.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.Closure.VarNames.Defs +Silmaril.Languages.Python.Compile.Closure.VarNames.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Languages.Python.Compile.Closure.VarNames.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-module-entry/check_varnames.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-module-entry/check_keyword_default.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I scripts/check-python-division-call-transport.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I scripts/check-python-finite-numeric-equality.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I scripts/check-python-mixed-finite-addition.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.Closure.Run.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Languages.Python.Compile.Closure.Run.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-module-entry/check_return_local_call.py && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-module-entry/check_factory_results.py && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-module-entry/check_nested_lambdas.py)

# Native SQLite, Wasm, release, ELF and compiler explorer suites.
check-integrations-tools:
	$(if $(filter Silmaril $(SQLITE_SOURCE_SPEC_TARGETS),$(CHECK_TARGETS)),\
		$(CHECK_GROUP_BUILD) $(SQLITE_SOURCE_SPEC_TARGETS) && LAKE="$(LAKE)" bash examples/sqlite-source-spec/check.sh --lean)
	$(if $(filter Silmaril $(SQLITE_NAMED_BAG_TARGET),$(CHECK_TARGETS)),\
		LAKE="$(LAKE)" bash examples/sqlite-named-bag/check.sh)
	$(if $(filter Silmaril $(SQLITE_TIMEOUT_SOURCE_TARGET),$(CHECK_TARGETS)),\
		$(CHECK_GROUP_BUILD) $(SQLITE_TIMEOUT_SOURCE_TARGET) +Silmaril.Elf.LeafBundle.Canonical.Checks && LAKE="$(LAKE)" bash examples/sqlite-source-spec/check-timeout.sh --lean)
	$(if $(filter Silmaril $(SQLITE_DIAGNOSTIC_PREDICATE_TARGETS),$(CHECK_TARGETS)),\
		LAKE="$(LAKE)" $(PYTHON) -I -B tools/sqlite-diagnostic-predicates/replay.py --lean-only)
	$(if $(filter Silmaril +Silmaril.X86.PureLeaf.Thms +Silmaril.X86.PureLeaf.CFG.Thms sqlite-pure-propose,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tools/sqlite-pure-leaf/check.py)
	$(if $(filter Silmaril +Silmaril.Elf.LeafBundle.Thms,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -IB tools/sqlite-leaf-bundle/check.py)
	$(if $(filter Silmaril +Silmaril.Elf.LeafBundle.Dasl.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -IB tools/sqlite-leaf-bundle/dasl.py --linked-only --out .lake/sqlite-leaf-bundle/dasl-check)
	$(if $(filter Silmaril +Silmaril.Elf.LeafBundle.Canonical.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -IB tools/sqlite-canonical-pure/replay.py)
	$(if $(filter Silmaril +Silmaril.Elf.Corpus.SqliteTranslationRecord.%,$(CHECK_TARGETS)),$(PYTHON) -I scripts/check-sqlite-translation-record.py)
	$(if $(CHECK_GROUPS_SPLIT),,$(MAKE) check-integrations-lemon-wasm)
	$(if $(CHECK_GROUPS_SPLIT),,$(MAKE) check-integrations-release)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Theta.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Theta.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.Theta.Categorical.Thms +Silmaril.Raw.SSA.Isotope.LetIter.Semantics.Categorical.Kleisli && $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSATheta.lean)
	$(if $(filter Silmaril +Silmaril.Formats.JsonDemo.KParser.Defs +Silmaril.Formats.JsonDemo.KLexer.Defs,$(CHECK_TARGETS)),$(LAKE) env lean -DautoImplicit=false -DwarningAsError=true benchmarks/json-kernel-bench/JsonFixture.lean)
	$(if $(filter Silmaril +Silmaril.Formats.JsonDemo.KParser.Defs +Silmaril.Formats.JsonDemo.KLexer.Defs,$(CHECK_TARGETS)),$(PYTHON) -I benchmarks/json-kernel-bench/bench.py 5 10 20)

# The SQLite Lemon and Wasm machine checks of check-integrations-tools, a group of their own with
# CHECK_JOBS of 4 or more (check-integrations-tools runs them in place otherwise).
check-integrations-lemon-wasm:
	$(if $(filter sqlite-lemon-tables $(SQLITE_LEMON_CONTROL),$(CHECK_TARGETS)),\
	  $(CHECK_GROUP_BUILD) sqlite-lemon-tables && bash tools/sqlite-lemon/check.sh --push,\
	  $(if $(filter $(SQLITE_LEMON_SOURCE_TARGET) $(SQLITE_LEMON_AUTOMATON_TARGET) $(SQLITE_LEMON_FIRST_TARGET) $(SQLITE_LEMON_LOOKAHEAD_TARGET) $(SQLITE_LEMON_ACTIONS_TARGET),$(CHECK_TARGETS)),\
	    bash tools/sqlite-lemon/check.sh \
	      $(if $(filter $(SQLITE_LEMON_SOURCE_TARGET),$(CHECK_TARGETS)),--source-only) \
	      $(if $(filter $(SQLITE_LEMON_AUTOMATON_TARGET),$(CHECK_TARGETS)),--automaton-only) \
	      $(if $(filter $(SQLITE_LEMON_FIRST_TARGET),$(CHECK_TARGETS)),--first-only) \
	      $(if $(filter $(SQLITE_LEMON_LOOKAHEAD_TARGET),$(CHECK_TARGETS)),--lookahead-only) \
	      $(if $(filter $(SQLITE_LEMON_ACTIONS_TARGET),$(CHECK_TARGETS)),--actions-only)))
	$(if $(filter $(SQLITE_LEMON_LOGICAL_TARGET),$(CHECK_TARGETS)),LAKE="$(LAKE)" PYTHON="$(PYTHON)" bash tools/sqlite-lemon/normalized-input.sh --check-order)
	$(if $(filter Silmaril +Silmaril.Wasm.Execution.Core.Entry.Determinism.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/wasm/operational-determinism/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Execution.Core.GlobalProfile.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/wasm/global-profile/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Execution.Core.Entry.ClosedFunctional.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Wasm.Det.NaN.Litmus.Thms +Silmaril.Wasm.Execution.Core.Exec.InstantiateIff && $(LAKE) env lean -DwarningAsError=true tests/wasm/closed-functional/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Execution.Core.Intrinsic.OpSem.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/wasm/intrinsic-machine/OpSem.lean && $(LAKE) env lean -DwarningAsError=true tests/wasm/intrinsic-machine/Call.lean)
	$(if $(filter +Silmaril.Wasm.Execution.Core.MemoryProfile.Thms,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/wasm/memory-profile/Regression.lean)
	$(if $(filter Silmaril +Silmaril.Wasm.Binaryen.Intrinsic.% +Silmaril.Proofs.Wasm.Binaryen.Intrinsic.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" bash tests/wasm/binaryen-intrinsic/check.sh)

# Lower-parallelism runs still run the release and explorer checks in order.
.PHONY: check-integrations-release-core check-integrations-explorer
check-integrations-release: check-integrations-release-core
	$(MAKE) check-integrations-explorer

check-integrations-release-core:
	$(if $(filter wasm-opt,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) $(RELEASE_BINARIES) && $(MAKE) release-check)
	$(if $(filter elf-pages,$(CHECK_TARGETS)),$(MAKE) elf-check)
	$(if $(filter sqlelf-pages,$(CHECK_TARGETS)),$(MAKE) sqlelf-check)

check-integrations-explorer:
	$(if $(filter cexplorer-export CompilesToExamples,$(CHECK_TARGETS)),$(MAKE) compiler-explorer-check)

.PHONY: sqlite-lemon-check
sqlite-lemon-check:
	$(LAKE) build --wfail $(SQLITE_LEMON_TARGETS)
	bash tools/sqlite-lemon/check.sh --push

# The Lean-NDJSON fixture is what lean4export writes now (docs/projects/formal-rows.md).
lean-ndjson-check:
	scripts/lean-ndjson/export-fixtures.sh --check

# The compiler explorer end to end: the exporter on every manifest, the statuses against
# examples/compiler-explorer/expected-status.txt, the database and view tests
# (docs/projects/compiler-explorer.md).
compiler-explorer-check:
	$(MAKE) -j2 compiler-explorer-unit-check compiler-explorer-evidence-check

.PHONY: compact-c-check
compact-c-check:
	LAKE="$(LAKE)" bash tools/compiler-explorer/compact-check.sh

compiler-explorer-evidence-check:
	LAKE="$(LAKE)" PYTHON="$(PYTHON)" tools/compiler-explorer/check.sh

compiler-explorer-unit-check:
	$(PYTHON) -I tools/compiler-explorer/tests/test_cexplorer.py
	node --test tools/compiler-explorer/tests/view.test.mjs

COMPILER_EXPLORER_DB ?= .lake/compiler-explorer/explorer.sqlite
compiler-explorer-serve:
	@mkdir -p "$(dir $(COMPILER_EXPLORER_DB))"
	$(PYTHON) -I tools/compiler-explorer/cexplorer.py ingest "$(COMPILER_EXPLORER_DB)" examples/compiler-explorer/manifests/*.json
	$(PYTHON) -I tools/compiler-explorer/cexplorer.py serve "$(COMPILER_EXPLORER_DB)"

# The logic graph's records files: editing a records file
# rebuilds its loader incrementally (docs/projects/logic-graph.md).
logic-graph-check:
	LAKE="$(LAKE)" scripts/logic-graph/test-incremental.sh

.PHONY: multipart-jsonl-check multipart-jsonl-build multipart-jsonl-replay
multipart-jsonl-check: multipart-jsonl-build
	$(MAKE) multipart-jsonl-replay

multipart-jsonl-build:
	$(LAKE) build --wfail --no-cache $(MULTIPART_JSONL_TARGETS)

multipart-jsonl-replay:
	LAKE="$(LAKE)" $(PYTHON) -I scripts/multipart-jsonl/check.py
	LAKE="$(LAKE)" $(PYTHON) -I scripts/multipart-jsonl/check-emitter.py

# The ELF reader's pinned files, generated modules and explorer data (docs/projects/systems/elf-reader.md).
ELF_PINNED := $(foreach n,HelloGcc HelloClang Sha256sum ZlibChecksums ZlibLibz GlibcLibm GlibcLibc,\
	Silmaril.Elf.Staged.Pinned.$(n).Thms Silmaril.Elf.Staged.Pinned.$(n).Functions)
ELF_REGION_PROOFS := Silmaril.Elf.Staged.Pinned.HelloGcc.Regions.Examples.Thms \
	Silmaril.Machine.Region.X86.CFG.Semantic.Thms Silmaril.Machine.Region.X86.CFG.View.Thms
elf-check:
	examples/elf/pin.sh --check
	$(LAKE) build --wfail elf-staged elf-pages Silmaril.Elf.Staged.Reader.Examples \
		$(ELF_PINNED) $(ELF_REGION_PROOFS) Silmaril.Elf.Staged.Pinned.ZlibChecksums.Contracts
	scripts/elf-reader/gen.sh --check
	scripts/elf-reader/test-pages.sh

# The explorer's SQLELF elf_sections tables (tools/sqlelf-pages, docs/projects/sqlelf.md).
sqlelf-check:
	$(LAKE) build --wfail sqlelf-pages
	tools/sqlelf-pages/self-test.sh

release-check:
	$(PYTHON) tools/binaryen-lean/check-release.py --jobs $$(nproc) --report build/wasm-checks.json
	$(MAKE) stage
	build/bin/sil --help >/dev/null
	build/bin/sil wasm opt --print-presets >/dev/null

process-check:
	$(LAKE) build --wfail \
		Silmaril.Process.Thms \
		Silmaril.Process.Model.Thms \
		Silmaril.Process.Shapes.Thms \
		Silmaril.Process.Syscalls.Linux.Thms \
		Silmaril.Process.Syscalls.X86.Thms \
		Silmaril.Process.X86.Thms \
		Silmaril.Process.RiscV.Thms \
		Silmaril.Process.Probes.Thms \
		Silmaril.Process.Musl.Thms \
		Silmaril.Process.Sha256.Thms \
		Silmaril.Process.LPS.Problems.GnuSha256sum.Close
	$(MAKE) process-gates
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/NullPointerEquality.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/BitwiseRuntime.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/MemberRuntime.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/ShiftRuntime.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonPredicateContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/GnuDefaultVisibility.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/MimallocOsContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/MimallocOsFlagsContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/SqliteBuildQueriesContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/SqliteGlobalVersionExecution.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/SqliteGlobalVersionMachine.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/DarkhttpdLogEncodingContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonArraySizeContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonSuffixContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_suffix_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonDetachContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonDetachMachine.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/cerberus/CjsonArrayItemObservation.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonArrayItemContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonArrayItemMachine.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_array_item_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/cerberus/CjsonInsertObservation.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonInsertContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonInsertMachine.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_insert_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_array_item_inputs.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonArrayEquivalence.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_array_equivalence_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonDetachEquivalence.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_detach_equivalence_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_detach_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/LoopControl.lean)

# Source-only process gates; they read no build output.
process-gates:
	$(PYTHON) -I tools/corpus/check_cjson_predicate_inputs.py
	$(PYTHON) -I tools/corpus/check_mimalloc_os_inputs.py
	$(PYTHON) -I tools/corpus/check_mimalloc_os_flag_inputs.py
	$(PYTHON) -I tools/corpus/check_sqlite_build_query_inputs.py
	$(PYTHON) -I tools/corpus/check_darkhttpd_logencoding_inputs.py
	$(PYTHON) -I tools/corpus/check_cjson_array_size_inputs.py
	$(PYTHON) -I tools/corpus/check_cjson_suffix_inputs.py
	$(PYTHON) -I tools/corpus/check_cjson_detach_inputs.py
	$(PYTHON) tools/process-release/facts.py --check
	$(PYTHON) tools/process-release/check_headers.py
	$(PYTHON) apps/sha256sum-min/build.py --verify-only
	$(PYTHON) tools/verification-projects/x86_probe_problems.py check
	@if [ "$$(uname -s)" = Linux ]; then \
		$(PYTHON) -B tools/verification-projects/lps_probes.py check --offline; \
	else \
		echo 'lps probe ELF rebuild skipped on non-Linux host; CI runs the Linux offline and native gates'; \
	fi

# The project framework, its format adapters and shapes, and the self-test module (its own
# library, see lakefile.toml). `make project-check` also runs the Rust CLI over them.
project-lean:
	$(LAKE) build --wfail \
		Silmaril.Project.Defs \
		Silmaril.Project.Formats.Thms \
		Silmaril.Project.Shapes.Format.Thms \
		Silmaril.Project.Shapes.Language.Thms \
		Silmaril.Project.Shapes.Consequence.Thms \
		Silmaril.Project.Languages.Wasm.Defs \
		Silmaril.Project.Shapes.Elf.Thms \
		Silmaril.Project.Shapes.X86.Thms \
		Silmaril.Project.Shapes.Cli.Thms \
		Silmaril.Project.Room.Thms \
		Silmaril.Project.Shapes.SysV.Thms \
		Silmaril.Project.Shapes.C.Thms \
		Silmaril.Project.Shapes.SysV.Rtl.Defs \
		Silmaril.Project.Shapes.CompilesTo.Thms \
		Silmaril.LogicGraph.Consequence.Containers.Defs \
		Silmaril.LogicGraph.Audit.Defs \
		Silmaril.LogicGraph.Catalogue.Defs \
		ProjectSelfTest \
		SysVTvExample \
		CompilesToExamples

project-tool:
	$(CARGO) build --release --locked --manifest-path tools/silmaril-project/Cargo.toml
	@mkdir -p build/bin
	cp "$(PROJECT_TARGET)/release/silmaril-project" build/bin/silmaril-project
	cp scripts/sil build/bin/sil
	chmod +x build/bin/sil

# The explorer page and its database in _site, from the built libraries of the project's modules
# (silmaril.toml); .github/workflows/pages.yml publishes _site to Hosted CAS
# (https://silmaril.autoresearch.inc/). With PAGES_SOURCE_REV, a commit of PAGES_SOURCE_URL that
# holds these sources (the Explorer workflow passes the pushed commit), the page
# links problems and answers to their Lean sources there. It is not guessed from the checkout: a
# local or build-service HEAD may be a commit GitHub does not have, and its links would be broken.
PAGES_SOURCE_URL ?= https://github.com/hiloopai/silmaril-lean
PAGES_SOURCE_REV ?=
# A reused worker can have unmarked Explorer directories and stale sidecars.
# Keep the checkout and build caches in place, but archive only a fresh _site.
PAGES_ARCHIVE_ROOT :=
override PAGES_DIR := $(if $(PAGES_ARCHIVE_ROOT),$(PAGES_ARCHIVE_ROOT)/)_site

.PHONY: pages-archive
pages-archive:
	@set -eu; \
	stage=$$(mktemp -d .pages.XXXXXXXX); \
	trap 'rm -rf "$$stage"' EXIT; \
	$(MAKE) pages PAGES_ARCHIVE_ROOT="$$stage"

pages: project-tool
	build/bin/silmaril-project dump --lake lake
	build/bin/silmaril-project check
	build/bin/silmaril-project sqlite --httpvfs > /dev/null
	mkdir -p "$(PAGES_DIR)"
	# Add the public corpus to the same DB the published Corpus tab opens.
	rm -f "$(PAGES_DIR)/project.sqlite"
	PYTHONPATH="$(CURDIR)/scripts/corpus" $(PYTHON) scripts/corpus/database.py --base .lake/silmaril/project.sqlite --output "$(PAGES_DIR)/project.sqlite" \
	  $(if $(PAGES_SOURCE_REV),--source-rev $(PAGES_SOURCE_REV))
	# The component-test page reads the binaries, their WAT, the report and the oracle's results.
	mkdir -p "$(PAGES_DIR)/component-tests"
	cp examples/component-tests/*.wasm examples/component-tests/*.wat examples/component-tests/*.json "$(PAGES_DIR)/component-tests/"
	$(PYTHON) -I tools/compiler-explorer/fixtures.py viewer --out "$(PAGES_DIR)"
	$(PYTHON) -I tools/compiler-explorer/pages.py --project "$(PAGES_DIR)/project.sqlite" --out "$(PAGES_DIR)/compiler"
	# The Wasm component, module and function pages read static files next to the page.
	lake build wasm-pages
	.lake/build/bin/wasm-pages silmaril/artifacts.toml "$(PAGES_DIR)"
	# The acceptor section reads the committed Wasmtime harness report (make acceptor-report).
	cp tools/wasm-acceptor-harness/report.json "$(PAGES_DIR)/acceptor-runs.json"
	# The WAST tab reads the committed spec-suite report and oracle results.
	$(PYTHON) -I tools/wasm-wast/gen.py site "$(PAGES_DIR)"
	# The Containers tab reads the descriptions of the worked examples (docs/projects/systems/containers-examples.md).
	lake build --wfail Silmaril.Containers.Noop.Thms Silmaril.Containers.Fixtures.Thms Silmaril.Containers.Mini.Thms Silmaril.Containers.Http.Thms Silmaril.Containers.HttpServe.Thms
	lake env lean --run examples/containers/Examples.lean --json "$(PAGES_DIR)/containers-examples.json"
	# The ELF pages read the checked theorem modules of the pinned files (tools/elf-pages).
	lake build --wfail elf-pages $(ELF_PINNED) $(ELF_REGION_PROOFS) Silmaril.Elf.Staged.Pinned.ZlibChecksums.Contracts
	lake env .lake/build/bin/elf-pages "$(PAGES_DIR)"
	# The SQLELF elf_sections tables read their checked theorem modules (tools/sqlelf-pages).
	lake build --wfail sqlelf-pages
	lake env .lake/build/bin/sqlelf-pages "$(PAGES_DIR)"
	# Index the finished SQLite snapshot and all of the published sidecars.
	build/bin/silmaril-project explore --db "$(PAGES_DIR)/project.sqlite" --out "$(PAGES_DIR)/index.html" --vfs-chunk 65536 \
	  $(if $(PAGES_SOURCE_REV),--source-url $(PAGES_SOURCE_URL) --source-rev $(PAGES_SOURCE_REV))
ifneq ($(PAGES_ARCHIVE_ROOT),)
	# Compress only the worker-to-runner transport to fit the per-file transfer limit.
	cp build/bin/silmaril-project "$(PAGES_DIR)/.silmaril-project-bin"
	tar -czf "$(PAGES_ARCHIVE_ROOT)/pages-site.tar.gz" -C "$(PAGES_ARCHIVE_ROOT)" _site
	test ! -d pages-site.tar.gz
	mv -f "$(PAGES_ARCHIVE_ROOT)/pages-site.tar.gz" pages-site.tar.gz
endif

# The committed runtime report of the acceptor components (tools/wasm-acceptor-harness/report.json):
# every suite under Wasmtime, by this fixed command (the report records it and has no timestamps,
# so a rerun on the same files writes the same bytes). CI reruns it and fails on any difference.
acceptor-report:
	cd tools/wasm-acceptor-harness && CARGO_TARGET_DIR=target $(CARGO) build --release --locked
	cd tools/wasm-acceptor-harness && LC_ALL=C target/release/wasm-acceptor-harness suites/*.json --out report.json

# The registry and records checks, without Lean (what CI runs when their inputs change).
project-registry: project-tool
	SIL=build/bin/silmaril-project examples/project/registry-check.sh

project-check: project-tool
	LAKE="$(LAKE)" SIL=build/bin/silmaril-project examples/project/selftest.sh

demo: tools
	$(PYTHON) tools/binaryen-lean/test-release-demo.py --bin-dir build/bin

demo-process:
	$(LAKE) build --wfail Silmaril.Process.Thms

demo-sha256:
	$(LAKE) build --wfail Silmaril.Process.CLI.Sha256Cli.Binary Silmaril.Process.LPS.Problems.Sha256Cli.EndToEnd
	$(LAKE) build --wfail Silmaril.Process.LPS.Problems.GnuSha256sum.Close

help:
	@echo 'make tools    Build seven native Wasm tools and stage build/bin/sil'
	@echo 'make library  Check every included Lean library module'
	@echo 'make cache    Restore dependencies; with LAKE_CI_BUCKET, the seed of main and the check targets'
	@echo 'make check    Build library, tools and proof roots; run native regressions (CHECK_JOBS=2)'
	@echo 'make project-tool   Build sil project (Cargo) and stage it in build/bin'
	@echo 'make project-registry  Run the sil project checks that need no Lean: init, lock, lint'
	@echo 'make compiler-explorer-serve  Browse compiler fixtures locally (127.0.0.1:8765)'
	@echo 'make compact-c-check  Check the compact C codecs, examples and selected proof modules'
	@echo 'make project-check  Run the sil project self-test: init, lock, lint, dump, check, explore'
	@echo 'make acceptor-report  Run the Wasm acceptor suites under Wasmtime and write tools/wasm-acceptor-harness/report.json'
	@echo 'make pages    Write the explorer site to _site, as published to Hosted CAS (needs the project libraries built)'
	@echo 'make demo     Build tools; run the assemble/optimize/link/execute example'
	@echo 'make demo-process  Build the public process headers and theorem slice'
	@echo 'make demo-sha256   Build the sha256-cli and GNU sha256sum-min end-to-end proofs'
	@echo 'make process-check Run process facts, layout, catalogue and probe gates'
	@echo 'make x86-abi-check Run Linux and System V ABI regressions and the native x86-64 probe'
	@echo 'make stage    Stage already-built tools without compiling'

# The Cerberus oracle replays over benchmarks/cerberus-elaboration/oracle (docs/projects/cerberus.md).
CERBERUS_ORACLE := benchmarks/cerberus-elaboration/oracle
.PHONY: cerberus-oracle
cerberus-oracle:
	.lake/build/bin/ci_cerberus_genuine_oracle $(CERBERUS_ORACLE)
	.lake/build/bin/ci_cerberus_elaboration_oracle $(CERBERUS_ORACLE)
	.lake/build/bin/ci_cerberus_integer_cast $(CERBERUS_ORACLE)
	.lake/build/bin/ci_cerberus_parameter_call $(CERBERUS_ORACLE)/call-id/core.sexp.gz
