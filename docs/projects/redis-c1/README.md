# Redis C1 reference inventory

Use Redis Open Source **8.12.0 GA**, tagged at
`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`. It gives C1 a released target
with sparse arrays, compressed bitmaps, key/hash-field/set-member expiry,
sorted-set batch moves and the bundled module stack. The exact source,
documentation, image and module identities are in [reference.json](reference.json).
[GA release][release] · [Tagged source][server] · [Redis documentation snapshot][docs]

- [inventory.json](inventory.json) is the generated command registry. It joins
  `COMMAND INFO` and `COMMAND DOCS` to the tagged core declarations in
  `src/commands/` and the in-tree vector-set registrations. Upstream recommends
  live discovery because it fills in implicit flags, ACL categories and key
  specifications. [Core metadata guide][metadata]
- [coverage.toml](coverage.toml) assigns every inventory family to one area and
  records cross-cutting obligations, examples, first-party roots and six
  implementation batches. `server`, `docs` and `modules` paths are relative to
  the repositories and commits in [reference.json](reference.json). The ledger
  gives the criteria for claiming coverage of a named profile.

## Inventory scope

| Profile | Top-level entries | Entries including registered subcommands |
| --- | ---: | ---: |
| Standalone core with in-tree vector sets | 316 | 468 |
| Standalone core with all four bundled modules | 461 | 693 |
| Cluster core with in-tree vector sets | 316 | 468 |
| Cluster core with all four bundled modules | 460 | 689 |
| Sentinel with its own registry | 15 | 73 |

The union has **715 discoverable entries**. The inventory also includes
`BITCONVERT` and `BITROAROP`, which are hidden from ordinary clients, and
`SFLUSH`, which upstream code generation skips as experimental. Counts include
containers, aliases, deprecated entries and visible admin or debug names.
They count registered subcommands individually and leave handler-parsed forms
such as `CLUSTER MIGRATION STATUS` within their registry entry.
[Visibility and dispatch][dispatch] · [Upstream generator][codegen]

- **Core and vector sets.** The four server profiles share 455 visible core
  entries and 13 vector-set registrations. Vector sets are distributed in-tree,
  loaded through the module API and included by default. `SKIP_VEC_SETS=yes`
  selects a build that omits them. [Build switch][build] · [Registrations][vectors]
- **Bundled modules.** Standalone discovery adds 225 entries from RedisBloom
  (52), RediSearch (125), RedisJSON (25) and RedisTimeSeries (23). These are
  separately pinned loadable components. Cluster discovery omits `FT.CONFIG`
  and its three registered subcommands. The bundle catalog includes discoverable
  underscore/debug names such as `_FT.DEBUG`. Private module IPC, test-only or
  conditional registrations and alternate module builds require source audits
  in their own profiles. [Bundled manifest][bundle] · [RediSearch registration][search]
- **Deployment modes.** Sentinel has 22 entries absent from server modes.
  The two core registry sets for standalone and cluster are identical.
  Cluster admissibility, replication roles, loading, ACLs and protected
  commands are runtime guards. The cluster probes boot a single node without
  peers or slots. Replication, failover, routing, persistence and event traces
  are obligations in the coverage ledger. [Command dispatch][dispatch] · [Cluster routing][cluster]

Rows use lowercase names with `|` for registered subcommands.
`reported_name` preserves differing `COMMAND INFO` spelling. A row's
`profiles` records discovery. An empty list has a source-only
`visibility` reason. `group` preserves the Redis group and `family`
assigns vector sets and bundled commands to their implementation families.
The fixture retains effective arity, flags, ACL, tips and key specs where
reported. Argument grammars, reply semantics and invocation-specific key
extraction need the referenced definitions, handlers and tests. In particular,
discovery does not establish that a command can run in a given state.

The initial Lean core can use batches 1–3 to choose explicit observation
boundaries. Batches 4–6 cover admin and durability, distributed modes, and
the vector-set and module interfaces. The ledger tracks optional transport and
build choices, open plugin interfaces and host boundaries. It describes
formalization requirements and carries no conformance or completed-proof claim.
Silmaril's planned Redis container refinement has a separate executable and
machine boundary. [Container plan](../containers.md#real-images-loading-redis)

## Generate and check

Run from the Silmaril repository root with Git, Python 3.11+ and a Docker daemon
with Linux host networking and `linux/amd64` support.

```sh
git clone --depth 1 --branch 8.12.0 https://github.com/redis/redis.git /tmp/redis-8.12.0
python3 -B docs/projects/redis-c1/generate_inventory.py /tmp/redis-8.12.0
python3 -B docs/projects/redis-c1/generate_inventory.py /tmp/redis-8.12.0 --check
```

The generator checks the checkout SHA and reads tracked source, verifies the
bundle manifest refs and confirms each runtime mode and loaded module version
with `HELLO 3`. It then reconciles name sets and metadata, validates the
ledger's family assignments, examples and Redis source paths, and checks the
fixture byte for byte in `--check` mode. Docker fetches the platform image by
digest when needed. The [image recipe][image] verifies the
[full release tarball][tarball] by SHA-256 and changes the Redis
`protected-mode` default for the image. Treat the image as a registry oracle
with its own build profile.

The probes start server processes directly over private Unix sockets with
the client TCP port disabled. The bundled profiles explicitly load the four
shipped libraries. Cluster requires a temporary loopback-only bus port.
The probe acknowledges that local bus boundary with
`cluster-bus-port-protected-mode no`. Each profile starts from a fresh directory.

[release]: https://github.com/redis/redis/releases/tag/8.12.0
[server]: https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2
[docs]: https://github.com/redis/docs/tree/6a3fc1a8cfd79f58a63859f1823da66946b8b74f/content
[metadata]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/README.md
[dispatch]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c
[codegen]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/utils/generate-command-code.py#L523
[build]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/Makefile#L359
[vectors]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/modules/vector-sets/vset.c#L2339
[bundle]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/modules/modules.yaml
[search]: https://github.com/redisearch/redisearch/blob/2cb41792d2e075ea0950172659d47f7e074dedf2/src/module.c#L5180
[cluster]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/cluster.c
[image]: https://github.com/redis/docker-library-redis/blob/e41cf8112292226a063b81737c5478952488da76/debian/Dockerfile
[tarball]: https://github.com/redis/redis/releases/download/8.12.0/redis-full-8.12.0.tar.gz
