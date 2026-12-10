# Experimental stable-slot Cluster routing

This C1 slice models a healthy Redis OSS 8.12.0 Cluster of primaries with all
16,384 slots assigned. All nodes agree on one fixed owner map. An action
addresses one primary and supplies an already decoded `GET`, plain `SET`,
`DEL`, `LPUSH` or count-free `LPOP`. Each primary uses the existing standalone
store and handler for DB 0, with no expiry or background changes.
[Release pins](../reference.json) · [Coverage shard](stable-cluster.toml) ·
[Core contract](../../databases/redis.md) · [DB 0 guard][db0]

`hashTag?` finds the first opening brace byte and the first closing brace byte
after it. The bytes between them are used when the tag is nonempty. A missing
opening or closing brace or an empty first pair means hashing the whole key.
For example, `foo{}{bar}` hashes the whole key, `foo{{bar}}zap` hashes `{bar`, and
`}foo{bar}{zap}` hashes `bar`. The scan operates on octets, including NUL and
non-UTF-8 bytes. The CRC is the 16-bit XMODEM variant with polynomial
`0x1021`, a zero initial register, zero final XOR and no reflection. The Lean
implementation uses bit shifts. Redis uses a lookup table. Taking the low
14 bits gives a `Fin 16384`, and `keySlot_lt` exposes the range proof.
[Redis hash-tag split and mask][tag] · [Redis CRC parameters and check vector][crc] ·
[Lean definitions](../../../../Silmaril/Servers/Redis/Cluster/Defs.lean) ·
[Lean theorems](../../../../Silmaril/Servers/Redis/Cluster/Thms.lean)

| Decision order | Observation |
| --- | --- |
| The keys span multiple slots. | Typed `CROSSSLOT`, including when those slots share an owner. |
| All keys agree on a slot and the addressed node differs from its owner. | Typed `MOVED` with the slot and owner identity. |
| The addressed node owns the agreed slot. | Standalone reply, including `WRONGTYPE` where applicable, and the owner's next store. |

Only DEL has multiple key arguments in this fragment. All its keys participate
in slot agreement, including absent keys and repeated occurrences. Once
dispatched, deletion counts each removed key once. Redis extracts the slot
during preprocessing, returns `CROSSSLOT` before `MOVED`, and rejects
redirections before the handler can observe key existence or type. The
decoded profile assumes valid command forms and that admission checks have
passed.
[Pinned key specs][key-specs] · [Slot agreement][slot-agreement] ·
[Cross-slot branch][cross-slot] · [MOVED branch][moved] ·
[Pre-handler routing][dispatch] · [Upstream mixed DEL test][mixed-test]

`dispatch_rejected_preserves_stores` and `dispatch_core_error_preserves_stores`
give equality of the complete store map on routing rejection and on a core
error. `dispatch_local` recovers the standalone reply and entire next store at
the owner. `dispatch_other_store` frames every other node's store.
`dispatch_commutes` and `dispatch_other_reply` show that swapping two commands
addressed to distinct nodes preserves their final store map and each
command's own reply. These statements hold for arbitrary initial store maps
and a fixed owner function.
[Lean theorems](../../../../Silmaril/Servers/Redis/Cluster/Thms.lean)

The probe starts three loopback primaries from the pinned image and waits for
all three to report healthy full coverage before issuing the commands. It
checks nine `CLUSTER KEYSLOT` vectors, the destination and slot in `MOVED`, local
`WRONGTYPE`, mixed-slot DEL on different owners and on one owner, duplicate
and missing keys in same-slot DEL, and owner reads after rejections. Lean
checks the same slot vectors and computes the full XMODEM check value
`0x31C3` for `123456789`. All four full-width vectors were also checked
against the pinned C function.
[Live probe](check_stable_cluster.py) ·
[Lean checks](../../../../Silmaril/Servers/Redis/Cluster/Checks.lean) · [KEYSLOT handler][keyslot]

```sh
lake build --wfail +Silmaril.Servers.Redis.Cluster.Checks
make check CHECK_TARGETS='+Silmaril.Servers.Redis.Cluster.Checks'
git clone --depth 1 --branch 8.12.0 https://github.com/redis/redis.git /tmp/redis-8.12.0
python3 -B docs/projects/redis-c1/experimental/check_stable_cluster.py --source /tmp/redis-8.12.0 --live
```

The model covers decoded commands on a fixed healthy topology. Unassigned
slots, cluster down, ASK and migration, topology changes, replicas and read
scaling, consensus and managed failover, wire reply bytes, admission checks
including ACLs, transactions and scripts are outside the profile. The pin and
probe establish concrete source and runtime evidence for this slice. General
equivalence to the C implementation remains open.

[db0]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c#L1602-L1615
[tag]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/cluster.h#L54-L79
[crc]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/crc16.c#L32-L88
[key-specs]: https://github.com/redis/redis/tree/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands
[slot-agreement]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/cluster.c#L1220-L1241
[cross-slot]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/cluster.c#L1351-L1415
[moved]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/cluster.c#L1526-L1529
[dispatch]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4892-L4916
[mixed-test]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/tests/unit/cluster/misc.tcl#L26-L34
[keyslot]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/cluster.c#L1132-L1136
