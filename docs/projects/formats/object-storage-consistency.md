# Object storage consistency evidence

The experiment covers an initially absent, unversioned object at one fixed key. GET returns whole
contents or absence. PUT replaces the contents and DELETE makes them absent. The observation is an
ordered call/return history with request IDs. Scope excludes HTTP errors, LIST, versioning,
multipart, bucket configuration, and cross-key guarantees.

- **AWS S3.** The User Guide documents strong read-after-write for writes to new keys, overwrites,
  and deletes within a bucket in all AWS Regions. Updates to one key are atomic. An overlapping
  GET can return the old or new whole object. For concurrent PUTs, the guide describes internal
  last-writer-wins and cautions that acknowledgement order need not identify the winner. It
  separately documents eventual consistency for bucket configuration. The Lean register is an
  idealization of the single-key data operations. [S3 data consistency model](https://docs.aws.amazon.com/AmazonS3/latest/userguide/Welcome.html#ConsistencyModel)
- **S3 API details outside the projection.** GET on an absent object can return 404 or 403
  depending on the caller's bucket-list permission. In a versioned bucket a simple DELETE can
  create a delete marker. [GetObject](https://docs.aws.amazon.com/AmazonS3/latest/API/API_GetObject.html) · [DeleteObject](https://docs.aws.amazon.com/AmazonS3/latest/API/API_DeleteObject.html)
- **AWS S3 replication.** The User Guide describes asynchronous copying between separately
  configured buckets, in the same Region or across Regions. The experiment concerns observations
  of a single logical object. [Replicating objects within and across Regions](https://docs.aws.amazon.com/AmazonS3/latest/userguide/replication.html)
- **Hetzner Object Storage.** The overview describes Ceph-backed buckets, and the actions page
  describes basic S3 API compatibility with exceptions. The FAQ says built-in cross-location
  bucket-data replication is unavailable and describes user-managed synchronization. These pages
  give no same-bucket read-after-write or convergence contract. The replicated Lean model is
  provider-neutral. [Overview](https://docs.hetzner.com/storage/object-storage/overview/) · [List of supported actions](https://docs.hetzner.com/storage/object-storage/supported-actions/) · [Cross-location backup FAQ](https://docs.hetzner.com/storage/object-storage/faq/general/#do-you-offer-backup-options-that-work-across-different-locations)

Sources accessed 2026-11-30.

[Definitions](../../../Silmaril/Servers/ObjectStore/Defs.lean) and
[safety theorems](../../../Silmaril/Servers/ObjectStore/Thms.lean) use the existing
`Silmaril.Servers.State.Hist` and `Server.Refines` interface.

## Redis byte KV bridge

The adapter starts with an empty Redis store and an absent object. It admits GET, plain SET
and singleton DEL at a fixed byte key. It preserves call and return order, occurrence IDs and
the exact GET bytes, including the distinction between an empty payload and absence. SET's OK
and both singleton DEL counts map to the object acknowledgement. The execution proof also
relates Redis's final store to the final register contents. [Adapter definitions](../../../Silmaril/Servers/Redis/ObjectStore/Defs.lean)

`strong_of_concurrent` transfers a completed Redis execution with an exact event correspondence
to the strong object's histories. Redis's order witness enforces real time and same-client
invocation order. The object history records real time and has no client identity. The
`replicated_of_concurrent` theorem uses the strong model's existing history inclusion. For
two replicas, a completed PUT of the byte `255` followed by a GET of absence is reachable
when the GET uses the untouched replica. The same history is excluded by the strong register
and by the Redis adapter. This comparison covers finite histories in these models. Pending
Redis calls, replication progress and provider contracts are outside the bridge. [Theorem statements](../../../Silmaril/Servers/Redis/ObjectStore/Thms.lean)

```sh
lake build --wfail +Silmaril.Servers.Redis.ObjectStore.Checks +Silmaril.Servers.Redis.Checks +Silmaril.Servers.ObjectStore.Progress.Thms
```

## Replica progress

The [progress theorems](../../../Silmaril/Servers/ObjectStore/Progress/Thms.lean) use a finite set of
replicas, one authoritative mutation order by execution, and refreshes that sample the current
value. Convergence requires mutation quiescence and a refresh per replica after the cutoff. A read
executed before convergence can still return afterward with its earlier result.

```sh
lake build --wfail +Silmaril.Servers.ObjectStore.Thms +Silmaril.Servers.ObjectStore.Progress.Thms
```
