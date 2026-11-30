# Standalone direct-channel Pub/Sub

This experimental C1 model covers decoded `SUBSCRIBE channel [channel ...]`,
`UNSUBSCRIBE [channel ...]` and `PUBLISH channel message` on a standalone
Redis OSS 8.12.0 primary at commit `215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`.
A schedule gives the server's execution order for a fixed finite roster of live
clients. Each connection has a fixed RESP2 or RESP3 mode and a collection of
distinct direct channel names. Channels and messages are octet sequences,
including the empty sequence. Requests have passed lookup and arity checks.
The profile assumes unrestricted ACLs, enabled reply output, and no resource
or other environmental gates. [Reference pin](reference.json) · [Coverage shard](pubsub-coverage.toml)

| Command | Typed transition and output | Pinned evidence |
| --- | --- | --- |
| `SUBSCRIBE` | Add each argument in argument order and emit a confirmation with the post-argument count, including for a duplicate. | [Metadata][subscribe] · [Membership and confirmation][membership] · [Command loop][loops] |
| Explicit `UNSUBSCRIBE` | Remove each argument in argument order and emit a confirmation with the post-argument count, including for an absent or repeated channel. | [Metadata][unsubscribe] · [Membership and confirmation][membership] · [Command loop][loops] |
| No-argument `UNSUBSCRIBE` | Emit one confirmation per channel in a permutation of the current channels, with counts descending to zero. With no channels, emit one confirmation with a null channel and count zero. | [Dictionary iteration][remove-all] · [Null channel][shapes] |
| `PUBLISH` | An admitted command emits one message with the exact channel and payload to each direct subscriber and an integer count to the publisher. A subscribed RESP2 issuer gets a typed rejection and produces no messages. | [Metadata][publish] · [Fan-out][fanout] · [Integer reply][count] · [Mode gate][mode] |

RESP2 wraps confirmations and messages as typed arrays. RESP3 wraps them as
typed pushes. Confirmations are the only output of successful subscription
commands. The null channel is an option at this boundary. The probe checks the
RESP2 null bulk and RESP3 null forms. The last direct unsubscription exits
subscribed mode within this profile. RESP3 permits a subscribed client to
publish, and a self-publish enqueues the integer before the publisher's own
push. The pinned networking code queues the self-push until after the command
reply and treats subscription confirmations as push-as-reply commands.
[Aggregate shapes][shapes] · [Mode gate][mode] · [Push-as-reply][push-as-reply] · [Self-push deferral][defer] · [Flush][flush]

The explicit-argument order comes from the command loops. The documented
publish order applies to each recipient's stream in server execution order.
The pinned implementation chooses no-argument unsubscription order by walking
the client's channel dictionary. A dispatch can supply any permutation of the
current channels, with an identity permutation for deterministic examples. That
choice abstracts the dictionary iteration, and only its membership and counts
are guaranteed by the model. Each observation has a stream per connection
without an inter-recipient ordering. [Command loops][loops] · [Dictionary iteration][remove-all] · [Documented publish order and DB scope][concepts]

The public theorems identify the distinct direct recipients, relate the
publisher's integer to the clients with an emitted message, and equate each
recipient's projected message stream with the eligible subsequence of the
execution schedule. The ordered history uses the existing `Redis.runSchedule`
and identified operations. The synchronous server room has a reply for each
exchange. Pub/Sub uses a per-connection projection of a command's outputs since
confirmation and delivery can be distinct events and delivery can target a
different connection. The session wrapper carries the existing ordinary data
and connection selections. Erasing the whole session preserves all Pub/Sub
outputs and the final registry. [Definitions][defs] · [Theorems][thms] · [Synchronous Redis room][room]

The boundary is server-side enqueue. Excluded scope includes wire bytes,
negotiation, exact error strings, ordinary and administrative command dispatch,
pattern subscriptions and glob grammar, sharded Pub/Sub, other publish sources
such as keyspace notifications, network delivery and failure, replay, transaction
and script effects, and replication. The Lean theorems concern the model.
The multi-client probes are empirical evidence for the pinned implementation.

## Reproduce

```sh
lake build --wfail +Silmaril.Servers.Redis.PubSub.Thms +Silmaril.Servers.Redis.PubSub.Checks
make check CHECK_TARGETS='+Silmaril.Servers.Redis.PubSub.Thms +Silmaril.Servers.Redis.PubSub.Checks'
lake env lean -DautoImplicit=false -DwarningAsError=true tests/servers/redis-pubsub/Axioms.lean
python3 -I docs/projects/redis-c1/check_pubsub_coverage.py /path/to/redis-8.12.0
```

Run the four-client probe on the pinned Linux amd64 image. The port must be free.

```sh
image=$(python3 -c 'import json; print(json.load(open("docs/projects/redis-c1/reference.json"))["runtime"]["image"])')
docker run --network host --platform linux/amd64 --rm --detach --name redis-c1-direct-probe \
  "$image" redis-server --bind 127.0.0.1 --port 16387 --save '' --appendonly no
python3 -I tests/servers/redis-pubsub/probe.py
docker stop redis-c1-direct-probe
```

The probe checks mixed-protocol delivery across four DBs, binary and empty
octet sequences, duplicate confirmations, null acknowledgments, absent
channels, rejection and recovery in RESP2, RESP3 self-publish order, the
recipient count, and same-named stored keys. It checks the no-argument
confirmation counts and channel set without relying on the dictionary's order.

[subscribe]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/subscribe.json
[unsubscribe]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/unsubscribe.json
[publish]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands/publish.json
[shapes]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/pubsub.c#L266-L333
[membership]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/pubsub.c#L461-L555
[remove-all]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/pubsub.c#L656-L675
[fanout]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/pubsub.c#L718-L746
[loops]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/pubsub.c#L787-L818
[count]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/pubsub.c#L868-L879
[mode]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5043-L5060
[push-as-reply]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L468-L495
[defer]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L562-L577
[flush]: https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4617-L4621
[concepts]: https://github.com/redis/docs/blob/6a3fc1a8cfd79f58a63859f1823da66946b8b74f/content/develop/pubsub/_index.md#L29-L87
[defs]: ../../../Silmaril/Servers/Redis/PubSub/Defs.lean
[thms]: ../../../Silmaril/Servers/Redis/PubSub/Thms.lean
[room]: ../../../Silmaril/Servers/Redis/Institution/Defs.lean
