# root-proofs

Machine-checked results about networks of [`root`](https://github.com/encodeous/root) routers, for
users of [Verus](https://github.com/verus-lang/verus). This crate has no running code.

## Results

| Theorem | Statement, with `n` routers |
| --- | --- |
| [`loop_free`](src/loop_free.rs) | At any moment, no path along next hops returns to its start. |
| [`withdrawal`](src/recovery.rs) | After `n` rounds, a router cut off from a destination has no next hop for it. |
| [`recovery`](src/recovery.rs) | After `n * (n + 2)` rounds, packets from a router with a usable path reach the destination, whichever next hops are used. |

`loop_free` allows any policies, restarts, and updates that are lost, repeated, late or out of
order. The other two hold once the network stands still, `withdrawal` again for any policies. In a
round, every router advertises, then all updates arrive, then all requests.

`a_call_is_an_action` and `a_call_is_a_turn` connect these results to calls of the real `Router`.
`rounds_can_happen` shows that rounds are possible in every network with intact links, if each
policy always has an answer.

## Why it works

A router remembers the best distance it has ever advertised, and uses a neighbour only if the
neighbour reports a better one. The neighbour has advertised that report, so its own best distance
is at least as good. Best distances therefore improve strictly along each hop, and no path can
return to its start.

## Assumptions

| Condition | Meaning | Needed for |
| --- | --- | --- |
| `lawful_types` | `Ord`, `Eq` and `Clone` behave as usual | all |
| `genuine` | distances come from the other end of the link | all |
| `fresh` | link names are not reused after a restart | all |
| `admitted` | packets from unknown links are refused | all |
| `round`, `joined` | messages arrive, routes don't expire, links have both ends | `withdrawal`, `recovery` |
| `steady` | the policy selects a route if it can, and never a more expensive one | `recovery` |
| `usable` | each link on the path has a cost and makes the route more expensive | `recovery` |
| `number_is_kept` | a destination restarts with a sequence number at least as high | `recovery` |
| `limits_suffice` | room for `n - 1` destinations and `n - 2` request forwards | `recovery` |

The proofs also rely on Verus, Z3, the Rust compiler and the specifications in `vstd`.

## Not covered

- Packets already on their way while routes change
- Recovery while messages are still being lost, or when requests overtake updates
- Whether the selected path is the cheapest
- `lawful_types` for tuple costs, because `vstd` does not specify `Clone` for tuples

## Your own policy

[own_policy.rs](examples/own_policy.rs) is a complete example. State what `extend` and `select` do
in `ensures`, prove `is_steady`, and use `a_steady_policy_chooses_steadily` to apply `recovery`.

## Check

With Verus 0.2026.12.20.7c69201:

```sh
cargo verus verify --workspace --examples
```
