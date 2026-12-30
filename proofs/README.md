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
round, every router advertises, then all updates arrive, then all requests. Late updates with a lower
sequence number may arrive too, as long as the neighbour still offers a route.

`a_new_router_is_a_start`, `a_call_is_an_action` and `a_call_is_a_turn` connect these results to the
real `Router`. `rounds_can_happen` shows that rounds are possible in every network with intact links,
if each policy has an answer for every table whose routes fit in a slice.

## Why it works

A router remembers the best distance it has ever advertised, and uses a neighbour only if the
neighbour reports a better one. The neighbour has advertised that report, so its own best distance
is at least as good. Best distances therefore improve strictly along each hop, and no path can
return to its start.

## Assumptions

| Condition | Meaning | Needed for |
| --- | --- | --- |
| `lawful_types` | `Ord`, `Eq` and `Clone` behave as usual, and values don't change | all |
| one type `C` | all routers order costs the same way | all |
| `Wiring` | a link name always leads to the same end | all |
| `genuine` | distances were advertised by the other end, over this link | all |
| `fresh` | link names are not reused after a restart | all |
| `admitted` | packets from unknown links are refused | all |
| `round` | all updates and requests arrive, and nothing expires, restarts or changes | `withdrawal`, `recovery` |
| `joined` | both ends have each link | `withdrawal`, `recovery` |
| `steady` | the policy selects a route if it can, and never switches to a more expensive one | `recovery` |
| `keeps_order` | over the same link, a cheaper report gives no more expensive route | `recovery` |
| `usable` | each link on the path has a cost, and a higher one, for every route that may arrive | `recovery` |
| `number_is_kept` | a destination restarts with a sequence number at least as high | `recovery` |
| `sequence + moments.len()` | sequence numbers don't run out | `recovery` |
| `limits_suffice` | room for `n - 1` destinations and `n - 2` request forwards | `recovery` |

`n` counts every router that ever started, also those that are gone.

The proofs also rely on Verus, Z3, the Rust compiler and the specifications in `vstd`.

## Not covered

- Packets already on their way while routes change
- Recovery while messages are still being lost or reports expire, or when requests overtake updates
- Recovery with late updates of the same sequence number, or ones that overtake a withdrawal
- Whether a policy returns an answer, or panics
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
