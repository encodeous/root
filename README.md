# root

Loop-free, I/O-free distance-vector routing, based on
[Babel](https://datatracker.ietf.org/doc/html/rfc8966) and verified with
[Verus](https://github.com/verus-lang/verus).

A `Router` is one node of a network. For each destination it lists the next hops that it knows to
be free of routing loops. You supply the rest:

| Root | You |
| --- | --- |
| learned routes, sequence numbers, expiry | node, link and cost types |
| which next hops are safe | the cost function |
| which routes need a newer sequence number | which route to advertise, with any hysteresis |
| checks on your policy's answers | single path or multipath |
| | encoding, authentication, transport, timing |

It is `no_std` with `alloc`, has no `unsafe` code and reads no clock.

## Policy

```rust
use root::{Policy, Route};
use std::collections::BTreeMap;

struct Cheapest {
    costs: BTreeMap<u32, u32>,
}

impl Policy for Cheapest {
    type Node = String;
    type Link = u32;
    type Cost = u32;

    /// The cost at the destination itself.
    fn zero(&self) -> u32 {
        0
    }

    /// The cost of a neighbour's route once this link is added.
    fn extend(&self, link: &u32, cost: &u32) -> Option<u32> {
        cost.checked_add(*self.costs.get(link)?)
    }

    /// The route to advertise. `current` is the one from before, so that you can stay with it.
    fn select(
        &mut self,
        _destination: &String,
        _current: Option<usize>,
        routes: &[Route<u32, u32>],
    ) -> Option<usize> {
        (0..routes.len()).min_by_key(|&i| routes[i].cost)
    }
}
```

A policy can choose poor routes, but it can't cause a loop as long as it keeps to the first rule
below.

## Use

| Call | When |
| --- | --- |
| `add_link`, `remove_link` | a link comes or goes |
| `policy_mut`, then `reevaluate` | a link's cost changes |
| `receive_update`, `receive_request` | a message arrives |
| `advertise` | regularly, and after changes |
| `expire` | at `next_expiry` |
| `next_hops` | a packet needs forwarding |

Send what `advertise` and `receive_request` return.

```sh
cargo run --example simple      # cheapest path, a lost link, a silent node
cargo run --example multipath   # hysteresis and several next hops
```

## Requirements

To rule out loops:

- Order costs the same way at all routers. Stored nodes, links and costs never change their value.
- Let a `Link` value stand for one connection to one neighbour. Use a new one at both ends, such as
  one with a session ID, when it leads elsewhere or either end restarts.
- After a restart, send nothing that was made before it.
- Accept only authentic updates, on the link they were sent over. They may be lost, repeated, late
  or out of order.
- Look up `next_hops` for each packet, and refuse packets from unknown links.
- Keep each packet in one routing table.

Packets already on their way can revisit a node while routes change, so give them a hop limit.

To recover from changes, with `n` counting every node name that appears while a router lives:

- Remove a link at both ends if it doesn't work both ways.
- Advertise often enough that routes don't expire, and soon after a change, with a minimum pause.
- Get updates and requests across. Repeating them is harmless.
- Restart with a `sequence` at least as high as the last one, and start far below `u64::MAX`.
- Allow at least `n - 1` `destinations` and `n - 2` `request_forwards`.
- Select a route whenever there is one, and never switch to a more expensive one.
- Over the same link, a cheaper report must not give a more expensive route.
- Have a cost for every route that a neighbour may choose, not only for the cheapest.

## Proofs

The code is verified against a [model of one router](src/model.rs). The crate
[root-proofs](proofs) proves loop freedom and recovery for whole networks, and lets you prove
results about your own policy.

Both crates depend on one exact version of `vstd`, so they can't be combined with a crate that needs
another one.

## License

MIT
