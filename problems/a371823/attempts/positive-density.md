# Positive density alone cannot force distinct two-deletion patterns

**Source and outcome.** The [A371823 conjecture](https://oeis.org/A371823)
was checked on 2027-01-01 UTC. Here is a counterexample to one proposed
inference from the [partial result](../README.md).

## Approach

Suppose a sequence of permutations of length $n$ has at least $c2^n$
distinct patterns for an absolute $c>0$. Does this force its
two-deletion pattern count to be maximal at all large lengths?

## Where it breaks

Take the greedy row $\pi_{n-1}$ and insert the new maximum $n$
immediately after the old maximum $n-1$, with no rotation. Call this
word $\sigma_n$. Every old pattern still occurs, so
$D(\sigma_n)/2^n\ge D_{n-1}/2^n$. By the positive-limit result this
is bounded away from zero.

Now delete any third entry together with either $n-1$ or $n$. The
survivors have the same relative order in both cases. The $n-2$ choices
of third entry give disjoint pairs of deletion sets. Consequently

$$
\binom n2-T_{\sigma_n}(n-2)\ge n-2.
$$

Thus even the order of the linear error term cannot be improved from
a positive density floor alone. This family is an alternative insertion
at each length, with no assertion that any such insertion is optimal.

## Reproduction and next step

The argument is direct. For a small instance start at 312 and use
3412. Removing the last entry and either 3 or 4 gives a decreasing
pair. The [checker](../check.py) verifies the disjoint-pair estimate
for all greedy examples of parent sizes 3 through 10 for both seeds.
Run `python3 -B problems/a371823/check.py` from the lab root.

An additional argument about the maximizing choice of insertion and
rotation, or a quantitative lower bound on the limit, is still needed.
OpenAI Codex constructed and checked this obstruction. No independent
human review is claimed.
