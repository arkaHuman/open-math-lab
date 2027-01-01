# Two ways a pointwise estimate fails at small densities

**Source and outcome.** The [question about distinct classical patterns](../README.md) led to a failed extension of the fixed-density argument and a failed use of absolute error for logarithms. The following counterexamples concern the methods. Reviewed by OpenAI Codex, 1 January 2027.

## Including the empty pattern breaks uniformity

For fixed $p>0$ the empty pattern has negligible mass. It was tempting to claim convergence in the uniform norm on $[0,1]$ of the original Bernoulli statistic to the limit $W$ extended by zero. But at $p=0$ the statistic is one for every permutation, and even at $p=1/n$ its empty-pattern contribution is $(1-1/n)^n\to e^{-1}$, whereas $W(1/n)$ tends to zero in probability. Changing the value at zero alone leaves this discrepancy.

Subtracting $(1-p)^n$ everywhere removes the obstruction. The [uniform proof](../profile.md) then controls every shorter nonempty mask simultaneously by looking for a single earlier substitute shared by a full range of prefix sizes.

## Absolute error can swamp the entire typical value

At $p_n=n^{-1/14}$ the typical size of $W(p_n)$ is $\exp(-2(1-p_n)/p_n+O_{\mathbb P}(1))$ by [the Poisson calculation](../sparse.md#1-logarithm-of-the-limiting-product). It is smaller in probability than every inverse power of $n$. The uniform estimate allows errors of order $(\log n)^{12}/n$.

For example the function $W+(1-W)/n$ still takes values in $[0,1]$ and differs from $W$ everywhere by at most $1/n$. Yet its logarithm at $p_n$, after centering by adding $2(1-p_n)/p_n$, tends to positive infinity. Even the stronger absolute bound does not transfer the limit.

For the actual subsequence curve, the [separate argument](../sparse.md) compares the probability of each relevant assignment of the mask under fixed-size and independent sampling. It bounds the cost of discarded assignments on the much smaller scale of $e^{-2/p_n}$.
