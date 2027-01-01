# Restricting the Ramsey search to cyclic differences

The first search assumed that all red edges on 29 vertices depend only on the difference of their endpoints modulo 29. An undirected graph of this form has 14 binary decisions. For the pair of targets K(2,6) and K(2,11), every red codegree must be at most 5 and every blue codegree at most 10.

The [cyclic search](../cyclic.py) checks all 16,384 possibilities. Among masks meeting the red cap, the smallest maximum blue codegree was 12. The top-level checker repeats this. This excludes a construction with that symmetry. Treating it as an upper bound for arbitrary graphs would be wrong. A different construction using the **sum** of endpoints modulo 29 meets both caps. [The checker](../check.py) tests all 406 unordered pairs directly.

[Problem notes](../README.md) · [All attempts](../../../ATTEMPTS.md)
