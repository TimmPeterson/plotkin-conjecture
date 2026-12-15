# Plotkin's conjecture

This repository contains a Lean 4 proof of Plotkin's conjecture for every group $G$.

$$
D_\omega(G) = \gamma_\omega(G)
$$

```lean
theorem dimensionOmega_eq_lowerCentralOmega (G : Type*) [Group G] :
    dimensionOmega G = lowerCentralOmega G
```

[See the proof in `Plotkin/Theorem.lean` (line 9)](https://github.com/TimmPeterson/plotkin-s-conjecture/blob/main/Plotkin/Theorem.lean#L9)
