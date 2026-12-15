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

## Explicit bound for dimension subgroups

Let $G$ be any group and let $I_G$ be the augmentation ideal of $\mathbb Z[G]$.
Write $D_n(G)=G\cap(1+I_G^n)$. For every integer $c\ge 2$, define

$$
m(c)=1+\max\left(\{c\}\cup
\left\{(c-1)(p^s+p^{s-1})\mid p\text{ prime},\ s\ge 1,\ p^s<c\right\}\right).
$$

Then

$$
D_{m(c)}(G)\subseteq\gamma_{c+1}(G).
$$

In Lean, `plotkinBound c` is $m(c)$ and `lowerCentralSeries G c` is $\gamma_{c+1}(G)$.

```lean
theorem dimensionSubgroup_le_lowerCentralSeries_explicit (G : Type*) [Group G]
    (c : ℕ) (hc : 2 ≤ c) :
    dimensionSubgroup ℤ G (plotkinBound c) ≤ lowerCentralSeries G c
```

[See the proof in `Plotkin/Theorem.lean` (line 24)](https://github.com/TimmPeterson/plotkin-s-conjecture/blob/main/Plotkin/Theorem.lean#L24)

The strict inequality $p^s<c$ gives $m(2)=3$, $m(4)=13$, $m(8)=57$ and $m(16)=211$.

## Quadratic bound

For every integer $c\ge 3$,

$$
m(c)\le 1+\left\lfloor\frac{3(c-1)^2}{2}\right\rfloor.
$$

```lean
theorem plotkinBound_le_quadratic (c : ℕ) (hc : 3 ≤ c) :
    plotkinBound c ≤ 1 + 3 * (c - 1) ^ 2 / 2
```

[See the proof in `Plotkin/Theorem.lean` (line 36)](https://github.com/TimmPeterson/plotkin-s-conjecture/blob/main/Plotkin/Theorem.lean#L36)

Consequently, for every group $G$ and every integer $c\ge 3$,

$$
D_{1+\left\lfloor 3(c-1)^2/2\right\rfloor}(G)\subseteq\gamma_{c+1}(G).
$$

```lean
theorem dimensionSubgroup_le_lowerCentralSeries_quadratic (G : Type*) [Group G]
    (c : ℕ) (hc : 3 ≤ c) :
    dimensionSubgroup ℤ G (1 + 3 * (c - 1) ^ 2 / 2) ≤ lowerCentralSeries G c
```

[See the proof in `Plotkin/Theorem.lean` (line 47)](https://github.com/TimmPeterson/plotkin-s-conjecture/blob/main/Plotkin/Theorem.lean#L47)

The index $m(c)$ [attains the quadratic bound](https://github.com/TimmPeterson/plotkin-s-conjecture/blob/main/Plotkin/Theorem.lean#L55) when $c=2^a+1$ with $a\ge 1$.
For $c=1$ the [initial case](https://github.com/TimmPeterson/plotkin-s-conjecture/blob/main/Plotkin/Theorem.lean#L68) is $D_2(G)=\gamma_2(G)$.
