# XOR-then-MAC is robust: Theorem 1 of ePrint 2018/903 in EasyCrypt

This repository formalizes Theorem 1 of

> N. Bindel, J. Brendel, M. Fischlin, B. Goncalves, D. Stebila.
> *Hybrid Key Encapsulation Mechanisms and Authenticated Key Exchange.*
> PQCrypto 2019; full version IACR ePrint 2018/903 (`2018-903.pdf`),

together with the MAC instantiations the paper proposes for it.

The theorem states that the XOR-then-MAC combiner `XtM[K1, K2, M]`
(Figure 6) is IND-CCA (resp. IND-CPA) secure as soon as one of the two
input KEMs is, provided the two-key MAC `M` is one-time strongly unforgeable
with multiple verification queries (Figure 7):

```
Adv^{ind-atk}_{XtM}(A) <= 2 min{Adv_{K1}(B1), Adv_{K2}(B2)} + Adv^{OT-sEUF}_M(B3)
```

## Checking

```
easycrypt compile XtM.ec
easycrypt compile MACs.ec
```

Checked with EasyCrypt `r2026.09` (git `26b6596`), provers Alt-Ergo 2.6,
CVC5 1.0.8, Z3 4.12.6. No `admit`.

## Files

| File | Contents |
|---|---|
| `KEM.eca` | KEM syntax, the two-stage IND-CCA experiment of Figure 3 and the IND-CPA experiment of Figure 2, each with a fixed-bit variant, and the lemmas relating the advantage to the difference of the two fixed-bit games (`IND_CCA_split`, `IND_CPA_split`). |
| `TwoKeyMAC.eca` | Two-key MACs and the `OT-sEUF` experiment of Figure 7, where the adversary chooses one of the two keys (`OT_sEUF`, corrected as explained below; `OT_sEUF_Fig7` is the literal game). |
| `XtM.ec` | The combiner of Figure 6 and the proof of Theorem 1: `Case1` (K1 secure), `Case2` (K2 secure), `Theorem1` (the `min` statement), `B3_queries` (the query-count claim), and the ind-cpa case (`CPA1`, `CPA2`, `Theorem1_cpa`). |
| `MACs.ec` | The MAC instantiations: the concatenation combiner (`Concat`), aggregation in a group (`Agg`, with the XOR instance `XorAgg`), and Carter-Wegman `a m + b` over a finite field with the key-sum combiner (`CW`). |

## The proof of Theorem 1 (`XtM.ec`)

The game sequence of `Case1` follows the paper:

* **Game 0 -> Game 1** (`G0_B1`, `G1_B1`): the K1 key of the challenge is
  replaced by a random `(r_kem, r_mac)`, also in the decapsulation of
  ciphertexts starting with `c1*`. `B1` simulates Game 0 when its challenge
  key is real and Game 1 when it is random, and outputs whether `A` guessed
  the bit `B1` drew for it; the factor 2 comes from `IND_CCA_split`.
* **Game 1 -> Game 2** (`G1_G2`): `r_kem` is replaced by `r_kem ⊕ k*_kem,2`
  (a bijection on the uniform key space).
* **Game 2 -> Game 3** (`G2_G3`): the oracle rejects every `(c1*, _, _)`;
  the games are identical until a fresh valid tag is submitted (`bad`).
* **Game 3 -> Game 4** (`G3_G4_equiv`): the challenge key is uniform in both
  branches, so the bit can be drawn after `A` is done. Game 4 is where the
  bit is visibly hidden (`G4_half`) and where `bad` is a MAC forgery of `B3`
  (`G4_B3`).

`Case2` is the mirror image, and `Theorem1` combines the two.

## A problem with the MAC notion of Figure 7, and the fix

Figure 7 lets the forger choose its key half `k'_b` afresh in the forgery
`(m', t', k'_b)`, and only requires `(m', t') <> (m*, t*)`. Read literally
this is unachievable: for any MAC whose tags depend on the adversarial half,
re-tagging the challenge message under a different adversarial half gives a
valid `(m*, t') <> (m*, t*)`. All three instantiations proposed in the paper
fall to this; for the key-sum MAC it is the transformation
`t + (a2' - a2) m + (b2' - b2)` the paper itself describes
(`CW.CWsum_Fig7_attack` in `MACs.ec` wins with probability 1).

The reduction `B3` of Theorem 1 never needs such forgeries: the key half it
supplies is a function of the ciphertext it is asked about. `TwoKeyMAC.OT_sEUF`
therefore additionally requires `m' = m* => k' = k*`. Under this notion the
three instantiations are secure (`MACs.ec`), Theorem 1 goes through, and the
ind-cca bound needs *both* KEMs correct on the challenge: K1 because the
paper's Game 1 uses `Decaps_1(sk1, c1*) = k1*`, and K2 because a forgery on
`(c1*, c2*)` is made under `Decaps_2(sk2, c2*)`. The latter is necessary:
with a broken and incorrect K2 and the concatenation MAC, re-tagging
`(c1*, c2*)` under the decapsulated key half makes the decapsulation oracle
return `r_kem ⊕ Decaps_2(sk2, c2*).kem`, which breaks the scheme. The
ind-cpa case needs no correctness.

## The MAC instantiations (`MACs.ec`)

`OneKeyMAC` is an ordinary deterministic one-time MAC with verification by
recomputation, in a game whose verification oracle answers at most `q`
queries. The two-key statements are therefore about adversaries making at
most `q` verification queries (`Pr[... : res /\ qV <= q]`).

* `Concat.Concat_secure`: a two-key forgery against
  `(MAC_{k1}(m), MAC_{k2}(m))` is a one-key forgery in the honest position.
* `Agg.Agg_secure`: the same for `MAC_{k1}(m) + MAC_{k2}(m)` in any abelian
  group of tags; the adversarial share of a tag is subtracted away before
  the one-key oracle. `XorAgg` instantiates the group with bit strings and
  XOR (the aggregation of [KL08]).
* `CW.CW_onekey_bound`: the one-key MAC `a m + b` over a finite field `F`
  has advantage at most `(q + 1) / |F|` (the paper's "q ε"): given
  `t0 = a m0 + b`, a tag for `m <> m0` is valid iff `a = (t - t0)/(m - m0)`,
  so each verification query and the forgery are one guess at a uniform `a`
  (`G1`, `G2`, `G3`).
* `CW.CWsum_bound`: the key-sum combiner `(a1 + a2) m + (b1 + b2)` is `Agg`
  over the additive group of `F`, hence a two-key MAC with advantage at most
  `(q + 1) / |F|`.

## Other modelling choices

* EasyCrypt only models classical adversaries, so the paper's two-stage
  `XyZ` notions collapse to the `CcC` case. The two-stage *structure* is
  kept, so the reductions are visibly of the same type as the adversary.
* Advantages are `|Pr[Expt => 1] - 1/2|` with a sampled bit, as in the paper.
* Algorithms are operators: distributions for `KeyGen`, `Encaps`, `MAC`,
  functions for `Decaps` and `MVf`. Session keys are pairs `k_kem || k_mac`;
  the `k_kem` half is uniform over an XOR group.
* The MAC adversary differs between the two cases of the `min`, so the
  combined `Theorem1` carries the `max` of the two MAC advantages.
* All adversaries are assumed terminating (`islossless`).
