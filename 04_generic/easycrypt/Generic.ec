(* ------------------------------------------------------------------------
   Generic IND-CCA proof for XOR-then-MAC style KEM combiners

   The combiners of paper/main.tex (XtM of Listing 3, its two MAC variants
   with aggregated tags of Appendix A, and the nested variant XtNM of
   Section 5) all encapsulate as

     (k1^s || k1^m, c1) <- KEM1.Encaps(pk1)
     (k2^s || k2^m, c2) <- KEM2.Encaps(pk2)
     return (k1^s + k2^s, (c1, c2, mktag k1^m k2^m c1 c2))

   and decapsulate canonically: recompute the tag component `mktag' from
   the two decapsulated keys and compare.  They differ only in `mktag'.

   The game sequence G0 .. G7 of Lemma 1 is the same for all of them; only
   the reduction to the MAC (G2 -> G3) looks inside `mktag'.  The theory
   `Proof' below therefore proves Lemma 1 once, for an abstract `mktag'
   together with a small interface describing how the reduction B4
   simulates the tag check with one Verify query (ops `mstar', `build',
   `qmsg', `qtag', `side' and the three axioms about them).  The flag
   `fix2' says whether G1 also replaces the decapsulation of c2* by k2*;
   when the construction does not need that, the correctness error of
   KEM2 disappears from the bound (this is what the nested variant buys).

   The theory `Full' combines two instances of `Proof' (one per KEM whose
   security is relied upon) into the hybrid theorem, deriving Lemma 2 from
   Lemma 1 of the mirror image, as the paper does "by symmetry".

   Modelling choices (all of them stated in the paper):
   * KEM key spaces are {0,1}^s x {0,1}^m: a key is a pair (k^s, k^m)
     of a secret part (type `key', an XOR group) and a MAC key.
   * The MAC is canonical: `mac' is a deterministic function and
     verification recomputes the tag.  Its key is uniform in {0,1}^m,
     which is also the MAC-key part of a uniform KEM key.
   * Decapsulation is deterministic, so it is an operator rather than a
     procedure; key generation and encapsulation are procedures.
   * Ciphertexts are tuples, which makes parsing unambiguous, and MAC
     messages such as c1 || c2 are injective encodings into `msg'.

   G1 is the one of the revised Listing 4: it uses k*_i itself as the
   decapsulation of c*_i (for i = 1, and for i = 2 when `fix2' holds).
   ------------------------------------------------------------------------ *)
require import AllCore Distr DProd Real StdOrder.
(*---*) import RealOrder.

abstract theory XtMGen.

(* ------------------------------------------------------------------------ *)
(* Key material shared by the two KEMs and the MAC                           *)

(* the secret part k^s of a KEM key: a bitstring, i.e. an XOR group         *)
type key.
op (+^) : key -> key -> key.
op zero : key.
axiom xorC : commutative (+^).
axiom xorA : associative (+^).
axiom xorK (x : key) : x +^ x = zero.
axiom xor0 (x : key) : x +^ zero = x.

lemma xorKK (x y : key) : x +^ y +^ y = x.
proof. by rewrite -xorA xorK xor0. qed.

(* the uniform distribution on k^s                                           *)
op dkey : key distr.
axiom dkey_ll : is_lossless dkey.
axiom dkey_uni : is_uniform dkey.
axiom dkey_fu : is_full dkey.

lemma dkey_funi : is_funiform dkey.
proof. exact (is_full_funiform _ dkey_fu dkey_uni). qed.

(* the MAC key part k^m of a KEM key, and the uniform distribution on it     *)
type mkey.
op dmkey : mkey distr.
axiom dmkey_ll : is_lossless dmkey.
axiom dmkey_uni : is_uniform dmkey.
axiom dmkey_fu : is_full dmkey.

(* sampling a pair from the product distribution, or its components one
   after the other, is the same thing *)
clone DProd.ProdSampling as PS with type t1 <- key, type t2 <- mkey.

(* ------------------------------------------------------------------------ *)
(* Canonical MAC and its OT-SUF-CMA-M security experiment (Listing 2)        *)

type msg, tag.
op mac : mkey -> msg -> tag.
(* MAC.Verify(k, m, t) := (MAC.Auth(k, m) = t) *)

module type VerOracle = {
  proc verify(m : msg, t : tag) : bool
}.

(* A_0 has no oracle access; A_1 may call Verify any number of times.      *)
module type MAC_Adversary (O : VerOracle) = {
  proc choose() : msg { }
  proc forge(t : tag) : unit { O.verify }
}.

(* the Verify oracle, with the challenger's state *)
module OVer = {
  var k    : mkey
  var ms   : msg
  var ts   : tag
  var flag : bool

  proc verify(m : msg, t : tag) : bool = {
    var v;
    v <- (mac k m = t);
    if (v /\ (m, t) <> (ms, ts)) flag <- true;
    return v;
  }
}.

module OTSUFCMAM (A : MAC_Adversary) = {
  proc main() : bool = {
    OVer.k    <$ dmkey;
    OVer.flag <- false;
    OVer.ms   <@ A(OVer).choose();
    OVer.ts   <- mac OVer.k OVer.ms;
    A(OVer).forge(OVer.ts);
    return OVer.flag;
  }
}.

(* ------------------------------------------------------------------------ *)
(* KEMs: correctness and IND-CCA (Listing 1)                                 *)

abstract theory KEM.
type pk_t, sk_t, key_t, ctxt_t.

(* uniform distribution on the key space, used by IND-CCA                   *)
op dk : key_t distr.

(* deterministic decapsulation; None is the failure symbol bottom           *)
op decaps : sk_t -> ctxt_t -> key_t option.

module type Scheme = {
  proc keygen() : pk_t * sk_t
  proc encaps(pk : pk_t) : key_t * ctxt_t
}.

(* Pr[main() = true] is the correctness error delta of the KEM              *)
module CorrectnessError (S : Scheme) = {
  proc main() : bool = {
    var pk, sk, k, c;
    (pk, sk) <@ S.keygen();
    (k, c)   <@ S.encaps(pk);
    return decaps sk c <> Some k;
  }
}.

module type CCA_Oracle = {
  proc dec(c : ctxt_t) : key_t option
}.

module type Adversary (O : CCA_Oracle) = {
  proc guess(pk : pk_t, c : ctxt_t, k : key_t) : bool { O.dec }
}.

(* the decapsulation oracle Decaps^bot, with the challenger's state *)
module OCCA = {
  var sk : sk_t
  var cs : ctxt_t

  proc dec(c : ctxt_t) : key_t option = {
    return if c = cs then None else decaps sk c;
  }
}.

(* INDCCA_b: main(false) is the real experiment, main(true) the random one  *)
module INDCCA (S : Scheme) (A : Adversary) = {
  proc main(b : bool) : bool = {
    var pk, k0, k1, b';
    (pk, OCCA.sk) <@ S.keygen();
    (k0, OCCA.cs) <@ S.encaps(pk);
    k1            <$ dk;
    b'            <@ A(OCCA).guess(pk, OCCA.cs, if b then k1 else k0);
    return b';
  }
}.
end KEM.

(* ------------------------------------------------------------------------ *)
(* The combiner and the proof of Lemma 1 (security relying on KEM1)          *)

abstract theory Proof.

type pkey1, skey1, ctxt1.
type pkey2, skey2, ctxt2.

op decaps1 : skey1 -> ctxt1 -> (key * mkey) option.
op decaps2 : skey2 -> ctxt2 -> (key * mkey) option.

(* the tag component of a ciphertext, computed from the two MAC keys *)
type tg.
op mktag : mkey -> mkey -> ctxt1 -> ctxt2 -> tg.

(* does G1 replace the decapsulation of c2* by k2* as well? *)
op fix2 : bool.

(* How the OT-SUF-CMA-M adversary B4, which does not know k1^m, handles the
   tag component:
   - the message it submits to its challenger is `mstar k2^m c1* c2*', and
     the tag component of c* is `build' applied to the challenge tag;
   - the check `mktag k1^m k2^m c1 c2 = t' is equivalent to one Verify
     query on (qmsg, qtag) under k1^m, plus the condition `side' that B4
     checks itself (all three computable from k2^m);
   - a query that passes the check and is not c* is a forgery: it yields a
     (message, tag) pair different from the challenge pair. *)
op mstar : mkey -> ctxt1 -> ctxt2 -> msg.
op build : mkey -> ctxt1 -> ctxt2 -> tag -> tg.
op qmsg  : mkey -> ctxt1 -> ctxt2 -> tg -> msg.
op qtag  : mkey -> ctxt1 -> ctxt2 -> tg -> tag.
op side  : mkey -> ctxt1 -> ctxt2 -> tg -> bool.

axiom mktag_build (km1 km2 : mkey) (c1 : ctxt1) (c2 : ctxt2) :
  mktag km1 km2 c1 c2 = build km2 c1 c2 (mac km1 (mstar km2 c1 c2)).

axiom check_split (km1 km2 : mkey) (c1 : ctxt1) (c2 : ctxt2) (t : tg) :
  (mktag km1 km2 c1 c2 = t)
  <=> (mac km1 (qmsg km2 c1 c2 t) = qtag km2 c1 c2 t /\ side km2 c1 c2 t).

(* the MAC key km2' used for a query is k2^m* itself when c2 = c2* and the
   construction relies on that (fix2); otherwise it is arbitrary *)
axiom query_fresh (km1 km2s km2' : mkey) (c1 : ctxt1) (c2 c2s : ctxt2) (t : tg) :
  (fix2 => c2 = c2s => km2' = km2s) =>
  qmsg km2' c1 c2 t = mstar km2s c1 c2s =>
  qtag km2' c1 c2 t = mac km1 (mstar km2s c1 c2s) =>
  side km2' c1 c2 t =>
  c2 = c2s /\ t = mktag km1 km2s c1 c2s.

clone KEM as KEM1 with
  type pk_t   <- pkey1,
  type sk_t   <- skey1,
  type key_t  <- key * mkey,
  type ctxt_t <- ctxt1,
  op   dk     <- dkey `*` dmkey,
  op   decaps <- decaps1.

clone KEM as KEM2 with
  type pk_t   <- pkey2,
  type sk_t   <- skey2,
  type key_t  <- key * mkey,
  type ctxt_t <- ctxt2,
  op   dk     <- dkey `*` dmkey,
  op   decaps <- decaps2.

type xpkey = pkey1 * pkey2.
type xskey = skey1 * skey2.
type xctxt = ctxt1 * ctxt2 * tg.

(* the canonical tag check on two decapsulated keys *)
op accept (k1 k2 : (key * mkey) option) (c1 : ctxt1) (c2 : ctxt2) (t : tg) : bool =
  k1 <> None /\ k2 <> None /\ mktag (oget k1).`2 (oget k2).`2 c1 c2 = t.

(* Decaps of the combiner *)
op xtm_decaps (sk : xskey) (c : xctxt) : key option =
  let (c1, c2, t) = c in
  let k1 = decaps1 sk.`1 c1 in
  let k2 = decaps2 sk.`2 c2 in
  if accept k1 k2 c1 c2 t then Some ((oget k1).`1 +^ (oget k2).`1) else None.

clone KEM as XtMK with
  type pk_t   <- xpkey,
  type sk_t   <- xskey,
  type key_t  <- key,
  type ctxt_t <- xctxt,
  op   dk     <- dkey,
  op   decaps <- xtm_decaps.

(* KeyGen and Encaps of the combiner *)
module XtM (K1 : KEM1.Scheme) (K2 : KEM2.Scheme) : XtMK.Scheme = {
  proc keygen() : xpkey * xskey = {
    var pk1, sk1, pk2, sk2;
    (pk1, sk1) <@ K1.keygen();
    (pk2, sk2) <@ K2.keygen();
    return ((pk1, pk2), (sk1, sk2));
  }

  proc encaps(pk : xpkey) : key * xctxt = {
    var k1, c1, k2, c2;
    (k1, c1) <@ K1.encaps(pk.`1);
    (k2, c2) <@ K2.encaps(pk.`2);
    return (k1.`1 +^ k2.`1, (c1, c2, mktag k1.`2 k2.`2 c1 c2));
  }
}.

(* ------------------------------------------------------------------------ *)
(* Games G1, G2, G3 of Listing 4 (with k* = k1^s + k2^s).  The games G4..G6
   with k* uniform are the same games run against RandK(A), see below.      *)

(* the challenger's state *)
module V = {
  var pk1 : pkey1
  var sk1 : skey1
  var pk2 : pkey2
  var sk2 : skey2
  var k1s : key * mkey
  var k2s : key * mkey
  var c1s : ctxt1
  var c2s : ctxt2
  var cs  : xctxt
  (* set when a query with c1 = c1*, c <> c* passes the tag check:
     the "distinguishing query" between G2 and G3 *)
  var forged : bool
}.

(* the decapsulation of c2 in G1 .. G6 *)
op k2of (sk2 : skey2) (c2s : ctxt2) (k2s : key * mkey) (c2 : ctxt2) : (key * mkey) option =
  if fix2 /\ c2 = c2s then Some k2s else decaps2 sk2 c2.

(* Decapsulation oracle of G1 and G2: the challenge component c1* (and c*_2
   if fix2) decapsulates to the encapsulated key k*_1 (k*_2): the change of G1 *)
module O2 = {
  proc dec(c : xctxt) : key option = {
    var c1, c2, t, k1, k2, r;
    r <- None;
    if (c <> V.cs) {
      (c1, c2, t) <- c;
      k1 <- if c1 = V.c1s then Some V.k1s else decaps1 V.sk1 c1;
      k2 <- k2of V.sk2 V.c2s V.k2s c2;
      if (accept k1 k2 c1 c2 t) {
        if (c1 = V.c1s) V.forged <- true;
        r <- Some ((oget k1).`1 +^ (oget k2).`1);
      }
    }
    return r;
  }
}.

(* Decapsulation oracle of G3: additionally rejects whenever c1 = c1*.     *)
module O3 = {
  proc dec(c : xctxt) : key option = {
    var c1, c2, t, k1, k2, r;
    r <- None;
    if (c <> V.cs) {
      (c1, c2, t) <- c;
      k1 <- if c1 = V.c1s then Some V.k1s else decaps1 V.sk1 c1;
      k2 <- k2of V.sk2 V.c2s V.k2s c2;
      if (accept k1 k2 c1 c2 t) {
        if (c1 = V.c1s) V.forged <- true;
        else r <- Some ((oget k1).`1 +^ (oget k2).`1);
      }
    }
    return r;
  }
}.

module G1 (K1 : KEM1.Scheme) (K2 : KEM2.Scheme) (A : XtMK.Adversary) = {
  proc main() : bool = {
    var b';
    (V.pk1, V.sk1) <@ K1.keygen();
    (V.pk2, V.sk2) <@ K2.keygen();
    (V.k1s, V.c1s) <@ K1.encaps(V.pk1);
    (V.k2s, V.c2s) <@ K2.encaps(V.pk2);
    V.cs <- (V.c1s, V.c2s, mktag V.k1s.`2 V.k2s.`2 V.c1s V.c2s);
    V.forged <- false;
    b' <@ A(O2).guess((V.pk1, V.pk2), V.cs, V.k1s.`1 +^ V.k2s.`1);
    return b';
  }
}.

(* G2: the key encapsulated by KEM1 is replaced by a uniform one *)
module G2 (K1 : KEM1.Scheme) (K2 : KEM2.Scheme) (A : XtMK.Adversary) = {
  proc main() : bool = {
    var ks1, km1, b';
    (V.pk1, V.sk1) <@ K1.keygen();
    (V.pk2, V.sk2) <@ K2.keygen();
    (V.k1s, V.c1s) <@ K1.encaps(V.pk1);
    km1 <$ dmkey;
    ks1 <$ dkey;
    V.k1s <- (ks1, km1);
    (V.k2s, V.c2s) <@ K2.encaps(V.pk2);
    V.cs <- (V.c1s, V.c2s, mktag km1 V.k2s.`2 V.c1s V.c2s);
    V.forged <- false;
    b' <@ A(O2).guess((V.pk1, V.pk2), V.cs, V.k1s.`1 +^ V.k2s.`1);
    return b';
  }
}.

(* G3: as G2, but the oracle rejects every query with c1 = c1* *)
module G3 (K1 : KEM1.Scheme) (K2 : KEM2.Scheme) (A : XtMK.Adversary) = {
  proc main() : bool = {
    var ks1, km1, b';
    (V.pk1, V.sk1) <@ K1.keygen();
    (V.pk2, V.sk2) <@ K2.keygen();
    (V.k1s, V.c1s) <@ K1.encaps(V.pk1);
    km1 <$ dmkey;
    ks1 <$ dkey;
    V.k1s <- (ks1, km1);
    (V.k2s, V.c2s) <@ K2.encaps(V.pk2);
    V.cs <- (V.c1s, V.c2s, mktag km1 V.k2s.`2 V.c1s V.c2s);
    V.forged <- false;
    b' <@ A(O3).guess((V.pk1, V.pk2), V.cs, V.k1s.`1 +^ V.k2s.`1);
    return b';
  }
}.

(* RandK(A) ignores the key it is given and runs A on a uniform key:
   a game with k* uniform (G4..G7) is the game with k* real against RandK(A) *)
module RandK (A : XtMK.Adversary) (O : XtMK.CCA_Oracle) = {
  proc guess(pk : xpkey, c : xctxt, k : key) : bool = {
    var r, b;
    r <$ dkey;
    b <@ A(O).guess(pk, c, r);
    return b;
  }
}.

lemma RandK_ll (A <: XtMK.Adversary) :
  (forall (O <: XtMK.CCA_Oracle{-A}), islossless O.dec => islossless A(O).guess) =>
  forall (O <: XtMK.CCA_Oracle{-A}), islossless O.dec => islossless RandK(A, O).guess.
proof.
move=> A_ll O O_ll; proc.
call (A_ll O O_ll); rnd; skip; smt(dkey_ll).
qed.

(* ------------------------------------------------------------------------ *)
(* Reductions                                                                *)

(* B1: IND-CCA adversary against KEM1 (G1 vs G2) *)
module B1 (K2 : KEM2.Scheme) (A : XtMK.Adversary) (O : KEM1.CCA_Oracle) = {
  module OB = {
    proc dec(c : xctxt) : key option = {
      var c1, c2, t, k1, k2, r;
      r <- None;
      if (c <> V.cs) {
        (c1, c2, t) <- c;
        if (c1 = V.c1s) k1 <- Some V.k1s;
        else            k1 <@ O.dec(c1);
        k2 <- k2of V.sk2 V.c2s V.k2s c2;
        if (accept k1 k2 c1 c2 t) {
          r <- Some ((oget k1).`1 +^ (oget k2).`1);
        }
      }
      return r;
    }
  }

  proc guess(pk : pkey1, c : ctxt1, k : key * mkey) : bool = {
    var b';
    V.pk1 <- pk;
    V.c1s <- c;
    V.k1s <- k;
    (V.pk2, V.sk2) <@ K2.keygen();
    (V.k2s, V.c2s) <@ K2.encaps(V.pk2);
    V.cs <- (V.c1s, V.c2s, mktag V.k1s.`2 V.k2s.`2 V.c1s V.c2s);
    b' <@ A(OB).guess((V.pk1, V.pk2), V.cs, V.k1s.`1 +^ V.k2s.`1);
    return b';
  }
}.

(* B4: OT-SUF-CMA-M adversary against the MAC (G2 vs G3).  It runs G2 with
   the challenge tag in place of the MAC under k1^m*, and one Verify query
   in place of the tag check whenever c1 = c1*. *)
module B4 (K1 : KEM1.Scheme) (K2 : KEM2.Scheme) (A : XtMK.Adversary) (O : VerOracle) = {
  module OB = {
    proc dec(c : xctxt) : key option = {
      var c1, c2, t, k1, k2, km2, v, r;
      r <- None;
      if (c <> V.cs) {
        (c1, c2, t) <- c;
        k2 <- k2of V.sk2 V.c2s V.k2s c2;
        if (c1 = V.c1s) {
          if (k2 <> None) {
            km2 <- (oget k2).`2;
            v <@ O.verify(qmsg km2 c1 c2 t, qtag km2 c1 c2 t);
            if (v /\ side km2 c1 c2 t) {
              r <- Some (V.k1s.`1 +^ (oget k2).`1);
            }
          }
        } else {
          k1 <- decaps1 V.sk1 c1;
          if (accept k1 k2 c1 c2 t) {
            r <- Some ((oget k1).`1 +^ (oget k2).`1);
          }
        }
      }
      return r;
    }
  }

  proc choose() : msg = {
    var ks1;
    (V.pk1, V.sk1) <@ K1.keygen();
    (V.pk2, V.sk2) <@ K2.keygen();
    (V.k1s, V.c1s) <@ K1.encaps(V.pk1);
    ks1 <$ dkey;
    V.k1s <- (ks1, witness);   (* the MAC part is the challenger's key *)
    (V.k2s, V.c2s) <@ K2.encaps(V.pk2);
    return mstar V.k2s.`2 V.c1s V.c2s;
  }

  proc forge(t : tag) : unit = {
    V.cs <- (V.c1s, V.c2s, build V.k2s.`2 V.c1s V.c2s t);
    A(OB).guess((V.pk1, V.pk2), V.cs, V.k1s.`1 +^ V.k2s.`1);
  }
}.

(* ------------------------------------------------------------------------ *)
(* The game hops of Lemma 1                                                  *)

section HOPS.

declare module K1 <: KEM1.Scheme{-V, -KEM1.OCCA, -XtMK.OCCA, -OVer}.
declare module K2 <: KEM2.Scheme{-V, -KEM1.OCCA, -XtMK.OCCA, -OVer, -K1}.
declare module A  <: XtMK.Adversary{-V, -KEM1.OCCA, -XtMK.OCCA, -OVer, -K1, -K2}.

declare axiom K1_keygen_ll : islossless K1.keygen.
declare axiom K1_encaps_ll : islossless K1.encaps.
declare axiom K2_keygen_ll : islossless K2.keygen.
declare axiom K2_encaps_ll : islossless K2.encaps.
declare axiom A_ll : forall (O <: XtMK.CCA_Oracle{-A}),
  islossless O.dec => islossless A(O).guess.

(* G0 -> G1: the games differ only if a challenge encapsulation whose
   decapsulation G1 replaces fails to decapsulate correctly *)
op nobad (sk1 : skey1) (c1 : ctxt1) (k1 : key * mkey)
         (sk2 : skey2) (c2 : ctxt2) (k2 : key * mkey) : bool =
  decaps1 sk1 c1 = Some k1 /\ (fix2 => decaps2 sk2 c2 = Some k2).

equiv hop0_equiv :
  XtMK.INDCCA(XtM(K1, K2), A).main ~ G1(K1, K2, A).main :
  ={glob A, glob K1, glob K2} /\ !b{1} ==>
  (nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s){2} => ={res}.
proof.
proc; inline *.
seq 8 6 : (={glob A} /\ XtMK.OCCA.sk{1} = (V.sk1, V.sk2){2}
            /\ XtMK.OCCA.cs{1} = V.cs{2} /\ pk{1} = (V.pk1, V.pk2){2}
            /\ (if b then k1 else k0){1} = (V.k1s.`1 +^ V.k2s.`1){2}).
+ rnd{1}; wp; call (_: true); call (_: true); wp; call (_: true); call (_: true).
  by auto => />; smt(dkey_ll).
case ((nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s){2}).
+ call (_: XtMK.OCCA.sk{1} = (V.sk1, V.sk2){2} /\ XtMK.OCCA.cs{1} = V.cs{2}
           /\ (nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s){2}); last by auto.
  proc; auto => /> &2 h1 h2; rewrite /xtm_decaps /k2of /=.
  by case: (c{2}) => c1 c2 t /=; smt().
call{1} (_: true ==> true); first by apply (A_ll XtMK.OCCA); islossless.
call{2} (_: true ==> true); first by apply (A_ll O2); islossless.
by auto.
qed.

(* the two failure events are exactly the correctness experiments *)
equiv corr1_equiv :
  G1(K1, K2, A).main ~ KEM1.CorrectnessError(K1).main :
  ={glob K1} ==> (decaps1 V.sk1 V.c1s <> Some V.k1s){1} = res{2}.
proof.
proc.
call{1} (_: true ==> true); first by apply (A_ll O2); islossless.
wp; call{1} K2_encaps_ll; call (_: true); call{1} K2_keygen_ll; call (_: true).
by auto.
qed.

equiv corr2_equiv :
  G1(K1, K2, A).main ~ KEM2.CorrectnessError(K2).main :
  ={glob K2} ==> (decaps2 V.sk2 V.c2s <> Some V.k2s){1} = res{2}.
proof.
proc.
call{1} (_: true ==> true); first by apply (A_ll O2); islossless.
wp; call (_: true); call{1} K1_encaps_ll; call (_: true); call{1} K1_keygen_ll.
by auto.
qed.

(* equation (hop1) of the paper *)
lemma hop0 &m :
  `| Pr[XtMK.INDCCA(XtM(K1, K2), A).main(false) @ &m : res]
     - Pr[G1(K1, K2, A).main() @ &m : res] |
  <= Pr[KEM1.CorrectnessError(K1).main() @ &m : res]
     + (if fix2 then Pr[KEM2.CorrectnessError(K2).main() @ &m : res] else 0%r).
proof.
have h1 : Pr[XtMK.INDCCA(XtM(K1, K2), A).main(false) @ &m : res]
          <= Pr[G1(K1, K2, A).main() @ &m :
                res \/ !nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s].
+ by byequiv hop0_equiv => // /#.
have h2 : Pr[G1(K1, K2, A).main() @ &m :
             res /\ nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s]
          <= Pr[XtMK.INDCCA(XtM(K1, K2), A).main(false) @ &m : res].
+ byequiv (_: ={glob A, glob K1, glob K2} /\ !b{2} ==>
              (nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s){1} => ={res}) => //.
  + by symmetry; conseq hop0_equiv => /#.
  by smt().
have h3 : Pr[G1(K1, K2, A).main() @ &m : !nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s]
          <= Pr[KEM1.CorrectnessError(K1).main() @ &m : res]
             + (if fix2 then Pr[KEM2.CorrectnessError(K2).main() @ &m : res] else 0%r).
+ have -> : Pr[G1(K1, K2, A).main() @ &m : !nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s]
            = Pr[G1(K1, K2, A).main() @ &m :
                 decaps1 V.sk1 V.c1s <> Some V.k1s
                 \/ (fix2 /\ decaps2 V.sk2 V.c2s <> Some V.k2s)].
  + by rewrite Pr[mu_eq] // /nobad /#.
  rewrite Pr[mu_or].
  have -> : Pr[G1(K1, K2, A).main() @ &m : decaps1 V.sk1 V.c1s <> Some V.k1s]
            = Pr[KEM1.CorrectnessError(K1).main() @ &m : res].
  + by byequiv corr1_equiv.
  have hf : Pr[G1(K1, K2, A).main() @ &m : fix2 /\ decaps2 V.sk2 V.c2s <> Some V.k2s]
            <= (if fix2 then Pr[KEM2.CorrectnessError(K2).main() @ &m : res] else 0%r).
  + have h2e : Pr[G1(K1, K2, A).main() @ &m : decaps2 V.sk2 V.c2s <> Some V.k2s]
               = Pr[KEM2.CorrectnessError(K2).main() @ &m : res].
    + by byequiv corr2_equiv.
    have : fix2 \/ !fix2 by smt().
    move=> [hfix | hfix].
    + have -> : Pr[G1(K1, K2, A).main() @ &m : fix2 /\ decaps2 V.sk2 V.c2s <> Some V.k2s]
                = Pr[G1(K1, K2, A).main() @ &m : decaps2 V.sk2 V.c2s <> Some V.k2s].
      + by rewrite Pr[mu_eq] // /#.
      by rewrite h2e; smt().
    have -> : Pr[G1(K1, K2, A).main() @ &m : fix2 /\ decaps2 V.sk2 V.c2s <> Some V.k2s]
              = Pr[G1(K1, K2, A).main() @ &m : false].
    + by rewrite Pr[mu_eq] // /#.
    by rewrite Pr[mu_false]; smt().
  smt(mu_bounded).
have h4 : Pr[G1(K1, K2, A).main() @ &m : res \/ !nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s]
          <= Pr[G1(K1, K2, A).main() @ &m : res]
             + Pr[G1(K1, K2, A).main() @ &m : !nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s].
+ by rewrite Pr[mu_or]; smt(mu_bounded).
have h5 : Pr[G1(K1, K2, A).main() @ &m : res]
          = Pr[G1(K1, K2, A).main() @ &m : res /\ nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s]
            + Pr[G1(K1, K2, A).main() @ &m : res /\ !nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s].
+ by rewrite Pr[mu_split (nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s)].
have h6 : Pr[G1(K1, K2, A).main() @ &m : res /\ !nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s]
          <= Pr[G1(K1, K2, A).main() @ &m : !nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s].
+ by rewrite Pr[mu_sub].
smt().
qed.

(* G1 -> G2: reduction B1 to the IND-CCA security of KEM1 *)
equiv hop1_real :
  G1(K1, K2, A).main ~ KEM1.INDCCA(K1, B1(K2, A)).main :
  ={glob A, glob K1, glob K2} /\ !b{2} ==> ={res}.
proof.
proc; inline *.
swap{1} 2 1.
wp.
call (_: ={V.pk1, V.pk2, V.sk2, V.k1s, V.k2s, V.c1s, V.c2s, V.cs}
         /\ V.sk1{1} = KEM1.OCCA.sk{2} /\ V.c1s{2} = KEM1.OCCA.cs{2}).
+ by proc; inline *; auto => /> /#.
wp; call (_: true); call (_: true); wp; rnd{2}; call (_: true); call (_: true).
by auto => />; smt(dprod_ll dkey_ll dmkey_ll).
qed.

equiv hop1_rand :
  G2(K1, K2, A).main ~ KEM1.INDCCA(K1, B1(K2, A)).main :
  ={glob A, glob K1, glob K2} /\ b{2} ==> ={res}.
proof.
proc; inline *.
swap{1} 2 4.
wp.
call (_: ={V.pk1, V.pk2, V.sk2, V.k1s, V.k2s, V.c1s, V.c2s, V.cs}
         /\ V.sk1{1} = KEM1.OCCA.sk{2} /\ V.c1s{2} = KEM1.OCCA.cs{2}).
+ by proc; inline *; auto => /> /#.
wp; call (_: true); call (_: true); wp.
seq 2 2 : (={glob A, glob K2} /\ V.pk1{1} = pk{2} /\ V.sk1{1} = KEM1.OCCA.sk{2}
           /\ V.c1s{1} = KEM1.OCCA.cs{2} /\ b{2}).
+ by call (_: true); call (_: true); auto.
conseq (_: _ ==> (ks1, km1){1} = k1{2}); first by move=> /> *; smt().
swap{1} 1 1.
outline {1} [1 .. 2] ~ PS.S.sample2.
rewrite equiv[{1} 1 -PS.sample_sample2].
by inline *; auto => /> &1 &2 *; smt().
qed.

(* equations (hop2_real), (hop2_random) and (hop2) of the paper *)
lemma hop1 &m :
  `| Pr[G1(K1, K2, A).main() @ &m : res] - Pr[G2(K1, K2, A).main() @ &m : res] |
  = `| Pr[KEM1.INDCCA(K1, B1(K2, A)).main(false) @ &m : res]
       - Pr[KEM1.INDCCA(K1, B1(K2, A)).main(true) @ &m : res] |.
proof.
have -> : Pr[G1(K1, K2, A).main() @ &m : res]
          = Pr[KEM1.INDCCA(K1, B1(K2, A)).main(false) @ &m : res].
+ by byequiv hop1_real.
have -> : Pr[G2(K1, K2, A).main() @ &m : res]
          = Pr[KEM1.INDCCA(K1, B1(K2, A)).main(true) @ &m : res].
+ by byequiv hop1_rand.
done.
qed.

(* G2 -> G3: B4 simulates G2 perfectly, and whenever the oracle of G2 sets
   `forged', B4 has made a successful verification query on a fresh pair *)
equiv hop2_sim :
  G2(K1, K2, A).main ~ OTSUFCMAM(B4(K1, K2, A)).main :
  ={glob A, glob K1, glob K2} ==> V.forged{1} => res{2}.
proof.
proc; inline *.
swap{2} 1 6; swap{2} 7 -2.
call (_: ={V.pk1, V.pk2, V.sk1, V.sk2, V.k2s, V.c1s, V.c2s, V.cs}
         /\ V.k1s{1}.`1 = V.k1s{2}.`1 /\ V.k1s{1}.`2 = OVer.k{2}
         /\ OVer.ms{2} = mstar V.k2s{2}.`2 V.c1s{2} V.c2s{2}
         /\ OVer.ts{2} = mac OVer.k{2} OVer.ms{2}
         /\ V.cs{2} = (V.c1s{2}, V.c2s{2}, mktag OVer.k{2} V.k2s{2}.`2 V.c1s{2} V.c2s{2})
         /\ (V.forged{1} => OVer.flag{2})).
+ proc; inline *; auto => /> &1 &2 h1 h2.
  case: (c{2}) => c1 c2 t /= hne ->>.
  rewrite /accept /=.
  pose k2 := k2of V.sk2{2} V.c2s{2} V.k2s{2} c2.
  have hsplit := check_split V.k1s{1}.`2 (oget k2).`2 V.c1s{2} c2 t.
  have hfresh := query_fresh V.k1s{1}.`2 V.k2s{2}.`2 (oget k2).`2 V.c1s{2} c2 V.c2s{2} t _.
  + by rewrite /k2 /k2of => hfix ->>; rewrite hfix.
  smt().
wp; call (_: true); wp; rnd; rnd; call (_: true); call (_: true); call (_: true).
by auto => /> *; rewrite mktag_build /#.
qed.

(* G2 and G3 are identical until `forged' is set (fundamental lemma) *)
equiv hop23_a :
  G2(K1, K2, A).main ~ G3(K1, K2, A).main :
  ={glob A, glob K1, glob K2} ==> !V.forged{2} => ={res}.
proof.
proc.
call (_: V.forged, ={V.pk1, V.pk2, V.sk1, V.sk2, V.k1s, V.k2s, V.c1s, V.c2s, V.cs}).
+ exact A_ll.
+ by proc; auto => /> /#.
+ by move=> &2 _; proc; auto.
+ by move=> &1; proc; auto.
wp; call (_: true); wp; rnd; rnd; call (_: true); call (_: true); call (_: true).
by auto => /> /#.
qed.

equiv hop23_b :
  G3(K1, K2, A).main ~ G2(K1, K2, A).main :
  ={glob A, glob K1, glob K2} ==>
  (V.forged{1} => V.forged{2}) /\ (!V.forged{2} => ={res}).
proof.
proc.
call (_: V.forged, ={V.pk1, V.pk2, V.sk1, V.sk2, V.k1s, V.k2s, V.c1s, V.c2s, V.cs}
                   /\ (V.forged{1} => V.forged{2})).
+ exact A_ll.
+ by proc; auto => /> /#.
+ by move=> &2 _; proc; auto.
+ by move=> &1; proc; auto.
wp; call (_: true); wp; rnd; rnd; call (_: true); call (_: true); call (_: true).
by auto => /> /#.
qed.

(* equation (hop3) of the paper *)
lemma hop2 &m :
  `| Pr[G2(K1, K2, A).main() @ &m : res] - Pr[G3(K1, K2, A).main() @ &m : res] |
  <= Pr[OTSUFCMAM(B4(K1, K2, A)).main() @ &m : res].
proof.
have hsim : Pr[G2(K1, K2, A).main() @ &m : V.forged]
            <= Pr[OTSUFCMAM(B4(K1, K2, A)).main() @ &m : res].
+ by byequiv hop2_sim.
have ha : Pr[G2(K1, K2, A).main() @ &m : res]
          <= Pr[G3(K1, K2, A).main() @ &m : res] + Pr[G3(K1, K2, A).main() @ &m : V.forged].
+ have : Pr[G2(K1, K2, A).main() @ &m : res]
         <= Pr[G3(K1, K2, A).main() @ &m : res \/ V.forged].
  + by byequiv hop23_a => // /#.
  by rewrite Pr[mu_or]; smt(mu_bounded).
have hb : Pr[G3(K1, K2, A).main() @ &m : res]
          <= Pr[G2(K1, K2, A).main() @ &m : res] + Pr[G2(K1, K2, A).main() @ &m : V.forged].
+ have : Pr[G3(K1, K2, A).main() @ &m : res]
         <= Pr[G2(K1, K2, A).main() @ &m : res \/ V.forged].
  + by byequiv hop23_b => // /#.
  by rewrite Pr[mu_or]; smt(mu_bounded).
have hc : Pr[G3(K1, K2, A).main() @ &m : V.forged]
          <= Pr[G2(K1, K2, A).main() @ &m : V.forged].
+ by byequiv hop23_b => // /#.
smt().
qed.

(* G3 -> G4: k1^s is a one-time pad on k2^s, so k* is uniform (equation (hop4)) *)
equiv otp_equiv :
  G3(K1, K2, A).main ~ G3(K1, K2, RandK(A)).main :
  ={glob A, glob K1, glob K2} ==> ={res}.
proof.
proc; inline *.
swap{1} [5..6] 3; swap{2} [5..6] 3.
wp.
call (_: ={V.pk1, V.pk2, V.sk1, V.sk2, V.k2s, V.c1s, V.c2s, V.cs, V.forged}
         /\ V.k1s{1}.`2 = V.k1s{2}.`2).
+ by proc; auto => /> /#.
wp; rnd (fun x => x +^ V.k2s{2}.`1); wp; rnd{2}.
wp; call (_: true); wp; rnd; call (_: true); call (_: true); call (_: true).
by auto => />; smt(dkey_ll dkey_funi dkey_fu xorKK).
qed.

(* G7 is the random IND-CCA experiment: the game with k* real against RandK(A) *)
equiv rand_equiv :
  XtMK.INDCCA(XtM(K1, K2), A).main ~ XtMK.INDCCA(XtM(K1, K2), RandK(A)).main :
  ={glob A, glob K1, glob K2} /\ b{1} /\ !b{2} ==> ={res}.
proof.
proc; inline *.
wp; call (_: ={XtMK.OCCA.sk, XtMK.OCCA.cs}); first by proc; auto.
wp; rnd; wp; rnd{2}.
wp; call (_: true); call (_: true); wp; call (_: true); call (_: true).
by auto => />; smt(dkey_ll).
qed.

end section HOPS.

(* ------------------------------------------------------------------------ *)
(* Lemma 1 *)

section LEMMA1.

declare module K1 <: KEM1.Scheme{-V, -KEM1.OCCA, -XtMK.OCCA, -OVer}.
declare module K2 <: KEM2.Scheme{-V, -KEM1.OCCA, -XtMK.OCCA, -OVer, -K1}.
declare module A  <: XtMK.Adversary{-V, -KEM1.OCCA, -XtMK.OCCA, -OVer, -K1, -K2}.

declare axiom K1_keygen_ll : islossless K1.keygen.
declare axiom K1_encaps_ll : islossless K1.encaps.
declare axiom K2_keygen_ll : islossless K2.keygen.
declare axiom K2_encaps_ll : islossless K2.encaps.
declare axiom A_ll : forall (O <: XtMK.CCA_Oracle{-A}),
  islossless O.dec => islossless A(O).guess.

(* Lemma 1 of the paper.  B1 = argmax{B1', B1''} and B4 = argmax{B4', B4''}
   of the paper appear as the maximum of the two advantages, where
   B1'' = B1(RandK(A)) and B4'' = B4(RandK(A)). *)
lemma lemma1 &m :
  `| Pr[XtMK.INDCCA(XtM(K1, K2), A).main(false) @ &m : res]
     - Pr[XtMK.INDCCA(XtM(K1, K2), A).main(true) @ &m : res] |
  <= 2%r * ( Pr[KEM1.CorrectnessError(K1).main() @ &m : res]
           + (if fix2 then Pr[KEM2.CorrectnessError(K2).main() @ &m : res] else 0%r)
           + maxr `| Pr[KEM1.INDCCA(K1, B1(K2, A)).main(false) @ &m : res]
                     - Pr[KEM1.INDCCA(K1, B1(K2, A)).main(true) @ &m : res] |
                  `| Pr[KEM1.INDCCA(K1, B1(K2, RandK(A))).main(false) @ &m : res]
                     - Pr[KEM1.INDCCA(K1, B1(K2, RandK(A))).main(true) @ &m : res] |
           + maxr Pr[OTSUFCMAM(B4(K1, K2, A)).main() @ &m : res]
                  Pr[OTSUFCMAM(B4(K1, K2, RandK(A))).main() @ &m : res] ).
proof.
have RA_ll := RandK_ll A A_ll.
have h0  := hop0 K1 K2 A K1_keygen_ll K1_encaps_ll K2_keygen_ll K2_encaps_ll A_ll &m.
have h0' := hop0 K1 K2 (RandK(A)) K1_keygen_ll K1_encaps_ll K2_keygen_ll K2_encaps_ll RA_ll &m.
have h1  := hop1 K1 K2 A K1_keygen_ll K1_encaps_ll K2_keygen_ll K2_encaps_ll A_ll &m.
have h1' := hop1 K1 K2 (RandK(A)) K1_keygen_ll K1_encaps_ll K2_keygen_ll K2_encaps_ll RA_ll &m.
have h2  := hop2 K1 K2 A K1_keygen_ll K1_encaps_ll K2_keygen_ll K2_encaps_ll A_ll &m.
have h2' := hop2 K1 K2 (RandK(A)) K1_keygen_ll K1_encaps_ll K2_keygen_ll K2_encaps_ll RA_ll &m.
have h3 : Pr[G3(K1, K2, A).main() @ &m : res] = Pr[G3(K1, K2, RandK(A)).main() @ &m : res].
+ by byequiv (otp_equiv K1 K2 A K1_keygen_ll K1_encaps_ll K2_keygen_ll K2_encaps_ll A_ll).
have h7 : Pr[XtMK.INDCCA(XtM(K1, K2), A).main(true) @ &m : res]
          = Pr[XtMK.INDCCA(XtM(K1, K2), RandK(A)).main(false) @ &m : res].
+ by byequiv (rand_equiv K1 K2 A K1_keygen_ll K1_encaps_ll K2_keygen_ll K2_encaps_ll A_ll).
smt(maxr_ub).
qed.

end section LEMMA1.

end Proof.

(* ------------------------------------------------------------------------ *)
(* The hybrid theorem: Lemma 1 for the construction (relying on KEM1) and
   Lemma 1 for its mirror image (relying on KEM2), glued together            *)

abstract theory Full.

type pkey1, skey1, ctxt1.
type pkey2, skey2, ctxt2.

op decaps1 : skey1 -> ctxt1 -> (key * mkey) option.
op decaps2 : skey2 -> ctxt2 -> (key * mkey) option.

type tg.
op mktag : mkey -> mkey -> ctxt1 -> ctxt2 -> tg.

(* the tag component of the mirror image is `swtg' of the original one *)
op swtg : tg -> tg.
axiom swtgK : involutive swtg.

lemma swtg_inj : injective swtg.
proof. exact (can_inj swtg swtg swtgK). qed.

(* B4 interface when relying on KEM1 *)
op fix2A  : bool.
op mstarA : mkey -> ctxt1 -> ctxt2 -> msg.
op buildA : mkey -> ctxt1 -> ctxt2 -> tag -> tg.
op qmsgA  : mkey -> ctxt1 -> ctxt2 -> tg -> msg.
op qtagA  : mkey -> ctxt1 -> ctxt2 -> tg -> tag.
op sideA  : mkey -> ctxt1 -> ctxt2 -> tg -> bool.

axiom mktag_buildA (km1 km2 : mkey) (c1 : ctxt1) (c2 : ctxt2) :
  mktag km1 km2 c1 c2 = buildA km2 c1 c2 (mac km1 (mstarA km2 c1 c2)).

axiom check_splitA (km1 km2 : mkey) (c1 : ctxt1) (c2 : ctxt2) (t : tg) :
  (mktag km1 km2 c1 c2 = t)
  <=> (mac km1 (qmsgA km2 c1 c2 t) = qtagA km2 c1 c2 t /\ sideA km2 c1 c2 t).

axiom query_freshA (km1 km2s km2' : mkey) (c1 : ctxt1) (c2 c2s : ctxt2) (t : tg) :
  (fix2A => c2 = c2s => km2' = km2s) =>
  qmsgA km2' c1 c2 t = mstarA km2s c1 c2s =>
  qtagA km2' c1 c2 t = mac km1 (mstarA km2s c1 c2s) =>
  sideA km2' c1 c2 t =>
  c2 = c2s /\ t = mktag km1 km2s c1 c2s.

(* B4 interface when relying on KEM2, stated for the mirror image *)
op mktagB (km2 km1 : mkey) (c2 : ctxt2) (c1 : ctxt1) : tg = swtg (mktag km1 km2 c1 c2).

op fix2B  : bool.
op mstarB : mkey -> ctxt2 -> ctxt1 -> msg.
op buildB : mkey -> ctxt2 -> ctxt1 -> tag -> tg.
op qmsgB  : mkey -> ctxt2 -> ctxt1 -> tg -> msg.
op qtagB  : mkey -> ctxt2 -> ctxt1 -> tg -> tag.
op sideB  : mkey -> ctxt2 -> ctxt1 -> tg -> bool.

axiom mktag_buildB (km2 km1 : mkey) (c2 : ctxt2) (c1 : ctxt1) :
  mktagB km2 km1 c2 c1 = buildB km1 c2 c1 (mac km2 (mstarB km1 c2 c1)).

axiom check_splitB (km2 km1 : mkey) (c2 : ctxt2) (c1 : ctxt1) (t : tg) :
  (mktagB km2 km1 c2 c1 = t)
  <=> (mac km2 (qmsgB km1 c2 c1 t) = qtagB km1 c2 c1 t /\ sideB km1 c2 c1 t).

axiom query_freshB (km2 km1s km1' : mkey) (c2 : ctxt2) (c1 c1s : ctxt1) (t : tg) :
  (fix2B => c1 = c1s => km1' = km1s) =>
  qmsgB km1' c2 c1 t = mstarB km1s c2 c1s =>
  qtagB km1' c2 c1 t = mac km2 (mstarB km1s c2 c1s) =>
  sideB km1' c2 c1 t =>
  c1 = c1s /\ t = mktagB km2 km1s c2 c1s.

(* the construction and Lemma 1 *)
clone Proof as P with
  type pkey1  <- pkey1,  type skey1 <- skey1, type ctxt1 <- ctxt1,
  type pkey2  <- pkey2,  type skey2 <- skey2, type ctxt2 <- ctxt2,
  op   decaps1 <- decaps1,
  op   decaps2 <- decaps2,
  type tg     <- tg,
  op   mktag  <- mktag,
  op   fix2   <- fix2A,
  op   mstar  <- mstarA,
  op   build  <- buildA,
  op   qmsg   <- qmsgA,
  op   qtag   <- qtagA,
  op   side   <- sideA
  proof mktag_build by exact mktag_buildA,
        check_split by exact check_splitA,
        query_fresh by exact query_freshA.

(* the mirror image (KEM2 first) and Lemma 1 for it, i.e. the security
   proof relying on KEM2 *)
clone Proof as PM with
  type pkey1  <- pkey2,  type skey1 <- skey2, type ctxt1 <- ctxt2,
  type pkey2  <- pkey1,  type skey2 <- skey1, type ctxt2 <- ctxt1,
  op   decaps1 <- decaps2,
  op   decaps2 <- decaps1,
  type tg     <- tg,
  op   mktag  <- mktagB,
  op   fix2   <- fix2B,
  op   mstar  <- mstarB,
  op   build  <- buildB,
  op   qmsg   <- qmsgB,
  op   qtag   <- qtagB,
  op   side   <- sideB
  proof mktag_build by exact mktag_buildB,
        check_split by exact check_splitB,
        query_fresh by exact query_freshB.

(* An adversary against the construction is one against its mirror image:
   swap the components of the public key and of every ciphertext. *)
module SwapO (O : PM.XtMK.CCA_Oracle) : P.XtMK.CCA_Oracle = {
  proc dec(c : P.xctxt) : key option = {
    var r;
    r <@ O.dec((c.`2, c.`1, swtg c.`3));
    return r;
  }
}.

module Swap (A : P.XtMK.Adversary) (O : PM.XtMK.CCA_Oracle) = {
  proc guess(pk : PM.xpkey, c : PM.xctxt, k : key) : bool = {
    var b;
    b <@ A(SwapO(O)).guess((pk.`2, pk.`1), (c.`2, c.`1, swtg c.`3), k);
    return b;
  }
}.

lemma Swap_ll (A <: P.XtMK.Adversary) :
  (forall (O <: P.XtMK.CCA_Oracle{-A}), islossless O.dec => islossless A(O).guess) =>
  forall (O <: PM.XtMK.CCA_Oracle{-Swap(A)}),
    islossless O.dec => islossless Swap(A, O).guess.
proof.
move=> A_ll O O_ll; proc.
call (A_ll (SwapO(O)) _); last by auto.
by proc; call O_ll; auto.
qed.

section THEOREM.

declare module K1 <: P.KEM1.Scheme{-P.V, -PM.V, -P.KEM1.OCCA, -P.KEM2.OCCA,
                                   -PM.KEM1.OCCA, -PM.KEM2.OCCA,
                                   -P.XtMK.OCCA, -PM.XtMK.OCCA, -OVer}.
declare module K2 <: P.KEM2.Scheme{-P.V, -PM.V, -P.KEM1.OCCA, -P.KEM2.OCCA,
                                   -PM.KEM1.OCCA, -PM.KEM2.OCCA,
                                   -P.XtMK.OCCA, -PM.XtMK.OCCA, -OVer, -K1}.
declare module A  <: P.XtMK.Adversary{-P.V, -PM.V, -P.KEM1.OCCA, -P.KEM2.OCCA,
                                      -PM.KEM1.OCCA, -PM.KEM2.OCCA,
                                      -P.XtMK.OCCA, -PM.XtMK.OCCA, -OVer, -K1, -K2}.

declare axiom K1_keygen_ll : islossless K1.keygen.
declare axiom K1_encaps_ll : islossless K1.encaps.
declare axiom K2_keygen_ll : islossless K2.keygen.
declare axiom K2_encaps_ll : islossless K2.encaps.
declare axiom A_ll : forall (O <: P.XtMK.CCA_Oracle{-A}),
  islossless O.dec => islossless A(O).guess.

(* the IND-CCA experiment of the construction against A is that of its
   mirror image against Swap(A) *)
local equiv swap_equiv :
  P.XtMK.INDCCA(P.XtM(K1, K2), A).main ~ PM.XtMK.INDCCA(PM.XtM(K2, K1), Swap(A)).main :
  ={b, glob A, glob K1, glob K2} ==> ={res}.
proof.
proc; inline *.
swap{2} 2 -1; swap{2} 6 -1.
wp.
call (_: PM.XtMK.OCCA.sk{2} = (P.XtMK.OCCA.sk{1}.`2, P.XtMK.OCCA.sk{1}.`1)
         /\ PM.XtMK.OCCA.cs{2} = (P.XtMK.OCCA.cs{1}.`2, P.XtMK.OCCA.cs{1}.`1,
                                  swtg P.XtMK.OCCA.cs{1}.`3)).
+ proc; inline *; auto => /> &1 &2.
  rewrite /P.xtm_decaps /PM.xtm_decaps /P.accept /PM.accept /mktagB /=.
  case: (c{2}) => c1 c2 t /=; case: (P.XtMK.OCCA.cs{1}) => a1 a2 a3 /=.
  by smt(swtg_inj swtgK xorC).
wp; rnd; wp; call (_: true); call (_: true); wp; call (_: true); call (_: true).
by auto => />; smt(swtgK xorC).
qed.

(* the games of the mirror image for KEM2 are those of KEM2 *)
local lemma corr2_swap &m :
  Pr[PM.KEM1.CorrectnessError(K2).main() @ &m : res]
  = Pr[P.KEM2.CorrectnessError(K2).main() @ &m : res].
proof. by byequiv => //; proc; call (_: true); call (_: true); auto. qed.

local lemma corr1_swap &m :
  Pr[PM.KEM2.CorrectnessError(K1).main() @ &m : res]
  = Pr[P.KEM1.CorrectnessError(K1).main() @ &m : res].
proof. by byequiv => //; proc; call (_: true); call (_: true); auto. qed.

local lemma indcca2_swap (B <: P.KEM2.Adversary{-P.KEM2.OCCA, -PM.KEM1.OCCA, -K2}) b &m :
  Pr[PM.KEM1.INDCCA(K2, B).main(b) @ &m : res]
  = Pr[P.KEM2.INDCCA(K2, B).main(b) @ &m : res].
proof.
byequiv => //; proc.
call (_: PM.KEM1.OCCA.sk{1} = P.KEM2.OCCA.sk{2} /\ PM.KEM1.OCCA.cs{1} = P.KEM2.OCCA.cs{2}).
+ by proc; auto.
by rnd; call (_: true); call (_: true); auto.
qed.

(* Lemma 2 of the paper, with the same shape as Lemma 1 *)
lemma lemma2 &m :
  `| Pr[P.XtMK.INDCCA(P.XtM(K1, K2), A).main(false) @ &m : res]
     - Pr[P.XtMK.INDCCA(P.XtM(K1, K2), A).main(true) @ &m : res] |
  <= 2%r * ( Pr[P.KEM2.CorrectnessError(K2).main() @ &m : res]
           + (if fix2B then Pr[P.KEM1.CorrectnessError(K1).main() @ &m : res] else 0%r)
           + maxr `| Pr[P.KEM2.INDCCA(K2, PM.B1(K1, Swap(A))).main(false) @ &m : res]
                     - Pr[P.KEM2.INDCCA(K2, PM.B1(K1, Swap(A))).main(true) @ &m : res] |
                  `| Pr[P.KEM2.INDCCA(K2, PM.B1(K1, PM.RandK(Swap(A)))).main(false) @ &m : res]
                     - Pr[P.KEM2.INDCCA(K2, PM.B1(K1, PM.RandK(Swap(A)))).main(true) @ &m : res] |
           + maxr Pr[OTSUFCMAM(PM.B4(K2, K1, Swap(A))).main() @ &m : res]
                  Pr[OTSUFCMAM(PM.B4(K2, K1, PM.RandK(Swap(A)))).main() @ &m : res] ).
proof.
have SA_ll := Swap_ll A A_ll.
have := PM.lemma1 K2 K1 (Swap(A)) K2_keygen_ll K2_encaps_ll K1_keygen_ll K1_encaps_ll SA_ll &m.
have e0 : Pr[P.XtMK.INDCCA(P.XtM(K1, K2), A).main(false) @ &m : res]
          = Pr[PM.XtMK.INDCCA(PM.XtM(K2, K1), Swap(A)).main(false) @ &m : res].
+ by byequiv swap_equiv.
have e1 : Pr[P.XtMK.INDCCA(P.XtM(K1, K2), A).main(true) @ &m : res]
          = Pr[PM.XtMK.INDCCA(PM.XtM(K2, K1), Swap(A)).main(true) @ &m : res].
+ by byequiv swap_equiv.
rewrite -e0 -e1.
rewrite corr1_swap corr2_swap.
rewrite (indcca2_swap (PM.B1(K1, Swap(A))) false) (indcca2_swap (PM.B1(K1, Swap(A))) true).
rewrite (indcca2_swap (PM.B1(K1, PM.RandK(Swap(A)))) false).
by rewrite (indcca2_swap (PM.B1(K1, PM.RandK(Swap(A)))) true).
qed.

(* The hybrid theorem.  B1 and B2 of the paper are the better of the two
   reductions to KEM1 (resp. KEM2), and B3 the best of the four reductions
   to the MAC. *)
lemma theorem &m :
  `| Pr[P.XtMK.INDCCA(P.XtM(K1, K2), A).main(false) @ &m : res]
     - Pr[P.XtMK.INDCCA(P.XtM(K1, K2), A).main(true) @ &m : res] |
  <= 2%r * ( minr
               ( Pr[P.KEM1.CorrectnessError(K1).main() @ &m : res]
               + (if fix2A then Pr[P.KEM2.CorrectnessError(K2).main() @ &m : res] else 0%r)
               + maxr `| Pr[P.KEM1.INDCCA(K1, P.B1(K2, A)).main(false) @ &m : res]
                         - Pr[P.KEM1.INDCCA(K1, P.B1(K2, A)).main(true) @ &m : res] |
                      `| Pr[P.KEM1.INDCCA(K1, P.B1(K2, P.RandK(A))).main(false) @ &m : res]
                         - Pr[P.KEM1.INDCCA(K1, P.B1(K2, P.RandK(A))).main(true) @ &m : res] | )
               ( Pr[P.KEM2.CorrectnessError(K2).main() @ &m : res]
               + (if fix2B then Pr[P.KEM1.CorrectnessError(K1).main() @ &m : res] else 0%r)
               + maxr `| Pr[P.KEM2.INDCCA(K2, PM.B1(K1, Swap(A))).main(false) @ &m : res]
                         - Pr[P.KEM2.INDCCA(K2, PM.B1(K1, Swap(A))).main(true) @ &m : res] |
                      `| Pr[P.KEM2.INDCCA(K2, PM.B1(K1, PM.RandK(Swap(A)))).main(false) @ &m : res]
                         - Pr[P.KEM2.INDCCA(K2, PM.B1(K1, PM.RandK(Swap(A)))).main(true) @ &m : res] | )
           + maxr
               (maxr Pr[OTSUFCMAM(P.B4(K1, K2, A)).main() @ &m : res]
                     Pr[OTSUFCMAM(P.B4(K1, K2, P.RandK(A))).main() @ &m : res])
               (maxr Pr[OTSUFCMAM(PM.B4(K2, K1, Swap(A))).main() @ &m : res]
                     Pr[OTSUFCMAM(PM.B4(K2, K1, PM.RandK(Swap(A)))).main() @ &m : res]) ).
proof.
have h1 := P.lemma1 K1 K2 A K1_keygen_ll K1_encaps_ll K2_keygen_ll K2_encaps_ll A_ll &m.
have h2 := lemma2 &m.
smt(minr_lb maxr_ub).
qed.

end section THEOREM.

end Full.

(* ------------------------------------------------------------------------ *)
(* Aggregated tags (Appendix A): the tag component is a single tag, the
   aggregate `ctag k1 k2 m' of the two MACs in a commutative group on tags.
   With XOR as the group operation this is the variant XtM' (tags t1 + t2);
   with a Wegman-Carter MAC a m + b over a field and key aggregation
   (a1 + a2, b1 + b2) it is the variant XtM'', see XtMWC.ec.              *)

abstract theory Agg.

type pkey1, skey1, ctxt1.
type pkey2, skey2, ctxt2.

op decaps1 : skey1 -> ctxt1 -> (key * mkey) option.
op decaps2 : skey2 -> ctxt2 -> (key * mkey) option.

(* the MAC message c1 || c2 *)
op encode : ctxt1 -> ctxt2 -> msg.
axiom encode_inj (c1 c1' : ctxt1) (c2 c2' : ctxt2) :
  encode c1 c2 = encode c1' c2' => c1 = c1' /\ c2 = c2'.

(* a commutative group structure on tags *)
op tadd  : tag -> tag -> tag.
op tneg  : tag -> tag.
op tzero : tag.
axiom taddC : commutative tadd.
axiom taddA : associative tadd.
axiom tadd0 (x : tag) : tadd x tzero = x.
axiom taddN (x : tag) : tadd x (tneg x) = tzero.

(* the aggregated tag, equal to the sum of the two MACs *)
op ctag : mkey -> mkey -> msg -> tag.
axiom ctag_mac (k1 k2 : mkey) (m : msg) : ctag k1 k2 m = tadd (mac k1 m) (mac k2 m).

lemma tsubK (x y : tag) : tadd (tadd x (tneg y)) y = x.
proof. by rewrite -taddA (taddC (tneg y)) taddN tadd0. qed.

lemma tsub_eq (x y z : tag) : tadd x (tneg y) = z <=> x = tadd z y.
proof.
split=> [<- | ->]; first by rewrite tsubK.
by rewrite -taddA taddN tadd0.
qed.

clone Full as F with
  type pkey1  <- pkey1,  type skey1 <- skey1, type ctxt1 <- ctxt1,
  type pkey2  <- pkey2,  type skey2 <- skey2, type ctxt2 <- ctxt2,
  op   decaps1 <- decaps1,
  op   decaps2 <- decaps2,
  type tg     <- tag,
  op   mktag  <- (fun (km1 km2 : mkey) (c1 : ctxt1) (c2 : ctxt2) => ctag km1 km2 (encode c1 c2)),
  op   swtg   <- idfun,
  op   fix2A  <- true,
  op   mstarA <- (fun (_ : mkey) (c1 : ctxt1) (c2 : ctxt2) => encode c1 c2),
  op   buildA <- (fun (km2 : mkey) (c1 : ctxt1) (c2 : ctxt2) (t : tag) => tadd t (mac km2 (encode c1 c2))),
  op   qmsgA  <- (fun (_ : mkey) (c1 : ctxt1) (c2 : ctxt2) (_ : tag) => encode c1 c2),
  op   qtagA  <- (fun (km2 : mkey) (c1 : ctxt1) (c2 : ctxt2) (t : tag) => tadd t (tneg (mac km2 (encode c1 c2)))),
  op   sideA  <- (fun (_ : mkey) (_ : ctxt1) (_ : ctxt2) (_ : tag) => true),
  op   fix2B  <- true,
  op   mstarB <- (fun (_ : mkey) (c2 : ctxt2) (c1 : ctxt1) => encode c1 c2),
  op   buildB <- (fun (km1 : mkey) (c2 : ctxt2) (c1 : ctxt1) (t : tag) => tadd t (mac km1 (encode c1 c2))),
  op   qmsgB  <- (fun (_ : mkey) (c2 : ctxt2) (c1 : ctxt1) (_ : tag) => encode c1 c2),
  op   qtagB  <- (fun (km1 : mkey) (c2 : ctxt2) (c1 : ctxt1) (t : tag) => tadd t (tneg (mac km1 (encode c1 c2)))),
  op   sideB  <- (fun (_ : mkey) (_ : ctxt2) (_ : ctxt1) (_ : tag) => true)
  proof *.
realize swtgK by done.
realize mktag_buildA by move=> *; rewrite ctag_mac.
realize check_splitA by move=> km1 km2 c1 c2 t /=; rewrite ctag_mac; smt(tsub_eq).
realize query_freshA by smt(encode_inj tsub_eq ctag_mac).
realize mktag_buildB by move=> *; rewrite /mktagB /idfun /= ctag_mac taddC.
realize check_splitB by move=> km2 km1 c2 c1 t; rewrite /mktagB /idfun /= ctag_mac; smt(tsub_eq taddC).
realize query_freshB by rewrite /mktagB /idfun /=; smt(encode_inj tsub_eq ctag_mac taddC).

end Agg.

end XtMGen.
