(* ------------------------------------------------------------------------
   IND-CCA security of the XOR-then-MAC KEM combiner  XtM[KEM1, KEM2, MAC]

   Formalisation of Theorem 1 ("Hybrid IND-CCA security of XtM") of
   paper/main.tex, following the game sequence G0 .. G7 of Lemma 1 and
   obtaining Lemma 2 from Lemma 1 by the symmetry of the construction.

   Modelling choices (all of them stated in the paper):
   * KEM key spaces are {0,1}^s x {0,1}^m: a key is a pair (k^s, k^m)
     of a secret part (type `key', an XOR group) and a MAC key.
   * The MAC is canonical: `mac' is a deterministic function and
     verification recomputes the tag.  Its key is uniform in {0,1}^m,
     which is also the MAC-key part of a uniform KEM key.
   * Decapsulation is deterministic, so it is an operator rather than a
     procedure; key generation and encapsulation are procedures.
   * The ciphertext c1 || c2 || t1 || t2 is a 4-tuple, which makes the
     parsing on line `parse' of the combiner unambiguous, and the MAC
     message c1 || c2 is `encode c1 c2' for an injective `encode'.

   One deviation from Listing 4.  There, G1 rejects a query with
   c_i = c*_i whenever Decaps(sk_i, c*_i) <> k*_i.  The reduction B1' of
   the paper cannot simulate that check for i = 1 (it knows neither sk_1
   nor whether k*_1 is the encapsulated key), so here G1 instead uses
   k*_i itself as the decapsulation of c*_i.  G0 and G1 still differ only
   when one of the two challenge encapsulations fails to decapsulate, so
   the bound delta_1 + delta_2 of equation (hop1) is unchanged, and all
   later hops go through as in the paper.
   ------------------------------------------------------------------------ *)
require import AllCore Distr DProd Real StdOrder.
(*---*) import RealOrder.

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
(* The combiner and the proof of Lemma 1, for arbitrary KEM1 and KEM2        *)

abstract theory XtMProof.

type pkey1, skey1, ctxt1.
type pkey2, skey2, ctxt2.

op decaps1 : skey1 -> ctxt1 -> (key * mkey) option.
op decaps2 : skey2 -> ctxt2 -> (key * mkey) option.

(* the MAC message c1 || c2 *)
op encode : ctxt1 -> ctxt2 -> msg.
axiom encode_inj (c1 c1' : ctxt1) (c2 c2' : ctxt2) :
  encode c1 c2 = encode c1' c2' => c1 = c1' /\ c2 = c2'.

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
type xctxt = ctxt1 * ctxt2 * tag * tag.

(* MAC verification of a tag under (the MAC part of) a decapsulated key      *)
op ver (k : (key * mkey) option) (m : msg) (t : tag) : bool =
  k <> None /\ mac (oget k).`2 m = t.

(* XtM.Decaps (Listing 3) *)
op xtm_decaps (sk : xskey) (c : xctxt) : key option =
  let (c1, c2, t1, t2) = c in
  let k1 = decaps1 sk.`1 c1 in
  let k2 = decaps2 sk.`2 c2 in
  if ver k1 (encode c1 c2) t1 /\ ver k2 (encode c1 c2) t2
  then Some ((oget k1).`1 +^ (oget k2).`1)
  else None.

clone KEM as XtMK with
  type pk_t   <- xpkey,
  type sk_t   <- xskey,
  type key_t  <- key,
  type ctxt_t <- xctxt,
  op   dk     <- dkey,
  op   decaps <- xtm_decaps.

(* XtM.KeyGen and XtM.Encaps (Listing 3) *)
module XtM (K1 : KEM1.Scheme) (K2 : KEM2.Scheme) : XtMK.Scheme = {
  proc keygen() : xpkey * xskey = {
    var pk1, sk1, pk2, sk2;
    (pk1, sk1) <@ K1.keygen();
    (pk2, sk2) <@ K2.keygen();
    return ((pk1, pk2), (sk1, sk2));
  }

  proc encaps(pk : xpkey) : key * xctxt = {
    var k1, c1, k2, c2, t1, t2;
    (k1, c1) <@ K1.encaps(pk.`1);
    (k2, c2) <@ K2.encaps(pk.`2);
    t1 <- mac k1.`2 (encode c1 c2);
    t2 <- mac k2.`2 (encode c1 c2);
    return (k1.`1 +^ k2.`1, (c1, c2, t1, t2));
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
  (* set when a query with c1 = c1*, c <> c* passes both MAC verifications:
     the "distinguishing query" between G2 and G3 *)
  var forged : bool
}.

(* Decapsulation oracle of G1 and G2: the challenge components c1*, c2*
   decapsulate to the encapsulated keys k1*, k2* (the change of G1). *)
module O2 = {
  proc dec(c : xctxt) : key option = {
    var c1, c2, t1, t2, k1, k2, r;
    r <- None;
    if (c <> V.cs) {
      (c1, c2, t1, t2) <- c;
      k1 <- if c1 = V.c1s then Some V.k1s else decaps1 V.sk1 c1;
      k2 <- if c2 = V.c2s then Some V.k2s else decaps2 V.sk2 c2;
      if (ver k1 (encode c1 c2) t1 /\ ver k2 (encode c1 c2) t2) {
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
    var c1, c2, t1, t2, k1, k2, r;
    r <- None;
    if (c <> V.cs) {
      (c1, c2, t1, t2) <- c;
      k1 <- if c1 = V.c1s then Some V.k1s else decaps1 V.sk1 c1;
      k2 <- if c2 = V.c2s then Some V.k2s else decaps2 V.sk2 c2;
      if (ver k1 (encode c1 c2) t1 /\ ver k2 (encode c1 c2) t2) {
        if (c1 = V.c1s) V.forged <- true;
        else r <- Some ((oget k1).`1 +^ (oget k2).`1);
      }
    }
    return r;
  }
}.

module G1 (K1 : KEM1.Scheme) (K2 : KEM2.Scheme) (A : XtMK.Adversary) = {
  proc main() : bool = {
    var t1s, t2s, b';
    (V.pk1, V.sk1) <@ K1.keygen();
    (V.pk2, V.sk2) <@ K2.keygen();
    (V.k1s, V.c1s) <@ K1.encaps(V.pk1);
    (V.k2s, V.c2s) <@ K2.encaps(V.pk2);
    t1s <- mac V.k1s.`2 (encode V.c1s V.c2s);
    t2s <- mac V.k2s.`2 (encode V.c1s V.c2s);
    V.cs <- (V.c1s, V.c2s, t1s, t2s);
    V.forged <- false;
    b' <@ A(O2).guess((V.pk1, V.pk2), V.cs, V.k1s.`1 +^ V.k2s.`1);
    return b';
  }
}.

(* G2: the key encapsulated by KEM1 is replaced by a uniform one *)
module G2 (K1 : KEM1.Scheme) (K2 : KEM2.Scheme) (A : XtMK.Adversary) = {
  proc main() : bool = {
    var ks1, km1, t1s, t2s, b';
    (V.pk1, V.sk1) <@ K1.keygen();
    (V.pk2, V.sk2) <@ K2.keygen();
    (V.k1s, V.c1s) <@ K1.encaps(V.pk1);
    km1 <$ dmkey;
    ks1 <$ dkey;
    V.k1s <- (ks1, km1);
    (V.k2s, V.c2s) <@ K2.encaps(V.pk2);
    t1s <- mac km1 (encode V.c1s V.c2s);
    t2s <- mac V.k2s.`2 (encode V.c1s V.c2s);
    V.cs <- (V.c1s, V.c2s, t1s, t2s);
    V.forged <- false;
    b' <@ A(O2).guess((V.pk1, V.pk2), V.cs, V.k1s.`1 +^ V.k2s.`1);
    return b';
  }
}.

(* G3: as G2, but the oracle rejects every query with c1 = c1* *)
module G3 (K1 : KEM1.Scheme) (K2 : KEM2.Scheme) (A : XtMK.Adversary) = {
  proc main() : bool = {
    var ks1, km1, t1s, t2s, b';
    (V.pk1, V.sk1) <@ K1.keygen();
    (V.pk2, V.sk2) <@ K2.keygen();
    (V.k1s, V.c1s) <@ K1.encaps(V.pk1);
    km1 <$ dmkey;
    ks1 <$ dkey;
    V.k1s <- (ks1, km1);
    (V.k2s, V.c2s) <@ K2.encaps(V.pk2);
    t1s <- mac km1 (encode V.c1s V.c2s);
    t2s <- mac V.k2s.`2 (encode V.c1s V.c2s);
    V.cs <- (V.c1s, V.c2s, t1s, t2s);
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
      var c1, c2, t1, t2, k1, k2, r;
      r <- None;
      if (c <> V.cs) {
        (c1, c2, t1, t2) <- c;
        if (c1 = V.c1s) k1 <- Some V.k1s;
        else            k1 <@ O.dec(c1);
        k2 <- if c2 = V.c2s then Some V.k2s else decaps2 V.sk2 c2;
        if (ver k1 (encode c1 c2) t1 /\ ver k2 (encode c1 c2) t2) {
          r <- Some ((oget k1).`1 +^ (oget k2).`1);
        }
      }
      return r;
    }
  }

  proc guess(pk : pkey1, c : ctxt1, k : key * mkey) : bool = {
    var t1s, t2s, b';
    V.pk1 <- pk;
    V.c1s <- c;
    V.k1s <- k;
    (V.pk2, V.sk2) <@ K2.keygen();
    (V.k2s, V.c2s) <@ K2.encaps(V.pk2);
    t1s <- mac V.k1s.`2 (encode V.c1s V.c2s);
    t2s <- mac V.k2s.`2 (encode V.c1s V.c2s);
    V.cs <- (V.c1s, V.c2s, t1s, t2s);
    b' <@ A(OB).guess((V.pk1, V.pk2), V.cs, V.k1s.`1 +^ V.k2s.`1);
    return b';
  }
}.

(* B4: OT-SUF-CMA-M adversary against the MAC (G2 vs G3).  It runs G2 with
   the challenge tag t* in place of t1* and the Verify oracle in place of
   the verification of t1 whenever c1 = c1*. *)
module B4 (K1 : KEM1.Scheme) (K2 : KEM2.Scheme) (A : XtMK.Adversary) (O : VerOracle) = {
  module OB = {
    proc dec(c : xctxt) : key option = {
      var c1, c2, t1, t2, k1, k2, v, r;
      r <- None;
      if (c <> V.cs) {
        (c1, c2, t1, t2) <- c;
        k2 <- if c2 = V.c2s then Some V.k2s else decaps2 V.sk2 c2;
        if (c1 = V.c1s) {
          v <@ O.verify(encode c1 c2, t1);
          if (v /\ ver k2 (encode c1 c2) t2) {
            r <- Some (V.k1s.`1 +^ (oget k2).`1);
          }
        } else {
          k1 <- decaps1 V.sk1 c1;
          if (ver k1 (encode c1 c2) t1 /\ ver k2 (encode c1 c2) t2) {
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
    return encode V.c1s V.c2s;
  }

  proc forge(t : tag) : unit = {
    var t2s;
    t2s <- mac V.k2s.`2 (encode V.c1s V.c2s);
    V.cs <- (V.c1s, V.c2s, t, t2s);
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

(* G0 -> G1: the games differ only if one of the challenge encapsulations
   fails to decapsulate correctly *)
op nobad (sk1 : skey1) (c1 : ctxt1) (k1 : key * mkey)
         (sk2 : skey2) (c2 : ctxt2) (k2 : key * mkey) : bool =
  decaps1 sk1 c1 = Some k1 /\ decaps2 sk2 c2 = Some k2.

equiv hop0_equiv :
  XtMK.INDCCA(XtM(K1, K2), A).main ~ G1(K1, K2, A).main :
  ={glob A, glob K1, glob K2} /\ !b{1} ==>
  (nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s){2} => ={res}.
proof.
proc; inline *.
seq 10 8 : (={glob A} /\ XtMK.OCCA.sk{1} = (V.sk1, V.sk2){2}
            /\ XtMK.OCCA.cs{1} = V.cs{2} /\ pk{1} = (V.pk1, V.pk2){2}
            /\ (if b then k1 else k0){1} = (V.k1s.`1 +^ V.k2s.`1){2}).
+ rnd{1}; wp; call (_: true); call (_: true); wp; call (_: true); call (_: true).
  by auto => />; smt(dkey_ll).
case ((nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s){2}).
+ call (_: XtMK.OCCA.sk{1} = (V.sk1, V.sk2){2} /\ XtMK.OCCA.cs{1} = V.cs{2}
           /\ (nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s){2}); last by auto.
  proc; auto => /> &2 h1 h2; rewrite /xtm_decaps /ver /=.
  have -> : (if c{2}.`1 = V.c1s{2} then Some V.k1s{2} else decaps1 V.sk1{2} c{2}.`1)
            = decaps1 V.sk1{2} c{2}.`1 by smt().
  have -> : (if c{2}.`2 = V.c2s{2} then Some V.k2s{2} else decaps2 V.sk2{2} c{2}.`2)
            = decaps2 V.sk2{2} c{2}.`2 by smt().
  by case: (c{2}) => c1 c2 t1 t2 /=; smt().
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
     + Pr[KEM2.CorrectnessError(K2).main() @ &m : res].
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
             + Pr[KEM2.CorrectnessError(K2).main() @ &m : res].
+ have -> : Pr[G1(K1, K2, A).main() @ &m : !nobad V.sk1 V.c1s V.k1s V.sk2 V.c2s V.k2s]
            = Pr[G1(K1, K2, A).main() @ &m :
                 decaps1 V.sk1 V.c1s <> Some V.k1s \/ decaps2 V.sk2 V.c2s <> Some V.k2s].
  + by rewrite Pr[mu_eq] // /nobad /#.
  rewrite Pr[mu_or].
  have -> : Pr[G1(K1, K2, A).main() @ &m : decaps1 V.sk1 V.c1s <> Some V.k1s]
            = Pr[KEM1.CorrectnessError(K1).main() @ &m : res].
  + by byequiv corr1_equiv.
  have -> : Pr[G1(K1, K2, A).main() @ &m : decaps2 V.sk2 V.c2s <> Some V.k2s]
            = Pr[KEM2.CorrectnessError(K2).main() @ &m : res].
  + by byequiv corr2_equiv.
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
         /\ OVer.ms{2} = encode V.c1s{2} V.c2s{2}
         /\ OVer.ts{2} = mac OVer.k{2} OVer.ms{2}
         /\ V.cs{2} = (V.c1s{2}, V.c2s{2}, OVer.ts{2}, mac V.k2s{2}.`2 OVer.ms{2})
         /\ (V.forged{1} => OVer.flag{2})).
+ proc; inline *; auto => /> &1 &2 h1 h2.
  by case: (c{2}) => c1 c2 t1 t2 /= hne ->>; smt(encode_inj).
wp; call (_: true); wp; rnd; rnd; call (_: true); call (_: true); call (_: true).
by auto => /> /#.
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
swap{1} [5..6] 5; swap{2} [5..6] 5.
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
           + Pr[KEM2.CorrectnessError(K2).main() @ &m : res]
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

end XtMProof.

(* ------------------------------------------------------------------------ *)
(* Instantiation with KEM1 and KEM2, Lemma 2 by symmetry, and Theorem 1      *)

type pkey1, skey1, ctxt1.
type pkey2, skey2, ctxt2.

op decaps1 : skey1 -> ctxt1 -> (key * mkey) option.
op decaps2 : skey2 -> ctxt2 -> (key * mkey) option.

op encode : ctxt1 -> ctxt2 -> msg.
axiom encode_inj (c1 c1' : ctxt1) (c2 c2' : ctxt2) :
  encode c1 c2 = encode c1' c2' => c1 = c1' /\ c2 = c2'.

(* XtM[KEM1, KEM2, MAC] and Lemma 1 *)
clone XtMProof as P with
  type pkey1  <- pkey1,  type skey1 <- skey1, type ctxt1 <- ctxt1,
  type pkey2  <- pkey2,  type skey2 <- skey2, type ctxt2 <- ctxt2,
  op   decaps1 <- decaps1,
  op   decaps2 <- decaps2,
  op   encode  <- encode
  proof encode_inj by exact encode_inj.

(* the mirror image XtM[KEM2, KEM1, MAC], authenticating the same message
   c1 || c2, and Lemma 1 for it, i.e. the security proof relying on KEM2 *)
clone XtMProof as PM with
  type pkey1  <- pkey2,  type skey1 <- skey2, type ctxt1 <- ctxt2,
  type pkey2  <- pkey1,  type skey2 <- skey1, type ctxt2 <- ctxt1,
  op   decaps1 <- decaps2,
  op   decaps2 <- decaps1,
  op   encode  <- (fun (c2 : ctxt2) (c1 : ctxt1) => encode c1 c2)
  proof encode_inj by smt(encode_inj).

(* An adversary against XtM[KEM1, KEM2, MAC] is one against the mirror image:
   swap the components of the public key and of every ciphertext. *)
module SwapO (O : PM.XtMK.CCA_Oracle) : P.XtMK.CCA_Oracle = {
  proc dec(c : P.xctxt) : key option = {
    var r;
    r <@ O.dec((c.`2, c.`1, c.`4, c.`3));
    return r;
  }
}.

module Swap (A : P.XtMK.Adversary) (O : PM.XtMK.CCA_Oracle) = {
  proc guess(pk : PM.xpkey, c : PM.xctxt, k : key) : bool = {
    var b;
    b <@ A(SwapO(O)).guess((pk.`2, pk.`1), (c.`2, c.`1, c.`4, c.`3), k);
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

(* the IND-CCA experiment of XtM against A is that of its mirror image
   against Swap(A) *)
local equiv swap_equiv :
  P.XtMK.INDCCA(P.XtM(K1, K2), A).main ~ PM.XtMK.INDCCA(PM.XtM(K2, K1), Swap(A)).main :
  ={b, glob A, glob K1, glob K2} ==> ={res}.
proof.
proc; inline *.
swap{2} 2 -1; swap{2} 6 -1.
wp.
call (_: P.XtMK.OCCA.sk{1} = (PM.XtMK.OCCA.sk{2}.`2, PM.XtMK.OCCA.sk{2}.`1)
         /\ P.XtMK.OCCA.cs{1} = (PM.XtMK.OCCA.cs{2}.`2, PM.XtMK.OCCA.cs{2}.`1,
                                 PM.XtMK.OCCA.cs{2}.`4, PM.XtMK.OCCA.cs{2}.`3)).
+ proc; inline *; auto => /> &2.
  rewrite /P.xtm_decaps /PM.xtm_decaps /P.ver /PM.ver /=.
  by case: (c{2}) => c1 c2 t1 t2 /=; case: (PM.XtMK.OCCA.cs{2}) => a1 a2 a3 a4 /=; smt(xorC).
wp; rnd; wp; call (_: true); call (_: true); wp; call (_: true); call (_: true).
by auto => />; smt(xorC).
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
  <= 2%r * ( Pr[P.KEM1.CorrectnessError(K1).main() @ &m : res]
           + Pr[P.KEM2.CorrectnessError(K2).main() @ &m : res]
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
rewrite (indcca2_swap (PM.B1(K1, PM.RandK(Swap(A)))) true).
by rewrite (RField.addrC Pr[P.KEM2.CorrectnessError(K2).main() @ &m : res]).
qed.

(* Theorem 1 of the paper: B1 and B2 are the better of the two reductions
   to KEM1 (resp. KEM2), and B3 the best of the four reductions to the MAC *)
lemma theorem1 &m :
  `| Pr[P.XtMK.INDCCA(P.XtM(K1, K2), A).main(false) @ &m : res]
     - Pr[P.XtMK.INDCCA(P.XtM(K1, K2), A).main(true) @ &m : res] |
  <= 2%r * ( Pr[P.KEM1.CorrectnessError(K1).main() @ &m : res]
           + Pr[P.KEM2.CorrectnessError(K2).main() @ &m : res]
           + minr
               (maxr `| Pr[P.KEM1.INDCCA(K1, P.B1(K2, A)).main(false) @ &m : res]
                        - Pr[P.KEM1.INDCCA(K1, P.B1(K2, A)).main(true) @ &m : res] |
                     `| Pr[P.KEM1.INDCCA(K1, P.B1(K2, P.RandK(A))).main(false) @ &m : res]
                        - Pr[P.KEM1.INDCCA(K1, P.B1(K2, P.RandK(A))).main(true) @ &m : res] |)
               (maxr `| Pr[P.KEM2.INDCCA(K2, PM.B1(K1, Swap(A))).main(false) @ &m : res]
                        - Pr[P.KEM2.INDCCA(K2, PM.B1(K1, Swap(A))).main(true) @ &m : res] |
                     `| Pr[P.KEM2.INDCCA(K2, PM.B1(K1, PM.RandK(Swap(A)))).main(false) @ &m : res]
                        - Pr[P.KEM2.INDCCA(K2, PM.B1(K1, PM.RandK(Swap(A)))).main(true) @ &m : res] |)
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
