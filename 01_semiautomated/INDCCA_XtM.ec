(* A first attempt where we write everything,
   later we will attempt to use the built-in notions for KEMs and MACs. *)

require import AllCore Distr DProd.
require INDCCA_KEM OTSUFCMA_MAC.

(* Types *)
type pkey1, skey1, pkey2, skey2, ctxt1, ctxt2, mkey, tag, key.

(* Sampling random shared keys. The KEM's shared key factors as an
   independent uniform MAC-key half (dmkey) and an independent uniform
   session-key half (dkey) -- this matches the "canonical MAC" assumption
   below that the MAC's own keygen samples uniformly from dmkey too. *)
op [lossless full uniform] dmkey: mkey distr.
op [lossless full uniform] dkey: key distr.
op dkey_prod: (mkey * key) distr = dmkey `*` dkey.

lemma dkey_prod_ll : is_lossless dkey_prod.
proof. by rewrite /dkey_prod dprod_ll dmkey_ll dkey_ll. qed.

lemma dkey_prod_uni : is_uniform dkey_prod.
proof. by rewrite /dkey_prod; apply dprod_uni; [apply dmkey_uni | apply dkey_uni]. qed.

lemma dkey_prod_fu : is_full dkey_prod.
proof. by rewrite /dkey_prod dprod_fu dmkey_fu dkey_fu. qed.

(* One-time pad *)
op (+): key -> key -> key.
axiom addpA (x y z: key) : x + y + z = x + (y + z).
axiom addpC (x y: key) : x + y = y + x.
axiom addKp (x y: key) : x + x + y = y.

(* Instantiate the theory for the first KEM *)
clone import INDCCA_KEM as K1 with
  type pkey <- pkey1,
  type skey <- skey1,
  type key <- mkey * key,
  type ctxt <- ctxt1,
  op dkey <- dkey_prod,
  lemma dkey_ll <- dkey_prod_ll,
  lemma dkey_uni <- dkey_prod_uni,
  lemma dkey_fu <- dkey_prod_fu
proof *.

(* Instantiate the theory for the second KEM *)
clone import INDCCA_KEM as K2 with
  type pkey <- pkey2,
  type skey <- skey2,
  type key <- mkey * key,
  type ctxt <- ctxt2,
  op dkey <- dkey_prod,
  lemma dkey_ll <- dkey_prod_ll,
  lemma dkey_uni <- dkey_prod_uni,
  lemma dkey_fu <- dkey_prod_fu
proof *.

(* Instantiate the theory for the MAC *)
clone import OTSUFCMA_MAC as M with
  type key <- mkey,
  type msg <- ctxt1 * ctxt2,
  type tag <- tag
proof *.

(* Instantiate the theory for the combined KEM *)
clone import INDCCA_KEM as XtM with
  type pkey <- pkey1 * pkey2,
  type skey <- skey1 * skey2,
  type key <- key,
  type ctxt <- ctxt1 * ctxt2 * tag * tag,
  op dkey <- dkey,
  lemma dkey_ll <- dkey_ll,
  lemma dkey_uni <- dkey_uni,
  lemma dkey_fu <- dkey_fu
proof *.

(* The XOR_then_MAC KEM combiner construction *)
module XOR_then_MAC (KEM1: K1.KEM) (KEM2: K2.KEM) (MAC: M.MAC): XtM.KEM = {
  proc keygen(): (pkey1 * pkey2) * (skey1 * skey2) = {
    var pk1: pkey1;
    var sk1: skey1;
    var pk2: pkey2;
    var sk2: skey2;
    (pk1, sk1) <@ KEM1.keygen();
    (pk2, sk2) <@ KEM2.keygen();
    return ((pk1, pk2), (sk1, sk2));
  }

  proc encaps(pk: pkey1 * pkey2): (ctxt1 * ctxt2 * tag * tag) * key = {
    var pk1: pkey1;
    var pk2: pkey2;
    var c1: ctxt1;
    var c2: ctxt2;
    var t1, t2: tag;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2, k: key;
    (pk1, pk2) <- pk;
    (c1, ek1) <@ KEM1.encaps(pk1);
    (c2, ek2) <@ KEM2.encaps(pk2);
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    t1 <@ MAC.auth(mk1, (c1, c2));
    t2 <@ MAC.auth(mk2, (c1, c2));
    return ((c1, c2, t1, t2), k1 + k2);
  }

  proc decaps(sk: skey1 * skey2, c: (ctxt1 * ctxt2 * tag * tag)): key option = {
    var sk1: skey1;
    var sk2: skey2;
    var c1: ctxt1;
    var c2: ctxt2;
    var t1, t2: tag;
    var dk1, dk2: (mkey * key) option;
    var mk1, mk2: mkey;
    var verify1, verify2: bool;
    var k1, k2: key;
    var k: key option;
    k <- None;
    (sk1, sk2) <- sk;
    (c1, c2, t1, t2) <- c;
    dk1 <@ KEM1.decaps(sk1, c1);
    if (dk1 <> None) {
      (mk1, k1) <- oget dk1;
      dk2 <@ KEM2.decaps(sk2, c2);
      if (dk2 <> None) {
        (mk2, k2) <- oget dk2;
        verify1 <@ MAC.verify(mk1, (c1, c2), t1);
        verify2 <@ MAC.verify(mk2, (c1, c2), t2);
        if (verify1 /\ verify2) {
          k <- Some (k1 + k2);
        }
      }
    }
    return k;
  }
}.

section.

(* Instantiate the schemes *)
declare module E_KEM1 <: K1.KEM
  { -INDCCA_Oracles_default, -K1.INDCCA_Oracles_default, -K2.INDCCA_Oracles_default,
    -OTSUFCMAM_Oracles_Real, -OTSUFCMAM_Oracles_Ideal, -OTSUFCMAM_Bad }.
declare module E_KEM2 <: K2.KEM
  { -E_KEM1, -INDCCA_Oracles_default, -K1.INDCCA_Oracles_default, -K2.INDCCA_Oracles_default,
    -OTSUFCMAM_Oracles_Real, -OTSUFCMAM_Oracles_Ideal, -OTSUFCMAM_Bad }.
declare module E_MAC <: M.MAC
  { -E_KEM1, -E_KEM2, -INDCCA_Oracles_default, -K1.INDCCA_Oracles_default, -K2.INDCCA_Oracles_default,
    -OTSUFCMAM_Oracles_Real, -OTSUFCMAM_Oracles_Ideal, -OTSUFCMAM_Bad }.
module E_XtM = XOR_then_MAC(E_KEM1, E_KEM2, E_MAC).
declare module A <: XtM.INDCCA_Adv
  { -E_KEM1, -E_KEM2, -E_MAC, -INDCCA_Oracles_default, -K1.INDCCA_Oracles_default,
    -K2.INDCCA_Oracles_default, -OTSUFCMAM_Oracles_Real, -OTSUFCMAM_Oracles_Ideal,
    -OTSUFCMAM_Bad }.

(* We assume that both KEM1 and KEM2 decapsulation are deterministic. *)
declare op decaps1 : skey1 -> ctxt1 -> (mkey * key) option.
declare axiom decaps1_det (sk : skey1) (c : ctxt1) :
  hoare[E_KEM1.decaps : arg = (sk, c) ==> res = decaps1 sk c].

declare op decaps2 : skey2 -> ctxt2 -> (mkey * key) option.
declare axiom decaps2_det (sk : skey2) (c : ctxt2) :
  hoare[E_KEM2.decaps : arg = (sk, c) ==> res = decaps2 sk c].

(* We assume that the MAC is canonical: authentication is deterministic,
   and verification accepts exactly the recomputed tag (so there is a
   unique accepted tag per key/message pair). *)
declare op mac_auth : mkey -> ctxt1 * ctxt2 -> tag.
declare axiom mac_auth_det (k : mkey) (m : ctxt1 * ctxt2) :
  hoare[E_MAC.auth : arg = (k, m) ==> res = mac_auth k m].
declare axiom mac_verify_canonical (k : mkey) (m : ctxt1 * ctxt2) (t : tag) :
  hoare[E_MAC.verify : arg = (k, m, t) ==> res = (t = mac_auth k m)].
(* Canonical also means keygen/verify have no side effect on E_MAC's
   internal state beyond producing their (pure) result: keygen simply
   samples uniformly from the keyspace, and verify is a pure predicate. *)
declare axiom E_MAC_keygen_uni (x : mkey) :
  phoare[E_MAC.keygen : true ==> res = x] = (mu1 dmkey x).
declare axiom E_MAC_keygen_glob (ge : glob E_MAC) :
  hoare[E_MAC.keygen : (glob E_MAC) = ge ==> (glob E_MAC) = ge].
declare axiom E_MAC_verify_glob (ge : glob E_MAC) :
  hoare[E_MAC.verify : (glob E_MAC) = ge ==> (glob E_MAC) = ge].

(* Termination assumptions: the schemes' subroutines are lossless. *)
declare axiom E_KEM1_decaps_ll : islossless E_KEM1.decaps.
declare axiom E_KEM2_decaps_ll : islossless E_KEM2.decaps.
declare axiom E_MAC_verify_ll : islossless E_MAC.verify.
declare axiom E_KEM1_keygen_ll : islossless E_KEM1.keygen.
declare axiom E_KEM1_encaps_ll : islossless E_KEM1.encaps.
declare axiom E_KEM2_keygen_ll : islossless E_KEM2.keygen.
declare axiom E_KEM2_encaps_ll : islossless E_KEM2.encaps.
declare axiom E_MAC_auth_ll : islossless E_MAC.auth.
declare axiom E_MAC_keygen_ll : islossless E_MAC.keygen.

(* The adversary is PPT, hence terminates whenever its oracle does. *)
declare axiom A_ll (O <: XtM.INDCCA_Oracles{-A}) :
  islossless O.decaps => islossless A(O).distinguish.

(* XtM.INDCCA_Real, inlined. *)
local module Game0 = {
  var sk: skey1 * skey2
  var c_star: ctxt1 * ctxt2 * tag * tag

  module Challenger: XtM.INDCCA_Oracles = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag) = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> c_star) {
        (c1, c2, t1, t2) <- c;
        dk1 <@ E_KEM1.decaps(sk.`1, c1);
        if (dk1 <> None) {
          (mk1, k1) <- oget dk1;
          dk2 <@ E_KEM2.decaps(sk.`2, c2);
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1 + k2);
            }
          }
        }
      }
      return k;
    }
  }

  proc run(): bool = {
    var sk1: skey1;
    var sk2: skey2;
    var pk1: pkey1;
    var pk2: pkey2;
    var pk: pkey1 * pkey2;
    var c1: ctxt1;
    var c2: ctxt2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var t1, t2: tag;
    var k1, k2, k: key;
    var b: bool;
    
    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    pk <- (pk1, pk2);
    sk <- (sk1, sk2);
    (c1, ek1) <@ E_KEM1.encaps(pk1);
    (c2, ek2) <@ E_KEM2.encaps(pk2);
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    k <- k1 + k2;
    t1 <@ E_MAC.auth(mk1, (c1, c2));
    t2 <@ E_MAC.auth(mk2, (c1, c2));
    c_star <- (c1, c2, t1, t2);
    b <@ A(Challenger).distinguish(pk, k, c_star);
    return b;
  }
}.

(* Prove that Game0 is equivalent to the Real game. *)
local lemma EqPr_Real_Game0 &m:
  Pr[XtM.INDCCA_Real(E_XtM, A).run() @ &m : res]
  = Pr[Game0.run() @ &m : res].
proof.
  byequiv => //.
  proc.
  call (: ={glob E_KEM1, glob E_KEM2, glob E_MAC}
          /\ INDCCA_Real.O.sk{1} = Game0.sk{2}
          /\ INDCCA_Real.O.c_star{1} = Game0.c_star{2}).
  + proc; inline *.
    sp.
    if => //.
    wp; sp.
    seq 1 1 : (#pre /\ ={dk1}).
    + call (: true).
      by auto.
    if => //.
    sp.
    seq 1 1 : (#pre /\ ={dk2}).
    + call (: true).
      by auto.
    if => //.
    sp.
    seq 2 2 : (#pre /\ ={verify1, verify2}).
    + do 2! call (: true).
      skip => />.
      smt().
    if => //.
    wp.
    skip => />.
    smt().
  inline *.
  do! (wp; call (: true)).
  by auto.
qed.

local module Game1_1 = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek1_star: (mkey * key)

  module Challenger = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag) = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        dk1 <@ E_KEM1.decaps(sk1, c1);
        if (c1 = c1_star) { (* changed *)
          dk1 <- Some ek1_star;
        }
        if (dk1 <> None) {
          (mk1, k1) <- oget dk1;

          dk2 <@ E_KEM2.decaps(sk2, c2);
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1 + k2);
            }
          }
        }
      }
      return k;
    }
  }

  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2: key;
    var b: bool;
    
    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (c2_star, ek2) <@ E_KEM2.encaps(pk2);
    ek1_star <- ek1;
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    b <@ A(Challenger).distinguish((pk1, pk2), k1 + k2, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

local module Game1_2 = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek1_star: (mkey * key)
  var ek2_star: (mkey * key)

  module Challenger = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag) = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        dk1 <@ E_KEM1.decaps(sk1, c1);
        if (c1 = c1_star) {
          dk1 <- Some ek1_star;
        }
        if (dk1 <> None) {
          (mk1, k1) <- oget dk1;

          dk2 <@ E_KEM2.decaps(sk2, c2);
          if (c2 = c2_star) { (* changed *)
            dk2 <- Some ek2_star;
          }
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1 + k2);
            }
          }
        }
      }
      return k;
    }
  }

  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2: key;
    var b: bool;
    
    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (c2_star, ek2) <@ E_KEM2.encaps(pk2);
    ek1_star <- ek1;
    ek2_star <- ek2; (* changed *)
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    b <@ A(Challenger).distinguish((pk1, pk2), k1 + k2, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

local module Game2 = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek1_star: (mkey * key)
  var ek2_star: (mkey * key)

  module Challenger = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag) = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        dk1 <@ E_KEM1.decaps(sk1, c1);
        if (c1 = c1_star) {
          dk1 <- Some ek1_star;
        }
        if (dk1 <> None) {
          (mk1, k1) <- oget dk1;

          dk2 <@ E_KEM2.decaps(sk2, c2);
          if (c2 = c2_star) {
            dk2 <- Some ek2_star;
          }
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1 + k2);
            }
          }
        }
      }
      return k;
    }
  }

  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2: key;
    var b: bool;
    
    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (c2_star, ek2) <@ E_KEM2.encaps(pk2);
    ek1 <$ dkey_prod; (* changed *)
    ek1_star <- ek1;
    ek2_star <- ek2;
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    b <@ A(Challenger).distinguish((pk1, pk2), k1 + k2, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

local module Game3 = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek1_star: (mkey * key)
  var ek2_star: (mkey * key)

  module Challenger = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag) = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        if (c1 <> c1_star) { (* changed *)
          dk1 <@ E_KEM1.decaps(sk1, c1);
          if (c1 = c1_star) {
            dk1 <- Some ek1_star;
          }
          if (dk1 <> None) {
            (mk1, k1) <- oget dk1;

            dk2 <@ E_KEM2.decaps(sk2, c2);
            if (c2 = c2_star) {
              dk2 <- Some ek2_star;
            }
            if (dk2 <> None) {
              (mk2, k2) <- oget dk2;
              verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
              verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
              if (verify1 /\ verify2) {
                k <- Some (k1 + k2);
              }
            }
          }
        }
      }
      return k;
    }
  }

  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2: key;
    var b: bool;
    
    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (c2_star, ek2) <@ E_KEM2.encaps(pk2);
    ek1 <$ dkey_prod;
    ek1_star <- ek1;
    ek2_star <- ek2;
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    b <@ A(Challenger).distinguish((pk1, pk2), k1 + k2, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

(* XtM.INDCCA_Random, inlined. *)
local module Game0R = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag

  module Challenger = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag) = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        dk1 <@ E_KEM1.decaps(sk1, c1);
        if (dk1 <> None) {
          (mk1, k1) <- oget dk1;
          dk2 <@ E_KEM2.decaps(sk2, c2);
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1 + k2);
            }
          }
        }
      }
      return k;
    }
  }

  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2, k: key;
    var b: bool;
    
    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (c2_star, ek2) <@ E_KEM2.encaps(pk2);
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    k <$ dkey;
    b <@ A(Challenger).distinguish((pk1, pk2), k, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

(* --- Hop 3->4 detour: "R" variants of Game1_1/Game1_2/Game2/Game3, where
   the adversary is handed an independently random combined key from the
   start (k <$ dkey) instead of k1+k2. Everything else (decaps behaviour,
   MAC-key sourcing) is unchanged from the corresponding non-R game.

   Game0R is "Game0 with a random key": its decaps is unconditional/real
   (matching Game0's -- and, not coincidentally, XtM.INDCCA_Random's own
   definition), and its run() differs from Game0's only by this same
   k1+k2 -> k<$dkey swap.

   The chain is Real=Game0 -> Game1_1 -> Game1_2 -> Game2 -> Game3 = Game3R
   -> Game2R -> Game1_2R -> Game1_1R -> Game0R = Random. Only the "="
   step (Game3 = Game3R) is free: Game3's decaps hardwires k<-None for
   *any* c1=c1_star query, so the challenge's k1 (part of the
   dkey_prod-resampled ek1_star) is never touched by decaps at all -- its
   only remaining use is the k1+k2 handed to A, making the k1+k2 -> k<$dkey
   swap a pure rnd/bijection fact. This does NOT hold one hop earlier: in
   Game2, a c1=c1_star query that happens to pass a real verify1 (using
   this same k1's paired mk1) returns k1+k2_query, directly leaking k1 --
   exactly the forgery event Bound_Game2_Game3's MAC-OTSUFCMA bound
   charges for. So every other R-hop (Game3R->Game2R->Game1_2R->Game1_1R
   ->Game0R) needs its own dedicated reduction (mirroring the
   corresponding non-R hop, but via a key-independent variant of that
   hop's reduction module), not a free swap. --- *)

local module Game1_1R = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek1_star: (mkey * key)

  module Challenger = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag) = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        dk1 <@ E_KEM1.decaps(sk1, c1);
        if (c1 = c1_star) {
          dk1 <- Some ek1_star;
        }
        if (dk1 <> None) {
          (mk1, k1) <- oget dk1;

          dk2 <@ E_KEM2.decaps(sk2, c2);
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1 + k2);
            }
          }
        }
      }
      return k;
    }
  }

  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2, k: key;
    var b: bool;

    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (c2_star, ek2) <@ E_KEM2.encaps(pk2);
    ek1_star <- ek1;
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    k <$ dkey;
    b <@ A(Challenger).distinguish((pk1, pk2), k, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

local module Game1_2R = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek1_star: (mkey * key)
  var ek2_star: (mkey * key)

  module Challenger = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag) = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        dk1 <@ E_KEM1.decaps(sk1, c1);
        if (c1 = c1_star) {
          dk1 <- Some ek1_star;
        }
        if (dk1 <> None) {
          (mk1, k1) <- oget dk1;

          dk2 <@ E_KEM2.decaps(sk2, c2);
          if (c2 = c2_star) {
            dk2 <- Some ek2_star;
          }
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1 + k2);
            }
          }
        }
      }
      return k;
    }
  }

  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2, k: key;
    var b: bool;

    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (c2_star, ek2) <@ E_KEM2.encaps(pk2);
    ek1_star <- ek1;
    ek2_star <- ek2;
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    k <$ dkey;
    b <@ A(Challenger).distinguish((pk1, pk2), k, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

local module Game2R = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek1_star: (mkey * key)
  var ek2_star: (mkey * key)

  module Challenger = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag) = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        dk1 <@ E_KEM1.decaps(sk1, c1);
        if (c1 = c1_star) {
          dk1 <- Some ek1_star;
        }
        if (dk1 <> None) {
          (mk1, k1) <- oget dk1;

          dk2 <@ E_KEM2.decaps(sk2, c2);
          if (c2 = c2_star) {
            dk2 <- Some ek2_star;
          }
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1 + k2);
            }
          }
        }
      }
      return k;
    }
  }

  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2, k: key;
    var b: bool;

    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (c2_star, ek2) <@ E_KEM2.encaps(pk2);
    ek1 <$ dkey_prod;
    ek1_star <- ek1;
    ek2_star <- ek2;
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    k <$ dkey;
    b <@ A(Challenger).distinguish((pk1, pk2), k, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

local module Game3R = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek1_star: (mkey * key)
  var ek2_star: (mkey * key)

  module Challenger = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag) = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        if (c1 <> c1_star) {
          dk1 <@ E_KEM1.decaps(sk1, c1);
          if (c1 = c1_star) {
            dk1 <- Some ek1_star;
          }
          if (dk1 <> None) {
            (mk1, k1) <- oget dk1;

            dk2 <@ E_KEM2.decaps(sk2, c2);
            if (c2 = c2_star) {
              dk2 <- Some ek2_star;
            }
            if (dk2 <> None) {
              (mk2, k2) <- oget dk2;
              verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
              verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
              if (verify1 /\ verify2) {
                k <- Some (k1 + k2);
              }
            }
          }
        }
      }
      return k;
    }
  }

  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2, k: key;
    var b: bool;

    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (c2_star, ek2) <@ E_KEM2.encaps(pk2);
    ek1 <$ dkey_prod;
    ek1_star <- ek1;
    ek2_star <- ek2;
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    k <$ dkey;
    b <@ A(Challenger).distinguish((pk1, pk2), k, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

(* --- Lemma 2 (bound via KEM2's IND-CCA security): mirrors of Game2/Game3
   and Game2R/Game3R with KEM1 and KEM2's roles swapped -- ek2 (not ek1) is
   resampled, and Game3K/Game3KR's Challenger rejects on c2=c2_star (not
   c1=c1_star). Game0/Game1_1/Game1_2 (and their R variants) are shared
   with Lemma 1 unchanged, since those hops only use correctness of both
   KEMs, not IND-CCA security of either. *)
local module Game2K = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek1_star: (mkey * key)
  var ek2_star: (mkey * key)

  module Challenger = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag) = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        dk1 <@ E_KEM1.decaps(sk1, c1);
        if (c1 = c1_star) {
          dk1 <- Some ek1_star;
        }
        if (dk1 <> None) {
          (mk1, k1) <- oget dk1;

          dk2 <@ E_KEM2.decaps(sk2, c2);
          if (c2 = c2_star) {
            dk2 <- Some ek2_star;
          }
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1 + k2);
            }
          }
        }
      }
      return k;
    }
  }

  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2: key;
    var b: bool;

    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (c2_star, ek2) <@ E_KEM2.encaps(pk2);
    ek2 <$ dkey_prod; (* changed *)
    ek1_star <- ek1;
    ek2_star <- ek2;
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    b <@ A(Challenger).distinguish((pk1, pk2), k1 + k2, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

local module Game3K = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek1_star: (mkey * key)
  var ek2_star: (mkey * key)

  module Challenger = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag) = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        if (c2 <> c2_star) { (* changed *)
          dk1 <@ E_KEM1.decaps(sk1, c1);
          if (c1 = c1_star) {
            dk1 <- Some ek1_star;
          }
          if (dk1 <> None) {
            (mk1, k1) <- oget dk1;

            dk2 <@ E_KEM2.decaps(sk2, c2);
            if (c2 = c2_star) {
              dk2 <- Some ek2_star;
            }
            if (dk2 <> None) {
              (mk2, k2) <- oget dk2;
              verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
              verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
              if (verify1 /\ verify2) {
                k <- Some (k1 + k2);
              }
            }
          }
        }
      }
      return k;
    }
  }

  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2: key;
    var b: bool;

    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (c2_star, ek2) <@ E_KEM2.encaps(pk2);
    ek2 <$ dkey_prod;
    ek1_star <- ek1;
    ek2_star <- ek2;
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    b <@ A(Challenger).distinguish((pk1, pk2), k1 + k2, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

local module Game2KR = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek1_star: (mkey * key)
  var ek2_star: (mkey * key)

  module Challenger = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag) = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        dk1 <@ E_KEM1.decaps(sk1, c1);
        if (c1 = c1_star) {
          dk1 <- Some ek1_star;
        }
        if (dk1 <> None) {
          (mk1, k1) <- oget dk1;

          dk2 <@ E_KEM2.decaps(sk2, c2);
          if (c2 = c2_star) {
            dk2 <- Some ek2_star;
          }
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1 + k2);
            }
          }
        }
      }
      return k;
    }
  }

  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2, k: key;
    var b: bool;

    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (c2_star, ek2) <@ E_KEM2.encaps(pk2);
    ek2 <$ dkey_prod;
    ek1_star <- ek1;
    ek2_star <- ek2;
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    k <$ dkey;
    b <@ A(Challenger).distinguish((pk1, pk2), k, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

local module Game3KR = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek1_star: (mkey * key)
  var ek2_star: (mkey * key)

  module Challenger = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag) = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        if (c2 <> c2_star) {
          dk1 <@ E_KEM1.decaps(sk1, c1);
          if (c1 = c1_star) {
            dk1 <- Some ek1_star;
          }
          if (dk1 <> None) {
            (mk1, k1) <- oget dk1;

            dk2 <@ E_KEM2.decaps(sk2, c2);
            if (c2 = c2_star) {
              dk2 <- Some ek2_star;
            }
            if (dk2 <> None) {
              (mk2, k2) <- oget dk2;
              verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
              verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
              if (verify1 /\ verify2) {
                k <- Some (k1 + k2);
              }
            }
          }
        }
      }
      return k;
    }
  }

  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2, k: key;
    var b: bool;

    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (c2_star, ek2) <@ E_KEM2.encaps(pk2);
    ek2 <$ dkey_prod;
    ek1_star <- ek1;
    ek2_star <- ek2;
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    k <$ dkey;
    b <@ A(Challenger).distinguish((pk1, pk2), k, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

(* --- Lemma 1 (bound via KEM1's IND-CCA security): hop-by-hop chain --- *)

local lemma decaps1_phoare (sk : skey1) (c : ctxt1) :
  phoare[E_KEM1.decaps : arg = (sk, c) ==> res = decaps1 sk c] = 1%r.
proof.
  by conseq E_KEM1_decaps_ll (decaps1_det sk c) => //.
qed.

local lemma decaps1_eq (sk : skey1) (c : ctxt1) :
  equiv[E_KEM1.decaps ~ E_KEM1.decaps :
    arg{1} = (sk, c) /\ arg{2} = (sk, c) ==>
    res{1} = res{2} /\ res{1} = decaps1 sk c].
proof.
  proc*.
  call{1} (decaps1_phoare sk c).
  call{2} (decaps1_phoare sk c).
  by skip => /> /#.
qed.

local lemma Challenger_decaps_ll: islossless Game1_1.Challenger.decaps.
proof.
  proc.
  islossless.
  apply E_MAC_verify_ll.
  apply E_MAC_verify_ll.
  apply E_KEM2_decaps_ll.
  apply E_KEM1_decaps_ll.
qed.

local lemma Eq_bad_correctness:
  equiv[Game1_1.run ~ K1.Correctness(E_KEM1).run :
    ={glob E_KEM1} ==>
    res{2} = (decaps1 Game1_1.sk1{1} Game1_1.c1_star{1} =
              Some Game1_1.ek1_star{1})].
proof.
  proc.
  seq 4 2 : (={glob E_KEM1} /\
    Game1_1.sk1{1} = sk{2} /\ Game1_1.c1_star{1} = c{2} /\ ek1{1} = ek{2}).
  call{1} (: true ==> true).
  apply E_KEM2_encaps_ll.
  call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
  sim.
  call{1} (: true ==> true).
  apply E_KEM2_keygen_ll.
  call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
  sim.
  by skip => /> /#.
  exlim sk{2}, c{2} => sk_ c_.
  call{2} (decaps1_phoare sk_ c_).
  call{1} (: true ==> true).
  apply (A_ll Game1_1.Challenger).
  apply Challenger_decaps_ll.
  call{1} (: true ==> true).
  apply E_MAC_auth_ll.
  call{1} (: true ==> true).
  apply E_MAC_auth_ll.
  wp 0 0.
  by skip => /> /#.
qed.

local lemma Eq_Game0_Game1_1:
  equiv[Game0.run ~ Game1_1.run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==>
    (decaps1 Game1_1.sk1{2} Game1_1.c1_star{2} =
     Some Game1_1.ek1_star{2}) => ={res}].
proof.
  proc.
  seq 12 9 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    pk{1} = (pk1{2}, pk2{2}) /\
    k{1} = k1{2} + k2{2} /\
    Game0.sk{1} = (Game1_1.sk1{2}, Game1_1.sk2{2}) /\
    Game0.c_star{1} = (Game1_1.c1_star{2}, Game1_1.c2_star{2},
                       Game1_1.t1_star{2}, Game1_1.t2_star{2})).
  + wp.
    call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
    + sim.
    call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
    + sim.
    wp.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
    + sim.
    wp.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
    + sim.
    by skip => /> /#.
  case (decaps1 Game1_1.sk1{2} Game1_1.c1_star{2} = Some Game1_1.ek1_star{2}).
  + conseq (: _ ==> ={b}) => //.
    call (: (glob E_KEM2){1} = (glob E_KEM2){2} /\
      (glob E_MAC){1} = (glob E_MAC){2} /\
      Game0.sk{1} = (Game1_1.sk1{2}, Game1_1.sk2{2}) /\
      Game0.c_star{1} = (Game1_1.c1_star{2}, Game1_1.c2_star{2},
                         Game1_1.t1_star{2}, Game1_1.t2_star{2}) /\
      decaps1 Game1_1.sk1{2} Game1_1.c1_star{2} = Some Game1_1.ek1_star{2}).
    + proc; inline *.
      sp.
      if => //.
      wp; sp.
      seq 1 1 : (#pre /\ ={dk1} /\ dk1{2} = decaps1 Game1_1.sk1{2} c1{2}).
      + exlim Game1_1.sk1{2}, c1{2} => sk1_ c1_.
        call (decaps1_eq sk1_ c1_).
        by skip => /> /#.
      case (c1{2} = Game1_1.c1_star{2}).
      + rcondt{2} 1.
        + by move=> &m; skip => /> /#.
        seq 0 1 : (#pre /\ dk1{2} = Some Game1_1.ek1_star{2}).
        + by wp; skip => /> /#.
        if => //.
        wp; sp.
        seq 1 1 : (#pre /\ ={dk2}).
        + call (: true).
          by auto.
        if => //.
        sp.
        seq 2 2 : (#pre /\ ={verify1, verify2}).
        + do 2! call (: true).
          skip => />.
          smt().
        if => //.
        wp.
        skip => />.
        smt().
      rcondf{2} 1.
      + by move=> &m; skip => /> /#.
      if => //.
      wp; sp.
      seq 1 1 : (#pre /\ ={dk2}).
      + call (: true).
        by auto.
      if => //.
      sp.
      seq 2 2 : (#pre /\ ={verify1, verify2}).
      + do 2! call (: true).
        skip => />.
        smt().
      if => //.
      wp.
      skip => />.
      smt().
    skip.
    smt().
  conseq (: true ==> true) => //.
  call{1} (: true ==> true).
  + apply (A_ll Game0.Challenger).
    islossless.
    + apply E_MAC_verify_ll.
    + apply E_MAC_verify_ll.
    + apply E_KEM2_decaps_ll.
    apply E_KEM1_decaps_ll.
  call{2} (: true ==> true).
  + apply (A_ll Game1_1.Challenger).
    apply Challenger_decaps_ll.
  by skip.
qed.

local lemma Bound_Game0_Game1_1 &m:
  `| Pr[Game0.run() @ &m : res] - Pr[Game1_1.run() @ &m : res] |
  <= Pr[K1.Correctness(E_KEM1).run() @ &m : !res].
proof.
  have hb : Pr[Game1_1.run() @ &m :
    !(decaps1 Game1_1.sk1 Game1_1.c1_star = Some Game1_1.ek1_star)] =
    Pr[K1.Correctness(E_KEM1).run() @ &m : !res].
  + byequiv Eq_bad_correctness => //.
  have h1 : Pr[Game0.run() @ &m : res] <=
    Pr[Game1_1.run() @ &m : res] +
    Pr[Game1_1.run() @ &m :
       decaps1 Game1_1.sk1 Game1_1.c1_star <> Some Game1_1.ek1_star].
  + have hle : Pr[Game0.run() @ &m : res] <=
      Pr[Game1_1.run() @ &m :
         res \/ decaps1 Game1_1.sk1 Game1_1.c1_star <> Some Game1_1.ek1_star].
    + byequiv Eq_Game0_Game1_1 => //.
      smt().
    have hunion : Pr[Game1_1.run() @ &m :
      res \/ decaps1 Game1_1.sk1 Game1_1.c1_star <> Some Game1_1.ek1_star] <=
      Pr[Game1_1.run() @ &m : res] +
      Pr[Game1_1.run() @ &m :
         decaps1 Game1_1.sk1 Game1_1.c1_star <> Some Game1_1.ek1_star].
    + rewrite Pr[mu_or].
      smt(ge0_mu).
    smt().
  have h2 : Pr[Game1_1.run() @ &m : res] <=
    Pr[Game0.run() @ &m : res] +
    Pr[Game1_1.run() @ &m :
       decaps1 Game1_1.sk1 Game1_1.c1_star <> Some Game1_1.ek1_star].
  + have hsym : equiv[Game1_1.run ~ Game0.run :
      ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==>
      (decaps1 Game1_1.sk1{1} Game1_1.c1_star{1} =
       Some Game1_1.ek1_star{1}) => ={res}].
    + symmetry.
      conseq Eq_Game0_Game1_1 => /#.
    have h2a : Pr[Game1_1.run() @ &m :
      res /\ decaps1 Game1_1.sk1 Game1_1.c1_star = Some Game1_1.ek1_star] <=
      Pr[Game0.run() @ &m : res].
    + byequiv hsym => //.
      smt().
    have hsplit : Pr[Game1_1.run() @ &m : res] <=
      Pr[Game1_1.run() @ &m :
         res /\ decaps1 Game1_1.sk1 Game1_1.c1_star = Some Game1_1.ek1_star] +
      Pr[Game1_1.run() @ &m :
         decaps1 Game1_1.sk1 Game1_1.c1_star <> Some Game1_1.ek1_star].
    + have hstep : Pr[Game1_1.run() @ &m : res] <=
        Pr[Game1_1.run() @ &m :
           (res /\
            decaps1 Game1_1.sk1 Game1_1.c1_star = Some Game1_1.ek1_star) \/
           decaps1 Game1_1.sk1 Game1_1.c1_star <> Some Game1_1.ek1_star].
      + rewrite Pr[mu_sub].
        smt().
        trivial.
      have hmu : Pr[Game1_1.run() @ &m :
        res /\ decaps1 Game1_1.sk1 Game1_1.c1_star = Some Game1_1.ek1_star \/
        decaps1 Game1_1.sk1 Game1_1.c1_star <> Some Game1_1.ek1_star] <=
        Pr[Game1_1.run() @ &m :
           res /\ decaps1 Game1_1.sk1 Game1_1.c1_star = Some Game1_1.ek1_star] +
        Pr[Game1_1.run() @ &m :
           decaps1 Game1_1.sk1 Game1_1.c1_star <> Some Game1_1.ek1_star].
      + rewrite Pr[mu_or].
        smt(ge0_mu).
      smt().
    smt().
  smt().
qed.

local lemma decaps2_phoare (sk : skey2) (c : ctxt2) :
  phoare[E_KEM2.decaps : arg = (sk, c) ==> res = decaps2 sk c] = 1%r.
proof.
  by conseq E_KEM2_decaps_ll (decaps2_det sk c) => //.
qed.

local lemma decaps2_eq (sk : skey2) (c : ctxt2) :
  equiv[E_KEM2.decaps ~ E_KEM2.decaps :
    arg{1} = (sk, c) /\ arg{2} = (sk, c) ==>
    res{1} = res{2} /\ res{1} = decaps2 sk c].
proof.
  proc*.
  call{1} (decaps2_phoare sk c).
  call{2} (decaps2_phoare sk c).
  by skip => /> /#.
qed.

local lemma Challenger12_decaps_ll: islossless Game1_2.Challenger.decaps.
proof.
  proc.
  islossless.
  apply E_MAC_verify_ll.
  apply E_MAC_verify_ll.
  apply E_KEM2_decaps_ll.
  apply E_KEM1_decaps_ll.
qed.

local lemma Eq_bad_correctness2:
  equiv[Game1_2.run ~ K2.Correctness(E_KEM2).run :
    ={glob E_KEM2} ==>
    res{2} = (decaps2 Game1_2.sk2{1} Game1_2.c2_star{1} =
              Some Game1_2.ek2_star{1})].
proof.
  proc.
  seq 5 2 : (={glob E_KEM2} /\
    Game1_2.sk2{1} = sk{2} /\ Game1_2.c2_star{1} = c{2} /\ ek2{1} = ek{2}).
  + wp.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    call{1} (: true ==> true).
    + apply E_KEM1_encaps_ll.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    call{1} (: true ==> true).
    + apply E_KEM1_keygen_ll.
    by skip => /> /#.
  exlim sk{2}, c{2} => sk2_ c2_.
  call{2} (decaps2_phoare sk2_ c2_).
  call{1} (: true ==> true).
  + apply (A_ll Game1_2.Challenger).
    apply Challenger12_decaps_ll.
  call{1} (: true ==> true).
  + apply E_MAC_auth_ll.
  call{1} (: true ==> true).
  + apply E_MAC_auth_ll.
  wp 0 0.
  by skip => /> /#.
qed.

local lemma Eq_Game1_1_Game1_2:
  equiv[Game1_1.run ~ Game1_2.run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==>
    (decaps2 Game1_2.sk2{2} Game1_2.c2_star{2} =
     Some Game1_2.ek2_star{2}) => ={res}].
proof.
  proc.
  seq 9 10 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    pk1{1} = pk1{2} /\
    pk2{1} = pk2{2} /\
    k1{1} = k1{2} /\
    k2{1} = k2{2} /\
    Game1_1.sk1{1} = Game1_2.sk1{2} /\
    Game1_1.sk2{1} = Game1_2.sk2{2} /\
    Game1_1.c1_star{1} = Game1_2.c1_star{2} /\
    Game1_1.c2_star{1} = Game1_2.c2_star{2} /\
    Game1_1.ek1_star{1} = Game1_2.ek1_star{2} /\
    Game1_1.t1_star{1} = Game1_2.t1_star{2} /\
    Game1_1.t2_star{1} = Game1_2.t2_star{2}).
  + wp.
    call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
    + sim.
    call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
    + sim.
    wp.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
    + sim.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
    + sim.
    by skip => /> /#.
  case (decaps2 Game1_2.sk2{2} Game1_2.c2_star{2} = Some Game1_2.ek2_star{2}).
  + conseq (: _ ==> ={b}) => //.
    call (: (glob E_KEM1){1} = (glob E_KEM1){2} /\
      (glob E_MAC){1} = (glob E_MAC){2} /\
      Game1_1.sk1{1} = Game1_2.sk1{2} /\
      Game1_1.sk2{1} = Game1_2.sk2{2} /\
      Game1_1.c1_star{1} = Game1_2.c1_star{2} /\
      Game1_1.c2_star{1} = Game1_2.c2_star{2} /\
      Game1_1.ek1_star{1} = Game1_2.ek1_star{2} /\
      Game1_1.t1_star{1} = Game1_2.t1_star{2} /\
      Game1_1.t2_star{1} = Game1_2.t2_star{2} /\
      decaps2 Game1_2.sk2{2} Game1_2.c2_star{2} = Some Game1_2.ek2_star{2}).
    + proc; inline *.
      sp.
      if => //.
      wp; sp.
      seq 1 1 : (#pre /\ ={dk1}).
      + call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
        + sim.
        by skip => /> /#.
      if => //.
      wp.
      sp.
      if => //.
      wp; sp.
      seq 1 1 : (#pre /\ ={dk2} /\ dk2{2} = decaps2 Game1_2.sk2{2} c2{2}).
      + exlim Game1_2.sk2{2}, c2{2} => sk2_ c2_.
        call (decaps2_eq sk2_ c2_).
        by skip => /> /#.
      case (c2{2} = Game1_2.c2_star{2}).
      + rcondt{2} 1.
        + by move=> &m; skip => /> /#.
        seq 0 1 : (#pre /\ dk2{2} = Some Game1_2.ek2_star{2}).
        + by wp; skip => /> /#.
        if => //.
        wp; sp.
        seq 1 1 : (#pre /\ ={verify1}).
        + call (: true).
          skip => />.
          smt().
        call (: true).
        skip => />.
        smt().
      rcondf{2} 1.
      + by move=> &m; skip => /> /#.
      if => //.
      sp.
      seq 1 1 : (#pre /\ ={verify1}).
      + call (: true).
        skip => />.
        smt().
      seq 1 1 : (#pre /\ ={verify2}).
      + call (: true).
        skip => />.
        smt().
      if => //.
      wp.
      skip => />.
      smt().
    if => //.
    wp; sp.
    seq 1 1 : (#pre /\ ={dk2} /\ dk2{2} = decaps2 Game1_2.sk2{2} c2{2}).
    + exlim Game1_2.sk2{2}, c2{2} => sk2_ c2_.
      call (decaps2_eq sk2_ c2_).
      by skip => /> /#.
    case (c2{2} = Game1_2.c2_star{2}).
    + rcondt{2} 1.
      + by move=> &m; skip => /> /#.
      seq 0 1 : (#pre /\ dk2{2} = Some Game1_2.ek2_star{2}).
      + by wp; skip => /> /#.
      if => //.
      sp.
      seq 1 1 : (#pre /\ ={verify1}).
      + call (: true).
        skip => />.
        smt().
      seq 1 1 : (#pre /\ ={verify2}).
      + call (: true).
        skip => />.
        smt().
      if => //.
      wp.
      skip => />.
      smt().
    rcondf{2} 1.
    + by move=> &m; skip => /> /#.
    if => //.
    sp.
    seq 1 1 : (#pre /\ ={verify1}).
    + call (: true).
      skip => />.
      smt().
    seq 1 1 : (#pre /\ ={verify2}).
    + call (: true).
      skip => />.
      smt().
    if => //.
    wp.
    skip => />.
    smt().
    skip.
    smt().
  conseq (: true ==> true) => //.
  call{1} (: true ==> true).
  + apply (A_ll Game1_1.Challenger).
    islossless.
    + apply E_MAC_verify_ll.
    + apply E_MAC_verify_ll.
    + apply E_KEM2_decaps_ll.
    apply E_KEM1_decaps_ll.
  call{2} (: true ==> true).
  + apply (A_ll Game1_2.Challenger).
    apply Challenger12_decaps_ll.
  by skip.
qed.

local lemma Bound_Game1_1_Game1_2 &m:
  `| Pr[Game1_1.run() @ &m : res] - Pr[Game1_2.run() @ &m : res] |
  <= Pr[K2.Correctness(E_KEM2).run() @ &m : !res].
proof.
  have hb : Pr[Game1_2.run() @ &m :
    !(decaps2 Game1_2.sk2 Game1_2.c2_star = Some Game1_2.ek2_star)] =
    Pr[K2.Correctness(E_KEM2).run() @ &m : !res].
  + byequiv Eq_bad_correctness2 => //.
  have h1 : Pr[Game1_1.run() @ &m : res] <=
    Pr[Game1_2.run() @ &m : res] +
    Pr[Game1_2.run() @ &m :
       decaps2 Game1_2.sk2 Game1_2.c2_star <> Some Game1_2.ek2_star].
  + have hle : Pr[Game1_1.run() @ &m : res] <=
      Pr[Game1_2.run() @ &m :
         res \/ decaps2 Game1_2.sk2 Game1_2.c2_star <> Some Game1_2.ek2_star].
    + byequiv Eq_Game1_1_Game1_2 => //.
      smt().
    have hunion : Pr[Game1_2.run() @ &m :
      res \/ decaps2 Game1_2.sk2 Game1_2.c2_star <> Some Game1_2.ek2_star] <=
      Pr[Game1_2.run() @ &m : res] +
      Pr[Game1_2.run() @ &m :
         decaps2 Game1_2.sk2 Game1_2.c2_star <> Some Game1_2.ek2_star].
    + rewrite Pr[mu_or].
      smt(ge0_mu).
    smt().
  have h2 : Pr[Game1_2.run() @ &m : res] <=
    Pr[Game1_1.run() @ &m : res] +
    Pr[Game1_2.run() @ &m :
       decaps2 Game1_2.sk2 Game1_2.c2_star <> Some Game1_2.ek2_star].
  + have hsym : equiv[Game1_2.run ~ Game1_1.run :
      ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==>
      (decaps2 Game1_2.sk2{1} Game1_2.c2_star{1} =
       Some Game1_2.ek2_star{1}) => ={res}].
    + symmetry.
      conseq Eq_Game1_1_Game1_2 => /#.
    have h2a : Pr[Game1_2.run() @ &m :
      res /\ decaps2 Game1_2.sk2 Game1_2.c2_star = Some Game1_2.ek2_star] <=
      Pr[Game1_1.run() @ &m : res].
    + byequiv hsym => //.
      smt().
    have hsplit : Pr[Game1_2.run() @ &m : res] <=
      Pr[Game1_2.run() @ &m :
         res /\ decaps2 Game1_2.sk2 Game1_2.c2_star = Some Game1_2.ek2_star] +
      Pr[Game1_2.run() @ &m :
         decaps2 Game1_2.sk2 Game1_2.c2_star <> Some Game1_2.ek2_star].
    + have hstep : Pr[Game1_2.run() @ &m : res] <=
        Pr[Game1_2.run() @ &m :
           (res /\
            decaps2 Game1_2.sk2 Game1_2.c2_star = Some Game1_2.ek2_star) \/
           decaps2 Game1_2.sk2 Game1_2.c2_star <> Some Game1_2.ek2_star].
      + rewrite Pr[mu_sub].
        smt().
        trivial.
      have hmu : Pr[Game1_2.run() @ &m :
        res /\ decaps2 Game1_2.sk2 Game1_2.c2_star = Some Game1_2.ek2_star \/
        decaps2 Game1_2.sk2 Game1_2.c2_star <> Some Game1_2.ek2_star] <=
        Pr[Game1_2.run() @ &m :
           res /\ decaps2 Game1_2.sk2 Game1_2.c2_star = Some Game1_2.ek2_star] +
        Pr[Game1_2.run() @ &m :
           decaps2 Game1_2.sk2 Game1_2.c2_star <> Some Game1_2.ek2_star].
      + rewrite Pr[mu_or].
        smt(ge0_mu).
      smt().
    smt().
  smt().
qed.

(* Reduction to KEM1's IND-CCA security: simulates Game1_2/Game2's
   Challenger.decaps, forwarding c1<>c1_star decaps queries to its own
   INDCCA oracle O (since it doesn't hold sk1), answering everything else
   itself (it generates E_KEM2's keypair locally). *)
local module B1 (O: K1.INDCCA_Oracles) = {
  var ek1: mkey * key
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek2_star: mkey * key

  module SimO = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag): key option = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        if (c1 = c1_star) {
          dk1 <- Some ek1;
        } else {
          dk1 <@ O.decaps(c1);
        }
        if (dk1 <> None) {
          (mk1, k1) <- oget dk1;
          if (c2 = c2_star) {
            dk2 <- Some ek2_star;
          } else {
            dk2 <@ E_KEM2.decaps(sk2, c2);
          }
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1 + k2);
            }
          }
        }
      }
      return k;
    }
  }

  proc distinguish(pk1: pkey1, ek1_arg: mkey * key, c1_star_arg: ctxt1): bool = {
    var pk2: pkey2;
    var mk1, mk2: mkey;
    var k1, k2: key;
    var b: bool;

    ek1 <- ek1_arg;
    c1_star <- c1_star_arg;
    (pk2, sk2) <@ E_KEM2.keygen();
    (c2_star, ek2_star) <@ E_KEM2.encaps(pk2);
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2_star;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    b <@ A(SimO).distinguish((pk1, pk2), k1 + k2, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

(* B1, but the combined key handed to the adversary is independently
   resampled instead of derived from k1 -- the K1-IndCCA reduction for the
   "R"-world mirror of Bound_Game1_2_Game2 (Bound_Game1_2R_Game2R). *)
local module B1R (O: K1.INDCCA_Oracles) = {
  var ek1: mkey * key
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek2_star: mkey * key

  module SimO = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag): key option = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        if (c1 = c1_star) {
          dk1 <- Some ek1;
        } else {
          dk1 <@ O.decaps(c1);
        }
        if (dk1 <> None) {
          (mk1, k1) <- oget dk1;
          if (c2 = c2_star) {
            dk2 <- Some ek2_star;
          } else {
            dk2 <@ E_KEM2.decaps(sk2, c2);
          }
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1 + k2);
            }
          }
        }
      }
      return k;
    }
  }

  proc distinguish(pk1: pkey1, ek1_arg: mkey * key, c1_star_arg: ctxt1): bool = {
    var pk2: pkey2;
    var mk1, mk2: mkey;
    var k1, k2, k: key;
    var b: bool;

    ek1 <- ek1_arg;
    c1_star <- c1_star_arg;
    (pk2, sk2) <@ E_KEM2.keygen();
    (c2_star, ek2_star) <@ E_KEM2.encaps(pk2);
    (mk1, k1) <- ek1;
    (mk2, k2) <- ek2_star;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    k <$ dkey;
    b <@ A(SimO).distinguish((pk1, pk2), k, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

(* K2-IndCCA reduction, mirroring B1: B1K genuinely holds sk1 (it generates
   KEM1's keypair itself), but treats KEM2's challenge key ek2 as opaque,
   routing every c2<>c2_star decaps query through its own K2 oracle O and
   answering c2=c2_star queries with the challenge key it was given. *)
local module B1K (O: K2.INDCCA_Oracles) = {
  var ek2: mkey * key
  var sk1: skey1
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek1_star: mkey * key

  module SimO = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag): key option = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        if (c1 = c1_star) {
          dk1 <- Some ek1_star;
        } else {
          dk1 <@ E_KEM1.decaps(sk1, c1);
        }
        if (dk1 <> None) {
          (mk1, k1) <- oget dk1;
          if (c2 = c2_star) {
            dk2 <- Some ek2;
          } else {
            dk2 <@ O.decaps(c2);
          }
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1 + k2);
            }
          }
        }
      }
      return k;
    }
  }

  proc distinguish(pk2: pkey2, ek2_arg: mkey * key, c2_star_arg: ctxt2): bool = {
    var pk1: pkey1;
    var mk1, mk2: mkey;
    var k1, k2: key;
    var b: bool;

    ek2 <- ek2_arg;
    c2_star <- c2_star_arg;
    (pk1, sk1) <@ E_KEM1.keygen();
    (c1_star, ek1_star) <@ E_KEM1.encaps(pk1);
    (mk1, k1) <- ek1_star;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    b <@ A(SimO).distinguish((pk1, pk2), k1 + k2, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

(* B1K, but the combined key handed to the adversary is independently
   resampled instead of derived from k2 -- the K2-IndCCA reduction for the
   "R"-world mirror of Bound_Game1_2_Game2K (Bound_Game1_2R_Game2KR). *)
local module B1RK (O: K2.INDCCA_Oracles) = {
  var ek2: mkey * key
  var sk1: skey1
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var ek1_star: mkey * key

  module SimO = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag): key option = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1, k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        if (c1 = c1_star) {
          dk1 <- Some ek1_star;
        } else {
          dk1 <@ E_KEM1.decaps(sk1, c1);
        }
        if (dk1 <> None) {
          (mk1, k1) <- oget dk1;
          if (c2 = c2_star) {
            dk2 <- Some ek2;
          } else {
            dk2 <@ O.decaps(c2);
          }
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1 + k2);
            }
          }
        }
      }
      return k;
    }
  }

  proc distinguish(pk2: pkey2, ek2_arg: mkey * key, c2_star_arg: ctxt2): bool = {
    var pk1: pkey1;
    var mk1, mk2: mkey;
    var k1, k2, k: key;
    var b: bool;

    ek2 <- ek2_arg;
    c2_star <- c2_star_arg;
    (pk1, sk1) <@ E_KEM1.keygen();
    (c1_star, ek1_star) <@ E_KEM1.encaps(pk1);
    (mk1, k1) <- ek1_star;
    (mk2, k2) <- ek2;
    t1_star <@ E_MAC.auth(mk1, (c1_star, c2_star));
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    k <$ dkey;
    b <@ A(SimO).distinguish((pk1, pk2), k, (c1_star, c2_star, t1_star, t2_star));
    return b;
  }
}.

local lemma Eq_Game1_2_INDCCA1_Real:
  equiv[Game1_2.run ~ K1.INDCCA_Real(E_KEM1, B1).run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}].
proof.
  proc.
  inline{2} *.
  swap{1} 2 1.
  seq 2 2 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    Game1_2.sk1{1} = sk{2} /\ Game1_2.c1_star{1} = c{2} /\
    ek1{1} = k{2} /\ pk1{1} = pk{2}).
  + call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
    + sim.
    call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
    + sim.
    by skip => /> /#.
  seq 6 13 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    Game1_2.sk1{1} = K1.INDCCA_Oracles_default.sk{2} /\
    Game1_2.c1_star{1} = K1.INDCCA_Oracles_default.c_star{2} /\
    Game1_2.c1_star{1} = B1.c1_star{2} /\
    Game1_2.ek1_star{1} = B1.ek1{2} /\
    Game1_2.sk2{1} = B1.sk2{2} /\
    Game1_2.c2_star{1} = B1.c2_star{2} /\
    Game1_2.ek2_star{1} = B1.ek2_star{2} /\
    pk1{1} = pk1{2} /\ pk2{1} = pk2{2} /\
    mk1{1} = mk1{2} /\ mk2{1} = mk2{2} /\ k1{1} = k1{2} /\ k2{1} = k2{2}).
  + wp.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    wp.
    by skip => /> /#.
  wp.
  wp.
  call (: ={glob E_MAC} /\
    Game1_2.sk1{1} = K1.INDCCA_Oracles_default.sk{2} /\
    Game1_2.c1_star{1} = K1.INDCCA_Oracles_default.c_star{2} /\
    Game1_2.c1_star{1} = B1.c1_star{2} /\
    Game1_2.ek1_star{1} = B1.ek1{2} /\
    Game1_2.sk2{1} = B1.sk2{2} /\
    Game1_2.c2_star{1} = B1.c2_star{2} /\
    Game1_2.ek2_star{1} = B1.ek2_star{2} /\
    Game1_2.t1_star{1} = B1.t1_star{2} /\ Game1_2.t2_star{1} = B1.t2_star{2}).
  + proc.
    sp; if => //; sp.
    case (c1{1} = Game1_2.c1_star{1}).
    + rcondt{2} 1.
      + by move=> &m; skip => /> /#.
      rcondt{1} 2.
      + move=> &m.
        call (: true ==> true).
        + trivial.
        by skip => /> /#.
      seq 1 0 : (#pre).
      + call{1} (: true ==> true).
        + apply E_KEM1_decaps_ll.
        by skip => //.
      sp; if => //.
      sp; case (c2{1} = Game1_2.c2_star{1}).
      + rcondt{2} 1.
        + by move=> &m; skip => /> /#.
        seq 1 0 : (#pre).
        + call{1} (: true ==> true).
          + apply E_KEM2_decaps_ll.
          by skip => //.
        rcondt{1} 1.
        + by move=> &m; skip => /> /#.
        sp; if => //.
        by sim => /> /#.
      rcondf{2} 1.
      + by move=> &m; skip => /> /#.
      rcondf{1} 2.
      + by move=> &m; call (: true ==> true); [trivial | skip => /> /#].
      exlim Game1_2.sk2{1}, c2{1} => sk2_ c2_.
      seq 1 1 : (#pre /\ dk2{1} = dk2{2} /\ dk2{1} = decaps2 sk2_ c2_).
      + call (decaps2_eq sk2_ c2_).
        by skip => /> /#.
      by sim => /> /#.
    rcondf{2} 1.
    + by move=> &m; skip => /> /#.
    inline{2} 1.
    sp.
    rcondt{2} 1.
    + by move=> &m; skip => /> /#.
    exlim Game1_2.sk1{1}, c1{1} => sk1_ c1_.
    seq 1 1 : (
      ((c1{2}, c2{2}, t1{2}, t2{2}) = c{2} /\
       (c1{1}, c2{1}, t1{1}, t2{1}) = c{1} /\
       (k{2} = None<:key> /\
        k{1} = None<:key> /\
        c{1} = c{2} /\
        (glob E_MAC){1} = (glob E_MAC){2} /\
        Game1_2.sk1{1} = K1.INDCCA_Oracles_default.sk{2} /\
        Game1_2.c1_star{1} = K1.INDCCA_Oracles_default.c_star{2} /\
        Game1_2.c1_star{1} = B1.c1_star{2} /\
        Game1_2.ek1_star{1} = B1.ek1{2} /\
        Game1_2.sk2{1} = B1.sk2{2} /\
        Game1_2.c2_star{1} = B1.c2_star{2} /\
        Game1_2.ek2_star{1} = B1.ek2_star{2} /\
        Game1_2.t1_star{1} = B1.t1_star{2} /\ Game1_2.t2_star{1} = B1.t2_star{2}) /\
       c{1} <>
       (Game1_2.c1_star{1}, Game1_2.c2_star{1}, Game1_2.t1_star{1},
        Game1_2.t2_star{1})) /\
      c1{1} <> Game1_2.c1_star{1} /\ dk1{1} = k0{2} /\ dk1{1} = decaps1 sk1_ c1_).
    + call (decaps1_eq sk1_ c1_).
      by skip => /> /#.
    rcondf{1} 1.
    + by move=> &m; skip => /> /#.
    sp; if => //.
    sp; case (c2{1} = Game1_2.c2_star{1}).
    + rcondt{2} 1.
      + by move=> &m; skip => /> /#.
      seq 1 0 : (#pre).
      + call{1} (: true ==> true).
        + apply E_KEM2_decaps_ll.
        by skip => //.
      rcondt{1} 1.
      + by move=> &m; skip => /> /#.
      sp; if => //.
      by sim => /> /#.
    rcondf{2} 1.
    + by move=> &m; skip => /> /#.
    exlim Game1_2.sk2{1}, c2{1} => sk2_ c2_.
    seq 1 1 : (#pre /\ dk2{1} = dk2{2} /\ dk2{1} = decaps2 sk2_ c2_).
    + call (decaps2_eq sk2_ c2_).
      by skip => /> /#.
    rcondf{1} 1.
    + by move=> &m; skip => /> /#.
    by sim => /> /#.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  + sim.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  + sim.
  by skip => /> /#.
qed.

local lemma Eq_Game2_INDCCA1_Random:
  equiv[Game2.run ~ K1.INDCCA_Random(E_KEM1, B1).run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}].
proof.
  proc.
  inline{2} *.
  swap{1} 2 1.
  swap{1} 5 -2.
  seq 3 3 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    Game2.sk1{1} = sk{2} /\ Game2.c1_star{1} = c{2} /\
    ek1{1} = k'{2} /\ pk1{1} = pk{2}).
  + rnd.
    call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
    + sim.
    call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
    + sim.
    by skip => /> /#.
  seq 6 13 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    Game2.sk1{1} = K1.INDCCA_Oracles_default.sk{2} /\
    Game2.c1_star{1} = K1.INDCCA_Oracles_default.c_star{2} /\
    Game2.c1_star{1} = B1.c1_star{2} /\
    Game2.ek1_star{1} = B1.ek1{2} /\
    Game2.sk2{1} = B1.sk2{2} /\
    Game2.c2_star{1} = B1.c2_star{2} /\
    Game2.ek2_star{1} = B1.ek2_star{2} /\
    pk1{1} = pk1{2} /\ pk2{1} = pk2{2} /\
    mk1{1} = mk1{2} /\ mk2{1} = mk2{2} /\ k1{1} = k1{2} /\ k2{1} = k2{2}).
  + wp.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    wp.
    by skip => /> /#.
  wp.
  wp.
  call (: ={glob E_MAC} /\
    Game2.sk1{1} = K1.INDCCA_Oracles_default.sk{2} /\
    Game2.c1_star{1} = K1.INDCCA_Oracles_default.c_star{2} /\
    Game2.c1_star{1} = B1.c1_star{2} /\
    Game2.ek1_star{1} = B1.ek1{2} /\
    Game2.sk2{1} = B1.sk2{2} /\
    Game2.c2_star{1} = B1.c2_star{2} /\
    Game2.ek2_star{1} = B1.ek2_star{2} /\
    Game2.t1_star{1} = B1.t1_star{2} /\ Game2.t2_star{1} = B1.t2_star{2}).
  + proc.
    sp; if => //; sp.
    case (c1{1} = Game2.c1_star{1}).
    + rcondt{2} 1.
      + by move=> &m; skip => /> /#.
      rcondt{1} 2.
      + move=> &m.
        call (: true ==> true).
        + trivial.
        by skip => /> /#.
      seq 1 0 : (#pre).
      + call{1} (: true ==> true).
        + apply E_KEM1_decaps_ll.
        by skip => //.
      sp; if => //.
      sp; case (c2{1} = Game2.c2_star{1}).
      + rcondt{2} 1.
        + by move=> &m; skip => /> /#.
        seq 1 0 : (#pre).
        + call{1} (: true ==> true).
          + apply E_KEM2_decaps_ll.
          by skip => //.
        rcondt{1} 1.
        + by move=> &m; skip => /> /#.
        sp; if => //.
        by sim => /> /#.
      rcondf{2} 1.
      + by move=> &m; skip => /> /#.
      rcondf{1} 2.
      + by move=> &m; call (: true ==> true); [trivial | skip => /> /#].
      exlim Game2.sk2{1}, c2{1} => sk2_ c2_.
      seq 1 1 : (#pre /\ dk2{1} = dk2{2} /\ dk2{1} = decaps2 sk2_ c2_).
      + call (decaps2_eq sk2_ c2_).
        by skip => /> /#.
      by sim => /> /#.
    rcondf{2} 1.
    + by move=> &m; skip => /> /#.
    inline{2} 1.
    sp.
    rcondt{2} 1.
    + by move=> &m; skip => /> /#.
    exlim Game2.sk1{1}, c1{1} => sk1_ c1_.
    seq 1 1 : (
      ((c1{2}, c2{2}, t1{2}, t2{2}) = c{2} /\
       (c1{1}, c2{1}, t1{1}, t2{1}) = c{1} /\
       (k{2} = None<:key> /\
        k{1} = None<:key> /\
        c{1} = c{2} /\
        (glob E_MAC){1} = (glob E_MAC){2} /\
        Game2.sk1{1} = K1.INDCCA_Oracles_default.sk{2} /\
        Game2.c1_star{1} = K1.INDCCA_Oracles_default.c_star{2} /\
        Game2.c1_star{1} = B1.c1_star{2} /\
        Game2.ek1_star{1} = B1.ek1{2} /\
        Game2.sk2{1} = B1.sk2{2} /\
        Game2.c2_star{1} = B1.c2_star{2} /\
        Game2.ek2_star{1} = B1.ek2_star{2} /\
        Game2.t1_star{1} = B1.t1_star{2} /\ Game2.t2_star{1} = B1.t2_star{2}) /\
       c{1} <>
       (Game2.c1_star{1}, Game2.c2_star{1}, Game2.t1_star{1},
        Game2.t2_star{1})) /\
      c1{1} <> Game2.c1_star{1} /\ dk1{1} = k0{2} /\ dk1{1} = decaps1 sk1_ c1_).
    + call (decaps1_eq sk1_ c1_).
      by skip => /> /#.
    rcondf{1} 1.
    + by move=> &m; skip => /> /#.
    sp; if => //.
    sp; case (c2{1} = Game2.c2_star{1}).
    + rcondt{2} 1.
      + by move=> &m; skip => /> /#.
      seq 1 0 : (#pre).
      + call{1} (: true ==> true).
        + apply E_KEM2_decaps_ll.
        by skip => //.
      rcondt{1} 1.
      + by move=> &m; skip => /> /#.
      sp; if => //.
      by sim => /> /#.
    rcondf{2} 1.
    + by move=> &m; skip => /> /#.
    exlim Game2.sk2{1}, c2{1} => sk2_ c2_.
    seq 1 1 : (#pre /\ dk2{1} = dk2{2} /\ dk2{1} = decaps2 sk2_ c2_).
    + call (decaps2_eq sk2_ c2_).
      by skip => /> /#.
    rcondf{1} 1.
    + by move=> &m; skip => /> /#.
    by sim => /> /#.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  + sim.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  + sim.
  by skip => /> /#.
qed.

local lemma Bound_Game1_2_Game2 &m:
  `| Pr[Game1_2.run() @ &m : res] - Pr[Game2.run() @ &m : res] |
  <= `| Pr[K1.INDCCA_Real(E_KEM1, B1).run() @ &m : res]
     - Pr[K1.INDCCA_Random(E_KEM1, B1).run() @ &m : res] |.
proof.
  have e1 : Pr[Game1_2.run() @ &m : res]
    = Pr[K1.INDCCA_Real(E_KEM1, B1).run() @ &m : res].
  + by byequiv Eq_Game1_2_INDCCA1_Real.
  have e2 : Pr[Game2.run() @ &m : res]
    = Pr[K1.INDCCA_Random(E_KEM1, B1).run() @ &m : res].
  + by byequiv Eq_Game2_INDCCA1_Random.
  smt().
qed.

(* --- Lemma 2 (bound via the MAC's OT-SUF-CMA-M security): setup --- *)

(* E_MAC.keygen is assumed canonical (samples uniformly from dmkey, see
   E_MAC_keygen_uni); this exposes that fact as a usable equiv against a
   trivial sampler, so it can be `call`-matched against a real `<@
   E_MAC.keygen()` occurrence elsewhere. *)
local module DMKeySample = {
  proc sample(): mkey = {
    var x: mkey;
    x <$ dmkey;
    return x;
  }
}.

local lemma E_MAC_keygen_dmkey_res:
  equiv[E_MAC.keygen ~ DMKeySample.sample : true ==> ={res}].
proof.
  bypr (res{1}) (res{2}).
  + by smt().
  move=> &1 &2 x.
  have -> : Pr[E_MAC.keygen() @ &1 : res = x] = mu1 dmkey x.
  + by byphoare (E_MAC_keygen_uni x) => //.
  byphoare => //.
  proc.
  rnd (pred1 x).
  skip => /> /#.
qed.

local lemma E_MAC_keygen_dmkey (ge : glob E_MAC):
  equiv[E_MAC.keygen ~ DMKeySample.sample :
    (glob E_MAC){1} = ge ==> ={res} /\ (glob E_MAC){1} = ge].
proof.
  conseq E_MAC_keygen_dmkey_res (E_MAC_keygen_glob ge) (_: true ==> true) => //.
qed.

(* Usable to discard an unmatched E_MAC.verify call on one side of an
   equiv (e.g. B3.SimO's O.verify shortcut) while keeping (glob E_MAC)
   pinned to its pre-call value, since verify has no side effect. *)
local lemma E_MAC_verify_glob_ll (ge : glob E_MAC):
  phoare[E_MAC.verify : (glob E_MAC) = ge ==> (glob E_MAC) = ge] = 1%r.
proof.
  by conseq E_MAC_verify_ll (E_MAC_verify_glob ge) => //.
qed.

(* Collapse a real E_MAC.verify(k,m,t) call to the pure canonical
   predicate, mirroring decaps1_phoare/decaps2_phoare above. *)
local lemma mac_verify_phoare (k : mkey) (m : ctxt1 * ctxt2) (t : tag) :
  phoare[E_MAC.verify : arg = (k, m, t) ==> res = (t = mac_auth k m)] = 1%r.
proof.
  by conseq E_MAC_verify_ll (mac_verify_canonical k m t) => //.
qed.

(* Same, but additionally pins (glob E_MAC) to its pre-call value -- needed
   when an unmatched real E_MAC.verify call must be discarded while keeping
   ={glob E_MAC} alive as a running oracle-matching invariant. *)
local lemma mac_verify_canonical_glob (k : mkey) (m : ctxt1 * ctxt2) (t : tag) (ge : glob E_MAC) :
  hoare[E_MAC.verify : arg = (k, m, t) /\
    (glob E_MAC) = ge ==>
    res = (t = mac_auth k m) /\
    (glob E_MAC) = ge].
proof.
  conseq (mac_verify_canonical k m t) (E_MAC_verify_glob ge).
qed.

local lemma mac_verify_glob_phoare (k : mkey) (m : ctxt1 * ctxt2) (t : tag) (ge : glob E_MAC) :
  phoare[E_MAC.verify : arg = (k, m, t) /\
    (glob E_MAC) = ge ==>
    res = (t = mac_auth k m) /\
    (glob E_MAC) = ge] = 1%r.
proof.
  by conseq E_MAC_verify_ll (mac_verify_canonical_glob k m t ge) => //.
qed.

(* Both sides of a bilateral E_MAC.auth call match (result + glob), used to
   keep ={glob E_MAC} alive through oracle-matching invariants. *)
local lemma mac_auth_res_eq :
  equiv[E_MAC.auth ~ E_MAC.auth :
    ={glob E_MAC, arg} ==> ={res, glob E_MAC}].
proof.
  proc*.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  skip => /> /#.
qed.

(* Same, but additionally pins the deterministic value -- needed when a
   later step must reason about what a real E_MAC.auth call actually
   produced (e.g. to show a forged tag would force the star ciphertext). *)
local lemma mac_auth_eq (k : mkey) (m : ctxt1 * ctxt2) :
  equiv[E_MAC.auth ~ E_MAC.auth :
    ={glob E_MAC, arg} /\
    arg{1} = (k, m) ==>
    ={res, glob E_MAC} /\
    res{1} = mac_auth k m].
proof.
  conseq mac_auth_res_eq (mac_auth_det k m) (_: true ==> true) => //.
qed.

(* Game2R, but with the joint dkey_prod sample of ek1 = (mk1, k1) split
   into two independent samples, same rewrite as Game2s -- used to align
   with B3R's MAC-key sourcing. Keeps Game2R's own trailing k<$dkey
   challenge sample untouched. *)
local module Game2Rs = {
  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2, k: key;
    var b: bool;

    (pk1, Game2R.sk1) <@ E_KEM1.keygen();
    (pk2, Game2R.sk2) <@ E_KEM2.keygen();
    (Game2R.c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (Game2R.c2_star, ek2) <@ E_KEM2.encaps(pk2);
    mk1 <@ DMKeySample.sample();
    k1 <$ dkey;
    ek1 <- (mk1, k1);
    Game2R.ek1_star <- ek1;
    Game2R.ek2_star <- ek2;
    (mk2, k2) <- ek2;
    Game2R.t1_star <@ E_MAC.auth(mk1, (Game2R.c1_star, Game2R.c2_star));
    Game2R.t2_star <@ E_MAC.auth(mk2, (Game2R.c1_star, Game2R.c2_star));
    k <$ dkey;
    b <@ A(Game2R.Challenger).distinguish((pk1, pk2), k,
      (Game2R.c1_star, Game2R.c2_star, Game2R.t1_star, Game2R.t2_star));
    return b;
  }
}.

(* Game2, but with the joint dkey_prod sample of ek1 = (mk1, k1) split into
   two independent samples -- a pure distributional rewrite (dkey_prod =
   dmkey `*` dkey by construction) used to align with B3's MAC-key sourcing
   via its own OTSUFCMAM oracle. Manipulates Game2's own state directly
   rather than duplicating it. *)
local module Game2s = {
  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2: key;
    var b: bool;

    (pk1, Game2.sk1) <@ E_KEM1.keygen();
    (pk2, Game2.sk2) <@ E_KEM2.keygen();
    (Game2.c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (Game2.c2_star, ek2) <@ E_KEM2.encaps(pk2);
    mk1 <@ DMKeySample.sample();
    k1 <$ dkey;
    ek1 <- (mk1, k1);
    Game2.ek1_star <- ek1;
    Game2.ek2_star <- ek2;
    (mk2, k2) <- ek2;
    Game2.t1_star <@ E_MAC.auth(mk1, (Game2.c1_star, Game2.c2_star));
    Game2.t2_star <@ E_MAC.auth(mk2, (Game2.c1_star, Game2.c2_star));
    b <@ A(Game2.Challenger).distinguish((pk1, pk2), k1 + k2,
      (Game2.c1_star, Game2.c2_star, Game2.t1_star, Game2.t2_star));
    return b;
  }
}.

local lemma Eq_Game2_Game2s:
  equiv[Game2.run ~ Game2s.run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}].
proof.
  proc.
  seq 4 4 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, ek2} /\
    pk1{1}=pk1{2} /\
    pk2{1}=pk2{2} /\
    Game2.sk1{1}=Game2.sk1{2} /\
    Game2.sk2{1}=Game2.sk2{2} /\
    Game2.c1_star{1}=Game2.c1_star{2} /\
    Game2.c2_star{1}=Game2.c2_star{2}).
  + sim.
  inline{2} 1.
  seq 1 3 : (#pre /\ ek1{1} = (mk1{2}, k1{2})).
  + swap{2} 2 1.
    seq 1 2 : (#pre /\ ek1{1} = (x{2}, k1{2})).
    + rnd : 0 0.
      skip => />.
      rewrite dmap_id.
      have hdkp : dkey_prod =
        dlet dmkey (fun (x : mkey) => dmap dkey (fun (k1 : key) => (x, k1))).
      + rewrite /dkey_prod dprod_dlet.
        apply eq_dlet => // a.
        by rewrite /dmap.
      by rewrite -hdkp; smt().
    wp; skip => /> /#.
  sim.
  wp; skip => /> /#.
qed.

local lemma Eq_Game2R_Game2Rs:
  equiv[Game2R.run ~ Game2Rs.run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}].
proof.
  proc.
  seq 4 4 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, ek2} /\
    pk1{1}=pk1{2} /\
    pk2{1}=pk2{2} /\
    Game2R.sk1{1}=Game2R.sk1{2} /\
    Game2R.sk2{1}=Game2R.sk2{2} /\
    Game2R.c1_star{1}=Game2R.c1_star{2} /\
    Game2R.c2_star{1}=Game2R.c2_star{2}).
  + sim.
  inline{2} 1.
  seq 1 3 : (#pre /\ ek1{1} = (mk1{2}, k1{2})).
  + swap{2} 2 1.
    seq 1 2 : (#pre /\ ek1{1} = (x{2}, k1{2})).
    + rnd : 0 0.
      skip => />.
      rewrite dmap_id.
      have hdkp : dkey_prod =
        dlet dmkey (fun (x : mkey) => dmap dkey (fun (k1 : key) => (x, k1))).
      + rewrite /dkey_prod dprod_dlet.
        apply eq_dlet => // a.
        by rewrite /dmap.
      by rewrite -hdkp; smt().
    wp; skip => /> /#.
  sim.
  wp; skip => /> /#.
qed.

(* Game3, but with the joint dkey_prod sample of ek1 = (mk1, k1) split into
   two independent samples -- same rewrite as Eq_Game2_Game2s, used to
   align Game3 with B3's MAC-key sourcing via its own OTSUFCMAM oracle. *)
local module Game3s = {
  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2: key;
    var b: bool;

    (pk1, Game3.sk1) <@ E_KEM1.keygen();
    (pk2, Game3.sk2) <@ E_KEM2.keygen();
    (Game3.c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (Game3.c2_star, ek2) <@ E_KEM2.encaps(pk2);
    mk1 <@ DMKeySample.sample();
    k1 <$ dkey;
    ek1 <- (mk1, k1);
    Game3.ek1_star <- ek1;
    Game3.ek2_star <- ek2;
    (mk2, k2) <- ek2;
    Game3.t1_star <@ E_MAC.auth(mk1, (Game3.c1_star, Game3.c2_star));
    Game3.t2_star <@ E_MAC.auth(mk2, (Game3.c1_star, Game3.c2_star));
    b <@ A(Game3.Challenger).distinguish((pk1, pk2), k1 + k2,
      (Game3.c1_star, Game3.c2_star, Game3.t1_star, Game3.t2_star));
    return b;
  }
}.

local lemma Eq_Game3_Game3s:
  equiv[Game3.run ~ Game3s.run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}].
proof.
  proc.
  seq 4 4 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, ek2} /\
    pk1{1}=pk1{2} /\
    pk2{1}=pk2{2} /\
    Game3.sk1{1}=Game3.sk1{2} /\
    Game3.sk2{1}=Game3.sk2{2} /\
    Game3.c1_star{1}=Game3.c1_star{2} /\
    Game3.c2_star{1}=Game3.c2_star{2}).
  + sim.
  inline{2} 1.
  seq 1 3 : (#pre /\ ek1{1} = (mk1{2}, k1{2})).
  + swap{2} 2 1.
    seq 1 2 : (#pre /\ ek1{1} = (x{2}, k1{2})).
    + rnd : 0 0.
      skip => />.
      rewrite dmap_id.
      have hdkp : dkey_prod =
        dlet dmkey (fun (x : mkey) => dmap dkey (fun (k1 : key) => (x, k1))).
      + rewrite /dkey_prod dprod_dlet.
        apply eq_dlet => // a.
        by rewrite /dmap.
      by rewrite -hdkp; smt().
    wp; skip => /> /#.
  sim.
  wp; skip => /> /#.
qed.

(* Game3R, but with the joint dkey_prod sample of ek1 = (mk1, k1) split into
   two independent samples -- same rewrite as Eq_Game3_Game3s. The extra
   challenge sample k<$dkey (absent from Game3/Game3s) is untouched. *)
local module Game3Rs = {
  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2, k: key;
    var b: bool;

    (pk1, Game3R.sk1) <@ E_KEM1.keygen();
    (pk2, Game3R.sk2) <@ E_KEM2.keygen();
    (Game3R.c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (Game3R.c2_star, ek2) <@ E_KEM2.encaps(pk2);
    mk1 <@ DMKeySample.sample();
    k1 <$ dkey;
    ek1 <- (mk1, k1);
    Game3R.ek1_star <- ek1;
    Game3R.ek2_star <- ek2;
    (mk2, k2) <- ek2;
    Game3R.t1_star <@ E_MAC.auth(mk1, (Game3R.c1_star, Game3R.c2_star));
    Game3R.t2_star <@ E_MAC.auth(mk2, (Game3R.c1_star, Game3R.c2_star));
    k <$ dkey;
    b <@ A(Game3R.Challenger).distinguish((pk1, pk2), k,
      (Game3R.c1_star, Game3R.c2_star, Game3R.t1_star, Game3R.t2_star));
    return b;
  }
}.

local lemma Eq_Game3R_Game3Rs:
  equiv[Game3R.run ~ Game3Rs.run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}].
proof.
  proc.
  seq 4 4 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, ek2} /\
    pk1{1}=pk1{2} /\
    pk2{1}=pk2{2} /\
    Game3R.sk1{1}=Game3R.sk1{2} /\
    Game3R.sk2{1}=Game3R.sk2{2} /\
    Game3R.c1_star{1}=Game3R.c1_star{2} /\
    Game3R.c2_star{1}=Game3R.c2_star{2}).
  + sim.
  inline{2} 1.
  seq 1 3 : (#pre /\ ek1{1} = (mk1{2}, k1{2})).
  + swap{2} 2 1.
    seq 1 2 : (#pre /\ ek1{1} = (x{2}, k1{2})).
    + rnd : 0 0.
      skip => />.
      rewrite dmap_id.
      have hdkp : dkey_prod =
        dlet dmkey (fun (x : mkey) => dmap dkey (fun (k1 : key) => (x, k1))).
      + rewrite /dkey_prod dprod_dlet.
        apply eq_dlet => // a.
        by rewrite /dmap.
      by rewrite -hdkp; smt().
    wp; skip => /> /#.
  sim.
  wp; skip => /> /#.
qed.

(* Game3, but with the k1-half of ek1_star replaced by an arbitrary witness
   and the challenge-key sampling k1<$dkey deferred to occur immediately
   before the call. Both changes are justified by the same fact: Game3's
   own Challenger.decaps never reads ek1_star (the read is nested inside
   `if(c1=c1_star){...}` inside `if(c1<>c1_star){...}`, hence dead). This
   makes k1's only OBSERVABLE role the k1+k2 combined key handed to A. *)
local module Game3W = {
  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k1, k2: key;
    var b: bool;

    (pk1, Game3.sk1) <@ E_KEM1.keygen();
    (pk2, Game3.sk2) <@ E_KEM2.keygen();
    (Game3.c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (Game3.c2_star, ek2) <@ E_KEM2.encaps(pk2);
    mk1 <@ DMKeySample.sample();
    (mk2, k2) <- ek2;
    Game3.t1_star <@ E_MAC.auth(mk1, (Game3.c1_star, Game3.c2_star));
    Game3.t2_star <@ E_MAC.auth(mk2, (Game3.c1_star, Game3.c2_star));
    k1 <$ dkey;
    Game3.ek1_star <- (mk1, witness);
    Game3.ek2_star <- ek2;
    b <@ A(Game3.Challenger).distinguish((pk1, pk2), k1 + k2,
      (Game3.c1_star, Game3.c2_star, Game3.t1_star, Game3.t2_star));
    return b;
  }
}.

(* Game3R, but with the k1-half of ek1_star witnessed away (same dead-code
   argument as Game3W, Game3R's Challenger.decaps is identical to Game3's)
   and, since that was ek1's only use in Game3R besides the already-random
   challenge key, the redundant ek1<$dkey_prod key-half is dropped
   entirely: only mk1 (needed for t1_star) and the genuine challenge
   sample k are drawn. *)
local module Game3RW = {
  proc run(): bool = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1, ek2: mkey * key;
    var mk1, mk2: mkey;
    var k2, k: key;
    var b: bool;

    (pk1, Game3R.sk1) <@ E_KEM1.keygen();
    (pk2, Game3R.sk2) <@ E_KEM2.keygen();
    (Game3R.c1_star, ek1) <@ E_KEM1.encaps(pk1);
    (Game3R.c2_star, ek2) <@ E_KEM2.encaps(pk2);
    mk1 <@ DMKeySample.sample();
    (mk2, k2) <- ek2;
    Game3R.t1_star <@ E_MAC.auth(mk1, (Game3R.c1_star, Game3R.c2_star));
    Game3R.t2_star <@ E_MAC.auth(mk2, (Game3R.c1_star, Game3R.c2_star));
    k <$ dkey;
    Game3R.ek1_star <- (mk1, witness);
    Game3R.ek2_star <- ek2;
    b <@ A(Game3R.Challenger).distinguish((pk1, pk2), k,
      (Game3R.c1_star, Game3R.c2_star, Game3R.t1_star, Game3R.t2_star));
    return b;
  }
}.

(* Reduction to the MAC's OT-SUF-CMA-M security. B3 genuinely holds sk1,
   sk2 (it generates both KEM keypairs itself), but treats the KEM1-side
   MAC key mk1 as opaque: rather than sampling ek1 = (mk1, k1) itself
   (which would let it verify tag1 locally, trivializing the reduction),
   it samples only the session-key half k1 <$ dkey and routes every use of
   the MAC key (generating t1_star, and verifying tag1 on any c1=c1_star
   query) through its own OTSUFCMAM oracle O. For c1<>c1_star queries it
   decapsulates for real via sk1 and verifies mk1 directly, exactly as
   Game2/Game3 do outside the shortcut. *)
local module B3 (O: OTSUFCMAM_Oracles) = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var k1: key
  var ek2_star: mkey * key
  var b: bool

  module SimO = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag): key option = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1', k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        if (c1 = c1_star) {
          verify1 <@ O.verify((c1, c2), t1);
          k1' <- k1;
          if (c2 = c2_star) {
            dk2 <- Some ek2_star;
          } else {
            dk2 <@ E_KEM2.decaps(sk2, c2);
          }
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1' + k2);
            }
          }
        } else {
          dk1 <@ E_KEM1.decaps(sk1, c1);
          if (dk1 <> None) {
            (mk1, k1') <- oget dk1;
            if (c2 = c2_star) {
              dk2 <- Some ek2_star;
            } else {
              dk2 <@ E_KEM2.decaps(sk2, c2);
            }
            if (dk2 <> None) {
              (mk2, k2) <- oget dk2;
              verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
              verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
              if (verify1 /\ verify2) {
                k <- Some (k1' + k2);
              }
            }
          }
        }
      }
      return k;
    }
  }

  proc attack(): unit = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1_unused: mkey * key;
    var mk2: mkey;
    var k2: key;
    var t1_star_opt: tag option;

    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1_unused) <@ E_KEM1.encaps(pk1);
    k1 <$ dkey;
    (c2_star, ek2_star) <@ E_KEM2.encaps(pk2);
    (mk2, k2) <- ek2_star;
    t1_star_opt <@ O.generate((c1_star, c2_star));
    t1_star <- oget t1_star_opt;
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    b <@ A(SimO).distinguish((pk1, pk2), k1 + k2, (c1_star, c2_star, t1_star, t2_star));
  }
}.

(* B3, but the combined key handed to the adversary is independently
   resampled instead of derived from k1: k1 is still sampled (needed
   because SimO.decaps still uses it to answer a successful c1=c1_star
   decaps response), but that same k1 no longer reaches A. The
   Game2R/Game3R-world reduction for Bound_Game2R_Game3R. *)
local module B3R (O: OTSUFCMAM_Oracles) = {
  var sk1: skey1
  var sk2: skey2
  var c1_star: ctxt1
  var c2_star: ctxt2
  var t1_star, t2_star: tag
  var k1: key
  var ek2_star: mkey * key
  var b: bool

  module SimO = {
    proc decaps(c: ctxt1 * ctxt2 * tag * tag): key option = {
      var c1: ctxt1;
      var c2: ctxt2;
      var t1, t2: tag;
      var dk1, dk2: (mkey * key) option;
      var mk1, mk2: mkey;
      var verify1, verify2: bool;
      var k1', k2: key;
      var k: key option;

      k <- None;
      if (c <> (c1_star, c2_star, t1_star, t2_star)) {
        (c1, c2, t1, t2) <- c;
        if (c1 = c1_star) {
          verify1 <@ O.verify((c1, c2), t1);
          k1' <- k1;
          if (c2 = c2_star) {
            dk2 <- Some ek2_star;
          } else {
            dk2 <@ E_KEM2.decaps(sk2, c2);
          }
          if (dk2 <> None) {
            (mk2, k2) <- oget dk2;
            verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
            if (verify1 /\ verify2) {
              k <- Some (k1' + k2);
            }
          }
        } else {
          dk1 <@ E_KEM1.decaps(sk1, c1);
          if (dk1 <> None) {
            (mk1, k1') <- oget dk1;
            if (c2 = c2_star) {
              dk2 <- Some ek2_star;
            } else {
              dk2 <@ E_KEM2.decaps(sk2, c2);
            }
            if (dk2 <> None) {
              (mk2, k2) <- oget dk2;
              verify1 <@ E_MAC.verify(mk1, (c1, c2), t1);
              verify2 <@ E_MAC.verify(mk2, (c1, c2), t2);
              if (verify1 /\ verify2) {
                k <- Some (k1' + k2);
              }
            }
          }
        }
      }
      return k;
    }
  }

  proc attack(): unit = {
    var pk1: pkey1;
    var pk2: pkey2;
    var ek1_unused: mkey * key;
    var mk2: mkey;
    var k2, k: key;
    var t1_star_opt: tag option;

    (pk1, sk1) <@ E_KEM1.keygen();
    (pk2, sk2) <@ E_KEM2.keygen();
    (c1_star, ek1_unused) <@ E_KEM1.encaps(pk1);
    k1 <$ dkey;
    (c2_star, ek2_star) <@ E_KEM2.encaps(pk2);
    (mk2, k2) <- ek2_star;
    t1_star_opt <@ O.generate((c1_star, c2_star));
    t1_star <- oget t1_star_opt;
    t2_star <@ E_MAC.auth(mk2, (c1_star, c2_star));
    k <$ dkey;
    b <@ A(SimO).distinguish((pk1, pk2), k, (c1_star, c2_star, t1_star, t2_star));
  }
}.

(* Relates Game2s (equivalently, Game2) to the MAC OT-SUF-CMA-M "Real"
   experiment run against reduction B3: B3's simulated decapsulation oracle
   SimO.decaps and its use of O.generate/O.verify to source/check the KEM1
   MAC key exactly reproduce Game2's behavior, with B3.b playing the role of
   Game2's returned bit (OTSUFCMAM_Real(E_MAC,B3).run itself returns
   O.flag, not the adversary's bit). *)
local lemma Eq_Game2s_OTSUFCMAM_Real:
  equiv[Game2s.run ~ OTSUFCMAM_Real(E_MAC, B3).run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> res{1} = B3.b{2}].
proof.
  proc.
  inline{2} *.
  seq 0 2 : (#pre /\ !OTSUFCMAM_Oracles_Real.generated{2}).
  by wp; skip => /> /#.
  seq 3 3 : (#pre /\ pk1{1}=pk1{2} /\ pk2{1}=pk2{2} /\ Game2.sk1{1}=B3.sk1{2} /\ Game2.sk2{1}=B3.sk2{2} /\ Game2.c1_star{1}=B3.c1_star{2}).
  call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
  sim.
  call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
  sim.
  call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
  sim.
  skip => /> /#.
  swap{2} 1 1.
  seq 1 1 : (#pre /\ ek2{1} = B3.ek2_star{2} /\ Game2.c2_star{1} = B3.c2_star{2}).
  call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
  sim.
  skip => /> /#.
  swap{1} 1 1.
  seq 1 1 : (#pre /\ k1{1} = B3.k1{2}).
  rnd.
  skip => /> /#.
  rcondt{2} 4.
  by move=> &m; wp; skip => /> /#.
  swap{2} 5 -4.
  seq 1 1 : (#pre /\ mk1{1} = OTSUFCMAM_Oracles_Real.k{2}).
  symmetry.
  exlim (glob E_MAC){1} => ge_.
  call (E_MAC_keygen_dmkey ge_).
  skip => /> /#.
  seq 4 5 : (((glob A){1} = (glob A){2} /\ (glob E_KEM1){1} = (glob E_KEM1){2} /\ (glob E_KEM2){1} = (glob E_KEM2){2} /\ (glob E_MAC){1} = (glob E_MAC){2}) /\ pk1{1} = pk1{2} /\ pk2{1} = pk2{2} /\ Game2.sk1{1} = B3.sk1{2} /\ Game2.sk2{1} = B3.sk2{2} /\ k1{1} = B3.k1{2} /\ Game2.c1_star{1} = B3.c1_star{2} /\ Game2.c2_star{1} = B3.c2_star{2} /\ mk1{1} = OTSUFCMAM_Oracles_Real.k{2} /\ mk2{1} = mk2{2} /\ k2{1} = k2{2} /\ Game2.ek1_star{1} = (OTSUFCMAM_Oracles_Real.k{2}, B3.k1{2}) /\ Game2.ek2_star{1} = B3.ek2_star{2} /\ m{2} = (B3.c1_star{2}, B3.c2_star{2})).
  wp; skip => /> /#.
  seq 1 1 : (#pre /\ Game2.t1_star{1} = OTSUFCMAM_Oracles_Real.t_star{2}).
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  skip => /> /#.
  seq 0 3 : (#pre /\ B3.t1_star{2} = OTSUFCMAM_Oracles_Real.t_star{2}).
  by wp; skip => /> /#.
  seq 1 1 : (#pre /\ Game2.t2_star{1} = B3.t2_star{2}).
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  skip => /> /#.
  call (: Game2.sk1{1} = B3.sk1{2} /\ Game2.sk2{1} = B3.sk2{2} /\ Game2.c1_star{1} = B3.c1_star{2} /\ Game2.c2_star{1} = B3.c2_star{2} /\ Game2.t1_star{1} = B3.t1_star{2} /\ Game2.t2_star{1} = B3.t2_star{2} /\ Game2.ek1_star{1} = (OTSUFCMAM_Oracles_Real.k{2}, B3.k1{2}) /\ Game2.ek2_star{1} = B3.ek2_star{2} /\ ={glob E_MAC}).
  proc.
  sp; if => //; sp.
  case (c1{1} = Game2.c1_star{1}).
  rcondt{2} 1.
  by move=> &m; skip => /> /#.
  seq 1 0 : (#pre).
  call{1} (: true ==> true).
  apply E_KEM1_decaps_ll.
  by skip => //.
  rcondt{1} 1.
  by move=> &m; skip => /> /#.
  rcondt{1} 2.
  by move=> &m; wp; skip => /> /#.
  sp 2 0.
  case (c2{1} = Game2.c2_star{1}).
  seq 1 0 : (#pre).
  call{1} (: true ==> true).
  apply E_KEM2_decaps_ll.
  by skip => //.
  rcondt{1} 1.
  by move=> &m; skip => /> /#.
  rcondt{1} 2.
  by move=> &m; wp; skip => /> /#.
  swap{1} 3 -2.
  inline{2} 1.
  seq 1 5 : (#pre /\ verify1{1} = verify1{2}).
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  rcondt{2} 2.
  by move=> &m; wp; skip => /> /#.
  rcondt{2} 3.
  by move=> &m; wp; skip => /> /#.
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  swap{2} 1 2.
  rcondf{1} 2.
  by move=> &m; call (: true); skip => /> /#.
  rcondf{2} 2.
  by move=> &m; wp; skip => /> /#.
  exlim Game2.sk2{1}, c2{1} => sk2_ c2_.
  swap{2} 1 1.
  seq 1 1 : (#pre /\ dk2{1} = dk2{2} /\ dk2{1} = decaps2 sk2_ c2_).
  call (decaps2_eq sk2_ c2_).
  by skip => /> /#.
  case (dk2{1} = None).
  rcondf{1} 1.
  by move=> &m; skip => /> /#.
  seq 0 2 : (#pre).
  wp.
  inline{2} 2.
  seq 0 3 : (#pre).
  by wp; skip => /> /#.
  exlim (glob E_MAC){2} => ge_.
  seq 0 1 : (#pre).
  call{2} (E_MAC_verify_glob_ll ge_).
  by skip => //.
  by wp; skip => /> /#.
  rcondf{2} 1.
  by move=> &m; skip => /> /#.
  by skip => /> /#.
  rcondt{1} 1.
  by move=> &m; skip => /> /#.
  swap{1} 1 1.
  seq 1 2 : (#pre /\ verify1{1} = verify1{2} /\ k1'{2} = B3.k1{2}).
  inline{2} 2.
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  rcondt{2} 1.
  by move=> &m; skip => /> /#.
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  exlim Game2.sk1{1}, c1{1} => sk1_ c1_.
  rcondf{2} 1.
  by move=> &m; skip => /> /#.
  seq 1 1 : (#pre /\ dk1{1} = dk1{2} /\ dk1{1} = decaps1 sk1_ c1_).
  call (decaps1_eq sk1_ c1_).
  by skip => /> /#.
  rcondf{1} 1.
  by move=> &m; skip => /> /#.
  if => //.
  seq 1 1 : (#pre /\ mk1{1} = mk1{2} /\ k1{1} = k1'{2}).
  by wp; skip => /> /#.
  case (c2{1} = Game2.c2_star{1}).
  seq 1 0 : (#pre).
  call{1} (: true ==> true).
  apply E_KEM2_decaps_ll.
  by skip => //.
  if => //.
  seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
  by wp; skip => /> /#.
  if => //.
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  exlim Game2.sk2{1}, c2{1} => sk2_ c2_.
  exfalso => /#.
  rcondf{2} 1.
  by move=> &m; skip => /> /#.
  exlim Game2.sk2{1}, c2{1} => sk2_ c2_.
  seq 1 1 : (#pre /\ dk2{1} = dk2{2} /\ dk2{1} = decaps2 sk2_ c2_).
  call (decaps2_eq sk2_ c2_).
  by skip => /> /#.
  rcondf{1} 1.
  by move=> &m; skip => /> /#.
  if => //.
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  skip => /> /#.
qed.

(* Ideal counterpart of Eq_Game2s_OTSUFCMAM_Real: B3 is reused unchanged
   against OTSUFCMAM_Oracles_Ideal(E_MAC). The star-ciphertext branch of the
   final call differs substantially from the Real proof since Ideal's
   verify is a pure equality check (no real E_MAC.verify call); the
   non-star branch is identical to Real's since it never touches O. *)
local lemma Eq_Game3s_OTSUFCMAM_Ideal:
  equiv[Game3s.run ~ OTSUFCMAM_Ideal(E_MAC, B3).run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> res{1} = B3.b{2}].
proof.
  proc.
  inline{2} *.
  seq 0 2 : (#pre /\ !OTSUFCMAM_Oracles_Ideal.generated{2}).
  by wp; skip => /> /#.
  seq 3 3 : (#pre /\ pk1{1}=pk1{2} /\ pk2{1}=pk2{2} /\ Game3.sk1{1}=B3.sk1{2} /\ Game3.sk2{1}=B3.sk2{2} /\ Game3.c1_star{1}=B3.c1_star{2}).
  call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
  sim.
  call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
  sim.
  call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
  sim.
  skip => /> /#.
  swap{2} 1 1.
  seq 1 1 : (#pre /\ ek2{1} = B3.ek2_star{2} /\ Game3.c2_star{1} = B3.c2_star{2}).
  call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
  sim.
  skip => /> /#.
  swap{1} 1 1.
  seq 1 1 : (#pre /\ k1{1} = B3.k1{2}).
  rnd.
  skip => /> /#.
  rcondt{2} 4.
  by move=> &m; wp; skip => /> /#.
  swap{2} 5 -4.
  seq 1 1 : (#pre /\ mk1{1} = OTSUFCMAM_Oracles_Ideal.k{2}).
  symmetry.
  exlim (glob E_MAC){1} => ge_.
  call (E_MAC_keygen_dmkey ge_).
  skip => /> /#.
  seq 4 5 : (((glob A){1} = (glob A){2} /\ (glob E_KEM1){1} = (glob E_KEM1){2} /\ (glob E_KEM2){1} = (glob E_KEM2){2} /\ (glob E_MAC){1} = (glob E_MAC){2}) /\ pk1{1} = pk1{2} /\ pk2{1} = pk2{2} /\ Game3.sk1{1} = B3.sk1{2} /\ Game3.sk2{1} = B3.sk2{2} /\ k1{1} = B3.k1{2} /\ Game3.c1_star{1} = B3.c1_star{2} /\ Game3.c2_star{1} = B3.c2_star{2} /\ mk1{1} = OTSUFCMAM_Oracles_Ideal.k{2} /\ mk2{1} = mk2{2} /\ k2{1} = k2{2} /\ Game3.ek1_star{1} = (OTSUFCMAM_Oracles_Ideal.k{2}, B3.k1{2}) /\ Game3.ek2_star{1} = B3.ek2_star{2} /\ Game3.ek2_star{1} = (mk2{2}, k2{2}) /\ OTSUFCMAM_Oracles_Ideal.m_star{2} = (B3.c1_star{2}, B3.c2_star{2}) /\ m{2} = (B3.c1_star{2}, B3.c2_star{2})).
  wp; skip => /> /#.
  seq 1 1 : (#pre /\ Game3.t1_star{1} = OTSUFCMAM_Oracles_Ideal.t_star{2}).
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  skip => /> /#.
  seq 0 3 : (#pre /\ B3.t1_star{2} = OTSUFCMAM_Oracles_Ideal.t_star{2}).
  by wp; skip => /> /#.
  seq 1 1 : (#pre /\ Game3.t2_star{1} = B3.t2_star{2} /\ Game3.t2_star{1} = mac_auth (fst Game3.ek2_star{1}) (Game3.c1_star{1}, Game3.c2_star{1})).
  exlim (fst Game3.ek2_star{1}), Game3.c1_star{1}, Game3.c2_star{1} => mk2_ c1_ c2_.
  call (mac_auth_eq mk2_ (c1_, c2_)).
  skip => /> /#.
  call (: Game3.sk1{1} = B3.sk1{2} /\ Game3.sk2{1} = B3.sk2{2} /\ Game3.c1_star{1} = B3.c1_star{2} /\ Game3.c2_star{1} = B3.c2_star{2} /\ Game3.t1_star{1} = B3.t1_star{2} /\ Game3.t2_star{1} = B3.t2_star{2} /\ Game3.ek2_star{1} = B3.ek2_star{2} /\ Game3.t2_star{1} = mac_auth (fst Game3.ek2_star{1}) (Game3.c1_star{1}, Game3.c2_star{1}) /\ OTSUFCMAM_Oracles_Ideal.m_star{2} = (B3.c1_star{2}, B3.c2_star{2}) /\ OTSUFCMAM_Oracles_Ideal.t_star{2} = B3.t1_star{2} /\ ={glob E_MAC}).
  proc.
  sp; if => //; sp.
  case (c1{1} = Game3.c1_star{1}).
  rcondf{1} 1.
  by move=> &m; skip => /> /#.
  rcondt{2} 1.
  by move=> &m; skip => /> /#.
  inline{2} 1.
  seq 0 5 : (#pre /\ verify1{2} = (c2{2} = B3.c2_star{2} /\ t1{2} = B3.t1_star{2})).
  by wp; skip => /> /#.
  case (c2{1} = Game3.c2_star{1}).
  rcondt{2} 2.
  by move=> &m; wp; skip => /> /#.
  sp.
  rcondt{2} 1.
  by move=> &m; skip => /> /#.
  sp.
  wp.
  exlim mk2{2}, c1{2}, c2{2}, t2{2}, (glob E_MAC){2} => mk2_ c1_ c2_ t2_ ge_.
  call{2} (mac_verify_glob_phoare mk2_ (c1_, c2_) t2_ ge_).
  wp; skip => /> /#.
  seq 0 1 : (#pre /\ k1'{2} = B3.k1{2}).
  by wp; skip => /> /#.
  rcondf{2} 1.
  by move=> &m; skip => /> /#.
  seq 0 1 : (#pre).
  call{2} (: true ==> true).
  apply E_KEM2_decaps_ll.
  skip => //.
  if{2}.
  wp.
  exlim (glob E_MAC){2} => ge_.
  call{2} (E_MAC_verify_glob_ll ge_).
  wp; skip => /> /#.
  by skip => /> /#.
  rcondt{1} 1.
  by move=> &m; skip => /> /#.
  rcondf{1} 2.
  by move=> &m; call (: true); skip => /> /#.
  rcondf{2} 1.
  by move=> &m; skip => /> /#.
  seq 1 1 : (#pre /\ dk1{1} = dk1{2}).
  exlim Game3.sk1{1}, c1{1} => sk1_ c1_.
  call (decaps1_eq sk1_ c1_).
  skip => /> /#.
  if=>//.
  seq 1 1 : (#pre /\ mk1{1} = mk1{2} /\ k1{1} = k1'{2}).
  by wp; skip => /> /#.
  case (c2{1} = Game3.c2_star{1}).
  seq 1 0 : (#pre).
  call{1} (: true ==> true).
  apply E_KEM2_decaps_ll.
  by skip => //.
  rcondt{1} 1.
  by move=> &m; skip => /> /#.
  rcondt{2} 1.
  by move=> &m; skip => /> /#.
  sp.
  if=>//.
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
  exlim Game3.sk2{1}, c2{1} => sk2_ c2_.
  wp.
  rcondf{2} 1.
  by move=> &m; skip => /> /#.
  exlim Game3.sk2{1}, c2{1} => sk2__ c2__.
  call (decaps2_eq sk2__ c2__).
  skip => /> /#.
  rcondf{1} 1.
  by move=> &m; skip => /> /#.
  if=>//.
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  skip => /> /#.
qed.

local lemma Eq_generate_Real_Ideal (m_ : ctxt1 * ctxt2):
  equiv[OTSUFCMAM_Oracles_Real(E_MAC).generate ~
        OTSUFCMAM_Oracles_Ideal(E_MAC).generate :
    ={arg, glob E_MAC} /\
    arg{1} = m_ /\
    !OTSUFCMAM_Oracles_Real.generated{1} /\
    !OTSUFCMAM_Oracles_Ideal.generated{2}
    ==>
    ={res, glob E_MAC} /\
    OTSUFCMAM_Oracles_Real.generated{1} /\
    OTSUFCMAM_Oracles_Ideal.generated{2} /\
    OTSUFCMAM_Oracles_Real.k{1} = OTSUFCMAM_Oracles_Ideal.k{2} /\
    OTSUFCMAM_Oracles_Real.m_star{1} = m_ /\
    OTSUFCMAM_Oracles_Ideal.m_star{2} = m_ /\
    OTSUFCMAM_Oracles_Real.t_star{1} = mac_auth OTSUFCMAM_Oracles_Real.k{1} m_ /\
    OTSUFCMAM_Oracles_Ideal.t_star{2} = OTSUFCMAM_Oracles_Real.t_star{1} /\
    res{1} = Some OTSUFCMAM_Oracles_Real.t_star{1}].
proof.
proc.
rcondt{1} 2.
move=> &m; wp; skip => /> /#.
rcondt{2} 2.
move=> &m; wp; skip => /> /#.
seq 3 3 : (m{1} = m{2} /\ (glob E_MAC){1} = (glob E_MAC){2} /\ m{1} = m_ /\ OTSUFCMAM_Oracles_Real.generated{1} /\ OTSUFCMAM_Oracles_Ideal.generated{2} /\ OTSUFCMAM_Oracles_Real.k{1} = OTSUFCMAM_Oracles_Ideal.k{2}).
wp; call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
wp.
exlim OTSUFCMAM_Oracles_Real.k{1}, m{1} => k_ mm_.
wp.
sp.
call (mac_auth_eq k_ mm_).
skip => /> /#.
qed.

local lemma Eq_OTSUFCMAM_Real_Ideal: equiv[OTSUFCMAM_Real(E_MAC, B3).run ~ OTSUFCMAM_Ideal(E_MAC, B3).run : ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> !OTSUFCMAM_Bad.flag{1} => B3.b{1} = B3.b{2}].
proof.
proc.
inline{1} 1.
inline{2} 1.
inline{1} 3.
inline{2} 3.
seq 8 8 : ((glob A){1} = (glob A){2} /\ (glob E_KEM1){1} = (glob E_KEM1){2} /\ (glob E_KEM2){1} = (glob E_KEM2){2} /\ (glob E_MAC){1} = (glob E_MAC){2} /\ !OTSUFCMAM_Bad.flag{1} /\ !OTSUFCMAM_Bad.flag{2} /\ !OTSUFCMAM_Oracles_Real.generated{1} /\ !OTSUFCMAM_Oracles_Ideal.generated{2} /\ pk1{1} = pk1{2} /\ pk2{1} = pk2{2} /\ B3.sk1{1} = B3.sk1{2} /\ B3.sk2{1} = B3.sk2{2} /\ B3.c1_star{1} = B3.c1_star{2} /\ B3.c2_star{1} = B3.c2_star{2} /\ B3.k1{1} = B3.k1{2} /\ B3.ek2_star{1} = B3.ek2_star{2} /\ mk2{1} = mk2{2} /\ k2{1} = k2{2}).
wp.
call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
sim.
rnd.
wp.
call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
sim.
call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
sim.
call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
sim.
wp; skip => /> /#.
seq 1 1 : ((glob A){1} = (glob A){2} /\ (glob E_KEM1){1} = (glob E_KEM1){2} /\ (glob E_KEM2){1} = (glob E_KEM2){2} /\ (glob E_MAC){1} = (glob E_MAC){2} /\ !OTSUFCMAM_Bad.flag{1} /\ !OTSUFCMAM_Bad.flag{2} /\ pk1{1} = pk1{2} /\ pk2{1} = pk2{2} /\ B3.sk1{1} = B3.sk1{2} /\ B3.sk2{1} = B3.sk2{2} /\ B3.c1_star{1} = B3.c1_star{2} /\ B3.c2_star{1} = B3.c2_star{2} /\ B3.k1{1} = B3.k1{2} /\ B3.ek2_star{1} = B3.ek2_star{2} /\ mk2{1} = mk2{2} /\ k2{1} = k2{2} /\ OTSUFCMAM_Oracles_Real.generated{1} /\ OTSUFCMAM_Oracles_Ideal.generated{2} /\ OTSUFCMAM_Oracles_Real.k{1} = OTSUFCMAM_Oracles_Ideal.k{2} /\ OTSUFCMAM_Oracles_Real.m_star{1} = (B3.c1_star{1}, B3.c2_star{1}) /\ OTSUFCMAM_Oracles_Ideal.m_star{2} = (B3.c1_star{2}, B3.c2_star{2}) /\ OTSUFCMAM_Oracles_Real.t_star{1} = mac_auth OTSUFCMAM_Oracles_Real.k{1} (B3.c1_star{1}, B3.c2_star{1}) /\ OTSUFCMAM_Oracles_Ideal.t_star{2} = OTSUFCMAM_Oracles_Real.t_star{1} /\ t1_star_opt{1} = Some OTSUFCMAM_Oracles_Real.t_star{1} /\ t1_star_opt{1} = t1_star_opt{2}).
exlim (B3.c1_star{1}, B3.c2_star{1}) => mm_.
call (Eq_generate_Real_Ideal mm_).
skip => /> /#.
seq 2 2 : ((glob A){1} = (glob A){2} /\ (glob E_KEM1){1} = (glob E_KEM1){2} /\ (glob E_KEM2){1} = (glob E_KEM2){2} /\ (glob E_MAC){1} = (glob E_MAC){2} /\ !OTSUFCMAM_Bad.flag{1} /\ !OTSUFCMAM_Bad.flag{2} /\ pk1{1} = pk1{2} /\ pk2{1} = pk2{2} /\ B3.sk1{1} = B3.sk1{2} /\ B3.sk2{1} = B3.sk2{2} /\ B3.c1_star{1} = B3.c1_star{2} /\ B3.c2_star{1} = B3.c2_star{2} /\ B3.k1{1} = B3.k1{2} /\ B3.ek2_star{1} = B3.ek2_star{2} /\ mk2{1} = mk2{2} /\ k2{1} = k2{2} /\ OTSUFCMAM_Oracles_Real.k{1} = OTSUFCMAM_Oracles_Ideal.k{2} /\ OTSUFCMAM_Oracles_Real.m_star{1} = (B3.c1_star{1}, B3.c2_star{1}) /\ OTSUFCMAM_Oracles_Ideal.m_star{2} = (B3.c1_star{2}, B3.c2_star{2}) /\ OTSUFCMAM_Oracles_Real.t_star{1} = mac_auth OTSUFCMAM_Oracles_Real.k{1} (B3.c1_star{1}, B3.c2_star{1}) /\ OTSUFCMAM_Oracles_Ideal.t_star{2} = OTSUFCMAM_Oracles_Real.t_star{1} /\ B3.t1_star{1} = OTSUFCMAM_Oracles_Real.t_star{1} /\ B3.t1_star{1} = B3.t1_star{2} /\ B3.t2_star{1} = B3.t2_star{2} /\ B3.t2_star{1} = mac_auth mk2{1} (B3.c1_star{1}, B3.c2_star{1})).
sp.
exlim mk2{1}, (B3.c1_star{1}, B3.c2_star{1}) => mk2_ mm2_.
call (mac_auth_eq mk2_ mm2_).
skip => /> /#.
symmetry.
call (: OTSUFCMAM_Bad.flag, ={glob E_KEM1, glob E_KEM2, glob E_MAC} /\ B3.sk1{1} = B3.sk1{2} /\ B3.sk2{1} = B3.sk2{2} /\ B3.c1_star{1} = B3.c1_star{2} /\ B3.c2_star{1} = B3.c2_star{2} /\ B3.t1_star{1} = B3.t1_star{2} /\ B3.t2_star{1} = B3.t2_star{2} /\ B3.ek2_star{1} = B3.ek2_star{2} /\ B3.k1{1} = B3.k1{2} /\ OTSUFCMAM_Oracles_Ideal.k{1} = OTSUFCMAM_Oracles_Real.k{2} /\ OTSUFCMAM_Oracles_Ideal.m_star{1} = (B3.c1_star{1}, B3.c2_star{1}) /\ OTSUFCMAM_Oracles_Real.m_star{2} = (B3.c1_star{2}, B3.c2_star{2}) /\ OTSUFCMAM_Oracles_Real.t_star{2} = mac_auth OTSUFCMAM_Oracles_Real.k{2} (B3.c1_star{2}, B3.c2_star{2}) /\ OTSUFCMAM_Oracles_Ideal.t_star{1} = OTSUFCMAM_Oracles_Real.t_star{2}).
apply A_ll.
proc.
sp; if=>//; sp.
case (c1{1} = B3.c1_star{1}).
if=>//.
inline{1} 1.
inline{2} 1.
seq 5 5 : (((glob E_KEM1){1} = (glob E_KEM1){2} /\ (glob E_KEM2){1} = (glob E_KEM2){2} /\ (glob E_MAC){1} = (glob E_MAC){2}) /\ B3.sk1{1} = B3.sk1{2} /\ B3.sk2{1} = B3.sk2{2} /\ B3.c1_star{1} = B3.c1_star{2} /\ B3.c2_star{1} = B3.c2_star{2} /\ B3.t1_star{1} = B3.t1_star{2} /\ B3.t2_star{1} = B3.t2_star{2} /\ B3.ek2_star{1} = B3.ek2_star{2} /\ B3.k1{1} = B3.k1{2} /\ OTSUFCMAM_Oracles_Ideal.k{1} = OTSUFCMAM_Oracles_Real.k{2} /\ OTSUFCMAM_Oracles_Ideal.m_star{1} = (B3.c1_star{1}, B3.c2_star{1}) /\ OTSUFCMAM_Oracles_Real.m_star{2} = (B3.c1_star{2}, B3.c2_star{2}) /\ OTSUFCMAM_Oracles_Real.t_star{2} = mac_auth OTSUFCMAM_Oracles_Real.k{2} (B3.c1_star{2}, B3.c2_star{2}) /\ OTSUFCMAM_Oracles_Ideal.t_star{1} = OTSUFCMAM_Oracles_Real.t_star{2} /\ c1{1} = c1{2} /\ c2{1} = c2{2} /\ t2{1} = t2{2} /\ c1{1} = B3.c1_star{1} /\ k{1} = None<:key> /\ k{2} = None<:key> /\ (!OTSUFCMAM_Bad.flag{2} => verify1{1} = verify1{2})).
sp.
exlim OTSUFCMAM_Oracles_Real.k{2}, m{2}, t{2}, (glob E_MAC){2} => k_ m_ t_ ge_.
wp.
call{2} (mac_verify_glob_phoare k_ m_ t_ ge_).
skip => /> /#.
sp.
if=>//.
sp; if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
sim.
skip => /> /#.
sp; if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
seq 1 1 : (#pre /\ dk1{1} = dk1{2}).
call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
sim.
skip => /> /#.
if=>//.
wp.
case (c2{1} = B3.c2_star{1}).
sp; if=>//.
sp; if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
sim.
skip => /> /#.
if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
sp; if=>//.
seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
wp; skip => /> /#.
conseq (_: false ==> true).
smt().
smt().
conseq (: false ==> true).
exfalso.
seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
sim.
skip => /> /#.
if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
sp; if=>//.
exfalso.
smt().
seq 1 1 : (#pre /\ dk1{1} = dk1{2}).
call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
sim.
skip => /> /#.
if=>//.
sp.
case (c2{1} = B3.c2_star{1}).
sp; if=>//.
wp.
sp.
if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
sim.
skip => /> /#.
if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
sp.
if=>//.
exfalso.
smt().
seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
sim.
skip => /> /#.
if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
move=> &2 _.
islossless.
apply E_MAC_verify_ll.
apply E_KEM2_decaps_ll.
apply E_MAC_verify_ll.
apply E_MAC_verify_ll.
apply E_KEM2_decaps_ll.
apply E_KEM1_decaps_ll.
proc.
sp; if=>//.
sp; if=>//.
wp.
case (c2 = B3.c2_star).
seq 1 : (OTSUFCMAM_Bad.flag).
call (: OTSUFCMAM_Bad.flag ==> OTSUFCMAM_Bad.flag).
proc.
wp.
call (: true).
skip => /> /#.
skip => /> /#.
call (: OTSUFCMAM_Bad.flag ==> OTSUFCMAM_Bad.flag).
proc.
wp.
call E_MAC_verify_ll.
skip => /> /#.
skip => /> /#.
seq 2 : (OTSUFCMAM_Bad.flag).
sp; if=>//.
sp.
if=>//.
wp; skip => /> /#.
call E_KEM2_decaps_ll.
skip => /> /#.
if=>//.
wp; call E_MAC_verify_ll.
wp; skip => /> /#.
hoare.
sp; if=>//.
wp; skip => /> /#.
call (: true).
skip => /> /#.
move=> &2 _ /#.
hoare.
call (: OTSUFCMAM_Bad.flag ==> OTSUFCMAM_Bad.flag).
proc.
wp; call(:true); skip => /> /#.
skip => /> /#.
move=> &2 _ /#.
seq 1 : (OTSUFCMAM_Bad.flag).
call (: OTSUFCMAM_Bad.flag ==> OTSUFCMAM_Bad.flag).
proc.
wp; call(:true); skip => /> /#.
skip => /> /#.
call (: OTSUFCMAM_Bad.flag ==> OTSUFCMAM_Bad.flag).
proc.
wp; call E_MAC_verify_ll; skip => /> /#.
skip => /> /#.
sp; if=>//.
sp; if=>//.
wp.
call E_MAC_verify_ll.
wp; skip => /> /#.
seq 1 : (OTSUFCMAM_Bad.flag).
call (: true).
skip => //.
call E_KEM2_decaps_ll.
skip => /> /#.
if=>//.
wp.
call E_MAC_verify_ll.
wp; skip => /> /#.
hoare.
call (: true).
skip => /> /#.
move=> &2 _ /#.
hoare.
call (: OTSUFCMAM_Bad.flag ==> OTSUFCMAM_Bad.flag).
proc.
wp; call(:true); skip => /> /#.
skip => /> /#.
move=> &2 _ /#.
seq 1 : (OTSUFCMAM_Bad.flag).
call (: true).
skip => //.
call E_KEM1_decaps_ll.
skip => /> /#.
if=>//.
sp; if=>//.
sp; if=>//.
wp.
call E_MAC_verify_ll.
call E_MAC_verify_ll.
wp; skip => /> /#.
seq 1 : (OTSUFCMAM_Bad.flag).
call (: true).
skip => //.
call E_KEM2_decaps_ll.
skip => /> /#.
if=>//.
wp.
call E_MAC_verify_ll.
call E_MAC_verify_ll.
wp; skip => /> /#.
hoare.
call (: true).
skip => /> /#.
move=> &2 _ /#.
hoare.
call (: true).
skip => /> /#.
move=> &2 _ /#.
skip => /> /#.
qed.

local lemma Ideal_flag_never_set &m: Pr[OTSUFCMAM_Ideal(E_MAC, B3).run() @ &m : res] = 0%r.
proof.
byphoare => //.
proc.
hoare.
seq 1 : (!OTSUFCMAM_Bad.flag).
inline 1.
wp; skip => /> /#.
inline *.
seq 12 : (!OTSUFCMAM_Bad.flag).
wp.
call (: true).
wp.
seq 8 : (!OTSUFCMAM_Bad.flag).
wp.
call (: true).
rnd.
wp.
call (: true).
call (: true).
call (: true).
skip => //.
if.
wp.
call (: true).
wp.
call (: true).
wp; skip => //.
skip => //.
call (: !OTSUFCMAM_Bad.flag).
proc.
sp; if=>//; sp.
case (c1{hr} = B3.c1_star).
if.
seq 1 : (!OTSUFCMAM_Bad.flag).
inline 1.
wp; skip => /> /#.
seq 3 : (!OTSUFCMAM_Bad.flag).
wp.
sp; if=>//.
sp; if=>//.
wp; call (: true); wp; skip => //.
wp.
seq 1 : (!OTSUFCMAM_Bad.flag).
call (: true).
skip => //.
if.
wp; call (: true); wp; skip => //.
skip => //.
skip => //.
exfalso.
smt().
if.
exfalso.
smt().
seq 1 : (!OTSUFCMAM_Bad.flag).
call (: true).
skip => //.
if.
sp; if=>//.
sp; if=>//.
wp; call(:true); call(:true); wp; skip => //.
seq 1 : (!OTSUFCMAM_Bad.flag).
call (: true).
skip => //.
if.
wp; call(:true); call(:true); wp; skip => //.
skip => //.
skip => //.
skip => //.
qed.

local lemma Ideal_flag_never_set_R &m: Pr[OTSUFCMAM_Ideal(E_MAC, B3R).run() @ &m : res] = 0%r.
proof.
byphoare => //.
proc.
hoare.
seq 1 : (!OTSUFCMAM_Bad.flag).
inline 1.
wp; skip => /> /#.
inline *.
seq 12 : (!OTSUFCMAM_Bad.flag).
wp.
call (: true).
wp.
seq 8 : (!OTSUFCMAM_Bad.flag).
wp.
call (: true).
rnd.
wp.
call (: true).
call (: true).
call (: true).
skip => //.
if.
wp.
call (: true).
wp.
call (: true).
wp; skip => //.
skip => //.
call (: !OTSUFCMAM_Bad.flag).
proc.
sp; if=>//; sp.
case (c1{hr} = B3R.c1_star).
if.
seq 1 : (!OTSUFCMAM_Bad.flag).
inline 1.
wp; skip => /> /#.
seq 3 : (!OTSUFCMAM_Bad.flag).
wp.
sp; if=>//.
sp; if=>//.
wp; call (: true); wp; skip => //.
wp.
seq 1 : (!OTSUFCMAM_Bad.flag).
call (: true).
skip => //.
if.
wp; call (: true); wp; skip => //.
skip => //.
skip => //.
exfalso.
smt().
if.
exfalso.
smt().
seq 1 : (!OTSUFCMAM_Bad.flag).
call (: true).
skip => //.
if.
sp; if=>//.
sp; if=>//.
wp; call(:true); call(:true); wp; skip => //.
seq 1 : (!OTSUFCMAM_Bad.flag).
call (: true).
skip => //.
if.
wp; call(:true); call(:true); wp; skip => //.
skip => //.
skip => //.
rnd.
skip => //.
qed.

local lemma Eq_OTSUFCMAM_Real_Ideal_R: equiv[OTSUFCMAM_Real(E_MAC, B3R).run ~ OTSUFCMAM_Ideal(E_MAC, B3R).run : ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> !OTSUFCMAM_Bad.flag{1} => B3R.b{1} = B3R.b{2}].
proof.
proc.
inline{1} 1.
inline{2} 1.
inline{1} 3.
inline{2} 3.
seq 8 8 : ((glob A){1} = (glob A){2} /\ (glob E_KEM1){1} = (glob E_KEM1){2} /\ (glob E_KEM2){1} = (glob E_KEM2){2} /\ (glob E_MAC){1} = (glob E_MAC){2} /\ !OTSUFCMAM_Bad.flag{1} /\ !OTSUFCMAM_Bad.flag{2} /\ !OTSUFCMAM_Oracles_Real.generated{1} /\ !OTSUFCMAM_Oracles_Ideal.generated{2} /\ pk1{1} = pk1{2} /\ pk2{1} = pk2{2} /\ B3R.sk1{1} = B3R.sk1{2} /\ B3R.sk2{1} = B3R.sk2{2} /\ B3R.c1_star{1} = B3R.c1_star{2} /\ B3R.c2_star{1} = B3R.c2_star{2} /\ B3R.k1{1} = B3R.k1{2} /\ B3R.ek2_star{1} = B3R.ek2_star{2} /\ mk2{1} = mk2{2} /\ k2{1} = k2{2}).
wp.
call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
sim.
rnd.
wp.
call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
sim.
call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
sim.
call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
sim.
wp; skip => /> /#.
seq 1 1 : ((glob A){1} = (glob A){2} /\ (glob E_KEM1){1} = (glob E_KEM1){2} /\ (glob E_KEM2){1} = (glob E_KEM2){2} /\ (glob E_MAC){1} = (glob E_MAC){2} /\ !OTSUFCMAM_Bad.flag{1} /\ !OTSUFCMAM_Bad.flag{2} /\ pk1{1} = pk1{2} /\ pk2{1} = pk2{2} /\ B3R.sk1{1} = B3R.sk1{2} /\ B3R.sk2{1} = B3R.sk2{2} /\ B3R.c1_star{1} = B3R.c1_star{2} /\ B3R.c2_star{1} = B3R.c2_star{2} /\ B3R.k1{1} = B3R.k1{2} /\ B3R.ek2_star{1} = B3R.ek2_star{2} /\ mk2{1} = mk2{2} /\ k2{1} = k2{2} /\ OTSUFCMAM_Oracles_Real.generated{1} /\ OTSUFCMAM_Oracles_Ideal.generated{2} /\ OTSUFCMAM_Oracles_Real.k{1} = OTSUFCMAM_Oracles_Ideal.k{2} /\ OTSUFCMAM_Oracles_Real.m_star{1} = (B3R.c1_star{1}, B3R.c2_star{1}) /\ OTSUFCMAM_Oracles_Ideal.m_star{2} = (B3R.c1_star{2}, B3R.c2_star{2}) /\ OTSUFCMAM_Oracles_Real.t_star{1} = mac_auth OTSUFCMAM_Oracles_Real.k{1} (B3R.c1_star{1}, B3R.c2_star{1}) /\ OTSUFCMAM_Oracles_Ideal.t_star{2} = OTSUFCMAM_Oracles_Real.t_star{1} /\ t1_star_opt{1} = Some OTSUFCMAM_Oracles_Real.t_star{1} /\ t1_star_opt{1} = t1_star_opt{2}).
exlim (B3R.c1_star{1}, B3R.c2_star{1}) => mm_.
call (Eq_generate_Real_Ideal mm_).
skip => /> /#.
seq 2 2 : ((glob A){1} = (glob A){2} /\ (glob E_KEM1){1} = (glob E_KEM1){2} /\ (glob E_KEM2){1} = (glob E_KEM2){2} /\ (glob E_MAC){1} = (glob E_MAC){2} /\ !OTSUFCMAM_Bad.flag{1} /\ !OTSUFCMAM_Bad.flag{2} /\ pk1{1} = pk1{2} /\ pk2{1} = pk2{2} /\ B3R.sk1{1} = B3R.sk1{2} /\ B3R.sk2{1} = B3R.sk2{2} /\ B3R.c1_star{1} = B3R.c1_star{2} /\ B3R.c2_star{1} = B3R.c2_star{2} /\ B3R.k1{1} = B3R.k1{2} /\ B3R.ek2_star{1} = B3R.ek2_star{2} /\ mk2{1} = mk2{2} /\ k2{1} = k2{2} /\ OTSUFCMAM_Oracles_Real.k{1} = OTSUFCMAM_Oracles_Ideal.k{2} /\ OTSUFCMAM_Oracles_Real.m_star{1} = (B3R.c1_star{1}, B3R.c2_star{1}) /\ OTSUFCMAM_Oracles_Ideal.m_star{2} = (B3R.c1_star{2}, B3R.c2_star{2}) /\ OTSUFCMAM_Oracles_Real.t_star{1} = mac_auth OTSUFCMAM_Oracles_Real.k{1} (B3R.c1_star{1}, B3R.c2_star{1}) /\ OTSUFCMAM_Oracles_Ideal.t_star{2} = OTSUFCMAM_Oracles_Real.t_star{1} /\ B3R.t1_star{1} = OTSUFCMAM_Oracles_Real.t_star{1} /\ B3R.t1_star{1} = B3R.t1_star{2} /\ B3R.t2_star{1} = B3R.t2_star{2} /\ B3R.t2_star{1} = mac_auth mk2{1} (B3R.c1_star{1}, B3R.c2_star{1})).
sp.
exlim mk2{1}, (B3R.c1_star{1}, B3R.c2_star{1}) => mk2_ mm2_.
call (mac_auth_eq mk2_ mm2_).
skip => /> /#.
seq 1 1 : (#pre /\ k{1}=k{2}).
rnd.
skip => /> /#.
symmetry.
call (: OTSUFCMAM_Bad.flag, ={glob E_KEM1, glob E_KEM2, glob E_MAC} /\ B3R.sk1{1} = B3R.sk1{2} /\ B3R.sk2{1} = B3R.sk2{2} /\ B3R.c1_star{1} = B3R.c1_star{2} /\ B3R.c2_star{1} = B3R.c2_star{2} /\ B3R.t1_star{1} = B3R.t1_star{2} /\ B3R.t2_star{1} = B3R.t2_star{2} /\ B3R.ek2_star{1} = B3R.ek2_star{2} /\ B3R.k1{1} = B3R.k1{2} /\ OTSUFCMAM_Oracles_Ideal.k{1} = OTSUFCMAM_Oracles_Real.k{2} /\ OTSUFCMAM_Oracles_Ideal.m_star{1} = (B3R.c1_star{1}, B3R.c2_star{1}) /\ OTSUFCMAM_Oracles_Real.m_star{2} = (B3R.c1_star{2}, B3R.c2_star{2}) /\ OTSUFCMAM_Oracles_Real.t_star{2} = mac_auth OTSUFCMAM_Oracles_Real.k{2} (B3R.c1_star{2}, B3R.c2_star{2}) /\ OTSUFCMAM_Oracles_Ideal.t_star{1} = OTSUFCMAM_Oracles_Real.t_star{2}).
apply A_ll.
proc.
sp; if=>//; sp.
case (c1{1} = B3R.c1_star{1}).
if=>//.
inline{1} 1.
inline{2} 1.
seq 5 5 : (((glob E_KEM1){1} = (glob E_KEM1){2} /\ (glob E_KEM2){1} = (glob E_KEM2){2} /\ (glob E_MAC){1} = (glob E_MAC){2}) /\ B3R.sk1{1} = B3R.sk1{2} /\ B3R.sk2{1} = B3R.sk2{2} /\ B3R.c1_star{1} = B3R.c1_star{2} /\ B3R.c2_star{1} = B3R.c2_star{2} /\ B3R.t1_star{1} = B3R.t1_star{2} /\ B3R.t2_star{1} = B3R.t2_star{2} /\ B3R.ek2_star{1} = B3R.ek2_star{2} /\ B3R.k1{1} = B3R.k1{2} /\ OTSUFCMAM_Oracles_Ideal.k{1} = OTSUFCMAM_Oracles_Real.k{2} /\ OTSUFCMAM_Oracles_Ideal.m_star{1} = (B3R.c1_star{1}, B3R.c2_star{1}) /\ OTSUFCMAM_Oracles_Real.m_star{2} = (B3R.c1_star{2}, B3R.c2_star{2}) /\ OTSUFCMAM_Oracles_Real.t_star{2} = mac_auth OTSUFCMAM_Oracles_Real.k{2} (B3R.c1_star{2}, B3R.c2_star{2}) /\ OTSUFCMAM_Oracles_Ideal.t_star{1} = OTSUFCMAM_Oracles_Real.t_star{2} /\ c1{1} = c1{2} /\ c2{1} = c2{2} /\ t2{1} = t2{2} /\ c1{1} = B3R.c1_star{1} /\ k{1} = None<:key> /\ k{2} = None<:key> /\ (!OTSUFCMAM_Bad.flag{2} => verify1{1} = verify1{2})).
sp.
exlim OTSUFCMAM_Oracles_Real.k{2}, m{2}, t{2}, (glob E_MAC){2} => k_ m_ t_ ge_.
wp.
call{2} (mac_verify_glob_phoare k_ m_ t_ ge_).
skip => /> /#.
sp.
if=>//.
sp; if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
sim.
skip => /> /#.
sp; if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
seq 1 1 : (#pre /\ dk1{1} = dk1{2}).
call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
sim.
skip => /> /#.
if=>//.
wp.
case (c2{1} = B3R.c2_star{1}).
sp; if=>//.
sp; if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
sim.
skip => /> /#.
if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
sp; if=>//.
seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
wp; skip => /> /#.
conseq (_: false ==> true).
smt().
smt().
conseq (: false ==> true).
exfalso.
seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
sim.
skip => /> /#.
if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
sp; if=>//.
exfalso.
smt().
seq 1 1 : (#pre /\ dk1{1} = dk1{2}).
call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
sim.
skip => /> /#.
if=>//.
sp.
case (c2{1} = B3R.c2_star{1}).
sp; if=>//.
wp.
sp.
if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
sim.
skip => /> /#.
if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
sp.
if=>//.
exfalso.
smt().
seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
sim.
skip => /> /#.
if=>//.
wp.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
sim.
wp; skip => /> /#.
move=> &2 _.
islossless.
apply E_MAC_verify_ll.
apply E_KEM2_decaps_ll.
apply E_MAC_verify_ll.
apply E_MAC_verify_ll.
apply E_KEM2_decaps_ll.
apply E_KEM1_decaps_ll.
proc.
sp; if=>//.
sp; if=>//.
wp.
case (c2 = B3R.c2_star).
seq 1 : (OTSUFCMAM_Bad.flag).
call (: OTSUFCMAM_Bad.flag ==> OTSUFCMAM_Bad.flag).
proc.
wp.
call (: true).
skip => /> /#.
skip => /> /#.
call (: OTSUFCMAM_Bad.flag ==> OTSUFCMAM_Bad.flag).
proc.
wp.
call E_MAC_verify_ll.
skip => /> /#.
skip => /> /#.
seq 2 : (OTSUFCMAM_Bad.flag).
sp; if=>//.
sp.
if=>//.
wp; skip => /> /#.
call E_KEM2_decaps_ll.
skip => /> /#.
if=>//.
wp; call E_MAC_verify_ll.
wp; skip => /> /#.
hoare.
sp; if=>//.
wp; skip => /> /#.
call (: true).
skip => /> /#.
move=> &2 _ /#.
hoare.
call (: OTSUFCMAM_Bad.flag ==> OTSUFCMAM_Bad.flag).
proc.
wp; call(:true); skip => /> /#.
skip => /> /#.
move=> &2 _ /#.
seq 1 : (OTSUFCMAM_Bad.flag).
call (: OTSUFCMAM_Bad.flag ==> OTSUFCMAM_Bad.flag).
proc.
wp; call(:true); skip => /> /#.
skip => /> /#.
call (: OTSUFCMAM_Bad.flag ==> OTSUFCMAM_Bad.flag).
proc.
wp; call E_MAC_verify_ll; skip => /> /#.
skip => /> /#.
sp; if=>//.
sp; if=>//.
wp.
call E_MAC_verify_ll.
wp; skip => /> /#.
seq 1 : (OTSUFCMAM_Bad.flag).
call (: true).
skip => //.
call E_KEM2_decaps_ll.
skip => /> /#.
if=>//.
wp.
call E_MAC_verify_ll.
wp; skip => /> /#.
hoare.
call (: true).
skip => /> /#.
move=> &2 _ /#.
hoare.
call (: OTSUFCMAM_Bad.flag ==> OTSUFCMAM_Bad.flag).
proc.
wp; call(:true); skip => /> /#.
skip => /> /#.
move=> &2 _ /#.
seq 1 : (OTSUFCMAM_Bad.flag).
call (: true).
skip => //.
call E_KEM1_decaps_ll.
skip => /> /#.
if=>//.
sp; if=>//.
sp; if=>//.
wp.
call E_MAC_verify_ll.
call E_MAC_verify_ll.
wp; skip => /> /#.
seq 1 : (OTSUFCMAM_Bad.flag).
call (: true).
skip => //.
call E_KEM2_decaps_ll.
skip => /> /#.
if=>//.
wp.
call E_MAC_verify_ll.
call E_MAC_verify_ll.
wp; skip => /> /#.
hoare.
call (: true).
skip => /> /#.
move=> &2 _ /#.
hoare.
call (: true).
skip => /> /#.
move=> &2 _ /#.
skip => /> /#.
qed.
local lemma Eq_Game2Rs_OTSUFCMAM_Real:
  equiv[Game2Rs.run ~ OTSUFCMAM_Real(E_MAC, B3R).run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> res{1} = B3R.b{2}].
proof.
  proc.
  inline{2} *.
  seq 0 2 : (#pre /\ !OTSUFCMAM_Oracles_Real.generated{2}).
  by wp; skip => /> /#.
  seq 3 3 : (#pre /\ pk1{1}=pk1{2} /\ pk2{1}=pk2{2} /\ Game2R.sk1{1}=B3R.sk1{2} /\ Game2R.sk2{1}=B3R.sk2{2} /\ Game2R.c1_star{1}=B3R.c1_star{2}).
  call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
  sim.
  call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
  sim.
  call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
  sim.
  skip => /> /#.
  swap{2} 1 1.
  seq 1 1 : (#pre /\ ek2{1} = B3R.ek2_star{2} /\ Game2R.c2_star{1} = B3R.c2_star{2}).
  call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
  sim.
  skip => /> /#.
  swap{1} 1 1.
  seq 1 1 : (#pre /\ k1{1} = B3R.k1{2}).
  rnd.
  skip => /> /#.
  rcondt{2} 4.
  by move=> &m; wp; skip => /> /#.
  swap{2} 5 -4.
  seq 1 1 : (#pre /\ mk1{1} = OTSUFCMAM_Oracles_Real.k{2}).
  symmetry.
  exlim (glob E_MAC){1} => ge_.
  call (E_MAC_keygen_dmkey ge_).
  skip => /> /#.
  seq 4 5 : (((glob A){1} = (glob A){2} /\ (glob E_KEM1){1} = (glob E_KEM1){2} /\ (glob E_KEM2){1} = (glob E_KEM2){2} /\ (glob E_MAC){1} = (glob E_MAC){2}) /\ pk1{1} = pk1{2} /\ pk2{1} = pk2{2} /\ Game2R.sk1{1} = B3R.sk1{2} /\ Game2R.sk2{1} = B3R.sk2{2} /\ k1{1} = B3R.k1{2} /\ Game2R.c1_star{1} = B3R.c1_star{2} /\ Game2R.c2_star{1} = B3R.c2_star{2} /\ mk1{1} = OTSUFCMAM_Oracles_Real.k{2} /\ mk2{1} = mk2{2} /\ k2{1} = k2{2} /\ Game2R.ek1_star{1} = (OTSUFCMAM_Oracles_Real.k{2}, B3R.k1{2}) /\ Game2R.ek2_star{1} = B3R.ek2_star{2} /\ m{2} = (B3R.c1_star{2}, B3R.c2_star{2})).
  wp; skip => /> /#.
  seq 1 1 : (#pre /\ Game2R.t1_star{1} = OTSUFCMAM_Oracles_Real.t_star{2}).
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  skip => /> /#.
  seq 0 3 : (#pre /\ B3R.t1_star{2} = OTSUFCMAM_Oracles_Real.t_star{2}).
  by wp; skip => /> /#.
  seq 1 1 : (#pre /\ Game2R.t2_star{1} = B3R.t2_star{2}).
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  skip => /> /#.
seq 1 1 : (#pre /\ k{1}=k{2}).
rnd.
skip => /> /#.
  call (: Game2R.sk1{1} = B3R.sk1{2} /\ Game2R.sk2{1} = B3R.sk2{2} /\ Game2R.c1_star{1} = B3R.c1_star{2} /\ Game2R.c2_star{1} = B3R.c2_star{2} /\ Game2R.t1_star{1} = B3R.t1_star{2} /\ Game2R.t2_star{1} = B3R.t2_star{2} /\ Game2R.ek1_star{1} = (OTSUFCMAM_Oracles_Real.k{2}, B3R.k1{2}) /\ Game2R.ek2_star{1} = B3R.ek2_star{2} /\ ={glob E_MAC}).
  proc.
  sp; if => //; sp.
  case (c1{1} = Game2R.c1_star{1}).
  rcondt{2} 1.
  by move=> &m; skip => /> /#.
  seq 1 0 : (#pre).
  call{1} (: true ==> true).
  apply E_KEM1_decaps_ll.
  by skip => //.
  rcondt{1} 1.
  by move=> &m; skip => /> /#.
  rcondt{1} 2.
  by move=> &m; wp; skip => /> /#.
  sp 2 0.
  case (c2{1} = Game2R.c2_star{1}).
  seq 1 0 : (#pre).
  call{1} (: true ==> true).
  apply E_KEM2_decaps_ll.
  by skip => //.
  rcondt{1} 1.
  by move=> &m; skip => /> /#.
  rcondt{1} 2.
  by move=> &m; wp; skip => /> /#.
  swap{1} 3 -2.
  inline{2} 1.
  seq 1 5 : (#pre /\ verify1{1} = verify1{2}).
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  rcondt{2} 2.
  by move=> &m; wp; skip => /> /#.
  rcondt{2} 3.
  by move=> &m; wp; skip => /> /#.
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  swap{2} 1 2.
  rcondf{1} 2.
  by move=> &m; call (: true); skip => /> /#.
  rcondf{2} 2.
  by move=> &m; wp; skip => /> /#.
  exlim Game2R.sk2{1}, c2{1} => sk2_ c2_.
  swap{2} 1 1.
  seq 1 1 : (#pre /\ dk2{1} = dk2{2} /\ dk2{1} = decaps2 sk2_ c2_).
  call (decaps2_eq sk2_ c2_).
  by skip => /> /#.
  case (dk2{1} = None).
  rcondf{1} 1.
  by move=> &m; skip => /> /#.
  seq 0 2 : (#pre).
  wp.
  inline{2} 2.
  seq 0 3 : (#pre).
  by wp; skip => /> /#.
  exlim (glob E_MAC){2} => ge_.
  seq 0 1 : (#pre).
  call{2} (E_MAC_verify_glob_ll ge_).
  by skip => //.
  by wp; skip => /> /#.
  rcondf{2} 1.
  by move=> &m; skip => /> /#.
  by skip => /> /#.
  rcondt{1} 1.
  by move=> &m; skip => /> /#.
  swap{1} 1 1.
  seq 1 2 : (#pre /\ verify1{1} = verify1{2} /\ k1'{2} = B3R.k1{2}).
  inline{2} 2.
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  rcondt{2} 1.
  by move=> &m; skip => /> /#.
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  exlim Game2R.sk1{1}, c1{1} => sk1_ c1_.
  rcondf{2} 1.
  by move=> &m; skip => /> /#.
  seq 1 1 : (#pre /\ dk1{1} = dk1{2} /\ dk1{1} = decaps1 sk1_ c1_).
  call (decaps1_eq sk1_ c1_).
  by skip => /> /#.
  rcondf{1} 1.
  by move=> &m; skip => /> /#.
  if => //.
  seq 1 1 : (#pre /\ mk1{1} = mk1{2} /\ k1{1} = k1'{2}).
  by wp; skip => /> /#.
  case (c2{1} = Game2R.c2_star{1}).
  seq 1 0 : (#pre).
  call{1} (: true ==> true).
  apply E_KEM2_decaps_ll.
  by skip => //.
  if => //.
  seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
  by wp; skip => /> /#.
  if => //.
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  exlim Game2R.sk2{1}, c2{1} => sk2_ c2_.
  exfalso => /#.
  rcondf{2} 1.
  by move=> &m; skip => /> /#.
  exlim Game2R.sk2{1}, c2{1} => sk2_ c2_.
  seq 1 1 : (#pre /\ dk2{1} = dk2{2} /\ dk2{1} = decaps2 sk2_ c2_).
  call (decaps2_eq sk2_ c2_).
  by skip => /> /#.
  rcondf{1} 1.
  by move=> &m; skip => /> /#.
  if => //.
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  skip => /> /#.
qed.
local lemma Eq_Game3Rs_OTSUFCMAM_Ideal:
  equiv[Game3Rs.run ~ OTSUFCMAM_Ideal(E_MAC, B3R).run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> res{1} = B3R.b{2}].
proof.
  proc.
  inline{2} *.
  seq 0 2 : (#pre /\ !OTSUFCMAM_Oracles_Ideal.generated{2}).
  by wp; skip => /> /#.
  seq 3 3 : (#pre /\ pk1{1}=pk1{2} /\ pk2{1}=pk2{2} /\ Game3R.sk1{1}=B3R.sk1{2} /\ Game3R.sk2{1}=B3R.sk2{2} /\ Game3R.c1_star{1}=B3R.c1_star{2}).
  call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
  sim.
  call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
  sim.
  call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
  sim.
  skip => /> /#.
  swap{2} 1 1.
  seq 1 1 : (#pre /\ ek2{1} = B3R.ek2_star{2} /\ Game3R.c2_star{1} = B3R.c2_star{2}).
  call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
  sim.
  skip => /> /#.
  swap{1} 1 1.
  seq 1 1 : (#pre /\ k1{1} = B3R.k1{2}).
  rnd.
  skip => /> /#.
  rcondt{2} 4.
  by move=> &m; wp; skip => /> /#.
  swap{2} 5 -4.
  seq 1 1 : (#pre /\ mk1{1} = OTSUFCMAM_Oracles_Ideal.k{2}).
  symmetry.
  exlim (glob E_MAC){1} => ge_.
  call (E_MAC_keygen_dmkey ge_).
  skip => /> /#.
  seq 4 5 : (((glob A){1} = (glob A){2} /\ (glob E_KEM1){1} = (glob E_KEM1){2} /\ (glob E_KEM2){1} = (glob E_KEM2){2} /\ (glob E_MAC){1} = (glob E_MAC){2}) /\ pk1{1} = pk1{2} /\ pk2{1} = pk2{2} /\ Game3R.sk1{1} = B3R.sk1{2} /\ Game3R.sk2{1} = B3R.sk2{2} /\ k1{1} = B3R.k1{2} /\ Game3R.c1_star{1} = B3R.c1_star{2} /\ Game3R.c2_star{1} = B3R.c2_star{2} /\ mk1{1} = OTSUFCMAM_Oracles_Ideal.k{2} /\ mk2{1} = mk2{2} /\ k2{1} = k2{2} /\ Game3R.ek1_star{1} = (OTSUFCMAM_Oracles_Ideal.k{2}, B3R.k1{2}) /\ Game3R.ek2_star{1} = B3R.ek2_star{2} /\ Game3R.ek2_star{1} = (mk2{2}, k2{2}) /\ OTSUFCMAM_Oracles_Ideal.m_star{2} = (B3R.c1_star{2}, B3R.c2_star{2}) /\ m{2} = (B3R.c1_star{2}, B3R.c2_star{2})).
  wp; skip => /> /#.
  seq 1 1 : (#pre /\ Game3R.t1_star{1} = OTSUFCMAM_Oracles_Ideal.t_star{2}).
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  skip => /> /#.
  seq 0 3 : (#pre /\ B3R.t1_star{2} = OTSUFCMAM_Oracles_Ideal.t_star{2}).
  by wp; skip => /> /#.
  seq 1 1 : (#pre /\ Game3R.t2_star{1} = B3R.t2_star{2} /\ Game3R.t2_star{1} = mac_auth (fst Game3R.ek2_star{1}) (Game3R.c1_star{1}, Game3R.c2_star{1})).
  exlim (fst Game3R.ek2_star{1}), Game3R.c1_star{1}, Game3R.c2_star{1} => mk2_ c1_ c2_.
  call (mac_auth_eq mk2_ (c1_, c2_)).
  skip => /> /#.
seq 1 1 : (#pre /\ k{1}=k{2}).
rnd.
skip => /> /#.
  call (: Game3R.sk1{1} = B3R.sk1{2} /\ Game3R.sk2{1} = B3R.sk2{2} /\ Game3R.c1_star{1} = B3R.c1_star{2} /\ Game3R.c2_star{1} = B3R.c2_star{2} /\ Game3R.t1_star{1} = B3R.t1_star{2} /\ Game3R.t2_star{1} = B3R.t2_star{2} /\ Game3R.ek2_star{1} = B3R.ek2_star{2} /\ Game3R.t2_star{1} = mac_auth (fst Game3R.ek2_star{1}) (Game3R.c1_star{1}, Game3R.c2_star{1}) /\ OTSUFCMAM_Oracles_Ideal.m_star{2} = (B3R.c1_star{2}, B3R.c2_star{2}) /\ OTSUFCMAM_Oracles_Ideal.t_star{2} = B3R.t1_star{2} /\ ={glob E_MAC}).
  proc.
  sp; if => //; sp.
  case (c1{1} = Game3R.c1_star{1}).
  rcondf{1} 1.
  by move=> &m; skip => /> /#.
  rcondt{2} 1.
  by move=> &m; skip => /> /#.
  inline{2} 1.
  seq 0 5 : (#pre /\ verify1{2} = (c2{2} = B3R.c2_star{2} /\ t1{2} = B3R.t1_star{2})).
  by wp; skip => /> /#.
  case (c2{1} = Game3R.c2_star{1}).
  rcondt{2} 2.
  by move=> &m; wp; skip => /> /#.
  sp.
  rcondt{2} 1.
  by move=> &m; skip => /> /#.
  sp.
  wp.
  exlim mk2{2}, c1{2}, c2{2}, t2{2}, (glob E_MAC){2} => mk2_ c1_ c2_ t2_ ge_.
  call{2} (mac_verify_glob_phoare mk2_ (c1_, c2_) t2_ ge_).
  wp; skip => /> /#.
  seq 0 1 : (#pre /\ k1'{2} = B3R.k1{2}).
  by wp; skip => /> /#.
  rcondf{2} 1.
  by move=> &m; skip => /> /#.
  seq 0 1 : (#pre).
  call{2} (: true ==> true).
  apply E_KEM2_decaps_ll.
  skip => //.
  if{2}.
  wp.
  exlim (glob E_MAC){2} => ge_.
  call{2} (E_MAC_verify_glob_ll ge_).
  wp; skip => /> /#.
  by skip => /> /#.
  rcondt{1} 1.
  by move=> &m; skip => /> /#.
  rcondf{1} 2.
  by move=> &m; call (: true); skip => /> /#.
  rcondf{2} 1.
  by move=> &m; skip => /> /#.
  seq 1 1 : (#pre /\ dk1{1} = dk1{2}).
  exlim Game3R.sk1{1}, c1{1} => sk1_ c1_.
  call (decaps1_eq sk1_ c1_).
  skip => /> /#.
  if=>//.
  seq 1 1 : (#pre /\ mk1{1} = mk1{2} /\ k1{1} = k1'{2}).
  by wp; skip => /> /#.
  case (c2{1} = Game3R.c2_star{1}).
  seq 1 0 : (#pre).
  call{1} (: true ==> true).
  apply E_KEM2_decaps_ll.
  by skip => //.
  rcondt{1} 1.
  by move=> &m; skip => /> /#.
  rcondt{2} 1.
  by move=> &m; skip => /> /#.
  sp.
  if=>//.
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  seq 1 1 : (#pre /\ dk2{1} = dk2{2}).
  exlim Game3R.sk2{1}, c2{1} => sk2_ c2_.
  wp.
  rcondf{2} 1.
  by move=> &m; skip => /> /#.
  exlim Game3R.sk2{1}, c2{1} => sk2__ c2__.
  call (decaps2_eq sk2__ c2__).
  skip => /> /#.
  rcondf{1} 1.
  by move=> &m; skip => /> /#.
  if=>//.
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp; skip => /> /#.
  skip => /> /#.
qed.
local lemma Bound_Game2_Game3 &m:
  `| Pr[Game2.run() @ &m : res] - Pr[Game3.run() @ &m : res] |
  <= `| Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : res]
     - Pr[OTSUFCMAM_Ideal(E_MAC, B3).run() @ &m : res] |.
proof.
have e1a : Pr[Game2.run() @ &m : res] = Pr[Game2s.run() @ &m : res].
byequiv Eq_Game2_Game2s => //.
have e1b : Pr[Game2s.run() @ &m : res] = Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : B3.b].
byequiv Eq_Game2s_OTSUFCMAM_Real => //.
have e2a : Pr[Game3.run() @ &m : res] = Pr[Game3s.run() @ &m : res].
byequiv Eq_Game3_Game3s => //.
have e2b : Pr[Game3s.run() @ &m : res] = Pr[OTSUFCMAM_Ideal(E_MAC, B3).run() @ &m : B3.b].
byequiv Eq_Game3s_OTSUFCMAM_Ideal => //.
have hRealFlag : Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : res] = Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : OTSUFCMAM_Bad.flag].
byequiv (_: ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, glob B3, glob OTSUFCMAM_Oracles_Real, glob OTSUFCMAM_Bad} ==> res{1} = OTSUFCMAM_Bad.flag{2}) => //.
proc.
call (: ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, glob B3, glob OTSUFCMAM_Oracles_Real, glob OTSUFCMAM_Bad}).
sim.
inline{1} 1.
inline{2} 1.
wp; skip => /> /#.
have hIdealFlag : Pr[OTSUFCMAM_Ideal(E_MAC, B3).run() @ &m : res] = Pr[OTSUFCMAM_Ideal(E_MAC, B3).run() @ &m : OTSUFCMAM_Bad.flag].
byequiv (_: ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, glob B3, glob OTSUFCMAM_Oracles_Ideal, glob OTSUFCMAM_Bad} ==> res{1} = OTSUFCMAM_Bad.flag{2}) => //.
proc.
inline{1} 1.
inline{2} 1.
call (: ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, glob B3, glob OTSUFCMAM_Oracles_Ideal, glob OTSUFCMAM_Bad}).
sim.
wp; skip => /> /#.
have hle : Pr[OTSUFCMAM_Ideal(E_MAC, B3).run() @ &m : B3.b] <= Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : B3.b \/ OTSUFCMAM_Bad.flag].
byequiv (: ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> B3.b{1} => (B3.b{2} \/ OTSUFCMAM_Bad.flag{2})) => //.
symmetry.
conseq Eq_OTSUFCMAM_Real_Ideal => /#.
have hunion : Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : B3.b \/ OTSUFCMAM_Bad.flag] <= Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : B3.b] + Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : OTSUFCMAM_Bad.flag].
rewrite Pr[mu_or].
smt(ge0_mu).
have h2a : Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : B3.b /\ !OTSUFCMAM_Bad.flag] <= Pr[OTSUFCMAM_Ideal(E_MAC, B3).run() @ &m : B3.b].
byequiv Eq_OTSUFCMAM_Real_Ideal => //.
smt().
have hsplit : Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : B3.b] <= Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : B3.b /\ !OTSUFCMAM_Bad.flag] + Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : OTSUFCMAM_Bad.flag].
have hstep : Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : B3.b] <= Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : (B3.b /\ !OTSUFCMAM_Bad.flag) \/ OTSUFCMAM_Bad.flag].
rewrite Pr[mu_sub].
smt().
trivial.
have hmu : Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : (B3.b /\ !OTSUFCMAM_Bad.flag) \/ OTSUFCMAM_Bad.flag] <= Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : B3.b /\ !OTSUFCMAM_Bad.flag] + Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : OTSUFCMAM_Bad.flag].
rewrite Pr[mu_or].
smt(ge0_mu).
smt().
have hIdeal0 : Pr[OTSUFCMAM_Ideal(E_MAC, B3).run() @ &m : res] = 0%r.
exact (Ideal_flag_never_set &m).
smt().
qed.

(* --- Hop 3->4, via the "R"-detour outlined above: Real=Game0 -> Game1_1
   -> Game1_2 -> Game2 -> Game3 = Game3R -> Game2R -> Game1_2R -> Game1_1R
   -> Game0R = Random. Only "Game3 = Game3R" is free (a pure rnd/bijection
   fact -- see the comment above Game1_1R's definition for why this can't
   be pushed back to Game2/Game2R). Every other R-hop needs its own
   dedicated reduction, structurally mirroring the corresponding non-R hop
   but via a key-independent variant of that hop's reduction module
   (B3R for the MAC-OTSUFCMA step, B1R for the K1-IND-CCA step). --- *)

local lemma Eq_Game3_Game3W:
  equiv[Game3.run ~ Game3W.run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}].
proof.
  transitivity Game3s.run
    (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res})
    (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}).
  + smt().
  + smt().
  + exact Eq_Game3_Game3s.
  proc.
  swap{1} 10 -4.
  swap{1} 11 -4.
  swap{1} 12 -4.
  seq 8 8 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, ek2} /\
    pk1{1}=pk1{2} /\
    pk2{1}=pk2{2} /\
    Game3.sk1{1}=Game3.sk1{2} /\
    Game3.sk2{1}=Game3.sk2{2} /\
    Game3.c1_star{1}=Game3.c1_star{2} /\
    Game3.c2_star{1}=Game3.c2_star{2} /\
    mk1{1}=mk1{2} /\
    mk2{1}=mk2{2} /\
    k2{1}=k2{2} /\
    Game3.t1_star{1}=Game3.t1_star{2} /\
    Game3.t2_star{1}=Game3.t2_star{2}).
  + sim.
  seq 1 1 : (#pre /\ k1{1}=k1{2}).
  + sim.
  seq 3 2 : (#pre /\
    Game3.ek1_star{1} = (mk1{1}, k1{1}) /\
    Game3.ek1_star{2} = (mk1{2}, witness<:key>) /\
    Game3.ek2_star{1}=Game3.ek2_star{2}).
  + wp; skip => /> /#.
  call (: ={glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    Game3.sk1{1}=Game3.sk1{2} /\
    Game3.sk2{1}=Game3.sk2{2} /\
    Game3.c1_star{1}=Game3.c1_star{2} /\
    Game3.c2_star{1}=Game3.c2_star{2} /\
    Game3.t1_star{1}=Game3.t1_star{2} /\
    Game3.t2_star{1}=Game3.t2_star{2} /\
    Game3.ek2_star{1}=Game3.ek2_star{2}).
  + proc.
    sp; if=>//; sp.
    if=>//.
    + seq 1 1 : (#pre /\ ={dk1}).
      + call (: true); skip => //.
      rcondf{1} 1.
      + move=> &m; skip => /> /#.
      rcondf{2} 1.
      + move=> &m; skip => /> /#.
      sim.
  skip => /> /#.
qed.

local lemma Eq_Game3R_Game3RW:
  equiv[Game3R.run ~ Game3RW.run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}].
proof.
  transitivity Game3Rs.run
    (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res})
    (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}).
  + smt().
  + smt().
  + exact Eq_Game3R_Game3Rs.
  proc.
  swap{1} 10 -4.
  swap{1} 11 -4.
  swap{1} 12 -4.
  swap{1} 13 -4.
  seq 9 9 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, ek2} /\
    pk1{1}=pk1{2} /\
    pk2{1}=pk2{2} /\
    Game3R.sk1{1}=Game3R.sk1{2} /\
    Game3R.sk2{1}=Game3R.sk2{2} /\
    Game3R.c1_star{1}=Game3R.c1_star{2} /\
    Game3R.c2_star{1}=Game3R.c2_star{2} /\
    mk1{1}=mk1{2} /\
    mk2{1}=mk2{2} /\
    k2{1}=k2{2} /\
    Game3R.t1_star{1}=Game3R.t1_star{2} /\
    Game3R.t2_star{1}=Game3R.t2_star{2} /\
    k{1}=k{2}).
  + sim.
  seq 4 2 : (#pre /\
    Game3R.ek1_star{1} = (mk1{1}, k1{1}) /\
    Game3R.ek1_star{2} = (mk1{2}, witness<:key>) /\
    Game3R.ek2_star{1}=Game3R.ek2_star{2}).
  + seq 1 0 : (#pre).
    + rnd{1}.
      skip => //.
    wp; skip => /> /#.
  call (: ={glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    Game3R.sk1{1}=Game3R.sk1{2} /\
    Game3R.sk2{1}=Game3R.sk2{2} /\
    Game3R.c1_star{1}=Game3R.c1_star{2} /\
    Game3R.c2_star{1}=Game3R.c2_star{2} /\
    Game3R.t1_star{1}=Game3R.t1_star{2} /\
    Game3R.t2_star{1}=Game3R.t2_star{2} /\
    Game3R.ek2_star{1}=Game3R.ek2_star{2}).
  + proc.
    sp; if=>//; sp.
    if=>//.
    + seq 1 1 : (#pre /\ ={dk1}).
      + call (: true); skip => //.
      rcondf{1} 1.
      + move=> &m; skip => /> /#.
      rcondf{2} 1.
      + move=> &m; skip => /> /#.
      sim.
  skip => /> /#.
qed.

local lemma Eq_Game3W_Game3RW:
  equiv[Game3W.run ~ Game3RW.run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}].
proof.
  proc.
  seq 8 8 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, ek2} /\
    pk1{1}=pk1{2} /\
    pk2{1}=pk2{2} /\
    Game3.sk1{1}=Game3R.sk1{2} /\
    Game3.sk2{1}=Game3R.sk2{2} /\
    Game3.c1_star{1}=Game3R.c1_star{2} /\
    Game3.c2_star{1}=Game3R.c2_star{2} /\
    mk1{1}=mk1{2} /\
    mk2{1}=mk2{2} /\
    k2{1}=k2{2} /\
    Game3.t1_star{1}=Game3R.t1_star{2} /\
    Game3.t2_star{1}=Game3R.t2_star{2}).
  + sim.
  seq 1 1 : (#pre /\ k1{1} + k2{1} = k{2}).
  + rnd (fun (x:key) => x + k2{1}) (fun (x:key) => x + k2{1}).
    skip.
    move=> &1 &2 pre_; split.
    + move=> kR hR; smt(addpA addpC addKp).
    + move=> _ k1L hL; split; [smt(addpA addpC addKp) | smt()].
  seq 2 2 : (#pre /\ Game3.ek1_star{1}=Game3R.ek1_star{2} /\
    Game3.ek2_star{1}=Game3R.ek2_star{2}).
  + wp; skip => /> /#.
  call (: ={glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    Game3.sk1{1}=Game3R.sk1{2} /\
    Game3.sk2{1}=Game3R.sk2{2} /\
    Game3.c1_star{1}=Game3R.c1_star{2} /\
    Game3.c2_star{1}=Game3R.c2_star{2} /\
    Game3.t1_star{1}=Game3R.t1_star{2} /\
    Game3.t2_star{1}=Game3R.t2_star{2} /\
    Game3.ek1_star{1}=Game3R.ek1_star{2} /\
    Game3.ek2_star{1}=Game3R.ek2_star{2}).
  + sim.
  skip => /> /#.
qed.

local lemma Eq_Game3_Game3R:
  equiv[Game3.run ~ Game3R.run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}].
proof.
  transitivity Game3W.run
    (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res})
    (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}).
  + smt().
  + smt().
  + exact Eq_Game3_Game3W.
  transitivity Game3RW.run
    (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res})
    (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}).
  + smt().
  + smt().
  + exact Eq_Game3W_Game3RW.
  symmetry.
  conseq Eq_Game3R_Game3RW => //.
qed.

local lemma Bound_Game2R_Game3R &m:
  `| Pr[Game2R.run() @ &m : res] - Pr[Game3R.run() @ &m : res] |
  <= `| Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : res]
     - Pr[OTSUFCMAM_Ideal(E_MAC, B3R).run() @ &m : res] |.
proof.
have e1a : Pr[Game2R.run() @ &m : res] = Pr[Game2Rs.run() @ &m : res].
byequiv Eq_Game2R_Game2Rs => //.
have e1b : Pr[Game2Rs.run() @ &m : res] = Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : B3R.b].
byequiv Eq_Game2Rs_OTSUFCMAM_Real => //.
have e2a : Pr[Game3R.run() @ &m : res] = Pr[Game3Rs.run() @ &m : res].
byequiv Eq_Game3R_Game3Rs => //.
have e2b : Pr[Game3Rs.run() @ &m : res] = Pr[OTSUFCMAM_Ideal(E_MAC, B3R).run() @ &m : B3R.b].
byequiv Eq_Game3Rs_OTSUFCMAM_Ideal => //.
have hRealFlag : Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : res] = Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : OTSUFCMAM_Bad.flag].
byequiv (_: ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, glob B3R, glob OTSUFCMAM_Oracles_Real, glob OTSUFCMAM_Bad} ==> res{1} = OTSUFCMAM_Bad.flag{2}) => //.
proc.
call (: ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, glob B3R, glob OTSUFCMAM_Oracles_Real, glob OTSUFCMAM_Bad}).
sim.
inline{1} 1.
inline{2} 1.
wp; skip => /> /#.
have hIdealFlag : Pr[OTSUFCMAM_Ideal(E_MAC, B3R).run() @ &m : res] = Pr[OTSUFCMAM_Ideal(E_MAC, B3R).run() @ &m : OTSUFCMAM_Bad.flag].
byequiv (_: ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, glob B3R, glob OTSUFCMAM_Oracles_Ideal, glob OTSUFCMAM_Bad} ==> res{1} = OTSUFCMAM_Bad.flag{2}) => //.
proc.
inline{1} 1.
inline{2} 1.
call (: ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC, glob B3R, glob OTSUFCMAM_Oracles_Ideal, glob OTSUFCMAM_Bad}).
sim.
wp; skip => /> /#.
have hle : Pr[OTSUFCMAM_Ideal(E_MAC, B3R).run() @ &m : B3R.b] <= Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : B3R.b \/ OTSUFCMAM_Bad.flag].
byequiv (: ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> B3R.b{1} => (B3R.b{2} \/ OTSUFCMAM_Bad.flag{2})) => //.
symmetry.
conseq Eq_OTSUFCMAM_Real_Ideal_R => /#.
have hunion : Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : B3R.b \/ OTSUFCMAM_Bad.flag] <= Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : B3R.b] + Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : OTSUFCMAM_Bad.flag].
rewrite Pr[mu_or].
smt(ge0_mu).
have h2a : Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : B3R.b /\ !OTSUFCMAM_Bad.flag] <= Pr[OTSUFCMAM_Ideal(E_MAC, B3R).run() @ &m : B3R.b].
byequiv Eq_OTSUFCMAM_Real_Ideal_R => //.
smt().
have hsplit : Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : B3R.b] <= Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : B3R.b /\ !OTSUFCMAM_Bad.flag] + Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : OTSUFCMAM_Bad.flag].
have hstep : Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : B3R.b] <= Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : (B3R.b /\ !OTSUFCMAM_Bad.flag) \/ OTSUFCMAM_Bad.flag].
rewrite Pr[mu_sub].
smt().
trivial.
have hmu : Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : (B3R.b /\ !OTSUFCMAM_Bad.flag) \/ OTSUFCMAM_Bad.flag] <= Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : B3R.b /\ !OTSUFCMAM_Bad.flag] + Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : OTSUFCMAM_Bad.flag].
rewrite Pr[mu_or].
smt(ge0_mu).
smt().
have hIdeal0 : Pr[OTSUFCMAM_Ideal(E_MAC, B3R).run() @ &m : res] = 0%r.
exact (Ideal_flag_never_set_R &m).
smt().
qed.

local lemma Challenger12_decaps_ll_R: islossless Game1_2R.Challenger.decaps.
proof.
  proc.
  islossless.
  apply E_MAC_verify_ll.
  apply E_MAC_verify_ll.
  apply E_KEM2_decaps_ll.
  apply E_KEM1_decaps_ll.
qed.

local lemma Eq_bad_correctness2_R:
  equiv[Game1_2R.run ~ K2.Correctness(E_KEM2).run :
    ={glob E_KEM2} ==>
    res{2} = (decaps2 Game1_2R.sk2{1} Game1_2R.c2_star{1} =
              Some Game1_2R.ek2_star{1})].
proof.
  proc.
  seq 5 2 : (={glob E_KEM2} /\ Game1_2R.sk2{1} = sk{2} /\
    Game1_2R.c2_star{1} = c{2} /\ ek2{1} = ek{2}).
  + wp.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    call{1} (: true ==> true).
    + apply E_KEM1_encaps_ll.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    call{1} (: true ==> true).
    + apply E_KEM1_keygen_ll.
    by skip => /> /#.
  exlim sk{2}, c{2} => sk2_ c2_.
  call{2} (decaps2_phoare sk2_ c2_).
  call{1} (: true ==> true).
  + apply (A_ll Game1_2R.Challenger).
    apply Challenger12_decaps_ll_R.
  rnd{1}.
  call{1} (: true ==> true).
  + apply E_MAC_auth_ll.
  call{1} (: true ==> true).
  + apply E_MAC_auth_ll.
  wp 0 0.
  by skip => /> /#.
qed.

local lemma Eq_Game1_1R_Game1_2R:
  equiv[Game1_1R.run ~ Game1_2R.run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==>
    (decaps2 Game1_2R.sk2{2} Game1_2R.c2_star{2} =
     Some Game1_2R.ek2_star{2}) => ={res}].
proof.
  proc.
  seq 9 10 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    pk1{1} = pk1{2} /\
    pk2{1} = pk2{2} /\
    k1{1} = k1{2} /\
    k2{1} = k2{2} /\
    Game1_1R.sk1{1} = Game1_2R.sk1{2} /\
    Game1_1R.sk2{1} = Game1_2R.sk2{2} /\
    Game1_1R.c1_star{1} = Game1_2R.c1_star{2} /\
    Game1_1R.c2_star{1} = Game1_2R.c2_star{2} /\
    Game1_1R.ek1_star{1} = Game1_2R.ek1_star{2} /\
    Game1_1R.t1_star{1} = Game1_2R.t1_star{2} /\
    Game1_1R.t2_star{1} = Game1_2R.t2_star{2}).
  + wp.
    call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
    + sim.
    call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
    + sim.
    wp.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
    + sim.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
    + sim.
    by skip => /> /#.
  seq 1 1 : (#pre /\
    k{1}=k{2}).
  rnd.
  skip => /> /#.
  case (decaps2 Game1_2R.sk2{2} Game1_2R.c2_star{2} = Some Game1_2R.ek2_star{2}).
  + conseq (: _ ==> ={b}) => //.
    call (: (glob E_KEM1){1} = (glob E_KEM1){2} /\
      (glob E_MAC){1} = (glob E_MAC){2} /\
      Game1_1R.sk1{1} = Game1_2R.sk1{2} /\
      Game1_1R.sk2{1} = Game1_2R.sk2{2} /\
      Game1_1R.c1_star{1} = Game1_2R.c1_star{2} /\
      Game1_1R.c2_star{1} = Game1_2R.c2_star{2} /\
      Game1_1R.ek1_star{1} = Game1_2R.ek1_star{2} /\
      Game1_1R.t1_star{1} = Game1_2R.t1_star{2} /\
      Game1_1R.t2_star{1} = Game1_2R.t2_star{2} /\
      decaps2 Game1_2R.sk2{2} Game1_2R.c2_star{2} = Some Game1_2R.ek2_star{2}).
    + proc; inline *.
      sp.
      if => //.
      wp; sp.
      seq 1 1 : (#pre /\ ={dk1}).
      + call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
        + sim.
        by skip => /> /#.
      if => //.
      wp.
      sp.
      if => //.
      wp; sp.
      seq 1 1 : (#pre /\ ={dk2} /\ dk2{2} = decaps2 Game1_2R.sk2{2} c2{2}).
      + exlim Game1_2R.sk2{2}, c2{2} => sk2_ c2_.
        call (decaps2_eq sk2_ c2_).
        by skip => /> /#.
      case (c2{2} = Game1_2R.c2_star{2}).
      + rcondt{2} 1.
        + by move=> &m; skip => /> /#.
        seq 0 1 : (#pre /\ dk2{2} = Some Game1_2R.ek2_star{2}).
        + by wp; skip => /> /#.
        if => //.
        wp; sp.
        seq 1 1 : (#pre /\ ={verify1}).
        + call (: true).
          skip => />.
          smt().
        call (: true).
        skip => />.
        smt().
      rcondf{2} 1.
      + by move=> &m; skip => /> /#.
      if => //.
      sp.
      seq 1 1 : (#pre /\ ={verify1}).
      + call (: true).
        skip => />.
        smt().
      seq 1 1 : (#pre /\ ={verify2}).
      + call (: true).
        skip => />.
        smt().
      if => //.
      wp.
      skip => />.
      smt().
    if => //.
    wp; sp.
    seq 1 1 : (#pre /\ ={dk2} /\ dk2{2} = decaps2 Game1_2R.sk2{2} c2{2}).
    + exlim Game1_2R.sk2{2}, c2{2} => sk2_ c2_.
      call (decaps2_eq sk2_ c2_).
      by skip => /> /#.
    case (c2{2} = Game1_2R.c2_star{2}).
    + rcondt{2} 1.
      + by move=> &m; skip => /> /#.
      seq 0 1 : (#pre /\ dk2{2} = Some Game1_2R.ek2_star{2}).
      + by wp; skip => /> /#.
      if => //.
      sp.
      seq 1 1 : (#pre /\ ={verify1}).
      + call (: true).
        skip => />.
        smt().
      seq 1 1 : (#pre /\ ={verify2}).
      + call (: true).
        skip => />.
        smt().
      if => //.
      wp.
      skip => />.
      smt().
    rcondf{2} 1.
    + by move=> &m; skip => /> /#.
    if => //.
    sp.
    seq 1 1 : (#pre /\ ={verify1}).
    + call (: true).
      skip => />.
      smt().
    seq 1 1 : (#pre /\ ={verify2}).
    + call (: true).
      skip => />.
      smt().
    if => //.
    wp.
    skip => />.
    smt().
    skip.
    smt().
  conseq (: true ==> true) => //.
  call{1} (: true ==> true).
  + apply (A_ll Game1_1R.Challenger).
    islossless.
    + apply E_MAC_verify_ll.
    + apply E_MAC_verify_ll.
    + apply E_KEM2_decaps_ll.
    apply E_KEM1_decaps_ll.
  call{2} (: true ==> true).
  + apply (A_ll Game1_2R.Challenger).
    apply Challenger12_decaps_ll_R.
  by skip.
qed.

local lemma Bound_Game1_1R_Game1_2R &m:
  `| Pr[Game1_1R.run() @ &m : res] - Pr[Game1_2R.run() @ &m : res] |
  <= Pr[K2.Correctness(E_KEM2).run() @ &m : !res].
proof.
  have hb : Pr[Game1_2R.run() @ &m :
    !(decaps2 Game1_2R.sk2 Game1_2R.c2_star = Some Game1_2R.ek2_star)] =
    Pr[K2.Correctness(E_KEM2).run() @ &m : !res].
  + byequiv Eq_bad_correctness2_R => //.
  have h1 : Pr[Game1_1R.run() @ &m : res] <=
    Pr[Game1_2R.run() @ &m : res] +
    Pr[Game1_2R.run() @ &m :
       decaps2 Game1_2R.sk2 Game1_2R.c2_star <> Some Game1_2R.ek2_star].
  + have hle : Pr[Game1_1R.run() @ &m : res] <=
      Pr[Game1_2R.run() @ &m :
         res \/ decaps2 Game1_2R.sk2 Game1_2R.c2_star <> Some Game1_2R.ek2_star].
    + byequiv Eq_Game1_1R_Game1_2R => //.
      smt().
    have hunion : Pr[Game1_2R.run() @ &m :
      res \/ decaps2 Game1_2R.sk2 Game1_2R.c2_star <> Some Game1_2R.ek2_star] <=
      Pr[Game1_2R.run() @ &m : res] +
      Pr[Game1_2R.run() @ &m :
         decaps2 Game1_2R.sk2 Game1_2R.c2_star <> Some Game1_2R.ek2_star].
    + rewrite Pr[mu_or].
      smt(ge0_mu).
    smt().
  have h2 : Pr[Game1_2R.run() @ &m : res] <=
    Pr[Game1_1R.run() @ &m : res] +
    Pr[Game1_2R.run() @ &m :
       decaps2 Game1_2R.sk2 Game1_2R.c2_star <> Some Game1_2R.ek2_star].
  + have hsym : equiv[Game1_2R.run ~ Game1_1R.run :
      ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==>
      (decaps2 Game1_2R.sk2{1} Game1_2R.c2_star{1} =
       Some Game1_2R.ek2_star{1}) => ={res}].
    + symmetry.
      conseq Eq_Game1_1R_Game1_2R => /#.
    have h2a : Pr[Game1_2R.run() @ &m :
      res /\ decaps2 Game1_2R.sk2 Game1_2R.c2_star = Some Game1_2R.ek2_star] <=
      Pr[Game1_1R.run() @ &m : res].
    + byequiv hsym => //.
      smt().
    have hsplit : Pr[Game1_2R.run() @ &m : res] <=
      Pr[Game1_2R.run() @ &m :
         res /\ decaps2 Game1_2R.sk2 Game1_2R.c2_star = Some Game1_2R.ek2_star] +
      Pr[Game1_2R.run() @ &m :
         decaps2 Game1_2R.sk2 Game1_2R.c2_star <> Some Game1_2R.ek2_star].
    + have hstep : Pr[Game1_2R.run() @ &m : res] <=
        Pr[Game1_2R.run() @ &m :
           (res /\
            decaps2 Game1_2R.sk2 Game1_2R.c2_star = Some Game1_2R.ek2_star) \/
           decaps2 Game1_2R.sk2 Game1_2R.c2_star <> Some Game1_2R.ek2_star].
      + rewrite Pr[mu_sub].
        smt().
        trivial.
      have hmu : Pr[Game1_2R.run() @ &m :
        res /\ decaps2 Game1_2R.sk2 Game1_2R.c2_star = Some Game1_2R.ek2_star \/
        decaps2 Game1_2R.sk2 Game1_2R.c2_star <> Some Game1_2R.ek2_star] <=
        Pr[Game1_2R.run() @ &m :
           res /\ decaps2 Game1_2R.sk2 Game1_2R.c2_star = Some Game1_2R.ek2_star] +
        Pr[Game1_2R.run() @ &m :
           decaps2 Game1_2R.sk2 Game1_2R.c2_star <> Some Game1_2R.ek2_star].
      + rewrite Pr[mu_or].
        smt(ge0_mu).
      smt().
    smt().
  smt().
qed.

local lemma Eq_Game1_2R_INDCCA1_Real:
  equiv[Game1_2R.run ~ K1.INDCCA_Real(E_KEM1, B1R).run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}].
proof.
  proc.
  inline{2} *.
  swap{1} 2 1.
  seq 2 2 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    Game1_2R.sk1{1} = sk{2} /\ Game1_2R.c1_star{1} = c{2} /\
    ek1{1} = k{2} /\ pk1{1} = pk{2}).
  + call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
    + sim.
    call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
    + sim.
    by skip => /> /#.
  seq 6 13 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    Game1_2R.sk1{1} = K1.INDCCA_Oracles_default.sk{2} /\
    Game1_2R.c1_star{1} = K1.INDCCA_Oracles_default.c_star{2} /\
    Game1_2R.c1_star{1} = B1R.c1_star{2} /\
    Game1_2R.ek1_star{1} = B1R.ek1{2} /\
    Game1_2R.sk2{1} = B1R.sk2{2} /\
    Game1_2R.c2_star{1} = B1R.c2_star{2} /\
    Game1_2R.ek2_star{1} = B1R.ek2_star{2} /\
    pk1{1} = pk1{2} /\ pk2{1} = pk2{2} /\
    mk1{1} = mk1{2} /\ mk2{1} = mk2{2} /\ k1{1} = k1{2} /\ k2{1} = k2{2}).
  + wp.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    wp.
    by skip => /> /#.
  wp.
  wp.
  call (: ={glob E_MAC} /\
    Game1_2R.sk1{1} = K1.INDCCA_Oracles_default.sk{2} /\
    Game1_2R.c1_star{1} = K1.INDCCA_Oracles_default.c_star{2} /\
    Game1_2R.c1_star{1} = B1R.c1_star{2} /\
    Game1_2R.ek1_star{1} = B1R.ek1{2} /\
    Game1_2R.sk2{1} = B1R.sk2{2} /\
    Game1_2R.c2_star{1} = B1R.c2_star{2} /\
    Game1_2R.ek2_star{1} = B1R.ek2_star{2} /\
    Game1_2R.t1_star{1} = B1R.t1_star{2} /\ Game1_2R.t2_star{1} = B1R.t2_star{2}).
  + proc.
    sp; if => //; sp.
    case (c1{1} = Game1_2R.c1_star{1}).
    + rcondt{2} 1.
      + by move=> &m; skip => /> /#.
      rcondt{1} 2.
      + move=> &m.
        call (: true ==> true).
        + trivial.
        by skip => /> /#.
      seq 1 0 : (#pre).
      + call{1} (: true ==> true).
        + apply E_KEM1_decaps_ll.
        by skip => //.
      sp; if => //.
      sp; case (c2{1} = Game1_2R.c2_star{1}).
      + rcondt{2} 1.
        + by move=> &m; skip => /> /#.
        seq 1 0 : (#pre).
        + call{1} (: true ==> true).
          + apply E_KEM2_decaps_ll.
          by skip => //.
        rcondt{1} 1.
        + by move=> &m; skip => /> /#.
        sp; if => //.
        by sim => /> /#.
      rcondf{2} 1.
      + by move=> &m; skip => /> /#.
      rcondf{1} 2.
      + by move=> &m; call (: true ==> true); [trivial | skip => /> /#].
      exlim Game1_2R.sk2{1}, c2{1} => sk2_ c2_.
      seq 1 1 : (#pre /\ dk2{1} = dk2{2} /\ dk2{1} = decaps2 sk2_ c2_).
      + call (decaps2_eq sk2_ c2_).
        by skip => /> /#.
      by sim => /> /#.
    rcondf{2} 1.
    + by move=> &m; skip => /> /#.
    inline{2} 1.
    sp.
    rcondt{2} 1.
    + by move=> &m; skip => /> /#.
    exlim Game1_2R.sk1{1}, c1{1} => sk1_ c1_.
    seq 1 1 : (
      ((c1{2}, c2{2}, t1{2}, t2{2}) = c{2} /\
       (c1{1}, c2{1}, t1{1}, t2{1}) = c{1} /\
       (k{2} = None<:key> /\
        k{1} = None<:key> /\
        c{1} = c{2} /\
        (glob E_MAC){1} = (glob E_MAC){2} /\
        Game1_2R.sk1{1} = K1.INDCCA_Oracles_default.sk{2} /\
        Game1_2R.c1_star{1} = K1.INDCCA_Oracles_default.c_star{2} /\
        Game1_2R.c1_star{1} = B1R.c1_star{2} /\
        Game1_2R.ek1_star{1} = B1R.ek1{2} /\
        Game1_2R.sk2{1} = B1R.sk2{2} /\
        Game1_2R.c2_star{1} = B1R.c2_star{2} /\
        Game1_2R.ek2_star{1} = B1R.ek2_star{2} /\
        Game1_2R.t1_star{1} = B1R.t1_star{2} /\ Game1_2R.t2_star{1} = B1R.t2_star{2}) /\
       c{1} <>
       (Game1_2R.c1_star{1}, Game1_2R.c2_star{1}, Game1_2R.t1_star{1},
        Game1_2R.t2_star{1})) /\
      c1{1} <> Game1_2R.c1_star{1} /\ dk1{1} = k0{2} /\ dk1{1} = decaps1 sk1_ c1_).
    + call (decaps1_eq sk1_ c1_).
      by skip => /> /#.
    rcondf{1} 1.
    + by move=> &m; skip => /> /#.
    sp; if => //.
    sp; case (c2{1} = Game1_2R.c2_star{1}).
    + rcondt{2} 1.
      + by move=> &m; skip => /> /#.
      seq 1 0 : (#pre).
      + call{1} (: true ==> true).
        + apply E_KEM2_decaps_ll.
        by skip => //.
      rcondt{1} 1.
      + by move=> &m; skip => /> /#.
      sp; if => //.
      by sim => /> /#.
    rcondf{2} 1.
    + by move=> &m; skip => /> /#.
    exlim Game1_2R.sk2{1}, c2{1} => sk2_ c2_.
    seq 1 1 : (#pre /\ dk2{1} = dk2{2} /\ dk2{1} = decaps2 sk2_ c2_).
    + call (decaps2_eq sk2_ c2_).
      by skip => /> /#.
    rcondf{1} 1.
    + by move=> &m; skip => /> /#.
    by sim => /> /#.
  rnd.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  + sim.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  + sim.
  by skip => /> /#.
qed.

local lemma Eq_Game2R_INDCCA1_Random:
  equiv[Game2R.run ~ K1.INDCCA_Random(E_KEM1, B1R).run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==> ={res}].
proof.
  proc.
  inline{2} *.
  swap{1} 2 1.
  swap{1} 5 -2.
  seq 3 3 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    Game2R.sk1{1} = sk{2} /\ Game2R.c1_star{1} = c{2} /\
    ek1{1} = k'{2} /\ pk1{1} = pk{2}).
  + rnd.
    call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
    + sim.
    call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
    + sim.
    by skip => /> /#.
  seq 6 13 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    Game2R.sk1{1} = K1.INDCCA_Oracles_default.sk{2} /\
    Game2R.c1_star{1} = K1.INDCCA_Oracles_default.c_star{2} /\
    Game2R.c1_star{1} = B1R.c1_star{2} /\
    Game2R.ek1_star{1} = B1R.ek1{2} /\
    Game2R.sk2{1} = B1R.sk2{2} /\
    Game2R.c2_star{1} = B1R.c2_star{2} /\
    Game2R.ek2_star{1} = B1R.ek2_star{2} /\
    pk1{1} = pk1{2} /\ pk2{1} = pk2{2} /\
    mk1{1} = mk1{2} /\ mk2{1} = mk2{2} /\ k1{1} = k1{2} /\ k2{1} = k2{2}).
  + wp.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
    + sim.
    wp.
    by skip => /> /#.
  wp.
  wp.
  call (: ={glob E_MAC} /\
    Game2R.sk1{1} = K1.INDCCA_Oracles_default.sk{2} /\
    Game2R.c1_star{1} = K1.INDCCA_Oracles_default.c_star{2} /\
    Game2R.c1_star{1} = B1R.c1_star{2} /\
    Game2R.ek1_star{1} = B1R.ek1{2} /\
    Game2R.sk2{1} = B1R.sk2{2} /\
    Game2R.c2_star{1} = B1R.c2_star{2} /\
    Game2R.ek2_star{1} = B1R.ek2_star{2} /\
    Game2R.t1_star{1} = B1R.t1_star{2} /\ Game2R.t2_star{1} = B1R.t2_star{2}).
  + proc.
    sp; if => //; sp.
    case (c1{1} = Game2R.c1_star{1}).
    + rcondt{2} 1.
      + by move=> &m; skip => /> /#.
      rcondt{1} 2.
      + move=> &m.
        call (: true ==> true).
        + trivial.
        by skip => /> /#.
      seq 1 0 : (#pre).
      + call{1} (: true ==> true).
        + apply E_KEM1_decaps_ll.
        by skip => //.
      sp; if => //.
      sp; case (c2{1} = Game2R.c2_star{1}).
      + rcondt{2} 1.
        + by move=> &m; skip => /> /#.
        seq 1 0 : (#pre).
        + call{1} (: true ==> true).
          + apply E_KEM2_decaps_ll.
          by skip => //.
        rcondt{1} 1.
        + by move=> &m; skip => /> /#.
        sp; if => //.
        by sim => /> /#.
      rcondf{2} 1.
      + by move=> &m; skip => /> /#.
      rcondf{1} 2.
      + by move=> &m; call (: true ==> true); [trivial | skip => /> /#].
      exlim Game2R.sk2{1}, c2{1} => sk2_ c2_.
      seq 1 1 : (#pre /\ dk2{1} = dk2{2} /\ dk2{1} = decaps2 sk2_ c2_).
      + call (decaps2_eq sk2_ c2_).
        by skip => /> /#.
      by sim => /> /#.
    rcondf{2} 1.
    + by move=> &m; skip => /> /#.
    inline{2} 1.
    sp.
    rcondt{2} 1.
    + by move=> &m; skip => /> /#.
    exlim Game2R.sk1{1}, c1{1} => sk1_ c1_.
    seq 1 1 : (
      ((c1{2}, c2{2}, t1{2}, t2{2}) = c{2} /\
       (c1{1}, c2{1}, t1{1}, t2{1}) = c{1} /\
       (k{2} = None<:key> /\
        k{1} = None<:key> /\
        c{1} = c{2} /\
        (glob E_MAC){1} = (glob E_MAC){2} /\
        Game2R.sk1{1} = K1.INDCCA_Oracles_default.sk{2} /\
        Game2R.c1_star{1} = K1.INDCCA_Oracles_default.c_star{2} /\
        Game2R.c1_star{1} = B1R.c1_star{2} /\
        Game2R.ek1_star{1} = B1R.ek1{2} /\
        Game2R.sk2{1} = B1R.sk2{2} /\
        Game2R.c2_star{1} = B1R.c2_star{2} /\
        Game2R.ek2_star{1} = B1R.ek2_star{2} /\
        Game2R.t1_star{1} = B1R.t1_star{2} /\ Game2R.t2_star{1} = B1R.t2_star{2}) /\
       c{1} <>
       (Game2R.c1_star{1}, Game2R.c2_star{1}, Game2R.t1_star{1},
        Game2R.t2_star{1})) /\
      c1{1} <> Game2R.c1_star{1} /\ dk1{1} = k0{2} /\ dk1{1} = decaps1 sk1_ c1_).
    + call (decaps1_eq sk1_ c1_).
      by skip => /> /#.
    rcondf{1} 1.
    + by move=> &m; skip => /> /#.
    sp; if => //.
    sp; case (c2{1} = Game2R.c2_star{1}).
    + rcondt{2} 1.
      + by move=> &m; skip => /> /#.
      seq 1 0 : (#pre).
      + call{1} (: true ==> true).
        + apply E_KEM2_decaps_ll.
        by skip => //.
      rcondt{1} 1.
      + by move=> &m; skip => /> /#.
      sp; if => //.
      by sim => /> /#.
    rcondf{2} 1.
    + by move=> &m; skip => /> /#.
    exlim Game2R.sk2{1}, c2{1} => sk2_ c2_.
    seq 1 1 : (#pre /\ dk2{1} = dk2{2} /\ dk2{1} = decaps2 sk2_ c2_).
    + call (decaps2_eq sk2_ c2_).
      by skip => /> /#.
    rcondf{1} 1.
    + by move=> &m; skip => /> /#.
    by sim => /> /#.
  rnd.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  + sim.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  + sim.
  by skip => /> /#.
qed.

local lemma Bound_Game1_2R_Game2R &m:
  `| Pr[Game1_2R.run() @ &m : res] - Pr[Game2R.run() @ &m : res] |
  <= `| Pr[K1.INDCCA_Real(E_KEM1, B1R).run() @ &m : res]
     - Pr[K1.INDCCA_Random(E_KEM1, B1R).run() @ &m : res] |.
proof.
  have e1 : Pr[Game1_2R.run() @ &m : res]
    = Pr[K1.INDCCA_Real(E_KEM1, B1R).run() @ &m : res].
  + by byequiv Eq_Game1_2R_INDCCA1_Real.
  have e2 : Pr[Game2R.run() @ &m : res]
    = Pr[K1.INDCCA_Random(E_KEM1, B1R).run() @ &m : res].
  + by byequiv Eq_Game2R_INDCCA1_Random.
  smt().
qed.

local lemma Challenger_decaps_ll_R: islossless Game1_1R.Challenger.decaps.
proof.
  proc.
  islossless.
  apply E_MAC_verify_ll.
  apply E_MAC_verify_ll.
  apply E_KEM2_decaps_ll.
  apply E_KEM1_decaps_ll.
qed.

local lemma Eq_bad_correctness_R:
  equiv[Game1_1R.run ~ K1.Correctness(E_KEM1).run :
    ={glob E_KEM1} ==>
    res{2} = (decaps1 Game1_1R.sk1{1} Game1_1R.c1_star{1} =
              Some Game1_1R.ek1_star{1})].
proof.
  proc.
  seq 4 2 : (={glob E_KEM1} /\
    Game1_1R.sk1{1} = sk{2} /\ Game1_1R.c1_star{1} = c{2} /\ ek1{1} = ek{2}).
  call{1} (: true ==> true).
  apply E_KEM2_encaps_ll.
  call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
  sim.
  call{1} (: true ==> true).
  apply E_KEM2_keygen_ll.
  call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
  sim.
  by skip => /> /#.
  exlim sk{2}, c{2} => sk_ c_.
  call{2} (decaps1_phoare sk_ c_).
  call{1} (: true ==> true).
  apply (A_ll Game1_1R.Challenger).
  apply Challenger_decaps_ll_R.
  rnd{1}.
  call{1} (: true ==> true).
  apply E_MAC_auth_ll.
  call{1} (: true ==> true).
  apply E_MAC_auth_ll.
  wp 0 0.
  by skip => /> /#.
qed.

local lemma Eq_Game0R_Game1_1R:
  equiv[Game0R.run ~ Game1_1R.run :
    ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==>
    (decaps1 Game1_1R.sk1{2} Game1_1R.c1_star{2} =
     Some Game1_1R.ek1_star{2}) => ={res}].
proof.
  proc.
  seq 8 9 : (={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} /\
    pk1{1}=pk1{2} /\
    pk2{1}=pk2{2} /\
    Game0R.sk1{1}=Game1_1R.sk1{2} /\
    Game0R.sk2{1}=Game1_1R.sk2{2} /\
    Game0R.c1_star{1}=Game1_1R.c1_star{2} /\
    Game0R.c2_star{1}=Game1_1R.c2_star{2} /\
    Game0R.t1_star{1}=Game1_1R.t1_star{2} /\
    Game0R.t2_star{1}=Game1_1R.t2_star{2}).
  wp.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  call (: ={glob E_MAC, arg} ==> ={glob E_MAC, res}).
  sim.
  wp.
  call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
  sim.
  call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
  sim.
  call (: ={glob E_KEM2, arg} ==> ={glob E_KEM2, res}).
  sim.
  call (: ={glob E_KEM1, arg} ==> ={glob E_KEM1, res}).
  sim.
  by skip => /> /#.
  seq 1 1 : (#pre /\ k{1}=k{2}).
  rnd.
  skip => /> /#.
  case (decaps1 Game1_1R.sk1{2} Game1_1R.c1_star{2} = Some Game1_1R.ek1_star{2}).
  conseq (: _ ==> ={b}) => //.
  call (: (glob E_KEM2){1} = (glob E_KEM2){2} /\
    (glob E_MAC){1} = (glob E_MAC){2} /\
    Game0R.sk1{1} = Game1_1R.sk1{2} /\
    Game0R.sk2{1} = Game1_1R.sk2{2} /\
    Game0R.c1_star{1} = Game1_1R.c1_star{2} /\
    Game0R.c2_star{1} = Game1_1R.c2_star{2} /\
    Game0R.t1_star{1} = Game1_1R.t1_star{2} /\
    Game0R.t2_star{1} = Game1_1R.t2_star{2} /\
    decaps1 Game1_1R.sk1{2} Game1_1R.c1_star{2} = Some Game1_1R.ek1_star{2}).
  proc; inline *.
  sp.
  if => //.
  wp; sp.
  seq 1 1 : (#pre /\ ={dk1} /\ dk1{2} = decaps1 Game1_1R.sk1{2} c1{2}).
  exlim Game1_1R.sk1{2}, c1{2} => sk1_ c1_.
  call (decaps1_eq sk1_ c1_).
  by skip => /> /#.
  case (c1{2} = Game1_1R.c1_star{2}).
  rcondt{2} 1.
  by move=> &m; skip => /> /#.
  seq 0 1 : (#pre /\ dk1{2} = Some Game1_1R.ek1_star{2}).
  by wp; skip => /> /#.
  if => //.
  wp; sp.
  seq 1 1 : (#pre /\ ={dk2}).
  call (: true).
  by auto.
  if => //.
  sp.
  seq 2 2 : (#pre /\ ={verify1, verify2}).
  do 2! call (: true).
  skip => />.
  smt().
  if => //.
  wp.
  skip => />.
  smt().
  rcondf{2} 1.
  by move=> &m; skip => /> /#.
  if => //.
  wp; sp.
  seq 1 1 : (#pre /\ ={dk2}).
  call (: true).
  by auto.
  if => //.
  sp.
  seq 2 2 : (#pre /\ ={verify1, verify2}).
  do 2! call (: true).
  skip => />.
  smt().
  if => //.
  wp.
  skip => />.
  smt().
  skip.
  smt().
  conseq (: true ==> true) => //.
  call{1} (: true ==> true).
  apply (A_ll Game0R.Challenger).
  islossless.
  apply E_MAC_verify_ll.
  apply E_MAC_verify_ll.
  apply E_KEM2_decaps_ll.
  apply E_KEM1_decaps_ll.
  call{2} (: true ==> true).
  apply (A_ll Game1_1R.Challenger).
  apply Challenger_decaps_ll_R.
  by skip.
qed.

local lemma Bound_Game0R_Game1_1R &m:
  `| Pr[Game0R.run() @ &m : res] - Pr[Game1_1R.run() @ &m : res] |
  <= Pr[K1.Correctness(E_KEM1).run() @ &m : !res].
proof.
  have hb : Pr[Game1_1R.run() @ &m :
    !(decaps1 Game1_1R.sk1 Game1_1R.c1_star = Some Game1_1R.ek1_star)] =
    Pr[K1.Correctness(E_KEM1).run() @ &m : !res].
  + byequiv Eq_bad_correctness_R => //.
  have h1 : Pr[Game0R.run() @ &m : res] <=
    Pr[Game1_1R.run() @ &m : res] +
    Pr[Game1_1R.run() @ &m :
       decaps1 Game1_1R.sk1 Game1_1R.c1_star <> Some Game1_1R.ek1_star].
  + have hle : Pr[Game0R.run() @ &m : res] <=
      Pr[Game1_1R.run() @ &m :
         res \/ decaps1 Game1_1R.sk1 Game1_1R.c1_star <> Some Game1_1R.ek1_star].
    + byequiv Eq_Game0R_Game1_1R => //.
      smt().
    have hunion : Pr[Game1_1R.run() @ &m :
      res \/ decaps1 Game1_1R.sk1 Game1_1R.c1_star <> Some Game1_1R.ek1_star] <=
      Pr[Game1_1R.run() @ &m : res] +
      Pr[Game1_1R.run() @ &m :
         decaps1 Game1_1R.sk1 Game1_1R.c1_star <> Some Game1_1R.ek1_star].
    + rewrite Pr[mu_or].
      smt(ge0_mu).
    smt().
  have h2 : Pr[Game1_1R.run() @ &m : res] <=
    Pr[Game0R.run() @ &m : res] +
    Pr[Game1_1R.run() @ &m :
       decaps1 Game1_1R.sk1 Game1_1R.c1_star <> Some Game1_1R.ek1_star].
  + have hsym : equiv[Game1_1R.run ~ Game0R.run :
      ={glob A, glob E_KEM1, glob E_KEM2, glob E_MAC} ==>
      (decaps1 Game1_1R.sk1{1} Game1_1R.c1_star{1} =
       Some Game1_1R.ek1_star{1}) => ={res}].
    + symmetry.
      conseq Eq_Game0R_Game1_1R => /#.
    have h2a : Pr[Game1_1R.run() @ &m :
      res /\ decaps1 Game1_1R.sk1 Game1_1R.c1_star = Some Game1_1R.ek1_star] <=
      Pr[Game0R.run() @ &m : res].
    + byequiv hsym => //.
      smt().
    have hsplit : Pr[Game1_1R.run() @ &m : res] <=
      Pr[Game1_1R.run() @ &m :
         res /\ decaps1 Game1_1R.sk1 Game1_1R.c1_star = Some Game1_1R.ek1_star] +
      Pr[Game1_1R.run() @ &m :
         decaps1 Game1_1R.sk1 Game1_1R.c1_star <> Some Game1_1R.ek1_star].
    + have hstep : Pr[Game1_1R.run() @ &m : res] <=
        Pr[Game1_1R.run() @ &m :
           (res /\
            decaps1 Game1_1R.sk1 Game1_1R.c1_star = Some Game1_1R.ek1_star) \/
           decaps1 Game1_1R.sk1 Game1_1R.c1_star <> Some Game1_1R.ek1_star].
      + rewrite Pr[mu_sub].
        smt().
        trivial.
      have hmu : Pr[Game1_1R.run() @ &m :
        res /\ decaps1 Game1_1R.sk1 Game1_1R.c1_star = Some Game1_1R.ek1_star \/
        decaps1 Game1_1R.sk1 Game1_1R.c1_star <> Some Game1_1R.ek1_star] <=
        Pr[Game1_1R.run() @ &m :
           res /\ decaps1 Game1_1R.sk1 Game1_1R.c1_star = Some Game1_1R.ek1_star] +
        Pr[Game1_1R.run() @ &m :
           decaps1 Game1_1R.sk1 Game1_1R.c1_star <> Some Game1_1R.ek1_star].
      + rewrite Pr[mu_or].
        smt(ge0_mu).
      smt().
    smt().
  smt().
qed.


local lemma Bound_Game3_Game0R &m:
  `| Pr[Game3.run() @ &m : res] - Pr[Game0R.run() @ &m : res] |
  <= Pr[K1.Correctness(E_KEM1).run() @ &m : !res]
   + Pr[K2.Correctness(E_KEM2).run() @ &m : !res]
   + `| Pr[K1.INDCCA_Real(E_KEM1, B1R).run() @ &m : res]
      - Pr[K1.INDCCA_Random(E_KEM1, B1R).run() @ &m : res] |
   + `| Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : res]
      - Pr[OTSUFCMAM_Ideal(E_MAC, B3R).run() @ &m : res] |.
proof.
  have e3 : Pr[Game3.run() @ &m : res] = Pr[Game3R.run() @ &m : res].
  + byequiv Eq_Game3_Game3R => //.
  have hb1 := Bound_Game2R_Game3R &m.
  have hb2 := Bound_Game1_1R_Game1_2R &m.
  have hb3 := Bound_Game1_2R_Game2R &m.
  have hb4 := Bound_Game0R_Game1_1R &m.
  smt().
qed.

local lemma EqPr_Random_Game0R &m:
  Pr[XtM.INDCCA_Random(E_XtM, A).run() @ &m : res]
  = Pr[Game0R.run() @ &m : res].
proof.
  byequiv => //.
  proc.
  call (: ={glob E_KEM1, glob E_KEM2, glob E_MAC} /\
          INDCCA_Random.O.sk{1} = (Game0R.sk1{2}, Game0R.sk2{2}) /\
          INDCCA_Random.O.c_star{1} =
            (Game0R.c1_star{2}, Game0R.c2_star{2}, Game0R.t1_star{2}, Game0R.t2_star{2})).
  + proc; inline *.
    sp.
    if => //.
    wp; sp.
    seq 1 1 : (#pre /\ ={dk1}).
    + call (: true).
      by auto.
    if => //.
    sp.
    seq 1 1 : (#pre /\ ={dk2}).
    + call (: true).
      by auto.
    if => //.
    sp.
    seq 2 2 : (#pre /\ ={verify1, verify2}).
    + do 2! call (: true).
      skip => />.
      smt().
    if => //.
    wp.
    skip => />.
    smt().
  inline *.
  wp.
  rnd.
  do! (wp; call (: true)).
  by auto.
qed.

local lemma XtM_INDCCA_KEM_lem1 &m:
  `| Pr[XtM.INDCCA_Real(E_XtM, A).run() @ &m : res]
   - Pr[XtM.INDCCA_Random(E_XtM, A).run() @ &m : res] |
  <= 2%r * Pr[K1.Correctness(E_KEM1).run() @ &m : !res]
   + 2%r * Pr[K2.Correctness(E_KEM2).run() @ &m : !res]
   + `| Pr[K1.INDCCA_Real(E_KEM1, B1).run() @ &m : res]
      - Pr[K1.INDCCA_Random(E_KEM1, B1).run() @ &m : res] |
   + `| Pr[K1.INDCCA_Real(E_KEM1, B1R).run() @ &m : res]
      - Pr[K1.INDCCA_Random(E_KEM1, B1R).run() @ &m : res] |
   + `| Pr[OTSUFCMAM_Real(E_MAC, B3).run() @ &m : res]
      - Pr[OTSUFCMAM_Ideal(E_MAC, B3).run() @ &m : res] |
   + `| Pr[OTSUFCMAM_Real(E_MAC, B3R).run() @ &m : res]
      - Pr[OTSUFCMAM_Ideal(E_MAC, B3R).run() @ &m : res] |.
proof.
  have h0 := EqPr_Real_Game0 &m.
  have h1 := Bound_Game0_Game1_1 &m.
  have h2 := Bound_Game1_1_Game1_2 &m.
  have h3 := Bound_Game1_2_Game2 &m.
  have h4 := Bound_Game2_Game3 &m.
  have h5 := Bound_Game3_Game0R &m.
  have h6 := EqPr_Random_Game0R &m.
  smt().
qed.

(* TODO: XtM_INDCCA_KEM, a final public-facing wrapper around
   XtM_INDCCA_KEM_lem1 taking the min of separate KEM1- and KEM2-side
   reductions, used to live here but did not compile:
   - B1 and B3 are `local module`s, so they don't survive `end section.`
     under any argument list (not just the wrong ones written here).
   - B2 (a KEM2-side mirror of B1) was never defined anywhere.
   - `M.MAC_OTSUFCMA_Random` doesn't exist (the MAC theory only defines
     `OTSUFCMAM_Real`/`OTSUFCMAM_Ideal`, used correctly above in
     XtM_INDCCA_KEM_lem1).
   Restoring this requires either building the missing KEM2-side hybrid
   chain and a B2 reduction (mirroring Game1_1/Game1_2/Game2 and B1), or
   settling for a public restatement of XtM_INDCCA_KEM_lem1's actual
   (K1-only) bound outside the section. *)

print XtM_INDCCA_KEM_lem1.

end section.

