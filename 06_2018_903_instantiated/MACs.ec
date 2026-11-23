(* ------------------------------------------------------------------------ *)
(* The MAC instantiations of Section 3.1.3 ("Instantiating the MAC") of     *)
(*                                                                          *)
(*   N. Bindel, J. Brendel, M. Fischlin, B. Goncalves, D. Stebila.          *)
(*   Hybrid Key Encapsulation Mechanisms and Authenticated Key Exchange.    *)
(*   PQCrypto 2019; full version: IACR ePrint 2018/903.                     *)
(*                                                                          *)
(* The two-key MACs of XtM[K1, K2, M] (TwoKeyMAC.eca) are built from an     *)
(* ordinary deterministic one-time MAC with verification by recomputation:  *)
(*                                                                          *)
(*   Concat   tag = (MAC_{k1}(m), MAC_{k2}(m))       concatenation          *)
(*   Agg      tag =  MAC_{k1}(m) + MAC_{k2}(m)       aggregation in a group *)
(*            (the XOR aggregation of [KL08], and the Carter-Wegman sum     *)
(*            (a1 + a2) m + (b1 + b2) of the paper)                          *)
(*   CW       MAC_{(a,b)}(m) = a m + b over a finite field: the one-time     *)
(*            MAC with multiple verifications is unconditionally secure,    *)
(*            with bound (q + 1) / |F| for q verification queries           *)
(*                                                                          *)
(* The one-key notion counts and bounds the verification queries in the    *)
(* game (at most q); the two-key statements are therefore about adversaries *)
(* making at most q verification queries.                                   *)
(* ------------------------------------------------------------------------ *)
require import AllCore Distr DBool DProd List Mu_mem.
require TwoKeyMAC BitWord.

(* ======================================================================== *)
(* One-key deterministic MACs: one-time strong unforgeability with at most  *)
(* q verification queries                                                   *)
(* ======================================================================== *)
abstract theory OneKeyMAC.

type key, msg, tag.

op dkey : key distr.
op mac  : key -> msg -> tag.

op q : int.

module type VfOracle = {
  proc verify(m : msg, t : tag) : bool
}.

module type Adv (O : VfOracle) = {
  proc choose() : msg { }
  proc a1(t : tag) : unit { O.verify }
  proc a2() : msg * tag { }
}.

module OT_sEUF (A : Adv) = {
  var k  : key
  var qV : int

  module O = {
    proc verify(m : msg, t : tag) : bool = {
      var r <- false;

      if (qV < q) {
        qV <- qV + 1;
        r <- (t = mac k m);
      }
      return r;
    }
  }

  proc main() : bool = {
    var m, m' : msg;
    var t, t' : tag;

    qV <- 0;
    k <$ dkey;
    m <@ A(O).choose();
    t <- mac k m;
    A(O).a1(t);
    (m', t') <@ A(O).a2();
    return t' = mac k m' /\ (m', t') <> (m, t);
  }
}.

end OneKeyMAC.

(* ======================================================================== *)
(* Concatenation: tag = (MAC_{k1}(m), MAC_{k2}(m))                           *)
(* ======================================================================== *)
abstract theory Concat.

type key, msg, tag.
op dkey : key distr.
op mac  : key -> msg -> tag.
op q    : int.

clone OneKeyMAC as One with
  type key  <- key,
  type msg  <- msg,
  type tag  <- tag,
  op   dkey <- dkey,
  op   mac  <- mac,
  op   q    <- q.

clone TwoKeyMAC as Two with
  type key1  <- key,
  type key2  <- key,
  type msg   <- msg,
  type tag   <- tag * tag,
  op   dkey1 <- dkey,
  op   dkey2 <- dkey,
  op   mac   <- fun (k : key * key) (m : msg) => dunit (mac k.`1 m, mac k.`2 m),
  op   mvf   <- fun (k : key * key) (m : msg) (t : tag * tag) =>
                  t.`1 = mac k.`1 m /\ t.`2 = mac k.`2 m.

(* the honest key sits in position 2 when b (position 1 adversarial) *)
module (B (A : Two.Adv) : One.Adv) (O : One.VfOracle) = {
  var b  : bool
  var ka : key * key
  var m0 : msg

  module OS = {
    proc verify(m : msg, t : tag * tag, ka' : key * key) : bool = {
      var r;

      r <@ O.verify(m, if b then t.`2 else t.`1);
      return r /\ (if b then t.`1 = mac ka'.`1 m else t.`2 = mac ka'.`2 m);
    }
  }

  proc choose() : msg = {
    (m0, b, ka) <@ A(OS).choose();
    return m0;
  }

  proc a1(t : tag) : unit = {
    A(OS).a1(if b then (mac ka.`1 m0, t) else (t, mac ka.`2 m0));
  }

  proc a2() : msg * tag = {
    var m', t', ka';

    (m', t', ka') <@ A(OS).a2();
    return (m', if b then t'.`2 else t'.`1);
  }
}.

(* a two-key forgery against Concat is a one-key forgery in the honest
   position: an adversary making at most q verification queries           *)
lemma Concat_equiv (A <: Two.Adv {-Two.OT_sEUF, -One.OT_sEUF, -B}) :
  is_lossless dkey =>
  (forall (O <: Two.VfOracle {-A}), islossless O.verify => islossless A(O).a1) =>
  (forall (O <: Two.VfOracle {-A}), islossless A(O).a2) =>
  equiv [One.OT_sEUF(B(A)).main ~ Two.OT_sEUF(A).main :
          ={glob A} ==> (res /\ Two.OT_sEUF.qV <= q){2} => res{1}].
proof.
move=> dkey_ll a1_ll a2_ll.
proc; inline *.
wp; call (: q < Two.OT_sEUF.qV,
            One.OT_sEUF.qV{1} = Two.OT_sEUF.qV{2} /\ B.b{1} = Two.OT_sEUF.b{2}
            /\ One.OT_sEUF.k{1} = (if Two.OT_sEUF.b{2} then Two.OT_sEUF.k2{2} else Two.OT_sEUF.k1{2})).
call (: q < Two.OT_sEUF.qV,
            One.OT_sEUF.qV{1} = Two.OT_sEUF.qV{2} /\ B.b{1} = Two.OT_sEUF.b{2}
            /\ One.OT_sEUF.k{1} = (if Two.OT_sEUF.b{2} then Two.OT_sEUF.k2{2} else Two.OT_sEUF.k1{2})).
+ proc; inline *; auto => /> /#.
+ by move=> &2 _; proc; inline *; auto.
+ by move=> &1; proc; auto => /> /#.
swap{1} 2 1; swap{2} [2..3] 1.
seq 2 2 : (={glob A} /\ B.b{1} = Two.OT_sEUF.b{2} /\ B.m0{1} = m{2} /\ B.ka{1} = ka{2}
           /\ One.OT_sEUF.qV{1} = 0 /\ Two.OT_sEUF.qV{2} = 0).
+ by call (: true); auto.
case (Two.OT_sEUF.b{2}).
+ rnd{2}; wp; rnd; rnd{2}; skip => />.
  move=> &2 _ k1 _ kL _; split; first exact dunit_ll.
  by move=> _ t1; rewrite supp_dunit /Two.mkkey /= => -> /#.
rnd{2}; wp; swap{2} 1 1; rnd; rnd{2}; skip => />.
move=> &2 _ k2 _ kL _; split; first exact dunit_ll.
by move=> _ t1; rewrite supp_dunit /Two.mkkey /= => -> /#.
qed.

lemma Concat_secure (A <: Two.Adv {-Two.OT_sEUF, -One.OT_sEUF, -B}) &m :
  is_lossless dkey =>
  (forall (O <: Two.VfOracle {-A}), islossless O.verify => islossless A(O).a1) =>
  (forall (O <: Two.VfOracle {-A}), islossless A(O).a2) =>
  Pr[Two.OT_sEUF(A).main() @ &m : res /\ Two.OT_sEUF.qV <= q]
  <= Pr[One.OT_sEUF(B(A)).main() @ &m : res].
proof.
move=> dkey_ll a1_ll a2_ll.
byequiv => //; symmetry; conseq (Concat_equiv A dkey_ll a1_ll a2_ll) => // /#.
qed.

end Concat.

(* ======================================================================== *)
(* Aggregation: tag = MAC_{k1}(m) + MAC_{k2}(m) in an abelian group of tags   *)
(* (XOR for bit-string tags [KL08]; the field addition for Carter-Wegman)   *)
(* ======================================================================== *)
abstract theory Agg.

type key, msg, tag.
op dkey : key distr.
op mac  : key -> msg -> tag.
op q    : int.

clone import Ring.ZModule as T with type t <- tag.

clone OneKeyMAC as One with
  type key  <- key,
  type msg  <- msg,
  type tag  <- tag,
  op   dkey <- dkey,
  op   mac  <- mac,
  op   q    <- q.

clone TwoKeyMAC as Two with
  type key1  <- key,
  type key2  <- key,
  type msg   <- msg,
  type tag   <- tag,
  op   dkey1 <- dkey,
  op   dkey2 <- dkey,
  op   mac   <- fun (k : key * key) (m : msg) => dunit (mac k.`1 m + mac k.`2 m),
  op   mvf   <- fun (k : key * key) (m : msg) (t : tag) => t = mac k.`1 m + mac k.`2 m.

(* the adversarial share of a tag is subtracted away before the one-key oracle *)
module (B (A : Two.Adv) : One.Adv) (O : One.VfOracle) = {
  var b  : bool
  var ka : key * key
  var m0 : msg

  module OS = {
    proc verify(m : msg, t : tag, ka' : key * key) : bool = {
      var r;

      r <@ O.verify(m, t - mac (if b then ka'.`1 else ka'.`2) m);
      return r;
    }
  }

  proc choose() : msg = {
    (m0, b, ka) <@ A(OS).choose();
    return m0;
  }

  proc a1(t : tag) : unit = {
    A(OS).a1(if b then mac ka.`1 m0 + t else t + mac ka.`2 m0);
  }

  proc a2() : msg * tag = {
    var m', t', ka';

    (m', t', ka') <@ A(OS).a2();
    return (m', t' - mac (if b then ka'.`1 else ka'.`2) m');
  }
}.

lemma Agg_equiv (A <: Two.Adv {-Two.OT_sEUF, -One.OT_sEUF, -B}) :
  is_lossless dkey =>
  (forall (O <: Two.VfOracle {-A}), islossless O.verify => islossless A(O).a1) =>
  (forall (O <: Two.VfOracle {-A}), islossless A(O).a2) =>
  equiv [One.OT_sEUF(B(A)).main ~ Two.OT_sEUF(A).main :
          ={glob A} ==> (res /\ Two.OT_sEUF.qV <= q){2} => res{1}].
proof.
move=> dkey_ll a1_ll a2_ll.
proc; inline *.
wp; call (: q < Two.OT_sEUF.qV,
            One.OT_sEUF.qV{1} = Two.OT_sEUF.qV{2} /\ B.b{1} = Two.OT_sEUF.b{2}
            /\ One.OT_sEUF.k{1} = (if Two.OT_sEUF.b{2} then Two.OT_sEUF.k2{2} else Two.OT_sEUF.k1{2})).
call (: q < Two.OT_sEUF.qV,
            One.OT_sEUF.qV{1} = Two.OT_sEUF.qV{2} /\ B.b{1} = Two.OT_sEUF.b{2}
            /\ One.OT_sEUF.k{1} = (if Two.OT_sEUF.b{2} then Two.OT_sEUF.k2{2} else Two.OT_sEUF.k1{2})).
+ proc; inline *; auto => />; smt(addrA addrC addNr addrN add0r addr0).
+ by move=> &2 _; proc; inline *; auto.
+ by move=> &1; proc; auto => /> /#.
swap{1} 2 1; swap{2} [2..3] 1.
seq 2 2 : (={glob A} /\ B.b{1} = Two.OT_sEUF.b{2} /\ B.m0{1} = m{2} /\ B.ka{1} = ka{2}
           /\ One.OT_sEUF.qV{1} = 0 /\ Two.OT_sEUF.qV{2} = 0).
+ by call (: true); auto.
case (Two.OT_sEUF.b{2}).
+ rnd{2}; wp; rnd; rnd{2}; skip => />.
  move=> &2 _ k1 _ kL _; split; first exact dunit_ll.
  move=> _ t1; rewrite supp_dunit /Two.mkkey /= => ->.
  smt(addrA addrC addNr addrN add0r addr0).
rnd{2}; wp; swap{2} 1 1; rnd; rnd{2}; skip => />.
move=> &2 _ k2 _ kL _; split; first exact dunit_ll.
move=> _ t1; rewrite supp_dunit /Two.mkkey /= => ->.
smt(addrA addrC addNr addrN add0r addr0).
qed.

lemma Agg_secure (A <: Two.Adv {-Two.OT_sEUF, -One.OT_sEUF, -B}) &m :
  is_lossless dkey =>
  (forall (O <: Two.VfOracle {-A}), islossless O.verify => islossless A(O).a1) =>
  (forall (O <: Two.VfOracle {-A}), islossless A(O).a2) =>
  Pr[Two.OT_sEUF(A).main() @ &m : res /\ Two.OT_sEUF.qV <= q]
  <= Pr[One.OT_sEUF(B(A)).main() @ &m : res].
proof.
move=> dkey_ll a1_ll a2_ll.
byequiv => //; symmetry; conseq (Agg_equiv A dkey_ll a1_ll a2_ll) => // /#.
qed.

end Agg.

(* ======================================================================== *)
(* Carter-Wegman: MAC_{(a, b)}(m) = a m + b over a finite field F, and the  *)
(* key-sum combiner (a1 + a2) m + (b1 + b2) = MAC_{(a1,b1)}(m) + MAC_{(a2,b2)}(m) *)
(* ======================================================================== *)
abstract theory CW.

clone import Ring.Field as F.
clone import MFinite as FD with type t <- F.t.

op q : int.
axiom ge0_q : 0 <= q.

clone Agg as CWsum with
  type key  <- F.t * F.t,
  type msg  <- F.t,
  type tag  <- F.t,
  op   dkey <- FD.dunifin `*` FD.dunifin,
  op   mac  <- fun (k : F.t * F.t) (m : F.t) => k.`1 * m + k.`2,
  op   q    <- q,
  op   T.zeror <- F.zeror,
  op   T.( + ) <- F.( + ),
  op   T.([ - ]) <- F.([ - ])
  proof T.addrA by exact F.addrA,
        T.addrC by exact F.addrC,
        T.add0r by exact F.add0r,
        T.addNr by exact F.addNr.

(* ---- the one-key MAC a m + b: unconditional one-time security with multiple
        verifications. Given the tag t0 = a m0 + b of m0, a tag t for m <> m0
        is valid iff a = (t - t0) / (m - m0): each verification query is one
        guess at the uniform a, as is the forgery                             ---- *)
lemma cw_eq (a b m0 m t : F.t) :
  m <> m0 => (t = a * m + b) <=> (a = (t - (a * m0 + b)) / (m - m0)).
proof.
move=> ne.
have d_ne : m - m0 <> zeror by rewrite subr_eq0.
have e1 : a * m + b - (a * m0 + b) = a * (m - m0).
+ by rewrite mulrBr; smt(addrA addrC addrN addNr addr0 opprD).
split=> [-> | eq_a].
+ by rewrite e1 -mulrA mulfV // mulr1.
have : a * (m - m0) = t - (a * m0 + b) by rewrite {1}eq_a -mulrA mulVf // mulr1.
by rewrite mulrBr; smt(addrA addrC addrN addNr addr0 opprD opprK).
qed.

(* Game 1: the key is (a, t0) with t0 = a m0 + b uniform; the oracle is
   expressed through a, and records the guesses it implies                  *)
module G1 (A : CWsum.One.Adv) = {
  var a, t0, m0, vf : F.t
  var qV : int
  var gs  : F.t list

  module O = {
    proc verify(m : F.t, t : F.t) : bool = {
      var r <- false;

      if (qV < q) {
        qV <- qV + 1;
        if (m = m0) {
          r <- (t = t0);
        } else {
          gs <- ((t - t0) / (m - m0)) :: gs;
          r <- (a = (t - t0) / (m - m0));
        }
      }
      return r;
    }
  }

  proc main() : bool = {
    var m', t';

    qV <- 0;
    gs <- [];
    m0 <@ A(O).choose();
    (a, t0) <$ FD.dunifin `*` FD.dunifin;
    A(O).a1(t0);
    (m', t') <@ A(O).a2();
    vf <- (t' - t0) / (m' - m0);
    return m' <> m0 /\ a = vf;
  }
}.

(* Game 2: the oracle rejects every tag for a message other than m0 (and
   no longer depends on a)                                                 *)
module G2 (A : CWsum.One.Adv) = {
  var a, t0, m0, vf : F.t
  var qV : int
  var gs  : F.t list

  module O = {
    proc verify(m : F.t, t : F.t) : bool = {
      var r <- false;

      if (qV < q) {
        qV <- qV + 1;
        if (m = m0) {
          r <- (t = t0);
        } else {
          gs <- ((t - t0) / (m - m0)) :: gs;
        }
      }
      return r;
    }
  }

  proc main() : bool = {
    var m', t';

    qV <- 0;
    gs <- [];
    m0 <@ A(O).choose();
    t0 <$ FD.dunifin;
    a <$ FD.dunifin;
    A(O).a1(t0);
    (m', t') <@ A(O).a2();
    vf <- (t' - t0) / (m' - m0);
    return m' <> m0 /\ a = vf;
  }
}.

(* Game 3: a is drawn last; the adversary wins only if it hit it *)
module G3 (A : CWsum.One.Adv) = {
  var a, t0, m0, vf : F.t
  var qV : int
  var gs  : F.t list

  module O = {
    proc verify(m : F.t, t : F.t) : bool = {
      var r <- false;

      if (qV < q) {
        qV <- qV + 1;
        if (m = m0) {
          r <- (t = t0);
        } else {
          gs <- ((t - t0) / (m - m0)) :: gs;
        }
      }
      return r;
    }
  }

  proc main() : bool = {
    var m', t';

    qV <- 0;
    gs <- [];
    m0 <@ A(O).choose();
    t0 <$ FD.dunifin;
    A(O).a1(t0);
    (m', t') <@ A(O).a2();
    vf <- (t' - t0) / (m' - m0);
    a <$ FD.dunifin;
    return a \in vf :: gs;
  }
}.

(* ---- the attack on the literal notion of Figure 7: re-tag the challenge
        message under the adversarial key half (0, 1) instead of (0, 0)  ---- *)
module Attack (O : CWsum.Two.VfOracle) = {
  var t0 : F.t

  proc choose() : F.t * bool * ((F.t * F.t) * (F.t * F.t)) = {
    return (F.zeror, false, ((F.zeror, F.zeror), (F.zeror, F.zeror)));
  }

  proc a1(t : F.t) : unit = {
    t0 <- t;
  }

  proc a2() : F.t * F.t * ((F.t * F.t) * (F.t * F.t)) = {
    return (F.zeror, t0 + F.oner, ((F.zeror, F.zeror), (F.zeror, F.oner)));
  }
}.

clone DProd.ProdSampling as PS with type t1 <- F.t, type t2 <- F.t.

(* the attack on the literal notion of Figure 7 succeeds with probability 1 *)
lemma CWsum_Fig7_attack &m :
  Pr[CWsum.Two.OT_sEUF_Fig7(Attack).main() @ &m : res] = 1%r.
proof.
byphoare => //; proc; inline *.
auto => />.
smt(dprod_ll FD.dunifin_ll dunit_ll supp_dunit mulr0 addr0 add0r oner_neq0 addrI).
qed.

(* Game 0 -> Game 1: (a, b) and (a, a m0 + b) are identically distributed *)
lemma G0_G1 (A <: CWsum.One.Adv {-CWsum.One.OT_sEUF, -G1}) &m :
  Pr[CWsum.One.OT_sEUF(A).main() @ &m : res] = Pr[G1(A).main() @ &m : res].
proof.
byequiv => //.
proc.
swap{1} 2 1.
wp; call (: CWsum.One.OT_sEUF.qV{1} = G1.qV{2} /\ G1.a{2} = CWsum.One.OT_sEUF.k{1}.`1
            /\ G1.t0{2} = CWsum.One.OT_sEUF.k{1}.`1 * G1.m0{2} + CWsum.One.OT_sEUF.k{1}.`2).
call (: CWsum.One.OT_sEUF.qV{1} = G1.qV{2} /\ G1.a{2} = CWsum.One.OT_sEUF.k{1}.`1
            /\ G1.t0{2} = CWsum.One.OT_sEUF.k{1}.`1 * G1.m0{2} + CWsum.One.OT_sEUF.k{1}.`2).
+ by proc; auto => />; smt(cw_eq).
wp; rnd (fun (ab : F.t * F.t) => (ab.`1, ab.`1 * G1.m0{2} + ab.`2))
        (fun (at : F.t * F.t) => (at.`1, at.`2 - at.`1 * G1.m0{2})).
call (: true); auto => />.
move=> m0; split; first by move=> at _; smt(addrA addrC addrN addNr addr0).
move=> _ kL _; split; first by smt(addrA addrC addrN addNr addr0).
move=> _ r; smt(addrA addrC addrN addNr addr0 cw_eq).
qed.

(* Game 1 -> Game 2: identical unless a verification query guesses a *)
lemma G1_G2 (A <: CWsum.One.Adv {-G1, -G2}) &m :
  (forall (O <: CWsum.One.VfOracle {-A}), islossless O.verify => islossless A(O).a1) =>
  (forall (O <: CWsum.One.VfOracle {-A}), islossless A(O).a2) =>
  Pr[G1(A).main() @ &m : res] <= Pr[G2(A).main() @ &m : G2.a \in G2.vf :: G2.gs].
proof.
move=> a1_ll a2_ll.
byequiv => //; proc.
wp; call (: G2.a \in G2.gs,
            G1.a{1} = G2.a{2} /\ G1.t0{1} = G2.t0{2} /\ G1.m0{1} = G2.m0{2}
            /\ G1.qV{1} = G2.qV{2} /\ G1.gs{1} = G2.gs{2}).
call (: G2.a \in G2.gs,
            G1.a{1} = G2.a{2} /\ G1.t0{1} = G2.t0{2} /\ G1.m0{1} = G2.m0{2}
            /\ G1.qV{1} = G2.qV{2} /\ G1.gs{1} = G2.gs{2}).
+ by proc; auto => /> /#.
+ by move=> &2 _; proc; auto.
+ by move=> &1; proc; auto => /> /#.
seq 3 3 : (={glob A} /\ G1.qV{1} = G2.qV{2} /\ G1.gs{1} = G2.gs{2} /\ G1.m0{1} = G2.m0{2}
           /\ G2.gs{2} = []).
+ by call (: true); auto.
swap{2} 1 1.
outline{1} 1 by { (G1.a, G1.t0) <@ PS.S.sample(FD.dunifin, FD.dunifin); }.
outline{2} [1..2] by { (G2.a, G2.t0) <@ PS.S.sample2(FD.dunifin, FD.dunifin); }.
call PS.sample_sample2.
by auto => /> /#.
qed.

(* Game 2 -> Game 3: a is not used before the end *)
lemma G2_G3 (A <: CWsum.One.Adv {-G2, -G3}) &m :
  Pr[G2(A).main() @ &m : G2.a \in G2.vf :: G2.gs] = Pr[G3(A).main() @ &m : res].
proof.
byequiv => //.
proc.
swap{1} 5 3.
rnd; wp.
call (: G2.qV{1} = G3.qV{2} /\ G2.gs{1} = G3.gs{2} /\ G2.m0{1} = G3.m0{2} /\ G2.t0{1} = G3.t0{2}).
call (: G2.qV{1} = G3.qV{2} /\ G2.gs{1} = G3.gs{2} /\ G2.m0{1} = G3.m0{2} /\ G2.t0{1} = G3.t0{2}).
+ by proc; auto.
rnd; call (: true); auto.
qed.

(* Game 3: at most q + 1 guesses at a uniform a *)
lemma G3_bound (A <: CWsum.One.Adv {-G3}) &m :
  Pr[G3(A).main() @ &m : res] <= (q + 1)%r / FD.Support.card%r.
proof.
byphoare => //; proc.
seq 7 : true 1%r ((q + 1)%r / FD.Support.card%r) 0%r 0%r (size G3.gs <= q) => //.
+ wp; call (: size G3.gs <= G3.qV /\ G3.qV <= q).
  call (: size G3.gs <= G3.qV /\ G3.qV <= q).
  + by proc; auto => />; smt(size_ge0).
  by auto; call (: true); auto => />; smt(ge0_q).
rnd; skip => /> &hr hsize.
apply (StdOrder.RealOrder.ler_trans ((size (G3.vf{hr} :: G3.gs{hr}))%r * (1%r / FD.Support.card%r))).
+ by apply mu_mem_le_size => x _; rewrite FD.dunifin1E.
smt(FD.Support.card_gt0).
qed.

(* the one-key Carter-Wegman MAC: Adv <= (q + 1) / |F| *)
lemma CW_onekey_bound (A <: CWsum.One.Adv {-CWsum.One.OT_sEUF, -G1, -G2, -G3}) &m :
  (forall (O <: CWsum.One.VfOracle {-A}), islossless O.verify => islossless A(O).a1) =>
  (forall (O <: CWsum.One.VfOracle {-A}), islossless A(O).a2) =>
  Pr[CWsum.One.OT_sEUF(A).main() @ &m : res] <= (q + 1)%r / FD.Support.card%r.
proof.
move=> a1_ll a2_ll.
rewrite (G0_G1 A &m).
have := G1_G2 A &m a1_ll a2_ll; rewrite (G2_G3 A &m).
have := G3_bound A &m; smt().
qed.

(* the key-sum combiner (a1 + a2) m + (b1 + b2), as a two-key MAC for XtM:
   Adv^{OT-sEUF} <= (q + 1) / |F| for at most q verification queries        *)
lemma CWsum_bound (A <: CWsum.Two.Adv {-CWsum.Two.OT_sEUF, -CWsum.One.OT_sEUF, -CWsum.B, -G1, -G2, -G3}) &m :
  (forall (O <: CWsum.Two.VfOracle {-A}), islossless O.verify => islossless A(O).a1) =>
  (forall (O <: CWsum.Two.VfOracle {-A}), islossless A(O).a2) =>
  Pr[CWsum.Two.OT_sEUF(A).main() @ &m : res /\ CWsum.Two.OT_sEUF.qV <= q]
  <= (q + 1)%r / FD.Support.card%r.
proof.
move=> a1_ll a2_ll.
have h1 := CWsum.Agg_secure A &m _ a1_ll a2_ll.
+ by rewrite dprod_ll FD.dunifin_ll.
have h2 := CW_onekey_bound (CWsum.B(A)) &m _ _.
+ move=> O O_ll; proc; call (a1_ll (<:CWsum.B(A, O).OS) _); last by auto.
  by proc; call O_ll; auto.
+ by move=> O; proc; wp; call (a2_ll (<:CWsum.B(A, O).OS)); auto.
smt().
qed.

end CW.

(* ======================================================================== *)
(* The XOR aggregation of [KL08] is Agg over bit strings: the tag group is  *)
(* (bit strings of length n, XOR), with every element its own inverse       *)
(* ======================================================================== *)
abstract theory XorAgg.

op n : { int | 0 < n } as gt0_n.

clone BitWord as W with op n <- n proof gt0_n by exact gt0_n.

type key, msg.
op dkey : key distr.
op mac  : key -> msg -> W.word.
op q    : int.

clone Agg as X with
  type key  <- key,
  type msg  <- msg,
  type tag  <- W.word,
  op   dkey <- dkey,
  op   mac  <- mac,
  op   q    <- q,
  op   T.zeror <- W.zerow,
  op   T.( + ) <- W.( +^ ),
  op   T.([ - ]) <- (fun (w : W.word) => w)
  proof T.addrA by exact W.xorwA,
        T.addrC by exact W.xorwC,
        T.add0r by (move=> x; rewrite W.xorwC W.xorw0),
        T.addNr by (move=> x; exact W.xorwK).

(* X.Agg_secure: a two-key forgery for the XOR aggregate is a one-key forgery *)

end XorAgg.
