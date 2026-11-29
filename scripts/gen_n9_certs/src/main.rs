mod lean_exact;

use lean_exact::{
    box_in_r1b, box_in_r1d, box_in_stage0, box_inside_cplus9, box_outside_cminus9,
    box_outside_cplus9, box_rmax_sq_i, box_rmin_sq_i, check_double_crit_leaf_exact,
    check_stage1c_leaf_exact, check_stage1d_leaf_exact, check_two_var_leaf9_exact,
    check_two_var_leaf_q3_exact, CPLUS_XMY_I, S_I,
};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

// ============================================================================
// PART 1: FAST f64 CANDIDATE SUGGESTOR + COORDINATE-DESCENT WEIGHT POLISH
// ============================================================================

type Cf = (f64, f64);
const A0_F: [f64; 6] = [1260.0, -2100.0, 2100.0, -1260.0, 420.0, -60.0];
const A1_F: [f64; 6] = [-420.0, 1050.0, -1260.0, 840.0, -300.0, 45.0];
const A2_F: [f64; 6] = [210.0, -630.0, 840.0, -600.0, 225.0, -35.0];

#[inline] fn cadd(a: Cf, b: Cf) -> Cf { (a.0 + b.0, a.1 + b.1) }
#[inline] fn csub(a: Cf, b: Cf) -> Cf { (a.0 - b.0, a.1 - b.1) }
#[inline] fn cmul(a: Cf, b: Cf) -> Cf { (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0) }
#[inline] fn cconj(a: Cf) -> Cf { (a.0, -a.1) }
#[inline] fn cnsq(a: Cf) -> f64 { a.0 * a.0 + a.1 * a.1 }
#[inline] fn cinv(a: Cf) -> Cf { let d = cnsq(a); (a.0 / d, -a.1 / d) }

fn sc_f(c: &[Cf; 6]) -> bool {
    let mut p = c.to_vec();
    for deg in (1..=5).rev() {
        if cnsq(p[0]) <= cnsq(p[deg]) * 1.00001 { return false; }
        let mut q = vec![(0.0, 0.0); deg];
        let a0c = cconj(p[0]);
        let ad = p[deg];
        for k in 0..deg {
            q[k] = csub(cmul(a0c, p[k]), cmul(ad, cconj(p[deg - k])));
        }
        p = q;
    }
    true
}

fn eval_f(c: &[Cf; 6], u: Cf) -> Cf {
    let mut acc = c[5];
    for k in (0..5).rev() { acc = cadd(cmul(acc, u), c[k]); }
    acc
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs(); b = b.abs();
    while b != 0 { let t = a % b; a = b; b = t; }
    a
}

fn reduce_weights(w: [(i128, i128); 3]) -> [(i128, i128); 3] {
    let mut g = 0i128;
    for &(r, i) in &w { g = gcd_i128(g, r); g = gcd_i128(g, i); }
    if g <= 1 { return w; }
    [(w[0].0 / g, w[0].1 / g), (w[1].0 / g, w[1].1 / g), (w[2].0 / g, w[2].1 / g)]
}

fn eval_combo_margin(
    w: [(i128, i128); 3],
    pcs: &[[Cf; 6]; 3],
    vs: &[[Cf; 64]; 3],
) -> f64 {
    let wf: [Cf; 3] = [(w[0].0 as f64, w[0].1 as f64), (w[1].0 as f64, w[1].1 as f64), (w[2].0 as f64, w[2].1 as f64)];
    let denom = 280.0 * (wf[0].0.hypot(wf[0].1) + wf[1].0.hypot(wf[1].1) + wf[2].0.hypot(wf[2].1));
    if denom == 0.0 { return 0.0; }
    let mut cc = [(0.0, 0.0); 6];
    for k in 0..6 {
        for j in 0..3 { cc[k] = cadd(cc[k], cmul(wf[j], pcs[j][k])); }
    }
    if !sc_f(&cc) { return 0.0; }
    let mut mn = f64::INFINITY;
    for idx in 0..64 {
        let mut z = (0.0, 0.0);
        for j in 0..3 { z = cadd(z, cmul(wf[j], vs[j][idx])); }
        let n = z.0.hypot(z.1);
        if n < mn { mn = n; }
    }
    mn / denom
}

/// Suggest hybrid candidates: `(margin_est, is_pure_q3, (a1, a2, a3))` sorted best-first.
fn suggest_hybrid(
    x2: i128, y2: i128, x3: i128, y3: i128, hx3: i128, hy3: i128, deep: bool,
) -> Vec<(f64, bool, [(i128, i128); 3])> {
    let w2 = (x2 as f64 / S_I as f64, y2 as f64 / S_I as f64);
    let w3 = (x3 as f64 / S_I as f64, y3 as f64 / S_I as f64);
    let mx3 = (x3 - hx3).abs().max((x3 + hx3).abs()) as f64 / S_I as f64;
    let my3 = (y3 - hy3).abs().max((y3 + hy3).abs()) as f64 / S_I as f64;
    let r3 = mx3.hypot(my3).min(1.0);
    let iw2 = cinv(w2);
    let iw3 = cinv(w3);

    let mut pc1 = [(0.0, 0.0); 6];
    let mut pc2 = [(0.0, 0.0); 6];
    let mut pc3 = [(0.0, 0.0); 6];
    let mut pc_q3p = [(0.0, 0.0); 6];
    let s23 = cadd(w2, w3);
    let p23 = cmul(w2, w3);
    let w3p1 = (1.0 + w3.0, w3.1);
    let w2p1 = (1.0 + w2.0, w2.1);
    let mut r3k = 1.0;
    let mut iw2p = [(1.0, 0.0); 8];
    let mut iw3p = [(1.0, 0.0); 8];
    for k in 1..8 { iw2p[k] = cmul(iw2p[k - 1], iw2); iw3p[k] = cmul(iw3p[k - 1], iw3); }
    for k in 0..6 {
        let a0 = A0_F[k]; let a1 = A1_F[k]; let a2 = A2_F[k];
        pc1[k] = ((a0 + a1 * s23.0 + a2 * p23.0) * r3k, (a1 * s23.1 + a2 * p23.1) * r3k);
        let t0 = (a0 * iw2p[k].0, a0 * iw2p[k].1);
        let t1 = cmul((a1 * w3p1.0, a1 * w3p1.1), iw2p[k + 1]);
        let t2 = cmul((a2 * w3.0, a2 * w3.1), iw2p[k + 2]);
        let sum2 = cadd(cadd(t0, t1), t2);
        pc2[k] = (sum2.0 * r3k, sum2.1 * r3k);
        let u0 = (a0 * iw3p[k].0, a0 * iw3p[k].1);
        let u1 = cmul((a1 * w2p1.0, a1 * w2p1.1), iw3p[k + 1]);
        let u2 = cmul((a2 * w2.0, a2 * w2.1), iw3p[k + 2]);
        let sum3 = cadd(cadd(u0, u1), u2);
        pc3[k] = (sum3.0 * r3k, sum3.1 * r3k);
        let q0 = (a0, 0.0);
        let q1 = cmul((a1 * w2p1.0, a1 * w2p1.1), iw3);
        let q2 = cmul((a2 * w2.0, a2 * w2.1), iw3p[2]);
        pc_q3p[k] = cadd(cadd(q0, q1), q2);
        r3k *= r3;
    }

    const NP: usize = 64;
    let pcs = [pc1, pc2, pc3];
    let mut vs = [[(0.0, 0.0); NP]; 3];
    let mut v_q3p = [(0.0, 0.0); NP];
    for idx in 0..NP {
        let ang = 2.0 * std::f64::consts::PI * (idx as f64) / (NP as f64);
        let u = (ang.cos(), ang.sin());
        for j in 0..3 { vs[j][idx] = eval_f(&pcs[j], u); }
        v_q3p[idx] = eval_f(&pc_q3p, u);
    }

    let mut cands: Vec<(f64, bool, [(i128, i128); 3])> = Vec::new();
    // 1. Pure Q3 (unit-disk collapse, quadratic in w3⁻¹) — super fast & low Lipschitz!
    if sc_f(&pc_q3p) {
        let m = v_q3p.iter().map(|z| z.0.hypot(z.1)).fold(f64::INFINITY, f64::min) / 280.0;
        if m > 1.001 { cands.push((m + 0.06, true, [(0, 0), (0, 0), (1, 0)])); }
    }
    // 2. Single Q1, Q2
    let singles = [[(1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0)]];
    for i in 0..2 {
        if sc_f(&pcs[i]) {
            let m = vs[i].iter().map(|z| z.0.hypot(z.1)).fold(f64::INFINITY, f64::min) / 280.0;
            if m > 1.001 { cands.push((m, false, singles[i])); }
        }
    }
    cands.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    if let Some(&(m, _, _)) = cands.first() {
        if m > 1.35 { return cands.into_iter().take(2).collect(); }
    }

    // 3. Two-term combos
    const WSC: i128 = 128;
    let rot_angles: &[(f64, f64)] = if deep {
        &[(1.0, 0.0), (0.866025, 0.5), (0.866025, -0.5), (0.5, 0.866025), (0.5, -0.866025)]
    } else {
        &[(1.0, 0.0), (0.866025, 0.5), (0.866025, -0.5)]
    };
    let mults: &[f64] = if deep { &[0.12, 0.25, 0.45, 0.75, 1.15, 1.8] } else { &[0.25, 0.5, 1.0] };
    for i in 0..3 {
        let (imin, _) = vs[i].iter().enumerate()
            .min_by(|a, b| a.1.0.hypot(a.1.1).partial_cmp(&b.1.0.hypot(b.1.1)).unwrap()).unwrap();
        let vi_n = vs[i][imin].0.hypot(vs[i][imin].1);
        for j in 0..3 {
            if i == j { continue; }
            let vj = vs[j][imin]; let vj_n = vj.0.hypot(vj.1);
            if vj_n < 1e-6 { continue; }
            let d = ((vs[i][imin].0 * vj.0 + vs[i][imin].1 * vj.1) / (vj_n * vj_n),
                     (vs[i][imin].1 * vj.0 - vs[i][imin].0 * vj.1) / (vj_n * vj_n));
            let dn = d.0.hypot(d.1);
            if dn < 1e-9 { continue; }
            let base_dir = (d.0 / dn, d.1 / dn);
            let ratio = (vi_n / vj_n).min(1.0);
            let mut bm = 0.0;
            let mut bw = None;
            for &(ca, sa) in rot_angles {
                let dir = (base_dir.0 * ca - base_dir.1 * sa, base_dir.0 * sa + base_dir.1 * ca);
                for &mult in mults {
                    let sc = (mult * ratio).min(1.0);
                    let lr = (sc * dir.0 * WSC as f64).round() as i128;
                    let li = (sc * dir.1 * WSC as f64).round() as i128;
                    if lr == 0 && li == 0 { continue; }
                    let mut w = [(0, 0); 3];
                    w[i] = (WSC, 0); w[j] = (lr, li);
                    let mp = eval_combo_margin(w, &pcs, &vs);
                    if mp > bm { bm = mp; bw = Some(w); }
                }
            }
            if bm > 1.001 { cands.push((bm, false, reduce_weights(bw.unwrap()))); }
        }
    }

    // 4. Three-term combos + coordinate-descent polish when margin < 1.25
    cands.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let top_non_pure: Vec<_> = cands.iter().filter(|c| !c.1).take(if deep { 2 } else { 1 }).cloned().collect();
    if !top_non_pure.is_empty() && top_non_pure[0].0 < 1.28 {
        let mut extra = Vec::new();
        for (cur_m, _, w0) in top_non_pure {
            let max_c = w0.iter().map(|z| z.0.abs().max(z.1.abs())).max().unwrap_or(1);
            let sc_up = if max_c < 64 { 128 / max_c.max(1) } else { 1 };
            let mut best_w = [(w0[0].0 * sc_up, w0[0].1 * sc_up), (w0[1].0 * sc_up, w0[1].1 * sc_up), (w0[2].0 * sc_up, w0[2].1 * sc_up)];
            let mut best_m = cur_m;
            // Try adding missing 3rd component
            if let Some(z_idx) = (0..3).find(|&k| best_w[k] == (0, 0)) {
                let wsf: [Cf; 3] = [(best_w[0].0 as f64, best_w[0].1 as f64), (best_w[1].0 as f64, best_w[1].1 as f64), (best_w[2].0 as f64, best_w[2].1 as f64)];
                let mut cur_v = [(0.0, 0.0); NP];
                for idx in 0..NP {
                    for j in 0..3 { cur_v[idx] = cadd(cur_v[idx], cmul(wsf[j], vs[j][idx])); }
                }
                let (imin, _) = cur_v.iter().enumerate()
                    .min_by(|a, b| a.1.0.hypot(a.1.1).partial_cmp(&b.1.0.hypot(b.1.1)).unwrap()).unwrap();
                let cv_n = cur_v[imin].0.hypot(cur_v[imin].1);
                let vz = vs[z_idx][imin]; let vzn = vz.0.hypot(vz.1);
                if vzn > 1e-6 {
                    let d = ((cur_v[imin].0 * vz.0 + cur_v[imin].1 * vz.1) / (vzn * vzn),
                             (cur_v[imin].1 * vz.0 - cur_v[imin].0 * vz.1) / (vzn * vzn));
                    let dn = d.0.hypot(d.1);
                    if dn > 1e-9 {
                        let base_dir = (d.0 / dn, d.1 / dn);
                        let mag_base = (cv_n / vzn).min(128.0);
                        for &(ca, sa) in &[(1.0, 0.0), (0.866025, 0.5), (0.866025, -0.5)] {
                            let dir = (base_dir.0 * ca - base_dir.1 * sa, base_dir.0 * sa + base_dir.1 * ca);
                            for &mult in &[0.12, 0.25, 0.5, 0.85] {
                                let lr = (mult * mag_base * dir.0).round() as i128;
                                let li = (mult * mag_base * dir.1).round() as i128;
                                if lr == 0 && li == 0 { continue; }
                                let mut w3 = best_w; w3[z_idx] = (lr, li);
                                let mp = eval_combo_margin(w3, &pcs, &vs);
                                if mp > best_m { best_m = mp; best_w = w3; }
                            }
                        }
                    }
                }
            }
            // Fast coordinate-descent polish on deep boxes!
            if deep && best_m > 0.99 {
                for &step in &[16i128, 8, 4, 2] {
                    let mut improved = true;
                    let mut iters = 0;
                    while improved && iters < 3 {
                        improved = false;
                        iters += 1;
                        for j in 0..3 {
                            for &(dr, di) in &[(step, 0), (-step, 0), (0, step), (0, -step)] {
                                let mut cand = best_w;
                                cand[j].0 += dr; cand[j].1 += di;
                                let mp = eval_combo_margin(cand, &pcs, &vs);
                                if mp > best_m + 1e-4 {
                                    best_m = mp; best_w = cand; improved = true;
                                }
                            }
                        }
                    }
                }
            }
            if best_m > 1.001 { extra.push((best_m, false, reduce_weights(best_w))); }
        }
        cands.extend(extra);
    }

    cands.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    cands.into_iter().take(if deep { 5 } else { 3 }).collect()
}

// Fast f64 Lipschitz sensitivity estimator for choosing best split axis (0=x2,1=y2,2=x3,3=y3)
fn estimate_sens_axis(
    x2: i128, y2: i128, hx2: i128, hy2: i128,
    x3: i128, y3: i128, hx3: i128, hy3: i128,
    pure_q3: bool, w: [(i128, i128); 3],
) -> usize {
    let hs = [hx2, hy2, hx3, hy3];
    let max_h = hs[0].max(hs[1]).max(hs[2]).max(hs[3]);
    let min_h = hs[0].min(hs[1]).min(hs[2]).min(hs[3]);
    if max_h >= 4 * min_h {
        return (0..4).max_by_key(|&i| hs[i]).unwrap();
    }
    let w2 = (x2 as f64 / S_I as f64, y2 as f64 / S_I as f64);
    let w3 = (x3 as f64 / S_I as f64, y3 as f64 / S_I as f64);
    let r2 = w2.0.hypot(w2.1).max(0.5);
    let r3 = w3.0.hypot(w3.1).max(0.5);
    // Approximate box sensitivity: derivatives wrt w3 are larger when r3 is smaller or Q3 active
    let mut s2 = 1.0;
    let mut s3 = 1.0;
    if pure_q3 {
        s2 = 1.0;
        s3 = 2.5 / (r3 * r3);
    } else {
        let a1 = (w[0].0 as f64).hypot(w[0].1 as f64);
        let a2 = (w[1].0 as f64).hypot(w[1].1 as f64);
        let a3 = (w[2].0 as f64).hypot(w[2].1 as f64);
        let tot = (a1 + a2 + a3).max(1.0);
        s2 = (a1 + a2 * 3.0 / (r2 * r2) + a3) / tot;
        s3 = (a1 + a2 + a3 * 3.0 / (r3 * r3)) / tot;
    }
    let scores = [hx2 as f64 * s2, hy2 as f64 * s2, hx3 as f64 * s3, hy3 as f64 * s3];
    (0..4).max_by(|&i, &j| scores[i].partial_cmp(&scores[j]).unwrap()).unwrap()
}

// ============================================================================
// PART 2: 2D STAGE 1 TREES (Stage 1d, DoubleCrit, Stage 1c)
// ============================================================================

#[derive(Clone, Debug)]
enum Tree2D {
    Skip,
    Leaf(u32),
    SplitX(Box<Tree2D>, Box<Tree2D>),
    SplitY(Box<Tree2D>, Box<Tree2D>),
}

impl Tree2D {
    fn leaf_count(&self) -> usize {
        match self {
            Tree2D::Skip => 0,
            Tree2D::Leaf(_) => 1,
            Tree2D::SplitX(l, r) | Tree2D::SplitY(l, r) => l.leaf_count() + r.leaf_count(),
        }
    }
    fn write_lean(&self, out: &mut impl Write) -> std::io::Result<()> {
        match self {
            Tree2D::Skip => write!(out, ".skip"),
            Tree2D::Leaf(f) => write!(out, ".leaf {}", f),
            Tree2D::SplitX(l, r) => {
                write!(out, ".splitX (")?; l.write_lean(out)?;
                write!(out, ") (")?; r.write_lean(out)?; write!(out, ")")
            }
            Tree2D::SplitY(b, t) => {
                write!(out, ".splitY (")?; b.write_lean(out)?;
                write!(out, ") (")?; t.write_lean(out)?; write!(out, ")")
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Stage1Kind { Stage1d, DoubleCrit, Stage1c }

fn build_2d(kind: Stage1Kind, x: i128, y: i128, hx: i128, hy: i128, depth: usize) -> Tree2D {
    let skip = match kind {
        Stage1Kind::Stage1d => (S_I * S_I < box_rmin_sq_i(x, y, hx, hy)) || (y + hy < 0),
        Stage1Kind::DoubleCrit => (S_I * S_I < box_rmin_sq_i(x, y, hx, hy)) || (y + hy < 0) || box_in_stage0(x, y, hx, hy),
        Stage1Kind::Stage1c => {
            (S_I * S_I < box_rmin_sq_i(x, y, hx, hy)) || (y + hy < 0)
                || box_in_r1d(x, y, hx, hy) || box_in_stage0(x, y, hx, hy) || box_inside_cplus9(x, y, hx, hy)
        }
    };
    if skip { return Tree2D::Skip; }

    let res = match kind {
        Stage1Kind::Stage1d => check_stage1d_leaf_exact(x, y, hx, hy, 7),
        Stage1Kind::DoubleCrit => check_double_crit_leaf_exact(x, y, hx, hy, 7),
        Stage1Kind::Stage1c => check_stage1c_leaf_exact(x, y, hx, hy, 7),
    };
    if let Some(fuel) = res { return Tree2D::Leaf(fuel); }
    assert!(depth < 28 && hx > 1 && hy > 1, "2D stage failed at d={} ({},{}) h=({},{})", depth, x, y, hx, hy);
    if hx >= hy {
        let nh = hx / 2;
        Tree2D::SplitX(
            Box::new(build_2d(kind, x - nh, y, nh, hy, depth + 1)),
            Box::new(build_2d(kind, x + nh, y, nh, hy, depth + 1)),
        )
    } else {
        let nh = hy / 2;
        Tree2D::SplitY(
            Box::new(build_2d(kind, x, y - nh, hx, nh, depth + 1)),
            Box::new(build_2d(kind, x, y + nh, hx, nh, depth + 1)),
        )
    }
}

// ============================================================================
// PART 3: 4D HYBRID TWO-VARIABLE TREE (Stage 2 & Stage 3) + BALANCED SHARDER
// ============================================================================

#[derive(Clone, Debug)]
enum Tree4D {
    Skip,
    Leaf([(i128, i128); 3], u32),
    LeafQ3(u32),
    SplitX2(Box<Tree4D>, Box<Tree4D>),
    SplitY2(Box<Tree4D>, Box<Tree4D>),
    SplitX3(Box<Tree4D>, Box<Tree4D>),
    SplitY3(Box<Tree4D>, Box<Tree4D>),
}

impl Tree4D {
    fn leaf_count(&self) -> usize {
        match self {
            Tree4D::Skip => 0,
            Tree4D::Leaf(_, _) | Tree4D::LeafQ3(_) => 1,
            Tree4D::SplitX2(l, r) | Tree4D::SplitY2(l, r)
            | Tree4D::SplitX3(l, r) | Tree4D::SplitY3(l, r) => l.leaf_count() + r.leaf_count(),
        }
    }
    fn q3_count(&self) -> usize {
        match self {
            Tree4D::LeafQ3(_) => 1,
            Tree4D::Skip | Tree4D::Leaf(_, _) => 0,
            Tree4D::SplitX2(l, r) | Tree4D::SplitY2(l, r)
            | Tree4D::SplitX3(l, r) | Tree4D::SplitY3(l, r) => l.q3_count() + r.q3_count(),
        }
    }
    fn write_lean(&self, out: &mut impl Write) -> std::io::Result<()> {
        match self {
            Tree4D::Skip => write!(out, ".skip"),
            Tree4D::LeafQ3(f) => write!(out, ".leafQ3 {}", f),
            Tree4D::Leaf(w, f) => {
                write!(out, ".leaf ⟨{},{}⟩ ⟨{},{}⟩ ⟨{},{}⟩ {}", w[0].0, w[0].1, w[1].0, w[1].1, w[2].0, w[2].1, f)
            }
            Tree4D::SplitX2(l, r) => {
                write!(out, ".splitX2 (")?; l.write_lean(out)?; write!(out, ") (")?; r.write_lean(out)?; write!(out, ")")
            }
            Tree4D::SplitY2(b, t) => {
                write!(out, ".splitY2 (")?; b.write_lean(out)?; write!(out, ") (")?; t.write_lean(out)?; write!(out, ")")
            }
            Tree4D::SplitX3(l, r) => {
                write!(out, ".splitX3 (")?; l.write_lean(out)?; write!(out, ") (")?; r.write_lean(out)?; write!(out, ")")
            }
            Tree4D::SplitY3(b, t) => {
                write!(out, ".splitY3 (")?; b.write_lean(out)?; write!(out, ") (")?; t.write_lean(out)?; write!(out, ")")
            }
        }
    }
}

fn build_4d(
    stage3: bool,
    x2: i128, y2: i128, hx2: i128, hy2: i128,
    x3: i128, y3: i128, hx3: i128, hy3: i128,
    depth: usize, fails: &AtomicUsize,
) -> Tree4D {
    if box_outside_cplus9(x2, y2, hx2, hy2)
        || box_in_r1b(x2, y2, hx2, hy2)
        || (if stage3 { box_outside_cplus9(x3, y3, hx3, hy3) } else { box_outside_cminus9(x3, y3, hx3, hy3) })
        || (box_rmax_sq_i(x2, y2, hx2, hy2) < box_rmin_sq_i(x3, y3, hx3, hy3))
    {
        return Tree4D::Skip;
    }

    let mut top_cand: Option<(bool, [(i128, i128); 3])> = None;
    if hx2.max(hy2).max(hx3).max(hy3) <= S_I / 4 {
        let cands = suggest_hybrid(x2, y2, x3, y3, hx3, hy3, depth >= 13);
        let max_fuel = if depth >= 16 { 8 } else { 7 };
        for (idx, (_, pure_q3, w)) in cands.into_iter().enumerate() {
            if idx == 0 { top_cand = Some((pure_q3, w)); }
            if pure_q3 {
                if let Some(f) = check_two_var_leaf_q3_exact(x2, y2, hx2, hy2, x3, y3, hx3, hy3, max_fuel) {
                    return Tree4D::LeafQ3(f);
                }
            } else {
                if let Some(f) = check_two_var_leaf9_exact(x2, y2, hx2, hy2, x3, y3, hx3, hy3, w[0], w[1], w[2], max_fuel) {
                    return Tree4D::Leaf(w, f);
                }
            }
        }
    }

    if depth >= 36 || hx2 <= 1 || hy2 <= 1 || hx3 <= 1 || hy3 <= 1 {
        let f = fails.fetch_add(1, Ordering::Relaxed);
        if f < 10 {
            eprintln!("FAIL s3={} d={} c2=({:.4},{:.4}) h2=({},{}) c3=({:.4},{:.4}) h3=({},{})",
                stage3, depth, x2 as f64 / S_I as f64, y2 as f64 / S_I as f64, hx2, hy2,
                x3 as f64 / S_I as f64, y3 as f64 / S_I as f64, hx3, hy3);
        }
        return Tree4D::Skip;
    }

    let axis = if let Some((pq3, w)) = top_cand {
        estimate_sens_axis(x2, y2, hx2, hy2, x3, y3, hx3, hy3, pq3, w)
    } else {
        let hs = [hx2, hy2, hx3, hy3];
        (0..4).max_by_key(|&i| hs[i]).unwrap()
    };

    match axis {
        0 => {
            let h = hx2 / 2;
            Tree4D::SplitX2(
                Box::new(build_4d(stage3, x2 - h, y2, h, hy2, x3, y3, hx3, hy3, depth + 1, fails)),
                Box::new(build_4d(stage3, x2 + h, y2, h, hy2, x3, y3, hx3, hy3, depth + 1, fails)),
            )
        }
        1 => {
            let h = hy2 / 2;
            Tree4D::SplitY2(
                Box::new(build_4d(stage3, x2, y2 - h, hx2, h, x3, y3, hx3, hy3, depth + 1, fails)),
                Box::new(build_4d(stage3, x2, y2 + h, hx2, h, x3, y3, hx3, hy3, depth + 1, fails)),
            )
        }
        2 => {
            let h = hx3 / 2;
            Tree4D::SplitX3(
                Box::new(build_4d(stage3, x2, y2, hx2, hy2, x3 - h, y3, h, hy3, depth + 1, fails)),
                Box::new(build_4d(stage3, x2, y2, hx2, hy2, x3 + h, y3, h, hy3, depth + 1, fails)),
            )
        }
        _ => {
            let h = hy3 / 2;
            Tree4D::SplitY3(
                Box::new(build_4d(stage3, x2, y2, hx2, hy2, x3, y3 - h, hx3, h, depth + 1, fails)),
                Box::new(build_4d(stage3, x2, y2, hx2, hy2, x3, y3 + h, hx3, h, depth + 1, fails)),
            )
        }
    }
}

/// Build the full 4D root tree in parallel by fanning out the top 4 binary splits (16 tasks)!
fn build_4d_parallel(stage3: bool) -> (Tree4D, usize) {
    let fails = Arc::new(AtomicUsize::new(0));
    let y3_root = if stage3 { S_I / 2 } else { -(S_I / 2) };
    // Split order: X2, Y2, X3, Y3 -> 16 subtrees
    let mut handles = Vec::new();
    for ix2 in 0..2i128 {
        let nx2 = (-1 + 2 * ix2) * (S_I / 2);
        for iy2 in 0..2i128 {
            let ny2 = S_I / 2 + (-1 + 2 * iy2) * (S_I / 4);
            for ix3 in 0..2i128 {
                let nx3 = (-1 + 2 * ix3) * (S_I / 2);
                for iy3 in 0..2i128 {
                    let ny3 = y3_root + (-1 + 2 * iy3) * (S_I / 4);
                    let fl = fails.clone();
                    handles.push(thread::spawn(move || {
                        build_4d(stage3, nx2, ny2, S_I / 2, S_I / 4, nx3, ny3, S_I / 2, S_I / 4, 4, &fl)
                    }));
                }
            }
        }
    }
    let mut subs: Vec<Tree4D> = handles.into_iter().map(|h| h.join().unwrap()).collect();
    // Reassemble in reverse order (Y3 -> X3 -> Y2 -> X2)
    let mut l3 = Vec::new();
    for i in 0..8 {
        let b = subs.remove(0); let t = subs.remove(0);
        l3.push(Tree4D::SplitY3(Box::new(b), Box::new(t)));
    }
    let mut l2 = Vec::new();
    for _ in 0..4 {
        let l = l3.remove(0); let r = l3.remove(0);
        l2.push(Tree4D::SplitX3(Box::new(l), Box::new(r)));
    }
    let mut l1 = Vec::new();
    for _ in 0..2 {
        let b = l2.remove(0); let t = l2.remove(0);
        l1.push(Tree4D::SplitY2(Box::new(b), Box::new(t)));
    }
    let l = l1.remove(0); let r = l1.remove(0);
    let root = Tree4D::SplitX2(Box::new(l), Box::new(r));
    (root, fails.load(Ordering::Relaxed))
}

// ============================================================================
// PART 4: BALANCED SHARD EMITTER (`Shards/S2_*.lean`, `Shards/S3_*.lean`)
// ============================================================================

#[derive(Clone, Copy)]
struct Box4D { x2: i128, y2: i128, hx2: i128, hy2: i128, x3: i128, y3: i128, hx3: i128, hy3: i128 }

fn fmt_int(x: i128) -> String {
    if x < 0 { format!("({})", x) } else { format!("{}", x) }
}

struct ShardInfo {
    id: usize,
    leaves: usize,
    module_name: String,
    tree_name: String,
    cert_name: String,
}

enum CombNode {
    Shard(usize), // index into ShardInfo
    InlineSkip,
    SplitX2(Box<CombNode>, Box<CombNode>, Box4D),
    SplitY2(Box<CombNode>, Box<CombNode>, Box4D),
    SplitX3(Box<CombNode>, Box<CombNode>, Box4D),
    SplitY3(Box<CombNode>, Box<CombNode>, Box4D),
}

fn shard_tree(
    stage3: bool, prefix: &str, shard_dir: &Path, max_leaves: usize,
    node: &Tree4D, b: Box4D, shards: &mut Vec<ShardInfo>,
) -> CombNode {
    let lc = node.leaf_count();
    if lc == 0 {
        // Pure skip subtree — still emit as a tiny shard? Even better: check if single .skip passes!
        // If `node` is a compound tree of `.skip`s, emit it as a shard (or keep exact structure).
        if matches!(node, Tree4D::Skip) {
            return CombNode::InlineSkip;
        }
    }
    if lc <= max_leaves {
        let id = shards.len();
        let mod_name = format!("{}_{}", prefix, id);
        let tree_name = format!("{}_tree_{}", prefix.to_lowercase(), id);
        let cert_name = format!("{}_cert_{}", prefix.to_lowercase(), id);
        let path = shard_dir.join(format!("{}.lean", mod_name));
        let mut f = BufWriter::new(File::create(&path).unwrap());
        writeln!(f, "import DualSmale9.PureKernel\n").unwrap();
        writeln!(f, "namespace DualSmale\n").unwrap();
        write!(f, "def {} : TwoVarTree :=\n  ", tree_name).unwrap();
        node.write_lean(&mut f).unwrap();
        writeln!(f, "\n").unwrap();
        writeln!(
            f,
            "theorem {} : checkTwoVarTree {} {} {} {} {} {} {} {} {} {} = true := by\n  decide +kernel\n",
            cert_name,
            if stage3 { "true" } else { "false" },
            fmt_int(b.x2), fmt_int(b.y2), fmt_int(b.hx2), fmt_int(b.hy2),
            fmt_int(b.x3), fmt_int(b.y3), fmt_int(b.hx3), fmt_int(b.hy3),
            tree_name
        ).unwrap();
        writeln!(f, "end DualSmale").unwrap();
        shards.push(ShardInfo { id, leaves: lc, module_name: mod_name, tree_name, cert_name });
        return CombNode::Shard(id);
    }
    match node {
        Tree4D::SplitX2(l, r) => {
            let h = b.hx2 / 2;
            let bl = Box4D { x2: b.x2 - h, hx2: h, ..b };
            let br = Box4D { x2: b.x2 + h, hx2: h, ..b };
            let cl = shard_tree(stage3, prefix, shard_dir, max_leaves, l, bl, shards);
            let cr = shard_tree(stage3, prefix, shard_dir, max_leaves, r, br, shards);
            CombNode::SplitX2(Box::new(cl), Box::new(cr), b)
        }
        Tree4D::SplitY2(bot, top) => {
            let h = b.hy2 / 2;
            let bb = Box4D { y2: b.y2 - h, hy2: h, ..b };
            let bt = Box4D { y2: b.y2 + h, hy2: h, ..b };
            let cb = shard_tree(stage3, prefix, shard_dir, max_leaves, bot, bb, shards);
            let ct = shard_tree(stage3, prefix, shard_dir, max_leaves, top, bt, shards);
            CombNode::SplitY2(Box::new(cb), Box::new(ct), b)
        }
        Tree4D::SplitX3(l, r) => {
            let h = b.hx3 / 2;
            let bl = Box4D { x3: b.x3 - h, hx3: h, ..b };
            let br = Box4D { x3: b.x3 + h, hx3: h, ..b };
            let cl = shard_tree(stage3, prefix, shard_dir, max_leaves, l, bl, shards);
            let cr = shard_tree(stage3, prefix, shard_dir, max_leaves, r, br, shards);
            CombNode::SplitX3(Box::new(cl), Box::new(cr), b)
        }
        Tree4D::SplitY3(bot, top) => {
            let h = b.hy3 / 2;
            let bb = Box4D { y3: b.y3 - h, hy3: h, ..b };
            let bt = Box4D { y3: b.y3 + h, hy3: h, ..b };
            let cb = shard_tree(stage3, prefix, shard_dir, max_leaves, bot, bb, shards);
            let ct = shard_tree(stage3, prefix, shard_dir, max_leaves, top, bt, shards);
            CombNode::SplitY3(Box::new(cb), Box::new(ct), b)
        }
        _ => unreachable!(),
    }
}

fn write_comb_tree(node: &CombNode, shards: &[ShardInfo], out: &mut impl Write) -> std::io::Result<()> {
    match node {
        CombNode::Shard(id) => write!(out, "{}", shards[*id].tree_name),
        CombNode::InlineSkip => write!(out, ".skip"),
        CombNode::SplitX2(l, r, _) => {
            write!(out, ".splitX2 (")?; write_comb_tree(l, shards, out)?;
            write!(out, ") (")?; write_comb_tree(r, shards, out)?; write!(out, ")")
        }
        CombNode::SplitY2(b, t, _) => {
            write!(out, ".splitY2 (")?; write_comb_tree(b, shards, out)?;
            write!(out, ") (")?; write_comb_tree(t, shards, out)?; write!(out, ")")
        }
        CombNode::SplitX3(l, r, _) => {
            write!(out, ".splitX3 (")?; write_comb_tree(l, shards, out)?;
            write!(out, ") (")?; write_comb_tree(r, shards, out)?; write!(out, ")")
        }
        CombNode::SplitY3(b, t, _) => {
            write!(out, ".splitY3 (")?; write_comb_tree(b, shards, out)?;
            write!(out, ") (")?; write_comb_tree(t, shards, out)?; write!(out, ")")
        }
    }
}

fn write_comb_proof(node: &CombNode, shards: &[ShardInfo], out: &mut impl Write) -> std::io::Result<()> {
    match node {
        CombNode::Shard(id) => write!(out, "{}", shards[*id].cert_name),
        CombNode::InlineSkip => write!(out, "(by decide +kernel)"),
        CombNode::SplitX2(l, r, _) => {
            write!(out, "combine_splitX2 (by decide +kernel) (")?;
            write_comb_proof(l, shards, out)?; write!(out, ") (")?;
            write_comb_proof(r, shards, out)?; write!(out, ")")
        }
        CombNode::SplitY2(b, t, _) => {
            write!(out, "combine_splitY2 (by decide +kernel) (")?;
            write_comb_proof(b, shards, out)?; write!(out, ") (")?;
            write_comb_proof(t, shards, out)?; write!(out, ")")
        }
        CombNode::SplitX3(l, r, _) => {
            write!(out, "combine_splitX3 (by decide +kernel) (")?;
            write_comb_proof(l, shards, out)?; write!(out, ") (")?;
            write_comb_proof(r, shards, out)?; write!(out, ")")
        }
        CombNode::SplitY3(b, t, _) => {
            write!(out, "combine_splitY3 (by decide +kernel) (")?;
            write_comb_proof(b, shards, out)?; write!(out, ") (")?;
            write_comb_proof(t, shards, out)?; write!(out, ")")
        }
    }
}

fn emit_stage_cert_file(
    stage3: bool, lean_dir: &Path, shard_dir: &Path, root: &Tree4D, max_leaves: usize,
) -> (usize, usize) {
    let prefix = if stage3 { "S3" } else { "S2" };
    let y3_root = if stage3 { S_I / 2 } else { -(S_I / 2) };
    let root_box = Box4D { x2: 0, y2: S_I / 2, hx2: S_I, hy2: S_I / 2, x3: 0, y3: y3_root, hx3: S_I, hy3: S_I / 2 };
    let mut shards = Vec::new();
    let comb = shard_tree(stage3, prefix, shard_dir, max_leaves, root, root_box, &mut shards);
    let cert_file = lean_dir.join(if stage3 { "Stage3Cert.lean" } else { "Stage2Cert.lean" });
    let mut f = BufWriter::new(File::create(&cert_file).unwrap());
    writeln!(f, "import DualSmale9.PureKernel").unwrap();
    for s in &shards {
        writeln!(f, "import DualSmale9.Shards.{}", s.module_name).unwrap();
    }
    writeln!(f, "\nnamespace DualSmale\n").unwrap();
    let tname = if stage3 { "stage3Tree" } else { "stage2Tree" };
    let cname = if stage3 { "stage3_cert" } else { "stage2_cert" };
    write!(f, "def {} : TwoVarTree :=\n  ", tname).unwrap();
    write_comb_tree(&comb, &shards, &mut f).unwrap();
    writeln!(f, "\n").unwrap();
    writeln!(
        f,
        "theorem {} : checkTwoVarTree {} 0 524288 1048576 524288 0 {} 1048576 524288 {} = true :=",
        cname,
        if stage3 { "true" } else { "false" },
        fmt_int(y3_root),
        tname
    ).unwrap();
    write!(f, "  ").unwrap();
    write_comb_proof(&comb, &shards, &mut f).unwrap();
    writeln!(f, "\n\nend DualSmale").unwrap();
    let tot_leaves: usize = shards.iter().map(|s| s.leaves).sum();
    (shards.len(), tot_leaves)
}

fn main() {
    let t_all = Instant::now();
    let lean_dir = Path::new("/Users/ivanbesevic/Documents/work/dual-smale-n9-v2/lean/DualSmale9");
    let shard_dir = lean_dir.join("Shards");
    if shard_dir.exists() { fs::remove_dir_all(&shard_dir).unwrap(); }
    fs::create_dir_all(&shard_dir).unwrap();

    println!("=== Dual Smale n = 9 Bit-Exact Pure Lean 4 Certificate Generator ===");
    println!("Scale S = {}, CPLUS_XMY = {}", S_I, CPLUS_XMY_I);

    // 1. Stage 1d, DoubleCrit, Stage 1c (bit-exact!)
    let t1 = Instant::now();
    let t_1d = build_2d(Stage1Kind::Stage1d, 0, S_I / 2, S_I, S_I / 2, 0);
    let t_dc = build_2d(Stage1Kind::DoubleCrit, 0, S_I / 2, S_I, S_I / 2, 0);
    let t_1c = build_2d(Stage1Kind::Stage1c, 0, S_I / 2, S_I, S_I / 2, 0);
    println!("Stage 1d: {} leaves | DoubleCrit: {} leaves | Stage 1c: {} leaves ({:.2}s)",
        t_1d.leaf_count(), t_dc.leaf_count(), t_1c.leaf_count(), t1.elapsed().as_secs_f64());

    {
        let mut f = BufWriter::new(File::create(lean_dir.join("Stage1Certs.lean")).unwrap());
        writeln!(f, "/-\n  DualSmale9/Stage1Certs.lean\n  100% pure Lean 4 kernel certificates for Stage 0, 1b, 1d, DoubleCrit, and Stage 1c.\n-/\n").unwrap();
        writeln!(f, "import DualSmale9.PureKernel\n\nnamespace DualSmale\n").unwrap();
        writeln!(f, "theorem stage0Box_cert : checkStage0Box = true := by decide +kernel").unwrap();
        writeln!(f, "theorem stage0A1_cert : checkStage0A1 = true := by decide +kernel").unwrap();
        writeln!(f, "theorem stage1b_cert : checkStage1b = true := by decide +kernel\n").unwrap();
        write!(f, "def stage1dTree : CertTree2D :=\n  ").unwrap(); t_1d.write_lean(&mut f).unwrap(); writeln!(f, "\n").unwrap();
        writeln!(f, "theorem stage1d_cert : checkStage1dTree 0 524288 1048576 524288 stage1dTree = true := by\n  decide +kernel\n").unwrap();
        write!(f, "def doubleCritTree : CertTree2D :=\n  ").unwrap(); t_dc.write_lean(&mut f).unwrap(); writeln!(f, "\n").unwrap();
        writeln!(f, "theorem doubleCrit_cert : checkDoubleCritTree 0 524288 1048576 524288 doubleCritTree = true := by\n  decide +kernel\n").unwrap();
        write!(f, "def stage1cTree : CertTree2D :=\n  ").unwrap(); t_1c.write_lean(&mut f).unwrap(); writeln!(f, "\n").unwrap();
        writeln!(f, "theorem stage1c_cert : checkStage1cTree 0 524288 1048576 524288 stage1cTree = true := by\n  decide +kernel\n").unwrap();
        writeln!(f, "end DualSmale").unwrap();
    }

    // 2. Stage 2 (C_+ x C_-)
    let t2 = Instant::now();
    let (tree2, fails2) = build_4d_parallel(false);
    println!("Stage 2: {} leaves ({} pureQ3), fails={}, elapsed={:.2}s",
        tree2.leaf_count(), tree2.q3_count(), fails2, t2.elapsed().as_secs_f64());
    assert_eq!(fails2, 0, "Stage 2 had {} failures!", fails2);
    let (sh2, l2) = emit_stage_cert_file(false, lean_dir, &shard_dir, &tree2, 380);
    println!("  Emitted {} Stage 2 shards ({} leaves total)", sh2, l2);

    // 3. Stage 3 (C_+ x C_+)
    let t3 = Instant::now();
    let (tree3, fails3) = build_4d_parallel(true);
    println!("Stage 3: {} leaves ({} pureQ3), fails={}, elapsed={:.2}s",
        tree3.leaf_count(), tree3.q3_count(), fails3, t3.elapsed().as_secs_f64());
    assert_eq!(fails3, 0, "Stage 3 had {} failures!", fails3);
    let (sh3, l3) = emit_stage_cert_file(true, lean_dir, &shard_dir, &tree3, 380);
    println!("  Emitted {} Stage 3 shards ({} leaves total)", sh3, l3);

    println!("\n=== SUMMARY ===");
    println!("Stage 0 + 1b: 3 leaves");
    println!("Stage 1d:     {} leaves", t_1d.leaf_count());
    println!("DoubleCrit:   {} leaves", t_dc.leaf_count());
    println!("Stage 1c:     {} leaves", t_1c.leaf_count());
    println!("Stage 2:      {} leaves ({} pureQ3) in {} shards", l2, tree2.q3_count(), sh2);
    println!("Stage 3:      {} leaves ({} pureQ3) in {} shards", l3, tree3.q3_count(), sh3);
    println!("GRAND TOTAL:  {} leaves in {} shards (generated in {:.2}s)",
        3 + t_1d.leaf_count() + t_dc.leaf_count() + t_1c.leaf_count() + l2 + l3,
        1 + sh2 + sh3,
        t_all.elapsed().as_secs_f64());
}
