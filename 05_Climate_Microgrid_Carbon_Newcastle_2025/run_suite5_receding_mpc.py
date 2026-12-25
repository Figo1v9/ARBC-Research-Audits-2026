import json, time, numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
import sys
sys.path.insert(0, r"d:\lab\P = NP\🟢_Climate_Microgrid_Carbon_ARBC_2025")
import run_climate_microgrid_arbc as mod

rng = np.random.default_rng(2025)
res_mpc = {}
for err_pct in [0.05, 0.10, 0.125, 0.15]:
    pr_f = np.clip(mod.PR_RAW * (1.0 + rng.normal(0.0, err_pct, size=mod.N_HOURS)), mod.PR_MIN, mod.PR_MAX)
    ci_f = np.clip(mod.CI_RAW * (1.0 + rng.normal(0.0, err_pct, size=mod.N_HOURS)), mod.CI_MIN, mod.CI_MAX)
    pu_f = np.maximum(0.0, mod.PU_RAW * (1.0 + rng.normal(0.0, err_pct, size=mod.N_HOURS)))
    pr_fn = (pr_f - mod.PR_MIN) / (mod.PR_MAX - mod.PR_MIN)
    ci_fn = (ci_f - mod.CI_MIN) / (mod.CI_MAX - mod.CI_MIN)

    c_out, d_out = np.zeros(mod.N_HOURS), np.zeros(mod.N_HOURS)
    e = 500.0
    t0 = time.perf_counter()
    for t_cur in range(mod.N_HOURS):
        H = min(24, mod.N_HOURS - t_cur)
        sl = list(range(t_cur, t_cur + H))
        pr_w = pr_fn[sl].copy(); pr_w[0] = mod.PR_NORM[t_cur]
        ci_w = ci_fn[sl].copy(); ci_w[0] = mod.CI_NORM[t_cur]
        pu_w = pu_f[sl].copy();  pu_w[0] = mod.PU_RAW[t_cur]
        v_term = float(np.mean(pr_w + 0.25 * ci_w)) * 0.95 if t_cur + H < mod.N_HOURS else 0.0
        nv = 4 * H + 1
        obj = np.zeros(nv)
        obj[:H] = 150.0 * (pr_w + 0.25 * ci_w + 0.02)
        obj[H:2*H] = -150.0 * (pr_w + 0.25 * ci_w - 0.02)
        obj[3*H] = -v_term
        obj[3*H+1:] = 1.50
        lb = np.zeros(nv); ub = np.full(nv, np.inf)
        ub[:2*H] = 2.0; lb[2*H:3*H+1] = 100.0; ub[2*H:3*H+1] = 900.0
        lb[2*H] = ub[2*H] = e
        re = [0]; ce = [2*H]; ve = [1.0]; be = [e]
        for k in range(H):
            r = k + 1
            re += [r]*4; ce += [2*H+k+1, 2*H+k, k, H+k]; ve += [38.0, -38.0, -5415.0, 6000.0]; be.append(0.0)
        ru = []; cu = []; vu = []; bu = []
        for k in range(H):
            ru += [k]*3; cu += [k, H+k, 3*H+1+k]; vu += [150.0, -150.0, -1.0]; bu.append(4450.0 - pu_w[k])
        res = linprog(obj, A_ub=csc_matrix((vu, (ru, cu)), shape=(H, nv)), b_ub=bu,
                      A_eq=csc_matrix((ve, (re, ce)), shape=(H + 1, nv)), b_eq=be, bounds=list(zip(lb, ub)), method="highs")
        ck = 150.0 * res.x[0]; dk = 150.0 * res.x[H]
        c_out[t_cur] = ck; d_out[t_cur] = dk
        e = min(900.0, max(100.0, e + 0.95 * ck - dk / 0.95))
    met = mod.simulate_exact(c_out, d_out)
    met["wall_s"] = round(time.perf_counter() - t0, 2)
    key = f"receding_1h_noise_{err_pct*100:g}pct"
    res_mpc[key] = met
    print(f"[Receding-1h MPC @ {err_pct*100:4.1f}% Noise] True R={met['R_k']:6.2f}k | CMP={met['CMP_kUSD']:5.2f}k USD | CO2={met['CCB_kgCO2']:7.1f} kg | CPP={met['CPP_k']:.3f}k | {met['wall_s']}s", flush=True)

jpath = mod.OUT_DIR / "climate_microgrid_arbc_results.json"
d = json.loads(jpath.read_text(encoding="utf-8"))
d["suite5_receding_1h_mpc_noise"] = res_mpc
jpath.write_text(json.dumps(d, indent=2), encoding="utf-8")
print("Updated JSON cleanly!")
