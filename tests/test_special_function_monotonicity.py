"""Pytest suite for exact zero-float verification of Theorems 2.1 through 6.1."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import verify_special_function_monotonicity as vsfm


def test_zero_float_ast_audit() -> None:
    assert vsfm.audit_zero_float_ast(ROOT / "scripts" / "verify_special_function_monotonicity.py")
    assert vsfm.audit_zero_float_ast(Path(__file__))


def test_theorem_2_1_gautschi_kershaw_wendel() -> None:
    res = vsfm.verify_theorem_2_1()
    assert res["K_half_t2_at_s_half"] == "1/64"
    assert res["K_s_t1_at_s_half"] == "-1/8"


def test_theorem_3_1_all_step_polygamma_turan() -> None:
    res = vsfm.verify_theorem_3_1()
    assert res["c_inf_2_2"] == "3/10"
    assert res["c_zero_2_2"] == "2/5"
    assert res["spread_2_2"] == "4/3"


def test_theorem_4_1_binet_stirling_variance_pade() -> None:
    res = vsfm.verify_theorem_4_1()
    assert res["basel_var_t4"] == "1/100800"
    assert res["g_lo_at_1"] == "5/62"
    assert res["g_hi_at_1"] == "263/3240"
    assert res["d2_lo_const"] == "29791"
    assert res["d2_hi_const"] == "8586"


def test_theorem_5_1_wallis_elliptic_sandwiches() -> None:
    res = vsfm.verify_theorem_5_1()
    assert res["w_4"] == "1225/16384"
    assert res["step_d8_numer"] == "-9"
    assert res["agm_c4_hi"] == "1/1024"
    assert res["agm_c4_lo"] == "1/1024"


def test_theorem_6_1_digamma_harmonic_pade() -> None:
    res = vsfm.verify_theorem_6_1()
    assert res["dig_k5_coeff"] == "7/480"
    assert res["step_t7_coeff"] == "2071/134400"
    assert res["shifted_const_at_y1"] == "-3032403"
    assert res["lo_at_x0"] == "5/51"
