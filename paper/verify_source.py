"""Recheck the exact computational steps in the Jacobson proof source."""

from fractions import Fraction
from pathlib import Path
import hashlib
import runpy
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
ROUND = ROOT / '第四轮'
COMPUTE = ROUND / '计算'
STRUCTURE = ROUND / '结构'
ANCHOR = ROUND / '锚点'
OLD = ROOT / '工作' / 'literature' / 'round3'


def run(script, *args):
    subprocess.run([sys.executable, str(script), *map(str, args)], cwd=ROOT, check=True)


def check_hash(path, expected):
    assert hashlib.sha256(path.read_bytes()).hexdigest().upper() == expected, path


def main():
    if not __debug__:
        raise RuntimeError('Run the proof verifier with assertions enabled.')
    final = COMPUTE / 'certificate_variance_station_001752.json'
    parent = COMPUTE / 'certificate_variance_theta4957.json'
    universal = COMPUTE / 'certificate_blend_repaired.json'
    check_hash(final, '2B22C96782A9F0E643E053AD81F08E020FC12F880E2F618F2191241E01ECE926')
    check_hash(parent, 'C569EF48B0D7ECF1FDD4FF457BA4796ADBF5829B85B8614DDB0C25AF0DC7383B')
    check_hash(universal, '951BC4455768D279178B8A6A39B52A18B5155B2FDD0F9EDB2D69F0FCB7864825')

    run(OLD / 'verify_product_constant.py')
    run(OLD / 'partner_conflict_verify.py')
    cyclic = runpy.run_path(str(ROUND / 'cyclic_allocation.py'))
    record = cyclic['verify'](32, Fraction(11, 4), Fraction(109, 200), Fraction(773, 1000))
    print('Exact cycle allocation', record, flush=True)
    run(ROUND / 'verify_local_envelope.py')
    run(ANCHOR / 'verify_low_graph_bridge.py')

    run(STRUCTURE / 'verify_c5_polynomial.py', STRUCTURE / 'c5_light_01_retry.json')
    run(COMPUTE / 'verify_conditional.py', COMPUTE / 'certificate_universal_variance_v2.json')
    # This recursively checks the parent, the base bound, and the density row.
    run(COMPUTE / 'verify_conditional.py', final)

    run(STRUCTURE / 'verify_effective_support.py', '--theta', '2491/5000',
        '--padded-defect', '219/125000', '--cells', 100, '--joint')
    run(ANCHOR / 'verify_degree_corrected_anchor.py')
    assert Fraction(2491, 5000) - Fraction(12500, 25091) == Fraction(1681, 125455000)
    print('All exact checks for source.md passed.', flush=True)


if __name__ == '__main__':
    main()
