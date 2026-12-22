"""Check bbb50.txt against the symbolic table and an executable reference."""
import m44
from guest50 import Checks

if __name__ == '__main__':
    Checks(m44, 50, 'AU', '', (32, -7, 2), (131, 8), 3).run()
