"""Check bbb49.txt against the symbolic table and an executable reference."""
import m45
from guest50 import Checks

if __name__ == '__main__':
    Checks(m45, 49, 'AU', '0111', (144, -13, 3), (235, 4), 7).run()
