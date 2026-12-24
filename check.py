"""Check the article table. Python 3.9+ with assertions enabled."""
from forward import trial
from reverse import audit

if not __debug__:
    raise RuntimeError("Enable assertions")

expected = {12:359878116, 13:368091922, 24:441916243, 25:442099690,
            40:444428620, 41:444429360, 64:444444438, 65:444444438}
for n, digits in expected.items():
    a = trial(n//2, n-n//2)
    x = audit(*a)
    value = x * 10**9 // 1
    print(f"{n:2d}  0.{value:09d}")
    assert value == digits
print("All directions, maxima and table entries agree.")
