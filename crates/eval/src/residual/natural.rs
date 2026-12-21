// Canonical base-256, least significant digit first. No host-word cutoff.
#[derive(Clone, PartialEq, Eq)]
struct Natural(Vec<u8>);
fn zero() -> Natural {
    Natural(vec![])
}
fn one() -> Natural {
    Natural(vec![1])
}
fn num(b: u8) -> V {
    Number(if b == 0 { zero() } else { Natural(vec![b]) })
}
fn nat(x: &V) -> Natural {
    let Number(n) = force(x) else {
        panic!("expected Nat")
    };
    n
}
fn number(s: &str) -> V {
    let mut n = zero();
    for d in s.bytes() {
        n = n.mul(&Natural(vec![10])).add(&nat(&num(d - b'0')));
    }
    Number(n)
}
impl Natural {
    fn byte(&self) -> Option<u8> {
        match self.0.as_slice() {
            [] => Some(0),
            [n] => Some(*n),
            _ => None,
        }
    }
    fn canonical(mut digits: Vec<u8>) -> Self {
        while digits.last() == Some(&0) {
            digits.pop();
        }
        Self(digits)
    }
    fn add(&self, b: &Self) -> Self {
        let mut out = vec![];
        let mut carry = 0;
        for i in 0..self.0.len().max(b.0.len()) {
            let d = carry + *self.0.get(i).unwrap_or(&0) as u16 + *b.0.get(i).unwrap_or(&0) as u16;
            out.push(d as u8);
            carry = d >> 8;
        }
        if carry > 0 {
            out.push(carry as u8);
        }
        Self(out)
    }
    fn checked_sub(&self, b: &Self) -> Option<Self> {
        if self.0.len() < b.0.len() {
            return None;
        }
        let mut out = vec![];
        let mut borrow = 0;
        for (i, x) in self.0.iter().enumerate() {
            let d = *x as i16 - *b.0.get(i).unwrap_or(&0) as i16 - borrow;
            out.push(d as u8);
            borrow = (d < 0) as i16;
        }
        (borrow == 0).then(|| Self::canonical(out))
    }
    fn sub(&self, b: &Self) -> Self {
        self.checked_sub(b).unwrap_or_else(zero)
    }
    fn mul(&self, b: &Self) -> Self {
        let mut out = vec![0; self.0.len() + b.0.len()];
        for (i, x) in self.0.iter().enumerate() {
            let mut carry = 0;
            for (j, y) in b.0.iter().enumerate() {
                let d = (*x as u16) * (*y as u16) + out[i + j] as u16 + carry;
                out[i + j] = d as u8;
                carry = d >> 8;
            }
            out[i + b.0.len()] = carry as u8;
        }
        Self::canonical(out)
    }
    fn divide(&self, b: &Self) -> Self {
        assert!(!b.0.is_empty(), "division by zero");
        let mut out = vec![0; self.0.len()];
        let mut rem = zero();
        for i in (0..self.0.len() * 8).rev() {
            rem = rem.add(&rem);
            if self.0[i / 8] & (1 << (i % 8)) != 0 {
                rem = rem.add(&one());
            }
            if let Some(next) = rem.checked_sub(b) {
                rem = next;
                out[i / 8] |= 1 << (i % 8);
            }
        }
        Self::canonical(out)
    }
}
#[derive(Clone, Copy)]
enum Arithmetic {
    Add,
    Subtract,
    Multiply,
    Quotient,
}
fn arithmetic(op: Arithmetic, args: Vec<V>) -> V {
    if args.len()
        < if matches!(op, Arithmetic::Quotient) {
            4
        } else {
            2
        }
    {
        return function(move |x| {
            let mut a = args.clone();
            a.push(x);
            arithmetic(op, a)
        });
    }
    let a = nat(&args[0]);
    let b = nat(&args[1]);
    Number(match op {
        Arithmetic::Add => a.add(&b),
        Arithmetic::Subtract => a.sub(&b),
        Arithmetic::Multiply => a.mul(&b),
        Arithmetic::Quotient => a
            .checked_sub(&nat(&args[3]).add(&one()))
            .map_or_else(zero, |x| x.divide(&b).add(&one())),
    })
}
