// Canonical base-256, least significant digit first. No host-word cutoff.
#[derive(Clone, PartialEq, Eq)]
enum Natural {
    Small(u64),
    Large(Rc<[u8]>),
}
fn zero() -> Natural {
    Natural::Small(0)
}
fn one() -> Natural {
    Natural::Small(1)
}
fn num(b: u8) -> V {
    Number(Natural::Small(b.into()))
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
        n = n.mul(&Natural::Small(10)).add(&nat(&num(d - b'0')));
    }
    Number(n)
}
impl Natural {
    fn byte(&self) -> Option<u8> {
        match self {
            Self::Small(n) => (*n).try_into().ok(),
            Self::Large(_) => None,
        }
    }
    fn digits(&self) -> std::borrow::Cow<'_, [u8]> {
        match self {
            Self::Small(n) => n.to_le_bytes()[..8 - (n.leading_zeros() / 8) as usize]
                .to_vec()
                .into(),
            Self::Large(xs) => xs.as_ref().into(),
        }
    }
    fn canonical(mut digits: Vec<u8>) -> Self {
        while digits.last() == Some(&0) {
            digits.pop();
        }
        if digits.len() <= 8 {
            let mut word = [0; 8];
            word[..digits.len()].copy_from_slice(&digits);
            Self::Small(u64::from_le_bytes(word))
        } else {
            Self::Large(digits.into())
        }
    }
    fn add(&self, b: &Self) -> Self {
        if let (Self::Small(x), Self::Small(y)) = (self, b) {
            if let Some(n) = x.checked_add(*y) {
                return Self::Small(n);
            }
        }
        let left = self.digits();
        let right = b.digits();
        let mut out = vec![];
        let mut carry = 0;
        for i in 0..left.len().max(right.len()) {
            let d = carry + *left.get(i).unwrap_or(&0) as u16 + *right.get(i).unwrap_or(&0) as u16;
            out.push(d as u8);
            carry = d >> 8;
        }
        if carry > 0 {
            out.push(carry as u8);
        }
        Self::canonical(out)
    }
    fn checked_sub(&self, b: &Self) -> Option<Self> {
        if let (Self::Small(x), Self::Small(y)) = (self, b) {
            return x.checked_sub(*y).map(Self::Small);
        }
        let left = self.digits();
        let right = b.digits();
        if left.len() < right.len() {
            return None;
        }
        let mut out = vec![];
        let mut borrow = 0;
        for (i, x) in left.iter().enumerate() {
            let d = *x as i16 - *right.get(i).unwrap_or(&0) as i16 - borrow;
            out.push(d as u8);
            borrow = (d < 0) as i16;
        }
        (borrow == 0).then(|| Self::canonical(out))
    }
    fn sub(&self, b: &Self) -> Self {
        self.checked_sub(b).unwrap_or_else(zero)
    }
    fn mul(&self, b: &Self) -> Self {
        if let (Self::Small(x), Self::Small(y)) = (self, b) {
            if let Some(n) = x.checked_mul(*y) {
                return Self::Small(n);
            }
        }
        let left = self.digits();
        let right = b.digits();
        let mut out = vec![0; left.len() + right.len()];
        for (i, x) in left.iter().enumerate() {
            let mut carry = 0;
            for (j, y) in right.iter().enumerate() {
                let d = (*x as u16) * (*y as u16) + out[i + j] as u16 + carry;
                out[i + j] = d as u8;
                carry = d >> 8;
            }
            out[i + right.len()] = carry as u8;
        }
        Self::canonical(out)
    }
    fn divide(&self, b: &Self) -> Self {
        if let (Self::Small(x), Self::Small(y)) = (self, b) {
            if let Some(n) = x.checked_div(*y) {
                return Self::Small(n);
            }
        }
        let left = self.digits();

        assert!(*b != zero(), "division by zero");
        let mut out = vec![0; left.len()];
        let mut rem = zero();
        for i in (0..left.len() * 8).rev() {
            rem = rem.add(&rem);
            if left[i / 8] & (1 << (i % 8)) != 0 {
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
