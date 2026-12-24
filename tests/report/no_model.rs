mod bank {
    pub struct Account {
        pub balance: i64,
    }

    #[thrust_macros::ensures(result.balance == account.balance - amount)]
    pub fn withdraw(account: Account, amount: i64) -> Account {
        Account {
            balance: account.balance - amount,
        }
    }
}

#[thrust_macros::ensures(result == rate)]
fn unchanged(rate: f64) -> f64 {
    rate
}

fn main() {}
