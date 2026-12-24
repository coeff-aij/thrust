struct Account {
    balance: i64,
}

#[thrust_macros::ensures(result.balance == account.balance - amount)]
fn withdraw(account: Account, amount: i64) -> Account {
    Account {
        balance: account.balance - amount,
    }
}

fn main() {}
