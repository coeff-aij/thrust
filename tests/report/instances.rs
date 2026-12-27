trait Shape {
    fn area(&self) -> i64;
}

struct Square(i64);

impl Shape for Square {
    fn area(&self) -> i64 {
        self.0
    }
}

struct Rectangle(i64, i64);

impl Shape for Rectangle {
    fn area(&self) -> i64 {
        self.0
    }
}

struct Unit(bool);

impl Shape for Unit {
    fn area(&self) -> i64 {
        1
    }
}

struct Frame(Square, Square);

impl Shape for Frame {
    fn area(&self) -> i64 {
        1
    }
}

fn area_of<T: Shape>(shape: &T) -> i64 {
    let area = shape.area();
    if area > 0 {
        area
    } else {
        0
    }
}

fn main() {
    area_of(&Square(1));
    area_of(&Rectangle(1, 2));
    area_of(&Unit(true));
    area_of(&Frame(Square(1), Square(2)));
}
