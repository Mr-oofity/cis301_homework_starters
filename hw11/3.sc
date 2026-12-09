// #Sireum #Logika

import org.sireum._

//reverse sequence

//updates a sequence to be its reverse
//e.g. if seq is (1,2,3) then it will be updated
//to be (3,2,1)
def reverseSeq(seq: ZS): Unit = {
  //YOU DO THIS
  //Write the function contract (including Requires, Modifies, and Ensures)
  //Next, write the loop invariant below
  Contract(
    Requires(2 != 0),
    Modifies(seq),
    Ensures(
      ∀ (0 until seq.size)(x => (seq(x) == In(seq)(seq.size-x-1))),
    )
  )

  var i: Z = 0
  while (i < seq.size/2) {
    //YOU DO THIS
    //Write the loop invariant block (including Modifies and all invariants needed)
    //When you finish (and have also written the function contract), the file should be
    //Logika verified
    Invariant(
      Modifies(i, seq),
      i >= 0,
      i <= seq.size / 2,

      seq.size == In(seq).size,

        //what I HAVE changed
      ∀ (0 until i)(x => (seq(x) == In(seq)(seq.size-x-1))),
      ∀ (seq.size-i until seq.size)(x => (seq(seq.size-x-1) == In(seq)(x))),

        //what I HAVEN'T changed
      ∀ (i until seq.size-i)(x => (seq(x) == In(seq)(x))),
    )

    var temp: Z = seq(i)
    seq(i) = seq(seq.size-i-1)
    seq(seq.size-i-1) = temp
    i = i + 1
  }
}

/////////// Test code /////////////////
var list: ZS = ZS(1,2,3)
reverseSeq(list)

assert(list == ZS(3,2,1))

list = ZS()
reverseSeq(list)
assert(list == ZS())

list = ZS(5)
reverseSeq(list)
assert(list == ZS(5))

list = ZS(5,2)
reverseSeq(list)
assert(list == ZS(2,5))