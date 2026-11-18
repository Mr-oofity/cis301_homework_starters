// #Sireum #Logika
//@Logika: --manual

//YOU DO THIS
//Add proof blocks in the fourTimes function and the test code
//When you finish, the assert statements should be verified

//You should not make any changes other than adding proof blocks

import org.sireum._
import org.sireum.justification._
import org.sireum.justification.natded.prop._

def fourTimes(x: Z, y: Z): Z = {
  Contract(
    Requires(x == y & y > 0),
    Ensures(
      Res[Z] == 4*x,
      Res[Z] >= 4
    )
  )

  var sub: Z = x + y
  sub = sub * 2

  Deduce(
    100 (x == y & y >0) by Premise,
    1 (x == y) by AndE1(100),
    2 (y > 0) by AndE2(100),
    3 (x > 0) by Algebra*(1, 2),

    4 (Old(sub) == x +y) by Premise,
    5 (sub == Old(sub) * 2) by Premise,
    6 (sub == (x + y) * 2) by Algebra*(4, 5),

    7 (x + y >= 2) by Algebra*(2, 3),
    8 ((x + y) * 2 >= 4) by Algebra*(7),
    9 (sub >= 4) by Algebra*(6, 8),

    10 (x * 2 == x + y) by Algebra*(1),
    11 ((x*2) *2 == x* 4) by Algebra*(6, 10),
    12 (sub == 4*x) by Algebra*(6, 10, 11)
  )

  return sub
}

//////////// Test code (asserts should hold when you finish) /////////////

val a: Z = Z.read()
val b: Z = Z.read()

assume(a == 4)
assume(b > 4 & b < 6)

Deduce(
  1 (a == 4) by Premise,
  2 (b > 4 & b < 6) by Premise,
  3 (b > 4) by AndE1(2),
  4 (b < 6) by AndE2(2),
  
  5 (b-1 > 0) by Algebra*(3),
  6 (b == 5) by Algebra*(3, 4),
  7 (a == b-1) by Algebra*(1,6),

  8 (a == b-1 & b-1 > 0) by AndI(7, 5)
)

var test: Z = fourTimes(a, b-1)


Deduce(
  1 (test ==  4*a) by Premise,
  2 (test >= 4) by Premise,
  3 (a == 4) by Premise,

  4 (16 == 4 * a) by Algebra*(3),
  5 (test == 16) by Algebra*(1, 4)  
)

assert(test == 16)


/////////

val j: Z = 7
val k: Z = 4

Deduce(
  1 (j == 7) by Premise,
  2 (k == 4) by Premise,
  
  3 (j-3 == 4) by Algebra*(1),
  4 (j-3 == k) by Algebra*(2, 3),
  5 (k > 0) by Algebra*(2),

  6 (j-3 == k & k > 0) by AndI(4, 5)
)

test = fourTimes(j-3, k)

Deduce(
  1 (j == 7) by Premise,
  2 (k == 4) by Premise,
  
  3 (j-3 == 4) by Algebra*(1),
  4 (test == 4*(j-3)) by Premise,
  5 (test == 4*4) by Algebra*(3, 4),
  6 (test == 16) by Algebra*(5)
)

assert(test == 16)
