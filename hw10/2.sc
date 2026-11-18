// #Sireum #Logika
//@Logika: --manual 

//YOU DO THIS
//FIRST, write an appropriate function contract (think about what addFive returns in terms of
  //its parameter.
//NEXT, add proof blocks in the addFive function and the test code
//When you finish, the assert statement should be verified

//You should not make any changes other than adding the function contract and the proof blocks

import org.sireum._
import org.sireum.justification._
import org.sireum.justification.natded.prop._

def addFive(x: Z): Z = {
  //WRITE FUNCTION CONTRACT
  Contract(
    Requires(x > 0),
    Ensures(
      Res[Z] >= 5,
      Res[Z] == x * 5
    )
  )
  var total: Z = x

  total = total + x*11

  total = total - 7*x

  Deduce(
    1 (x > 0) by Premise,
    2 (Old(total) == x + x*11) by Premise,
    3 (total == Old(total) - 7*x) by Premise,

    4 (total == x + x*11 - 7*x) by Algebra*(2, 3),
    5 (total == x*(1 + 11 - 7)) by Algebra*(4),
    6 (total == x*5) by Algebra*(5),

    7 (total >= 5) by Algebra*(1, 6)
  )

  return total
}

//////////// Test code (assert should hold when you finish) /////////////

val a: Z = 8

Deduce(
  1 (a == 8) by Premise,
  2 (12 - a == 4) by Algebra*(1),
  3 (12 -a > 0) by Algebra*(1, 2)
)

var addTest: Z = addFive(12-a)

Deduce(
  1 (a == 8) by Premise,
  2 (12 - a == 4) by Algebra*(1),
  3 (addTest == (12 - a) * 5) by Premise, 
  4 (addTest == 4 * 5) by Algebra*(2, 3),
  5 (addTest == 20) by Algebra*(4)
)

assert(addTest == 20)
