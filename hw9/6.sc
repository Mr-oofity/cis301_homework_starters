// #Sireum #Logika
//@Logika: --manual

import org.sireum._
import org.sireum.justification._
import org.sireum.justification.natded.prop._


//YOU DO THIS:
//Add deduce blocks so the assert holds.

//Do not change anything in the program or assert.

val x: Z = Z.read()

assume (x >= 1 & x <= 3)

var result: Z = x

if (x == 1) {
    result = result * 6
    Deduce(
        1 (x == 1) by Premise,
        2 (Old(result) == x) by Premise,
        3 (Old(result) == 1) by Algebra*(1,2),

        4 (result == Old(result) * 6) by Premise,
        5 (result == 1 * 6) by Algebra*(3, 4),
        6 (result == 6) by Algebra*(5)
    )
} else {
    

    if (x == 2) {
        result = result * 3

        Deduce(
            1 (x == 2) by Premise,
            2 (Old(result) == x) by Premise,
            3 (Old(result) == 2) by Algebra*(1, 2),

            4 (result == Old(result) * 3) by Premise,
            5 (result == 2 * 3) by Algebra*(3, 4),
            6 (result == 6) by Algebra*(5)
        )
    } else {
        result = result + 3

        Deduce(
            1 (!(x == 1)) by Premise,
            2 (x != 1) by Algebra*(1),
            3 (x >= 1 & x <= 3) by Premise,
            4 (x > 1) by Algebra*(2, 3),
            5 (!(x == 2)) by Premise,
            6 (x != 2) by Algebra*(5),
            7 (x == 3) by Algebra*(1, 3, 5),

            8 (Old(result) == x) by Premise,
            9 (Old(result) == 3) by Algebra*(7, 8),
            
            10 (result == Old(result) + 3) by Premise,
            11 (result == 3 + 3) by Algebra*(9, 10),
            12 (result == 6) by Algebra*(11)
        )
    }

    Deduce(
        1 (result == 6) by Premise
    )
}

Deduce(
        1 (result == 6) by Premise
)

//add a Deduce block here to summarize what you learned in the outer if/else


assert(result == 6)
