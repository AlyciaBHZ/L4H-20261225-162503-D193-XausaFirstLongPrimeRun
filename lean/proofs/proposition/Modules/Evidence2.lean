import Evidence1
import Mathlib.Tactic.IntervalCases

namespace Chains
theorem first : karttunenRun 41041447 5 := by
  constructor
  · intro j hj
    interval_cases j
    · exact ⟨by decide,ProofChain.prime561466804298419⟩
    · exact ⟨by decide,ProofChain.prime105081657443026567307203399327⟩
    · exact ⟨by decide,ProofChain.prime3680718243657860257199487271578931726319598647790475817419⟩
    · exact ⟨by decide,ProofChain.prime4515895596398601183156809966498771461190048265589069362829988211514056588175792144239454871735278160252675566546327⟩
    · exact ⟨by decide,ProofChain.prime6797771012524092623771779304485142642442346157916520947885826249543695343991233355827896430262401313488246525911533141707392133207308898388741113086175926282052045947946197320631490628601552143761595143544139948102525622067912419⟩
  · exact fun h => Nat.not_prime_of_dvd_of_lt (m:=1153) (n:=15403230246237609145077439999224412096228144875318030665765353675380398075651553892316533205529625289567515134685069884379513495984672400465068721597844228151006459392873496765924684559901589523895781973118920468065768888468954278867454479289631948960846713026241942672632633978762756623224450361570533474908439078462865783490536828607469560882120565643670477520349203439474913644414150034976834332910033561076649898016894671023837670326927368712318240781327) (by decide) (by decide) (by decide) h.2
end Chains

namespace Chains
def z7 := repeatMask 7 (pattern [1, 3, 5]) 21
theorem okZ7 : Sound z7 := byPrime (p:=7) (l:=[1, 3, 5]) 21 (by decide) (by decide) (by decide +kernel)
def z13 := repeatMask 13 (pattern [4, 5, 7, 8]) 21
theorem okZ13 : Sound z13 := byPrime (p:=13) (l:=[4, 5, 7, 8]) 21 (by decide) (by decide) (by decide +kernel)
def z19 := repeatMask 19 (pattern [1, 2, 3, 4, 6, 9, 12, 14, 15, 16, 17]) 20
theorem okZ19 : Sound z19 := byPrime (p:=19) (l:=[1, 2, 3, 4, 6, 9, 12, 14, 15, 16, 17]) 20 (by decide) (by decide) (by decide +kernel)
def z31 := repeatMask 31 (pattern [1, 2, 6, 8, 9, 11, 14, 16, 19, 21, 22, 24, 28, 29]) 19
theorem okZ31 : Sound z31 := byPrime (p:=31) (l:=[1, 2, 6, 8, 9, 11, 14, 16, 19, 21, 22, 24, 28, 29]) 19 (by decide) (by decide) (by decide +kernel)
def z37 := repeatMask 37 (pattern [3, 33]) 19
theorem okZ37 : Sound z37 := byPrime (p:=37) (l:=[3, 33]) 19 (by decide) (by decide) (by decide +kernel)
def z43 := repeatMask 43 (pattern [16, 26]) 19
theorem okZ43 : Sound z43 := byPrime (p:=43) (l:=[16, 26]) 19 (by decide) (by decide) (by decide +kernel)
def z61 := repeatMask 61 (pattern [4, 7, 53, 56]) 18
theorem okZ61 : Sound z61 := byPrime (p:=61) (l:=[4, 7, 53, 56]) 18 (by decide) (by decide) (by decide +kernel)
def z67 := repeatMask 67 (pattern [3, 12, 31, 35, 54, 63]) 18
theorem okZ67 : Sound z67 := byPrime (p:=67) (l:=[3, 12, 31, 35, 54, 63]) 18 (by decide) (by decide) (by decide +kernel)
def z73 := repeatMask 73 (pattern [7, 10, 15, 16, 19, 21, 24, 35, 37, 48, 51, 53, 56, 57, 62, 65]) 18
theorem okZ73 : Sound z73 := byPrime (p:=73) (l:=[7, 10, 15, 16, 19, 21, 24, 35, 37, 48, 51, 53, 56, 57, 62, 65]) 18 (by decide) (by decide) (by decide +kernel)
def z79 := repeatMask 79 (pattern [4, 9, 11, 17, 18, 20, 21, 25, 38, 40, 53, 57, 58, 60, 61, 67, 69, 74]) 18
theorem okZ79 : Sound z79 := byPrime (p:=79) (l:=[4, 9, 11, 17, 18, 20, 21, 25, 38, 40, 53, 57, 58, 60, 61, 67, 69, 74]) 18 (by decide) (by decide) (by decide +kernel)
def z97 := repeatMask 97 (pattern [4, 20, 76, 92]) 18
theorem okZ97 : Sound z97 := byPrime (p:=97) (l:=[4, 20, 76, 92]) 18 (by decide) (by decide) (by decide +kernel)
def z103 := repeatMask 103 (pattern [15, 39, 63, 87]) 18
theorem okZ103 : Sound z103 := byPrime (p:=103) (l:=[15, 39, 63, 87]) 18 (by decide) (by decide) (by decide +kernel)
def z109 := repeatMask 109 (pattern [51, 57]) 17
theorem okZ109 : Sound z109 := byPrime (p:=109) (l:=[51, 57]) 17 (by decide) (by decide) (by decide +kernel)
def z127 := repeatMask 127 (pattern [1, 2, 6, 22, 53, 58, 60, 66, 68, 73, 104, 120, 124, 125]) 17
theorem okZ127 : Sound z127 := byPrime (p:=127) (l:=[1, 2, 6, 22, 53, 58, 60, 66, 68, 73, 104, 120, 124, 125]) 17 (by decide) (by decide) (by decide +kernel)
def z139 := repeatMask 139 (pattern [24, 25, 34, 44, 60, 66, 69, 72, 78, 94, 104, 113, 114]) 17
theorem okZ139 : Sound z139 := byPrime (p:=139) (l:=[24, 25, 34, 44, 60, 66, 69, 72, 78, 94, 104, 113, 114]) 17 (by decide) (by decide) (by decide +kernel)
def z151 := repeatMask 151 (pattern [39, 111]) 17
theorem okZ151 : Sound z151 := byPrime (p:=151) (l:=[39, 111]) 17 (by decide) (by decide) (by decide +kernel)
def z157 := repeatMask 157 (pattern [7, 17, 56, 68, 71, 85, 88, 100, 139, 149]) 17
theorem okZ157 : Sound z157 := byPrime (p:=157) (l:=[7, 17, 56, 68, 71, 85, 88, 100, 139, 149]) 17 (by decide) (by decide) (by decide +kernel)
def z163 := repeatMask 163 (pattern [2, 6, 12, 13, 17, 19, 22, 23, 42, 43, 63, 99, 119, 120, 139, 140, 143, 145, 149, 150, 156, 160]) 17
theorem okZ163 : Sound z163 := byPrime (p:=163) (l:=[2, 6, 12, 13, 17, 19, 22, 23, 42, 43, 63, 99, 119, 120, 139, 140, 143, 145, 149, 150, 156, 160]) 17 (by decide) (by decide) (by decide +kernel)
def z181 := repeatMask 181 (pattern [14, 27, 29, 32, 34, 38, 76, 79, 101, 104, 142, 146, 148, 151, 153, 166]) 17
theorem okZ181 : Sound z181 := byPrime (p:=181) (l:=[14, 27, 29, 32, 34, 38, 76, 79, 101, 104, 142, 146, 148, 151, 153, 166]) 17 (by decide) (by decide) (by decide +kernel)
def z193 := repeatMask 193 (pattern [92, 100]) 17
theorem okZ193 : Sound z193 := byPrime (p:=193) (l:=[92, 100]) 17 (by decide) (by decide) (by decide +kernel)
def z199 := repeatMask 199 (pattern [35, 40, 48, 72, 82, 96, 98, 100, 102, 116, 126, 150, 158, 163]) 17
theorem okZ199 : Sound z199 := byPrime (p:=199) (l:=[35, 40, 48, 72, 82, 96, 98, 100, 102, 116, 126, 150, 158, 163]) 17 (by decide) (by decide) (by decide +kernel)
def z211 := repeatMask 211 (pattern [65, 145]) 16
theorem okZ211 : Sound z211 := byPrime (p:=211) (l:=[65, 145]) 16 (by decide) (by decide) (by decide +kernel)
def z223 := repeatMask 223 (pattern [17, 27, 59, 83, 86, 87, 88, 99, 123, 134, 135, 136, 139, 163, 195, 205]) 16
theorem okZ223 : Sound z223 := byPrime (p:=223) (l:=[17, 27, 59, 83, 86, 87, 88, 99, 123, 134, 135, 136, 139, 163, 195, 205]) 16 (by decide) (by decide) (by decide +kernel)
def z229 := repeatMask 229 (pattern [28, 31, 50, 55, 103, 125, 173, 178, 197, 200]) 16
theorem okZ229 : Sound z229 := byPrime (p:=229) (l:=[28, 31, 50, 55, 103, 125, 173, 178, 197, 200]) 16 (by decide) (by decide) (by decide +kernel)
def z241 := repeatMask 241 (pattern [85, 115, 125, 155]) 16
theorem okZ241 : Sound z241 := byPrime (p:=241) (l:=[85, 115, 125, 155]) 16 (by decide) (by decide) (by decide +kernel)
def z271 := repeatMask 271 (pattern [9, 75, 195, 261]) 16
theorem okZ271 : Sound z271 := byPrime (p:=271) (l:=[9, 75, 195, 261]) 16 (by decide) (by decide) (by decide +kernel)
def z277 := repeatMask 277 (pattern [17, 24, 29, 39, 43, 46, 51, 53, 101, 104, 117, 159, 172, 175, 223, 225, 230, 233, 237, 247, 252, 259]) 16
theorem okZ277 : Sound z277 := byPrime (p:=277) (l:=[17, 24, 29, 39, 43, 46, 51, 53, 101, 104, 117, 159, 172, 175, 223, 225, 230, 233, 237, 247, 252, 259]) 16 (by decide) (by decide) (by decide +kernel)
def z283 := repeatMask 283 (pattern [7, 47, 56, 79, 85, 122, 160, 197, 203, 226, 235, 275]) 16
theorem okZ283 : Sound z283 := byPrime (p:=283) (l:=[7, 47, 56, 79, 85, 122, 160, 197, 203, 226, 235, 275]) 16 (by decide) (by decide) (by decide +kernel)
def z307 := repeatMask 307 (pattern [14, 64, 96, 127, 137, 169, 179, 210, 242, 292]) 16
theorem okZ307 : Sound z307 := byPrime (p:=307) (l:=[14, 64, 96, 127, 137, 169, 179, 210, 242, 292]) 16 (by decide) (by decide) (by decide +kernel)
def z313 := repeatMask 313 (pattern [1, 2, 6, 17, 42, 68, 71, 99, 115, 118, 122, 190, 194, 197, 213, 241, 244, 270, 295, 306, 310, 311]) 16
theorem okZ313 : Sound z313 := byPrime (p:=313) (l:=[1, 2, 6, 17, 42, 68, 71, 99, 115, 118, 122, 190, 194, 197, 213, 241, 244, 270, 295, 306, 310, 311]) 16 (by decide) (by decide) (by decide +kernel)
def z331 := repeatMask 331 (pattern [10, 320]) 16
theorem okZ331 : Sound z331 := byPrime (p:=331) (l:=[10, 320]) 16 (by decide) (by decide) (by decide +kernel)
def z337 := repeatMask 337 (pattern [69, 267]) 16
theorem okZ337 : Sound z337 := byPrime (p:=337) (l:=[69, 267]) 16 (by decide) (by decide) (by decide +kernel)
def z349 := repeatMask 349 (pattern [33, 74, 75, 273, 274, 315]) 16
theorem okZ349 : Sound z349 := byPrime (p:=349) (l:=[33, 74, 75, 273, 274, 315]) 16 (by decide) (by decide) (by decide +kernel)
def z367 := repeatMask 367 (pattern [16, 94, 272, 350]) 16
theorem okZ367 : Sound z367 := byPrime (p:=367) (l:=[16, 94, 272, 350]) 16 (by decide) (by decide) (by decide +kernel)
def z373 := repeatMask 373 (pattern [16, 29, 37, 85, 100, 128, 149, 223, 244, 272, 287, 335, 343, 356]) 16
theorem okZ373 : Sound z373 := byPrime (p:=373) (l:=[16, 29, 37, 85, 100, 128, 149, 223, 244, 272, 287, 335, 343, 356]) 16 (by decide) (by decide) (by decide +kernel)
def z379 := repeatMask 379 (pattern [143, 235]) 16
theorem okZ379 : Sound z379 := byPrime (p:=379) (l:=[143, 235]) 16 (by decide) (by decide) (by decide +kernel)
def z397 := repeatMask 397 (pattern [11, 80, 119, 128, 161, 185, 211, 235, 268, 277, 316, 385]) 16
theorem okZ397 : Sound z397 := byPrime (p:=397) (l:=[11, 80, 119, 128, 161, 185, 211, 235, 268, 277, 316, 385]) 16 (by decide) (by decide) (by decide +kernel)
def z409 := repeatMask 409 (pattern [65, 74, 118, 125, 175, 200, 208, 233, 283, 290, 334, 343]) 16
theorem okZ409 : Sound z409 := byPrime (p:=409) (l:=[65, 74, 118, 125, 175, 200, 208, 233, 283, 290, 334, 343]) 16 (by decide) (by decide) (by decide +kernel)
def z421 := repeatMask 421 (pattern [55, 133, 178, 242, 287, 365]) 15
theorem okZ421 : Sound z421 := byPrime (p:=421) (l:=[55, 133, 178, 242, 287, 365]) 15 (by decide) (by decide) (by decide +kernel)
def z433 := repeatMask 433 (pattern [14, 80, 210, 222, 352, 418]) 15
theorem okZ433 : Sound z433 := byPrime (p:=433) (l:=[14, 80, 210, 222, 352, 418]) 15 (by decide) (by decide) (by decide +kernel)
def z439 := repeatMask 439 (pattern [77, 139, 144, 191, 203, 235, 247, 294, 299, 361]) 15
theorem okZ439 : Sound z439 := byPrime (p:=439) (l:=[77, 139, 144, 191, 203, 235, 247, 294, 299, 361]) 15 (by decide) (by decide) (by decide +kernel)
def z457 := repeatMask 457 (pattern [44, 412]) 15
theorem okZ457 : Sound z457 := byPrime (p:=457) (l:=[44, 412]) 15 (by decide) (by decide) (by decide +kernel)
def z463 := repeatMask 463 (pattern [16, 79, 122, 131, 161, 176, 190, 225, 237, 272, 286, 301, 331, 340, 383, 446]) 15
theorem okZ463 : Sound z463 := byPrime (p:=463) (l:=[16, 79, 122, 131, 161, 176, 190, 225, 237, 272, 286, 301, 331, 340, 383, 446]) 15 (by decide) (by decide) (by decide +kernel)
def z487 := repeatMask 487 (pattern [77, 409]) 15
theorem okZ487 : Sound z487 := byPrime (p:=487) (l:=[77, 409]) 15 (by decide) (by decide) (by decide +kernel)
def z499 := repeatMask 499 (pattern [46, 452]) 15
theorem okZ499 : Sound z499 := byPrime (p:=499) (l:=[46, 452]) 15 (by decide) (by decide) (by decide +kernel)
def z523 := repeatMask 523 (pattern [13, 89, 165, 182, 194, 196, 214, 249, 273, 308, 326, 328, 340, 357, 433, 509]) 15
theorem okZ523 : Sound z523 := byPrime (p:=523) (l:=[13, 89, 165, 182, 194, 196, 214, 249, 273, 308, 326, 328, 340, 357, 433, 509]) 15 (by decide) (by decide) (by decide +kernel)
def z541 := repeatMask 541 (pattern [19, 54, 131, 160, 163, 189, 204, 207, 222, 223, 265, 275, 317, 318, 333, 336, 351, 377, 380, 409, 486, 521]) 15
theorem okZ541 : Sound z541 := byPrime (p:=541) (l:=[19, 54, 131, 160, 163, 189, 204, 207, 222, 223, 265, 275, 317, 318, 333, 336, 351, 377, 380, 409, 486, 521]) 15 (by decide) (by decide) (by decide +kernel)
def z547 := repeatMask 547 (pattern [13, 20, 34, 96, 126, 136, 139, 178, 184, 192, 231, 232, 273, 314, 315, 354, 362, 368, 407, 410, 420, 450, 512, 526, 533]) 15
theorem okZ547 : Sound z547 := byPrime (p:=547) (l:=[13, 20, 34, 96, 126, 136, 139, 178, 184, 192, 231, 232, 273, 314, 315, 354, 362, 368, 407, 410, 420, 450, 512, 526, 533]) 15 (by decide) (by decide) (by decide +kernel)
def z571 := repeatMask 571 (pattern [36, 96, 143, 176, 195, 252, 318, 375, 394, 427, 474, 534]) 15
theorem okZ571 : Sound z571 := byPrime (p:=571) (l:=[36, 96, 143, 176, 195, 252, 318, 375, 394, 427, 474, 534]) 15 (by decide) (by decide) (by decide +kernel)
def z577 := repeatMask 577 (pattern [94, 116, 126, 153, 172, 247, 263, 275, 285, 291, 301, 313, 329, 404, 423, 450, 460, 482]) 15
theorem okZ577 : Sound z577 := byPrime (p:=577) (l:=[94, 116, 126, 153, 172, 247, 263, 275, 285, 291, 301, 313, 329, 404, 423, 450, 460, 482]) 15 (by decide) (by decide) (by decide +kernel)
def z601 := repeatMask 601 (pattern [121, 208, 262, 338, 392, 479]) 15
theorem okZ601 : Sound z601 := byPrime (p:=601) (l:=[121, 208, 262, 338, 392, 479]) 15 (by decide) (by decide) (by decide +kernel)
def z607 := repeatMask 607 (pattern [16, 59, 101, 272, 334, 505, 547, 590]) 15
theorem okZ607 : Sound z607 := byPrime (p:=607) (l:=[16, 59, 101, 272, 334, 505, 547, 590]) 15 (by decide) (by decide) (by decide +kernel)
def z613 := repeatMask 613 (pattern [8, 13, 72, 77, 97, 123, 147, 178, 182, 190, 260, 301, 311, 352, 422, 430, 434, 465, 489, 515, 535, 540, 599, 604]) 15
theorem okZ613 : Sound z613 := byPrime (p:=613) (l:=[8, 13, 72, 77, 97, 123, 147, 178, 182, 190, 260, 301, 311, 352, 422, 430, 434, 465, 489, 515, 535, 540, 599, 604]) 15 (by decide) (by decide) (by decide +kernel)
def z619 := repeatMask 619 (pattern [80, 290, 328, 538]) 15
theorem okZ619 : Sound z619 := byPrime (p:=619) (l:=[80, 290, 328, 538]) 15 (by decide) (by decide) (by decide +kernel)
def z631 := repeatMask 631 (pattern [14, 65, 103, 105, 126, 143, 150, 163, 223, 227, 230, 269, 361, 400, 403, 407, 467, 480, 487, 504, 525, 527, 565, 616]) 15
theorem okZ631 : Sound z631 := byPrime (p:=631) (l:=[14, 65, 103, 105, 126, 143, 150, 163, 223, 227, 230, 269, 361, 400, 403, 407, 467, 480, 487, 504, 525, 527, 565, 616]) 15 (by decide) (by decide) (by decide +kernel)
def z643 := repeatMask 643 (pattern [33, 117, 163, 273, 303, 339, 369, 479, 525, 609]) 15
theorem okZ643 : Sound z643 := byPrime (p:=643) (l:=[33, 117, 163, 273, 303, 339, 369, 479, 525, 609]) 15 (by decide) (by decide) (by decide +kernel)
def z661 := repeatMask 661 (pattern [121, 152, 508, 539]) 15
theorem okZ661 : Sound z661 := byPrime (p:=661) (l:=[121, 152, 508, 539]) 15 (by decide) (by decide) (by decide +kernel)
def z673 := repeatMask 673 (pattern [309, 363]) 15
theorem okZ673 : Sound z673 := byPrime (p:=673) (l:=[309, 363]) 15 (by decide) (by decide) (by decide +kernel)
def z691 := repeatMask 691 (pattern [16, 84, 121, 187, 251, 272, 319, 371, 418, 439, 503, 569, 606, 674]) 15
theorem okZ691 : Sound z691 := byPrime (p:=691) (l:=[16, 84, 121, 187, 251, 272, 319, 371, 418, 439, 503, 569, 606, 674]) 15 (by decide) (by decide) (by decide +kernel)
def z709 := repeatMask 709 (pattern [160, 548]) 15
theorem okZ709 : Sound z709 := byPrime (p:=709) (l:=[160, 548]) 15 (by decide) (by decide) (by decide +kernel)
def z727 := repeatMask 727 (pattern [10, 45, 53, 110, 147, 148, 158, 191, 322, 404, 535, 568, 578, 579, 616, 673, 681, 716]) 15
theorem okZ727 : Sound z727 := byPrime (p:=727) (l:=[10, 45, 53, 110, 147, 148, 158, 191, 322, 404, 535, 568, 578, 579, 616, 673, 681, 716]) 15 (by decide) (by decide) (by decide +kernel)
def z733 := repeatMask 733 (pattern [102, 121, 611, 630]) 15
theorem okZ733 : Sound z733 := byPrime (p:=733) (l:=[102, 121, 611, 630]) 15 (by decide) (by decide) (by decide +kernel)
def z739 := repeatMask 739 (pattern [139, 341, 351, 387, 397, 599]) 15
theorem okZ739 : Sound z739 := byPrime (p:=739) (l:=[139, 341, 351, 387, 397, 599]) 15 (by decide) (by decide) (by decide +kernel)
def z751 := repeatMask 751 (pattern [274, 476]) 15
theorem okZ751 : Sound z751 := byPrime (p:=751) (l:=[274, 476]) 15 (by decide) (by decide) (by decide +kernel)
def z757 := repeatMask 757 (pattern [261, 495]) 15
theorem okZ757 : Sound z757 := byPrime (p:=757) (l:=[261, 495]) 15 (by decide) (by decide) (by decide +kernel)
def z769 := repeatMask 769 (pattern [54, 105, 136, 176, 364, 376, 392, 404, 592, 632, 663, 714]) 15
theorem okZ769 : Sound z769 := byPrime (p:=769) (l:=[54, 105, 136, 176, 364, 376, 392, 404, 592, 632, 663, 714]) 15 (by decide) (by decide) (by decide +kernel)
def z787 := repeatMask 787 (pattern [126, 211, 575, 660]) 15
theorem okZ787 : Sound z787 := byPrime (p:=787) (l:=[126, 211, 575, 660]) 15 (by decide) (by decide) (by decide +kernel)
def z811 := repeatMask 811 (pattern [43, 103, 153, 169, 266, 304, 345, 398, 412, 465, 506, 544, 641, 657, 707, 767]) 15
theorem okZ811 : Sound z811 := byPrime (p:=811) (l:=[43, 103, 153, 169, 266, 304, 345, 398, 412, 465, 506, 544, 641, 657, 707, 767]) 15 (by decide) (by decide) (by decide +kernel)
def z823 := repeatMask 823 (pattern [61, 332, 337, 399, 423, 485, 490, 761]) 15
theorem okZ823 : Sound z823 := byPrime (p:=823) (l:=[61, 332, 337, 399, 423, 485, 490, 761]) 15 (by decide) (by decide) (by decide +kernel)
def z829 := repeatMask 829 (pattern [43, 123, 148, 197, 234, 330, 498, 594, 631, 680, 705, 785]) 15
theorem okZ829 : Sound z829 := byPrime (p:=829) (l:=[43, 123, 148, 197, 234, 330, 498, 594, 631, 680, 705, 785]) 15 (by decide) (by decide) (by decide +kernel)
def z853 := repeatMask 853 (pattern [73, 224, 628, 779]) 14
theorem okZ853 : Sound z853 := byPrime (p:=853) (l:=[73, 224, 628, 779]) 14 (by decide) (by decide) (by decide +kernel)
def z859 := repeatMask 859 (pattern [199, 277, 303, 317, 541, 555, 581, 659]) 14
theorem okZ859 : Sound z859 := byPrime (p:=859) (l:=[199, 277, 303, 317, 541, 555, 581, 659]) 14 (by decide) (by decide) (by decide +kernel)
def z877 := repeatMask 877 (pattern [48, 157, 232, 237, 250, 278, 317, 386, 393, 483, 490, 559, 598, 626, 639, 644, 719, 828]) 14
theorem okZ877 : Sound z877 := byPrime (p:=877) (l:=[48, 157, 232, 237, 250, 278, 317, 386, 393, 483, 490, 559, 598, 626, 639, 644, 719, 828]) 14 (by decide) (by decide) (by decide +kernel)
def z883 := repeatMask 883 (pattern [112, 770]) 14
theorem okZ883 : Sound z883 := byPrime (p:=883) (l:=[112, 770]) 14 (by decide) (by decide) (by decide +kernel)
def z907 := repeatMask 907 (pattern [430, 476]) 14
theorem okZ907 : Sound z907 := byPrime (p:=907) (l:=[430, 476]) 14 (by decide) (by decide) (by decide +kernel)
def z919 := repeatMask 919 (pattern [17, 901]) 14
theorem okZ919 : Sound z919 := byPrime (p:=919) (l:=[17, 901]) 14 (by decide) (by decide) (by decide +kernel)
def z937 := repeatMask 937 (pattern [97, 107, 136, 180, 214, 722, 756, 800, 829, 839]) 14
theorem okZ937 : Sound z937 := byPrime (p:=937) (l:=[97, 107, 136, 180, 214, 722, 756, 800, 829, 839]) 14 (by decide) (by decide) (by decide +kernel)
def z967 := repeatMask 967 (pattern [47, 107, 411, 441, 466, 500, 525, 555, 859, 919]) 14
theorem okZ967 : Sound z967 := byPrime (p:=967) (l:=[47, 107, 411, 441, 466, 500, 525, 555, 859, 919]) 14 (by decide) (by decide) (by decide +kernel)
def z991 := repeatMask 991 (pattern [292, 698]) 14
theorem okZ991 : Sound z991 := byPrime (p:=991) (l:=[292, 698]) 14 (by decide) (by decide) (by decide +kernel)
def z997 := repeatMask 997 (pattern [25, 43, 101, 237, 277, 343, 346, 422, 574, 650, 653, 719, 759, 895, 953, 971]) 14
theorem okZ997 : Sound z997 := byPrime (p:=997) (l:=[25, 43, 101, 237, 277, 343, 346, 422, 574, 650, 653, 719, 759, 895, 953, 971]) 14 (by decide) (by decide) (by decide +kernel)
def z1009 := repeatMask 1009 (pattern [1, 2, 6, 8, 42, 72, 114, 211, 230, 346, 662, 778, 797, 894, 936, 966, 1000, 1002, 1006, 1007]) 14
theorem okZ1009 : Sound z1009 := byPrime (p:=1009) (l:=[1, 2, 6, 8, 42, 72, 114, 211, 230, 346, 662, 778, 797, 894, 936, 966, 1000, 1002, 1006, 1007]) 14 (by decide) (by decide) (by decide +kernel)
def z1021 := repeatMask 1021 (pattern [37, 217, 311, 385, 455, 565, 635, 709, 803, 983]) 14
theorem okZ1021 : Sound z1021 := byPrime (p:=1021) (l:=[37, 217, 311, 385, 455, 565, 635, 709, 803, 983]) 14 (by decide) (by decide) (by decide +kernel)
def z1033 := repeatMask 1033 (pattern [8, 14, 72, 91, 108, 157, 210, 216, 224, 253, 267, 279, 363, 371, 387, 398, 409, 478, 554, 623, 634, 645, 661, 669, 753, 765, 779, 808, 816, 822, 875, 924, 941, 960, 1018, 1024]) 14
theorem okZ1033 : Sound z1033 := byPrime (p:=1033) (l:=[8, 14, 72, 91, 108, 157, 210, 216, 224, 253, 267, 279, 363, 371, 387, 398, 409, 478, 554, 623, 634, 645, 661, 669, 753, 765, 779, 808, 816, 822, 875, 924, 941, 960, 1018, 1024]) 14 (by decide) (by decide) (by decide +kernel)
def z1039 := repeatMask 1039 (pattern [90, 117, 121, 216, 299, 310, 403, 635, 728, 739, 822, 917, 921, 948]) 14
theorem okZ1039 : Sound z1039 := byPrime (p:=1039) (l:=[90, 117, 121, 216, 299, 310, 403, 635, 728, 739, 822, 917, 921, 948]) 14 (by decide) (by decide) (by decide +kernel)
def z1051 := repeatMask 1051 (pattern [40, 104, 183, 286, 370, 410, 461, 485, 565, 589, 640, 680, 764, 867, 946, 1010]) 14
theorem okZ1051 : Sound z1051 := byPrime (p:=1051) (l:=[40, 104, 183, 286, 370, 410, 461, 485, 565, 589, 640, 680, 764, 867, 946, 1010]) 14 (by decide) (by decide) (by decide +kernel)
def z1063 := repeatMask 1063 (pattern [114, 352, 490, 572, 710, 948]) 14
theorem okZ1063 : Sound z1063 := byPrime (p:=1063) (l:=[114, 352, 490, 572, 710, 948]) 14 (by decide) (by decide) (by decide +kernel)
def z1069 := repeatMask 1069 (pattern [305, 327, 741, 763]) 14
theorem okZ1069 : Sound z1069 := byPrime (p:=1069) (l:=[305, 327, 741, 763]) 14 (by decide) (by decide) (by decide +kernel)
def z1087 := repeatMask 1087 (pattern [37, 49, 88, 97, 118, 152, 223, 276, 319, 321, 429, 657, 765, 767, 810, 863, 934, 968, 989, 998, 1037, 1049]) 14
theorem okZ1087 : Sound z1087 := byPrime (p:=1087) (l:=[37, 49, 88, 97, 118, 152, 223, 276, 319, 321, 429, 657, 765, 767, 810, 863, 934, 968, 989, 998, 1037, 1049]) 14 (by decide) (by decide) (by decide +kernel)
def z1093 := repeatMask 1093 (pattern [40, 50, 66, 140, 249, 274, 545, 547, 818, 843, 952, 1026, 1042, 1052]) 14
theorem okZ1093 : Sound z1093 := byPrime (p:=1093) (l:=[40, 50, 66, 140, 249, 274, 545, 547, 818, 843, 952, 1026, 1042, 1052]) 14 (by decide) (by decide) (by decide +kernel)
def z1117 := repeatMask 1117 (pattern [412, 704]) 14
theorem okZ1117 : Sound z1117 := byPrime (p:=1117) (l:=[412, 704]) 14 (by decide) (by decide) (by decide +kernel)
def z1123 := repeatMask 1123 (pattern [197, 298, 385, 429, 693, 737, 824, 925]) 14
theorem okZ1123 : Sound z1123 := byPrime (p:=1123) (l:=[197, 298, 385, 429, 693, 737, 824, 925]) 14 (by decide) (by decide) (by decide +kernel)
def z1129 := repeatMask 1129 (pattern [54, 169, 199, 222, 285, 321, 373, 393, 416, 472, 493, 505, 623, 635, 656, 712, 735, 755, 807, 843, 906, 929, 959, 1074]) 14
theorem okZ1129 : Sound z1129 := byPrime (p:=1129) (l:=[54, 169, 199, 222, 285, 321, 373, 393, 416, 472, 493, 505, 623, 635, 656, 712, 735, 755, 807, 843, 906, 929, 959, 1074]) 14 (by decide) (by decide) (by decide +kernel)
def z1153 := repeatMask 1153 (pattern [66, 167, 189, 212, 376, 458, 694, 776, 940, 963, 985, 1086]) 14
theorem okZ1153 : Sound z1153 := byPrime (p:=1153) (l:=[66, 167, 189, 212, 376, 458, 694, 776, 940, 963, 985, 1086]) 14 (by decide) (by decide) (by decide +kernel)
def z1171 := repeatMask 1171 (pattern [530, 640]) 14
theorem okZ1171 : Sound z1171 := byPrime (p:=1171) (l:=[530, 640]) 14 (by decide) (by decide) (by decide +kernel)
def z1201 := repeatMask 1201 (pattern [590, 610]) 14
theorem okZ1201 : Sound z1201 := byPrime (p:=1201) (l:=[590, 610]) 14 (by decide) (by decide) (by decide +kernel)
def z1213 := repeatMask 1213 (pattern [8, 41, 72, 170, 198, 301, 509, 586, 626, 703, 911, 1014, 1042, 1140, 1171, 1204]) 14
theorem okZ1213 : Sound z1213 := byPrime (p:=1213) (l:=[8, 41, 72, 170, 198, 301, 509, 586, 626, 703, 911, 1014, 1042, 1140, 1171, 1204]) 14 (by decide) (by decide) (by decide +kernel)
def z1231 := repeatMask 1231 (pattern [351, 452, 778, 879]) 14
theorem okZ1231 : Sound z1231 := byPrime (p:=1231) (l:=[351, 452, 778, 879]) 14 (by decide) (by decide) (by decide +kernel)
def z1237 := repeatMask 1237 (pattern [113, 366, 396, 510, 512, 724, 726, 840, 870, 1123]) 14
theorem okZ1237 : Sound z1237 := byPrime (p:=1237) (l:=[113, 366, 396, 510, 512, 724, 726, 840, 870, 1123]) 14 (by decide) (by decide) (by decide +kernel)
def z1249 := repeatMask 1249 (pattern [13, 138, 182, 416, 447, 801, 832, 1066, 1110, 1235]) 14
theorem okZ1249 : Sound z1249 := byPrime (p:=1249) (l:=[13, 138, 182, 416, 447, 801, 832, 1066, 1110, 1235]) 14 (by decide) (by decide) (by decide +kernel)
def z1279 := repeatMask 1279 (pattern [84, 176, 278, 456, 533, 594, 684, 745, 822, 1000, 1102, 1194]) 14
theorem okZ1279 : Sound z1279 := byPrime (p:=1279) (l:=[84, 176, 278, 456, 533, 594, 684, 745, 822, 1000, 1102, 1194]) 14 (by decide) (by decide) (by decide +kernel)
def z1291 := repeatMask 1291 (pattern [37, 115, 1175, 1253]) 14
theorem okZ1291 : Sound z1291 := byPrime (p:=1291) (l:=[37, 115, 1175, 1253]) 14 (by decide) (by decide) (by decide +kernel)
def z1297 := repeatMask 1297 (pattern [130, 169, 196, 218, 235, 246, 247, 297, 310, 322, 452, 844, 974, 986, 999, 1049, 1050, 1061, 1078, 1100, 1127, 1166]) 14
theorem okZ1297 : Sound z1297 := byPrime (p:=1297) (l:=[130, 169, 196, 218, 235, 246, 247, 297, 310, 322, 452, 844, 974, 986, 999, 1049, 1050, 1061, 1078, 1100, 1127, 1166]) 14 (by decide) (by decide) (by decide +kernel)
def z1303 := repeatMask 1303 (pattern [402, 900]) 14
theorem okZ1303 : Sound z1303 := byPrime (p:=1303) (l:=[402, 900]) 14 (by decide) (by decide) (by decide +kernel)
def z1321 := repeatMask 1321 (pattern [424, 539, 544, 576, 744, 776, 781, 896]) 14
theorem okZ1321 : Sound z1321 := byPrime (p:=1321) (l:=[424, 539, 544, 576, 744, 776, 781, 896]) 14 (by decide) (by decide) (by decide +kernel)
def z1327 := repeatMask 1327 (pattern [326, 1000]) 14
theorem okZ1327 : Sound z1327 := byPrime (p:=1327) (l:=[326, 1000]) 14 (by decide) (by decide) (by decide +kernel)
def z1381 := repeatMask 1381 (pattern [578, 802]) 14
theorem okZ1381 : Sound z1381 := byPrime (p:=1381) (l:=[578, 802]) 14 (by decide) (by decide) (by decide +kernel)
def z1399 := repeatMask 1399 (pattern [371, 488, 596, 802, 910, 1027]) 14
theorem okZ1399 : Sound z1399 := byPrime (p:=1399) (l:=[371, 488, 596, 802, 910, 1027]) 14 (by decide) (by decide) (by decide +kernel)
def z1423 := repeatMask 1423 (pattern [214, 1208]) 14
theorem okZ1423 : Sound z1423 := byPrime (p:=1423) (l:=[214, 1208]) 14 (by decide) (by decide) (by decide +kernel)
def z1429 := repeatMask 1429 (pattern [221, 1207]) 14
theorem okZ1429 : Sound z1429 := byPrime (p:=1429) (l:=[221, 1207]) 14 (by decide) (by decide) (by decide +kernel)
def z1447 := repeatMask 1447 (pattern [86, 129, 201, 247, 526, 593, 621, 825, 853, 920, 1199, 1245, 1317, 1360]) 14
theorem okZ1447 : Sound z1447 := byPrime (p:=1447) (l:=[86, 129, 201, 247, 526, 593, 621, 825, 853, 920, 1199, 1245, 1317, 1360]) 14 (by decide) (by decide) (by decide +kernel)
def z1453 := repeatMask 1453 (pattern [715, 737]) 14
theorem okZ1453 : Sound z1453 := byPrime (p:=1453) (l:=[715, 737]) 14 (by decide) (by decide) (by decide +kernel)
def z1459 := repeatMask 1459 (pattern [30, 41, 82, 263, 488, 528, 599, 643, 815, 859, 930, 970, 1195, 1376, 1417, 1428]) 14
theorem okZ1459 : Sound z1459 := byPrime (p:=1459) (l:=[30, 41, 82, 263, 488, 528, 599, 643, 815, 859, 930, 970, 1195, 1376, 1417, 1428]) 14 (by decide) (by decide) (by decide +kernel)
def z1471 := repeatMask 1471 (pattern [406, 1064]) 14
theorem okZ1471 : Sound z1471 := byPrime (p:=1471) (l:=[406, 1064]) 14 (by decide) (by decide) (by decide +kernel)
def z1483 := repeatMask 1483 (pattern [134, 254, 294, 481, 556, 716, 766, 926, 1001, 1188, 1228, 1348]) 14
theorem okZ1483 : Sound z1483 := byPrime (p:=1483) (l:=[134, 254, 294, 481, 556, 716, 766, 926, 1001, 1188, 1228, 1348]) 14 (by decide) (by decide) (by decide +kernel)
def z1489 := repeatMask 1489 (pattern [141, 657, 665, 823, 831, 1347]) 14
theorem okZ1489 : Sound z1489 := byPrime (p:=1489) (l:=[141, 657, 665, 823, 831, 1347]) 14 (by decide) (by decide) (by decide +kernel)
def z1531 := repeatMask 1531 (pattern [215, 412, 1118, 1315]) 14
theorem okZ1531 : Sound z1531 := byPrime (p:=1531) (l:=[215, 412, 1118, 1315]) 14 (by decide) (by decide) (by decide +kernel)
def z1543 := repeatMask 1543 (pattern [123, 177, 180, 190, 438, 592, 646, 741, 747, 795, 801, 896, 950, 1104, 1352, 1362, 1365, 1419]) 14
theorem okZ1543 : Sound z1543 := byPrime (p:=1543) (l:=[123, 177, 180, 190, 438, 592, 646, 741, 747, 795, 801, 896, 950, 1104, 1352, 1362, 1365, 1419]) 14 (by decide) (by decide) (by decide +kernel)
def z1549 := repeatMask 1549 (pattern [424, 1124]) 14
theorem okZ1549 : Sound z1549 := byPrime (p:=1549) (l:=[424, 1124]) 14 (by decide) (by decide) (by decide +kernel)
def z1567 := repeatMask 1567 (pattern [82, 87, 178, 445, 506, 538, 1028, 1060, 1121, 1388, 1479, 1484]) 14
theorem okZ1567 : Sound z1567 := byPrime (p:=1567) (l:=[82, 87, 178, 445, 506, 538, 1028, 1060, 1121, 1388, 1479, 1484]) 14 (by decide) (by decide) (by decide +kernel)
def z1579 := repeatMask 1579 (pattern [192, 208, 213, 259, 556, 655, 739, 839, 923, 1022, 1319, 1365, 1370, 1386]) 14
theorem okZ1579 : Sound z1579 := byPrime (p:=1579) (l:=[192, 208, 213, 259, 556, 655, 739, 839, 923, 1022, 1319, 1365, 1370, 1386]) 14 (by decide) (by decide) (by decide +kernel)
def z1597 := repeatMask 1597 (pattern [606, 990]) 14
theorem okZ1597 : Sound z1597 := byPrime (p:=1597) (l:=[606, 990]) 14 (by decide) (by decide) (by decide +kernel)
def z1609 := repeatMask 1609 (pattern [15, 83, 240, 243, 325, 1283, 1365, 1368, 1525, 1593]) 14
theorem okZ1609 : Sound z1609 := byPrime (p:=1609) (l:=[15, 83, 240, 243, 325, 1283, 1365, 1368, 1525, 1593]) 14 (by decide) (by decide) (by decide +kernel)
def z1621 := repeatMask 1621 (pattern [61, 364, 392, 493, 1127, 1228, 1256, 1559]) 14
theorem okZ1621 : Sound z1621 := byPrime (p:=1621) (l:=[61, 364, 392, 493, 1127, 1228, 1256, 1559]) 14 (by decide) (by decide) (by decide +kernel)
def z1627 := repeatMask 1627 (pattern [83, 282, 371, 464, 630, 996, 1162, 1255, 1344, 1543]) 14
theorem okZ1627 : Sound z1627 := byPrime (p:=1627) (l:=[83, 282, 371, 464, 630, 996, 1162, 1255, 1344, 1543]) 14 (by decide) (by decide) (by decide +kernel)
def z1657 := repeatMask 1657 (pattern [23, 177, 1479, 1633]) 14
theorem okZ1657 : Sound z1657 := byPrime (p:=1657) (l:=[23, 177, 1479, 1633]) 14 (by decide) (by decide) (by decide +kernel)
def z1663 := repeatMask 1663 (pattern [289, 379, 660, 777, 825, 837, 885, 1002, 1283, 1373]) 14
theorem okZ1663 : Sound z1663 := byPrime (p:=1663) (l:=[289, 379, 660, 777, 825, 837, 885, 1002, 1283, 1373]) 14 (by decide) (by decide) (by decide +kernel)
def z1669 := repeatMask 1669 (pattern [157, 228, 259, 473, 580, 1088, 1195, 1409, 1440, 1511]) 14
theorem okZ1669 : Sound z1669 := byPrime (p:=1669) (l:=[157, 228, 259, 473, 580, 1088, 1195, 1409, 1440, 1511]) 14 (by decide) (by decide) (by decide +kernel)
def z1693 := repeatMask 1693 (pattern [101, 144, 1548, 1591]) 13
theorem okZ1693 : Sound z1693 := byPrime (p:=1693) (l:=[101, 144, 1548, 1591]) 13 (by decide) (by decide) (by decide +kernel)
def z1699 := repeatMask 1699 (pattern [11, 38, 119, 132, 216, 225, 512, 597, 688, 699, 999, 1010, 1101, 1186, 1473, 1482, 1566, 1579, 1660, 1687]) 13
theorem okZ1699 : Sound z1699 := byPrime (p:=1699) (l:=[11, 38, 119, 132, 216, 225, 512, 597, 688, 699, 999, 1010, 1101, 1186, 1473, 1482, 1566, 1579, 1660, 1687]) 13 (by decide) (by decide) (by decide +kernel)
def z1723 := repeatMask 1723 (pattern [43, 169, 260, 394, 560, 663, 679, 855, 867, 1043, 1059, 1162, 1328, 1462, 1553, 1679]) 13
theorem okZ1723 : Sound z1723 := byPrime (p:=1723) (l:=[43, 169, 260, 394, 560, 663, 679, 855, 867, 1043, 1059, 1162, 1328, 1462, 1553, 1679]) 13 (by decide) (by decide) (by decide +kernel)
def z1741 := repeatMask 1741 (pattern [133, 166, 412, 461, 534, 585, 1155, 1206, 1279, 1328, 1574, 1607]) 13
theorem okZ1741 : Sound z1741 := byPrime (p:=1741) (l:=[133, 166, 412, 461, 534, 585, 1155, 1206, 1279, 1328, 1574, 1607]) 13 (by decide) (by decide) (by decide +kernel)
def z1747 := repeatMask 1747 (pattern [458, 1288]) 13
theorem okZ1747 : Sound z1747 := byPrime (p:=1747) (l:=[458, 1288]) 13 (by decide) (by decide) (by decide +kernel)
def z1753 := repeatMask 1753 (pattern [69, 168, 207, 344, 428, 452, 523, 768, 984, 1229, 1300, 1324, 1408, 1545, 1584, 1683]) 13
theorem okZ1753 : Sound z1753 := byPrime (p:=1753) (l:=[69, 168, 207, 344, 428, 452, 523, 768, 984, 1229, 1300, 1324, 1408, 1545, 1584, 1683]) 13 (by decide) (by decide) (by decide +kernel)
def z1759 := repeatMask 1759 (pattern [169, 1589]) 13
theorem okZ1759 : Sound z1759 := byPrime (p:=1759) (l:=[169, 1589]) 13 (by decide) (by decide) (by decide +kernel)
def z1777 := repeatMask 1777 (pattern [332, 382, 1394, 1444]) 13
theorem okZ1777 : Sound z1777 := byPrime (p:=1777) (l:=[332, 382, 1394, 1444]) 13 (by decide) (by decide) (by decide +kernel)
def z1783 := repeatMask 1783 (pattern [64, 212, 286, 581, 627, 1155, 1201, 1496, 1570, 1718]) 13
theorem okZ1783 : Sound z1783 := byPrime (p:=1783) (l:=[64, 212, 286, 581, 627, 1155, 1201, 1496, 1570, 1718]) 13 (by decide) (by decide) (by decide +kernel)
def z1789 := repeatMask 1789 (pattern [545, 1243]) 13
theorem okZ1789 : Sound z1789 := byPrime (p:=1789) (l:=[545, 1243]) 13 (by decide) (by decide) (by decide +kernel)
def z1801 := repeatMask 1801 (pattern [24, 1776]) 13
theorem okZ1801 : Sound z1801 := byPrime (p:=1801) (l:=[24, 1776]) 13 (by decide) (by decide) (by decide +kernel)
def z1831 := repeatMask 1831 (pattern [28, 285, 323, 503, 812, 834, 884, 946, 996, 1018, 1327, 1507, 1545, 1802]) 13
theorem okZ1831 : Sound z1831 := byPrime (p:=1831) (l:=[28, 285, 323, 503, 812, 834, 884, 946, 996, 1018, 1327, 1507, 1545, 1802]) 13 (by decide) (by decide) (by decide +kernel)
def z1861 := repeatMask 1861 (pattern [151, 276, 333, 437, 538, 1322, 1423, 1527, 1584, 1709]) 13
theorem okZ1861 : Sound z1861 := byPrime (p:=1861) (l:=[151, 276, 333, 437, 538, 1322, 1423, 1527, 1584, 1709]) 13 (by decide) (by decide) (by decide +kernel)
def z1867 := repeatMask 1867 (pattern [51, 58, 167, 311, 695, 701, 712, 785, 900, 966, 1081, 1154, 1165, 1171, 1555, 1699, 1808, 1815]) 13
theorem okZ1867 : Sound z1867 := byPrime (p:=1867) (l:=[51, 58, 167, 311, 695, 701, 712, 785, 900, 966, 1081, 1154, 1165, 1171, 1555, 1699, 1808, 1815]) 13 (by decide) (by decide) (by decide +kernel)
def z1873 := repeatMask 1873 (pattern [662, 1210]) 13
theorem okZ1873 : Sound z1873 := byPrime (p:=1873) (l:=[662, 1210]) 13 (by decide) (by decide) (by decide +kernel)
def z1879 := repeatMask 1879 (pattern [395, 418, 463, 625, 1253, 1415, 1460, 1483]) 13
theorem okZ1879 : Sound z1879 := byPrime (p:=1879) (l:=[395, 418, 463, 625, 1253, 1415, 1460, 1483]) 13 (by decide) (by decide) (by decide +kernel)
def z1933 := repeatMask 1933 (pattern [69, 102, 113, 221, 288, 331, 487, 648, 733, 737, 754, 841, 964, 968, 1091, 1178, 1195, 1199, 1284, 1445, 1601, 1644, 1711, 1819, 1830, 1863]) 13
theorem okZ1933 : Sound z1933 := byPrime (p:=1933) (l:=[69, 102, 113, 221, 288, 331, 487, 648, 733, 737, 754, 841, 964, 968, 1091, 1178, 1195, 1199, 1284, 1445, 1601, 1644, 1711, 1819, 1830, 1863]) 13 (by decide) (by decide) (by decide +kernel)
def z1951 := repeatMask 1951 (pattern [25, 210, 330, 344, 562, 1388, 1606, 1620, 1740, 1925]) 13
theorem okZ1951 : Sound z1951 := byPrime (p:=1951) (l:=[25, 210, 330, 344, 562, 1388, 1606, 1620, 1740, 1925]) 13 (by decide) (by decide) (by decide +kernel)
def z1987 := repeatMask 1987 (pattern [387, 446, 563, 664, 855, 1131, 1322, 1423, 1540, 1599]) 13
theorem okZ1987 : Sound z1987 := byPrime (p:=1987) (l:=[387, 446, 563, 664, 855, 1131, 1322, 1423, 1540, 1599]) 13 (by decide) (by decide) (by decide +kernel)
def z1993 := repeatMask 1993 (pattern [360, 413, 415, 750, 768, 820, 1172, 1224, 1242, 1577, 1579, 1632]) 13
theorem okZ1993 : Sound z1993 := byPrime (p:=1993) (l:=[360, 413, 415, 750, 768, 820, 1172, 1224, 1242, 1577, 1579, 1632]) 13 (by decide) (by decide) (by decide +kernel)
def z1999 := repeatMask 1999 (pattern [269, 320, 374, 444, 489, 688, 771, 845, 1153, 1227, 1310, 1509, 1554, 1624, 1678, 1729]) 13
theorem okZ1999 : Sound z1999 := byPrime (p:=1999) (l:=[269, 320, 374, 444, 489, 688, 771, 845, 1153, 1227, 1310, 1509, 1554, 1624, 1678, 1729]) 13 (by decide) (by decide) (by decide +kernel)
def z2011 := repeatMask 2011 (pattern [14, 68, 148, 210, 258, 459, 507, 649, 848, 1162, 1361, 1503, 1551, 1752, 1800, 1862, 1942, 1996]) 13
theorem okZ2011 : Sound z2011 := byPrime (p:=2011) (l:=[14, 68, 148, 210, 258, 459, 507, 649, 848, 1162, 1361, 1503, 1551, 1752, 1800, 1862, 1942, 1996]) 13 (by decide) (by decide) (by decide +kernel)
def z2017 := repeatMask 2017 (pattern [770, 1246]) 13
theorem okZ2017 : Sound z2017 := byPrime (p:=2017) (l:=[770, 1246]) 13 (by decide) (by decide) (by decide +kernel)
def z2029 := repeatMask 2029 (pattern [214, 656, 844, 905, 1001, 1027, 1123, 1184, 1372, 1814]) 13
theorem okZ2029 : Sound z2029 := byPrime (p:=2029) (l:=[214, 656, 844, 905, 1001, 1027, 1123, 1184, 1372, 1814]) 13 (by decide) (by decide) (by decide +kernel)
def z2053 := repeatMask 2053 (pattern [618, 1434]) 13
theorem okZ2053 : Sound z2053 := byPrime (p:=2053) (l:=[618, 1434]) 13 (by decide) (by decide) (by decide +kernel)
def z2083 := repeatMask 2083 (pattern [544, 1538]) 13
theorem okZ2083 : Sound z2083 := byPrime (p:=2083) (l:=[544, 1538]) 13 (by decide) (by decide) (by decide +kernel)
def z2089 := repeatMask 2089 (pattern [275, 581, 1507, 1813]) 13
theorem okZ2089 : Sound z2089 := byPrime (p:=2089) (l:=[275, 581, 1507, 1813]) 13 (by decide) (by decide) (by decide +kernel)
def z2113 := repeatMask 2113 (pattern [32, 307, 396, 419, 479, 528, 601, 748, 749, 760, 850, 1056, 1262, 1352, 1363, 1364, 1511, 1584, 1633, 1693, 1716, 1805, 2080]) 13
theorem okZ2113 : Sound z2113 := byPrime (p:=2113) (l:=[32, 307, 396, 419, 479, 528, 601, 748, 749, 760, 850, 1056, 1262, 1352, 1363, 1364, 1511, 1584, 1633, 1693, 1716, 1805, 2080]) 13 (by decide) (by decide) (by decide +kernel)
def z2131 := repeatMask 2131 (pattern [340, 770, 866, 878, 1252, 1264, 1360, 1790]) 13
theorem okZ2131 : Sound z2131 := byPrime (p:=2131) (l:=[340, 770, 866, 878, 1252, 1264, 1360, 1790]) 13 (by decide) (by decide) (by decide +kernel)
def z2137 := repeatMask 2137 (pattern [779, 1357]) 13
theorem okZ2137 : Sound z2137 := byPrime (p:=2137) (l:=[779, 1357]) 13 (by decide) (by decide) (by decide +kernel)
def z2143 := repeatMask 2143 (pattern [116, 2026]) 13
theorem okZ2143 : Sound z2143 := byPrime (p:=2143) (l:=[116, 2026]) 13 (by decide) (by decide) (by decide +kernel)
def z2161 := repeatMask 2161 (pattern [97, 108, 343, 522, 695, 762, 860, 862, 967, 1193, 1298, 1300, 1398, 1465, 1638, 1817, 2052, 2063]) 13
theorem okZ2161 : Sound z2161 := byPrime (p:=2161) (l:=[97, 108, 343, 522, 695, 762, 860, 862, 967, 1193, 1298, 1300, 1398, 1465, 1638, 1817, 2052, 2063]) 13 (by decide) (by decide) (by decide +kernel)
def z2179 := repeatMask 2179 (pattern [5, 30, 248, 549, 648, 740, 767, 930, 954, 1224, 1248, 1411, 1438, 1530, 1629, 1930, 2148, 2173]) 13
theorem okZ2179 : Sound z2179 := byPrime (p:=2179) (l:=[5, 30, 248, 549, 648, 740, 767, 930, 954, 1224, 1248, 1411, 1438, 1530, 1629, 1930, 2148, 2173]) 13 (by decide) (by decide) (by decide +kernel)
def z2203 := repeatMask 2203 (pattern [100, 311, 599, 708, 829, 914, 1288, 1373, 1494, 1603, 1891, 2102]) 13
theorem okZ2203 : Sound z2203 := byPrime (p:=2203) (l:=[100, 311, 599, 708, 829, 914, 1288, 1373, 1494, 1603, 1891, 2102]) 13 (by decide) (by decide) (by decide +kernel)
def z2221 := repeatMask 2221 (pattern [921, 1299]) 13
theorem okZ2221 : Sound z2221 := byPrime (p:=2221) (l:=[921, 1299]) 13 (by decide) (by decide) (by decide +kernel)
def z2239 := repeatMask 2239 (pattern [98, 360, 1878, 2140]) 13
theorem okZ2239 : Sound z2239 := byPrime (p:=2239) (l:=[98, 360, 1878, 2140]) 13 (by decide) (by decide) (by decide +kernel)
def z2251 := repeatMask 2251 (pattern [544, 651, 956, 986, 1264, 1294, 1599, 1706]) 13
theorem okZ2251 : Sound z2251 := byPrime (p:=2251) (l:=[544, 651, 956, 986, 1264, 1294, 1599, 1706]) 13 (by decide) (by decide) (by decide +kernel)
def z2269 := repeatMask 2269 (pattern [27, 117, 141, 152, 157, 192, 286, 398, 476, 566, 567, 736, 752, 834, 993, 1121, 1134, 1147, 1275, 1434, 1516, 1532, 1701, 1702, 1792, 1870, 1982, 2076, 2111, 2116, 2127, 2151, 2241]) 13
theorem okZ2269 : Sound z2269 := byPrime (p:=2269) (l:=[27, 117, 141, 152, 157, 192, 286, 398, 476, 566, 567, 736, 752, 834, 993, 1121, 1134, 1147, 1275, 1434, 1516, 1532, 1701, 1702, 1792, 1870, 1982, 2076, 2111, 2116, 2127, 2151, 2241]) 13 (by decide) (by decide) (by decide +kernel)
def z2281 := repeatMask 2281 (pattern [89, 113, 129, 803, 981, 1048, 1113, 1167, 1232, 1299, 1477, 2151, 2167, 2191]) 13
theorem okZ2281 : Sound z2281 := byPrime (p:=2281) (l:=[89, 113, 129, 803, 981, 1048, 1113, 1167, 1232, 1299, 1477, 2151, 2167, 2191]) 13 (by decide) (by decide) (by decide +kernel)
def z2287 := repeatMask 2287 (pattern [434, 1030, 1256, 1852]) 13
theorem okZ2287 : Sound z2287 := byPrime (p:=2287) (l:=[434, 1030, 1256, 1852]) 13 (by decide) (by decide) (by decide +kernel)
def z2293 := repeatMask 2293 (pattern [352, 385, 434, 573, 696, 789, 1003, 1146, 1289, 1503, 1596, 1719, 1858, 1907, 1940]) 13
theorem okZ2293 : Sound z2293 := byPrime (p:=2293) (l:=[352, 385, 434, 573, 696, 789, 1003, 1146, 1289, 1503, 1596, 1719, 1858, 1907, 1940]) 13 (by decide) (by decide) (by decide +kernel)
def z2311 := repeatMask 2311 (pattern [1064, 1246]) 13
theorem okZ2311 : Sound z2311 := byPrime (p:=2311) (l:=[1064, 1246]) 13 (by decide) (by decide) (by decide +kernel)
def z2341 := repeatMask 2341 (pattern [411, 853, 1487, 1929]) 13
theorem okZ2341 : Sound z2341 := byPrime (p:=2341) (l:=[411, 853, 1487, 1929]) 13 (by decide) (by decide) (by decide +kernel)
def z2347 := repeatMask 2347 (pattern [1136, 1210]) 13
theorem okZ2347 : Sound z2347 := byPrime (p:=2347) (l:=[1136, 1210]) 13 (by decide) (by decide) (by decide +kernel)
def z2371 := repeatMask 2371 (pattern [530, 635, 639, 718, 776, 788, 806, 1148, 1222, 1564, 1582, 1594, 1652, 1731, 1735, 1840]) 13
theorem okZ2371 : Sound z2371 := byPrime (p:=2371) (l:=[530, 635, 639, 718, 776, 788, 806, 1148, 1222, 1564, 1582, 1594, 1652, 1731, 1735, 1840]) 13 (by decide) (by decide) (by decide +kernel)
def z2377 := repeatMask 2377 (pattern [15, 240, 292, 787, 1589, 2084, 2136, 2361]) 13
theorem okZ2377 : Sound z2377 := byPrime (p:=2377) (l:=[15, 240, 292, 787, 1589, 2084, 2136, 2361]) 13 (by decide) (by decide) (by decide +kernel)
def z2383 := repeatMask 2383 (pattern [247, 426, 701, 748, 1074, 1178, 1204, 1308, 1634, 1681, 1956, 2135]) 13
theorem okZ2383 : Sound z2383 := byPrime (p:=2383) (l:=[247, 426, 701, 748, 1074, 1178, 1204, 1308, 1634, 1681, 1956, 2135]) 13 (by decide) (by decide) (by decide +kernel)
def z2389 := repeatMask 2389 (pattern [464, 553, 566, 570, 750, 1159, 1229, 1638, 1818, 1822, 1835, 1924]) 13
theorem okZ2389 : Sound z2389 := byPrime (p:=2389) (l:=[464, 553, 566, 570, 750, 1159, 1229, 1638, 1818, 1822, 1835, 1924]) 13 (by decide) (by decide) (by decide +kernel)
def z2437 := repeatMask 2437 (pattern [28, 130, 327, 481, 777, 800, 1636, 1659, 1955, 2109, 2306, 2408]) 13
theorem okZ2437 : Sound z2437 := byPrime (p:=2437) (l:=[28, 130, 327, 481, 777, 800, 1636, 1659, 1955, 2109, 2306, 2408]) 13 (by decide) (by decide) (by decide +kernel)
def z2467 := repeatMask 2467 (pattern [467, 894, 1006, 1460, 1572, 1999]) 13
theorem okZ2467 : Sound z2467 := byPrime (p:=2467) (l:=[467, 894, 1006, 1460, 1572, 1999]) 13 (by decide) (by decide) (by decide +kernel)
def z2473 := repeatMask 2473 (pattern [338, 2134]) 13
theorem okZ2473 : Sound z2473 := byPrime (p:=2473) (l:=[338, 2134]) 13 (by decide) (by decide) (by decide +kernel)
def z2503 := repeatMask 2503 (pattern [151, 302, 349, 425, 463, 491, 496, 730, 959, 1104, 1218, 1284, 1398, 1543, 1772, 2006, 2011, 2039, 2077, 2153, 2200, 2351]) 13
theorem okZ2503 : Sound z2503 := byPrime (p:=2503) (l:=[151, 302, 349, 425, 463, 491, 496, 730, 959, 1104, 1218, 1284, 1398, 1543, 1772, 2006, 2011, 2039, 2077, 2153, 2200, 2351]) 13 (by decide) (by decide) (by decide +kernel)
def z2521 := repeatMask 2521 (pattern [1065, 1455]) 13
theorem okZ2521 : Sound z2521 := byPrime (p:=2521) (l:=[1065, 1455]) 13 (by decide) (by decide) (by decide +kernel)
def z2539 := repeatMask 2539 (pattern [948, 1062, 1476, 1590]) 13
theorem okZ2539 : Sound z2539 := byPrime (p:=2539) (l:=[948, 1062, 1476, 1590]) 13 (by decide) (by decide) (by decide +kernel)
def z2551 := repeatMask 2551 (pattern [430, 432, 644, 647, 833, 892, 1658, 1717, 1903, 1906, 2118, 2120]) 13
theorem okZ2551 : Sound z2551 := byPrime (p:=2551) (l:=[430, 432, 644, 647, 833, 892, 1658, 1717, 1903, 1906, 2118, 2120]) 13 (by decide) (by decide) (by decide +kernel)
def z2557 := repeatMask 2557 (pattern [102, 278, 372, 517, 678, 803, 1017, 1107, 1182, 1248, 1308, 1374, 1449, 1539, 1753, 1878, 2039, 2184, 2278, 2454]) 13
theorem okZ2557 : Sound z2557 := byPrime (p:=2557) (l:=[102, 278, 372, 517, 678, 803, 1017, 1107, 1182, 1248, 1308, 1374, 1449, 1539, 1753, 1878, 2039, 2184, 2278, 2454]) 13 (by decide) (by decide) (by decide +kernel)
def z2593 := repeatMask 2593 (pattern [368, 401, 436, 598, 956, 1243, 1349, 1636, 1994, 2156, 2191, 2224]) 13
theorem okZ2593 : Sound z2593 := byPrime (p:=2593) (l:=[368, 401, 436, 598, 956, 1243, 1349, 1636, 1994, 2156, 2191, 2224]) 13 (by decide) (by decide) (by decide +kernel)
def z2617 := repeatMask 2617 (pattern [303, 517, 864, 985, 1101, 1515, 1631, 1752, 2099, 2313]) 13
theorem okZ2617 : Sound z2617 := byPrime (p:=2617) (l:=[303, 517, 864, 985, 1101, 1515, 1631, 1752, 2099, 2313]) 13 (by decide) (by decide) (by decide +kernel)
def z2647 := repeatMask 2647 (pattern [820, 1826]) 13
theorem okZ2647 : Sound z2647 := byPrime (p:=2647) (l:=[820, 1826]) 13 (by decide) (by decide) (by decide +kernel)
def z2659 := repeatMask 2659 (pattern [141, 417, 428, 561, 934, 1138, 1187, 1249, 1409, 1471, 1520, 1724, 2097, 2230, 2241, 2517]) 13
theorem okZ2659 : Sound z2659 := byPrime (p:=2659) (l:=[141, 417, 428, 561, 934, 1138, 1187, 1249, 1409, 1471, 1520, 1724, 2097, 2230, 2241, 2517]) 13 (by decide) (by decide) (by decide +kernel)
def z2671 := repeatMask 2671 (pattern [181, 2489]) 13
theorem okZ2671 : Sound z2671 := byPrime (p:=2671) (l:=[181, 2489]) 13 (by decide) (by decide) (by decide +kernel)
def z2677 := repeatMask 2677 (pattern [66, 215, 344, 594, 931, 965, 1268, 1408, 1711, 1745, 2082, 2332, 2461, 2610]) 13
theorem okZ2677 : Sound z2677 := byPrime (p:=2677) (l:=[66, 215, 344, 594, 931, 965, 1268, 1408, 1711, 1745, 2082, 2332, 2461, 2610]) 13 (by decide) (by decide) (by decide +kernel)
def z2683 := repeatMask 2683 (pattern [111, 573, 619, 718, 744, 905, 982, 1032, 1067, 1100, 1106, 1139, 1543, 1576, 1582, 1615, 1650, 1700, 1777, 1938, 1964, 2063, 2109, 2571]) 13
theorem okZ2683 : Sound z2683 := byPrime (p:=2683) (l:=[111, 573, 619, 718, 744, 905, 982, 1032, 1067, 1100, 1106, 1139, 1543, 1576, 1582, 1615, 1650, 1700, 1777, 1938, 1964, 2063, 2109, 2571]) 13 (by decide) (by decide) (by decide +kernel)
def z2689 := repeatMask 2689 (pattern [130, 213, 909, 1021, 1667, 1779, 2475, 2558]) 13
theorem okZ2689 : Sound z2689 := byPrime (p:=2689) (l:=[130, 213, 909, 1021, 1667, 1779, 2475, 2558]) 13 (by decide) (by decide) (by decide +kernel)
def z2707 := repeatMask 2707 (pattern [368, 442, 2264, 2338]) 13
theorem okZ2707 : Sound z2707 := byPrime (p:=2707) (l:=[368, 442, 2264, 2338]) 13 (by decide) (by decide) (by decide +kernel)
def z2713 := repeatMask 2713 (pattern [500, 2212]) 13
theorem okZ2713 : Sound z2713 := byPrime (p:=2713) (l:=[500, 2212]) 13 (by decide) (by decide) (by decide +kernel)
def z2719 := repeatMask 2719 (pattern [114, 140, 260, 484, 707, 2011, 2234, 2458, 2578, 2604]) 13
theorem okZ2719 : Sound z2719 := byPrime (p:=2719) (l:=[114, 140, 260, 484, 707, 2011, 2234, 2458, 2578, 2604]) 13 (by decide) (by decide) (by decide +kernel)
def z2731 := repeatMask 2731 (pattern [27, 135, 320, 328, 561, 626, 756, 761, 901, 949, 1057, 1135, 1217, 1327, 1354, 1376, 1403, 1513, 1595, 1673, 1781, 1829, 1969, 1974, 2104, 2169, 2402, 2410, 2595, 2703]) 13
theorem okZ2731 : Sound z2731 := byPrime (p:=2731) (l:=[27, 135, 320, 328, 561, 626, 756, 761, 901, 949, 1057, 1135, 1217, 1327, 1354, 1376, 1403, 1513, 1595, 1673, 1781, 1829, 1969, 1974, 2104, 2169, 2402, 2410, 2595, 2703]) 13 (by decide) (by decide) (by decide +kernel)
def z2749 := repeatMask 2749 (pattern [50, 198, 2550, 2698]) 13
theorem okZ2749 : Sound z2749 := byPrime (p:=2749) (l:=[50, 198, 2550, 2698]) 13 (by decide) (by decide) (by decide +kernel)
def z2767 := repeatMask 2767 (pattern [109, 393, 1029, 1253, 1513, 1737, 2373, 2657]) 13
theorem okZ2767 : Sound z2767 := byPrime (p:=2767) (l:=[109, 393, 1029, 1253, 1513, 1737, 2373, 2657]) 13 (by decide) (by decide) (by decide +kernel)
def z2791 := repeatMask 2791 (pattern [5, 30, 45, 720, 793, 1123, 1300, 1490, 1667, 1997, 2070, 2745, 2760, 2785]) 13
theorem okZ2791 : Sound z2791 := byPrime (p:=2791) (l:=[5, 30, 45, 720, 793, 1123, 1300, 1490, 1667, 1997, 2070, 2745, 2760, 2785]) 13 (by decide) (by decide) (by decide +kernel)
def z2797 := repeatMask 2797 (pattern [265, 565, 780, 1389, 1407, 2016, 2231, 2531]) 13
theorem okZ2797 : Sound z2797 := byPrime (p:=2797) (l:=[265, 565, 780, 1389, 1407, 2016, 2231, 2531]) 13 (by decide) (by decide) (by decide +kernel)
def z2803 := repeatMask 2803 (pattern [222, 256, 266, 343, 796, 947, 1323, 1479, 1855, 2006, 2459, 2536, 2546, 2580]) 13
theorem okZ2803 : Sound z2803 := byPrime (p:=2803) (l:=[222, 256, 266, 343, 796, 947, 1323, 1479, 1855, 2006, 2459, 2536, 2546, 2580]) 13 (by decide) (by decide) (by decide +kernel)
def z2833 := repeatMask 2833 (pattern [433, 444, 729, 1030, 1802, 2103, 2388, 2399]) 13
theorem okZ2833 : Sound z2833 := byPrime (p:=2833) (l:=[433, 444, 729, 1030, 1802, 2103, 2388, 2399]) 13 (by decide) (by decide) (by decide +kernel)
def z2851 := repeatMask 2851 (pattern [1288, 1562]) 13
theorem okZ2851 : Sound z2851 := byPrime (p:=2851) (l:=[1288, 1562]) 13 (by decide) (by decide) (by decide +kernel)
def z2857 := repeatMask 2857 (pattern [835, 931, 1046, 1225, 1417, 1439, 1631, 1810, 1925, 2021]) 13
theorem okZ2857 : Sound z2857 := byPrime (p:=2857) (l:=[835, 931, 1046, 1225, 1417, 1439, 1631, 1810, 1925, 2021]) 13 (by decide) (by decide) (by decide +kernel)
def z2887 := repeatMask 2887 (pattern [729, 1358, 1528, 2157]) 13
theorem okZ2887 : Sound z2887 := byPrime (p:=2887) (l:=[729, 1358, 1528, 2157]) 13 (by decide) (by decide) (by decide +kernel)
def z2917 := repeatMask 2917 (pattern [82, 222, 857, 1049, 1175, 1741, 1867, 2059, 2694, 2834]) 13
theorem okZ2917 : Sound z2917 := byPrime (p:=2917) (l:=[82, 222, 857, 1049, 1175, 1741, 1867, 2059, 2694, 2834]) 13 (by decide) (by decide) (by decide +kernel)
def z2953 := repeatMask 2953 (pattern [717, 842, 1086, 1866, 2110, 2235]) 13
theorem okZ2953 : Sound z2953 := byPrime (p:=2953) (l:=[717, 842, 1086, 1866, 2110, 2235]) 13 (by decide) (by decide) (by decide +kernel)
def z2971 := repeatMask 2971 (pattern [57, 335, 337, 964, 1008, 1962, 2006, 2633, 2635, 2913]) 13
theorem okZ2971 : Sound z2971 := byPrime (p:=2971) (l:=[57, 335, 337, 964, 1008, 1962, 2006, 2633, 2635, 2913]) 13 (by decide) (by decide) (by decide +kernel)
def part0 := (((z7 ||| (z13 ||| z19)) ||| (z31 ||| (z37 ||| z43))) ||| ((z61 ||| (z67 ||| z73)) ||| (z79 ||| (z97 ||| z103))))
theorem okpart0 : Sound part0 := (merge (merge (merge okZ7 (merge okZ13 okZ19)) (merge okZ31 (merge okZ37 okZ43))) (merge (merge okZ61 (merge okZ67 okZ73)) (merge okZ79 (merge okZ97 okZ103))))
def part12 := (((z109 ||| (z127 ||| z139)) ||| (z151 ||| (z157 ||| z163))) ||| ((z181 ||| (z193 ||| z199)) ||| (z211 ||| (z223 ||| z229))))
theorem okpart12 : Sound part12 := (merge (merge (merge okZ109 (merge okZ127 okZ139)) (merge okZ151 (merge okZ157 okZ163))) (merge (merge okZ181 (merge okZ193 okZ199)) (merge okZ211 (merge okZ223 okZ229))))
def part24 := (((z241 ||| (z271 ||| z277)) ||| (z283 ||| (z307 ||| z313))) ||| ((z331 ||| (z337 ||| z349)) ||| (z367 ||| (z373 ||| z379))))
theorem okpart24 : Sound part24 := (merge (merge (merge okZ241 (merge okZ271 okZ277)) (merge okZ283 (merge okZ307 okZ313))) (merge (merge okZ331 (merge okZ337 okZ349)) (merge okZ367 (merge okZ373 okZ379))))
def part36 := (((z397 ||| (z409 ||| z421)) ||| (z433 ||| (z439 ||| z457))) ||| ((z463 ||| (z487 ||| z499)) ||| (z523 ||| (z541 ||| z547))))
theorem okpart36 : Sound part36 := (merge (merge (merge okZ397 (merge okZ409 okZ421)) (merge okZ433 (merge okZ439 okZ457))) (merge (merge okZ463 (merge okZ487 okZ499)) (merge okZ523 (merge okZ541 okZ547))))
def part48 := (((z571 ||| (z577 ||| z601)) ||| (z607 ||| (z613 ||| z619))) ||| ((z631 ||| (z643 ||| z661)) ||| (z673 ||| (z691 ||| z709))))
theorem okpart48 : Sound part48 := (merge (merge (merge okZ571 (merge okZ577 okZ601)) (merge okZ607 (merge okZ613 okZ619))) (merge (merge okZ631 (merge okZ643 okZ661)) (merge okZ673 (merge okZ691 okZ709))))
def part60 := (((z727 ||| (z733 ||| z739)) ||| (z751 ||| (z757 ||| z769))) ||| ((z787 ||| (z811 ||| z823)) ||| (z829 ||| (z853 ||| z859))))
theorem okpart60 : Sound part60 := (merge (merge (merge okZ727 (merge okZ733 okZ739)) (merge okZ751 (merge okZ757 okZ769))) (merge (merge okZ787 (merge okZ811 okZ823)) (merge okZ829 (merge okZ853 okZ859))))
def part72 := (((z877 ||| (z883 ||| z907)) ||| (z919 ||| (z937 ||| z967))) ||| ((z991 ||| (z997 ||| z1009)) ||| (z1021 ||| (z1033 ||| z1039))))
theorem okpart72 : Sound part72 := (merge (merge (merge okZ877 (merge okZ883 okZ907)) (merge okZ919 (merge okZ937 okZ967))) (merge (merge okZ991 (merge okZ997 okZ1009)) (merge okZ1021 (merge okZ1033 okZ1039))))
def part84 := (((z1051 ||| (z1063 ||| z1069)) ||| (z1087 ||| (z1093 ||| z1117))) ||| ((z1123 ||| (z1129 ||| z1153)) ||| (z1171 ||| (z1201 ||| z1213))))
theorem okpart84 : Sound part84 := (merge (merge (merge okZ1051 (merge okZ1063 okZ1069)) (merge okZ1087 (merge okZ1093 okZ1117))) (merge (merge okZ1123 (merge okZ1129 okZ1153)) (merge okZ1171 (merge okZ1201 okZ1213))))
def part96 := (((z1231 ||| (z1237 ||| z1249)) ||| (z1279 ||| (z1291 ||| z1297))) ||| ((z1303 ||| (z1321 ||| z1327)) ||| (z1381 ||| (z1399 ||| z1423))))
theorem okpart96 : Sound part96 := (merge (merge (merge okZ1231 (merge okZ1237 okZ1249)) (merge okZ1279 (merge okZ1291 okZ1297))) (merge (merge okZ1303 (merge okZ1321 okZ1327)) (merge okZ1381 (merge okZ1399 okZ1423))))
def part108 := (((z1429 ||| (z1447 ||| z1453)) ||| (z1459 ||| (z1471 ||| z1483))) ||| ((z1489 ||| (z1531 ||| z1543)) ||| (z1549 ||| (z1567 ||| z1579))))
theorem okpart108 : Sound part108 := (merge (merge (merge okZ1429 (merge okZ1447 okZ1453)) (merge okZ1459 (merge okZ1471 okZ1483))) (merge (merge okZ1489 (merge okZ1531 okZ1543)) (merge okZ1549 (merge okZ1567 okZ1579))))
def part120 := (((z1597 ||| (z1609 ||| z1621)) ||| (z1627 ||| (z1657 ||| z1663))) ||| ((z1669 ||| (z1693 ||| z1699)) ||| (z1723 ||| (z1741 ||| z1747))))
theorem okpart120 : Sound part120 := (merge (merge (merge okZ1597 (merge okZ1609 okZ1621)) (merge okZ1627 (merge okZ1657 okZ1663))) (merge (merge okZ1669 (merge okZ1693 okZ1699)) (merge okZ1723 (merge okZ1741 okZ1747))))
def part132 := (((z1753 ||| (z1759 ||| z1777)) ||| (z1783 ||| (z1789 ||| z1801))) ||| ((z1831 ||| (z1861 ||| z1867)) ||| (z1873 ||| (z1879 ||| z1933))))
theorem okpart132 : Sound part132 := (merge (merge (merge okZ1753 (merge okZ1759 okZ1777)) (merge okZ1783 (merge okZ1789 okZ1801))) (merge (merge okZ1831 (merge okZ1861 okZ1867)) (merge okZ1873 (merge okZ1879 okZ1933))))
def part144 := (((z1951 ||| (z1987 ||| z1993)) ||| (z1999 ||| (z2011 ||| z2017))) ||| ((z2029 ||| (z2053 ||| z2083)) ||| (z2089 ||| (z2113 ||| z2131))))
theorem okpart144 : Sound part144 := (merge (merge (merge okZ1951 (merge okZ1987 okZ1993)) (merge okZ1999 (merge okZ2011 okZ2017))) (merge (merge okZ2029 (merge okZ2053 okZ2083)) (merge okZ2089 (merge okZ2113 okZ2131))))
def part156 := (((z2137 ||| (z2143 ||| z2161)) ||| (z2179 ||| (z2203 ||| z2221))) ||| ((z2239 ||| (z2251 ||| z2269)) ||| (z2281 ||| (z2287 ||| z2293))))
theorem okpart156 : Sound part156 := (merge (merge (merge okZ2137 (merge okZ2143 okZ2161)) (merge okZ2179 (merge okZ2203 okZ2221))) (merge (merge okZ2239 (merge okZ2251 okZ2269)) (merge okZ2281 (merge okZ2287 okZ2293))))
def part168 := (((z2311 ||| (z2341 ||| z2347)) ||| (z2371 ||| (z2377 ||| z2383))) ||| ((z2389 ||| (z2437 ||| z2467)) ||| (z2473 ||| (z2503 ||| z2521))))
theorem okpart168 : Sound part168 := (merge (merge (merge okZ2311 (merge okZ2341 okZ2347)) (merge okZ2371 (merge okZ2377 okZ2383))) (merge (merge okZ2389 (merge okZ2437 okZ2467)) (merge okZ2473 (merge okZ2503 okZ2521))))
def part180 := (((z2539 ||| (z2551 ||| z2557)) ||| (z2593 ||| (z2617 ||| z2647))) ||| ((z2659 ||| (z2671 ||| z2677)) ||| (z2683 ||| (z2689 ||| z2707))))
theorem okpart180 : Sound part180 := (merge (merge (merge okZ2539 (merge okZ2551 okZ2557)) (merge okZ2593 (merge okZ2617 okZ2647))) (merge (merge okZ2659 (merge okZ2671 okZ2677)) (merge okZ2683 (merge okZ2689 okZ2707))))
def part192 := (((z2713 ||| (z2719 ||| z2731)) ||| (z2749 ||| (z2767 ||| z2791))) ||| ((z2797 ||| (z2803 ||| z2833)) ||| (z2851 ||| (z2857 ||| z2887))))
theorem okpart192 : Sound part192 := (merge (merge (merge okZ2713 (merge okZ2719 okZ2731)) (merge okZ2749 (merge okZ2767 okZ2791))) (merge (merge okZ2797 (merge okZ2803 okZ2833)) (merge okZ2851 (merge okZ2857 okZ2887))))
def part204 := (z2917 ||| (z2953 ||| z2971))
theorem okpart204 : Sound part204 := (merge okZ2917 (merge okZ2953 okZ2971))
def smallFactors := ((((part0 ||| part12) ||| (part24 ||| part36)) ||| ((part48 ||| part60) ||| (part72 ||| (part84 ||| part96)))) ||| (((part108 ||| part120) ||| (part132 ||| part144)) ||| ((part156 ||| part168) ||| (part180 ||| (part192 ||| part204)))))
theorem oksmallFactors : Sound smallFactors := (merge (merge (merge (merge okpart0 okpart12) (merge okpart24 okpart36)) (merge (merge okpart48 okpart60) (merge okpart72 (merge okpart84 okpart96)))) (merge (merge (merge okpart108 okpart120) (merge okpart132 okpart144)) (merge (merge okpart156 okpart168) (merge okpart180 (merge okpart192 okpart204)))))
end Chains

namespace Chains
def rejects (t j : ℕ) : Bool :=
  let p := candidate t j
  let k := p.log2 + 1
  decide (2 < p) && decide (p-1 < 2^k) && !(PrimeRun.mpow p 2 k (p-1) % p == 1%p)
theorem rejectsSound {t j : ℕ} (h : rejects t j = true) (lt : j < 5) : ¬Good t := by
  intro g
  let p := candidate t j
  let _ : Fact p.Prime := ⟨g j lt⟩
  simp only [rejects,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at h
  have nz : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) h.1.1
  exact PrimeRun.no (a:=2) h.1.2 h.2 (ZMod.pow_card_sub_one_eq_one nz)

def exceptions (l : List (ℕ × ℕ)) : Bool :=
  l.all fun z => decide (z.2 < 5) && rejects z.1 z.2
theorem exceptSound {l : List (ℕ × ℕ)} (h : exceptions l = true)
    {t : ℕ} (u : t ∈ l.map Prod.fst) : ¬Good t := by
  obtain ⟨⟨a,j⟩,p,e⟩ := List.mem_map.mp u
  change a = t at e
  subst t
  have v := List.all_eq_true.mp h _ p
  rw [Bool.and_eq_true] at v
  exact rejectsSound v.2 (of_decide_eq_true v.1)
end Chains

namespace Chains
def raises (o : ℕ) (l : List (ℕ × ℕ)) := l.map fun z => (o+z.1,z.2)
def leaf (o : ℕ) (l : List (ℕ × ℕ)) := pattern (l.map Prod.fst) <<< o
theorem leafSound {o : ℕ} {l : List (ℕ × ℕ)} (h : exceptions (raises o l) = true) :
    Sound (leaf o l) := by
  intro t _ bit
  rw [leaf,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at bit
  obtain ⟨z,hz,e⟩ := List.mem_map.mp (patternMem bit.2)
  apply exceptSound h
  exact List.mem_map.mpr ⟨(o+z.1,z.2),List.mem_map.mpr ⟨z,hz,rfl⟩,show o+z.1=t by rw [e,Nat.add_sub_of_le bit.1]⟩
end Chains

namespace Chains
def l0 : List (ℕ × ℕ) := [(0, 2), (493, 1), (672, 2), (752, 1), (778, 2), (976, 1), (1739, 4), (2196, 1), (2325, 2), (3298, 0), (3710, 2), (4019, 3), (4497, 0), (5143, 1), (5195, 2), (5624, 2), (5680, 0), (5748, 2), (5832, 2), (6562, 2), (6693, 0), (6853, 1), (7029, 2), (7561, 1), (7610, 1), (8333, 1), (8435, 2), (9114, 0), (9271, 0), (9499, 0), (10344, 1), (10493, 2)]
def m0 := leaf 209 l0
theorem okM0 : Sound m0 := leafSound (o:=209) (l:=l0) (by decide +kernel)
def l32 : List (ℕ × ℕ) := [(0, 0), (144, 2), (513, 2), (609, 2), (622, 0), (728, 2), (2015, 1), (2134, 1), (2155, 2), (2443, 0), (2482, 0), (3035, 1), (4015, 0), (4732, 2), (4872, 1), (4911, 0), (4967, 1), (4998, 1), (5492, 0), (5823, 3), (5879, 2), (5921, 1), (7476, 0), (7657, 1), (7744, 1), (7931, 0), (7972, 1), (8045, 4), (8360, 0), (8404, 1), (8577, 1), (8768, 0)]
def m32 := leaf 10829 l32
theorem okM32 : Sound m32 := leafSound (o:=10829) (l:=l32) (by decide +kernel)
def l64 : List (ℕ × ℕ) := [(0, 2), (439, 0), (570, 1), (1379, 3), (1639, 0), (2833, 1), (2898, 0), (3094, 2), (3192, 0), (4095, 0), (4278, 1), (4600, 1), (4964, 1), (5521, 0), (5624, 2), (5703, 1), (6014, 1), (6137, 0), (6254, 0), (6403, 1), (6889, 2), (7470, 1), (7502, 0), (7505, 2), (8281, 0), (8344, 1), (8498, 2), (8954, 1), (9234, 0), (9842, 0), (10265, 3), (10279, 1)]
def m64 := leaf 20243 l64
theorem okM64 : Sound m64 := leafSound (o:=20243) (l:=l64) (by decide +kernel)
def l96 : List (ℕ × ℕ) := [(0, 1), (383, 1), (449, 0), (1190, 0), (1550, 2), (2012, 2), (2359, 1), (2436, 0), (3165, 0), (3307, 0), (3673, 1), (4352, 2), (4373, 3), (4826, 0), (5033, 1), (5668, 0), (5685, 1), (6536, 0), (6882, 0), (7568, 0), (8569, 1), (8827, 1), (8855, 1), (8879, 0), (9731, 0), (10225, 0), (10258, 1), (10323, 2), (10907, 0), (10956, 1), (11026, 0), (11194, 0)]
def m96 := leaf 30806 l96
theorem okM96 : Sound m96 := leafSound (o:=30806) (l:=l96) (by decide +kernel)
def l128 : List (ℕ × ℕ) := [(0, 1), (418, 0), (679, 1), (728, 1), (826, 0), (1472, 0), (1722, 1), (1787, 2), (2272, 0), (2357, 1), (2438, 2), (3603, 0), (4569, 1), (4631, 1), (5448, 1), (5814, 1), (5866, 1), (6176, 2), (6227, 0), (6333, 1), (6347, 0), (6944, 1), (7410, 2), (8222, 1), (8456, 0), (8950, 1), (9734, 0), (9924, 0), (9951, 1), (10413, 0), (10572, 2), (10705, 0)]
def m128 := leaf 42597 l128
theorem okM128 : Sound m128 := leafSound (o:=42597) (l:=l128) (by decide +kernel)
def l160 : List (ℕ × ℕ) := [(0, 2), (516, 1), (1257, 0), (1348, 1), (1384, 1), (1479, 2), (1652, 0), (1715, 2), (1862, 1), (2081, 0), (2223, 2), (2298, 2), (2518, 1), (2587, 1), (2872, 1), (2923, 1), (2937, 0), (3248, 0), (3469, 0), (3799, 1), (3848, 1), (4267, 1), (4608, 0), (5045, 0), (5187, 2), (5553, 1), (5577, 2), (6356, 1), (6953, 0), (7070, 0), (7432, 1), (7564, 2)]
def m160 := leaf 53664 l160
theorem okM160 : Sound m160 := leafSound (o:=53664) (l:=l160) (by decide +kernel)
def l192 : List (ℕ × ℕ) := [(0, 1), (465, 0), (483, 1), (679, 1), (1444, 0), (1767, 2), (2079, 0), (2275, 2), (2926, 0), (2980, 1), (3040, 0), (3250, 1), (3306, 0), (3586, 0), (3771, 0), (4275, 1), (4329, 1), (4937, 2), (5087, 1), (5264, 1), (5386, 0), (5880, 1), (6153, 1), (6156, 1), (6172, 1), (6708, 1), (7248, 1), (7381, 2), (7413, 1), (7576, 1), (8412, 0), (9842, 2)]
def m192 := leaf 62178 l192
theorem okM192 : Sound m192 := leafSound (o:=62178) (l:=l192) (by decide +kernel)
def l224 : List (ℕ × ℕ) := [(0, 0), (380, 1), (849, 0), (994, 1), (2217, 0), (2489, 0), (2772, 0), (2790, 0), (2837, 0), (3192, 1), (3306, 1), (3350, 1), (4004, 0), (4118, 0), (4463, 1), (4725, 1), (4748, 2), (4921, 1), (5546, 2), (5675, 2), (5866, 3), (6078, 0), (6363, 2), (6409, 0), (7315, 0), (7576, 0), (8034, 0), (8222, 2), (8944, 0), (9144, 1), (9209, 0), (9734, 1)]
def m224 := leaf 72403 l224
theorem okM224 : Sound m224 := leafSound (o:=72403) (l:=l224) (by decide +kernel)
def l256 : List (ℕ × ℕ) := [(0, 0), (271, 1), (880, 2), (1229, 1), (1232, 1), (2503, 1), (2690, 0), (3938, 0), (4099, 1), (4120, 0), (4519, 1), (4652, 2), (4921, 1), (5068, 2), (5201, 2), (6015, 1), (6153, 0), (6587, 1), (6599, 1), (6718, 2), (6759, 0), (7586, 1), (7690, 1), (8031, 0), (8498, 1), (8607, 2), (8981, 1), (9448, 2), (9620, 1), (10407, 3), (10581, 1), (10656, 0)]
def m256 := leaf 83176 l256
theorem okM256 : Sound m256 := leafSound (o:=83176) (l:=l256) (by decide +kernel)
def l288 : List (ℕ × ℕ) := [(0, 0), (600, 2), (1286, 3), (1335, 1), (1774, 0), (2095, 0), (2196, 1), (2247, 0), (2705, 1), (2963, 2), (3040, 3), (3197, 1), (3390, 1), (4286, 1), (4301, 0), (4361, 1), (4608, 0), (4644, 0), (4730, 0), (4972, 0), (4991, 0), (5388, 0), (6099, 0), (6631, 2), (6669, 0), (7086, 2), (7138, 2), (7434, 0), (7437, 0), (7607, 0), (7721, 0), (8102, 2)]
def m288 := leaf 93860 l288
theorem okM288 : Sound m288 := leafSound (o:=93860) (l:=l288) (by decide +kernel)
def l320 : List (ℕ × ℕ) := [(0, 0), (57, 2), (372, 2), (523, 0), (577, 1), (960, 2), (1356, 0), (1571, 1), (1832, 1), (2005, 1), (2098, 2), (2122, 0), (2266, 1), (2348, 0), (2747, 0), (2768, 2), (2917, 0), (3183, 0), (3564, 2), (4046, 1), (4380, 1), (4529, 0), (4912, 0), (5447, 0), (5537, 1), (5813, 1), (6137, 0), (6695, 0), (7038, 1), (7477, 0), (7554, 2), (7645, 1)]
def m320 := leaf 102087 l320
theorem okM320 : Sound m320 := leafSound (o:=102087) (l:=l320) (by decide +kernel)
def l352 : List (ℕ × ℕ) := [(0, 2), (44, 1), (562, 1), (1265, 2), (1314, 1), (1369, 0), (1488, 1), (1939, 1), (2126, 4), (2242, 0), (2753, 3), (3071, 2), (3166, 0), (3640, 0), (3838, 0), (4148, 0), (4368, 0), (4412, 0), (4667, 0), (5115, 0), (5128, 3), (6081, 0), (7182, 0), (7186, 0), (7581, 1), (7620, 1), (7649, 1), (7788, 2), (8206, 0), (8307, 1), (8353, 0), (8915, 1)]
def m352 := leaf 109846 l352
theorem okM352 : Sound m352 := leafSound (o:=109846) (l:=l352) (by decide +kernel)
def l384 : List (ℕ × ℕ) := [(0, 1), (397, 0), (752, 1), (766, 0), (880, 1), (1115, 1), (1165, 2), (1438, 0), (1501, 2), (1594, 0), (2152, 0), (3146, 0), (3608, 0), (3792, 0), (3838, 0), (4156, 0), (4389, 0), (4482, 1), (4546, 2), (4641, 2), (4826, 1), (5073, 1), (5089, 0), (5616, 0), (5871, 0), (6074, 1), (6363, 0), (6876, 0), (7758, 0), (7845, 2), (7975, 1), (8024, 1)]
def m384 := leaf 119200 l384
theorem okM384 : Sound m384 := leafSound (o:=119200) (l:=l384) (by decide +kernel)
def l416 : List (ℕ × ℕ) := [(0, 1), (77, 1), (527, 1), (1285, 1), (1855, 0), (2167, 1), (2669, 1), (2804, 1), (2858, 1), (2937, 1), (3420, 0), (3467, 2), (4066, 1), (4200, 0), (4580, 0), (4664, 0), (4743, 0), (5277, 0), (5312, 2), (5448, 3), (5614, 1), (5975, 1), (6029, 0), (6176, 2), (6738, 0), (6846, 1), (7384, 2), (8119, 0), (8295, 0), (9620, 0), (9683, 2), (10850, 0)]
def m416 := leaf 127337 l416
theorem okM416 : Sound m416 := leafSound (o:=127337) (l:=l416) (by decide +kernel)
def l448 : List (ℕ × ℕ) := [(0, 0), (289, 1), (535, 0), (847, 0), (1197, 0), (1542, 0), (1692, 0), (1806, 0), (2088, 0), (2158, 0), (2436, 1), (3367, 1), (3475, 1), (3743, 0), (4067, 0), (4412, 0), (4952, 1), (5567, 0), (5666, 2), (5679, 2), (6149, 0), (6179, 0), (6330, 0), (6382, 2), (6433, 2), (7112, 0), (7327, 0), (8195, 0), (8801, 2), (8969, 0), (9417, 0), (10204, 0)]
def m448 := leaf 138422 l448
theorem okM448 : Sound m448 := leafSound (o:=138422) (l:=l448) (by decide +kernel)
def l480 : List (ℕ × ℕ) := [(0, 0), (903, 0), (961, 0), (987, 0), (1066, 2), (2529, 0), (2785, 1), (2790, 0), (3002, 2), (3366, 1), (3838, 2), (4076, 1), (4171, 1), (5642, 1), (6194, 0), (7819, 1), (8834, 0), (8838, 2), (9160, 1), (9473, 0), (9636, 1), (10966, 1), (11115, 1), (11125, 0), (11258, 1), (11307, 1), (11690, 0), (12103, 0), (12369, 2), (12436, 0), (12466, 0), (12746, 2)]
def m480 := leaf 148645 l480
theorem okM480 : Sound m480 := leafSound (o:=148645) (l:=l480) (by decide +kernel)
def l512 : List (ℕ × ℕ) := [(0, 1), (65, 0), (244, 0), (394, 2), (1084, 0), (1148, 1), (2142, 2), (2359, 1), (2470, 1), (3038, 1), (3325, 1), (3646, 0), (3857, 0), (4867, 1), (5054, 0), (5177, 1), (5207, 3), (7804, 1), (7937, 2), (8094, 2), (8304, 1), (8857, 1), (9389, 1), (9729, 0), (10562, 2), (10863, 1), (11522, 3), (12028, 1), (12644, 2), (12961, 1), (12966, 0), (13031, 0)]
def m512 := leaf 161700 l512
theorem okM512 : Sound m512 := leafSound (o:=161700) (l:=l512) (by decide +kernel)
def l544 : List (ℕ × ℕ) := [(0, 0), (90, 2), (165, 1), (242, 1), (405, 0), (690, 1), (811, 1), (986, 1), (1477, 0), (1822, 0), (1854, 1), (1894, 0), (2020, 1), (2144, 0), (2652, 1), (2666, 0), (2842, 0), (3198, 0), (3558, 0), (3952, 1), (4337, 2), (4402, 0), (4655, 1), (4745, 1), (4769, 1), (4888, 0), (5394, 1), (5719, 0), (5725, 0), (5928, 1), (6419, 1), (6902, 0)]
def m544 := leaf 175098 l544
theorem okM544 : Sound m544 := leafSound (o:=175098) (l:=l544) (by decide +kernel)
def l576 : List (ℕ × ℕ) := [(0, 3), (161, 1), (373, 1), (448, 1), (660, 2), (823, 1), (1488, 0), (1798, 0), (2041, 1), (2085, 0), (3016, 2), (3751, 0), (4832, 1), (5049, 1), (5074, 2), (5443, 2), (5795, 2), (6024, 0), (6279, 0), (6678, 0), (7069, 1), (7335, 0), (8143, 1), (8521, 1), (8570, 1), (8596, 0), (8635, 0), (8887, 0), (9690, 1), (9975, 1), (11370, 0), (11414, 0)]
def m576 := leaf 182266 l576
theorem okM576 : Sound m576 := leafSound (o:=182266) (l:=l576) (by decide +kernel)
def l608 : List (ℕ × ℕ) := [(0, 1), (8, 1), (129, 0), (1118, 0), (1193, 3), (1536, 2), (1729, 1), (1870, 1), (1984, 3), (1991, 2), (2597, 1), (2705, 1), (3115, 0), (3496, 2), (3704, 0), (3720, 0), (3965, 0), (4676, 0), (4768, 1), (5092, 1), (5132, 0), (5146, 1), (5442, 0), (5689, 2), (6340, 0), (6419, 0), (6606, 0), (7290, 2), (7437, 0), (7474, 2), (7502, 2), (7600, 2)]
def m608 := leaf 194039 l608
theorem okM608 : Sound m608 := leafSound (o:=194039) (l:=l608) (by decide +kernel)
def l640 : List (ℕ × ℕ) := [(0, 0), (260, 0), (672, 0), (721, 0), (1307, 1), (1400, 2), (1557, 0), (1785, 0), (1937, 1), (2616, 0), (3169, 1), (3172, 1), (3363, 1), (3921, 1), (4502, 0), (4693, 0), (4763, 1), (5941, 0), (6601, 2), (6809, 0), (8767, 1), (9152, 0), (9383, 1), (10927, 0), (11149, 1), (11655, 1), (11912, 0), (12656, 2), (12824, 0), (13676, 1), (13793, 1), (13802, 1)]
def m640 := leaf 201753 l640
theorem okM640 : Sound m640 := leafSound (o:=201753) (l:=l640) (by decide +kernel)
def l672 : List (ℕ × ℕ) := [(0, 1), (107, 1), (125, 1), (226, 0), (251, 0), (783, 1), (961, 2), (1246, 0), (1355, 1), (1806, 0), (1987, 1), (2107, 1), (2576, 0), (3287, 1), (3901, 1), (4906, 1), (6409, 1), (6521, 1), (7060, 0), (7126, 1), (7296, 0), (7587, 1), (8610, 1), (8714, 0), (9321, 0), (9365, 2), (9531, 1), (9905, 1), (9921, 0), (11311, 1), (11648, 0), (11799, 0)]
def m672 := leaf 215733 l672
theorem okM672 : Sound m672 := leafSound (o:=215733) (l:=l672) (by decide +kernel)
def l704 : List (ℕ × ℕ) := [(0, 1), (155, 0), (231, 2), (362, 0), (479, 0), (593, 0), (663, 1), (1258, 0), (1323, 0), (1482, 0), (1524, 0), (1531, 3), (2528, 0), (2691, 0), (2710, 1), (3743, 1), (3781, 1), (3830, 1), (3906, 2), (4053, 1), (4184, 0), (4306, 1), (4354, 0), (5008, 0), (5055, 1), (5288, 2), (5337, 0), (5603, 3), (5687, 1), (6574, 2), (6616, 0), (6651, 2)]
def m704 := leaf 227646 l704
theorem okM704 : Sound m704 := leafSound (o:=227646) (l:=l704) (by decide +kernel)
def l736 : List (ℕ × ℕ) := [(0, 0), (315, 1), (783, 0), (1703, 0), (1729, 0), (1995, 0), (2424, 0), (2886, 2), (3570, 0), (3611, 3), (4183, 0), (4186, 0), (4496, 1), (5560, 0), (7104, 0), (7391, 0), (7756, 0), (8136, 1), (8238, 1), (8561, 1), (8892, 0), (8960, 1), (9004, 1), (9086, 0), (9246, 1), (9314, 1), (9587, 2), (9935, 2), (10019, 1), (10182, 0), (10448, 0), (10861, 0)]
def m736 := leaf 235550 l736
theorem okM736 : Sound m736 := leafSound (o:=235550) (l:=l736) (by decide +kernel)
def l768 : List (ℕ × ℕ) := [(0, 0), (154, 2), (203, 0), (1640, 1), (1846, 1), (2014, 2), (2263, 0), (2826, 1), (3232, 0), (3453, 0), (3955, 1), (4055, 2), (4202, 2), (4562, 1), (5512, 1), (5876, 0), (5903, 3), (6009, 0), (6226, 1), (7049, 1), (7220, 2), (9049, 2), (9147, 0), (9844, 1), (9901, 0), (10521, 0), (10570, 0), (11041, 0), (11555, 0), (11571, 1), (11951, 0), (12792, 1)]
def m768 := leaf 246530 l768
theorem okM768 : Sound m768 := leafSound (o:=246530) (l:=l768) (by decide +kernel)
def l800 : List (ℕ × ℕ) := [(0, 1), (45, 2), (285, 0), (317, 1), (672, 2), (927, 1), (1020, 0), (1137, 1), (1514, 0), (2733, 2), (2991, 2), (3743, 0), (4177, 0), (4784, 1), (5346, 1), (5358, 1), (5719, 1), (6438, 1), (6590, 0), (7140, 0), (7350, 1), (7588, 1), (7866, 0), (7982, 1), (8641, 1), (9698, 0), (10127, 1), (10458, 1), (10773, 0), (10887, 0), (10946, 1), (11077, 3)]
def m800 := leaf 259893 l800
theorem okM800 : Sound m800 := leafSound (o:=259893) (l:=l800) (by decide +kernel)
def l832 : List (ℕ × ℕ) := [(0, 0), (268, 0), (711, 2), (928, 1), (971, 2), (1041, 0), (1313, 1), (1318, 1), (2128, 1), (2545, 1), (2548, 0), (2592, 2), (3376, 0), (3460, 2), (4079, 0), (4174, 2), (4503, 1), (5422, 0), (6006, 2), (6291, 1), (6839, 2), (7252, 2), (7406, 1), (7665, 1), (7684, 0), (7879, 1), (7901, 1), (7942, 1), (7977, 0), (8017, 0), (8120, 1), (8234, 0)]
def m832 := leaf 271350 l832
theorem okM832 : Sound m832 := leafSound (o:=271350) (l:=l832) (by decide +kernel)
def l864 : List (ℕ × ℕ) := [(0, 1), (64, 0), (778, 1), (876, 1), (1155, 0), (1368, 0), (1438, 0), (1508, 0), (1818, 0), (2413, 0), (2591, 0), (2966, 0), (3080, 2), (3498, 0), (3580, 0), (3648, 3), (3731, 0), (3762, 0), (3878, 1), (4366, 0), (4613, 2), (4662, 1), (5029, 1), (5316, 1), (5593, 1), (5897, 0), (5941, 1), (6228, 2), (6326, 2), (6359, 3), (6399, 1), (6448, 0)]
def m864 := leaf 280356 l864
theorem okM864 : Sound m864 := leafSound (o:=280356) (l:=l864) (by decide +kernel)
def l896 : List (ℕ × ℕ) := [(0, 2), (1661, 2), (2014, 2), (2294, 3), (2970, 1), (3572, 0), (4370, 2), (4433, 0), (5047, 1), (5934, 0), (6176, 2), (7156, 0), (7305, 0), (7329, 1), (7359, 0), (7380, 1), (7424, 1), (7543, 1), (7562, 0), (8178, 2), (8447, 0), (8463, 2), (8773, 1), (8855, 0), (9506, 0), (10008, 1), (10190, 2), (10336, 0), (10679, 0), (10855, 1), (11034, 1), (11186, 1)]
def m896 := leaf 287716 l896
theorem okM896 : Sound m896 := leafSound (o:=287716) (l:=l896) (by decide +kernel)
def l928 : List (ℕ × ℕ) := [(0, 3), (207, 1), (774, 1), (1192, 1), (1453, 1), (1496, 1), (2028, 0), (2403, 1), (2448, 1), (3192, 0), (3556, 0), (3822, 1), (4284, 1), (4398, 0), (4473, 0), (4587, 0), (4821, 0), (5005, 0), (5500, 0), (5513, 0), (5961, 2), (6097, 0), (6335, 0), (6354, 0), (6878, 2), (7502, 0), (7616, 0), (7742, 1), (7856, 2), (7875, 1), (8094, 1), (8369, 0)]
def m928 := leaf 298937 l928
theorem okM928 : Sound m928 := leafSound (o:=298937) (l:=l928) (by decide +kernel)
def l960 : List (ℕ × ℕ) := [(0, 1), (13, 1), (520, 0), (889, 0), (949, 1), (1099, 0), (1775, 2), (2008, 0), (2211, 1), (2242, 2), (2295, 0), (2711, 1), (2914, 0), (3072, 1), (3397, 2), (3555, 0), (3954, 0), (4687, 0), (4690, 1), (4788, 0), (5005, 1), (5270, 1), (5518, 2), (5854, 0), (6136, 1), (6764, 0), (7037, 1), (7151, 0), (7436, 2), (7450, 1), (7464, 1), (8259, 1)]
def m960 := leaf 308343 l960
theorem okM960 : Sound m960 := leafSound (o:=308343) (l:=l960) (by decide +kernel)
def l992 : List (ℕ × ℕ) := [(0, 0), (93, 1), (196, 1), (209, 1), (804, 0), (858, 1), (1070, 1), (1824, 2), (1836, 0), (2305, 2), (2340, 0), (2405, 0), (2715, 1), (3198, 1), (3488, 0), (3689, 0), (4718, 0), (4808, 1), (4864, 2), (4976, 3), (5028, 1), (5711, 0), (6176, 2), (6572, 1), (6955, 3), (7226, 2), (7296, 3), (7427, 1), (8512, 2), (8892, 0), (9734, 0), (9848, 0)]
def m992 := leaf 317212 l992
theorem okM992 : Sound m992 := leafSound (o:=317212) (l:=l992) (by decide +kernel)
def group0 := (((((m0 ||| m32) ||| (m64 ||| m96)) ||| ((m128 ||| m160) ||| (m192 ||| m224))) ||| (((m256 ||| m288) ||| (m320 ||| m352)) ||| ((m384 ||| m416) ||| (m448 ||| m480)))) ||| ((((m512 ||| m544) ||| (m576 ||| m608)) ||| ((m640 ||| m672) ||| (m704 ||| m736))) ||| (((m768 ||| m800) ||| (m832 ||| m864)) ||| ((m896 ||| m928) ||| (m960 ||| m992)))))
theorem okgroup0 : Sound group0 := (merge (merge (merge (merge (merge okM0 okM32) (merge okM64 okM96)) (merge (merge okM128 okM160) (merge okM192 okM224))) (merge (merge (merge okM256 okM288) (merge okM320 okM352)) (merge (merge okM384 okM416) (merge okM448 okM480)))) (merge (merge (merge (merge okM512 okM544) (merge okM576 okM608)) (merge (merge okM640 okM672) (merge okM704 okM736))) (merge (merge (merge okM768 okM800) (merge okM832 okM864)) (merge (merge okM896 okM928) (merge okM960 okM992)))))
end Chains

namespace Chains
def l1024 : List (ℕ × ℕ) := [(0, 1), (369, 0), (597, 2), (938, 0), (1470, 2), (1512, 0), (1664, 1), (2002, 1), (2081, 2), (2914, 1), (3230, 2), (3292, 1), (3446, 0), (3488, 2), (3545, 0), (3862, 1), (3922, 1), (3927, 0), (4503, 2), (5154, 0), (5252, 1), (5642, 1), (7399, 1), (8181, 0), (8739, 0), (8753, 1), (9011, 0), (9035, 1), (9285, 2), (9700, 1), (10145, 1), (10362, 0)]
def m1024 := leaf 327142 l1024
theorem okM1024 : Sound m1024 := leafSound (o:=327142) (l:=l1024) (by decide +kernel)
def l1056 : List (ℕ × ℕ) := [(0, 2), (179, 0), (315, 1), (543, 0), (809, 0), (812, 0), (1140, 0), (1168, 1), (1379, 0), (1444, 0), (2177, 1), (2237, 1), (2576, 0), (2744, 2), (2888, 0), (2921, 0), (3469, 1), (3630, 0), (4552, 0), (4650, 0), (4664, 2), (5084, 2), (5215, 3), (5301, 0), (5453, 1), (6278, 1), (6593, 0), (6694, 2), (6792, 2), (6944, 0), (7345, 1), (7497, 1)]
def m1056 := leaf 337610 l1056
theorem okM1056 : Sound m1056 := leafSound (o:=337610) (l:=l1056) (by decide +kernel)
def l1088 : List (ℕ × ℕ) := [(0, 1), (195, 0), (462, 0), (686, 0), (730, 0), (784, 0), (877, 2), (1164, 1), (1826, 1), (2228, 0), (2704, 0), (2977, 1), (3042, 0), (3434, 0), (3737, 0), (4202, 1), (4269, 2), (4603, 0), (4850, 2), (5532, 2), (5873, 0), (6006, 1), (6297, 0), (6386, 0), (6843, 2), (6948, 0), (7051, 1), (7144, 2), (7347, 1), (7462, 0), (7622, 1), (7690, 1)]
def m1088 := leaf 345653 l1088
theorem okM1088 : Sound m1088 := leafSound (o:=345653) (l:=l1088) (by decide +kernel)
def l1120 : List (ℕ × ℕ) := [(0, 2), (663, 0), (942, 0), (961, 0), (991, 1), (1885, 1), (2286, 2), (2492, 0), (2720, 2), (2777, 0), (2910, 0), (3526, 1), (3572, 1), (3665, 2), (3724, 2), (3743, 3), (4064, 0), (4181, 1), (4743, 2), (5931, 0), (6081, 1), (6083, 1), (6262, 0), (6344, 0), (7264, 0), (7954, 0), (8059, 0), (8106, 1), (8157, 2), (8276, 0), (8342, 0), (8458, 1)]
def m1120 := leaf 353369 l1120
theorem okM1120 : Sound m1120 := leafSound (o:=353369) (l:=l1120) (by decide +kernel)
def l1152 : List (ℕ × ℕ) := [(0, 0), (51, 1), (467, 1), (695, 0), (779, 0), (1234, 2), (1767, 0), (1976, 0), (2177, 0), (2236, 2), (2250, 0), (2271, 2), (2336, 0), (2537, 0), (2557, 2), (2754, 0), (2996, 1), (3311, 0), (3325, 0), (3355, 0), (3769, 1), (4560, 1), (4578, 0), (4777, 1), (4926, 1), (5344, 0), (5460, 1), (5574, 1), (6125, 2), (6202, 1), (6541, 0), (6636, 0)]
def m1152 := leaf 361855 l1152
theorem okM1152 : Sound m1152 := leafSound (o:=361855) (l:=l1152) (by decide +kernel)
def l1184 : List (ℕ × ℕ) := [(0, 0), (532, 1), (1183, 1), (1503, 0), (1865, 0), (2793, 2), (2912, 1), (3325, 1), (3708, 1), (3960, 0), (4004, 0), (5537, 0), (5694, 0), (5733, 0), (6056, 0), (6107, 1), (6221, 1), (6574, 0), (6655, 1), (7397, 1), (7491, 1), (7530, 1), (7925, 1), (8032, 1), (8102, 1), (8279, 2), (8982, 0), (9122, 2), (9164, 0), (9576, 0), (9584, 1), (9899, 1)]
def m1184 := leaf 368605 l1184
theorem okM1184 : Sound m1184 := leafSound (o:=368605) (l:=l1184) (by decide +kernel)
def l1216 : List (ℕ × ℕ) := [(0, 1), (91, 0), (130, 1), (320, 1), (558, 0), (564, 0), (585, 0), (616, 0), (768, 1), (1612, 0), (1972, 0), (2238, 0), (2790, 0), (2907, 2), (3199, 0), (3759, 0), (4291, 1), (4391, 1), (4898, 0), (5290, 1), (5355, 1), (5392, 0), (5754, 2), (5917, 0), (6304, 1), (6384, 1), (6498, 1), (6745, 1), (6878, 0), (6937, 0), (7653, 2), (7835, 1)]
def m1216 := leaf 378548 l1216
theorem okM1216 : Sound m1216 := leafSound (o:=378548) (l:=l1216) (by decide +kernel)
def l1248 : List (ℕ × ℕ) := [(0, 1), (1775, 2), (1820, 1), (1918, 2), (2561, 1), (3439, 1), (3542, 0), (3878, 1), (3892, 0), (5165, 2), (5411, 1), (5632, 0), (5681, 0), (6118, 1), (6169, 0), (6386, 0), (6932, 0), (7095, 0), (7293, 0), (7637, 0), (7730, 1), (7860, 0), (8234, 1), (8679, 0), (8759, 0), (9025, 1), (9877, 1), (10254, 2), (10371, 2), (10392, 0), (10509, 1), (11274, 1)]
def m1248 := leaf 387744 l1248
theorem okM1248 : Sound m1248 := leafSound (o:=387744) (l:=l1248) (by decide +kernel)
def l1280 : List (ℕ × ℕ) := [(0, 0), (630, 2), (993, 1), (1612, 0), (1617, 0), (1834, 1), (2025, 0), (2043, 0), (2342, 2), (2720, 0), (2746, 0), (2891, 0), (3387, 2), (3450, 0), (4202, 1), (4375, 1), (4505, 0), (4654, 1), (4837, 2), (5597, 1), (5735, 0), (5957, 0), (6204, 0), (6479, 1), (6633, 1), (7426, 0), (7751, 0), (7755, 0), (7945, 0), (8246, 1), (8362, 1), (8547, 0)]
def m1280 := leaf 399616 l1280
theorem okM1280 : Sound m1280 := leafSound (o:=399616) (l:=l1280) (by decide +kernel)
def l1312 : List (ℕ × ℕ) := [(0, 0), (16, 0), (21, 1), (151, 1), (216, 1), (331, 1), (737, 1), (1845, 1), (2065, 1), (2375, 1), (2923, 0), (2928, 0), (3080, 1), (3129, 0), (3243, 0), (3574, 0), (3623, 0), (3873, 2), (3922, 0), (4193, 2), (4351, 0), (4405, 2), (5336, 2), (5390, 0), (5506, 1), (5987, 2), (6012, 2), (6087, 1), (6278, 0), (6500, 0), (7195, 2), (7361, 0)]
def m1312 := leaf 408359 l1312
theorem okM1312 : Sound m1312 := leafSound (o:=408359) (l:=l1312) (by decide +kernel)
def l1344 : List (ℕ × ℕ) := [(0, 0), (133, 0), (483, 0), (749, 1), (863, 1), (1078, 3), (1889, 1), (2158, 0), (3033, 0), (3420, 0), (3586, 1), (3605, 1), (3667, 0), (3679, 2), (3814, 0), (3850, 1), (4435, 0), (4566, 1), (4743, 1), (4783, 0), (4948, 1), (5364, 2), (5616, 1), (6404, 3), (6449, 0), (6776, 1), (6955, 1), (7210, 0), (7476, 2), (7557, 0), (7606, 0), (8189, 2)]
def m1344 := leaf 416479 l1344
theorem okM1344 : Sound m1344 := leafSound (o:=416479) (l:=l1344) (by decide +kernel)
def l1376 : List (ℕ × ℕ) := [(0, 0), (152, 1), (334, 0), (457, 0), (828, 1), (1027, 1), (1596, 0), (1748, 0), (1901, 0), (2042, 1), (2193, 1), (2273, 0), (2807, 1), (3526, 1), (3535, 3), (3724, 1), (4275, 1), (4447, 1), (4884, 1), (5899, 0), (6069, 0), (6328, 1), (6561, 1), (6928, 1), (7555, 0), (7581, 0), (7858, 1), (7875, 1), (8258, 2), (8486, 2), (8607, 0), (8684, 0)]
def m1376 := leaf 426036 l1376
theorem okM1376 : Sound m1376 := leafSound (o:=426036) (l:=l1376) (by decide +kernel)
def l1408 : List (ℕ × ℕ) := [(0, 0), (78, 2), (171, 2), (197, 0), (246, 2), (292, 0), (507, 0), (1261, 0), (1839, 1), (2002, 1), (3629, 1), (3762, 0), (3865, 0), (4005, 1), (4408, 0), (4516, 0), (4632, 0), (4842, 2), (5043, 1), (5498, 0), (5528, 0), (5612, 1), (5859, 0), (6399, 0), (6552, 1), (6877, 0), (7409, 0), (7817, 1), (7866, 0), (8492, 0), (9177, 1), (9385, 0)]
def m1408 := leaf 434769 l1408
theorem okM1408 : Sound m1408 := leafSound (o:=434769) (l:=l1408) (by decide +kernel)
def l1440 : List (ℕ × ℕ) := [(0, 0), (287, 0), (727, 0), (933, 0), (1196, 0), (1197, 1), (1427, 1), (1677, 0), (1873, 0), (1922, 0), (2375, 1), (2690, 1), (3210, 0), (3439, 0), (3520, 0), (4038, 0), (4521, 0), (5103, 1), (5110, 1), (5121, 0), (5149, 0), (5263, 1), (5532, 2), (5984, 0), (7293, 0), (7800, 1), (7839, 1), (8295, 1), (8446, 0), (8952, 0), (9177, 1), (9282, 1)]
def m1440 := leaf 444836 l1440
theorem okM1440 : Sound m1440 := leafSound (o:=444836) (l:=l1440) (by decide +kernel)
def l1472 : List (ℕ × ℕ) := [(0, 2), (203, 1), (398, 2), (529, 0), (702, 1), (947, 0), (1402, 0), (1584, 1), (1729, 1), (3077, 1), (3534, 3), (3745, 0), (3759, 1), (3775, 0), (3875, 0), (4092, 2), (4326, 0), (4822, 1), (5081, 0), (5525, 1), (5637, 1), (5732, 0), (5756, 3), (6019, 1), (6918, 1), (7070, 1), (7081, 0), (7350, 0), (7657, 0), (7938, 0), (7944, 1), (8302, 0)]
def m1472 := leaf 454377 l1472
theorem okM1472 : Sound m1472 := leafSound (o:=454377) (l:=l1472) (by decide +kernel)
def l1504 : List (ℕ × ℕ) := [(0, 0), (70, 0), (724, 0), (912, 1), (938, 0), (1375, 0), (1470, 0), (1571, 2), (1669, 1), (1690, 1), (2868, 2), (3300, 0), (3325, 0), (3547, 1), (4256, 1), (4548, 0), (4961, 0), (4966, 1), (5010, 1), (5222, 1), (5651, 1), (6058, 1), (6289, 1), (6307, 2), (6505, 1), (7138, 1), (7409, 1), (7448, 0), (7467, 0), (7626, 0), (7784, 0), (8221, 3)]
def m1504 := leaf 463516 l1504
theorem okM1504 : Sound m1504 := leafSound (o:=463516) (l:=l1504) (by decide +kernel)
def l1536 : List (ℕ × ℕ) := [(0, 0), (703, 0), (716, 2), (926, 1), (1083, 2), (1134, 1), (1319, 1), (2149, 0), (2331, 2), (2592, 1), (2977, 1), (3034, 1), (5687, 2), (5714, 1), (6074, 2), (6151, 0), (6764, 1), (7035, 1), (7378, 1), (7404, 1), (7415, 1), (7450, 0), (8647, 1), (8697, 2), (8729, 0), (9182, 0), (9448, 0), (9961, 2), (9977, 0), (9978, 1), (9999, 0), (10132, 1)]
def m1536 := leaf 472364 l1536
theorem okM1536 : Sound m1536 := leafSound (o:=472364) (l:=l1536) (by decide +kernel)
def l1568 : List (ℕ × ℕ) := [(0, 1), (65, 0), (201, 0), (331, 1), (542, 1), (651, 0), (987, 0), (1550, 0), (1715, 1), (1956, 1), (2002, 2), (2242, 1), (3069, 0), (3199, 1), (3509, 0), (3824, 1), (4399, 0), (4513, 0), (4643, 1), (4692, 0), (4888, 0), (5490, 0), (5957, 1), (6321, 0), (6345, 0), (6489, 0), (6725, 0), (7322, 1), (8501, 1), (8921, 0), (8949, 1), (9261, 1)]
def m1568 := leaf 482752 l1568
theorem okM1568 : Sound m1568 := leafSound (o:=482752) (l:=l1568) (by decide +kernel)
def l1600 : List (ℕ × ℕ) := [(0, 0), (49, 1), (2083, 0), (2734, 1), (2854, 1), (2994, 0), (3369, 1), (3689, 1), (4268, 2), (5294, 0), (5684, 1), (6078, 0), (6433, 1), (7427, 1), (7473, 1), (7511, 2), (8174, 2), (8486, 0), (8580, 0), (9674, 1), (9753, 0), (9956, 3), (10169, 0), (10323, 0), (10404, 1), (10869, 0), (11183, 0), (12052, 1), (13610, 1), (13795, 0), (14576, 0), (14723, 0)]
def m1600 := leaf 492088 l1600
theorem okM1600 : Sound m1600 := leafSound (o:=492088) (l:=l1600) (by decide +kernel)
def l1632 : List (ℕ × ℕ) := [(0, 2), (176, 0), (222, 1), (469, 0), (549, 0), (831, 0), (1195, 1), (1743, 0), (1963, 0), (2014, 0), (2598, 1), (2730, 0), (2913, 1), (4044, 1), (4063, 1), (4254, 1), (4291, 1), (4383, 0), (4424, 0), (4476, 3), (4761, 1), (6200, 0), (6357, 2), (6403, 0), (6718, 0), (6965, 1), (7098, 0), (7112, 1), (7320, 1), (7334, 2), (7434, 0), (7687, 0)]
def m1632 := leaf 507142 l1632
theorem okM1632 : Sound m1632 := leafSound (o:=507142) (l:=l1632) (by decide +kernel)
def l1664 : List (ℕ × ℕ) := [(0, 3), (318, 0), (822, 0), (910, 0), (1316, 0), (1393, 2), (1512, 0), (1745, 0), (2551, 1), (2747, 0), (3057, 1), (3059, 0), (3475, 0), (4478, 0), (4783, 2), (5173, 1), (5336, 1), (5687, 1), (5787, 0), (6123, 1), (6284, 1), (6389, 1), (6477, 1), (7320, 0), (7955, 1), (7997, 1), (8167, 1), (8466, 1), (9296, 0), (9324, 2), (9924, 1), (10314, 0)]
def m1664 := leaf 514875 l1664
theorem okM1664 : Sound m1664 := leafSound (o:=514875) (l:=l1664) (by decide +kernel)
def l1696 : List (ℕ × ℕ) := [(0, 0), (56, 0), (159, 0), (287, 3), (550, 1), (586, 2), (1199, 1), (1376, 0), (1402, 0), (1460, 1), (1832, 2), (2097, 1), (2345, 1), (2483, 1), (2524, 0), (2735, 0), (2751, 1), (2833, 2), (2849, 0), (2903, 2), (3040, 0), (3808, 2), (3875, 0), (4125, 1), (4358, 1), (4366, 1), (4386, 1), (4991, 0), (4993, 1), (5257, 1), (6304, 1), (6734, 0)]
def m1696 := leaf 525380 l1696
theorem okM1696 : Sound m1696 := leafSound (o:=525380) (l:=l1696) (by decide +kernel)
def l1728 : List (ℕ × ℕ) := [(0, 1), (133, 2), (479, 1), (665, 1), (1064, 1), (1398, 1), (1732, 0), (2052, 1), (2772, 1), (2780, 0), (3899, 2), (4788, 0), (5470, 0), (5948, 2), (6084, 0), (6420, 0), (6434, 0), (6784, 0), (7126, 0), (7294, 2), (7430, 0), (7528, 1), (7547, 0), (7619, 0), (8125, 2), (8174, 1), (8776, 2), (9009, 1), (9861, 1), (10505, 1), (10633, 0), (11385, 0)]
def m1728 := leaf 532349 l1728
theorem okM1728 : Sound m1728 := leafSound (o:=532349) (l:=l1728) (by decide +kernel)
def l1760 : List (ℕ × ℕ) := [(0, 0), (173, 0), (182, 0), (325, 1), (1314, 0), (1443, 2), (1601, 0), (1911, 1), (1960, 0), (2082, 0), (2714, 0), (3045, 0), (3134, 1), (4096, 1), (4427, 1), (4438, 1), (4760, 1), (5605, 0), (5607, 0), (5773, 2), (5944, 0), (5990, 0), (6289, 2), (6422, 1), (6975, 1), (7168, 0), (7869, 0), (8232, 1), (8625, 1), (8737, 0), (9861, 1), (9871, 1)]
def m1760 := leaf 543864 l1760
theorem okM1760 : Sound m1760 := leafSound (o:=543864) (l:=l1760) (by decide +kernel)
def l1792 : List (ℕ × ℕ) := [(0, 1), (160, 0), (1395, 1), (1420, 1), (2771, 0), (2807, 0), (3086, 0), (3220, 0), (4867, 2), (5448, 0), (5690, 0), (6024, 0), (6194, 0), (6230, 0), (6930, 0), (7006, 2), (7760, 1), (7874, 1), (8108, 0), (8225, 0), (8388, 1), (8490, 1), (8703, 1), (8855, 1), (9015, 0), (9025, 0), (9064, 2), (9139, 2), (9769, 1), (9837, 1), (10353, 0), (10374, 0)]
def m1792 := leaf 553784 l1792
theorem okM1792 : Sound m1792 := leafSound (o:=553784) (l:=l1792) (by decide +kernel)
def l1824 : List (ℕ × ℕ) := [(0, 0), (7, 0), (501, 0), (531, 0), (532, 2), (664, 0), (870, 1), (1196, 2), (1232, 1), (1351, 2), (1805, 0), (2048, 0), (2051, 1), (2211, 0), (2288, 0), (2415, 1), (2928, 2), (3056, 1), (3135, 0), (3257, 1), (3835, 0), (4587, 0), (4771, 2), (4890, 0), (5357, 1), (5411, 1), (5683, 1), (5840, 1), (6264, 2), (6696, 1), (7140, 0), (7228, 1)]
def m1824 := leaf 564368 l1824
theorem okM1824 : Sound m1824 := leafSound (o:=564368) (l:=l1824) (by decide +kernel)
def l1856 : List (ℕ × ℕ) := [(0, 1), (108, 2), (952, 1), (1186, 1), (1291, 2), (1300, 0), (1622, 0), (1641, 0), (2002, 1), (2030, 0), (2098, 0), (2263, 0), (3143, 0), (3229, 0), (3439, 1), (3498, 0), (3913, 2), (4193, 1), (4823, 1), (5089, 1), (5164, 2), (5213, 1), (5308, 0), (6305, 0), (6345, 1), (6487, 0), (6877, 1), (7086, 0), (7360, 1), (7961, 0), (8577, 0), (8661, 1)]
def m1856 := leaf 571645 l1856
theorem okM1856 : Sound m1856 := leafSound (o:=571645) (l:=l1856) (by decide +kernel)
def l1888 : List (ℕ × ℕ) := [(0, 0), (117, 2), (196, 0), (1057, 0), (1144, 0), (1274, 0), (1692, 0), (1702, 0), (1811, 0), (2490, 1), (2976, 0), (3589, 0), (3955, 1), (4544, 3), (4704, 1), (4849, 0), (4903, 0), (5684, 1), (5720, 2), (5909, 1), (6396, 1), (6406, 0), (6919, 1), (7544, 0), (7644, 0), (8132, 1), (8618, 1), (8722, 0), (9843, 3), (10543, 1), (10804, 0), (10904, 0)]
def m1888 := leaf 580761 l1888
theorem okM1888 : Sound m1888 := leafSound (o:=580761) (l:=l1888) (by decide +kernel)
def l1920 : List (ℕ × ℕ) := [(0, 2), (1092, 1), (1124, 1), (1441, 0), (1784, 0), (2258, 1), (3035, 0), (3789, 1), (5735, 2), (6061, 0), (6202, 0), (6526, 3), (6892, 1), (6957, 0), (7000, 1), (7009, 0), (7114, 1), (7445, 0), (8057, 1), (8192, 0), (8654, 0), (8721, 2), (8868, 1), (9636, 2), (9935, 1), (10705, 0), (10933, 1), (11398, 0), (11797, 1), (11914, 0), (11960, 0), (12131, 3)]
def m1920 := leaf 591955 l1920
theorem okM1920 : Sound m1920 := leafSound (o:=591955) (l:=l1920) (by decide +kernel)
def l1952 : List (ℕ × ℕ) := [(0, 0), (24, 0), (64, 1), (89, 0), (103, 0), (159, 0), (425, 1), (789, 1), (1652, 1), (1653, 1), (2128, 1), (2614, 0), (3507, 0), (4264, 0), (4704, 1), (5941, 0), (6307, 1), (6357, 0), (6441, 1), (6541, 0), (6693, 1), (6886, 2), (7295, 0), (7455, 0), (7605, 1), (7866, 0), (7936, 0), (8596, 1), (8788, 0), (8827, 1), (9271, 3), (9850, 1)]
def m1952 := leaf 604162 l1952
theorem okM1952 : Sound m1952 := leafSound (o:=604162) (l:=l1952) (by decide +kernel)
def l1984 : List (ℕ × ℕ) := [(0, 1), (35, 1), (532, 1), (588, 0), (700, 0), (1243, 2), (1346, 0), (1736, 0), (2314, 0), (3180, 1), (3227, 1), (3864, 1), (4157, 2), (4510, 1), (6106, 0), (6342, 0), (7133, 1), (7238, 0), (7982, 0), (7998, 1), (8215, 0), (8264, 1), (8395, 2), (8614, 2), (8729, 0), (8938, 2), (9165, 2), (9307, 2), (9641, 1), (9792, 2), (9844, 1), (10381, 1)]
def m1984 := leaf 614110 l1984
theorem okM1984 : Sound m1984 := leafSound (o:=614110) (l:=l1984) (by decide +kernel)
def l2016 : List (ℕ × ℕ) := [(0, 1), (247, 0), (553, 2), (702, 2), (966, 0), (1785, 1), (2076, 1), (2695, 1), (2774, 1), (3463, 1), (3544, 1), (4316, 1), (6337, 0), (6690, 1), (6783, 0), (6851, 0), (7173, 1), (7998, 1), (8276, 2), (8313, 0), (8927, 0), (9408, 1), (9896, 3), (10442, 0), (10612, 0), (11041, 0), (11069, 1), (11289, 0), (11291, 0), (11872, 1), (11904, 0), (11986, 0)]
def m2016 := leaf 624500 l2016
theorem okM2016 : Sound m2016 := leafSound (o:=624500) (l:=l2016) (by decide +kernel)
def group1024 := (((((m1024 ||| m1056) ||| (m1088 ||| m1120)) ||| ((m1152 ||| m1184) ||| (m1216 ||| m1248))) ||| (((m1280 ||| m1312) ||| (m1344 ||| m1376)) ||| ((m1408 ||| m1440) ||| (m1472 ||| m1504)))) ||| ((((m1536 ||| m1568) ||| (m1600 ||| m1632)) ||| ((m1664 ||| m1696) ||| (m1728 ||| m1760))) ||| (((m1792 ||| m1824) ||| (m1856 ||| m1888)) ||| ((m1920 ||| m1952) ||| (m1984 ||| m2016)))))
theorem okgroup1024 : Sound group1024 := (merge (merge (merge (merge (merge okM1024 okM1056) (merge okM1088 okM1120)) (merge (merge okM1152 okM1184) (merge okM1216 okM1248))) (merge (merge (merge okM1280 okM1312) (merge okM1344 okM1376)) (merge (merge okM1408 okM1440) (merge okM1472 okM1504)))) (merge (merge (merge (merge okM1536 okM1568) (merge okM1600 okM1632)) (merge (merge okM1664 okM1696) (merge okM1728 okM1760))) (merge (merge (merge okM1792 okM1824) (merge okM1856 okM1888)) (merge (merge okM1920 okM1952) (merge okM1984 okM2016)))))
end Chains

namespace Chains
def l2048 : List (ℕ × ℕ) := [(0, 1), (552, 0), (711, 0), (790, 1), (1045, 1), (1420, 2), (1526, 2), (2071, 1), (2387, 0), (2405, 1), (3315, 2), (3611, 2), (4321, 1), (5009, 1), (5632, 2), (5795, 0), (5936, 1), (6145, 2), (6659, 3), (6726, 1), (6727, 0), (7228, 1), (7739, 1), (7856, 1), (9170, 0), (9305, 4), (9702, 0), (9715, 2), (10198, 2), (10369, 0), (10950, 1), (10994, 0)]
def m2048 := leaf 636993 l2048
theorem okM2048 : Sound m2048 := leafSound (o:=636993) (l:=l2048) (by decide +kernel)
def l2080 : List (ℕ × ℕ) := [(0, 1), (182, 0), (476, 1), (517, 2), (595, 1), (1217, 1), (1315, 0), (1334, 1), (1444, 0), (1656, 1), (2547, 0), (3290, 2), (3364, 0), (3380, 1), (3614, 1), (5343, 1), (5495, 1), (5891, 1), (6255, 0), (6290, 1), (6586, 1), (6941, 1), (7055, 0), (7125, 2), (7454, 0), (7471, 1), (7756, 1), (8738, 2), (8770, 1), (8784, 0), (9368, 0), (9669, 0)]
def m2080 := leaf 648116 l2080
theorem okM2080 : Sound m2080 := leafSound (o:=648116) (l:=l2080) (by decide +kernel)
def l2112 : List (ℕ × ℕ) := [(0, 0), (947, 0), (1216, 0), (1232, 2), (1276, 1), (1862, 2), (2418, 0), (2511, 2), (3400, 0), (3474, 3), (3552, 1), (3761, 1), (4277, 1), (4394, 0), (4538, 1), (5008, 1), (5019, 0), (5189, 1), (5969, 1), (5995, 1), (6004, 2), (6083, 2), (7124, 2), (7268, 2), (7724, 1), (8930, 0), (9201, 1), (9359, 0), (9478, 1), (10547, 0), (10594, 0), (10699, 0)]
def m2112 := leaf 657864 l2112
theorem okM2112 : Sound m2112 := leafSound (o:=657864) (l:=l2112) (by decide +kernel)
def l2144 : List (ℕ × ℕ) := [(0, 1), (93, 2), (562, 1), (950, 1), (1523, 0), (1722, 1), (1911, 1), (2368, 1), (2823, 0), (2861, 1), (3288, 1), (3526, 1), (3589, 0), (4946, 0), (4995, 1), (5231, 0), (5383, 1), (5758, 0), (5894, 0), (6262, 0), (6675, 1), (6843, 1), (6879, 0), (7023, 0), (7413, 0), (7565, 1), (7866, 0), (7959, 0), (8062, 1), (8225, 0), (8491, 1), (8836, 1)]
def m2144 := leaf 669510 l2144
theorem okM2144 : Sound m2144 := leafSound (o:=669510) (l:=l2144) (by decide +kernel)
def l2176 : List (ℕ × ℕ) := [(0, 1), (341, 1), (353, 1), (782, 0), (966, 1), (1444, 1), (1482, 0), (2467, 0), (2564, 0), (3384, 2), (3400, 0), (3463, 2), (3601, 1), (3734, 1), (3773, 0), (3892, 0), (4084, 0), (4424, 2), (4921, 0), (5873, 1), (5908, 1), (6137, 1), (6842, 1), (7206, 1), (7507, 3), (7527, 1), (7586, 0), (8636, 1), (8713, 0), (9201, 0), (9777, 0), (10314, 1)]
def m2176 := leaf 678479 l2176
theorem okM2176 : Sound m2176 := leafSound (o:=678479) (l:=l2176) (by decide +kernel)
def l2208 : List (ℕ × ℕ) := [(0, 0), (532, 0), (534, 0), (1159, 0), (1343, 0), (1449, 0), (1560, 1), (1666, 0), (1691, 1), (1770, 0), (2058, 1), (3061, 1), (4074, 1), (4148, 1), (4498, 1), (5060, 0), (5187, 0), (5417, 1), (5474, 0), (5931, 2), (6561, 1), (6696, 0), (7112, 1), (7195, 0), (7377, 0), (7475, 2), (7739, 1), (8259, 0), (8645, 1), (8659, 0), (9008, 2), (9923, 0)]
def m2208 := leaf 689192 l2208
theorem okM2208 : Sound m2208 := leafSound (o:=689192) (l:=l2208) (by decide +kernel)
def l2240 : List (ℕ × ℕ) := [(0, 0), (128, 1), (543, 1), (546, 0), (845, 1), (1127, 0), (1132, 1), (1659, 0), (1729, 1), (1908, 0), (2324, 0), (2520, 0), (2718, 0), (2851, 2), (3339, 0), (3896, 2), (4029, 3), (4134, 1), (4359, 0), (4382, 3), (4522, 1), (4940, 0), (5301, 1), (5511, 0), (5695, 0), (5847, 2), (6498, 2), (8594, 0), (8733, 1), (8771, 0), (9007, 0), (9172, 1)]
def m2240 := leaf 699883 l2240
theorem okM2240 : Sound m2240 := leafSound (o:=699883) (l:=l2240) (by decide +kernel)
def l2272 : List (ℕ × ℕ) := [(0, 0), (1202, 1), (1318, 3), (1473, 1), (1615, 1), (1666, 0), (1736, 0), (2331, 0), (2345, 0), (2798, 2), (2863, 1), (2879, 0), (3286, 0), (3439, 1), (3780, 1), (3965, 0), (4084, 0), (4608, 0), (4921, 0), (5206, 1), (5213, 1), (5707, 1), (7040, 0), (7670, 0), (8169, 0), (8181, 0), (8213, 0), (8349, 0), (9182, 2), (9261, 2), (9812, 0), (10729, 0)]
def m2272 := leaf 709783 l2272
theorem okM2272 : Sound m2272 := leafSound (o:=709783) (l:=l2272) (by decide +kernel)
def l2304 : List (ℕ × ℕ) := [(0, 1), (120, 0), (393, 1), (500, 1), (1669, 0), (1767, 0), (1933, 0), (2122, 0), (2486, 1), (2693, 0), (3643, 0), (3958, 0), (4452, 0), (4894, 2), (5108, 0), (5421, 1), (5771, 0), (6503, 0), (6751, 0), (7103, 2), (7936, 0), (8092, 0), (8195, 0), (8398, 0), (8645, 0), (9611, 1), (10298, 0), (10393, 1), (10855, 2), (10949, 2), (10988, 1), (11037, 0)]
def m2304 := leaf 720873 l2304
theorem okM2304 : Sound m2304 := leafSound (o:=720873) (l:=l2304) (by decide +kernel)
def l2336 : List (ℕ × ℕ) := [(0, 0), (1671, 1), (1677, 0), (1937, 1), (1948, 0), (2226, 1), (2562, 1), (2576, 1), (3707, 3), (3715, 0), (4291, 0), (4405, 1), (4918, 1), (5667, 2), (6109, 0), (6370, 1), (7334, 1), (7621, 1), (7933, 2), (8509, 1), (8517, 0), (8808, 0), (8878, 0), (9098, 1), (10206, 1), (10336, 0), (10623, 0), (11074, 1), (11837, 1), (11912, 2), (12404, 1), (12588, 1)]
def m2336 := leaf 731964 l2336
theorem okM2336 : Sound m2336 := leafSound (o:=731964) (l:=l2336) (by decide +kernel)
def l2368 : List (ℕ × ℕ) := [(0, 1), (63, 0), (646, 0), (677, 2), (961, 1), (1208, 1), (1271, 0), (1404, 0), (1551, 1), (1577, 0), (2620, 1), (2984, 0), (3836, 0), (3857, 1), (4534, 1), (4545, 0), (4849, 2), (6368, 0), (6382, 1), (6447, 0), (6575, 0), (6578, 1), (6748, 0), (7028, 1), (7394, 0), (7980, 0), (8087, 0), (8190, 2), (8383, 0), (8486, 1), (8941, 1), (9189, 2)]
def m2368 := leaf 744655 l2368
theorem okM2368 : Sound m2368 := leafSound (o:=744655) (l:=l2368) (by decide +kernel)
def l2400 : List (ℕ × ℕ) := [(0, 1), (247, 3), (282, 0), (412, 1), (760, 0), (952, 1), (1383, 1), (1742, 1), (2060, 1), (2326, 0), (2713, 0), (2904, 1), (3436, 0), (3485, 0), (3623, 2), (4136, 1), (4139, 3), (4472, 0), (5023, 1), (5053, 1), (5849, 0), (5968, 0), (5973, 1), (6278, 1), (6505, 0), (6633, 1), (6943, 0), (8299, 0), (8400, 0), (8701, 0), (9363, 0), (9538, 0)]
def m2400 := leaf 753893 l2400
theorem okM2400 : Sound m2400 := leafSound (o:=753893) (l:=l2400) (by decide +kernel)
def l2432 : List (ℕ × ℕ) := [(0, 0), (49, 0), (144, 1), (1463, 0), (2175, 0), (2356, 2), (2919, 1), (2984, 0), (3421, 1), (3654, 1), (3885, 0), (4265, 2), (4492, 1), (4739, 1), (4743, 0), (4891, 1), (4960, 2), (5464, 0), (5670, 0), (6335, 0), (6396, 1), (7011, 1), (7074, 0), (7345, 0), (7448, 1), (7763, 3), (7866, 1), (8087, 1), (8398, 1), (8607, 0), (9305, 1), (9930, 1)]
def m2432 := leaf 763723 l2432
theorem okM2432 : Sound m2432 := leafSound (o:=763723) (l:=l2432) (by decide +kernel)
def l2464 : List (ℕ × ℕ) := [(0, 0), (646, 0), (1118, 1), (1753, 0), (1766, 0), (2144, 1), (2399, 1), (2413, 2), (3159, 0), (3202, 1), (3211, 1), (3286, 1), (3306, 0), (3601, 2), (3911, 1), (4030, 0), (4389, 0), (4538, 2), (5225, 0), (5833, 0), (6023, 0), (6104, 0), (6212, 2), (7656, 0), (7770, 0), (8186, 2), (8568, 0), (8626, 1), (10111, 1), (10157, 1), (10775, 1), (11049, 0)]
def m2464 := leaf 773840 l2464
theorem okM2464 : Sound m2464 := leafSound (o:=773840) (l:=l2464) (by decide +kernel)
def l2496 : List (ℕ × ℕ) := [(0, 1), (370, 1), (525, 0), (616, 0), (951, 1), (1140, 0), (1952, 0), (2254, 1), (2349, 1), (2463, 0), (3098, 2), (3135, 1), (3719, 0), (4932, 0), (5201, 1), (5739, 2), (6279, 1), (6642, 1), (6829, 0), (6930, 0), (7076, 0), (7676, 0), (7891, 1), (8043, 1), (9001, 1), (9050, 0), (9321, 1), (9508, 0), (9533, 1), (9652, 1), (10024, 1), (10261, 1)]
def m2496 := leaf 785288 l2496
theorem okM2496 : Sound m2496 := leafSound (o:=785288) (l:=l2496) (by decide +kernel)
def l2528 : List (ℕ × ℕ) := [(0, 1), (287, 2), (442, 0), (472, 0), (561, 1), (841, 1), (885, 1), (1683, 1), (1767, 1), (2147, 0), (2150, 2), (2418, 0), (2576, 1), (2798, 1), (2817, 0), (4161, 1), (4299, 0), (4579, 0), (4774, 0), (5292, 1), (5645, 2), (6291, 0), (7439, 0), (7451, 0), (7505, 0), (7554, 0), (7792, 0), (7960, 1), (8219, 1), (8338, 1), (8846, 0), (9131, 0)]
def m2528 := leaf 795766 l2528
theorem okM2528 : Sound m2528 := leafSound (o:=795766) (l:=l2528) (by decide +kernel)
def l2560 : List (ℕ × ℕ) := [(0, 0), (25, 0), (172, 2), (462, 2), (475, 0), (562, 2), (790, 0), (989, 1), (1015, 1), (2174, 0), (2291, 1), (2337, 0), (2603, 1), (3166, 1), (3241, 1), (3458, 1), (3621, 1), (3833, 1), (4379, 0), (4496, 3), (4930, 2), (5445, 0), (5567, 0), (5616, 0), (5961, 0), (6621, 1), (6642, 0), (6829, 2), (7307, 1), (7630, 3), (8330, 0), (8798, 0)]
def m2560 := leaf 804972 l2560
theorem okM2560 : Sound m2560 := leafSound (o:=804972) (l:=l2560) (by decide +kernel)
def l2592 : List (ℕ × ℕ) := [(0, 0), (429, 0), (990, 0), (1064, 0), (1088, 0), (1197, 0), (1997, 1), (2625, 0), (3346, 1), (3873, 2), (3925, 1), (4350, 1), (4483, 0), (4676, 1), (5040, 2), (5322, 1), (6015, 0), (6275, 0), (6888, 1), (7280, 1), (7371, 0), (8503, 1), (9011, 0), (9348, 1), (9592, 1), (9765, 0), (9872, 0), (10127, 2), (10262, 0), (11039, 1), (11098, 0), (11611, 1)]
def m2592 := leaf 814139 l2592
theorem okM2592 : Sound m2592 := leafSound (o:=814139) (l:=l2592) (by decide +kernel)
def l2624 : List (ℕ × ℕ) := [(0, 0), (627, 1), (907, 1), (1040, 0), (1455, 1), (1868, 1), (1957, 0), (2076, 1), (2204, 0), (3224, 0), (3976, 2), (4666, 1), (5168, 1), (5268, 0), (5534, 1), (5641, 1), (5999, 2), (6131, 1), (6169, 0), (6188, 2), (7405, 1), (7459, 0), (7769, 1), (7823, 1), (7839, 0), (8645, 1), (8759, 1), (8924, 0), (9207, 0), (9916, 1), (10068, 0), (10189, 0)]
def m2624 := leaf 825867 l2624
theorem okM2624 : Sound m2624 := leafSound (o:=825867) (l:=l2624) (by decide +kernel)
def l2656 : List (ℕ × ℕ) := [(0, 0), (283, 1), (511, 1), (544, 0), (609, 0), (625, 2), (842, 1), (1027, 1), (1255, 1), (1993, 1), (2224, 1), (2273, 0), (3309, 0), (3755, 1), (3887, 0), (4420, 0), (4433, 0), (4629, 2), (4952, 0), (5133, 0), (5187, 1), (5719, 0), (7378, 0), (7465, 2), (7840, 0), (8059, 0), (8491, 0), (8535, 1), (8790, 1), (9207, 2), (10792, 1), (10831, 0)]
def m2656 := leaf 836406 l2656
theorem okM2656 : Sound m2656 := leafSound (o:=836406) (l:=l2656) (by decide +kernel)
def l2688 : List (ℕ × ℕ) := [(0, 0), (950, 1), (1337, 0), (1451, 1), (1622, 0), (1767, 1), (1794, 0), (1864, 3), (1991, 1), (2231, 0), (2991, 0), (3143, 1), (3262, 2), (3978, 2), (4252, 1), (4350, 1), (4415, 0), (4662, 1), (4676, 1), (4763, 0), (4861, 0), (5213, 2), (6106, 0), (6440, 0), (6709, 1), (7233, 1), (7436, 0), (7577, 1), (7618, 2), (7822, 0), (8094, 0), (8302, 0)]
def m2688 := leaf 847354 l2688
theorem okM2688 : Sound m2688 := leafSound (o:=847354) (l:=l2688) (by decide +kernel)
def l2720 : List (ℕ × ℕ) := [(0, 1), (40, 2), (567, 1), (1531, 0), (2492, 0), (2600, 1), (2717, 1), (2910, 0), (3515, 1), (4329, 0), (4373, 0), (4380, 0), (4522, 0), (4747, 2), (5439, 1), (5887, 0), (6489, 0), (7295, 1), (7320, 0), (7640, 1), (7808, 2), (7906, 1), (8191, 1), (9885, 1), (10265, 0), (10487, 1), (11410, 1), (11536, 2), (11663, 1), (11880, 0), (12043, 0), (12087, 1)]
def m2720 := leaf 855882 l2720
theorem okM2720 : Sound m2720 := leafSound (o:=855882) (l:=l2720) (by decide +kernel)
def l2752 : List (ℕ × ℕ) := [(0, 1), (524, 1), (667, 1), (770, 1), (816, 1), (858, 0), (1029, 1), (1085, 0), (1196, 1), (1302, 0), (1444, 1), (1512, 0), (1729, 0), (2044, 1), (3913, 0), (3968, 3), (4332, 0), (4557, 0), (4633, 0), (4790, 0), (5387, 0), (5928, 0), (6269, 0), (6579, 1), (6712, 1), (6748, 1), (7415, 0), (7888, 0), (8096, 1), (8112, 2), (8365, 0), (9006, 0)]
def m2752 := leaf 868175 l2752
theorem okM2752 : Sound m2752 := leafSound (o:=868175) (l:=l2752) (by decide +kernel)
def l2784 : List (ℕ × ℕ) := [(0, 0), (1, 0), (31, 2), (68, 1), (133, 2), (147, 1), (1876, 1), (1928, 0), (2444, 1), (2915, 2), (3472, 1), (3808, 0), (4606, 0), (4686, 0), (5024, 0), (5271, 0), (5283, 1), (6151, 0), (7308, 1), (7449, 0), (7595, 1), (7647, 0), (7663, 1), (8065, 1), (8190, 0), (9026, 2), (9411, 2), (9584, 0), (10127, 0), (10146, 0), (10204, 0), (10279, 2)]
def m2784 := leaf 877666 l2784
theorem okM2784 : Sound m2784 := leafSound (o:=877666) (l:=l2784) (by decide +kernel)
def l2816 : List (ℕ × ℕ) := [(0, 0), (36, 0), (38, 0), (201, 0), (215, 0), (1235, 0), (1372, 1), (1407, 1), (1417, 1), (1638, 1), (1963, 0), (2262, 2), (2324, 1), (2908, 0), (3470, 0), (3477, 1), (3820, 1), (4805, 0), (5362, 0), (5407, 0), (5967, 1), (6198, 1), (6368, 2), (7106, 0), (7166, 1), (7771, 1), (7962, 1), (8163, 0), (8209, 1), (8904, 0), (9028, 1), (9511, 0)]
def m2816 := leaf 888124 l2816
theorem okM2816 : Sound m2816 := leafSound (o:=888124) (l:=l2816) (by decide +kernel)
def l2848 : List (ℕ × ℕ) := [(0, 1), (25, 0), (467, 1), (494, 0), (942, 1), (1075, 0), (1222, 0), (1292, 2), (1521, 0), (1572, 1), (1813, 2), (1920, 1), (1965, 0), (2014, 1), (2098, 0), (2573, 0), (2609, 0), (2709, 1), (2839, 0), (3201, 0), (3236, 0), (3516, 3), (3565, 2), (3857, 1), (4172, 1), (4683, 1), (4800, 0), (4827, 0), (4970, 2), (5388, 0), (5446, 0), (5644, 0)]
def m2848 := leaf 897920 l2848
theorem okM2848 : Sound m2848 := leafSound (o:=897920) (l:=l2848) (by decide +kernel)
def l2880 : List (ℕ × ℕ) := [(0, 0), (332, 1), (749, 1), (890, 2), (901, 0), (983, 0), (1230, 1), (1529, 0), (1673, 0), (1681, 1), (1800, 0), (2945, 1), (5223, 2), (5621, 1), (5817, 0), (6102, 3), (6119, 0), (6438, 1), (6487, 2), (6594, 0), (7068, 0), (7248, 0), (7532, 2), (7810, 0), (8186, 1), (8338, 0), (8450, 0), (8494, 1), (8806, 2), (9460, 0), (9679, 0), (9744, 2)]
def m2880 := leaf 904182 l2880
theorem okM2880 : Sound m2880 := leafSound (o:=904182) (l:=l2880) (by decide +kernel)
def l2912 : List (ℕ × ℕ) := [(0, 0), (287, 2), (798, 0), (933, 0), (1012, 2), (1139, 0), (1292, 0), (1596, 3), (2410, 0), (2728, 1), (3229, 1), (3430, 0), (3754, 0), (4342, 0), (4464, 2), (4524, 1), (4559, 0), (4793, 0), (5072, 0), (5224, 0), (5768, 2), (6034, 0), (6288, 0), (6305, 1), (6459, 0), (7863, 1), (9576, 1), (9994, 0), (10148, 1), (10194, 0), (10320, 0), (11419, 1)]
def m2912 := leaf 914174 l2912
theorem okM2912 : Sound m2912 := leafSound (o:=914174) (l:=l2912) (by decide +kernel)
def l2944 : List (ℕ × ℕ) := [(0, 0), (182, 0), (285, 0), (492, 2), (948, 0), (1081, 0), (1981, 0), (2215, 0), (2543, 2), (2901, 1), (2956, 0), (3167, 1), (3684, 0), (3703, 0), (4501, 1), (4718, 0), (5136, 0), (5369, 1), (5488, 2), (5679, 0), (5771, 0), (5801, 1), (7138, 0), (7220, 0), (7541, 0), (7670, 0), (7880, 0), (8073, 2), (8221, 0), (8510, 0), (8949, 1), (8965, 0)]
def m2944 := leaf 925845 l2944
theorem okM2944 : Sound m2944 := leafSound (o:=925845) (l:=l2944) (by decide +kernel)
def l2976 : List (ℕ × ℕ) := [(0, 1), (182, 1), (261, 1), (620, 0), (1057, 1), (1553, 0), (1794, 0), (2300, 1), (2965, 0), (3434, 1), (3749, 1), (3787, 0), (3800, 0), (4036, 0), (4720, 0), (4759, 0), (5410, 1), (5537, 2), (5541, 0), (6050, 0), (7202, 0), (7308, 2), (7335, 0), (7916, 1), (7991, 0), (8502, 2), (8995, 0), (9083, 2), (9148, 2), (9337, 0), (9837, 1), (9905, 0)]
def m2976 := leaf 935711 l2976
theorem okM2976 : Sound m2976 := leafSound (o:=935711) (l:=l2976) (by decide +kernel)
def l3008 : List (ℕ × ℕ) := [(0, 1), (728, 2), (773, 1), (931, 0), (1183, 2), (2266, 1), (2894, 2), (3442, 0), (3813, 1), (4725, 1), (4839, 2), (4935, 0), (5054, 0), (5152, 0), (5168, 1), (6107, 1), (6921, 0), (7247, 0), (7296, 0), (7507, 0), (8102, 1), (8610, 1), (8743, 0), (8781, 0), (9012, 2), (10078, 0), (10262, 0), (10811, 0), (10825, 0), (11576, 1), (11856, 2), (12008, 0)]
def m3008 := leaf 945977 l3008
theorem okM3008 : Sound m3008 := leafSound (o:=945977) (l:=l3008) (by decide +kernel)
def l3040 : List (ℕ × ℕ) := [(0, 0), (225, 0), (551, 1), (938, 0), (1064, 0), (1538, 0), (1729, 0), (2136, 0), (2163, 1), (3251, 0), (3930, 1), (4046, 0), (4054, 1), (4201, 1), (4606, 1), (4891, 1), (4966, 0), (5754, 0), (6112, 0), (6174, 0), (6557, 2), (6725, 2), (7665, 0), (7778, 0), (7841, 3), (8177, 0), (9021, 0), (9280, 0), (10178, 0), (10181, 0), (10837, 0), (11166, 1)]
def m3040 := leaf 958124 l3040
theorem okM3040 : Sound m3040 := leafSound (o:=958124) (l:=l3040) (by decide +kernel)
def group2048 := (((((m2048 ||| m2080) ||| (m2112 ||| m2144)) ||| ((m2176 ||| m2208) ||| (m2240 ||| m2272))) ||| (((m2304 ||| m2336) ||| (m2368 ||| m2400)) ||| ((m2432 ||| m2464) ||| (m2496 ||| m2528)))) ||| ((((m2560 ||| m2592) ||| (m2624 ||| m2656)) ||| ((m2688 ||| m2720) ||| (m2752 ||| m2784))) ||| (((m2816 ||| m2848) ||| (m2880 ||| m2912)) ||| ((m2944 ||| m2976) ||| (m3008 ||| m3040)))))
theorem okgroup2048 : Sound group2048 := (merge (merge (merge (merge (merge okM2048 okM2080) (merge okM2112 okM2144)) (merge (merge okM2176 okM2208) (merge okM2240 okM2272))) (merge (merge (merge okM2304 okM2336) (merge okM2368 okM2400)) (merge (merge okM2432 okM2464) (merge okM2496 okM2528)))) (merge (merge (merge (merge okM2560 okM2592) (merge okM2624 okM2656)) (merge (merge okM2688 okM2720) (merge okM2752 okM2784))) (merge (merge (merge okM2816 okM2848) (merge okM2880 okM2912)) (merge (merge okM2944 okM2976) (merge okM3008 okM3040)))))
end Chains

namespace Chains
def l3072 : List (ℕ × ℕ) := [(0, 2), (239, 0), (253, 0), (1407, 1), (1816, 1), (2294, 1), (2856, 1), (2934, 2), (3353, 0), (3526, 1), (3668, 1), (3890, 1), (3977, 0), (5491, 2), (5853, 1), (5929, 0), (6270, 1), (6282, 0), (6662, 0), (6700, 2), (6984, 0), (6993, 1), (7346, 1), (7644, 0), (7878, 0), (8246, 1), (8450, 0), (9261, 0), (9322, 0), (9413, 1), (9948, 0), (10155, 1)]
def m3072 := leaf 969303 l3072
theorem okM3072 : Sound m3072 := leafSound (o:=969303) (l:=l3072) (by decide +kernel)
def l3104 : List (ℕ × ℕ) := [(0, 0), (222, 0), (971, 0), (1012, 0), (1393, 1), (1617, 1), (1780, 0), (2128, 0), (2350, 1), (2947, 2), (3040, 0), (4030, 1), (4650, 0), (4834, 1), (5345, 0), (5404, 0), (5588, 1), (5686, 1), (5990, 2), (6500, 2), (6531, 2), (6563, 1), (6601, 1), (7138, 0), (7187, 1), (7347, 1), (7527, 1), (7548, 1), (7670, 2), (8059, 2), (8075, 1), (8279, 1)]
def m3104 := leaf 979512 l3104
theorem okM3104 : Sound m3104 := leafSound (o:=979512) (l:=l3104) (by decide +kernel)
def l3136 : List (ℕ × ℕ) := [(0, 1), (348, 1), (418, 0), (518, 1), (529, 0), (690, 0), (880, 2), (1545, 2), (1572, 2), (1689, 1), (1932, 2), (2128, 1), (2361, 1), (2462, 2), (2704, 1), (3246, 2), (5257, 0), (5926, 0), (6066, 0), (6150, 1), (6284, 0), (6346, 0), (7119, 1), (7161, 1), (7424, 0), (7502, 1), (7863, 2), (8360, 0), (8848, 1), (8985, 0), (9581, 0), (9630, 0)]
def m3136 := leaf 987975 l3136
theorem okM3136 : Sound m3136 := leafSound (o:=987975) (l:=l3136) (by decide +kernel)
def l3168 : List (ℕ × ℕ) := [(0, 0), (212, 2), (420, 0), (912, 0), (947, 1), (979, 0), (991, 0), (1523, 0), (1691, 1), (1911, 0), (1918, 0), (2443, 1), (2776, 0), (3289, 0), (3317, 0), (3444, 1), (3689, 0), (3800, 0), (3875, 1), (5189, 1), (5662, 1), (5838, 1), (5854, 0), (6134, 2), (6421, 1), (6783, 1), (6832, 1), (7333, 1), (7695, 0), (7711, 0), (7812, 0), (7966, 0)]
def m3168 := leaf 997983 l3168
theorem okM3168 : Sound m3168 := leafSound (o:=997983) (l:=l3168) (by decide +kernel)
def l3200 : List (ℕ × ℕ) := [(0, 1), (437, 0), (667, 0), (936, 1), (1150, 0), (1183, 0), (1620, 1), (1853, 1), (1930, 1), (2245, 0), (2252, 1), (2700, 0), (2956, 1), (3292, 0), (4221, 0), (4774, 0), (4790, 1), (4818, 1), (5236, 1), (5320, 1), (5572, 1), (5624, 1), (5642, 1), (7128, 1), (7250, 2), (7584, 0), (8414, 1), (8680, 0), (8731, 2), (8778, 2), (8781, 0), (8853, 0)]
def m3200 := leaf 1006856 l3200
theorem okM3200 : Sound m3200 := leafSound (o:=1006856) (l:=l3200) (by decide +kernel)
def l3232 : List (ℕ × ℕ) := [(0, 1), (220, 1), (684, 0), (1038, 1), (1209, 0), (1349, 0), (1920, 0), (2492, 1), (3041, 1), (4020, 1), (4319, 1), (4769, 0), (4963, 1), (4979, 0), (5038, 1), (5304, 0), (5402, 1), (5456, 1), (5570, 1), (5910, 0), (6118, 1), (6681, 0), (6708, 0), (8041, 1), (8151, 0), (8396, 0), (9009, 0), (9124, 0), (9215, 0), (9238, 0), (9620, 0), (9900, 0)]
def m3232 := leaf 1015823 l3232
theorem okM3232 : Sound m3232 := leafSound (o:=1015823) (l:=l3232) (by decide +kernel)
def l3264 : List (ℕ × ℕ) := [(0, 1), (12, 1), (193, 0), (229, 0), (362, 0), (380, 1), (725, 0), (1524, 0), (1689, 0), (1710, 0), (1713, 0), (2191, 1), (2221, 1), (2405, 1), (3299, 0), (3521, 2), (3532, 0), (4414, 0), (4732, 0), (4865, 1), (5681, 0), (5950, 1), (6078, 0), (6477, 0), (6536, 0), (6928, 0), (7182, 0), (7926, 0), (8757, 1), (9618, 2), (9636, 1), (9826, 1)]
def m3264 := leaf 1025950 l3264
theorem okM3264 : Sound m3264 := leafSound (o:=1025950) (l:=l3264) (by decide +kernel)
def l3296 : List (ℕ × ℕ) := [(0, 0), (393, 0), (757, 1), (904, 0), (969, 1), (1403, 0), (1729, 1), (1772, 1), (1837, 0), (2369, 1), (2495, 2), (2847, 2), (3032, 0), (3358, 2), (4180, 1), (4343, 0), (4691, 0), (4970, 1), (5318, 2), (5600, 2), (5619, 1), (5706, 0), (6112, 1), (6303, 0), (6515, 1), (6758, 0), (7063, 0), (7505, 0), (7654, 2), (8561, 1), (9796, 2), (10398, 0)]
def m3296 := leaf 1036216 l3296
theorem okM3296 : Sound m3296 := leafSound (o:=1036216) (l:=l3296) (by decide +kernel)
def l3328 : List (ℕ × ℕ) := [(0, 0), (1014, 0), (2071, 0), (2386, 1), (2977, 0), (3352, 0), (3875, 1), (4017, 1), (4039, 1), (4624, 0), (4706, 1), (4951, 2), (4977, 1), (5368, 1), (5523, 2), (5616, 0), (5691, 1), (5833, 0), (6036, 0), (6166, 1), (7258, 1), (7847, 0), (7979, 0), (8099, 1), (8295, 0), (8308, 0), (8519, 0), (9277, 1), (9904, 0), (10007, 0), (10343, 0), (10800, 0)]
def m3328 := leaf 1046710 l3328
theorem okM3328 : Sound m3328 := leafSound (o:=1046710) (l:=l3328) (by decide +kernel)
def l3360 : List (ℕ × ℕ) := [(0, 1), (418, 1), (975, 2), (1008, 0), (1176, 1), (1209, 0), (1540, 0), (1836, 0), (2033, 0), (2565, 0), (2607, 0), (2641, 1), (3540, 0), (3589, 0), (3736, 1), (5112, 1), (5337, 0), (5397, 1), (5470, 0), (5882, 1), (5883, 0), (6559, 0), (6711, 1), (7859, 2), (8022, 0), (8505, 0), (8675, 2), (8801, 0), (9574, 0), (10258, 0), (10519, 1), (10524, 2)]
def m3360 := leaf 1057585 l3360
theorem okM3360 : Sound m3360 := leafSound (o:=1057585) (l:=l3360) (by decide +kernel)
def l3392 : List (ℕ × ℕ) := [(0, 2), (297, 0), (787, 0), (1092, 1), (1323, 1), (2425, 1), (2653, 1), (2763, 2), (2896, 1), (3059, 2), (3923, 0), (4154, 0), (4313, 1), (4588, 1), (4796, 1), (5120, 0), (5747, 1), (5866, 0), (6042, 1), (6377, 0), (6447, 0), (6471, 1), (6504, 0), (7346, 0), (7525, 0), (7631, 0), (7726, 1), (7866, 2), (7992, 0), (8284, 0), (8331, 2), (8594, 0)]
def m3392 := leaf 1068521 l3392
theorem okM3392 : Sound m3392 := leafSound (o:=1068521) (l:=l3392) (by decide +kernel)
def l3424 : List (ℕ × ℕ) := [(0, 2), (178, 1), (581, 1), (637, 1), (665, 1), (710, 0), (759, 0), (828, 0), (1071, 0), (1379, 0), (2079, 0), (2215, 1), (2298, 0), (2366, 0), (3050, 2), (3104, 0), (3197, 0), (4000, 0), (4065, 1), (4223, 0), (4394, 0), (5274, 1), (5757, 2), (5941, 1), (5976, 0), (6011, 1), (6300, 1), (7021, 0), (7168, 2), (7268, 1), (8237, 1), (8517, 0)]
def m3424 := leaf 1077129 l3424
theorem okM3424 : Sound m3424 := leafSound (o:=1077129) (l:=l3424) (by decide +kernel)
def l3456 : List (ℕ × ℕ) := [(0, 0), (245, 0), (817, 1), (1976, 0), (2175, 1), (2452, 0), (2473, 0), (2695, 0), (2772, 0), (2782, 2), (3999, 1), (4294, 0), (4606, 0), (5304, 2), (5435, 0), (5603, 0), (5738, 0), (5754, 1), (5803, 2), (6347, 0), (6417, 0), (6552, 0), (7047, 1), (7171, 0), (7180, 1), (7220, 0), (7817, 0), (8073, 3), (8311, 0), (8344, 2), (8724, 1), (8792, 0)]
def m3456 := leaf 1086278 l3456
theorem okM3456 : Sound m3456 := leafSound (o:=1086278) (l:=l3456) (by decide +kernel)
def l3488 : List (ℕ × ℕ) := [(0, 0), (607, 0), (1142, 1), (1520, 0), (1995, 0), (3062, 2), (3309, 0), (3349, 3), (3545, 0), (4389, 0), (4562, 1), (4999, 0), (5015, 0), (5027, 1), (5265, 0), (5355, 1), (5502, 1), (6508, 2), (7136, 0), (7241, 1), (7812, 1), (8055, 1), (8251, 2), (9044, 0), (9168, 0), (9632, 0), (10143, 0), (10221, 0), (10879, 0), (11096, 1), (11905, 0), (11950, 0)]
def m3488 := leaf 1095149 l3488
theorem okM3488 : Sound m3488 := leafSound (o:=1095149) (l:=l3488) (by decide +kernel)
def l3520 : List (ℕ × ℕ) := [(0, 2), (716, 1), (1623, 1), (2394, 2), (2508, 0), (2837, 1), (3045, 0), (3395, 0), (3472, 0), (3859, 2), (4053, 2), (4237, 3), (4470, 0), (5200, 0), (5518, 2), (5567, 1), (5648, 0), (5781, 1), (6094, 2), (6428, 1), (6601, 0), (6720, 0), (6941, 1), (7291, 1), (7784, 2), (7812, 1), (7993, 0), (8241, 2), (8267, 0), (8425, 1), (8539, 1), (9050, 1)]
def m3520 := leaf 1107743 l3520
theorem okM3520 : Sound m3520 := leafSound (o:=1107743) (l:=l3520) (by decide +kernel)
def l3552 : List (ℕ × ℕ) := [(0, 0), (235, 1), (266, 0), (279, 0), (317, 0), (475, 0), (730, 0), (881, 1), (1015, 0), (2382, 3), (2407, 0), (2926, 0), (3010, 2), (3371, 0), (3724, 1), (4136, 2), (4592, 0), (4872, 1), (5035, 3), (5249, 2), (5840, 1), (6150, 0), (6370, 2), (6566, 1), (6752, 0), (7781, 0), (7923, 0), (7930, 1), (9716, 0), (10973, 1), (11248, 1), (11886, 1)]
def m3552 := leaf 1117333 l3552
theorem okM3552 : Sound m3552 := leafSound (o:=1117333) (l:=l3552) (by decide +kernel)
def l3584 : List (ℕ × ℕ) := [(0, 1), (209, 3), (310, 0), (690, 0), (989, 1), (1393, 2), (1976, 1), (2044, 1), (2902, 1), (3656, 0), (4314, 0), (4340, 0), (5980, 0), (6099, 2), (6561, 1), (6694, 1), (6727, 0), (7030, 2), (7305, 0), (7384, 0), (7468, 1), (7725, 0), (8518, 1), (9071, 1), (9603, 0), (9970, 1), (10019, 0), (10033, 1), (10388, 3), (10546, 2), (10633, 0), (10920, 0)]
def m3584 := leaf 1129492 l3584
theorem okM3584 : Sound m3584 := leafSound (o:=1129492) (l:=l3584) (by decide +kernel)
def l3616 : List (ℕ × ℕ) := [(0, 0), (46, 2), (258, 0), (335, 1), (560, 1), (571, 2), (923, 1), (1206, 0), (2001, 0), (2022, 1), (2139, 1), (2155, 0), (2704, 2), (2869, 3), (3010, 2), (3250, 0), (3276, 0), (3744, 0), (4745, 0), (5149, 0), (5277, 1), (6468, 1), (7354, 0), (7448, 1), (7639, 2), (7877, 2), (7905, 1), (8385, 1), (8602, 0), (9107, 1), (9419, 0), (9723, 0)]
def m3616 := leaf 1140531 l3616
theorem okM3616 : Sound m3616 := leafSound (o:=1140531) (l:=l3616) (by decide +kernel)
def l3648 : List (ℕ × ℕ) := [(0, 0), (1020, 0), (1085, 0), (1402, 0), (1547, 0), (1731, 0), (1764, 3), (1767, 1), (1813, 1), (1843, 0), (2222, 0), (3061, 0), (3162, 0), (3363, 0), (3390, 0), (3664, 1), (3705, 2), (3916, 0), (3932, 2), (4758, 2), (5346, 1), (5640, 0), (6025, 1), (6055, 2), (6720, 1), (6722, 0), (6981, 1), (7290, 0), (7556, 3), (7569, 0), (7786, 1), (8167, 1)]
def m3648 := leaf 1150461 l3648
theorem okM3648 : Sound m3648 := leafSound (o:=1150461) (l:=l3648) (by decide +kernel)
def l3680 : List (ℕ × ℕ) := [(0, 2), (65, 1), (167, 0), (819, 1), (1120, 0), (1346, 0), (1441, 1), (2041, 0), (2382, 0), (2692, 0), (2942, 1), (3306, 0), (3702, 1), (3777, 1), (3800, 0), (4136, 1), (4396, 0), (4619, 1), (4890, 2), (5200, 1), (5357, 1), (5436, 0), (6251, 0), (6264, 2), (6421, 0), (6538, 0), (6552, 1), (6734, 0), (6810, 1), (7513, 0), (7998, 0), (8829, 2)]
def m3680 := leaf 1159144 l3680
theorem okM3680 : Sound m3680 := leafSound (o:=1159144) (l:=l3680) (by decide +kernel)
def l3712 : List (ℕ × ℕ) := [(0, 0), (317, 0), (394, 0), (434, 0), (511, 2), (537, 1), (999, 0), (1031, 1), (1069, 0), (2084, 2), (2123, 0), (2874, 0), (3133, 1), (3570, 0), (4386, 1), (4424, 1), (4538, 1), (5502, 2), (5787, 0), (5933, 0), (6053, 0), (6213, 0), (6479, 1), (6629, 2), (7473, 0), (7548, 2), (7765, 0), (8029, 0), (8295, 0), (8773, 2), (9095, 1), (9098, 0)]
def m3712 := leaf 1169387 l3712
theorem okM3712 : Sound m3712 := leafSound (o:=1169387) (l:=l3712) (by decide +kernel)
def l3744 : List (ℕ × ℕ) := [(0, 1), (109, 1), (679, 1), (744, 2), (863, 1), (1358, 1), (1447, 2), (1547, 0), (1738, 0), (1979, 2), (2345, 2), (2454, 1), (2707, 0), (3155, 2), (3276, 0), (3567, 0), (4169, 0), (4202, 0), (4905, 1), (5187, 0), (5451, 0), (5714, 2), (5779, 1), (6704, 1), (6848, 0), (7158, 1), (7259, 0), (7882, 0), (8458, 0), (8509, 0), (9286, 0), (9406, 2)]
def m3744 := leaf 1178599 l3744
theorem okM3744 : Sound m3744 := leafSound (o:=1178599) (l:=l3744) (by decide +kernel)
def l3776 : List (ℕ × ℕ) := [(0, 0), (47, 0), (320, 1), (399, 1), (788, 2), (837, 0), (1414, 1), (1729, 2), (1794, 0), (1803, 0), (1920, 1), (2104, 0), (2163, 0), (2826, 0), (3304, 0), (3588, 1), (3770, 0), (3974, 0), (4314, 0), (4617, 1), (4935, 1), (5030, 2), (5562, 1), (6613, 1), (7012, 0), (7096, 0), (7172, 0), (7229, 1), (7445, 1), (8045, 0), (8773, 2), (9034, 0)]
def m3776 := leaf 1188175 l3776
theorem okM3776 : Sound m3776 := leafSound (o:=1188175) (l:=l3776) (by decide +kernel)
def l3808 : List (ℕ × ℕ) := [(0, 1), (184, 0), (662, 1), (716, 1), (1383, 0), (1617, 0), (1764, 1), (2573, 0), (2716, 1), (2979, 0), (2982, 0), (3224, 1), (3446, 1), (3940, 1), (3948, 0), (4367, 0), (4524, 1), (5257, 0), (5683, 0), (5810, 1), (6405, 0), (6696, 1), (7048, 2), (7181, 1), (7903, 1), (8381, 1), (8411, 0), (8530, 1), (8595, 0), (9401, 0), (9820, 1), (9944, 0)]
def m3808 := leaf 1197847 l3808
theorem okM3808 : Sound m3808 := leafSound (o:=1197847) (l:=l3808) (by decide +kernel)
def l3840 : List (ℕ × ℕ) := [(0, 0), (367, 0), (401, 2), (516, 1), (744, 3), (1064, 0), (1808, 0), (2663, 1), (2674, 0), (2779, 1), (2795, 1), (2863, 0), (3425, 1), (3841, 0), (4144, 1), (4175, 2), (4965, 1), (5838, 2), (5885, 1), (5955, 0), (6099, 0), (6188, 1), (6370, 0), (6645, 0), (7226, 1), (7866, 1), (8251, 0), (8781, 0), (8993, 0), (8995, 0), (9305, 0), (9527, 1)]
def m3840 := leaf 1208519 l3840
theorem okM3840 : Sound m3840 := leafSound (o:=1208519) (l:=l3840) (by decide +kernel)
def l3872 : List (ℕ × ℕ) := [(0, 1), (47, 0), (163, 0), (571, 0), (1078, 0), (1306, 0), (1377, 0), (1985, 0), (2077, 1), (2522, 0), (2742, 0), (4036, 1), (4118, 1), (4170, 1), (4585, 3), (4664, 2), (4739, 0), (4891, 2), (5182, 0), (5833, 2), (6195, 0), (6640, 1), (7158, 0), (7175, 2), (7761, 1), (8159, 0), (8216, 1), (8290, 0), (8353, 0), (8355, 0), (8531, 0), (8944, 1)]
def m3872 := leaf 1218051 l3872
theorem okM3872 : Sound m3872 := leafSound (o:=1218051) (l:=l3872) (by decide +kernel)
def l3904 : List (ℕ × ℕ) := [(0, 0), (100, 0), (114, 0), (231, 0), (413, 0), (553, 1), (933, 0), (1010, 1), (2855, 0), (3289, 0), (3539, 0), (3920, 1), (3947, 1), (4099, 0), (4144, 0), (4619, 1), (4921, 2), (4935, 2), (5702, 0), (6094, 0), (6734, 0), (6867, 2), (7223, 1), (7849, 1), (8463, 0), (8518, 1), (8780, 1), (10072, 0), (10135, 0), (10577, 1), (10887, 0), (11136, 1)]
def m3904 := leaf 1227310 l3904
theorem okM3904 : Sound m3904 := leafSound (o:=1227310) (l:=l3904) (by decide +kernel)
def l3936 : List (ℕ × ℕ) := [(0, 1), (356, 1), (1309, 0), (1514, 0), (1677, 0), (2085, 1), (2128, 0), (2242, 1), (2291, 1), (2372, 0), (2505, 2), (2704, 0), (3838, 1), (4799, 0), (5060, 1), (5105, 0), (5383, 0), (5459, 0), (5543, 2), (6097, 0), (6376, 2), (6579, 0), (6675, 1), (6892, 0), (7011, 0), (7310, 1), (7321, 2), (7567, 0), (7709, 0), (7921, 1), (8232, 3), (8871, 0)]
def m3936 := leaf 1238832 l3936
theorem okM3936 : Sound m3936 := leafSound (o:=1238832) (l:=l3936) (by decide +kernel)
def l3968 : List (ℕ × ℕ) := [(0, 1), (8, 0), (540, 2), (602, 1), (721, 1), (889, 0), (1060, 0), (1109, 1), (1191, 1), (1254, 0), (1319, 1), (1527, 2), (2413, 0), (3230, 0), (3325, 1), (3617, 0), (4142, 1), (5061, 1), (5642, 0), (5645, 0), (6175, 1), (7094, 0), (7133, 1), (7350, 0), (7626, 0), (7714, 0), (7740, 0), (7822, 0), (8368, 0), (8900, 2), (9572, 0), (9747, 1)]
def m3968 := leaf 1247798 l3968
theorem okM3968 : Sound m3968 := leafSound (o:=1247798) (l:=l3968) (by decide +kernel)
def l4000 : List (ℕ × ℕ) := [(0, 0), (364, 2), (608, 1), (956, 1), (1157, 1), (1675, 1), (2055, 2), (2470, 0), (3000, 1), (3877, 2), (3969, 1), (4276, 0), (4382, 1), (4482, 0), (4697, 0), (4713, 1), (5263, 0), (5369, 2), (5446, 0), (5511, 0), (5723, 1), (6178, 0), (6384, 0), (6472, 0), (7004, 1), (8301, 0), (8619, 1), (8743, 1), (8960, 2), (9099, 1), (9802, 2), (10063, 0)]
def m4000 := leaf 1257788 l4000
theorem okM4000 : Sound m4000 := leafSound (o:=1257788) (l:=l4000) (by decide +kernel)
def l4032 : List (ℕ × ℕ) := [(0, 1), (16, 0), (341, 0), (819, 0), (936, 1), (1036, 0), (1199, 1), (1487, 0), (1634, 1), (1918, 2), (1930, 0), (1941, 1), (2434, 1), (2450, 1), (2551, 0), (2985, 1), (3127, 1), (3526, 1), (3726, 1), (3829, 1), (3843, 0), (4077, 0), (4335, 0), (4394, 1), (5064, 0), (5395, 0), (5775, 0), (5824, 2), (6400, 1), (6851, 0), (6965, 0), (6989, 0)]
def m4032 := leaf 1267935 l4032
theorem okM4032 : Sound m4032 := leafSound (o:=1267935) (l:=l4032) (by decide +kernel)
def l4064 : List (ℕ × ℕ) := [(0, 2), (315, 0), (780, 1), (899, 0), (2642, 0), (3003, 2), (3344, 0), (3564, 1), (3823, 1), (4243, 0), (4978, 1), (5166, 0), (5321, 2), (5673, 1), (5685, 1), (5986, 0), (6727, 1), (7297, 1), (7315, 1), (7383, 1), (7584, 0), (7644, 0), (8116, 0), (8209, 2), (8618, 0), (8909, 0), (9126, 0), (9313, 1), (10260, 2), (10328, 1), (10627, 2), (11012, 0)]
def m4064 := leaf 1275154 l4064
theorem okM4064 : Sound m4064 := leafSound (o:=1275154) (l:=l4064) (by decide +kernel)
def group3072 := (((((m3072 ||| m3104) ||| (m3136 ||| m3168)) ||| ((m3200 ||| m3232) ||| (m3264 ||| m3296))) ||| (((m3328 ||| m3360) ||| (m3392 ||| m3424)) ||| ((m3456 ||| m3488) ||| (m3520 ||| m3552)))) ||| ((((m3584 ||| m3616) ||| (m3648 ||| m3680)) ||| ((m3712 ||| m3744) ||| (m3776 ||| m3808))) ||| (((m3840 ||| m3872) ||| (m3904 ||| m3936)) ||| ((m3968 ||| m4000) ||| (m4032 ||| m4064)))))
theorem okgroup3072 : Sound group3072 := (merge (merge (merge (merge (merge okM3072 okM3104) (merge okM3136 okM3168)) (merge (merge okM3200 okM3232) (merge okM3264 okM3296))) (merge (merge (merge okM3328 okM3360) (merge okM3392 okM3424)) (merge (merge okM3456 okM3488) (merge okM3520 okM3552)))) (merge (merge (merge (merge okM3584 okM3616) (merge okM3648 okM3680)) (merge (merge okM3712 okM3744) (merge okM3776 okM3808))) (merge (merge (merge okM3840 okM3872) (merge okM3904 okM3936)) (merge (merge okM3968 okM4000) (merge okM4032 okM4064)))))
end Chains

namespace Chains
def l4096 : List (ℕ × ℕ) := [(0, 0), (144, 2), (159, 0), (296, 1), (539, 1), (599, 1), (784, 0), (898, 0), (1474, 0), (1981, 0), (2760, 0), (2993, 0), (3078, 0), (3278, 0), (3458, 0), (3694, 1), (3750, 2), (3959, 1), (4375, 0), (4464, 1), (4758, 0), (5138, 0), (5765, 0), (5863, 0), (6104, 1), (6403, 0), (7277, 1), (7282, 1), (7586, 0), (8131, 0), (8447, 1), (9025, 1)]
def m4096 := leaf 1287022 l4096
theorem okM4096 : Sound m4096 := leafSound (o:=1287022) (l:=l4096) (by decide +kernel)
def l4128 : List (ℕ × ℕ) := [(0, 1), (588, 0), (966, 0), (1186, 1), (1232, 0), (1612, 1), (1934, 0), (2564, 0), (2812, 2), (2942, 0), (3094, 2), (3283, 1), (3631, 1), (4123, 0), (4340, 0), (4853, 0), (4861, 0), (4928, 2), (5164, 1), (5187, 1), (5301, 0), (6251, 1), (6277, 1), (6631, 1), (7114, 0), (7140, 0), (7152, 0), (7222, 0), (7255, 1), (8088, 0), (8132, 4), (8349, 1)]
def m4128 := leaf 1296229 l4128
theorem okM4128 : Sound m4128 := leafSound (o:=1296229) (l:=l4128) (by decide +kernel)
def l4160 : List (ℕ × ℕ) := [(0, 0), (322, 0), (333, 1), (1379, 0), (1390, 1), (1392, 0), (1406, 0), (1542, 3), (1617, 1), (1682, 1), (1715, 0), (1808, 1), (2093, 2), (2120, 1), (2128, 0), (2247, 2), (2337, 1), (2625, 0), (2774, 0), (2823, 1), (3115, 2), (3327, 0), (3710, 0), (3887, 0), (4134, 0), (4204, 2), (4766, 2), (4825, 0), (4864, 0), (5032, 1), (5417, 1), (5681, 1)]
def m4160 := leaf 1304681 l4160
theorem okM4160 : Sound m4160 := leafSound (o:=1304681) (l:=l4160) (by decide +kernel)
def l4192 : List (ℕ × ℕ) := [(0, 0), (140, 2), (398, 1), (406, 1), (581, 0), (727, 0), (1063, 0), (1246, 0), (1794, 1), (2057, 1), (2135, 0), (2494, 0), (2613, 2), (2933, 0), (3297, 1), (3325, 0), (3444, 2), (4134, 0), (4206, 0), (4361, 0), (4454, 0), (5054, 1), (5749, 1), (6467, 0), (6547, 0), (6715, 0), (6717, 0), (6733, 1), (6850, 0), (7067, 1), (7676, 1), (8066, 0)]
def m4192 := leaf 1310715 l4192
theorem okM4192 : Sound m4192 := leafSound (o:=1310715) (l:=l4192) (by decide +kernel)
def l4224 : List (ℕ × ℕ) := [(0, 0), (196, 0), (355, 2), (481, 2), (1379, 0), (2335, 1), (4120, 0), (4471, 1), (4718, 0), (5040, 1), (5087, 0), (5591, 1), (5901, 0), (6097, 1), (6143, 1), (6552, 0), (6834, 1), (6990, 1), (7898, 0), (7947, 0), (7977, 0), (8176, 2), (8213, 0), (8295, 2), (8974, 0), (10241, 0), (10388, 0), (10504, 1), (10537, 1), (10817, 0), (10866, 1), (10941, 0)]
def m4224 := leaf 1319411 l4224
theorem okM4224 : Sound m4224 := leafSound (o:=1319411) (l:=l4224) (by decide +kernel)
def l4256 : List (ℕ × ℕ) := [(0, 1), (1322, 1), (1469, 0), (2041, 0), (2118, 2), (2158, 1), (2261, 0), (2669, 1), (2793, 1), (3301, 0), (3394, 0), (3586, 0), (4493, 1), (4599, 0), (4701, 1), (4846, 1), (5030, 1), (5144, 2), (5291, 0), (5334, 1), (5844, 0), (6498, 0), (6575, 1), (6871, 1), (7345, 0), (7487, 0), (7576, 1), (7587, 1), (7657, 0), (7886, 2), (8176, 1), (8399, 2)]
def m4256 := leaf 1330721 l4256
theorem okM4256 : Sound m4256 := leafSound (o:=1330721) (l:=l4256) (by decide +kernel)
def l4288 : List (ℕ × ℕ) := [(0, 0), (188, 1), (1061, 3), (1089, 0), (1309, 0), (1582, 0), (1707, 1), (2025, 0), (2179, 1), (2760, 2), (2869, 1), (3007, 1), (3247, 0), (3721, 1), (4039, 1), (4557, 1), (4634, 3), (4843, 1), (5014, 1), (5222, 2), (5333, 1), (5453, 0), (5478, 0), (5611, 1), (5621, 1), (6129, 2), (6248, 0), (6286, 2), (6834, 0), (6971, 0), (7245, 0), (7277, 2)]
def m4288 := leaf 1339513 l4288
theorem okM4288 : Sound m4288 := leafSound (o:=1339513) (l:=l4288) (by decide +kernel)
def l4320 : List (ℕ × ℕ) := [(0, 2), (155, 1), (1317, 1), (1800, 0), (1807, 1), (2084, 0), (2128, 0), (2131, 0), (2472, 0), (2492, 3), (2570, 1), (3200, 0), (3680, 0), (3743, 0), (3783, 2), (4929, 0), (4943, 1), (5024, 1), (5076, 1), (5708, 0), (6181, 1), (6308, 0), (6525, 0), (6538, 0), (6587, 1), (6720, 1), (7033, 0), (7185, 0), (7271, 1), (8137, 0), (8506, 0), (8615, 0)]
def m4320 := leaf 1346953 l4320
theorem okM4320 : Sound m4320 := leafSound (o:=1346953) (l:=l4320) (by decide +kernel)
def l4352 : List (ℕ × ℕ) := [(0, 0), (249, 1), (779, 1), (1390, 1), (1458, 1), (1656, 0), (1724, 0), (2020, 1), (2312, 1), (2491, 0), (2806, 0), (3002, 1), (4069, 1), (4155, 0), (4864, 0), (5098, 0), (5105, 2), (5429, 2), (5599, 1), (6080, 3), (6444, 2), (6769, 1), (6808, 1), (6986, 1), (8078, 0), (8096, 1), (8159, 0), (8252, 0), (8343, 1), (8507, 0), (9006, 1), (9541, 2)]
def m4352 := leaf 1356187 l4352
theorem okM4352 : Sound m4352 := leafSound (o:=1356187) (l:=l4352) (by decide +kernel)
def l4384 : List (ℕ × ℕ) := [(0, 1), (103, 1), (663, 1), (703, 0), (1330, 0), (2093, 1), (2340, 1), (3708, 2), (3759, 1), (3885, 1), (4007, 0), (4123, 0), (4329, 0), (4872, 0), (5785, 0), (6211, 0), (6800, 0), (6949, 2), (7541, 1), (8111, 1), (8192, 0), (8360, 2), (9984, 1), (10573, 0), (10610, 1), (10901, 1), (11441, 0), (12054, 0), (12101, 2), (12700, 0), (13023, 1), (13415, 1)]
def m4384 := leaf 1365844 l4384
theorem okM4384 : Sound m4384 := leafSound (o:=1365844) (l:=l4384) (by decide +kernel)
def l4416 : List (ℕ × ℕ) := [(0, 0), (106, 0), (155, 0), (638, 1), (675, 0), (1386, 0), (1568, 0), (2247, 2), (2679, 0), (2777, 0), (2793, 0), (2850, 0), (4487, 1), (4810, 0), (4886, 1), (4961, 1), (5244, 1), (5645, 0), (5759, 1), (6175, 1), (6552, 1), (6937, 2), (7035, 1), (8270, 1), (8492, 0), (8631, 0), (8650, 0), (8737, 0), (9098, 1), (9801, 1), (9966, 0), (10018, 1)]
def m4416 := leaf 1379636 l4416
theorem okM4416 : Sound m4416 := leafSound (o:=1379636) (l:=l4416) (by decide +kernel)
def l4448 : List (ℕ × ℕ) := [(0, 1), (250, 0), (481, 0), (532, 1), (1015, 0), (1199, 0), (1362, 1), (1439, 0), (1444, 0), (1610, 0), (1927, 0), (2041, 1), (2356, 0), (3105, 0), (3119, 1), (3428, 1), (4186, 0), (4296, 1), (4340, 0), (5651, 0), (5833, 1), (6139, 3), (6200, 0), (6386, 0), (7074, 0), (7166, 1), (7926, 0), (8381, 0), (8412, 0), (8531, 1), (8944, 0), (9305, 1)]
def m4448 := leaf 1389817 l4448
theorem okM4448 : Sound m4448 := leafSound (o:=1389817) (l:=l4448) (by decide +kernel)
def l4480 : List (ℕ × ℕ) := [(0, 2), (152, 0), (320, 0), (464, 1), (490, 0), (539, 1), (787, 1), (819, 0), (3055, 1), (3276, 1), (3314, 0), (3477, 0), (3517, 0), (4445, 2), (4809, 1), (5393, 0), (5460, 0), (5794, 2), (5827, 0), (5873, 1), (5889, 0), (6120, 1), (6422, 0), (6524, 1), (6874, 2), (7254, 1), (7938, 2), (8449, 1), (8778, 0), (9152, 1), (9158, 0), (9744, 1)]
def m4480 := leaf 1399570 l4480
theorem okM4480 : Sound m4480 := leafSound (o:=1399570) (l:=l4480) (by decide +kernel)
def l4512 : List (ℕ × ℕ) := [(0, 1), (19, 1), (52, 1), (138, 1), (241, 1), (773, 1), (952, 0), (996, 1), (1430, 0), (1685, 1), (1781, 0), (2096, 0), (2179, 1), (3010, 1), (3463, 0), (3542, 1), (3689, 1), (3775, 2), (3813, 0), (4245, 0), (4300, 0), (5022, 3), (5168, 0), (5619, 1), (5700, 0), (5801, 1), (6107, 0), (6188, 0), (7247, 1), (7467, 1), (7614, 0), (7966, 0)]
def m4512 := leaf 1409349 l4512
theorem okM4512 : Sound m4512 := leafSound (o:=1409349) (l:=l4512) (by decide +kernel)
def l4544 : List (ℕ × ℕ) := [(0, 1), (562, 0), (962, 0), (1209, 0), (1472, 2), (1547, 0), (1648, 0), (1909, 0), (2653, 1), (3339, 0), (3990, 0), (5264, 2), (5402, 0), (5719, 0), (6328, 2), (6732, 1), (7150, 0), (7383, 0), (7894, 0), (8132, 0), (8423, 0), (8540, 0), (8657, 1), (8855, 1), (9025, 0), (9039, 2), (9284, 0), (9299, 0), (9777, 0), (9842, 1), (10741, 2), (10820, 1)]
def m4544 := leaf 1417532 l4544
theorem okM4544 : Sound m4544 := leafSound (o:=1417532) (l:=l4544) (by decide +kernel)
def l4576 : List (ℕ × ℕ) := [(0, 1), (382, 1), (649, 1), (1083, 1), (1503, 0), (1979, 0), (2247, 0), (2510, 0), (2795, 0), (4967, 0), (5192, 0), (5306, 2), (5892, 1), (6582, 1), (6892, 2), (7035, 1), (7492, 0), (7527, 0), (7543, 0), (7803, 0), (7814, 0), (7982, 0), (8089, 2), (8360, 0), (9620, 0), (9907, 1), (10455, 1), (11123, 1), (11261, 1), (11916, 1), (12103, 2), (12212, 0)]
def m4576 := leaf 1428919 l4576
theorem okM4576 : Sound m4576 := leafSound (o:=1428919) (l:=l4576) (by decide +kernel)
def l4608 : List (ℕ × ℕ) := [(0, 0), (221, 0), (242, 1), (389, 0), (1376, 0), (1976, 0), (2025, 0), (2441, 0), (2585, 0), (2972, 0), (3127, 1), (3206, 1), (3241, 0), (3743, 0), (4118, 0), (4167, 0), (4398, 0), (4587, 0), (5149, 1), (5212, 1), (5499, 0), (5719, 0), (5978, 1), (6132, 1), (6339, 0), (6358, 1), (6846, 0), (7093, 0), (7460, 1), (8152, 1), (8958, 0), (10266, 0)]
def m4608 := leaf 1441624 l4608
theorem okM4608 : Sound m4608 := leafSound (o:=1441624) (l:=l4608) (by decide +kernel)
def l4640 : List (ℕ × ℕ) := [(0, 1), (203, 3), (868, 1), (1278, 1), (1591, 0), (1686, 2), (2842, 0), (3051, 0), (3206, 0), (3255, 1), (3621, 1), (3947, 1), (4402, 1), (4440, 1), (4934, 2), (5469, 1), (5597, 1), (5649, 1), (6400, 1), (7440, 0), (7625, 3), (7657, 0), (8108, 2), (8493, 0), (8574, 0), (8640, 1), (9144, 0), (9429, 0), (9646, 0), (9695, 2), (9961, 1), (10304, 0)]
def m4640 := leaf 1451898 l4640
theorem okM4640 : Sound m4640 := leafSound (o:=1451898) (l:=l4640) (by decide +kernel)
def l4672 : List (ℕ × ℕ) := [(0, 0), (101, 0), (154, 1), (614, 1), (633, 2), (684, 1), (1260, 0), (1960, 0), (1997, 0), (2294, 2), (2364, 0), (2586, 1), (2777, 1), (2872, 1), (2882, 0), (3311, 2), (3764, 1), (4042, 0), (4069, 0), (4326, 0), (4639, 1), (5038, 0), (5915, 1), (6538, 0), (6688, 1), (6802, 0), (7044, 0), (7222, 1), (7329, 0), (7556, 2), (8365, 1), (8431, 1)]
def m4672 := leaf 1462815 l4672
theorem okM4672 : Sound m4672 := leafSound (o:=1462815) (l:=l4672) (by decide +kernel)
def l4704 : List (ℕ × ℕ) := [(0, 2), (365, 2), (582, 0), (649, 1), (742, 2), (1114, 2), (1790, 0), (1806, 0), (1860, 0), (1958, 1), (2012, 1), (2052, 0), (2128, 0), (2924, 0), (3592, 0), (4970, 0), (5383, 0), (5586, 1), (6795, 1), (7112, 1), (7600, 1), (7642, 2), (7677, 0), (7717, 2), (8249, 1), (8277, 2), (8459, 0), (9009, 2), (9520, 1), (9618, 1), (9796, 0), (9815, 1)]
def m4704 := leaf 1471329 l4704
theorem okM4704 : Sound m4704 := leafSound (o:=1471329) (l:=l4704) (by decide +kernel)
def l4736 : List (ℕ × ℕ) := [(0, 1), (114, 1), (2735, 0), (2937, 0), (3159, 0), (3273, 0), (3645, 0), (3710, 1), (3887, 1), (4106, 2), (4275, 0), (4538, 0), (4760, 1), (4888, 0), (5084, 0), (5241, 1), (5665, 2), (5773, 1), (5787, 0), (6120, 1), (6307, 0), (6603, 0), (6631, 0), (6951, 0), (7396, 1), (7431, 1), (7432, 0), (7698, 0), (7733, 1), (8059, 1), (8542, 0), (8685, 1)]
def m4736 := leaf 1481286 l4736
theorem okM4736 : Sound m4736 := leafSound (o:=1481286) (l:=l4736) (by decide +kernel)
def l4768 : List (ℕ × ℕ) := [(0, 0), (117, 0), (913, 0), (1556, 0), (1654, 0), (1762, 1), (1843, 0), (1914, 1), (1958, 1), (2509, 0), (2847, 1), (3048, 1), (3323, 0), (3402, 1), (3855, 0), (4216, 0), (5337, 0), (5983, 1), (6037, 0), (6981, 0), (8034, 1), (8160, 1), (8246, 2), (8260, 1), (8311, 0), (8876, 0), (9408, 0), (9460, 2), (10174, 1), (10299, 2), (10426, 1), (10523, 0)]
def m4768 := leaf 1490066 l4768
theorem okM4768 : Sound m4768 := leafSound (o:=1490066) (l:=l4768) (by decide +kernel)
def l4800 : List (ℕ × ℕ) := [(0, 0), (583, 0), (872, 0), (966, 0), (1001, 0), (1962, 1), (2030, 0), (2209, 1), (2286, 1), (2356, 1), (2449, 0), (3170, 0), (3469, 1), (3539, 1), (3667, 0), (3817, 1), (3931, 0), (4155, 1), (4185, 1), (4288, 2), (4368, 0), (4631, 1), (4766, 1), (5464, 1), (6096, 2), (6332, 1), (7028, 2), (7321, 0), (7587, 1), (7842, 1), (8194, 1), (8455, 1)]
def m4800 := leaf 1501108 l4800
theorem okM4800 : Sound m4800 := leafSound (o:=1501108) (l:=l4800) (by decide +kernel)
def l4832 : List (ℕ × ℕ) := [(0, 0), (122, 2), (171, 0), (817, 0), (1039, 1), (1232, 1), (1414, 2), (1972, 1), (2420, 0), (2754, 0), (2857, 1), (4084, 0), (4250, 1), (4516, 0), (4693, 0), (4782, 1), (5278, 2), (5461, 0), (6177, 0), (6228, 0), (6739, 0), (6840, 0), (6916, 0), (6956, 1), (7122, 0), (7502, 1), (7672, 2), (7792, 0), (7827, 0), (8226, 1), (8368, 1), (8582, 1)]
def m4832 := leaf 1509808 l4832
theorem okM4832 : Sound m4832 := leafSound (o:=1509808) (l:=l4832) (by decide +kernel)
def l4864 : List (ℕ × ℕ) := [(0, 1), (79, 1), (1222, 0), (1281, 0), (1300, 1), (1465, 1), (2560, 1), (2760, 0), (2959, 0), (3610, 1), (3654, 2), (3901, 1), (4090, 1), (4242, 0), (4739, 1), (4769, 2), (4772, 2), (4991, 1), (5301, 0), (5434, 1), (5537, 0), (5903, 1), (6302, 0), (6351, 0), (6435, 1), (7032, 1), (7963, 1), (7999, 0), (8061, 0), (8097, 2), (8631, 0), (9172, 2)]
def m4864 := leaf 1518428 l4864
theorem okM4864 : Sound m4864 := leafSound (o:=1518428) (l:=l4864) (by decide +kernel)
def l4896 : List (ℕ × ℕ) := [(0, 1), (302, 1), (609, 0), (649, 1), (973, 0), (1480, 0), (1779, 1), (1860, 0), (2261, 0), (2341, 0), (3573, 0), (3678, 1), (3825, 0), (4002, 1), (4224, 2), (4655, 0), (5223, 1), (5402, 1), (5769, 0), (6065, 2), (6130, 0), (6371, 0), (6686, 0), (6832, 0), (7269, 0), (7638, 0), (7812, 0), (7967, 2), (8114, 1), (8618, 0), (8912, 0), (9311, 0)]
def m4896 := leaf 1528253 l4896
theorem okM4896 : Sound m4896 := leafSound (o:=1528253) (l:=l4896) (by decide +kernel)
def l4928 : List (ℕ × ℕ) := [(0, 1), (236, 2), (455, 1), (526, 0), (773, 0), (1457, 0), (1538, 1), (1590, 1), (2122, 1), (2383, 0), (2576, 0), (3241, 0), (3750, 0), (3913, 1), (3995, 1), (4152, 1), (4361, 0), (4798, 0), (5243, 0), (5346, 0), (6441, 1), (6622, 1), (6889, 0), (7154, 1), (7819, 0), (8232, 0), (8606, 0), (8688, 0), (8949, 1), (9226, 0), (9717, 1), (10197, 0)]
def m4928 := leaf 1537689 l4928
theorem okM4928 : Sound m4928 := leafSound (o:=1537689) (l:=l4928) (by decide +kernel)
def l4960 : List (ℕ × ℕ) := [(0, 1), (511, 1), (951, 0), (2242, 1), (2440, 1), (2547, 0), (2718, 1), (2774, 0), (3418, 1), (3656, 0), (3665, 2), (3952, 1), (4671, 1), (4815, 0), (4862, 0), (4967, 1), (4981, 0), (5282, 0), (5385, 0), (5469, 2), (6311, 1), (6360, 1), (7000, 0), (7202, 0), (7956, 0), (8091, 1), (8140, 0), (8339, 0), (8950, 2), (8957, 1), (9015, 1), (9351, 0)]
def m4960 := leaf 1547959 l4960
theorem okM4960 : Sound m4960 := leafSound (o:=1547959) (l:=l4960) (by decide +kernel)
def l4992 : List (ℕ × ℕ) := [(0, 0), (705, 0), (766, 0), (1599, 0), (1951, 0), (2028, 0), (2054, 0), (2472, 1), (2495, 0), (2796, 1), (4448, 2), (4506, 0), (4655, 1), (4658, 0), (4991, 2), (5192, 0), (6487, 0), (6905, 1), (6916, 0), (7063, 0), (7386, 0), (7880, 2), (8078, 0), (8102, 0), (8765, 1), (8981, 2), (9063, 0), (9182, 1), (9628, 0), (9880, 0), (11422, 1), (11674, 1)]
def m4992 := leaf 1557359 l4992
theorem okM4992 : Sound m4992 := leafSound (o:=1557359) (l:=l4992) (by decide +kernel)
def l5024 : List (ℕ × ℕ) := [(0, 0), (101, 0), (236, 1), (546, 1), (633, 0), (1050, 0), (1718, 0), (1780, 0), (2166, 1), (3612, 0), (3692, 2), (3729, 2), (3901, 1), (4126, 2), (4441, 1), (4490, 0), (4793, 0), (4832, 2), (5106, 1), (5472, 0), (6107, 0), (6501, 0), (6557, 3), (6891, 0), (7849, 0), (8097, 0), (8601, 3), (8645, 0), (8710, 1), (9424, 1), (10057, 1), (10127, 1)]
def m5024 := leaf 1569348 l5024
theorem okM5024 : Sound m5024 := leafSound (o:=1569348) (l:=l5024) (by decide +kernel)
def l5056 : List (ℕ × ℕ) := [(0, 0), (247, 1), (429, 0), (602, 0), (651, 0), (1014, 0), (1045, 1), (1159, 0), (1234, 0), (1672, 0), (1899, 1), (2002, 0), (2209, 1), (2382, 1), (2405, 1), (2573, 1), (3115, 1), (3219, 0), (3541, 0), (3905, 1), (3978, 1), (4307, 1), (4321, 1), (4668, 1), (5292, 0), (5485, 0), (5567, 0), (5618, 1), (6050, 1), (6136, 0), (6174, 1), (6334, 0)]
def m5056 := leaf 1579641 l5056
theorem okM5056 : Sound m5056 := leafSound (o:=1579641) (l:=l5056) (by decide +kernel)
def l5088 : List (ℕ × ℕ) := [(0, 0), (149, 0), (305, 2), (408, 0), (628, 2), (901, 1), (1054, 1), (1377, 0), (1510, 1), (2144, 0), (2275, 1), (2707, 1), (2774, 1), (3113, 0), (3448, 1), (3467, 1), (4835, 0), (4905, 0), (4998, 2), (5089, 0), (5226, 0), (5719, 0), (5765, 2), (5929, 1), (6398, 1), (6727, 0), (6995, 1), (7259, 1), (7541, 1), (7597, 0), (7943, 2), (7961, 0)]
def m5088 := leaf 1586244 l5088
theorem okM5088 : Sound m5088 := leafSound (o:=1586244) (l:=l5088) (by decide +kernel)
def group4096 := (((((m4096 ||| m4128) ||| (m4160 ||| m4192)) ||| ((m4224 ||| m4256) ||| (m4288 ||| m4320))) ||| (((m4352 ||| m4384) ||| (m4416 ||| m4448)) ||| ((m4480 ||| m4512) ||| (m4544 ||| m4576)))) ||| ((((m4608 ||| m4640) ||| (m4672 ||| m4704)) ||| ((m4736 ||| m4768) ||| (m4800 ||| m4832))) ||| (((m4864 ||| m4896) ||| (m4928 ||| m4960)) ||| ((m4992 ||| m5024) ||| (m5056 ||| m5088)))))
theorem okgroup4096 : Sound group4096 := (merge (merge (merge (merge (merge okM4096 okM4128) (merge okM4160 okM4192)) (merge (merge okM4224 okM4256) (merge okM4288 okM4320))) (merge (merge (merge okM4352 okM4384) (merge okM4416 okM4448)) (merge (merge okM4480 okM4512) (merge okM4544 okM4576)))) (merge (merge (merge (merge okM4608 okM4640) (merge okM4672 okM4704)) (merge (merge okM4736 okM4768) (merge okM4800 okM4832))) (merge (merge (merge okM4864 okM4896) (merge okM4928 okM4960)) (merge (merge okM4992 okM5024) (merge okM5056 okM5088)))))
end Chains
