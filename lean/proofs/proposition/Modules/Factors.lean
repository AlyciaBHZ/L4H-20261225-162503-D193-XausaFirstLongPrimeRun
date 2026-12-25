import Masks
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
