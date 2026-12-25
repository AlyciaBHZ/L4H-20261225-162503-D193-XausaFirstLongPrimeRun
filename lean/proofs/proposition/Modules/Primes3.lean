import Primes0
namespace Chains
def z397 (o : ℕ) := repeatMask 397 (rot 397 o (pattern [11, 80, 119, 128, 161, 185, 211, 235, 268, 277, 316, 385])) 13
theorem okZ397 (o : ℕ) : window o (z397 o) := primeWindow (p:=397) (l:=[11, 80, 119, 128, 161, 185, 211, 235, 268, 277, 316, 385]) 13 o (by decide) (by decide) (by decide +kernel)
def z409 (o : ℕ) := repeatMask 409 (rot 409 o (pattern [65, 74, 118, 125, 175, 200, 208, 233, 283, 290, 334, 343])) 13
theorem okZ409 (o : ℕ) : window o (z409 o) := primeWindow (p:=409) (l:=[65, 74, 118, 125, 175, 200, 208, 233, 283, 290, 334, 343]) 13 o (by decide) (by decide) (by decide +kernel)
def z421 (o : ℕ) := repeatMask 421 (rot 421 o (pattern [55, 133, 178, 242, 287, 365])) 13
theorem okZ421 (o : ℕ) : window o (z421 o) := primeWindow (p:=421) (l:=[55, 133, 178, 242, 287, 365]) 13 o (by decide) (by decide) (by decide +kernel)
def z433 (o : ℕ) := repeatMask 433 (rot 433 o (pattern [14, 80, 210, 222, 352, 418])) 13
theorem okZ433 (o : ℕ) : window o (z433 o) := primeWindow (p:=433) (l:=[14, 80, 210, 222, 352, 418]) 13 o (by decide) (by decide) (by decide +kernel)
def z439 (o : ℕ) := repeatMask 439 (rot 439 o (pattern [77, 139, 144, 191, 203, 235, 247, 294, 299, 361])) 13
theorem okZ439 (o : ℕ) : window o (z439 o) := primeWindow (p:=439) (l:=[77, 139, 144, 191, 203, 235, 247, 294, 299, 361]) 13 o (by decide) (by decide) (by decide +kernel)
def z457 (o : ℕ) := repeatMask 457 (rot 457 o (pattern [44, 412])) 13
theorem okZ457 (o : ℕ) : window o (z457 o) := primeWindow (p:=457) (l:=[44, 412]) 13 o (by decide) (by decide) (by decide +kernel)
def z463 (o : ℕ) := repeatMask 463 (rot 463 o (pattern [16, 79, 122, 131, 161, 176, 190, 225, 237, 272, 286, 301, 331, 340, 383, 446])) 13
theorem okZ463 (o : ℕ) : window o (z463 o) := primeWindow (p:=463) (l:=[16, 79, 122, 131, 161, 176, 190, 225, 237, 272, 286, 301, 331, 340, 383, 446]) 13 o (by decide) (by decide) (by decide +kernel)
def z487 (o : ℕ) := repeatMask 487 (rot 487 o (pattern [77, 409])) 13
theorem okZ487 (o : ℕ) : window o (z487 o) := primeWindow (p:=487) (l:=[77, 409]) 13 o (by decide) (by decide) (by decide +kernel)
def z499 (o : ℕ) := repeatMask 499 (rot 499 o (pattern [46, 452])) 13
theorem okZ499 (o : ℕ) : window o (z499 o) := primeWindow (p:=499) (l:=[46, 452]) 13 o (by decide) (by decide) (by decide +kernel)
def z523 (o : ℕ) := repeatMask 523 (rot 523 o (pattern [13, 89, 165, 182, 194, 196, 214, 249, 273, 308, 326, 328, 340, 357, 433, 509])) 12
theorem okZ523 (o : ℕ) : window o (z523 o) := primeWindow (p:=523) (l:=[13, 89, 165, 182, 194, 196, 214, 249, 273, 308, 326, 328, 340, 357, 433, 509]) 12 o (by decide) (by decide) (by decide +kernel)
def z541 (o : ℕ) := repeatMask 541 (rot 541 o (pattern [19, 54, 131, 160, 163, 189, 204, 207, 222, 223, 265, 275, 317, 318, 333, 336, 351, 377, 380, 409, 486, 521])) 12
theorem okZ541 (o : ℕ) : window o (z541 o) := primeWindow (p:=541) (l:=[19, 54, 131, 160, 163, 189, 204, 207, 222, 223, 265, 275, 317, 318, 333, 336, 351, 377, 380, 409, 486, 521]) 12 o (by decide) (by decide) (by decide +kernel)
def z547 (o : ℕ) := repeatMask 547 (rot 547 o (pattern [13, 20, 34, 96, 126, 136, 139, 178, 184, 192, 231, 232, 273, 314, 315, 354, 362, 368, 407, 410, 420, 450, 512, 526, 533])) 12
theorem okZ547 (o : ℕ) : window o (z547 o) := primeWindow (p:=547) (l:=[13, 20, 34, 96, 126, 136, 139, 178, 184, 192, 231, 232, 273, 314, 315, 354, 362, 368, 407, 410, 420, 450, 512, 526, 533]) 12 o (by decide) (by decide) (by decide +kernel)
def z571 (o : ℕ) := repeatMask 571 (rot 571 o (pattern [36, 96, 143, 176, 195, 252, 318, 375, 394, 427, 474, 534])) 12
theorem okZ571 (o : ℕ) : window o (z571 o) := primeWindow (p:=571) (l:=[36, 96, 143, 176, 195, 252, 318, 375, 394, 427, 474, 534]) 12 o (by decide) (by decide) (by decide +kernel)
def z577 (o : ℕ) := repeatMask 577 (rot 577 o (pattern [94, 116, 126, 153, 172, 247, 263, 275, 285, 291, 301, 313, 329, 404, 423, 450, 460, 482])) 12
theorem okZ577 (o : ℕ) : window o (z577 o) := primeWindow (p:=577) (l:=[94, 116, 126, 153, 172, 247, 263, 275, 285, 291, 301, 313, 329, 404, 423, 450, 460, 482]) 12 o (by decide) (by decide) (by decide +kernel)
def z601 (o : ℕ) := repeatMask 601 (rot 601 o (pattern [121, 208, 262, 338, 392, 479])) 12
theorem okZ601 (o : ℕ) : window o (z601 o) := primeWindow (p:=601) (l:=[121, 208, 262, 338, 392, 479]) 12 o (by decide) (by decide) (by decide +kernel)
def z607 (o : ℕ) := repeatMask 607 (rot 607 o (pattern [16, 59, 101, 272, 334, 505, 547, 590])) 12
theorem okZ607 (o : ℕ) : window o (z607 o) := primeWindow (p:=607) (l:=[16, 59, 101, 272, 334, 505, 547, 590]) 12 o (by decide) (by decide) (by decide +kernel)
def z613 (o : ℕ) := repeatMask 613 (rot 613 o (pattern [8, 13, 72, 77, 97, 123, 147, 178, 182, 190, 260, 301, 311, 352, 422, 430, 434, 465, 489, 515, 535, 540, 599, 604])) 12
theorem okZ613 (o : ℕ) : window o (z613 o) := primeWindow (p:=613) (l:=[8, 13, 72, 77, 97, 123, 147, 178, 182, 190, 260, 301, 311, 352, 422, 430, 434, 465, 489, 515, 535, 540, 599, 604]) 12 o (by decide) (by decide) (by decide +kernel)
def z619 (o : ℕ) := repeatMask 619 (rot 619 o (pattern [80, 290, 328, 538])) 12
theorem okZ619 (o : ℕ) : window o (z619 o) := primeWindow (p:=619) (l:=[80, 290, 328, 538]) 12 o (by decide) (by decide) (by decide +kernel)
def z631 (o : ℕ) := repeatMask 631 (rot 631 o (pattern [14, 65, 103, 105, 126, 143, 150, 163, 223, 227, 230, 269, 361, 400, 403, 407, 467, 480, 487, 504, 525, 527, 565, 616])) 12
theorem okZ631 (o : ℕ) : window o (z631 o) := primeWindow (p:=631) (l:=[14, 65, 103, 105, 126, 143, 150, 163, 223, 227, 230, 269, 361, 400, 403, 407, 467, 480, 487, 504, 525, 527, 565, 616]) 12 o (by decide) (by decide) (by decide +kernel)
def z643 (o : ℕ) := repeatMask 643 (rot 643 o (pattern [33, 117, 163, 273, 303, 339, 369, 479, 525, 609])) 12
theorem okZ643 (o : ℕ) : window o (z643 o) := primeWindow (p:=643) (l:=[33, 117, 163, 273, 303, 339, 369, 479, 525, 609]) 12 o (by decide) (by decide) (by decide +kernel)
def z661 (o : ℕ) := repeatMask 661 (rot 661 o (pattern [121, 152, 508, 539])) 12
theorem okZ661 (o : ℕ) : window o (z661 o) := primeWindow (p:=661) (l:=[121, 152, 508, 539]) 12 o (by decide) (by decide) (by decide +kernel)
def z673 (o : ℕ) := repeatMask 673 (rot 673 o (pattern [309, 363])) 12
theorem okZ673 (o : ℕ) : window o (z673 o) := primeWindow (p:=673) (l:=[309, 363]) 12 o (by decide) (by decide) (by decide +kernel)
def z691 (o : ℕ) := repeatMask 691 (rot 691 o (pattern [16, 84, 121, 187, 251, 272, 319, 371, 418, 439, 503, 569, 606, 674])) 12
theorem okZ691 (o : ℕ) : window o (z691 o) := primeWindow (p:=691) (l:=[16, 84, 121, 187, 251, 272, 319, 371, 418, 439, 503, 569, 606, 674]) 12 o (by decide) (by decide) (by decide +kernel)
def z709 (o : ℕ) := repeatMask 709 (rot 709 o (pattern [160, 548])) 12
theorem okZ709 (o : ℕ) : window o (z709 o) := primeWindow (p:=709) (l:=[160, 548]) 12 o (by decide) (by decide) (by decide +kernel)
def z727 (o : ℕ) := repeatMask 727 (rot 727 o (pattern [10, 45, 53, 110, 147, 148, 158, 191, 322, 404, 535, 568, 578, 579, 616, 673, 681, 716])) 12
theorem okZ727 (o : ℕ) : window o (z727 o) := primeWindow (p:=727) (l:=[10, 45, 53, 110, 147, 148, 158, 191, 322, 404, 535, 568, 578, 579, 616, 673, 681, 716]) 12 o (by decide) (by decide) (by decide +kernel)
def z733 (o : ℕ) := repeatMask 733 (rot 733 o (pattern [102, 121, 611, 630])) 12
theorem okZ733 (o : ℕ) : window o (z733 o) := primeWindow (p:=733) (l:=[102, 121, 611, 630]) 12 o (by decide) (by decide) (by decide +kernel)
def z739 (o : ℕ) := repeatMask 739 (rot 739 o (pattern [139, 341, 351, 387, 397, 599])) 12
theorem okZ739 (o : ℕ) : window o (z739 o) := primeWindow (p:=739) (l:=[139, 341, 351, 387, 397, 599]) 12 o (by decide) (by decide) (by decide +kernel)
def z751 (o : ℕ) := repeatMask 751 (rot 751 o (pattern [274, 476])) 12
theorem okZ751 (o : ℕ) : window o (z751 o) := primeWindow (p:=751) (l:=[274, 476]) 12 o (by decide) (by decide) (by decide +kernel)
def z757 (o : ℕ) := repeatMask 757 (rot 757 o (pattern [261, 495])) 12
theorem okZ757 (o : ℕ) : window o (z757 o) := primeWindow (p:=757) (l:=[261, 495]) 12 o (by decide) (by decide) (by decide +kernel)
def z769 (o : ℕ) := repeatMask 769 (rot 769 o (pattern [54, 105, 136, 176, 364, 376, 392, 404, 592, 632, 663, 714])) 12
theorem okZ769 (o : ℕ) : window o (z769 o) := primeWindow (p:=769) (l:=[54, 105, 136, 176, 364, 376, 392, 404, 592, 632, 663, 714]) 12 o (by decide) (by decide) (by decide +kernel)
def z787 (o : ℕ) := repeatMask 787 (rot 787 o (pattern [126, 211, 575, 660])) 12
theorem okZ787 (o : ℕ) : window o (z787 o) := primeWindow (p:=787) (l:=[126, 211, 575, 660]) 12 o (by decide) (by decide) (by decide +kernel)
def z811 (o : ℕ) := repeatMask 811 (rot 811 o (pattern [43, 103, 153, 169, 266, 304, 345, 398, 412, 465, 506, 544, 641, 657, 707, 767])) 12
theorem okZ811 (o : ℕ) : window o (z811 o) := primeWindow (p:=811) (l:=[43, 103, 153, 169, 266, 304, 345, 398, 412, 465, 506, 544, 641, 657, 707, 767]) 12 o (by decide) (by decide) (by decide +kernel)
def z823 (o : ℕ) := repeatMask 823 (rot 823 o (pattern [61, 332, 337, 399, 423, 485, 490, 761])) 12
theorem okZ823 (o : ℕ) : window o (z823 o) := primeWindow (p:=823) (l:=[61, 332, 337, 399, 423, 485, 490, 761]) 12 o (by decide) (by decide) (by decide +kernel)
def z829 (o : ℕ) := repeatMask 829 (rot 829 o (pattern [43, 123, 148, 197, 234, 330, 498, 594, 631, 680, 705, 785])) 12
theorem okZ829 (o : ℕ) : window o (z829 o) := primeWindow (p:=829) (l:=[43, 123, 148, 197, 234, 330, 498, 594, 631, 680, 705, 785]) 12 o (by decide) (by decide) (by decide +kernel)
def z853 (o : ℕ) := repeatMask 853 (rot 853 o (pattern [73, 224, 628, 779])) 12
theorem okZ853 (o : ℕ) : window o (z853 o) := primeWindow (p:=853) (l:=[73, 224, 628, 779]) 12 o (by decide) (by decide) (by decide +kernel)
def z859 (o : ℕ) := repeatMask 859 (rot 859 o (pattern [199, 277, 303, 317, 541, 555, 581, 659])) 12
theorem okZ859 (o : ℕ) : window o (z859 o) := primeWindow (p:=859) (l:=[199, 277, 303, 317, 541, 555, 581, 659]) 12 o (by decide) (by decide) (by decide +kernel)
def part36 (o : ℕ) := ((((z397 o) ||| ((z409 o) ||| (z421 o))) ||| ((z433 o) ||| ((z439 o) ||| (z457 o)))) ||| (((z463 o) ||| ((z487 o) ||| (z499 o))) ||| ((z523 o) ||| ((z541 o) ||| (z547 o)))))
theorem okpart36 (o : ℕ) : window o (part36 o) := (combine (combine (combine (okZ397 o) (combine (okZ409 o) (okZ421 o))) (combine (okZ433 o) (combine (okZ439 o) (okZ457 o)))) (combine (combine (okZ463 o) (combine (okZ487 o) (okZ499 o))) (combine (okZ523 o) (combine (okZ541 o) (okZ547 o)))))
def part48 (o : ℕ) := ((((z571 o) ||| ((z577 o) ||| (z601 o))) ||| ((z607 o) ||| ((z613 o) ||| (z619 o)))) ||| (((z631 o) ||| ((z643 o) ||| (z661 o))) ||| ((z673 o) ||| ((z691 o) ||| (z709 o)))))
theorem okpart48 (o : ℕ) : window o (part48 o) := (combine (combine (combine (okZ571 o) (combine (okZ577 o) (okZ601 o))) (combine (okZ607 o) (combine (okZ613 o) (okZ619 o)))) (combine (combine (okZ631 o) (combine (okZ643 o) (okZ661 o))) (combine (okZ673 o) (combine (okZ691 o) (okZ709 o)))))
def part60 (o : ℕ) := ((((z727 o) ||| ((z733 o) ||| (z739 o))) ||| ((z751 o) ||| ((z757 o) ||| (z769 o)))) ||| (((z787 o) ||| ((z811 o) ||| (z823 o))) ||| ((z829 o) ||| ((z853 o) ||| (z859 o)))))
theorem okpart60 (o : ℕ) : window o (part60 o) := (combine (combine (combine (okZ727 o) (combine (okZ733 o) (okZ739 o))) (combine (okZ751 o) (combine (okZ757 o) (okZ769 o)))) (combine (combine (okZ787 o) (combine (okZ811 o) (okZ823 o))) (combine (okZ829 o) (combine (okZ853 o) (okZ859 o)))))
end Chains
