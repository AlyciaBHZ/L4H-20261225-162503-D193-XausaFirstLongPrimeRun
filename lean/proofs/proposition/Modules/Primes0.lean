import Chunks
namespace Chains
def z7 (o : ℕ) := repeatMask 7 (rot 7 o (pattern [1, 3, 5])) 19
theorem okZ7 (o : ℕ) : window o (z7 o) := primeWindow (p:=7) (l:=[1, 3, 5]) 19 o (by decide) (by decide) (by decide +kernel)
def z13 (o : ℕ) := repeatMask 13 (rot 13 o (pattern [4, 5, 7, 8])) 18
theorem okZ13 (o : ℕ) : window o (z13 o) := primeWindow (p:=13) (l:=[4, 5, 7, 8]) 18 o (by decide) (by decide) (by decide +kernel)
def z19 (o : ℕ) := repeatMask 19 (rot 19 o (pattern [1, 2, 3, 4, 6, 9, 12, 14, 15, 16, 17])) 17
theorem okZ19 (o : ℕ) : window o (z19 o) := primeWindow (p:=19) (l:=[1, 2, 3, 4, 6, 9, 12, 14, 15, 16, 17]) 17 o (by decide) (by decide) (by decide +kernel)
def z31 (o : ℕ) := repeatMask 31 (rot 31 o (pattern [1, 2, 6, 8, 9, 11, 14, 16, 19, 21, 22, 24, 28, 29])) 17
theorem okZ31 (o : ℕ) : window o (z31 o) := primeWindow (p:=31) (l:=[1, 2, 6, 8, 9, 11, 14, 16, 19, 21, 22, 24, 28, 29]) 17 o (by decide) (by decide) (by decide +kernel)
def z37 (o : ℕ) := repeatMask 37 (rot 37 o (pattern [3, 33])) 16
theorem okZ37 (o : ℕ) : window o (z37 o) := primeWindow (p:=37) (l:=[3, 33]) 16 o (by decide) (by decide) (by decide +kernel)
def z43 (o : ℕ) := repeatMask 43 (rot 43 o (pattern [16, 26])) 16
theorem okZ43 (o : ℕ) : window o (z43 o) := primeWindow (p:=43) (l:=[16, 26]) 16 o (by decide) (by decide) (by decide +kernel)
def z61 (o : ℕ) := repeatMask 61 (rot 61 o (pattern [4, 7, 53, 56])) 16
theorem okZ61 (o : ℕ) : window o (z61 o) := primeWindow (p:=61) (l:=[4, 7, 53, 56]) 16 o (by decide) (by decide) (by decide +kernel)
def z67 (o : ℕ) := repeatMask 67 (rot 67 o (pattern [3, 12, 31, 35, 54, 63])) 15
theorem okZ67 (o : ℕ) : window o (z67 o) := primeWindow (p:=67) (l:=[3, 12, 31, 35, 54, 63]) 15 o (by decide) (by decide) (by decide +kernel)
def z73 (o : ℕ) := repeatMask 73 (rot 73 o (pattern [7, 10, 15, 16, 19, 21, 24, 35, 37, 48, 51, 53, 56, 57, 62, 65])) 15
theorem okZ73 (o : ℕ) : window o (z73 o) := primeWindow (p:=73) (l:=[7, 10, 15, 16, 19, 21, 24, 35, 37, 48, 51, 53, 56, 57, 62, 65]) 15 o (by decide) (by decide) (by decide +kernel)
def z79 (o : ℕ) := repeatMask 79 (rot 79 o (pattern [4, 9, 11, 17, 18, 20, 21, 25, 38, 40, 53, 57, 58, 60, 61, 67, 69, 74])) 15
theorem okZ79 (o : ℕ) : window o (z79 o) := primeWindow (p:=79) (l:=[4, 9, 11, 17, 18, 20, 21, 25, 38, 40, 53, 57, 58, 60, 61, 67, 69, 74]) 15 o (by decide) (by decide) (by decide +kernel)
def z97 (o : ℕ) := repeatMask 97 (rot 97 o (pattern [4, 20, 76, 92])) 15
theorem okZ97 (o : ℕ) : window o (z97 o) := primeWindow (p:=97) (l:=[4, 20, 76, 92]) 15 o (by decide) (by decide) (by decide +kernel)
def z103 (o : ℕ) := repeatMask 103 (rot 103 o (pattern [15, 39, 63, 87])) 15
theorem okZ103 (o : ℕ) : window o (z103 o) := primeWindow (p:=103) (l:=[15, 39, 63, 87]) 15 o (by decide) (by decide) (by decide +kernel)
def z109 (o : ℕ) := repeatMask 109 (rot 109 o (pattern [51, 57])) 15
theorem okZ109 (o : ℕ) : window o (z109 o) := primeWindow (p:=109) (l:=[51, 57]) 15 o (by decide) (by decide) (by decide +kernel)
def z127 (o : ℕ) := repeatMask 127 (rot 127 o (pattern [1, 2, 6, 22, 53, 58, 60, 66, 68, 73, 104, 120, 124, 125])) 15
theorem okZ127 (o : ℕ) : window o (z127 o) := primeWindow (p:=127) (l:=[1, 2, 6, 22, 53, 58, 60, 66, 68, 73, 104, 120, 124, 125]) 15 o (by decide) (by decide) (by decide +kernel)
def z139 (o : ℕ) := repeatMask 139 (rot 139 o (pattern [24, 25, 34, 44, 60, 66, 69, 72, 78, 94, 104, 113, 114])) 14
theorem okZ139 (o : ℕ) : window o (z139 o) := primeWindow (p:=139) (l:=[24, 25, 34, 44, 60, 66, 69, 72, 78, 94, 104, 113, 114]) 14 o (by decide) (by decide) (by decide +kernel)
def z151 (o : ℕ) := repeatMask 151 (rot 151 o (pattern [39, 111])) 14
theorem okZ151 (o : ℕ) : window o (z151 o) := primeWindow (p:=151) (l:=[39, 111]) 14 o (by decide) (by decide) (by decide +kernel)
def z157 (o : ℕ) := repeatMask 157 (rot 157 o (pattern [7, 17, 56, 68, 71, 85, 88, 100, 139, 149])) 14
theorem okZ157 (o : ℕ) : window o (z157 o) := primeWindow (p:=157) (l:=[7, 17, 56, 68, 71, 85, 88, 100, 139, 149]) 14 o (by decide) (by decide) (by decide +kernel)
def z163 (o : ℕ) := repeatMask 163 (rot 163 o (pattern [2, 6, 12, 13, 17, 19, 22, 23, 42, 43, 63, 99, 119, 120, 139, 140, 143, 145, 149, 150, 156, 160])) 14
theorem okZ163 (o : ℕ) : window o (z163 o) := primeWindow (p:=163) (l:=[2, 6, 12, 13, 17, 19, 22, 23, 42, 43, 63, 99, 119, 120, 139, 140, 143, 145, 149, 150, 156, 160]) 14 o (by decide) (by decide) (by decide +kernel)
def z181 (o : ℕ) := repeatMask 181 (rot 181 o (pattern [14, 27, 29, 32, 34, 38, 76, 79, 101, 104, 142, 146, 148, 151, 153, 166])) 14
theorem okZ181 (o : ℕ) : window o (z181 o) := primeWindow (p:=181) (l:=[14, 27, 29, 32, 34, 38, 76, 79, 101, 104, 142, 146, 148, 151, 153, 166]) 14 o (by decide) (by decide) (by decide +kernel)
def z193 (o : ℕ) := repeatMask 193 (rot 193 o (pattern [92, 100])) 14
theorem okZ193 (o : ℕ) : window o (z193 o) := primeWindow (p:=193) (l:=[92, 100]) 14 o (by decide) (by decide) (by decide +kernel)
def z199 (o : ℕ) := repeatMask 199 (rot 199 o (pattern [35, 40, 48, 72, 82, 96, 98, 100, 102, 116, 126, 150, 158, 163])) 14
theorem okZ199 (o : ℕ) : window o (z199 o) := primeWindow (p:=199) (l:=[35, 40, 48, 72, 82, 96, 98, 100, 102, 116, 126, 150, 158, 163]) 14 o (by decide) (by decide) (by decide +kernel)
def z211 (o : ℕ) := repeatMask 211 (rot 211 o (pattern [65, 145])) 14
theorem okZ211 (o : ℕ) : window o (z211 o) := primeWindow (p:=211) (l:=[65, 145]) 14 o (by decide) (by decide) (by decide +kernel)
def z223 (o : ℕ) := repeatMask 223 (rot 223 o (pattern [17, 27, 59, 83, 86, 87, 88, 99, 123, 134, 135, 136, 139, 163, 195, 205])) 14
theorem okZ223 (o : ℕ) : window o (z223 o) := primeWindow (p:=223) (l:=[17, 27, 59, 83, 86, 87, 88, 99, 123, 134, 135, 136, 139, 163, 195, 205]) 14 o (by decide) (by decide) (by decide +kernel)
def z229 (o : ℕ) := repeatMask 229 (rot 229 o (pattern [28, 31, 50, 55, 103, 125, 173, 178, 197, 200])) 14
theorem okZ229 (o : ℕ) : window o (z229 o) := primeWindow (p:=229) (l:=[28, 31, 50, 55, 103, 125, 173, 178, 197, 200]) 14 o (by decide) (by decide) (by decide +kernel)
def z241 (o : ℕ) := repeatMask 241 (rot 241 o (pattern [85, 115, 125, 155])) 14
theorem okZ241 (o : ℕ) : window o (z241 o) := primeWindow (p:=241) (l:=[85, 115, 125, 155]) 14 o (by decide) (by decide) (by decide +kernel)
def z271 (o : ℕ) := repeatMask 271 (rot 271 o (pattern [9, 75, 195, 261])) 13
theorem okZ271 (o : ℕ) : window o (z271 o) := primeWindow (p:=271) (l:=[9, 75, 195, 261]) 13 o (by decide) (by decide) (by decide +kernel)
def z277 (o : ℕ) := repeatMask 277 (rot 277 o (pattern [17, 24, 29, 39, 43, 46, 51, 53, 101, 104, 117, 159, 172, 175, 223, 225, 230, 233, 237, 247, 252, 259])) 13
theorem okZ277 (o : ℕ) : window o (z277 o) := primeWindow (p:=277) (l:=[17, 24, 29, 39, 43, 46, 51, 53, 101, 104, 117, 159, 172, 175, 223, 225, 230, 233, 237, 247, 252, 259]) 13 o (by decide) (by decide) (by decide +kernel)
def z283 (o : ℕ) := repeatMask 283 (rot 283 o (pattern [7, 47, 56, 79, 85, 122, 160, 197, 203, 226, 235, 275])) 13
theorem okZ283 (o : ℕ) : window o (z283 o) := primeWindow (p:=283) (l:=[7, 47, 56, 79, 85, 122, 160, 197, 203, 226, 235, 275]) 13 o (by decide) (by decide) (by decide +kernel)
def z307 (o : ℕ) := repeatMask 307 (rot 307 o (pattern [14, 64, 96, 127, 137, 169, 179, 210, 242, 292])) 13
theorem okZ307 (o : ℕ) : window o (z307 o) := primeWindow (p:=307) (l:=[14, 64, 96, 127, 137, 169, 179, 210, 242, 292]) 13 o (by decide) (by decide) (by decide +kernel)
def z313 (o : ℕ) := repeatMask 313 (rot 313 o (pattern [1, 2, 6, 17, 42, 68, 71, 99, 115, 118, 122, 190, 194, 197, 213, 241, 244, 270, 295, 306, 310, 311])) 13
theorem okZ313 (o : ℕ) : window o (z313 o) := primeWindow (p:=313) (l:=[1, 2, 6, 17, 42, 68, 71, 99, 115, 118, 122, 190, 194, 197, 213, 241, 244, 270, 295, 306, 310, 311]) 13 o (by decide) (by decide) (by decide +kernel)
def z331 (o : ℕ) := repeatMask 331 (rot 331 o (pattern [10, 320])) 13
theorem okZ331 (o : ℕ) : window o (z331 o) := primeWindow (p:=331) (l:=[10, 320]) 13 o (by decide) (by decide) (by decide +kernel)
def z337 (o : ℕ) := repeatMask 337 (rot 337 o (pattern [69, 267])) 13
theorem okZ337 (o : ℕ) : window o (z337 o) := primeWindow (p:=337) (l:=[69, 267]) 13 o (by decide) (by decide) (by decide +kernel)
def z349 (o : ℕ) := repeatMask 349 (rot 349 o (pattern [33, 74, 75, 273, 274, 315])) 13
theorem okZ349 (o : ℕ) : window o (z349 o) := primeWindow (p:=349) (l:=[33, 74, 75, 273, 274, 315]) 13 o (by decide) (by decide) (by decide +kernel)
def z367 (o : ℕ) := repeatMask 367 (rot 367 o (pattern [16, 94, 272, 350])) 13
theorem okZ367 (o : ℕ) : window o (z367 o) := primeWindow (p:=367) (l:=[16, 94, 272, 350]) 13 o (by decide) (by decide) (by decide +kernel)
def z373 (o : ℕ) := repeatMask 373 (rot 373 o (pattern [16, 29, 37, 85, 100, 128, 149, 223, 244, 272, 287, 335, 343, 356])) 13
theorem okZ373 (o : ℕ) : window o (z373 o) := primeWindow (p:=373) (l:=[16, 29, 37, 85, 100, 128, 149, 223, 244, 272, 287, 335, 343, 356]) 13 o (by decide) (by decide) (by decide +kernel)
def z379 (o : ℕ) := repeatMask 379 (rot 379 o (pattern [143, 235])) 13
theorem okZ379 (o : ℕ) : window o (z379 o) := primeWindow (p:=379) (l:=[143, 235]) 13 o (by decide) (by decide) (by decide +kernel)
def part0 (o : ℕ) := ((((z7 o) ||| ((z13 o) ||| (z19 o))) ||| ((z31 o) ||| ((z37 o) ||| (z43 o)))) ||| (((z61 o) ||| ((z67 o) ||| (z73 o))) ||| ((z79 o) ||| ((z97 o) ||| (z103 o)))))
theorem okpart0 (o : ℕ) : window o (part0 o) := (combine (combine (combine (okZ7 o) (combine (okZ13 o) (okZ19 o))) (combine (okZ31 o) (combine (okZ37 o) (okZ43 o)))) (combine (combine (okZ61 o) (combine (okZ67 o) (okZ73 o))) (combine (okZ79 o) (combine (okZ97 o) (okZ103 o)))))
def part12 (o : ℕ) := ((((z109 o) ||| ((z127 o) ||| (z139 o))) ||| ((z151 o) ||| ((z157 o) ||| (z163 o)))) ||| (((z181 o) ||| ((z193 o) ||| (z199 o))) ||| ((z211 o) ||| ((z223 o) ||| (z229 o)))))
theorem okpart12 (o : ℕ) : window o (part12 o) := (combine (combine (combine (okZ109 o) (combine (okZ127 o) (okZ139 o))) (combine (okZ151 o) (combine (okZ157 o) (okZ163 o)))) (combine (combine (okZ181 o) (combine (okZ193 o) (okZ199 o))) (combine (okZ211 o) (combine (okZ223 o) (okZ229 o)))))
def part24 (o : ℕ) := ((((z241 o) ||| ((z271 o) ||| (z277 o))) ||| ((z283 o) ||| ((z307 o) ||| (z313 o)))) ||| (((z331 o) ||| ((z337 o) ||| (z349 o))) ||| ((z367 o) ||| ((z373 o) ||| (z379 o)))))
theorem okpart24 (o : ℕ) : window o (part24 o) := (combine (combine (combine (okZ241 o) (combine (okZ271 o) (okZ277 o))) (combine (okZ283 o) (combine (okZ307 o) (okZ313 o)))) (combine (combine (okZ331 o) (combine (okZ337 o) (okZ349 o))) (combine (okZ367 o) (combine (okZ373 o) (okZ379 o)))))
end Chains
