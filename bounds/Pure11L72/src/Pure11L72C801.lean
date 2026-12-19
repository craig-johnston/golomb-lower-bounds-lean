import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229400 : CertTree := (.conflictDup 2 4 5 9)
theorem t229400_ok : checkTreeNode 11 72 17 [2,1,16,10,7,8,4,9,5,6] [] [] t229400 = true := by
  decide +kernel
def t229399 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229399_ok : checkTreeNode 11 72 17 [2,1,0,10,7,8,4,9,5,6] [16] [] t229399 = true := by
  decide +kernel
def t227498 : CertTree := (.conflictDup 2 5 7 10)
theorem t227498_ok : checkTreeNode 11 72 16 [2,1,8,13,6,10,4,15,7,5] [] [] t227498 = true := by
  decide +kernel
def t227497 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t227497_ok : checkTreeNode 11 72 16 [2,1,8,13,6,10,4,0,7,5] [15] [] t227497 = true := by
  decide +kernel
def t227496 : CertTree := (.branch false t229399 [(2,t229400)])
theorem t227496_ok : checkTreeNode 11 72 16 [2,1,0,10,7,8,4,9,5,6] [] [] t227496 = true := by
  dsimp only [t227496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229399_ok,t229400_ok]
  decide +kernel
def t223918 : CertTree := (.branch false t227497 [(7,t227498)])
theorem t223918_ok : checkTreeNode 11 72 15 [2,1,8,13,6,10,4,0,7,5] [] [] t223918 = true := by
  dsimp only [t223918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227497_ok,t227498_ok]
  decide +kernel
def t223917 : CertTree := (.conflictDup 2 4 8 10)
theorem t223917_ok : checkTreeNode 11 72 15 [2,1,7,12,6,11,4,9,14,5] [] [] t223917 = true := by
  decide +kernel
def t223916 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t223916_ok : checkTreeNode 11 72 15 [2,1,7,12,6,11,4,9,0,5] [14] [] t223916 = true := by
  decide +kernel
def t223915 : CertTree := (.advance 4 6 t227496)
theorem t223915_ok : checkTreeNode 11 72 15 [2,1,0,10,7,8,4,9,5,6] [] [] t223915 = true := by
  dsimp only [t223915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227496_ok]
  decide +kernel
def t215445 : CertTree := (.conflictDup 5 7 7 9)
theorem t215445_ok : checkTreeNode 11 72 14 [2,1,8,0,6,13,4,10,7,5] [] [] t215445 = true := by
  decide +kernel
def t215444 : CertTree := (.conflictDup 1 4 7 10)
theorem t215444_ok : checkTreeNode 11 72 14 [2,1,8,13,6,0,4,10,7,5] [] [] t215444 = true := by
  decide +kernel
def t215443 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t215443_ok : checkTreeNode 11 72 14 [2,1,8,0,6,0,4,10,7,5] [13] [] t215443 = true := by
  decide +kernel
def t215442 : CertTree := (.conflictDup 4 7 7 9)
theorem t215442_ok : checkTreeNode 11 72 14 [2,1,8,0,6,10,4,13,7,5] [] [] t215442 = true := by
  decide +kernel
def t215441 : CertTree := (.advance 5 7 t223918)
theorem t215441_ok : checkTreeNode 11 72 14 [2,1,8,13,6,10,4,0,7,5] [] [] t215441 = true := by
  dsimp only [t215441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223918_ok]
  decide +kernel
def t215440 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t215440_ok : checkTreeNode 11 72 14 [2,1,8,0,6,10,4,0,7,5] [13] [] t215440 = true := by
  decide +kernel
def t215439 : CertTree := (.conflictDup 1 5 7 10)
theorem t215439_ok : checkTreeNode 11 72 14 [2,1,8,10,6,0,4,13,7,5] [] [] t215439 = true := by
  decide +kernel
def t215438 : CertTree := (.conflictDup 1 4 4 6)
theorem t215438_ok : checkTreeNode 11 72 14 [2,1,8,10,6,13,4,0,7,5] [] [] t215438 = true := by
  decide +kernel
def t215437 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t215437_ok : checkTreeNode 11 72 14 [2,1,8,10,6,0,4,0,7,5] [13] [] t215437 = true := by
  decide +kernel
def t215436 : CertTree := (.conflictDup 2 4 7 9)
theorem t215436_ok : checkTreeNode 11 72 14 [2,1,7,13,6,12,4,11,9,5] [] [] t215436 = true := by
  decide +kernel
def t215435 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t215435_ok : checkTreeNode 11 72 14 [2,1,7,0,6,12,4,11,9,5] [13] [] t215435 = true := by
  decide +kernel
def t215434 : CertTree := (.conflictDup 0 4 7 9)
theorem t215434_ok : checkTreeNode 11 72 14 [2,1,7,12,6,11,4,13,9,5] [] [] t215434 = true := by
  decide +kernel
def t215433 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t215433_ok : checkTreeNode 11 72 14 [2,1,7,12,6,11,4,0,9,5] [13] [] t215433 = true := by
  decide +kernel
def t215432 : CertTree := (.branch false t223916 [(8,t223917)])
theorem t215432_ok : checkTreeNode 11 72 14 [2,1,7,12,6,11,4,9,0,5] [] [] t215432 = true := by
  dsimp only [t215432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223916_ok,t223917_ok]
  decide +kernel
def t215431 : CertTree := (.advance 7 9 t223915)
theorem t215431_ok : checkTreeNode 11 72 14 [2,1,0,10,7,8,4,9,5,6] [] [] t215431 = true := by
  dsimp only [t215431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223915_ok]
  decide +kernel
def t215430 : CertTree := (.conflictDup 2 5 7 10)
theorem t215430_ok : checkTreeNode 11 72 14 [2,1,9,8,7,0,4,13,5,6] [] [] t215430 = true := by
  decide +kernel
def t215429 : CertTree := (.conflictDup 2 4 5 7)
theorem t215429_ok : checkTreeNode 11 72 14 [2,1,9,8,7,13,4,0,5,6] [] [] t215429 = true := by
  decide +kernel
def t215428 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t215428_ok : checkTreeNode 11 72 14 [2,1,9,8,7,0,4,0,5,6] [13] [] t215428 = true := by
  decide +kernel
def t198091 : CertTree := (.branch false t215443 [(3,t215444),(5,t215445)])
theorem t198091_ok : checkTreeNode 11 72 13 [2,1,8,0,6,0,4,10,7,5] [] [] t198091 = true := by
  dsimp only [t198091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215443_ok,t215444_ok,t215445_ok]
  decide +kernel
def t198090 : CertTree := (.branch false t215440 [(3,t215441),(7,t215442)])
theorem t198090_ok : checkTreeNode 11 72 13 [2,1,8,0,6,10,4,0,7,5] [] [] t198090 = true := by
  dsimp only [t198090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215440_ok,t215441_ok,t215442_ok]
  decide +kernel
def t198089 : CertTree := (.branch false t215437 [(5,t215438),(7,t215439)])
theorem t198089_ok : checkTreeNode 11 72 13 [2,1,8,10,6,0,4,0,7,5] [] [] t198089 = true := by
  dsimp only [t198089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215437_ok,t215438_ok,t215439_ok]
  decide +kernel
def t198088 : CertTree := (.branch false t215435 [(3,t215436)])
theorem t198088_ok : checkTreeNode 11 72 13 [2,1,7,0,6,12,4,11,9,5] [] [] t198088 = true := by
  dsimp only [t198088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215435_ok,t215436_ok]
  decide +kernel
def t198087 : CertTree := (.conflictDup 2 5 7 10)
theorem t198087_ok : checkTreeNode 11 72 13 [2,1,7,12,6,0,4,11,9,5] [] [] t198087 = true := by
  decide +kernel
def t198086 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198086_ok : checkTreeNode 11 72 13 [2,1,7,0,6,0,4,11,9,5] [12] [] t198086 = true := by
  decide +kernel
def t198085 : CertTree := (.conflictDup 4 7 7 9)
theorem t198085_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,4,12,9,5] [] [] t198085 = true := by
  decide +kernel
def t198084 : CertTree := (.branch false t215433 [(7,t215434)])
theorem t198084_ok : checkTreeNode 11 72 13 [2,1,7,12,6,11,4,0,9,5] [] [] t198084 = true := by
  dsimp only [t198084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215433_ok,t215434_ok]
  decide +kernel
def t198083 : CertTree := (.dual 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] [])
theorem t198083_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,4,0,9,5] [12] [] t198083 = true := by
  decide +kernel
def t198082 : CertTree := (.conflictDup 0 4 7 9)
theorem t198082_ok : checkTreeNode 11 72 13 [2,1,7,11,6,0,4,12,9,5] [] [] t198082 = true := by
  decide +kernel
def t198081 : CertTree := (.conflictDup 2 4 4 6)
theorem t198081_ok : checkTreeNode 11 72 13 [2,1,7,11,6,12,4,0,9,5] [] [] t198081 = true := by
  decide +kernel
def t198080 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t198080_ok : checkTreeNode 11 72 13 [2,1,7,11,6,0,4,0,9,5] [12] [] t198080 = true := by
  decide +kernel
def t198079 : CertTree := (.conflictDup 5 7 8 10)
theorem t198079_ok : checkTreeNode 11 72 13 [2,1,7,0,6,12,4,9,11,5] [] [] t198079 = true := by
  decide +kernel
def t198078 : CertTree := (.conflictDup 2 5 7 10)
theorem t198078_ok : checkTreeNode 11 72 13 [2,1,7,12,6,0,4,9,11,5] [] [] t198078 = true := by
  decide +kernel
def t198077 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198077_ok : checkTreeNode 11 72 13 [2,1,7,0,6,0,4,9,11,5] [12] [] t198077 = true := by
  decide +kernel
def t198076 : CertTree := (.conflictDup 4 6 8 10)
theorem t198076_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,4,9,12,5] [] [] t198076 = true := by
  decide +kernel
def t198075 : CertTree := (.advance 6 8 t215432)
theorem t198075_ok : checkTreeNode 11 72 13 [2,1,7,12,6,11,4,9,0,5] [] [] t198075 = true := by
  dsimp only [t198075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215432_ok]
  decide +kernel
def t198074 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198074_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,4,9,0,5] [12] [] t198074 = true := by
  decide +kernel
def t198073 : CertTree := (.conflictDup 6 8 8 10)
theorem t198073_ok : checkTreeNode 11 72 13 [2,1,7,0,6,9,4,12,11,5] [] [] t198073 = true := by
  decide +kernel
def t198072 : CertTree := (.conflictDup 2 4 4 7)
theorem t198072_ok : checkTreeNode 11 72 13 [2,1,7,12,6,9,4,0,11,5] [] [] t198072 = true := by
  decide +kernel
def t198071 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t198071_ok : checkTreeNode 11 72 13 [2,1,7,0,6,9,4,0,11,5] [12] [] t198071 = true := by
  decide +kernel
def t198070 : CertTree := (.advance 6 8 t215431)
theorem t198070_ok : checkTreeNode 11 72 13 [2,1,0,10,7,8,4,9,5,6] [] [] t198070 = true := by
  dsimp only [t198070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215431_ok]
  decide +kernel
def t198069 : CertTree := (.branch false t215428 [(5,t215429),(7,t215430)])
theorem t198069_ok : checkTreeNode 11 72 13 [2,1,9,8,7,0,4,0,5,6] [] [] t198069 = true := by
  dsimp only [t198069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215428_ok,t215429_ok,t215430_ok]
  decide +kernel
def t170239 : CertTree := (.advance 8 10 t198091)
theorem t170239_ok : checkTreeNode 11 72 12 [2,1,8,0,6,0,4,10,7,5] [] [] t170239 = true := by
  dsimp only [t170239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198091_ok]
  decide +kernel
def t170238 : CertTree := (.advance 8 10 t198090)
theorem t170238_ok : checkTreeNode 11 72 12 [2,1,8,0,6,10,4,0,7,5] [] [] t170238 = true := by
  dsimp only [t170238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198090_ok]
  decide +kernel
def t170237 : CertTree := (.advance 8 10 t198089)
theorem t170237_ok : checkTreeNode 11 72 12 [2,1,8,10,6,0,4,0,7,5] [] [] t170237 = true := by
  dsimp only [t170237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198089_ok]
  decide +kernel
def t170236 : CertTree := (.branch false t198086 [(3,t198087),(5,t198088)])
theorem t170236_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,4,11,9,5] [] [] t170236 = true := by
  dsimp only [t170236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198086_ok,t198087_ok,t198088_ok]
  decide +kernel
def t170235 : CertTree := (.branch false t198083 [(3,t198084),(7,t198085)])
theorem t170235_ok : checkTreeNode 11 72 12 [2,1,7,0,6,11,4,0,9,5] [] [] t170235 = true := by
  dsimp only [t170235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198083_ok,t198084_ok,t198085_ok]
  decide +kernel
def t170234 : CertTree := (.branch false t198080 [(5,t198081),(7,t198082)])
theorem t170234_ok : checkTreeNode 11 72 12 [2,1,7,11,6,0,4,0,9,5] [] [] t170234 = true := by
  dsimp only [t170234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198080_ok,t198081_ok,t198082_ok]
  decide +kernel
def t170233 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t170233_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,4,0,9,5] [11] [] t170233 = true := by
  decide +kernel
def t170232 : CertTree := (.branch false t198077 [(3,t198078),(5,t198079)])
theorem t170232_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,4,9,11,5] [] [] t170232 = true := by
  dsimp only [t170232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198077_ok,t198078_ok,t198079_ok]
  decide +kernel
def t170231 : CertTree := (.branch false t198074 [(3,t198075),(8,t198076)])
theorem t170231_ok : checkTreeNode 11 72 12 [2,1,7,0,6,11,4,9,0,5] [] [] t170231 = true := by
  dsimp only [t170231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198074_ok,t198075_ok,t198076_ok]
  decide +kernel
def t170230 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t170230_ok : checkTreeNode 11 72 12 [2,1,7,11,6,0,4,9,0,5] [] [] t170230 = true := by
  decide +kernel
def t170229 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t170229_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,4,9,0,5] [11] [] t170229 = true := by
  decide +kernel
def t170228 : CertTree := (.branch false t198071 [(3,t198072),(7,t198073)])
theorem t170228_ok : checkTreeNode 11 72 12 [2,1,7,0,6,9,4,0,11,5] [] [] t170228 = true := by
  dsimp only [t170228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198071_ok,t198072_ok,t198073_ok]
  decide +kernel
def t170227 : CertTree := (.conflictDup 4 6 6 8)
theorem t170227_ok : checkTreeNode 11 72 12 [2,1,7,0,6,9,4,11,0,5] [] [] t170227 = true := by
  decide +kernel
def t170226 : CertTree := (.conflictDup 1 4 4 7)
theorem t170226_ok : checkTreeNode 11 72 12 [2,1,7,11,6,9,4,0,0,5] [] [] t170226 = true := by
  decide +kernel
def t170225 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t170225_ok : checkTreeNode 11 72 12 [2,1,7,0,6,9,4,0,0,5] [11] [] t170225 = true := by
  decide +kernel
def t170224 : CertTree := (.advance 5 7 t198070)
theorem t170224_ok : checkTreeNode 11 72 12 [2,1,0,10,7,8,4,9,5,6] [] [] t170224 = true := by
  dsimp only [t170224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198070_ok]
  decide +kernel
def t170223 : CertTree := (.advance 0 3 t198069)
theorem t170223_ok : checkTreeNode 11 72 12 [2,1,9,8,7,0,4,0,5,6] [] [] t170223 = true := by
  dsimp only [t170223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198069_ok]
  decide +kernel
def t134043 : CertTree := (.conflictDup 4 6 7 9)
theorem t134043_ok : checkTreeNode 11 72 11 [2,1,0,8,6,10,4,9,7,5] [] [] t134043 = true := by
  decide +kernel
def t134042 : CertTree := (.conflictDup 0 4 7 10)
theorem t134042_ok : checkTreeNode 11 72 11 [2,1,10,8,6,0,4,9,7,5] [] [] t134042 = true := by
  decide +kernel
def t134041 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134041_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,4,9,7,5] [10] [] t134041 = true := by
  decide +kernel
def t134040 : CertTree := (.conflictDup 3 5 6 8)
theorem t134040_ok : checkTreeNode 11 72 11 [2,1,0,8,6,9,4,10,7,5] [] [] t134040 = true := by
  decide +kernel
def t134039 : CertTree := (.conflictDup 0 3 5 7)
theorem t134039_ok : checkTreeNode 11 72 11 [2,1,10,8,6,9,4,0,7,5] [] [] t134039 = true := by
  decide +kernel
def t134038 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134038_ok : checkTreeNode 11 72 11 [2,1,0,8,6,9,4,0,7,5] [10] [] t134038 = true := by
  decide +kernel
def t134037 : CertTree := (.advance 0 3 t170239)
theorem t134037_ok : checkTreeNode 11 72 11 [2,1,8,0,6,0,4,10,7,5] [] [] t134037 = true := by
  dsimp only [t134037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170239_ok]
  decide +kernel
def t134036 : CertTree := (.advance 0 3 t170238)
theorem t134036_ok : checkTreeNode 11 72 11 [2,1,8,0,6,10,4,0,7,5] [] [] t134036 = true := by
  dsimp only [t134036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170238_ok]
  decide +kernel
def t134035 : CertTree := (.advance 0 3 t170237)
theorem t134035_ok : checkTreeNode 11 72 11 [2,1,8,10,6,0,4,0,7,5] [] [] t134035 = true := by
  dsimp only [t134035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170237_ok]
  decide +kernel
def t134034 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t134034_ok : checkTreeNode 11 72 11 [2,1,8,0,6,0,4,0,7,5] [10] [] t134034 = true := by
  decide +kernel
def t134033 : CertTree := (.conflictDup 3 5 8 10)
theorem t134033_ok : checkTreeNode 11 72 11 [2,1,0,9,6,8,4,7,10,5] [] [] t134033 = true := by
  decide +kernel
def t134032 : CertTree := (.conflictDup 1 3 6 8)
theorem t134032_ok : checkTreeNode 11 72 11 [2,1,10,9,6,8,4,7,0,5] [] [] t134032 = true := by
  decide +kernel
def t134031 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134031_ok : checkTreeNode 11 72 11 [2,1,0,9,6,8,4,7,0,5] [10] [] t134031 = true := by
  decide +kernel
def t134030 : CertTree := (.conflictDup 4 6 8 10)
theorem t134030_ok : checkTreeNode 11 72 11 [2,1,0,8,6,9,4,7,10,5] [] [] t134030 = true := by
  decide +kernel
def t134029 : CertTree := (.conflictDup 1 3 6 8)
theorem t134029_ok : checkTreeNode 11 72 11 [2,1,10,8,6,9,4,7,0,5] [] [] t134029 = true := by
  decide +kernel
def t134028 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134028_ok : checkTreeNode 11 72 11 [2,1,0,8,6,9,4,7,0,5] [10] [] t134028 = true := by
  decide +kernel
def t134027 : CertTree := (.conflictDup 3 5 8 10)
theorem t134027_ok : checkTreeNode 11 72 11 [2,1,0,9,6,7,4,8,10,5] [] [] t134027 = true := by
  decide +kernel
def t134026 : CertTree := (.conflictDup 2 4 5 8)
theorem t134026_ok : checkTreeNode 11 72 11 [2,1,10,9,6,7,4,8,0,5] [] [] t134026 = true := by
  decide +kernel
def t134025 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134025_ok : checkTreeNode 11 72 11 [2,1,0,9,6,7,4,8,0,5] [10] [] t134025 = true := by
  decide +kernel
def t134024 : CertTree := (.conflictDup 5 7 8 10)
theorem t134024_ok : checkTreeNode 11 72 11 [2,1,0,7,6,10,4,8,9,5] [] [] t134024 = true := by
  decide +kernel
def t134023 : CertTree := (.conflictDup 2 4 7 9)
theorem t134023_ok : checkTreeNode 11 72 11 [2,1,10,7,6,0,4,8,9,5] [] [] t134023 = true := by
  decide +kernel
def t134022 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134022_ok : checkTreeNode 11 72 11 [2,1,0,7,6,0,4,8,9,5] [10] [] t134022 = true := by
  decide +kernel
def t134021 : CertTree := (.branch false t170233 [(3,t170234),(5,t170235),(7,t170236)])
theorem t134021_ok : checkTreeNode 11 72 11 [2,1,7,0,6,0,4,0,9,5] [] [] t134021 = true := by
  dsimp only [t134021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170233_ok,t170234_ok,t170235_ok,t170236_ok]
  decide +kernel
def t134020 : CertTree := (.branch false t170229 [(3,t170230),(5,t170231),(8,t170232)])
theorem t134020_ok : checkTreeNode 11 72 11 [2,1,7,0,6,0,4,9,0,5] [] [] t134020 = true := by
  dsimp only [t134020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170229_ok,t170230_ok,t170231_ok,t170232_ok]
  decide +kernel
def t134019 : CertTree := (.branch false t170225 [(3,t170226),(7,t170227),(8,t170228)])
theorem t134019_ok : checkTreeNode 11 72 11 [2,1,7,0,6,9,4,0,0,5] [] [] t134019 = true := by
  dsimp only [t134019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170225_ok,t170226_ok,t170227_ok,t170228_ok]
  decide +kernel
def t134018 : CertTree := (.conflictDup 3 5 5 7)
theorem t134018_ok : checkTreeNode 11 72 11 [2,1,0,6,8,10,4,9,7,5] [] [] t134018 = true := by
  decide +kernel
def t134017 : CertTree := (.conflictDup 2 4 7 9)
theorem t134017_ok : checkTreeNode 11 72 11 [2,1,10,6,8,0,4,9,7,5] [] [] t134017 = true := by
  decide +kernel
def t134016 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134016_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,4,9,7,5] [10] [] t134016 = true := by
  decide +kernel
def t134015 : CertTree := (.conflictDup 4 6 7 9)
theorem t134015_ok : checkTreeNode 11 72 11 [2,1,0,6,8,9,4,10,7,5] [] [] t134015 = true := by
  decide +kernel
def t134014 : CertTree := (.conflictDup 0 3 5 7)
theorem t134014_ok : checkTreeNode 11 72 11 [2,1,10,6,8,9,4,0,7,5] [] [] t134014 = true := by
  decide +kernel
def t134013 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134013_ok : checkTreeNode 11 72 11 [2,1,0,6,8,9,4,0,7,5] [10] [] t134013 = true := by
  decide +kernel
def t134012 : CertTree := (.conflictDup 3 5 7 9)
theorem t134012_ok : checkTreeNode 11 72 11 [2,1,0,6,10,8,4,7,9,5] [] [] t134012 = true := by
  decide +kernel
def t134011 : CertTree := (.conflictDup 2 4 7 9)
theorem t134011_ok : checkTreeNode 11 72 11 [2,1,10,6,0,8,4,7,9,5] [] [] t134011 = true := by
  decide +kernel
def t134010 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134010_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,4,7,9,5] [10] [] t134010 = true := by
  decide +kernel
def t134009 : CertTree := (.conflictDup 3 5 8 10)
theorem t134009_ok : checkTreeNode 11 72 11 [2,1,0,6,9,8,4,7,10,5] [] [] t134009 = true := by
  decide +kernel
def t134008 : CertTree := (.conflictDup 1 3 6 8)
theorem t134008_ok : checkTreeNode 11 72 11 [2,1,10,6,9,8,4,7,0,5] [] [] t134008 = true := by
  decide +kernel
def t134007 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134007_ok : checkTreeNode 11 72 11 [2,1,0,6,9,8,4,7,0,5] [10] [] t134007 = true := by
  decide +kernel
def t134006 : CertTree := (.conflictDup 4 6 7 9)
theorem t134006_ok : checkTreeNode 11 72 11 [2,1,0,6,8,9,4,7,10,5] [] [] t134006 = true := by
  decide +kernel
def t134005 : CertTree := (.conflictDup 1 3 6 8)
theorem t134005_ok : checkTreeNode 11 72 11 [2,1,10,6,8,9,4,7,0,5] [] [] t134005 = true := by
  decide +kernel
def t134004 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134004_ok : checkTreeNode 11 72 11 [2,1,0,6,8,9,4,7,0,5] [10] [] t134004 = true := by
  decide +kernel
def t134003 : CertTree := (.conflictDup 3 6 6 9)
theorem t134003_ok : checkTreeNode 11 72 11 [2,1,0,6,9,7,4,10,8,5] [] [] t134003 = true := by
  decide +kernel
def t134002 : CertTree := (.conflictDup 0 3 8 10)
theorem t134002_ok : checkTreeNode 11 72 11 [2,1,10,6,9,7,4,0,8,5] [] [] t134002 = true := by
  decide +kernel
def t134001 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134001_ok : checkTreeNode 11 72 11 [2,1,0,6,9,7,4,0,8,5] [10] [] t134001 = true := by
  decide +kernel
def t134000 : CertTree := (.conflictDup 4 6 7 9)
theorem t134000_ok : checkTreeNode 11 72 11 [2,1,0,6,10,7,4,8,9,5] [] [] t134000 = true := by
  decide +kernel
def t133999 : CertTree := (.conflictDup 1 4 7 9)
theorem t133999_ok : checkTreeNode 11 72 11 [2,1,10,6,0,7,4,8,9,5] [] [] t133999 = true := by
  decide +kernel
def t133998 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133998_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,4,8,9,5] [10] [] t133998 = true := by
  decide +kernel
def t133997 : CertTree := (.conflictDup 3 5 8 10)
theorem t133997_ok : checkTreeNode 11 72 11 [2,1,0,6,9,7,4,8,10,5] [] [] t133997 = true := by
  decide +kernel
def t133996 : CertTree := (.conflictDup 0 4 5 8)
theorem t133996_ok : checkTreeNode 11 72 11 [2,1,10,6,9,7,4,8,0,5] [] [] t133996 = true := by
  decide +kernel
def t133995 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133995_ok : checkTreeNode 11 72 11 [2,1,0,6,9,7,4,8,0,5] [10] [] t133995 = true := by
  decide +kernel
def t133994 : CertTree := (.conflictDup 4 6 8 10)
theorem t133994_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,4,9,10,5] [] [] t133994 = true := by
  decide +kernel
def t133993 : CertTree := (.conflictDup 0 3 6 8)
theorem t133993_ok : checkTreeNode 11 72 11 [2,1,10,6,8,7,4,9,0,5] [] [] t133993 = true := by
  decide +kernel
def t133992 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133992_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,4,9,0,5] [10] [] t133992 = true := by
  decide +kernel
def t133991 : CertTree := (.conflictDup 5 7 8 10)
theorem t133991_ok : checkTreeNode 11 72 11 [2,1,0,6,7,10,4,8,9,5] [] [] t133991 = true := by
  decide +kernel
def t133990 : CertTree := (.conflictDup 1 4 7 9)
theorem t133990_ok : checkTreeNode 11 72 11 [2,1,10,6,7,0,4,8,9,5] [] [] t133990 = true := by
  decide +kernel
def t133989 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133989_ok : checkTreeNode 11 72 11 [2,1,0,6,7,0,4,8,9,5] [10] [] t133989 = true := by
  decide +kernel
def t133988 : CertTree := (.conflictDup 6 8 8 10)
theorem t133988_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,4,10,9,5] [] [] t133988 = true := by
  decide +kernel
def t133987 : CertTree := (.conflictDup 0 4 4 7)
theorem t133987_ok : checkTreeNode 11 72 11 [2,1,10,6,7,8,4,0,9,5] [] [] t133987 = true := by
  decide +kernel
def t133986 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133986_ok : checkTreeNode 11 72 11 [2,1,0,6,7,8,4,0,9,5] [10] [] t133986 = true := by
  decide +kernel
def t133985 : CertTree := (.conflictDup 4 6 6 9)
theorem t133985_ok : checkTreeNode 11 72 11 [2,1,0,9,7,10,4,8,5,6] [] [] t133985 = true := by
  decide +kernel
def t133984 : CertTree := (.conflictDup 1 3 8 10)
theorem t133984_ok : checkTreeNode 11 72 11 [2,1,10,9,7,0,4,8,5,6] [] [] t133984 = true := by
  decide +kernel
def t133983 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133983_ok : checkTreeNode 11 72 11 [2,1,0,9,7,0,4,8,5,6] [10] [] t133983 = true := by
  decide +kernel
def t133982 : CertTree := (.advance 8 10 t170224)
theorem t133982_ok : checkTreeNode 11 72 11 [2,1,0,10,7,8,4,9,5,6] [] [] t133982 = true := by
  dsimp only [t133982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170224_ok]
  decide +kernel
def t133981 : CertTree := (.conflictDup 1 3 8 10)
theorem t133981_ok : checkTreeNode 11 72 11 [2,1,10,0,7,8,4,9,5,6] [] [] t133981 = true := by
  decide +kernel
def t133980 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t133980_ok : checkTreeNode 11 72 11 [2,1,0,0,7,8,4,9,5,6] [10] [] t133980 = true := by
  decide +kernel
def t133979 : CertTree := (.conflictDup 4 6 7 9)
theorem t133979_ok : checkTreeNode 11 72 11 [2,1,0,9,7,8,4,10,5,6] [] [] t133979 = true := by
  decide +kernel
def t133978 : CertTree := (.conflictDup 1 3 8 10)
theorem t133978_ok : checkTreeNode 11 72 11 [2,1,10,9,7,8,4,0,5,6] [] [] t133978 = true := by
  decide +kernel
def t133977 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133977_ok : checkTreeNode 11 72 11 [2,1,0,9,7,8,4,0,5,6] [10] [] t133977 = true := by
  decide +kernel
def t133976 : CertTree := (.conflictDup 5 7 7 9)
theorem t133976_ok : checkTreeNode 11 72 11 [2,1,0,8,7,10,4,9,5,6] [] [] t133976 = true := by
  decide +kernel
def t133975 : CertTree := (.conflictDup 1 3 8 10)
theorem t133975_ok : checkTreeNode 11 72 11 [2,1,10,8,7,0,4,9,5,6] [] [] t133975 = true := by
  decide +kernel
def t133974 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133974_ok : checkTreeNode 11 72 11 [2,1,0,8,7,0,4,9,5,6] [10] [] t133974 = true := by
  decide +kernel
def t133973 : CertTree := (.conflictDup 3 5 7 9)
theorem t133973_ok : checkTreeNode 11 72 11 [2,1,0,8,7,9,4,10,5,6] [] [] t133973 = true := by
  decide +kernel
def t133972 : CertTree := (.conflictDup 1 3 8 10)
theorem t133972_ok : checkTreeNode 11 72 11 [2,1,10,8,7,9,4,0,5,6] [] [] t133972 = true := by
  decide +kernel
def t133971 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133971_ok : checkTreeNode 11 72 11 [2,1,0,8,7,9,4,0,5,6] [10] [] t133971 = true := by
  decide +kernel
def t133970 : CertTree := (.advance 8 10 t170223)
theorem t133970_ok : checkTreeNode 11 72 11 [2,1,9,8,7,0,4,0,5,6] [] [] t133970 = true := by
  dsimp only [t133970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170223_ok]
  decide +kernel
def t133969 : CertTree := (.conflictDup 4 6 7 10)
theorem t133969_ok : checkTreeNode 11 72 11 [2,1,0,7,9,10,4,8,5,6] [] [] t133969 = true := by
  decide +kernel
def t133968 : CertTree := (.conflictDup 1 3 8 10)
theorem t133968_ok : checkTreeNode 11 72 11 [2,1,10,7,9,0,4,8,5,6] [] [] t133968 = true := by
  decide +kernel
def t133967 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133967_ok : checkTreeNode 11 72 11 [2,1,0,7,9,0,4,8,5,6] [10] [] t133967 = true := by
  decide +kernel
def t133966 : CertTree := (.conflictDup 4 6 6 9)
theorem t133966_ok : checkTreeNode 11 72 11 [2,1,0,7,10,8,4,9,5,6] [] [] t133966 = true := by
  decide +kernel
def t133965 : CertTree := (.conflictDup 1 3 8 10)
theorem t133965_ok : checkTreeNode 11 72 11 [2,1,10,7,0,8,4,9,5,6] [] [] t133965 = true := by
  decide +kernel
def t133964 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133964_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,4,9,5,6] [10] [] t133964 = true := by
  decide +kernel
def t133963 : CertTree := (.conflictDup 4 7 7 10)
theorem t133963_ok : checkTreeNode 11 72 11 [2,1,0,7,9,8,4,10,5,6] [] [] t133963 = true := by
  decide +kernel
def t133962 : CertTree := (.conflictDup 1 3 8 10)
theorem t133962_ok : checkTreeNode 11 72 11 [2,1,10,7,9,8,4,0,5,6] [] [] t133962 = true := by
  decide +kernel
def t133961 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133961_ok : checkTreeNode 11 72 11 [2,1,0,7,9,8,4,0,5,6] [10] [] t133961 = true := by
  decide +kernel
def t133960 : CertTree := (.conflictDup 5 7 7 9)
theorem t133960_ok : checkTreeNode 11 72 11 [2,1,0,7,8,10,4,9,5,6] [] [] t133960 = true := by
  decide +kernel
def t133959 : CertTree := (.conflictDup 1 3 8 10)
theorem t133959_ok : checkTreeNode 11 72 11 [2,1,10,7,8,0,4,9,5,6] [] [] t133959 = true := by
  decide +kernel
def t133958 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133958_ok : checkTreeNode 11 72 11 [2,1,0,7,8,0,4,9,5,6] [10] [] t133958 = true := by
  decide +kernel
def t133957 : CertTree := (.conflictDup 4 7 7 10)
theorem t133957_ok : checkTreeNode 11 72 11 [2,1,0,7,8,9,4,10,5,6] [] [] t133957 = true := by
  decide +kernel
def t133956 : CertTree := (.conflictDup 1 3 8 10)
theorem t133956_ok : checkTreeNode 11 72 11 [2,1,10,7,8,9,4,0,5,6] [] [] t133956 = true := by
  decide +kernel
def t133955 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133955_ok : checkTreeNode 11 72 11 [2,1,0,7,8,9,4,0,5,6] [10] [] t133955 = true := by
  decide +kernel
def t94696 : CertTree := (.branch false t134041 [(2,t134042),(5,t134043)])
theorem t94696_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,4,9,7,5] [] [] t94696 = true := by
  dsimp only [t94696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134041_ok,t134042_ok,t134043_ok]
  decide +kernel
def t94695 : CertTree := (.branch false t134038 [(2,t134039),(7,t134040)])
theorem t94695_ok : checkTreeNode 11 72 10 [2,1,0,8,6,9,4,0,7,5] [] [] t94695 = true := by
  dsimp only [t94695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134038_ok,t134039_ok,t134040_ok]
  decide +kernel
def t94694 : CertTree := (.conflictDup 0 3 8 10)
theorem t94694_ok : checkTreeNode 11 72 10 [2,1,9,8,6,0,4,0,7,5] [] [] t94694 = true := by
  decide +kernel
def t94693 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t94693_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,4,0,7,5] [9] [] t94693 = true := by
  decide +kernel
def t94692 : CertTree := (.branch false t134034 [(3,t134035),(5,t134036),(7,t134037)])
theorem t94692_ok : checkTreeNode 11 72 10 [2,1,8,0,6,0,4,0,7,5] [] [] t94692 = true := by
  dsimp only [t94692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134034_ok,t134035_ok,t134036_ok,t134037_ok]
  decide +kernel
def t94691 : CertTree := (.conflictDup 5 7 8 10)
theorem t94691_ok : checkTreeNode 11 72 10 [2,1,0,0,6,9,4,7,8,5] [] [] t94691 = true := by
  decide +kernel
def t94690 : CertTree := (.conflictDup 3 5 7 9)
theorem t94690_ok : checkTreeNode 11 72 10 [2,1,0,9,6,0,4,7,8,5] [] [] t94690 = true := by
  decide +kernel
def t94689 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t94689_ok : checkTreeNode 11 72 10 [2,1,9,0,6,0,4,7,8,5] [] [] t94689 = true := by
  decide +kernel
def t94688 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94688_ok : checkTreeNode 11 72 10 [2,1,0,0,6,0,4,7,8,5] [9] [] t94688 = true := by
  decide +kernel
def t94687 : CertTree := (.conflictDup 4 6 8 10)
theorem t94687_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,4,7,9,5] [] [] t94687 = true := by
  decide +kernel
def t94686 : CertTree := (.branch false t134031 [(2,t134032),(8,t134033)])
theorem t94686_ok : checkTreeNode 11 72 10 [2,1,0,9,6,8,4,7,0,5] [] [] t94686 = true := by
  dsimp only [t94686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134031_ok,t134032_ok,t134033_ok]
  decide +kernel
def t94685 : CertTree := (.conflictDup 0 3 5 7)
theorem t94685_ok : checkTreeNode 11 72 10 [2,1,9,0,6,8,4,7,0,5] [] [] t94685 = true := by
  decide +kernel
def t94684 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94684_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,4,7,0,5] [9] [] t94684 = true := by
  decide +kernel
def t94683 : CertTree := (.conflictDup 3 5 8 10)
theorem t94683_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,4,7,9,5] [] [] t94683 = true := by
  decide +kernel
def t94682 : CertTree := (.branch false t134028 [(2,t134029),(8,t134030)])
theorem t94682_ok : checkTreeNode 11 72 10 [2,1,0,8,6,9,4,7,0,5] [] [] t94682 = true := by
  dsimp only [t94682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134028_ok,t134029_ok,t134030_ok]
  decide +kernel
def t94681 : CertTree := (.dual 10001 [(833,p 0x54a4a0524e4473143988),(834,p 0x54a4a04a4e3c73143188)] [])
theorem t94681_ok : checkTreeNode 11 72 10 [2,1,9,8,6,0,4,7,0,5] [] [] t94681 = true := by
  decide +kernel
def t94680 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t94680_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,4,7,0,5] [9] [] t94680 = true := by
  decide +kernel
def t94679 : CertTree := (.conflictDup 4 7 7 9)
theorem t94679_ok : checkTreeNode 11 72 10 [2,1,0,0,6,7,4,8,9,5] [] [] t94679 = true := by
  decide +kernel
def t94678 : CertTree := (.branch false t134025 [(2,t134026),(8,t134027)])
theorem t94678_ok : checkTreeNode 11 72 10 [2,1,0,9,6,7,4,8,0,5] [] [] t94678 = true := by
  dsimp only [t94678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134025_ok,t134026_ok,t134027_ok]
  decide +kernel
def t94677 : CertTree := (.conflictDup 0 3 6 8)
theorem t94677_ok : checkTreeNode 11 72 10 [2,1,9,0,6,7,4,8,0,5] [] [] t94677 = true := by
  decide +kernel
def t94676 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94676_ok : checkTreeNode 11 72 10 [2,1,0,0,6,7,4,8,0,5] [9] [] t94676 = true := by
  decide +kernel
def t94675 : CertTree := (.conflictDup 3 5 8 10)
theorem t94675_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,4,0,9,5] [] [] t94675 = true := by
  decide +kernel
def t94674 : CertTree := (.conflictDup 4 6 6 8)
theorem t94674_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,4,9,0,5] [] [] t94674 = true := by
  decide +kernel
def t94673 : CertTree := (.conflictDup 2 4 4 7)
theorem t94673_ok : checkTreeNode 11 72 10 [2,1,9,8,6,7,4,0,0,5] [] [] t94673 = true := by
  decide +kernel
def t94672 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94672_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,4,0,0,5] [9] [] t94672 = true := by
  decide +kernel
def t94671 : CertTree := (.branch false t134022 [(2,t134023),(5,t134024)])
theorem t94671_ok : checkTreeNode 11 72 10 [2,1,0,7,6,0,4,8,9,5] [] [] t94671 = true := by
  dsimp only [t94671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134022_ok,t134023_ok,t134024_ok]
  decide +kernel
def t94670 : CertTree := (.conflictDup 3 5 5 7)
theorem t94670_ok : checkTreeNode 11 72 10 [2,1,0,7,6,9,4,8,0,5] [] [] t94670 = true := by
  decide +kernel
def t94669 : CertTree := (.conflictDup 0 3 6 8)
theorem t94669_ok : checkTreeNode 11 72 10 [2,1,9,7,6,0,4,8,0,5] [] [] t94669 = true := by
  decide +kernel
def t94668 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t94668_ok : checkTreeNode 11 72 10 [2,1,0,7,6,0,4,8,0,5] [9] [] t94668 = true := by
  decide +kernel
def t94667 : CertTree := (.conflictDup 4 6 8 10)
theorem t94667_ok : checkTreeNode 11 72 10 [2,1,0,7,6,8,4,0,9,5] [] [] t94667 = true := by
  decide +kernel
def t94666 : CertTree := (.conflictDup 3 5 6 8)
theorem t94666_ok : checkTreeNode 11 72 10 [2,1,0,7,6,8,4,9,0,5] [] [] t94666 = true := by
  decide +kernel
def t94665 : CertTree := (.conflictDup 0 3 5 7)
theorem t94665_ok : checkTreeNode 11 72 10 [2,1,9,7,6,8,4,0,0,5] [] [] t94665 = true := by
  decide +kernel
def t94664 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94664_ok : checkTreeNode 11 72 10 [2,1,0,7,6,8,4,0,0,5] [9] [] t94664 = true := by
  decide +kernel
def t94663 : CertTree := (.advance 0 3 t134021)
theorem t94663_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,4,0,9,5] [] [] t94663 = true := by
  dsimp only [t94663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134021_ok]
  decide +kernel
def t94662 : CertTree := (.advance 0 3 t134020)
theorem t94662_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,4,9,0,5] [] [] t94662 = true := by
  dsimp only [t94662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134020_ok]
  decide +kernel
def t94661 : CertTree := (.advance 0 3 t134019)
theorem t94661_ok : checkTreeNode 11 72 10 [2,1,7,0,6,9,4,0,0,5] [] [] t94661 = true := by
  dsimp only [t94661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134019_ok]
  decide +kernel
def t94660 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t94660_ok : checkTreeNode 11 72 10 [2,1,7,9,6,0,4,0,0,5] [] [] t94660 = true := by
  decide +kernel
def t94659 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t94659_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,4,0,0,5] [9] [] t94659 = true := by
  decide +kernel
def t94658 : CertTree := (.branch false t134016 [(2,t134017),(5,t134018)])
theorem t94658_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,4,9,7,5] [] [] t94658 = true := by
  dsimp only [t94658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134016_ok,t134017_ok,t134018_ok]
  decide +kernel
def t94657 : CertTree := (.branch false t134013 [(2,t134014),(7,t134015)])
theorem t94657_ok : checkTreeNode 11 72 10 [2,1,0,6,8,9,4,0,7,5] [] [] t94657 = true := by
  dsimp only [t94657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134013_ok,t134014_ok,t134015_ok]
  decide +kernel
def t94656 : CertTree := (.conflictDup 0 3 8 10)
theorem t94656_ok : checkTreeNode 11 72 10 [2,1,9,6,8,0,4,0,7,5] [] [] t94656 = true := by
  decide +kernel
def t94655 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t94655_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,4,0,7,5] [9] [] t94655 = true := by
  decide +kernel
def t94654 : CertTree := (.conflictDup 5 7 8 10)
theorem t94654_ok : checkTreeNode 11 72 10 [2,1,0,6,0,9,4,7,8,5] [] [] t94654 = true := by
  decide +kernel
def t94653 : CertTree := (.conflictDup 3 5 7 9)
theorem t94653_ok : checkTreeNode 11 72 10 [2,1,0,6,9,0,4,7,8,5] [] [] t94653 = true := by
  decide +kernel
def t94652 : CertTree := (.conflictDup 2 4 7 9)
theorem t94652_ok : checkTreeNode 11 72 10 [2,1,9,6,0,0,4,7,8,5] [] [] t94652 = true := by
  decide +kernel
def t94651 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94651_ok : checkTreeNode 11 72 10 [2,1,0,6,0,0,4,7,8,5] [9] [] t94651 = true := by
  decide +kernel
def t94650 : CertTree := (.branch false t134010 [(2,t134011),(4,t134012)])
theorem t94650_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,4,7,9,5] [] [] t94650 = true := by
  dsimp only [t94650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134010_ok,t134011_ok,t134012_ok]
  decide +kernel
def t94649 : CertTree := (.branch false t134007 [(2,t134008),(8,t134009)])
theorem t94649_ok : checkTreeNode 11 72 10 [2,1,0,6,9,8,4,7,0,5] [] [] t94649 = true := by
  dsimp only [t94649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134007_ok,t134008_ok,t134009_ok]
  decide +kernel
def t94648 : CertTree := (.conflictDup 0 3 5 7)
theorem t94648_ok : checkTreeNode 11 72 10 [2,1,9,6,0,8,4,7,0,5] [] [] t94648 = true := by
  decide +kernel
def t94647 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94647_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,4,7,0,5] [9] [] t94647 = true := by
  decide +kernel
def t94646 : CertTree := (.conflictDup 3 5 8 10)
theorem t94646_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,4,7,9,5] [] [] t94646 = true := by
  decide +kernel
def t94645 : CertTree := (.branch false t134004 [(2,t134005),(8,t134006)])
theorem t94645_ok : checkTreeNode 11 72 10 [2,1,0,6,8,9,4,7,0,5] [] [] t94645 = true := by
  dsimp only [t94645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134004_ok,t134005_ok,t134006_ok]
  decide +kernel
def t94644 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t94644_ok : checkTreeNode 11 72 10 [2,1,9,6,8,0,4,7,0,5] [] [] t94644 = true := by
  decide +kernel
def t94643 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t94643_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,4,7,0,5] [9] [] t94643 = true := by
  decide +kernel
def t94642 : CertTree := (.conflictDup 6 8 8 10)
theorem t94642_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,4,9,8,5] [] [] t94642 = true := by
  decide +kernel
def t94641 : CertTree := (.branch false t134001 [(2,t134002),(7,t134003)])
theorem t94641_ok : checkTreeNode 11 72 10 [2,1,0,6,9,7,4,0,8,5] [] [] t94641 = true := by
  dsimp only [t94641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134001_ok,t134002_ok,t134003_ok]
  decide +kernel
def t94640 : CertTree := (.dual 2 [(2,p 0x8420294a)] [])
theorem t94640_ok : checkTreeNode 11 72 10 [2,1,9,6,0,7,4,0,8,5] [] [] t94640 = true := by
  decide +kernel
def t94639 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t94639_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,4,0,8,5] [9] [] t94639 = true := by
  decide +kernel
def t94638 : CertTree := (.branch false t133998 [(2,t133999),(4,t134000)])
theorem t94638_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,4,8,9,5] [] [] t94638 = true := by
  dsimp only [t94638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133998_ok,t133999_ok,t134000_ok]
  decide +kernel
def t94637 : CertTree := (.branch false t133995 [(2,t133996),(8,t133997)])
theorem t94637_ok : checkTreeNode 11 72 10 [2,1,0,6,9,7,4,8,0,5] [] [] t94637 = true := by
  dsimp only [t94637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133995_ok,t133996_ok,t133997_ok]
  decide +kernel
def t94636 : CertTree := (.conflictDup 0 3 6 8)
theorem t94636_ok : checkTreeNode 11 72 10 [2,1,9,6,0,7,4,8,0,5] [] [] t94636 = true := by
  decide +kernel
def t94635 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94635_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,4,8,0,5] [9] [] t94635 = true := by
  decide +kernel
def t94634 : CertTree := (.conflictDup 3 5 8 10)
theorem t94634_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,4,0,9,5] [] [] t94634 = true := by
  decide +kernel
def t94633 : CertTree := (.branch false t133992 [(2,t133993),(8,t133994)])
theorem t94633_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,4,9,0,5] [] [] t94633 = true := by
  dsimp only [t94633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133992_ok,t133993_ok,t133994_ok]
  decide +kernel
def t94632 : CertTree := (.conflictDup 2 4 4 6)
theorem t94632_ok : checkTreeNode 11 72 10 [2,1,9,6,8,7,4,0,0,5] [] [] t94632 = true := by
  decide +kernel
def t94631 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94631_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,4,0,0,5] [9] [] t94631 = true := by
  decide +kernel
def t94630 : CertTree := (.branch false t133989 [(2,t133990),(5,t133991)])
theorem t94630_ok : checkTreeNode 11 72 10 [2,1,0,6,7,0,4,8,9,5] [] [] t94630 = true := by
  dsimp only [t94630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133989_ok,t133990_ok,t133991_ok]
  decide +kernel
def t94629 : CertTree := (.conflictDup 3 5 5 7)
theorem t94629_ok : checkTreeNode 11 72 10 [2,1,0,6,7,9,4,8,0,5] [] [] t94629 = true := by
  decide +kernel
def t94628 : CertTree := (.conflictDup 0 3 6 8)
theorem t94628_ok : checkTreeNode 11 72 10 [2,1,9,6,7,0,4,8,0,5] [] [] t94628 = true := by
  decide +kernel
def t94627 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t94627_ok : checkTreeNode 11 72 10 [2,1,0,6,7,0,4,8,0,5] [9] [] t94627 = true := by
  decide +kernel
def t94626 : CertTree := (.branch false t133986 [(2,t133987),(7,t133988)])
theorem t94626_ok : checkTreeNode 11 72 10 [2,1,0,6,7,8,4,0,9,5] [] [] t94626 = true := by
  dsimp only [t94626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133986_ok,t133987_ok,t133988_ok]
  decide +kernel
def t94625 : CertTree := (.conflictDup 3 5 6 8)
theorem t94625_ok : checkTreeNode 11 72 10 [2,1,0,6,7,8,4,9,0,5] [] [] t94625 = true := by
  decide +kernel
def t94624 : CertTree := (.conflictDup 0 3 5 7)
theorem t94624_ok : checkTreeNode 11 72 10 [2,1,9,6,7,8,4,0,0,5] [] [] t94624 = true := by
  decide +kernel
def t94623 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94623_ok : checkTreeNode 11 72 10 [2,1,0,6,7,8,4,0,0,5] [9] [] t94623 = true := by
  decide +kernel
def t94622 : CertTree := (.conflictDup 5 7 7 9)
theorem t94622_ok : checkTreeNode 11 72 10 [2,1,0,0,7,9,4,8,5,6] [] [] t94622 = true := by
  decide +kernel
def t94621 : CertTree := (.branch false t133983 [(2,t133984),(5,t133985)])
theorem t94621_ok : checkTreeNode 11 72 10 [2,1,0,9,7,0,4,8,5,6] [] [] t94621 = true := by
  dsimp only [t94621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133983_ok,t133984_ok,t133985_ok]
  decide +kernel
def t94620 : CertTree := (.conflictDup 0 3 6 8)
theorem t94620_ok : checkTreeNode 11 72 10 [2,1,9,0,7,0,4,8,5,6] [] [] t94620 = true := by
  decide +kernel
def t94619 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94619_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,4,8,5,6] [9] [] t94619 = true := by
  decide +kernel
def t94618 : CertTree := (.branch false t133980 [(2,t133981),(3,t133982)])
theorem t94618_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,4,9,5,6] [] [] t94618 = true := by
  dsimp only [t94618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133980_ok,t133981_ok,t133982_ok]
  decide +kernel
def t94617 : CertTree := (.branch false t133977 [(2,t133978),(7,t133979)])
theorem t94617_ok : checkTreeNode 11 72 10 [2,1,0,9,7,8,4,0,5,6] [] [] t94617 = true := by
  dsimp only [t94617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133977_ok,t133978_ok,t133979_ok]
  decide +kernel
def t94616 : CertTree := (.conflictDup 0 3 5 7)
theorem t94616_ok : checkTreeNode 11 72 10 [2,1,9,0,7,8,4,0,5,6] [] [] t94616 = true := by
  decide +kernel
def t94615 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t94615_ok : checkTreeNode 11 72 10 [2,1,0,0,7,8,4,0,5,6] [9] [] t94615 = true := by
  decide +kernel
def t94614 : CertTree := (.branch false t133974 [(2,t133975),(5,t133976)])
theorem t94614_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,4,9,5,6] [] [] t94614 = true := by
  dsimp only [t94614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133974_ok,t133975_ok,t133976_ok]
  decide +kernel
def t94613 : CertTree := (.branch false t133971 [(2,t133972),(7,t133973)])
theorem t94613_ok : checkTreeNode 11 72 10 [2,1,0,8,7,9,4,0,5,6] [] [] t94613 = true := by
  dsimp only [t94613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133971_ok,t133972_ok,t133973_ok]
  decide +kernel
def t94612 : CertTree := (.advance 1 3 t133970)
theorem t94612_ok : checkTreeNode 11 72 10 [2,1,9,8,7,0,4,0,5,6] [] [] t94612 = true := by
  dsimp only [t94612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133970_ok]
  decide +kernel
def t94611 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t94611_ok : checkTreeNode 11 72 10 [2,1,0,8,7,0,4,0,5,6] [9] [] t94611 = true := by
  decide +kernel
def t94610 : CertTree := (.conflictDup 5 7 7 9)
theorem t94610_ok : checkTreeNode 11 72 10 [2,1,0,7,0,9,4,8,5,6] [] [] t94610 = true := by
  decide +kernel
def t94609 : CertTree := (.branch false t133967 [(2,t133968),(5,t133969)])
theorem t94609_ok : checkTreeNode 11 72 10 [2,1,0,7,9,0,4,8,5,6] [] [] t94609 = true := by
  dsimp only [t94609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133967_ok,t133968_ok,t133969_ok]
  decide +kernel
def t94608 : CertTree := (.conflictDup 0 4 7 10)
theorem t94608_ok : checkTreeNode 11 72 10 [2,1,9,7,0,0,4,8,5,6] [] [] t94608 = true := by
  decide +kernel
def t94607 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94607_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,4,8,5,6] [9] [] t94607 = true := by
  decide +kernel
def t94606 : CertTree := (.branch false t133964 [(2,t133965),(4,t133966)])
theorem t94606_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,4,9,5,6] [] [] t94606 = true := by
  dsimp only [t94606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133964_ok,t133965_ok,t133966_ok]
  decide +kernel
def t94605 : CertTree := (.branch false t133961 [(2,t133962),(7,t133963)])
theorem t94605_ok : checkTreeNode 11 72 10 [2,1,0,7,9,8,4,0,5,6] [] [] t94605 = true := by
  dsimp only [t94605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133961_ok,t133962_ok,t133963_ok]
  decide +kernel
def t94604 : CertTree := (.conflictDup 0 3 5 7)
theorem t94604_ok : checkTreeNode 11 72 10 [2,1,9,7,0,8,4,0,5,6] [] [] t94604 = true := by
  decide +kernel
def t94603 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94603_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,4,0,5,6] [9] [] t94603 = true := by
  decide +kernel
def t94602 : CertTree := (.branch false t133958 [(2,t133959),(5,t133960)])
theorem t94602_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,4,9,5,6] [] [] t94602 = true := by
  dsimp only [t94602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133958_ok,t133959_ok,t133960_ok]
  decide +kernel
def t94601 : CertTree := (.branch false t133955 [(2,t133956),(7,t133957)])
theorem t94601_ok : checkTreeNode 11 72 10 [2,1,0,7,8,9,4,0,5,6] [] [] t94601 = true := by
  dsimp only [t94601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133955_ok,t133956_ok,t133957_ok]
  decide +kernel
def t94600 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t94600_ok : checkTreeNode 11 72 10 [2,1,9,7,8,0,4,0,5,6] [] [] t94600 = true := by
  decide +kernel
def t94599 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t94599_ok : checkTreeNode 11 72 10 [2,1,0,7,8,0,4,0,5,6] [9] [] t94599 = true := by
  decide +kernel
def t57675 : CertTree := (.conflictDup 6 8 8 10)
theorem t57675_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,4,8,7,5] [] [] t57675 = true := by
  decide +kernel
def t57674 : CertTree := (.conflictDup 5 7 8 10)
theorem t57674_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,4,0,7,5] [] [] t57674 = true := by
  decide +kernel
def t57673 : CertTree := (.branch false t94693 [(2,t94694),(5,t94695),(7,t94696)])
theorem t57673_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,4,0,7,5] [] [] t57673 = true := by
  dsimp only [t57673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94693_ok,t94694_ok,t94695_ok,t94696_ok]
  decide +kernel
def t57672 : CertTree := (.advance 1 3 t94692)
theorem t57672_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,4,0,7,5] [] [] t57672 = true := by
  dsimp only [t57672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94692_ok]
  decide +kernel
def t57671 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t57671_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,4,0,7,5] [8] [] t57671 = true := by
  decide +kernel
def t57670 : CertTree := (.branch false t94688 [(2,t94689),(3,t94690),(5,t94691)])
theorem t57670_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,4,7,8,5] [] [] t57670 = true := by
  dsimp only [t57670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94688_ok,t94689_ok,t94690_ok,t94691_ok]
  decide +kernel
def t57669 : CertTree := (.branch false t94684 [(2,t94685),(3,t94686),(8,t94687)])
theorem t57669_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,4,7,0,5] [] [] t57669 = true := by
  dsimp only [t57669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94684_ok,t94685_ok,t94686_ok,t94687_ok]
  decide +kernel
def t57668 : CertTree := (.branch false t94680 [(2,t94681),(5,t94682),(8,t94683)])
theorem t57668_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,4,7,0,5] [] [] t57668 = true := by
  dsimp only [t57668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94680_ok,t94681_ok,t94682_ok,t94683_ok]
  decide +kernel
def t57667 : CertTree := (.conflictDup 0 3 6 8)
theorem t57667_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,4,7,0,5] [] [] t57667 = true := by
  decide +kernel
def t57666 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t57666_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,4,7,0,5] [8] [] t57666 = true := by
  decide +kernel
def t57665 : CertTree := (.conflictDup 4 6 8 10)
theorem t57665_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,4,0,8,5] [] [] t57665 = true := by
  decide +kernel
def t57664 : CertTree := (.branch false t94676 [(2,t94677),(3,t94678),(8,t94679)])
theorem t57664_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,4,8,0,5] [] [] t57664 = true := by
  dsimp only [t57664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94676_ok,t94677_ok,t94678_ok,t94679_ok]
  decide +kernel
def t57663 : CertTree := (.branch false t94672 [(2,t94673),(7,t94674),(8,t94675)])
theorem t57663_ok : checkTreeNode 11 72 9 [2,1,0,8,6,7,4,0,0,5] [] [] t57663 = true := by
  dsimp only [t57663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94672_ok,t94673_ok,t94674_ok,t94675_ok]
  decide +kernel
def t57662 : CertTree := (.conflictDup 0 3 5 7)
theorem t57662_ok : checkTreeNode 11 72 9 [2,1,8,0,6,7,4,0,0,5] [] [] t57662 = true := by
  decide +kernel
def t57661 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t57661_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,4,0,0,5] [8] [] t57661 = true := by
  decide +kernel
def t57660 : CertTree := (.conflictDup 3 5 8 10)
theorem t57660_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,4,0,8,5] [] [] t57660 = true := by
  decide +kernel
def t57659 : CertTree := (.branch false t94668 [(2,t94669),(5,t94670),(8,t94671)])
theorem t57659_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,4,8,0,5] [] [] t57659 = true := by
  dsimp only [t57659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94668_ok,t94669_ok,t94670_ok,t94671_ok]
  decide +kernel
def t57658 : CertTree := (.branch false t94664 [(2,t94665),(7,t94666),(8,t94667)])
theorem t57658_ok : checkTreeNode 11 72 9 [2,1,0,7,6,8,4,0,0,5] [] [] t57658 = true := by
  dsimp only [t57658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94664_ok,t94665_ok,t94666_ok,t94667_ok]
  decide +kernel
def t57657 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188),(833,p 0x4a52)] [])
theorem t57657_ok : checkTreeNode 11 72 9 [2,1,8,7,6,0,4,0,0,5] [] [] t57657 = true := by
  decide +kernel
def t57656 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t57656_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,4,0,0,5] [8] [] t57656 = true := by
  decide +kernel
def t57655 : CertTree := (.branch false t94659 [(3,t94660),(5,t94661),(7,t94662),(8,t94663)])
theorem t57655_ok : checkTreeNode 11 72 9 [2,1,7,0,6,0,4,0,0,5] [] [] t57655 = true := by
  dsimp only [t57655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94659_ok,t94660_ok,t94661_ok,t94662_ok,t94663_ok]
  decide +kernel
def t57654 : CertTree := (.conflictDup 6 8 8 10)
theorem t57654_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,4,8,7,5] [] [] t57654 = true := by
  decide +kernel
def t57653 : CertTree := (.conflictDup 5 7 8 10)
theorem t57653_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,4,0,7,5] [] [] t57653 = true := by
  decide +kernel
def t57652 : CertTree := (.branch false t94655 [(2,t94656),(5,t94657),(7,t94658)])
theorem t57652_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,4,0,7,5] [] [] t57652 = true := by
  dsimp only [t57652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94655_ok,t94656_ok,t94657_ok,t94658_ok]
  decide +kernel
def t57651 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t57651_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,4,0,7,5] [] [] t57651 = true := by
  decide +kernel
def t57650 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t57650_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,4,0,7,5] [8] [] t57650 = true := by
  decide +kernel
def t57649 : CertTree := (.branch false t94651 [(2,t94652),(4,t94653),(5,t94654)])
theorem t57649_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,4,7,8,5] [] [] t57649 = true := by
  dsimp only [t57649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94651_ok,t94652_ok,t94653_ok,t94654_ok]
  decide +kernel
def t57648 : CertTree := (.branch false t94647 [(2,t94648),(4,t94649),(8,t94650)])
theorem t57648_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,4,7,0,5] [] [] t57648 = true := by
  dsimp only [t57648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94647_ok,t94648_ok,t94649_ok,t94650_ok]
  decide +kernel
def t57647 : CertTree := (.branch false t94643 [(2,t94644),(5,t94645),(8,t94646)])
theorem t57647_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,4,7,0,5] [] [] t57647 = true := by
  dsimp only [t57647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94643_ok,t94644_ok,t94645_ok,t94646_ok]
  decide +kernel
def t57646 : CertTree := (.conflictDup 0 3 6 8)
theorem t57646_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,4,7,0,5] [] [] t57646 = true := by
  decide +kernel
def t57645 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t57645_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,4,7,0,5] [8] [] t57645 = true := by
  decide +kernel
def t57644 : CertTree := (.branch false t94639 [(2,t94640),(4,t94641),(7,t94642)])
theorem t57644_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,4,0,8,5] [] [] t57644 = true := by
  dsimp only [t57644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94639_ok,t94640_ok,t94641_ok,t94642_ok]
  decide +kernel
def t57643 : CertTree := (.branch false t94635 [(2,t94636),(4,t94637),(8,t94638)])
theorem t57643_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,4,8,0,5] [] [] t57643 = true := by
  dsimp only [t57643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94635_ok,t94636_ok,t94637_ok,t94638_ok]
  decide +kernel
def t57642 : CertTree := (.branch false t94631 [(2,t94632),(7,t94633),(8,t94634)])
theorem t57642_ok : checkTreeNode 11 72 9 [2,1,0,6,8,7,4,0,0,5] [] [] t57642 = true := by
  dsimp only [t57642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94631_ok,t94632_ok,t94633_ok,t94634_ok]
  decide +kernel
def t57641 : CertTree := (.conflictDup 0 3 5 7)
theorem t57641_ok : checkTreeNode 11 72 9 [2,1,8,6,0,7,4,0,0,5] [] [] t57641 = true := by
  decide +kernel
def t57640 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t57640_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,4,0,0,5] [8] [] t57640 = true := by
  decide +kernel
def t57639 : CertTree := (.conflictDup 3 5 8 10)
theorem t57639_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,4,0,8,5] [] [] t57639 = true := by
  decide +kernel
def t57638 : CertTree := (.branch false t94627 [(2,t94628),(5,t94629),(8,t94630)])
theorem t57638_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,4,8,0,5] [] [] t57638 = true := by
  dsimp only [t57638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94627_ok,t94628_ok,t94629_ok,t94630_ok]
  decide +kernel
def t57637 : CertTree := (.branch false t94623 [(2,t94624),(7,t94625),(8,t94626)])
theorem t57637_ok : checkTreeNode 11 72 9 [2,1,0,6,7,8,4,0,0,5] [] [] t57637 = true := by
  dsimp only [t57637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94623_ok,t94624_ok,t94625_ok,t94626_ok]
  decide +kernel
def t57636 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188),(833,p 0x4a52)] [])
theorem t57636_ok : checkTreeNode 11 72 9 [2,1,8,6,7,0,4,0,0,5] [] [] t57636 = true := by
  decide +kernel
def t57635 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t57635_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,4,0,0,5] [8] [] t57635 = true := by
  decide +kernel
def t57634 : CertTree := (.branch false t94619 [(2,t94620),(3,t94621),(5,t94622)])
theorem t57634_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,4,8,5,6] [] [] t57634 = true := by
  dsimp only [t57634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94619_ok,t94620_ok,t94621_ok,t94622_ok]
  decide +kernel
def t57633 : CertTree := (.branch false t94615 [(2,t94616),(3,t94617),(7,t94618)])
theorem t57633_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,4,0,5,6] [] [] t57633 = true := by
  dsimp only [t57633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94615_ok,t94616_ok,t94617_ok,t94618_ok]
  decide +kernel
def t57632 : CertTree := (.branch false t94611 [(2,t94612),(5,t94613),(7,t94614)])
theorem t57632_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,4,0,5,6] [] [] t57632 = true := by
  dsimp only [t57632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94611_ok,t94612_ok,t94613_ok,t94614_ok]
  decide +kernel
def t57631 : CertTree := (.conflictDup 0 3 8 10)
theorem t57631_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,4,0,5,6] [] [] t57631 = true := by
  decide +kernel
def t57630 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t57630_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,4,0,5,6] [8] [] t57630 = true := by
  decide +kernel
def t57629 : CertTree := (.branch false t94607 [(2,t94608),(4,t94609),(5,t94610)])
theorem t57629_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,4,8,5,6] [] [] t57629 = true := by
  dsimp only [t57629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94607_ok,t94608_ok,t94609_ok,t94610_ok]
  decide +kernel
def t57628 : CertTree := (.branch false t94603 [(2,t94604),(4,t94605),(7,t94606)])
theorem t57628_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,4,0,5,6] [] [] t57628 = true := by
  dsimp only [t57628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94603_ok,t94604_ok,t94605_ok,t94606_ok]
  decide +kernel
def t57627 : CertTree := (.branch false t94599 [(2,t94600),(5,t94601),(7,t94602)])
theorem t57627_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,4,0,5,6] [] [] t57627 = true := by
  dsimp only [t57627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94599_ok,t94600_ok,t94601_ok,t94602_ok]
  decide +kernel
def t57626 : CertTree := (.conflictDup 0 3 8 10)
theorem t57626_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,4,0,5,6] [] [] t57626 = true := by
  decide +kernel
def t57625 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t57625_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,4,0,5,6] [8] [] t57625 = true := by
  decide +kernel
def t29567 : CertTree := (.branch false t57671 [(2,t57672),(3,t57673),(5,t57674),(7,t57675)])
theorem t29567_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,4,0,7,5] [] [] t29567 = true := by
  dsimp only [t29567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57671_ok,t57672_ok,t57673_ok,t57674_ok,t57675_ok]
  decide +kernel
def t29566 : CertTree := (.branch false t57666 [(2,t57667),(3,t57668),(5,t57669),(8,t57670)])
theorem t29566_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,4,7,0,5] [] [] t29566 = true := by
  dsimp only [t29566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57666_ok,t57667_ok,t57668_ok,t57669_ok,t57670_ok]
  decide +kernel
def t29565 : CertTree := (.branch false t57661 [(2,t57662),(3,t57663),(7,t57664),(8,t57665)])
theorem t29565_ok : checkTreeNode 11 72 8 [2,1,0,0,6,7,4,0,0,5] [] [] t29565 = true := by
  dsimp only [t29565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57661_ok,t57662_ok,t57663_ok,t57664_ok,t57665_ok]
  decide +kernel
def t29564 : CertTree := (.branch false t57656 [(2,t57657),(5,t57658),(7,t57659),(8,t57660)])
theorem t29564_ok : checkTreeNode 11 72 8 [2,1,0,7,6,0,4,0,0,5] [] [] t29564 = true := by
  dsimp only [t29564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57656_ok,t57657_ok,t57658_ok,t57659_ok,t57660_ok]
  decide +kernel
def t29563 : CertTree := (.advance 1 3 t57655)
theorem t29563_ok : checkTreeNode 11 72 8 [2,1,7,0,6,0,4,0,0,5] [] [] t29563 = true := by
  dsimp only [t29563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57655_ok]
  decide +kernel
def t29562 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t29562_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,4,0,0,5] [7] [] t29562 = true := by
  decide +kernel
def t29561 : CertTree := (.branch false t57650 [(2,t57651),(4,t57652),(5,t57653),(7,t57654)])
theorem t29561_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,4,0,7,5] [] [] t29561 = true := by
  dsimp only [t29561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57650_ok,t57651_ok,t57652_ok,t57653_ok,t57654_ok]
  decide +kernel
def t29560 : CertTree := (.branch false t57645 [(2,t57646),(4,t57647),(5,t57648),(8,t57649)])
theorem t29560_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,4,7,0,5] [] [] t29560 = true := by
  dsimp only [t29560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57645_ok,t57646_ok,t57647_ok,t57648_ok,t57649_ok]
  decide +kernel
def t29559 : CertTree := (.branch false t57640 [(2,t57641),(4,t57642),(7,t57643),(8,t57644)])
theorem t29559_ok : checkTreeNode 11 72 8 [2,1,0,6,0,7,4,0,0,5] [] [] t29559 = true := by
  dsimp only [t29559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57640_ok,t57641_ok,t57642_ok,t57643_ok,t57644_ok]
  decide +kernel
def t29558 : CertTree := (.branch false t57635 [(2,t57636),(5,t57637),(7,t57638),(8,t57639)])
theorem t29558_ok : checkTreeNode 11 72 8 [2,1,0,6,7,0,4,0,0,5] [] [] t29558 = true := by
  dsimp only [t29558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57635_ok,t57636_ok,t57637_ok,t57638_ok,t57639_ok]
  decide +kernel
def t29557 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t29557_ok : checkTreeNode 11 72 8 [2,1,7,6,0,0,4,0,0,5] [] [] t29557 = true := by
  decide +kernel
def t29556 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t29556_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,4,0,0,5] [7] [] t29556 = true := by
  decide +kernel
def t29555 : CertTree := (.conflictDup 6 8 8 10)
theorem t29555_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,4,7,5,6] [] [] t29555 = true := by
  decide +kernel
def t29554 : CertTree := (.conflictDup 5 7 8 10)
theorem t29554_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,4,0,5,6] [] [] t29554 = true := by
  decide +kernel
def t29553 : CertTree := (.branch false t57630 [(2,t57631),(3,t57632),(5,t57633),(7,t57634)])
theorem t29553_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,4,0,5,6] [] [] t29553 = true := by
  dsimp only [t29553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57630_ok,t57631_ok,t57632_ok,t57633_ok,t57634_ok]
  decide +kernel
def t29552 : CertTree := (.branch false t57625 [(2,t57626),(4,t57627),(5,t57628),(7,t57629)])
theorem t29552_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,4,0,5,6] [] [] t29552 = true := by
  dsimp only [t29552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57625_ok,t57626_ok,t57627_ok,t57628_ok,t57629_ok]
  decide +kernel
def t29551 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t29551_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,4,0,5,6] [] [] t29551 = true := by
  decide +kernel
def t29550 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t29550_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,4,0,5,6] [7] [] t29550 = true := by
  decide +kernel
def t12252 : CertTree := (.branch false t29562 [(2,t29563),(3,t29564),(5,t29565),(7,t29566),(8,t29567)])
theorem t12252_ok : checkTreeNode 11 72 7 [2,1,0,0,6,0,4,0,0,5] [] [] t12252 = true := by
  dsimp only [t12252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29562_ok,t29563_ok,t29564_ok,t29565_ok,t29566_ok,t29567_ok]
  decide +kernel
def t12251 : CertTree := (.branch false t29556 [(2,t29557),(4,t29558),(5,t29559),(7,t29560),(8,t29561)])
theorem t12251_ok : checkTreeNode 11 72 7 [2,1,0,6,0,0,4,0,0,5] [] [] t12251 = true := by
  dsimp only [t12251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29556_ok,t29557_ok,t29558_ok,t29559_ok,t29560_ok,t29561_ok]
  decide +kernel
def t12250 : CertTree := (.dual 1 [(1,p 0x4c84206962108)] [])
theorem t12250_ok : checkTreeNode 11 72 7 [2,1,6,0,0,0,4,0,0,5] [] [] t12250 = true := by
  decide +kernel
def t12249 : CertTree := (.dual 30 [(1,p 0x2aa94839544f34518828c2),(2,p 0x2aa9483913cd2c418820c2),(2,p 0xa94840f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t12249_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,4,0,0,5] [6] [] t12249 = true := by
  decide +kernel
def t12248 : CertTree := (.branch false t29550 [(2,t29551),(3,t29552),(4,t29553),(5,t29554),(7,t29555)])
theorem t12248_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,4,0,5,6] [] [] t12248 = true := by
  dsimp only [t12248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29550_ok,t29551_ok,t29552_ok,t29553_ok,t29554_ok,t29555_ok]
  decide +kernel
end Pure11L72
