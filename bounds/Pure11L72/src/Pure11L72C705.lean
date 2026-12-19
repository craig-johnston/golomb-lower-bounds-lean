import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221955 : CertTree := (.conflictDup 1 3 6 8)
theorem t221955_ok : checkTreeNode 11 72 15 [1,4,14,3,10,12,11,7,2,6] [] [] t221955 = true := by
  decide +kernel
def t221954 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t221954_ok : checkTreeNode 11 72 15 [1,4,0,3,10,12,11,7,2,6] [14] [] t221954 = true := by
  decide +kernel
def t221953 : CertTree := (.conflictDup 2 4 7 10)
theorem t221953_ok : checkTreeNode 11 72 15 [1,4,14,3,10,12,7,9,2,6] [] [] t221953 = true := by
  decide +kernel
def t221952 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t221952_ok : checkTreeNode 11 72 15 [1,4,0,3,10,12,7,9,2,6] [14] [] t221952 = true := by
  decide +kernel
def t211341 : CertTree := (.conflictDup 5 7 7 10)
theorem t211341_ok : checkTreeNode 11 72 14 [1,4,6,0,3,13,8,12,2,7] [] [] t211341 = true := by
  decide +kernel
def t211340 : CertTree := (.conflictDup 2 5 6 9)
theorem t211340_ok : checkTreeNode 11 72 14 [1,4,6,13,3,0,8,12,2,7] [] [] t211340 = true := by
  decide +kernel
def t211339 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t211339_ok : checkTreeNode 11 72 14 [1,4,6,0,3,0,8,12,2,7] [13] [] t211339 = true := by
  decide +kernel
def t211338 : CertTree := (.conflictDup 4 6 7 9)
theorem t211338_ok : checkTreeNode 11 72 14 [1,4,6,0,3,12,8,13,2,7] [] [] t211338 = true := by
  decide +kernel
def t211337 : CertTree := (.conflictDup 1 4 4 7)
theorem t211337_ok : checkTreeNode 11 72 14 [1,4,6,13,3,12,8,0,2,7] [] [] t211337 = true := by
  decide +kernel
def t211336 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t211336_ok : checkTreeNode 11 72 14 [1,4,6,0,3,12,8,0,2,7] [13] [] t211336 = true := by
  decide +kernel
def t211211 : CertTree := (.conflictDup 1 3 6 8)
theorem t211211_ok : checkTreeNode 11 72 14 [1,4,13,3,11,12,10,7,2,6] [] [] t211211 = true := by
  decide +kernel
def t211210 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211210_ok : checkTreeNode 11 72 14 [1,4,0,3,11,12,10,7,2,6] [13] [] t211210 = true := by
  decide +kernel
def t211209 : CertTree := (.branch false t221954 [(2,t221955)])
theorem t211209_ok : checkTreeNode 11 72 14 [1,4,0,3,10,12,11,7,2,6] [] [] t211209 = true := by
  dsimp only [t211209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221954_ok,t221955_ok]
  decide +kernel
def t211208 : CertTree := (.branch false t221952 [(2,t221953)])
theorem t211208_ok : checkTreeNode 11 72 14 [1,4,0,3,10,12,7,9,2,6] [] [] t211208 = true := by
  dsimp only [t211208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221952_ok,t221953_ok]
  decide +kernel
def t211207 : CertTree := (.conflictDup 0 3 7 10)
theorem t211207_ok : checkTreeNode 11 72 14 [1,4,13,3,11,9,7,10,2,6] [] [] t211207 = true := by
  decide +kernel
def t211206 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t211206_ok : checkTreeNode 11 72 14 [1,4,0,3,11,9,7,10,2,6] [13] [] t211206 = true := by
  decide +kernel
def t211205 : CertTree := (.conflictDup 3 6 6 9)
theorem t211205_ok : checkTreeNode 11 72 14 [1,4,0,3,7,13,12,9,2,6] [] [] t211205 = true := by
  decide +kernel
def t211204 : CertTree := (.conflictDup 1 3 7 10)
theorem t211204_ok : checkTreeNode 11 72 14 [1,4,13,3,7,0,12,9,2,6] [] [] t211204 = true := by
  decide +kernel
def t211203 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t211203_ok : checkTreeNode 11 72 14 [1,4,0,3,7,0,12,9,2,6] [13] [] t211203 = true := by
  decide +kernel
def t211202 : CertTree := (.conflictDup 3 6 6 8)
theorem t211202_ok : checkTreeNode 11 72 14 [1,4,0,3,7,12,13,9,2,6] [] [] t211202 = true := by
  decide +kernel
def t211201 : CertTree := (.conflictDup 1 3 7 10)
theorem t211201_ok : checkTreeNode 11 72 14 [1,4,13,3,7,12,0,9,2,6] [] [] t211201 = true := by
  decide +kernel
def t211200 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t211200_ok : checkTreeNode 11 72 14 [1,4,0,3,7,12,0,9,2,6] [13] [] t211200 = true := by
  decide +kernel
def t190441 : CertTree := (.conflictDup 3 5 7 9)
theorem t190441_ok : checkTreeNode 11 72 13 [1,4,0,11,3,6,7,12,2,8] [] [] t190441 = true := by
  decide +kernel
def t190440 : CertTree := (.conflictDup 1 3 4 7)
theorem t190440_ok : checkTreeNode 11 72 13 [1,4,12,11,3,6,7,0,2,8] [] [] t190440 = true := by
  decide +kernel
def t190439 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190439_ok : checkTreeNode 11 72 13 [1,4,0,11,3,6,7,0,2,8] [12] [] t190439 = true := by
  decide +kernel
def t190438 : CertTree := (.conflictDup 3 6 7 10)
theorem t190438_ok : checkTreeNode 11 72 13 [1,4,0,6,3,12,7,11,2,8] [] [] t190438 = true := by
  decide +kernel
def t190437 : CertTree := (.conflictDup 2 5 7 10)
theorem t190437_ok : checkTreeNode 11 72 13 [1,4,12,6,3,0,7,11,2,8] [] [] t190437 = true := by
  decide +kernel
def t190436 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190436_ok : checkTreeNode 11 72 13 [1,4,0,6,3,0,7,11,2,8] [12] [] t190436 = true := by
  decide +kernel
def t190435 : CertTree := (.conflictDup 4 6 7 9)
theorem t190435_ok : checkTreeNode 11 72 13 [1,4,0,6,3,11,7,12,2,8] [] [] t190435 = true := by
  decide +kernel
def t190434 : CertTree := (.conflictDup 2 4 5 7)
theorem t190434_ok : checkTreeNode 11 72 13 [1,4,12,6,3,11,7,0,2,8] [] [] t190434 = true := by
  decide +kernel
def t190433 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t190433_ok : checkTreeNode 11 72 13 [1,4,0,6,3,11,7,0,2,8] [12] [] t190433 = true := by
  decide +kernel
def t190432 : CertTree := (.branch false t211339 [(3,t211340),(5,t211341)])
theorem t190432_ok : checkTreeNode 11 72 13 [1,4,6,0,3,0,8,12,2,7] [] [] t190432 = true := by
  dsimp only [t190432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211339_ok,t211340_ok,t211341_ok]
  decide +kernel
def t190431 : CertTree := (.branch false t211336 [(3,t211337),(7,t211338)])
theorem t190431_ok : checkTreeNode 11 72 13 [1,4,6,0,3,12,8,0,2,7] [] [] t190431 = true := by
  dsimp only [t190431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211336_ok,t211337_ok,t211338_ok]
  decide +kernel
def t190430 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t190430_ok : checkTreeNode 11 72 13 [1,4,6,12,3,0,8,0,2,7] [] [] t190430 = true := by
  decide +kernel
def t190429 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t190429_ok : checkTreeNode 11 72 13 [1,4,6,0,3,0,8,0,2,7] [12] [] t190429 = true := by
  decide +kernel
def t190226 : CertTree := (.conflictDup 3 5 7 10)
theorem t190226_ok : checkTreeNode 11 72 13 [1,4,0,3,12,11,10,7,2,6] [] [] t190226 = true := by
  decide +kernel
def t190225 : CertTree := (.conflictDup 2 4 7 10)
theorem t190225_ok : checkTreeNode 11 72 13 [1,4,12,3,0,11,10,7,2,6] [] [] t190225 = true := by
  decide +kernel
def t190224 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190224_ok : checkTreeNode 11 72 13 [1,4,0,3,0,11,10,7,2,6] [12] [] t190224 = true := by
  decide +kernel
def t190223 : CertTree := (.branch false t211210 [(2,t211211)])
theorem t190223_ok : checkTreeNode 11 72 13 [1,4,0,3,11,12,10,7,2,6] [] [] t190223 = true := by
  dsimp only [t190223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211210_ok,t211211_ok]
  decide +kernel
def t190222 : CertTree := (.conflictDup 2 4 7 10)
theorem t190222_ok : checkTreeNode 11 72 13 [1,4,12,3,11,0,10,7,2,6] [] [] t190222 = true := by
  decide +kernel
def t190221 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190221_ok : checkTreeNode 11 72 13 [1,4,0,3,11,0,10,7,2,6] [12] [] t190221 = true := by
  decide +kernel
def t190220 : CertTree := (.conflictDup 3 5 7 10)
theorem t190220_ok : checkTreeNode 11 72 13 [1,4,0,3,12,10,11,7,2,6] [] [] t190220 = true := by
  decide +kernel
def t190219 : CertTree := (.conflictDup 2 4 7 10)
theorem t190219_ok : checkTreeNode 11 72 13 [1,4,12,3,0,10,11,7,2,6] [] [] t190219 = true := by
  decide +kernel
def t190218 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190218_ok : checkTreeNode 11 72 13 [1,4,0,3,0,10,11,7,2,6] [12] [] t190218 = true := by
  decide +kernel
def t190217 : CertTree := (.conflictDup 4 6 6 9)
theorem t190217_ok : checkTreeNode 11 72 13 [1,4,0,3,11,10,12,7,2,6] [] [] t190217 = true := by
  decide +kernel
def t190216 : CertTree := (.conflictDup 2 4 7 10)
theorem t190216_ok : checkTreeNode 11 72 13 [1,4,12,3,11,10,0,7,2,6] [] [] t190216 = true := by
  decide +kernel
def t190215 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t190215_ok : checkTreeNode 11 72 13 [1,4,0,3,11,10,0,7,2,6] [12] [] t190215 = true := by
  decide +kernel
def t190214 : CertTree := (.advance 3 5 t211209)
theorem t190214_ok : checkTreeNode 11 72 13 [1,4,0,3,10,12,11,7,2,6] [] [] t190214 = true := by
  dsimp only [t190214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211209_ok]
  decide +kernel
def t190213 : CertTree := (.conflictDup 2 4 7 10)
theorem t190213_ok : checkTreeNode 11 72 13 [1,4,12,3,10,0,11,7,2,6] [] [] t190213 = true := by
  decide +kernel
def t190212 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t190212_ok : checkTreeNode 11 72 13 [1,4,0,3,10,0,11,7,2,6] [12] [] t190212 = true := by
  decide +kernel
def t190211 : CertTree := (.conflictDup 4 6 6 9)
theorem t190211_ok : checkTreeNode 11 72 13 [1,4,0,3,10,11,12,7,2,6] [] [] t190211 = true := by
  decide +kernel
def t190210 : CertTree := (.conflictDup 2 4 7 10)
theorem t190210_ok : checkTreeNode 11 72 13 [1,4,12,3,10,11,0,7,2,6] [] [] t190210 = true := by
  decide +kernel
def t190209 : CertTree := (.dual 4 [(1,p 0x1ce71220c4),(3,p 0x39ce)] [])
theorem t190209_ok : checkTreeNode 11 72 13 [1,4,0,3,10,11,0,7,2,6] [12] [] t190209 = true := by
  decide +kernel
def t190208 : CertTree := (.advance 3 5 t211208)
theorem t190208_ok : checkTreeNode 11 72 13 [1,4,0,3,10,12,7,9,2,6] [] [] t190208 = true := by
  dsimp only [t190208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211208_ok]
  decide +kernel
def t190207 : CertTree := (.conflictDup 0 3 7 10)
theorem t190207_ok : checkTreeNode 11 72 13 [1,4,12,3,10,0,7,9,2,6] [] [] t190207 = true := by
  decide +kernel
def t190206 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190206_ok : checkTreeNode 11 72 13 [1,4,0,3,10,0,7,9,2,6] [12] [] t190206 = true := by
  decide +kernel
def t190205 : CertTree := (.branch false t211206 [(2,t211207)])
theorem t190205_ok : checkTreeNode 11 72 13 [1,4,0,3,11,9,7,10,2,6] [] [] t190205 = true := by
  dsimp only [t190205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211206_ok,t211207_ok]
  decide +kernel
def t190204 : CertTree := (.branch false t211203 [(2,t211204),(5,t211205)])
theorem t190204_ok : checkTreeNode 11 72 13 [1,4,0,3,7,0,12,9,2,6] [] [] t190204 = true := by
  dsimp only [t190204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211203_ok,t211204_ok,t211205_ok]
  decide +kernel
def t190203 : CertTree := (.branch false t211200 [(2,t211201),(6,t211202)])
theorem t190203_ok : checkTreeNode 11 72 13 [1,4,0,3,7,12,0,9,2,6] [] [] t190203 = true := by
  dsimp only [t190203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211200_ok,t211201_ok,t211202_ok]
  decide +kernel
def t190202 : CertTree := (.conflictDup 0 3 7 10)
theorem t190202_ok : checkTreeNode 11 72 13 [1,4,12,3,7,0,0,9,2,6] [] [] t190202 = true := by
  decide +kernel
def t190201 : CertTree := (.dual 8 [(1,p 0x1544731431882c418820c2),(1,p 0xf34631418c6)] [])
theorem t190201_ok : checkTreeNode 11 72 13 [1,4,0,3,7,0,0,9,2,6] [12] [] t190201 = true := by
  decide +kernel
def t190200 : CertTree := (.conflictDup 4 6 7 10)
theorem t190200_ok : checkTreeNode 11 72 13 [1,4,0,3,7,12,9,11,2,6] [] [] t190200 = true := by
  decide +kernel
def t190199 : CertTree := (.conflictDup 1 4 7 10)
theorem t190199_ok : checkTreeNode 11 72 13 [1,4,12,3,7,0,9,11,2,6] [] [] t190199 = true := by
  decide +kernel
def t190198 : CertTree := (.dual 7 [(1,p 0x3c631431882c418820c2)] [])
theorem t190198_ok : checkTreeNode 11 72 13 [1,4,0,3,7,0,9,11,2,6] [12] [] t190198 = true := by
  decide +kernel
def t190197 : CertTree := (.conflictDup 5 7 7 10)
theorem t190197_ok : checkTreeNode 11 72 13 [1,4,0,3,7,11,9,12,2,6] [] [] t190197 = true := by
  decide +kernel
def t190196 : CertTree := (.conflictDup 0 4 5 7)
theorem t190196_ok : checkTreeNode 11 72 13 [1,4,12,3,7,11,9,0,2,6] [] [] t190196 = true := by
  decide +kernel
def t190195 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t190195_ok : checkTreeNode 11 72 13 [1,4,0,3,7,11,9,0,2,6] [12] [] t190195 = true := by
  decide +kernel
def t190194 : CertTree := (.conflictDup 5 7 7 10)
theorem t190194_ok : checkTreeNode 11 72 13 [1,4,0,3,7,9,11,12,2,6] [] [] t190194 = true := by
  decide +kernel
def t190193 : CertTree := (.conflictDup 0 4 5 7)
theorem t190193_ok : checkTreeNode 11 72 13 [1,4,12,3,7,9,11,0,2,6] [] [] t190193 = true := by
  decide +kernel
def t190192 : CertTree := (.dual 10 [(1,p 0x54a41c420c34518828c2)] [])
theorem t190192_ok : checkTreeNode 11 72 13 [1,4,0,3,7,9,11,0,2,6] [12] [] t190192 = true := by
  decide +kernel
def t160713 : CertTree := (.conflictDup 5 7 7 9)
theorem t160713_ok : checkTreeNode 11 72 12 [1,4,0,0,3,6,7,11,2,8] [] [] t160713 = true := by
  decide +kernel
def t160712 : CertTree := (.branch false t190439 [(2,t190440),(7,t190441)])
theorem t160712_ok : checkTreeNode 11 72 12 [1,4,0,11,3,6,7,0,2,8] [] [] t160712 = true := by
  dsimp only [t160712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190439_ok,t190440_ok,t190441_ok]
  decide +kernel
def t160711 : CertTree := (.conflictDup 0 3 4 7)
theorem t160711_ok : checkTreeNode 11 72 12 [1,4,11,0,3,6,7,0,2,8] [] [] t160711 = true := by
  decide +kernel
def t160710 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t160710_ok : checkTreeNode 11 72 12 [1,4,0,0,3,6,7,0,2,8] [11] [] t160710 = true := by
  decide +kernel
def t160709 : CertTree := (.branch false t190436 [(2,t190437),(5,t190438)])
theorem t160709_ok : checkTreeNode 11 72 12 [1,4,0,6,3,0,7,11,2,8] [] [] t160709 = true := by
  dsimp only [t160709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190436_ok,t190437_ok,t190438_ok]
  decide +kernel
def t160708 : CertTree := (.branch false t190433 [(2,t190434),(7,t190435)])
theorem t160708_ok : checkTreeNode 11 72 12 [1,4,0,6,3,11,7,0,2,8] [] [] t160708 = true := by
  dsimp only [t160708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190433_ok,t190434_ok,t190435_ok]
  decide +kernel
def t160707 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t160707_ok : checkTreeNode 11 72 12 [1,4,11,6,3,0,7,0,2,8] [] [] t160707 = true := by
  decide +kernel
def t160706 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t160706_ok : checkTreeNode 11 72 12 [1,4,0,6,3,0,7,0,2,8] [11] [] t160706 = true := by
  decide +kernel
def t160705 : CertTree := (.branch false t190429 [(3,t190430),(5,t190431),(7,t190432)])
theorem t160705_ok : checkTreeNode 11 72 12 [1,4,6,0,3,0,8,0,2,7] [] [] t160705 = true := by
  dsimp only [t160705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190429_ok,t190430_ok,t190431_ok,t190432_ok]
  decide +kernel
def t160459 : CertTree := (.branch false t190224 [(2,t190225),(4,t190226)])
theorem t160459_ok : checkTreeNode 11 72 12 [1,4,0,3,0,11,10,7,2,6] [] [] t160459 = true := by
  dsimp only [t160459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190224_ok,t190225_ok,t190226_ok]
  decide +kernel
def t160458 : CertTree := (.branch false t190221 [(2,t190222),(5,t190223)])
theorem t160458_ok : checkTreeNode 11 72 12 [1,4,0,3,11,0,10,7,2,6] [] [] t160458 = true := by
  dsimp only [t160458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190221_ok,t190222_ok,t190223_ok]
  decide +kernel
def t160457 : CertTree := (.conflictDup 1 3 7 10)
theorem t160457_ok : checkTreeNode 11 72 12 [1,4,11,3,0,0,10,7,2,6] [] [] t160457 = true := by
  decide +kernel
def t160456 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t160456_ok : checkTreeNode 11 72 12 [1,4,0,3,0,0,10,7,2,6] [11] [] t160456 = true := by
  decide +kernel
def t160455 : CertTree := (.branch false t190218 [(2,t190219),(4,t190220)])
theorem t160455_ok : checkTreeNode 11 72 12 [1,4,0,3,0,10,11,7,2,6] [] [] t160455 = true := by
  dsimp only [t160455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190218_ok,t190219_ok,t190220_ok]
  decide +kernel
def t160454 : CertTree := (.branch false t190215 [(2,t190216),(6,t190217)])
theorem t160454_ok : checkTreeNode 11 72 12 [1,4,0,3,11,10,0,7,2,6] [] [] t160454 = true := by
  dsimp only [t160454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190215_ok,t190216_ok,t190217_ok]
  decide +kernel
def t160453 : CertTree := (.conflictDup 1 3 7 10)
theorem t160453_ok : checkTreeNode 11 72 12 [1,4,11,3,0,10,0,7,2,6] [] [] t160453 = true := by
  decide +kernel
def t160452 : CertTree := (.dual 10000 [(1154,p 0x1520e61a314824418820c2),(769,p 0x2239cc34629020c6),(769,p 0x39ce34529020c6)] [])
theorem t160452_ok : checkTreeNode 11 72 12 [1,4,0,3,0,10,0,7,2,6] [11] [] t160452 = true := by
  decide +kernel
def t160451 : CertTree := (.branch false t190212 [(2,t190213),(5,t190214)])
theorem t160451_ok : checkTreeNode 11 72 12 [1,4,0,3,10,0,11,7,2,6] [] [] t160451 = true := by
  dsimp only [t160451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190212_ok,t190213_ok,t190214_ok]
  decide +kernel
def t160450 : CertTree := (.branch false t190209 [(2,t190210),(6,t190211)])
theorem t160450_ok : checkTreeNode 11 72 12 [1,4,0,3,10,11,0,7,2,6] [] [] t160450 = true := by
  dsimp only [t160450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190209_ok,t190210_ok,t190211_ok]
  decide +kernel
def t160449 : CertTree := (.conflictDup 1 3 7 10)
theorem t160449_ok : checkTreeNode 11 72 12 [1,4,11,3,10,0,0,7,2,6] [] [] t160449 = true := by
  decide +kernel
def t160448 : CertTree := (.dual 10004 [(78,p 0x15549314498834618828c2),(310,p 0x154c731431882c418820c2),(620,p 0x154c631431882c418820c2),(310,p 0x1544631431882c418820c2),(232,p 0x1e68c628631020c6),(698,p 0x318c)] [])
theorem t160448_ok : checkTreeNode 11 72 12 [1,4,0,3,10,0,0,7,2,6] [11] [] t160448 = true := by
  decide +kernel
def t160447 : CertTree := (.branch false t190206 [(2,t190207),(5,t190208)])
theorem t160447_ok : checkTreeNode 11 72 12 [1,4,0,3,10,0,7,9,2,6] [] [] t160447 = true := by
  dsimp only [t160447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190206_ok,t190207_ok,t190208_ok]
  decide +kernel
def t160446 : CertTree := (.advance 7 9 t190205)
theorem t160446_ok : checkTreeNode 11 72 12 [1,4,0,3,11,9,7,10,2,6] [] [] t160446 = true := by
  dsimp only [t160446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190205_ok]
  decide +kernel
def t160445 : CertTree := (.conflictDup 1 4 7 10)
theorem t160445_ok : checkTreeNode 11 72 12 [1,4,11,3,0,9,7,10,2,6] [] [] t160445 = true := by
  decide +kernel
def t160444 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160444_ok : checkTreeNode 11 72 12 [1,4,0,3,0,9,7,10,2,6] [11] [] t160444 = true := by
  decide +kernel
def t160443 : CertTree := (.conflictDup 4 6 7 10)
theorem t160443_ok : checkTreeNode 11 72 12 [1,4,0,3,10,9,7,11,2,6] [] [] t160443 = true := by
  decide +kernel
def t160442 : CertTree := (.conflictDup 0 3 5 7)
theorem t160442_ok : checkTreeNode 11 72 12 [1,4,11,3,10,9,7,0,2,6] [] [] t160442 = true := by
  decide +kernel
def t160441 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t160441_ok : checkTreeNode 11 72 12 [1,4,0,3,10,9,7,0,2,6] [11] [] t160441 = true := by
  decide +kernel
def t160440 : CertTree := (.conflictDup 2 4 7 9)
theorem t160440_ok : checkTreeNode 11 72 12 [1,4,10,3,0,9,7,11,2,6] [] [] t160440 = true := by
  decide +kernel
def t160439 : CertTree := (.conflictDup 1 3 3 5)
theorem t160439_ok : checkTreeNode 11 72 12 [1,4,10,3,11,9,7,0,2,6] [] [] t160439 = true := by
  decide +kernel
def t160438 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t160438_ok : checkTreeNode 11 72 12 [1,4,10,3,0,9,7,0,2,6] [11] [] t160438 = true := by
  decide +kernel
def t160437 : CertTree := (.conflictDup 4 6 7 10)
theorem t160437_ok : checkTreeNode 11 72 12 [1,4,0,3,9,10,7,11,2,6] [] [] t160437 = true := by
  decide +kernel
def t160436 : CertTree := (.conflictDup 0 4 4 6)
theorem t160436_ok : checkTreeNode 11 72 12 [1,4,11,3,9,10,7,0,2,6] [] [] t160436 = true := by
  decide +kernel
def t160435 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t160435_ok : checkTreeNode 11 72 12 [1,4,0,3,9,10,7,0,2,6] [11] [] t160435 = true := by
  decide +kernel
def t160434 : CertTree := (.conflictDup 4 6 7 10)
theorem t160434_ok : checkTreeNode 11 72 12 [1,4,0,3,11,7,9,10,2,6] [] [] t160434 = true := by
  decide +kernel
def t160433 : CertTree := (.conflictDup 1 4 7 10)
theorem t160433_ok : checkTreeNode 11 72 12 [1,4,11,3,0,7,9,10,2,6] [] [] t160433 = true := by
  decide +kernel
def t160432 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160432_ok : checkTreeNode 11 72 12 [1,4,0,3,0,7,9,10,2,6] [11] [] t160432 = true := by
  decide +kernel
def t160431 : CertTree := (.conflictDup 3 5 7 9)
theorem t160431_ok : checkTreeNode 11 72 12 [1,4,0,3,10,7,9,11,2,6] [] [] t160431 = true := by
  decide +kernel
def t160430 : CertTree := (.conflictDup 0 3 5 7)
theorem t160430_ok : checkTreeNode 11 72 12 [1,4,11,3,10,7,9,0,2,6] [] [] t160430 = true := by
  decide +kernel
def t160429 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t160429_ok : checkTreeNode 11 72 12 [1,4,0,3,10,7,9,0,2,6] [11] [] t160429 = true := by
  decide +kernel
def t160428 : CertTree := (.conflictDup 2 4 7 9)
theorem t160428_ok : checkTreeNode 11 72 12 [1,4,10,3,0,7,9,11,2,6] [] [] t160428 = true := by
  decide +kernel
def t160427 : CertTree := (.conflictDup 0 4 4 6)
theorem t160427_ok : checkTreeNode 11 72 12 [1,4,10,3,11,7,9,0,2,6] [] [] t160427 = true := by
  decide +kernel
def t160426 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t160426_ok : checkTreeNode 11 72 12 [1,4,10,3,0,7,9,0,2,6] [11] [] t160426 = true := by
  decide +kernel
def t160425 : CertTree := (.conflictDup 3 6 7 10)
theorem t160425_ok : checkTreeNode 11 72 12 [1,4,0,3,9,7,10,11,2,6] [] [] t160425 = true := by
  decide +kernel
def t160424 : CertTree := (.conflictDup 0 3 4 6)
theorem t160424_ok : checkTreeNode 11 72 12 [1,4,11,3,9,7,10,0,2,6] [] [] t160424 = true := by
  decide +kernel
def t160423 : CertTree := (.dual 6 [(1,p 0x2a4a0e24418820c2)] [])
theorem t160423_ok : checkTreeNode 11 72 12 [1,4,0,3,9,7,10,0,2,6] [11] [] t160423 = true := by
  decide +kernel
def t160422 : CertTree := (.branch false t190201 [(2,t190202),(5,t190203),(6,t190204)])
theorem t160422_ok : checkTreeNode 11 72 12 [1,4,0,3,7,0,0,9,2,6] [] [] t160422 = true := by
  dsimp only [t160422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190201_ok,t190202_ok,t190203_ok,t190204_ok]
  decide +kernel
def t160421 : CertTree := (.branch false t190198 [(2,t190199),(5,t190200)])
theorem t160421_ok : checkTreeNode 11 72 12 [1,4,0,3,7,0,9,11,2,6] [] [] t160421 = true := by
  dsimp only [t160421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190198_ok,t190199_ok,t190200_ok]
  decide +kernel
def t160420 : CertTree := (.branch false t190195 [(2,t190196),(7,t190197)])
theorem t160420_ok : checkTreeNode 11 72 12 [1,4,0,3,7,11,9,0,2,6] [] [] t160420 = true := by
  dsimp only [t160420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190195_ok,t190196_ok,t190197_ok]
  decide +kernel
def t160419 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t160419_ok : checkTreeNode 11 72 12 [1,4,11,3,7,0,9,0,2,6] [] [] t160419 = true := by
  decide +kernel
def t160418 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t160418_ok : checkTreeNode 11 72 12 [1,4,0,3,7,0,9,0,2,6] [11] [] t160418 = true := by
  decide +kernel
def t160417 : CertTree := (.conflictDup 3 6 7 10)
theorem t160417_ok : checkTreeNode 11 72 12 [1,4,0,3,7,9,0,11,2,6] [] [] t160417 = true := by
  decide +kernel
def t160416 : CertTree := (.branch false t190192 [(2,t190193),(7,t190194)])
theorem t160416_ok : checkTreeNode 11 72 12 [1,4,0,3,7,9,11,0,2,6] [] [] t160416 = true := by
  dsimp only [t160416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190192_ok,t190193_ok,t190194_ok]
  decide +kernel
def t160415 : CertTree := (.conflictDup 0 3 4 6)
theorem t160415_ok : checkTreeNode 11 72 12 [1,4,11,3,7,9,0,0,2,6] [] [] t160415 = true := by
  decide +kernel
def t160414 : CertTree := (.dual 10003 [(1429,p 0xaa239cc2c418820c2),(4285,p 0x2239ce)] [])
theorem t160414_ok : checkTreeNode 11 72 12 [1,4,0,3,7,9,0,0,2,6] [11] [] t160414 = true := by
  decide +kernel
def t124378 : CertTree := (.branch false t160710 [(2,t160711),(3,t160712),(7,t160713)])
theorem t124378_ok : checkTreeNode 11 72 11 [1,4,0,0,3,6,7,0,2,8] [] [] t124378 = true := by
  dsimp only [t124378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160710_ok,t160711_ok,t160712_ok,t160713_ok]
  decide +kernel
def t124377 : CertTree := (.branch false t160706 [(2,t160707),(5,t160708),(7,t160709)])
theorem t124377_ok : checkTreeNode 11 72 11 [1,4,0,6,3,0,7,0,2,8] [] [] t124377 = true := by
  dsimp only [t124377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160706_ok,t160707_ok,t160708_ok,t160709_ok]
  decide +kernel
def t124376 : CertTree := (.advance 0 3 t160705)
theorem t124376_ok : checkTreeNode 11 72 11 [1,4,6,0,3,0,8,0,2,7] [] [] t124376 = true := by
  dsimp only [t124376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160705_ok]
  decide +kernel
def t124145 : CertTree := (.branch false t160456 [(2,t160457),(4,t160458),(5,t160459)])
theorem t124145_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,10,7,2,6] [] [] t124145 = true := by
  dsimp only [t124145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160456_ok,t160457_ok,t160458_ok,t160459_ok]
  decide +kernel
def t124144 : CertTree := (.branch false t160452 [(2,t160453),(4,t160454),(6,t160455)])
theorem t124144_ok : checkTreeNode 11 72 11 [1,4,0,3,0,10,0,7,2,6] [] [] t124144 = true := by
  dsimp only [t124144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160452_ok,t160453_ok,t160454_ok,t160455_ok]
  decide +kernel
def t124143 : CertTree := (.branch false t160448 [(2,t160449),(5,t160450),(6,t160451)])
theorem t124143_ok : checkTreeNode 11 72 11 [1,4,0,3,10,0,0,7,2,6] [] [] t124143 = true := by
  dsimp only [t124143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160448_ok,t160449_ok,t160450_ok,t160451_ok]
  decide +kernel
def t124142 : CertTree := (.conflictDup 0 3 7 10)
theorem t124142_ok : checkTreeNode 11 72 11 [1,4,10,3,0,0,0,7,2,6] [] [] t124142 = true := by
  decide +kernel
def t124141 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t124141_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,0,7,2,6] [10] [] t124141 = true := by
  decide +kernel
def t124140 : CertTree := (.conflictDup 5 7 7 10)
theorem t124140_ok : checkTreeNode 11 72 11 [1,4,0,3,0,10,7,9,2,6] [] [] t124140 = true := by
  decide +kernel
def t124139 : CertTree := (.advance 7 9 t160447)
theorem t124139_ok : checkTreeNode 11 72 11 [1,4,0,3,10,0,7,9,2,6] [] [] t124139 = true := by
  dsimp only [t124139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160447_ok]
  decide +kernel
def t124138 : CertTree := (.conflictDup 1 4 7 10)
theorem t124138_ok : checkTreeNode 11 72 11 [1,4,10,3,0,0,7,9,2,6] [] [] t124138 = true := by
  decide +kernel
def t124137 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t124137_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,7,9,2,6] [10] [] t124137 = true := by
  decide +kernel
def t124136 : CertTree := (.branch false t160444 [(2,t160445),(4,t160446)])
theorem t124136_ok : checkTreeNode 11 72 11 [1,4,0,3,0,9,7,10,2,6] [] [] t124136 = true := by
  dsimp only [t124136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160444_ok,t160445_ok,t160446_ok]
  decide +kernel
def t124135 : CertTree := (.branch false t160441 [(2,t160442),(7,t160443)])
theorem t124135_ok : checkTreeNode 11 72 11 [1,4,0,3,10,9,7,0,2,6] [] [] t124135 = true := by
  dsimp only [t124135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160441_ok,t160442_ok,t160443_ok]
  decide +kernel
def t124134 : CertTree := (.branch false t160438 [(4,t160439),(7,t160440)])
theorem t124134_ok : checkTreeNode 11 72 11 [1,4,10,3,0,9,7,0,2,6] [] [] t124134 = true := by
  dsimp only [t124134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160438_ok,t160439_ok,t160440_ok]
  decide +kernel
def t124133 : CertTree := (.dual 6 [(1,p 0x1525071a314824418820c2)] [])
theorem t124133_ok : checkTreeNode 11 72 11 [1,4,0,3,0,9,7,0,2,6] [10] [] t124133 = true := by
  decide +kernel
def t124132 : CertTree := (.conflictDup 3 5 7 9)
theorem t124132_ok : checkTreeNode 11 72 11 [1,4,0,3,9,0,7,10,2,6] [] [] t124132 = true := by
  decide +kernel
def t124131 : CertTree := (.branch false t160435 [(2,t160436),(7,t160437)])
theorem t124131_ok : checkTreeNode 11 72 11 [1,4,0,3,9,10,7,0,2,6] [] [] t124131 = true := by
  dsimp only [t124131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160435_ok,t160436_ok,t160437_ok]
  decide +kernel
def t124130 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t124130_ok : checkTreeNode 11 72 11 [1,4,10,3,9,0,7,0,2,6] [] [] t124130 = true := by
  decide +kernel
def t124129 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e3c6314318824418820c2),(1666,p 0x8420318c)] [])
theorem t124129_ok : checkTreeNode 11 72 11 [1,4,0,3,9,0,7,0,2,6] [10] [] t124129 = true := by
  decide +kernel
def t124128 : CertTree := (.conflictDup 5 7 7 10)
theorem t124128_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,10,9,2,6] [] [] t124128 = true := by
  decide +kernel
def t124127 : CertTree := (.conflictDup 4 6 7 10)
theorem t124127_ok : checkTreeNode 11 72 11 [1,4,0,3,10,7,0,9,2,6] [] [] t124127 = true := by
  decide +kernel
def t124126 : CertTree := (.conflictDup 1 4 7 10)
theorem t124126_ok : checkTreeNode 11 72 11 [1,4,10,3,0,7,0,9,2,6] [] [] t124126 = true := by
  decide +kernel
def t124125 : CertTree := (.dual 10 [(1,p 0x1520e61e31482c418820c2),(1,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t124125_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,0,9,2,6] [10] [] t124125 = true := by
  decide +kernel
def t124124 : CertTree := (.branch false t160432 [(2,t160433),(4,t160434)])
theorem t124124_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,9,10,2,6] [] [] t124124 = true := by
  dsimp only [t124124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160432_ok,t160433_ok,t160434_ok]
  decide +kernel
def t124123 : CertTree := (.branch false t160429 [(2,t160430),(7,t160431)])
theorem t124123_ok : checkTreeNode 11 72 11 [1,4,0,3,10,7,9,0,2,6] [] [] t124123 = true := by
  dsimp only [t124123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160429_ok,t160430_ok,t160431_ok]
  decide +kernel
def t124122 : CertTree := (.branch false t160426 [(4,t160427),(7,t160428)])
theorem t124122_ok : checkTreeNode 11 72 11 [1,4,10,3,0,7,9,0,2,6] [] [] t124122 = true := by
  dsimp only [t124122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160426_ok,t160427_ok,t160428_ok]
  decide +kernel
def t124121 : CertTree := (.dual 6 [(1,p 0x1525071a314824418820c2)] [])
theorem t124121_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,9,0,2,6] [10] [] t124121 = true := by
  decide +kernel
def t124120 : CertTree := (.conflictDup 3 5 7 9)
theorem t124120_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,0,10,2,6] [] [] t124120 = true := by
  decide +kernel
def t124119 : CertTree := (.branch false t160423 [(2,t160424),(7,t160425)])
theorem t124119_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,10,0,2,6] [] [] t124119 = true := by
  dsimp only [t124119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160423_ok,t160424_ok,t160425_ok]
  decide +kernel
def t124118 : CertTree := (.dual 3 [(1,p 0xa9e39cc)] [])
theorem t124118_ok : checkTreeNode 11 72 11 [1,4,10,3,9,7,0,0,2,6] [] [] t124118 = true := by
  decide +kernel
def t124117 : CertTree := (.dual 10002 [(1667,p 0xaa639cc24418820c2),(1666,p 0x2239ce)] [])
theorem t124117_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,0,0,2,6] [10] [] t124117 = true := by
  decide +kernel
def t124116 : CertTree := (.advance 7 9 t160422)
theorem t124116_ok : checkTreeNode 11 72 11 [1,4,0,3,7,0,0,9,2,6] [] [] t124116 = true := by
  dsimp only [t124116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160422_ok]
  decide +kernel
def t124115 : CertTree := (.branch false t160418 [(2,t160419),(5,t160420),(7,t160421)])
theorem t124115_ok : checkTreeNode 11 72 11 [1,4,0,3,7,0,9,0,2,6] [] [] t124115 = true := by
  dsimp only [t124115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160418_ok,t160419_ok,t160420_ok,t160421_ok]
  decide +kernel
def t124114 : CertTree := (.branch false t160414 [(2,t160415),(6,t160416),(7,t160417)])
theorem t124114_ok : checkTreeNode 11 72 11 [1,4,0,3,7,9,0,0,2,6] [] [] t124114 = true := by
  dsimp only [t124114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160414_ok,t160415_ok,t160416_ok,t160417_ok]
  decide +kernel
def t85501 : CertTree := (.advance 8 10 t124378)
theorem t85501_ok : checkTreeNode 11 72 10 [1,4,0,0,3,6,7,0,2,8] [] [] t85501 = true := by
  dsimp only [t85501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124378_ok]
  decide +kernel
def t85500 : CertTree := (.advance 8 10 t124377)
theorem t85500_ok : checkTreeNode 11 72 10 [1,4,0,6,3,0,7,0,2,8] [] [] t85500 = true := by
  dsimp only [t85500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124377_ok]
  decide +kernel
def t85499 : CertTree := (.advance 1 3 t124376)
theorem t85499_ok : checkTreeNode 11 72 10 [1,4,6,0,3,0,8,0,2,7] [] [] t85499 = true := by
  dsimp only [t85499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124376_ok]
  decide +kernel
def t85307 : CertTree := (.branch false t124141 [(2,t124142),(4,t124143),(5,t124144),(6,t124145)])
theorem t85307_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,0,7,2,6] [] [] t85307 = true := by
  dsimp only [t85307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124141_ok,t124142_ok,t124143_ok,t124144_ok,t124145_ok]
  decide +kernel
def t85306 : CertTree := (.branch false t124137 [(2,t124138),(4,t124139),(5,t124140)])
theorem t85306_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,7,9,2,6] [] [] t85306 = true := by
  dsimp only [t85306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124137_ok,t124138_ok,t124139_ok,t124140_ok]
  decide +kernel
def t85305 : CertTree := (.branch false t124133 [(2,t124134),(4,t124135),(7,t124136)])
theorem t85305_ok : checkTreeNode 11 72 10 [1,4,0,3,0,9,7,0,2,6] [] [] t85305 = true := by
  dsimp only [t85305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124133_ok,t124134_ok,t124135_ok,t124136_ok]
  decide +kernel
def t85304 : CertTree := (.branch false t124129 [(2,t124130),(5,t124131),(7,t124132)])
theorem t85304_ok : checkTreeNode 11 72 10 [1,4,0,3,9,0,7,0,2,6] [] [] t85304 = true := by
  dsimp only [t85304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124129_ok,t124130_ok,t124131_ok,t124132_ok]
  decide +kernel
def t85303 : CertTree := (.dual 2 [(1,p 0x94207962948)] [])
theorem t85303_ok : checkTreeNode 11 72 10 [1,4,9,3,0,0,7,0,2,6] [] [] t85303 = true := by
  decide +kernel
def t85302 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t85302_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,7,0,2,6] [9] [] t85302 = true := by
  decide +kernel
def t85301 : CertTree := (.branch false t124125 [(2,t124126),(4,t124127),(6,t124128)])
theorem t85301_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,0,9,2,6] [] [] t85301 = true := by
  dsimp only [t85301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124125_ok,t124126_ok,t124127_ok,t124128_ok]
  decide +kernel
def t85300 : CertTree := (.branch false t124121 [(2,t124122),(4,t124123),(7,t124124)])
theorem t85300_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,9,0,2,6] [] [] t85300 = true := by
  dsimp only [t85300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124121_ok,t124122_ok,t124123_ok,t124124_ok]
  decide +kernel
def t85299 : CertTree := (.branch false t124117 [(2,t124118),(6,t124119),(7,t124120)])
theorem t85299_ok : checkTreeNode 11 72 10 [1,4,0,3,9,7,0,0,2,6] [] [] t85299 = true := by
  dsimp only [t85299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124117_ok,t124118_ok,t124119_ok,t124120_ok]
  decide +kernel
def t85298 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t85298_ok : checkTreeNode 11 72 10 [1,4,9,3,0,7,0,0,2,6] [] [] t85298 = true := by
  decide +kernel
def t85297 : CertTree := (.dual 10002 [(1667,p 0x5531ce61a314824418820c2),(1666,p 0x44739c294a),(1667,p 0x739c294a)] [])
theorem t85297_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,0,0,2,6] [9] [] t85297 = true := by
  decide +kernel
def t85296 : CertTree := (.advance 3 5 t124116)
theorem t85296_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,0,9,2,6] [] [] t85296 = true := by
  dsimp only [t85296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124116_ok]
  decide +kernel
def t85295 : CertTree := (.advance 3 5 t124115)
theorem t85295_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,9,0,2,6] [] [] t85295 = true := by
  dsimp only [t85295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124115_ok]
  decide +kernel
def t85294 : CertTree := (.advance 3 5 t124114)
theorem t85294_ok : checkTreeNode 11 72 10 [1,4,0,3,7,9,0,0,2,6] [] [] t85294 = true := by
  dsimp only [t85294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124114_ok]
  decide +kernel
def t85293 : CertTree := (.dual 10001 [(1429,p 0x5533c63143188),(1428,p 0x99e318c),(2857,p 0x1e318c)] [])
theorem t85293_ok : checkTreeNode 11 72 10 [1,4,9,3,7,0,0,0,2,6] [] [] t85293 = true := by
  decide +kernel
def t85292 : CertTree := (.dual 10002 [(1429,p 0x5533c6314318824418820c2),(1428,p 0x133c631818c6),(2857,p 0x1e318c)] [])
theorem t85292_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,0,0,2,6] [9] [] t85292 = true := by
  decide +kernel
def t51204 : CertTree := (.advance 4 6 t85501)
theorem t51204_ok : checkTreeNode 11 72 9 [1,4,0,0,3,6,7,0,2,8] [] [] t51204 = true := by
  dsimp only [t51204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85501_ok]
  decide +kernel
def t51203 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t51203_ok : checkTreeNode 11 72 9 [1,4,0,0,3,6,7,8,2,0] [] [] t51203 = true := by
  decide +kernel
def t51202 : CertTree := (.dual 41 [(1,p 0xa94a495290714830a4144a083c718838c2),(1,p 0xa94a495290714830a4144a083c618830c2),(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t51202_ok : checkTreeNode 11 72 9 [1,4,0,8,3,6,7,0,2,0] [] [] t51202 = true := by
  decide +kernel
def t51201 : CertTree := (.conflictDup 0 3 5 7)
theorem t51201_ok : checkTreeNode 11 72 9 [1,4,8,0,3,6,7,0,2,0] [] [] t51201 = true := by
  decide +kernel
def t51200 : CertTree := (.dual 30 [(1,p 0x1529492a520e290610828f34518828c2),(2,p 0xa94a495290710830d2c418820c2),(2,p 0x15294914840b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t51200_ok : checkTreeNode 11 72 9 [1,4,0,0,3,6,7,0,2,0] [8] [] t51200 = true := by
  decide +kernel
def t51199 : CertTree := (.conflictDup 3 5 8 10)
theorem t51199_ok : checkTreeNode 11 72 9 [1,4,0,7,3,6,0,0,2,8] [] [] t51199 = true := by
  decide +kernel
def t51198 : CertTree := (.conflictDup 3 5 7 9)
theorem t51198_ok : checkTreeNode 11 72 9 [1,4,0,7,3,6,0,8,2,0] [] [] t51198 = true := by
  decide +kernel
def t51197 : CertTree := (.dual 41 [(1,p 0xa94a495290714830a4144a083c718838c2),(1,p 0xa94a495290714830a4144a083c618830c2),(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t51197_ok : checkTreeNode 11 72 9 [1,4,0,7,3,6,8,0,2,0] [] [] t51197 = true := by
  decide +kernel
def t51196 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c8),(2,p 0xa94a49554839839ca),(2,p 0x54a524a9e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t51196_ok : checkTreeNode 11 72 9 [1,4,8,7,3,6,0,0,2,0] [] [] t51196 = true := by
  decide +kernel
def t51195 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t51195_ok : checkTreeNode 11 72 9 [1,4,0,7,3,6,0,0,2,0] [8] [] t51195 = true := by
  decide +kernel
def t51194 : CertTree := (.advance 3 5 t85500)
theorem t51194_ok : checkTreeNode 11 72 9 [1,4,0,6,3,0,7,0,2,8] [] [] t51194 = true := by
  dsimp only [t51194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85500_ok]
  decide +kernel
def t51193 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c731439882c518828c2),(1111,p 0x54a524318c),(3334,p 0x5294)] [])
theorem t51193_ok : checkTreeNode 11 72 9 [1,4,0,6,3,0,7,8,2,0] [] [] t51193 = true := by
  decide +kernel
def t51192 : CertTree := (.dual 41 [(1,p 0xa94a495290714830a4144a083c718838c2),(1,p 0xa94a495290714830a4144a083c618830c2),(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t51192_ok : checkTreeNode 11 72 9 [1,4,0,6,3,8,7,0,2,0] [] [] t51192 = true := by
  decide +kernel
def t51191 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51191_ok : checkTreeNode 11 72 9 [1,4,8,6,3,0,7,0,2,0] [] [] t51191 = true := by
  decide +kernel
def t51190 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398834518828c2),(2,p 0x1529492a520e44731431882c418820c2),(2,p 0x2a529229081e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t51190_ok : checkTreeNode 11 72 9 [1,4,0,6,3,0,7,0,2,0] [8] [] t51190 = true := by
  decide +kernel
def t51189 : CertTree := (.conflictDup 4 6 8 10)
theorem t51189_ok : checkTreeNode 11 72 9 [1,4,0,6,3,7,0,0,2,8] [] [] t51189 = true := by
  decide +kernel
def t51188 : CertTree := (.conflictDup 4 6 7 9)
theorem t51188_ok : checkTreeNode 11 72 9 [1,4,0,6,3,7,0,8,2,0] [] [] t51188 = true := by
  decide +kernel
def t51187 : CertTree := (.dual 41 [(1,p 0xa94a495290714830a4144a083c718838c2),(1,p 0xa94a495290714830a4144a083c618830c2),(1,p 0xa94a49529071483094144a083c618830c2)] [])
theorem t51187_ok : checkTreeNode 11 72 9 [1,4,0,6,3,7,8,0,2,0] [] [] t51187 = true := by
  decide +kernel
def t51186 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c8),(2,p 0xa94a49554839839ca),(2,p 0x54a524a9e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t51186_ok : checkTreeNode 11 72 9 [1,4,8,6,3,7,0,0,2,0] [] [] t51186 = true := by
  decide +kernel
def t51185 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t51185_ok : checkTreeNode 11 72 9 [1,4,0,6,3,7,0,0,2,0] [8] [] t51185 = true := by
  decide +kernel
def t51184 : CertTree := (.conflictDup 1 3 7 9)
theorem t51184_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,0,8,2,7] [] [] t51184 = true := by
  decide +kernel
def t51183 : CertTree := (.advance 8 10 t85499)
theorem t51183_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,8,0,2,7] [] [] t51183 = true := by
  dsimp only [t51183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85499_ok]
  decide +kernel
def t51182 : CertTree := (.conflictDup 0 3 4 6)
theorem t51182_ok : checkTreeNode 11 72 9 [1,4,6,0,3,8,0,0,2,7] [] [] t51182 = true := by
  decide +kernel
def t51181 : CertTree := (.conflictDup 0 3 3 5)
theorem t51181_ok : checkTreeNode 11 72 9 [1,4,6,8,3,0,0,0,2,7] [] [] t51181 = true := by
  decide +kernel
def t51180 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t51180_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,0,0,2,7] [8] [] t51180 = true := by
  decide +kernel
def t51179 : CertTree := (.conflictDup 1 3 8 10)
theorem t51179_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,7,0,2,8] [] [] t51179 = true := by
  decide +kernel
def t51178 : CertTree := (.conflictDup 1 3 7 9)
theorem t51178_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,7,8,2,0] [] [] t51178 = true := by
  decide +kernel
def t51177 : CertTree := (.conflictDup 0 3 4 6)
theorem t51177_ok : checkTreeNode 11 72 9 [1,4,6,0,3,8,7,0,2,0] [] [] t51177 = true := by
  decide +kernel
def t51176 : CertTree := (.conflictDup 0 3 3 5)
theorem t51176_ok : checkTreeNode 11 72 9 [1,4,6,8,3,0,7,0,2,0] [] [] t51176 = true := by
  decide +kernel
def t51175 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t51175_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,7,0,2,0] [8] [] t51175 = true := by
  decide +kernel
def t51028 : CertTree := (.advance 7 9 t85307)
theorem t51028_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,0,7,2,6] [] [] t51028 = true := by
  dsimp only [t51028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85307_ok]
  decide +kernel
def t51027 : CertTree := (.branch false t85302 [(2,t85303),(4,t85304),(5,t85305),(7,t85306)])
theorem t51027_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,7,0,2,6] [] [] t51027 = true := by
  dsimp only [t51027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85302_ok,t85303_ok,t85304_ok,t85305_ok,t85306_ok]
  decide +kernel
def t51026 : CertTree := (.branch false t85297 [(2,t85298),(4,t85299),(6,t85300),(7,t85301)])
theorem t51026_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,0,0,2,6] [] [] t51026 = true := by
  dsimp only [t51026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85297_ok,t85298_ok,t85299_ok,t85300_ok,t85301_ok]
  decide +kernel
def t51025 : CertTree := (.branch false t85292 [(2,t85293),(5,t85294),(6,t85295),(7,t85296)])
theorem t51025_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,0,0,2,6] [] [] t51025 = true := by
  dsimp only [t51025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85292_ok,t85293_ok,t85294_ok,t85295_ok,t85296_ok]
  decide +kernel
def t26249 : CertTree := (.conflictDup 4 6 8 10)
theorem t26249_ok : checkTreeNode 11 72 8 [1,4,0,0,3,6,0,0,2,7] [] [] t26249 = true := by
  decide +kernel
def t26248 : CertTree := (.conflictDup 4 6 7 9)
theorem t26248_ok : checkTreeNode 11 72 8 [1,4,0,0,3,6,0,7,2,0] [] [] t26248 = true := by
  decide +kernel
def t26247 : CertTree := (.branch false t51200 [(2,t51201),(3,t51202),(7,t51203),(9,t51204)])
theorem t26247_ok : checkTreeNode 11 72 8 [1,4,0,0,3,6,7,0,2,0] [] [] t26247 = true := by
  dsimp only [t26247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51200_ok,t51201_ok,t51202_ok,t51203_ok,t51204_ok]
  decide +kernel
def t26246 : CertTree := (.branch false t51195 [(2,t51196),(6,t51197),(7,t51198),(9,t51199)])
theorem t26246_ok : checkTreeNode 11 72 8 [1,4,0,7,3,6,0,0,2,0] [] [] t26246 = true := by
  dsimp only [t26246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51195_ok,t51196_ok,t51197_ok,t51198_ok,t51199_ok]
  decide +kernel
def t26245 : CertTree := (.dual 4 [(1,p 0x1529492678e73073942908),(1,p 0x2a52924c739c2908)] [])
theorem t26245_ok : checkTreeNode 11 72 8 [1,4,7,0,3,6,0,0,2,0] [] [] t26245 = true := by
  decide +kernel
def t26244 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t26244_ok : checkTreeNode 11 72 8 [1,4,0,0,3,6,0,0,2,0] [7] [] t26244 = true := by
  decide +kernel
def t26243 : CertTree := (.conflictDup 3 5 8 10)
theorem t26243_ok : checkTreeNode 11 72 8 [1,4,0,6,3,0,0,0,2,7] [] [] t26243 = true := by
  decide +kernel
def t26242 : CertTree := (.conflictDup 3 5 7 9)
theorem t26242_ok : checkTreeNode 11 72 8 [1,4,0,6,3,0,0,7,2,0] [] [] t26242 = true := by
  decide +kernel
def t26241 : CertTree := (.branch false t51190 [(2,t51191),(5,t51192),(7,t51193),(9,t51194)])
theorem t26241_ok : checkTreeNode 11 72 8 [1,4,0,6,3,0,7,0,2,0] [] [] t26241 = true := by
  dsimp only [t26241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51190_ok,t51191_ok,t51192_ok,t51193_ok,t51194_ok]
  decide +kernel
def t26240 : CertTree := (.branch false t51185 [(2,t51186),(6,t51187),(7,t51188),(9,t51189)])
theorem t26240_ok : checkTreeNode 11 72 8 [1,4,0,6,3,7,0,0,2,0] [] [] t26240 = true := by
  dsimp only [t26240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51185_ok,t51186_ok,t51187_ok,t51188_ok,t51189_ok]
  decide +kernel
def t26239 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t26239_ok : checkTreeNode 11 72 8 [1,4,7,6,3,0,0,0,2,0] [] [] t26239 = true := by
  decide +kernel
def t26238 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t26238_ok : checkTreeNode 11 72 8 [1,4,0,6,3,0,0,0,2,0] [7] [] t26238 = true := by
  decide +kernel
def t26237 : CertTree := (.branch false t51180 [(3,t51181),(5,t51182),(6,t51183),(7,t51184)])
theorem t26237_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,0,0,2,7] [] [] t26237 = true := by
  dsimp only [t26237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51180_ok,t51181_ok,t51182_ok,t51183_ok,t51184_ok]
  decide +kernel
def t26236 : CertTree := (.dual 20 [(1,p 0x15294914a4134c831468a41852082902),(5,p 0x15294914a4113463142908),(1,p 0xa94a4913463142108)] [])
theorem t26236_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,0,7,2,0] [] [] t26236 = true := by
  decide +kernel
def t26235 : CertTree := (.branch false t51175 [(3,t51176),(5,t51177),(7,t51178),(9,t51179)])
theorem t26235_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,7,0,2,0] [] [] t26235 = true := by
  dsimp only [t26235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51175_ok,t51176_ok,t51177_ok,t51178_ok,t51179_ok]
  decide +kernel
def t26234 : CertTree := (.conflictDup 1 3 4 6)
theorem t26234_ok : checkTreeNode 11 72 8 [1,4,6,0,3,7,0,0,2,0] [] [] t26234 = true := by
  decide +kernel
def t26233 : CertTree := (.conflictDup 1 3 3 5)
theorem t26233_ok : checkTreeNode 11 72 8 [1,4,6,7,3,0,0,0,2,0] [] [] t26233 = true := by
  decide +kernel
def t26232 : CertTree := (.dual 30 [(1,p 0x2a529255554831478c41852082902),(2,p 0x2a529255544731468a41842082102),(2,p 0x2a529254f3c63142908),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t26232_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,0,0,2,0] [7] [] t26232 = true := by
  decide +kernel
def t26158 : CertTree := (.advance 8 10 t51028)
theorem t26158_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,0,7,2,6] [] [] t26158 = true := by
  dsimp only [t26158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51028_ok]
  decide +kernel
def t26157 : CertTree := (.advance 8 10 t51027)
theorem t26157_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,7,0,2,6] [] [] t26157 = true := by
  dsimp only [t26157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51027_ok]
  decide +kernel
def t26156 : CertTree := (.advance 8 10 t51026)
theorem t26156_ok : checkTreeNode 11 72 8 [1,4,0,3,0,7,0,0,2,6] [] [] t26156 = true := by
  dsimp only [t26156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51026_ok]
  decide +kernel
def t26155 : CertTree := (.advance 8 10 t51025)
theorem t26155_ok : checkTreeNode 11 72 8 [1,4,0,3,7,0,0,0,2,6] [] [] t26155 = true := by
  dsimp only [t26155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51025_ok]
  decide +kernel
def t26154 : CertTree := (.dual 10000 [(294,p 0x2aa9e78a520528c2944),(1471,p 0xaa279e2948),(588,p 0x2a79e314a),(294,p 0x2679a294a),(882,p 0x79a294a)] [])
theorem t26154_ok : checkTreeNode 11 72 8 [1,4,7,3,0,0,0,0,2,6] [] [] t26154 = true := by
  decide +kernel
def t26153 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t26153_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,0,0,2,6] [7] [] t26153 = true := by
  decide +kernel
def t10732 : CertTree := (.branch false t26244 [(2,t26245),(3,t26246),(6,t26247),(7,t26248),(9,t26249)])
theorem t10732_ok : checkTreeNode 11 72 7 [1,4,0,0,3,6,0,0,2,0] [] [] t10732 = true := by
  dsimp only [t10732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26244_ok,t26245_ok,t26246_ok,t26247_ok,t26248_ok,t26249_ok]
  decide +kernel
def t10731 : CertTree := (.branch false t26238 [(2,t26239),(5,t26240),(6,t26241),(7,t26242),(9,t26243)])
theorem t10731_ok : checkTreeNode 11 72 7 [1,4,0,6,3,0,0,0,2,0] [] [] t10731 = true := by
  dsimp only [t10731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26238_ok,t26239_ok,t26240_ok,t26241_ok,t26242_ok,t26243_ok]
  decide +kernel
def t10730 : CertTree := (.branch false t26232 [(3,t26233),(5,t26234),(6,t26235),(7,t26236),(9,t26237)])
theorem t10730_ok : checkTreeNode 11 72 7 [1,4,6,0,3,0,0,0,2,0] [] [] t10730 = true := by
  dsimp only [t10730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26232_ok,t26233_ok,t26234_ok,t26235_ok,t26236_ok,t26237_ok]
  decide +kernel
def t10729 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f34518828c2),(2,p 0x54a524aaa88e628d2c418820c2),(2,p 0x54a524a9e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t10729_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,0,0,2,0] [6] [] t10729 = true := by
  decide +kernel
def t10651 : CertTree := (.branch false t26153 [(2,t26154),(4,t26155),(5,t26156),(6,t26157),(7,t26158)])
theorem t10651_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,0,0,2,6] [] [] t10651 = true := by
  dsimp only [t10651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26153_ok,t26154_ok,t26155_ok,t26156_ok,t26157_ok,t26158_ok]
  decide +kernel
end Pure11L72
