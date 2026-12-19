import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226117 : CertTree := (.conflictDup 1 4 7 10)
theorem t226117_ok : checkTreeNode 11 72 16 [1,5,4,15,2,12,7,13,3,8] [] [] t226117 = true := by
  decide +kernel
def t226116 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t226116_ok : checkTreeNode 11 72 16 [1,5,4,0,2,12,7,13,3,8] [15] [] t226116 = true := by
  decide +kernel
def t220958 : CertTree := (.conflictDup 5 7 7 10)
theorem t220958_ok : checkTreeNode 11 72 15 [1,7,4,0,2,14,5,10,3,6] [] [] t220958 = true := by
  decide +kernel
def t220957 : CertTree := (.conflictDup 2 4 6 9)
theorem t220957_ok : checkTreeNode 11 72 15 [1,7,4,14,2,0,5,10,3,6] [] [] t220957 = true := by
  decide +kernel
def t220956 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t220956_ok : checkTreeNode 11 72 15 [1,7,4,0,2,0,5,10,3,6] [14] [] t220956 = true := by
  decide +kernel
def t220955 : CertTree := (.branch false t226116 [(3,t226117)])
theorem t220955_ok : checkTreeNode 11 72 15 [1,5,4,0,2,12,7,13,3,8] [] [] t220955 = true := by
  dsimp only [t220955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226116_ok,t226117_ok]
  decide +kernel
def t209101 : CertTree := (.conflictDup 4 6 7 10)
theorem t209101_ok : checkTreeNode 11 72 14 [1,11,0,4,2,13,9,7,3,5] [] [] t209101 = true := by
  decide +kernel
def t209100 : CertTree := (.conflictDup 1 3 6 10)
theorem t209100_ok : checkTreeNode 11 72 14 [1,11,13,4,2,0,9,7,3,5] [] [] t209100 = true := by
  decide +kernel
def t209099 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t209099_ok : checkTreeNode 11 72 14 [1,11,0,4,2,0,9,7,3,5] [13] [] t209099 = true := by
  decide +kernel
def t209098 : CertTree := (.conflictDup 3 6 6 9)
theorem t209098_ok : checkTreeNode 11 72 14 [1,10,0,4,2,13,7,9,3,5] [] [] t209098 = true := by
  decide +kernel
def t209097 : CertTree := (.conflictDup 2 4 7 10)
theorem t209097_ok : checkTreeNode 11 72 14 [1,10,13,4,2,0,7,9,3,5] [] [] t209097 = true := by
  decide +kernel
def t209096 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t209096_ok : checkTreeNode 11 72 14 [1,10,0,4,2,0,7,9,3,5] [13] [] t209096 = true := by
  decide +kernel
def t209095 : CertTree := (.conflictDup 4 6 7 9)
theorem t209095_ok : checkTreeNode 11 72 14 [1,6,4,0,2,13,9,12,3,5] [] [] t209095 = true := by
  decide +kernel
def t209094 : CertTree := (.conflictDup 3 5 7 9)
theorem t209094_ok : checkTreeNode 11 72 14 [1,6,4,13,2,0,9,12,3,5] [] [] t209094 = true := by
  decide +kernel
def t209093 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t209093_ok : checkTreeNode 11 72 14 [1,6,4,0,2,0,9,12,3,5] [13] [] t209093 = true := by
  decide +kernel
def t209092 : CertTree := (.conflictDup 5 7 7 10)
theorem t209092_ok : checkTreeNode 11 72 14 [1,6,4,0,2,12,9,13,3,5] [] [] t209092 = true := by
  decide +kernel
def t209091 : CertTree := (.conflictDup 1 4 4 7)
theorem t209091_ok : checkTreeNode 11 72 14 [1,6,4,13,2,12,9,0,3,5] [] [] t209091 = true := by
  decide +kernel
def t209090 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t209090_ok : checkTreeNode 11 72 14 [1,6,4,0,2,12,9,0,3,5] [13] [] t209090 = true := by
  decide +kernel
def t209089 : CertTree := (.branch false t220956 [(3,t220957),(5,t220958)])
theorem t209089_ok : checkTreeNode 11 72 14 [1,7,4,0,2,0,5,10,3,6] [] [] t209089 = true := by
  dsimp only [t209089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220956_ok,t220957_ok,t220958_ok]
  decide +kernel
def t209088 : CertTree := (.conflictDup 4 6 7 9)
theorem t209088_ok : checkTreeNode 11 72 14 [1,5,4,0,2,13,7,12,3,8] [] [] t209088 = true := by
  decide +kernel
def t209087 : CertTree := (.conflictDup 0 4 7 10)
theorem t209087_ok : checkTreeNode 11 72 14 [1,5,4,13,2,0,7,12,3,8] [] [] t209087 = true := by
  decide +kernel
def t209086 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t209086_ok : checkTreeNode 11 72 14 [1,5,4,0,2,0,7,12,3,8] [13] [] t209086 = true := by
  decide +kernel
def t209085 : CertTree := (.advance 4 6 t220955)
theorem t209085_ok : checkTreeNode 11 72 14 [1,5,4,0,2,12,7,13,3,8] [] [] t209085 = true := by
  dsimp only [t209085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220955_ok]
  decide +kernel
def t209084 : CertTree := (.conflictDup 2 5 5 7)
theorem t209084_ok : checkTreeNode 11 72 14 [1,5,4,13,2,12,7,0,3,8] [] [] t209084 = true := by
  decide +kernel
def t209083 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t209083_ok : checkTreeNode 11 72 14 [1,5,4,0,2,12,7,0,3,8] [13] [] t209083 = true := by
  decide +kernel
def t186475 : CertTree := (.branch false t209099 [(2,t209100),(5,t209101)])
theorem t186475_ok : checkTreeNode 11 72 13 [1,11,0,4,2,0,9,7,3,5] [] [] t186475 = true := by
  dsimp only [t186475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209099_ok,t209100_ok,t209101_ok]
  decide +kernel
def t186474 : CertTree := (.branch false t209096 [(2,t209097),(5,t209098)])
theorem t186474_ok : checkTreeNode 11 72 13 [1,10,0,4,2,0,7,9,3,5] [] [] t186474 = true := by
  dsimp only [t186474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209096_ok,t209097_ok,t209098_ok]
  decide +kernel
def t186473 : CertTree := (.conflictDup 5 7 7 10)
theorem t186473_ok : checkTreeNode 11 72 13 [1,9,0,4,2,12,7,11,3,5] [] [] t186473 = true := by
  decide +kernel
def t186472 : CertTree := (.conflictDup 0 4 6 10)
theorem t186472_ok : checkTreeNode 11 72 13 [1,9,12,4,2,0,7,11,3,5] [] [] t186472 = true := by
  decide +kernel
def t186471 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186471_ok : checkTreeNode 11 72 13 [1,9,0,4,2,0,7,11,3,5] [12] [] t186471 = true := by
  decide +kernel
def t186470 : CertTree := (.conflictDup 4 7 7 10)
theorem t186470_ok : checkTreeNode 11 72 13 [1,9,0,4,2,11,7,12,3,5] [] [] t186470 = true := by
  decide +kernel
def t186469 : CertTree := (.conflictDup 2 5 5 7)
theorem t186469_ok : checkTreeNode 11 72 13 [1,9,12,4,2,11,7,0,3,5] [] [] t186469 = true := by
  decide +kernel
def t186468 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t186468_ok : checkTreeNode 11 72 13 [1,9,0,4,2,11,7,0,3,5] [12] [] t186468 = true := by
  decide +kernel
def t186467 : CertTree := (.conflictDup 4 6 7 9)
theorem t186467_ok : checkTreeNode 11 72 13 [1,8,0,4,2,12,5,11,3,7] [] [] t186467 = true := by
  decide +kernel
def t186466 : CertTree := (.conflictDup 0 3 7 10)
theorem t186466_ok : checkTreeNode 11 72 13 [1,8,12,4,2,0,5,11,3,7] [] [] t186466 = true := by
  decide +kernel
def t186465 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186465_ok : checkTreeNode 11 72 13 [1,8,0,4,2,0,5,11,3,7] [12] [] t186465 = true := by
  decide +kernel
def t186464 : CertTree := (.branch false t209093 [(3,t209094),(5,t209095)])
theorem t186464_ok : checkTreeNode 11 72 13 [1,6,4,0,2,0,9,12,3,5] [] [] t186464 = true := by
  dsimp only [t186464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209093_ok,t209094_ok,t209095_ok]
  decide +kernel
def t186463 : CertTree := (.branch false t209090 [(3,t209091),(7,t209092)])
theorem t186463_ok : checkTreeNode 11 72 13 [1,6,4,0,2,12,9,0,3,5] [] [] t186463 = true := by
  dsimp only [t186463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209090_ok,t209091_ok,t209092_ok]
  decide +kernel
def t186462 : CertTree := (.dual 2 [(1,p 0x25081a318a)] [])
theorem t186462_ok : checkTreeNode 11 72 13 [1,6,4,12,2,0,9,0,3,5] [] [] t186462 = true := by
  decide +kernel
def t186461 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t186461_ok : checkTreeNode 11 72 13 [1,6,4,0,2,0,9,0,3,5] [12] [] t186461 = true := by
  decide +kernel
def t186460 : CertTree := (.advance 7 9 t209089)
theorem t186460_ok : checkTreeNode 11 72 13 [1,7,4,0,2,0,5,10,3,6] [] [] t186460 = true := by
  dsimp only [t186460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209089_ok]
  decide +kernel
def t186459 : CertTree := (.branch false t209086 [(3,t209087),(5,t209088)])
theorem t186459_ok : checkTreeNode 11 72 13 [1,5,4,0,2,0,7,12,3,8] [] [] t186459 = true := by
  dsimp only [t186459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209086_ok,t209087_ok,t209088_ok]
  decide +kernel
def t186458 : CertTree := (.branch false t209083 [(3,t209084),(7,t209085)])
theorem t186458_ok : checkTreeNode 11 72 13 [1,5,4,0,2,12,7,0,3,8] [] [] t186458 = true := by
  dsimp only [t186458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209083_ok,t209084_ok,t209085_ok]
  decide +kernel
def t186457 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186457_ok : checkTreeNode 11 72 13 [1,5,4,12,2,0,7,0,3,8] [] [] t186457 = true := by
  decide +kernel
def t186456 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t186456_ok : checkTreeNode 11 72 13 [1,5,4,0,2,0,7,0,3,8] [12] [] t186456 = true := by
  decide +kernel
def t155195 : CertTree := (.dual 4 [(1,p 0x58a1082),(1,p 0x38a1082)] [])
theorem t155195_ok : checkTreeNode 11 72 12 [1,0,0,4,2,11,9,7,3,5] [] [] t155195 = true := by
  decide +kernel
def t155194 : CertTree := (.conflictDup 2 4 7 10)
theorem t155194_ok : checkTreeNode 11 72 12 [1,0,11,4,2,0,9,7,3,5] [] [] t155194 = true := by
  decide +kernel
def t155193 : CertTree := (.advance 0 2 t186475)
theorem t155193_ok : checkTreeNode 11 72 12 [1,11,0,4,2,0,9,7,3,5] [] [] t155193 = true := by
  dsimp only [t155193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186475_ok]
  decide +kernel
def t155192 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t155192_ok : checkTreeNode 11 72 12 [1,0,0,4,2,0,9,7,3,5] [11] [] t155192 = true := by
  decide +kernel
def t155191 : CertTree := (.advance 7 9 t186474)
theorem t155191_ok : checkTreeNode 11 72 12 [1,10,0,4,2,0,7,9,3,5] [] [] t155191 = true := by
  dsimp only [t155191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186474_ok]
  decide +kernel
def t155190 : CertTree := (.branch false t186471 [(2,t186472),(5,t186473)])
theorem t155190_ok : checkTreeNode 11 72 12 [1,9,0,4,2,0,7,11,3,5] [] [] t155190 = true := by
  dsimp only [t155190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186471_ok,t186472_ok,t186473_ok]
  decide +kernel
def t155189 : CertTree := (.branch false t186468 [(2,t186469),(7,t186470)])
theorem t155189_ok : checkTreeNode 11 72 12 [1,9,0,4,2,11,7,0,3,5] [] [] t155189 = true := by
  dsimp only [t155189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186468_ok,t186469_ok,t186470_ok]
  decide +kernel
def t155188 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t155188_ok : checkTreeNode 11 72 12 [1,9,11,4,2,0,7,0,3,5] [] [] t155188 = true := by
  decide +kernel
def t155187 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t155187_ok : checkTreeNode 11 72 12 [1,9,0,4,2,0,7,0,3,5] [11] [] t155187 = true := by
  decide +kernel
def t155186 : CertTree := (.branch false t186465 [(2,t186466),(5,t186467)])
theorem t155186_ok : checkTreeNode 11 72 12 [1,8,0,4,2,0,5,11,3,7] [] [] t155186 = true := by
  dsimp only [t155186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186465_ok,t186466_ok,t186467_ok]
  decide +kernel
def t155185 : CertTree := (.dual 11 [(1,p 0x15290712830941442083c518828c2)] [])
theorem t155185_ok : checkTreeNode 11 72 12 [1,8,0,4,2,11,5,0,3,7] [] [] t155185 = true := by
  decide +kernel
def t155184 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t155184_ok : checkTreeNode 11 72 12 [1,8,11,4,2,0,5,0,3,7] [] [] t155184 = true := by
  decide +kernel
def t155183 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t155183_ok : checkTreeNode 11 72 12 [1,8,0,4,2,0,5,0,3,7] [11] [] t155183 = true := by
  decide +kernel
def t155182 : CertTree := (.branch false t186461 [(3,t186462),(5,t186463),(7,t186464)])
theorem t155182_ok : checkTreeNode 11 72 12 [1,6,4,0,2,0,9,0,3,5] [] [] t155182 = true := by
  dsimp only [t155182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186461_ok,t186462_ok,t186463_ok,t186464_ok]
  decide +kernel
def t155181 : CertTree := (.advance 0 3 t186460)
theorem t155181_ok : checkTreeNode 11 72 12 [1,7,4,0,2,0,5,10,3,6] [] [] t155181 = true := by
  dsimp only [t155181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186460_ok]
  decide +kernel
def t155180 : CertTree := (.branch false t186456 [(3,t186457),(5,t186458),(7,t186459)])
theorem t155180_ok : checkTreeNode 11 72 12 [1,5,4,0,2,0,7,0,3,8] [] [] t155180 = true := by
  dsimp only [t155180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186456_ok,t186457_ok,t186458_ok,t186459_ok]
  decide +kernel
def t117682 : CertTree := (.branch false t155192 [(1,t155193),(2,t155194),(5,t155195)])
theorem t117682_ok : checkTreeNode 11 72 11 [1,0,0,4,2,0,9,7,3,5] [] [] t117682 = true := by
  dsimp only [t117682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155192_ok,t155193_ok,t155194_ok,t155195_ok]
  decide +kernel
def t117681 : CertTree := (.conflictDup 5 7 7 10)
theorem t117681_ok : checkTreeNode 11 72 11 [1,0,0,4,2,10,7,9,3,5] [] [] t117681 = true := by
  decide +kernel
def t117680 : CertTree := (.conflictDup 2 5 6 8)
theorem t117680_ok : checkTreeNode 11 72 11 [1,0,10,4,2,0,7,9,3,5] [] [] t117680 = true := by
  decide +kernel
def t117679 : CertTree := (.advance 0 2 t155191)
theorem t117679_ok : checkTreeNode 11 72 11 [1,10,0,4,2,0,7,9,3,5] [] [] t117679 = true := by
  dsimp only [t117679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155191_ok]
  decide +kernel
def t117678 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t117678_ok : checkTreeNode 11 72 11 [1,0,0,4,2,0,7,9,3,5] [10] [] t117678 = true := by
  decide +kernel
def t117677 : CertTree := (.conflictDup 4 7 7 10)
theorem t117677_ok : checkTreeNode 11 72 11 [1,0,0,4,2,9,7,10,3,5] [] [] t117677 = true := by
  decide +kernel
def t117676 : CertTree := (.conflictDup 2 5 5 7)
theorem t117676_ok : checkTreeNode 11 72 11 [1,0,10,4,2,9,7,0,3,5] [] [] t117676 = true := by
  decide +kernel
def t117675 : CertTree := (.conflictDup 0 2 4 6)
theorem t117675_ok : checkTreeNode 11 72 11 [1,10,0,4,2,9,7,0,3,5] [] [] t117675 = true := by
  decide +kernel
def t117674 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t117674_ok : checkTreeNode 11 72 11 [1,0,0,4,2,9,7,0,3,5] [10] [] t117674 = true := by
  decide +kernel
def t117673 : CertTree := (.conflictDup 2 4 7 9)
theorem t117673_ok : checkTreeNode 11 72 11 [1,0,9,4,2,0,7,10,3,5] [] [] t117673 = true := by
  decide +kernel
def t117672 : CertTree := (.dual 8 [(1,p 0x2a520e2106162882)] [])
theorem t117672_ok : checkTreeNode 11 72 11 [1,0,9,4,2,10,7,0,3,5] [] [] t117672 = true := by
  decide +kernel
def t117671 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t117671_ok : checkTreeNode 11 72 11 [1,10,9,4,2,0,7,0,3,5] [] [] t117671 = true := by
  decide +kernel
def t117670 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t117670_ok : checkTreeNode 11 72 11 [1,0,9,4,2,0,7,0,3,5] [10] [] t117670 = true := by
  decide +kernel
def t117669 : CertTree := (.branch false t155187 [(2,t155188),(5,t155189),(7,t155190)])
theorem t117669_ok : checkTreeNode 11 72 11 [1,9,0,4,2,0,7,0,3,5] [] [] t117669 = true := by
  dsimp only [t117669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155187_ok,t155188_ok,t155189_ok,t155190_ok]
  decide +kernel
def t117668 : CertTree := (.branch false t155183 [(2,t155184),(5,t155185),(7,t155186)])
theorem t117668_ok : checkTreeNode 11 72 11 [1,8,0,4,2,0,5,0,3,7] [] [] t117668 = true := by
  dsimp only [t117668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155183_ok,t155184_ok,t155185_ok,t155186_ok]
  decide +kernel
def t117667 : CertTree := (.conflictDup 5 7 7 9)
theorem t117667_ok : checkTreeNode 11 72 11 [1,0,4,0,2,7,6,10,3,5] [] [] t117667 = true := by
  decide +kernel
def t117666 : CertTree := (.dual 9998 [(769,p 0xa94838a418520a21041a3082),(1154,p 0xa1082)] [])
theorem t117666_ok : checkTreeNode 11 72 11 [1,0,4,10,2,7,6,0,3,5] [] [] t117666 = true := by
  decide +kernel
def t117665 : CertTree := (.conflictDup 0 3 4 7)
theorem t117665_ok : checkTreeNode 11 72 11 [1,10,4,0,2,7,6,0,3,5] [] [] t117665 = true := by
  decide +kernel
def t117664 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t117664_ok : checkTreeNode 11 72 11 [1,0,4,0,2,7,6,0,3,5] [10] [] t117664 = true := by
  decide +kernel
def t117663 : CertTree := (.conflictDup 2 5 7 9)
theorem t117663_ok : checkTreeNode 11 72 11 [1,0,4,7,2,0,6,10,3,5] [] [] t117663 = true := by
  decide +kernel
def t117662 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t117662_ok : checkTreeNode 11 72 11 [1,0,4,7,2,10,6,0,3,5] [] [] t117662 = true := by
  decide +kernel
def t117661 : CertTree := (.conflictDup 0 2 2 4)
theorem t117661_ok : checkTreeNode 11 72 11 [1,10,4,7,2,0,6,0,3,5] [] [] t117661 = true := by
  decide +kernel
def t117660 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t117660_ok : checkTreeNode 11 72 11 [1,0,4,7,2,0,6,0,3,5] [10] [] t117660 = true := by
  decide +kernel
def t117659 : CertTree := (.advance 0 3 t155182)
theorem t117659_ok : checkTreeNode 11 72 11 [1,6,4,0,2,0,9,0,3,5] [] [] t117659 = true := by
  dsimp only [t117659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155182_ok]
  decide +kernel
def t117658 : CertTree := (.advance 1 3 t155181)
theorem t117658_ok : checkTreeNode 11 72 11 [1,7,4,0,2,0,5,10,3,6] [] [] t117658 = true := by
  dsimp only [t117658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155181_ok]
  decide +kernel
def t117657 : CertTree := (.conflictDup 0 3 4 6)
theorem t117657_ok : checkTreeNode 11 72 11 [1,7,4,0,2,10,5,0,3,6] [] [] t117657 = true := by
  decide +kernel
def t117656 : CertTree := (.conflictDup 0 3 3 5)
theorem t117656_ok : checkTreeNode 11 72 11 [1,7,4,10,2,0,5,0,3,6] [] [] t117656 = true := by
  decide +kernel
def t117655 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t117655_ok : checkTreeNode 11 72 11 [1,7,4,0,2,0,5,0,3,6] [10] [] t117655 = true := by
  decide +kernel
def t117654 : CertTree := (.conflictDup 4 7 7 10)
theorem t117654_ok : checkTreeNode 11 72 11 [1,0,4,0,2,5,10,8,3,6] [] [] t117654 = true := by
  decide +kernel
def t117653 : CertTree := (.conflictDup 3 6 7 10)
theorem t117653_ok : checkTreeNode 11 72 11 [1,0,4,10,2,5,0,8,3,6] [] [] t117653 = true := by
  decide +kernel
def t117652 : CertTree := (.conflictDup 0 2 7 9)
theorem t117652_ok : checkTreeNode 11 72 11 [1,10,4,0,2,5,0,8,3,6] [] [] t117652 = true := by
  decide +kernel
def t117651 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t117651_ok : checkTreeNode 11 72 11 [1,0,4,0,2,5,0,8,3,6] [10] [] t117651 = true := by
  decide +kernel
def t117650 : CertTree := (.conflictDup 5 7 7 9)
theorem t117650_ok : checkTreeNode 11 72 11 [1,0,4,0,2,5,8,10,3,6] [] [] t117650 = true := by
  decide +kernel
def t117649 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t117649_ok : checkTreeNode 11 72 11 [1,0,4,10,2,5,8,0,3,6] [] [] t117649 = true := by
  decide +kernel
def t117648 : CertTree := (.conflictDup 0 3 4 7)
theorem t117648_ok : checkTreeNode 11 72 11 [1,10,4,0,2,5,8,0,3,6] [] [] t117648 = true := by
  decide +kernel
def t117647 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t117647_ok : checkTreeNode 11 72 11 [1,0,4,0,2,5,8,0,3,6] [10] [] t117647 = true := by
  decide +kernel
def t117646 : CertTree := (.conflictDup 4 7 7 10)
theorem t117646_ok : checkTreeNode 11 72 11 [1,0,4,0,2,5,10,6,3,8] [] [] t117646 = true := by
  decide +kernel
def t117645 : CertTree := (.conflictDup 3 6 7 10)
theorem t117645_ok : checkTreeNode 11 72 11 [1,0,4,10,2,5,0,6,3,8] [] [] t117645 = true := by
  decide +kernel
def t117644 : CertTree := (.conflictDup 0 2 8 10)
theorem t117644_ok : checkTreeNode 11 72 11 [1,10,4,0,2,5,0,6,3,8] [] [] t117644 = true := by
  decide +kernel
def t117643 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t117643_ok : checkTreeNode 11 72 11 [1,0,4,0,2,5,0,6,3,8] [10] [] t117643 = true := by
  decide +kernel
def t117642 : CertTree := (.advance 8 10 t155180)
theorem t117642_ok : checkTreeNode 11 72 11 [1,5,4,0,2,0,7,0,3,8] [] [] t117642 = true := by
  dsimp only [t117642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155180_ok]
  decide +kernel
def t79216 : CertTree := (.advance 7 9 t117682)
theorem t79216_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,9,7,3,5] [] [] t79216 = true := by
  dsimp only [t79216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117682_ok]
  decide +kernel
def t79215 : CertTree := (.conflictDup 3 6 7 10)
theorem t79215_ok : checkTreeNode 11 72 10 [1,0,0,4,2,9,0,7,3,5] [] [] t79215 = true := by
  decide +kernel
def t79214 : CertTree := (.conflictDup 2 5 7 10)
theorem t79214_ok : checkTreeNode 11 72 10 [1,0,9,4,2,0,0,7,3,5] [] [] t79214 = true := by
  decide +kernel
def t79213 : CertTree := (.conflictDup 0 2 7 9)
theorem t79213_ok : checkTreeNode 11 72 10 [1,9,0,4,2,0,0,7,3,5] [] [] t79213 = true := by
  decide +kernel
def t79212 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t79212_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,0,7,3,5] [9] [] t79212 = true := by
  decide +kernel
def t79211 : CertTree := (.branch false t117678 [(1,t117679),(2,t117680),(5,t117681)])
theorem t79211_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,7,9,3,5] [] [] t79211 = true := by
  dsimp only [t79211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117678_ok,t117679_ok,t117680_ok,t117681_ok]
  decide +kernel
def t79210 : CertTree := (.branch false t117674 [(1,t117675),(2,t117676),(7,t117677)])
theorem t79210_ok : checkTreeNode 11 72 10 [1,0,0,4,2,9,7,0,3,5] [] [] t79210 = true := by
  dsimp only [t79210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117674_ok,t117675_ok,t117676_ok,t117677_ok]
  decide +kernel
def t79209 : CertTree := (.branch false t117670 [(1,t117671),(5,t117672),(7,t117673)])
theorem t79209_ok : checkTreeNode 11 72 10 [1,0,9,4,2,0,7,0,3,5] [] [] t79209 = true := by
  dsimp only [t79209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117670_ok,t117671_ok,t117672_ok,t117673_ok]
  decide +kernel
def t79208 : CertTree := (.advance 0 2 t117669)
theorem t79208_ok : checkTreeNode 11 72 10 [1,9,0,4,2,0,7,0,3,5] [] [] t79208 = true := by
  dsimp only [t79208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117669_ok]
  decide +kernel
def t79207 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t79207_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,7,0,3,5] [9] [] t79207 = true := by
  decide +kernel
def t79206 : CertTree := (.conflictDup 4 6 7 9)
theorem t79206_ok : checkTreeNode 11 72 10 [1,0,0,4,2,9,5,8,3,7] [] [] t79206 = true := by
  decide +kernel
def t79205 : CertTree := (.conflictDup 2 4 6 8)
theorem t79205_ok : checkTreeNode 11 72 10 [1,0,9,4,2,0,5,8,3,7] [] [] t79205 = true := by
  decide +kernel
def t79204 : CertTree := (.conflictDup 0 2 8 10)
theorem t79204_ok : checkTreeNode 11 72 10 [1,9,0,4,2,0,5,8,3,7] [] [] t79204 = true := by
  decide +kernel
def t79203 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t79203_ok : checkTreeNode 11 72 10 [1,0,0,4,2,0,5,8,3,7] [9] [] t79203 = true := by
  decide +kernel
def t79202 : CertTree := (.advance 8 10 t117668)
theorem t79202_ok : checkTreeNode 11 72 10 [1,8,0,4,2,0,5,0,3,7] [] [] t79202 = true := by
  dsimp only [t79202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117668_ok]
  decide +kernel
def t79201 : CertTree := (.branch false t117664 [(1,t117665),(3,t117666),(7,t117667)])
theorem t79201_ok : checkTreeNode 11 72 10 [1,0,4,0,2,7,6,0,3,5] [] [] t79201 = true := by
  dsimp only [t79201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117664_ok,t117665_ok,t117666_ok,t117667_ok]
  decide +kernel
def t79200 : CertTree := (.branch false t117660 [(1,t117661),(5,t117662),(7,t117663)])
theorem t79200_ok : checkTreeNode 11 72 10 [1,0,4,7,2,0,6,0,3,5] [] [] t79200 = true := by
  dsimp only [t79200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117660_ok,t117661_ok,t117662_ok,t117663_ok]
  decide +kernel
def t79199 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t79199_ok : checkTreeNode 11 72 10 [1,6,4,0,2,0,0,9,3,5] [] [] t79199 = true := by
  decide +kernel
def t79198 : CertTree := (.advance 1 3 t117659)
theorem t79198_ok : checkTreeNode 11 72 10 [1,6,4,0,2,0,9,0,3,5] [] [] t79198 = true := by
  dsimp only [t79198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117659_ok]
  decide +kernel
def t79197 : CertTree := (.conflictDup 0 3 4 6)
theorem t79197_ok : checkTreeNode 11 72 10 [1,6,4,0,2,9,0,0,3,5] [] [] t79197 = true := by
  decide +kernel
def t79196 : CertTree := (.conflictDup 0 3 3 5)
theorem t79196_ok : checkTreeNode 11 72 10 [1,6,4,9,2,0,0,0,3,5] [] [] t79196 = true := by
  decide +kernel
def t79195 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t79195_ok : checkTreeNode 11 72 10 [1,6,4,0,2,0,0,0,3,5] [9] [] t79195 = true := by
  decide +kernel
def t79194 : CertTree := (.branch false t117655 [(3,t117656),(5,t117657),(7,t117658)])
theorem t79194_ok : checkTreeNode 11 72 10 [1,7,4,0,2,0,5,0,3,6] [] [] t79194 = true := by
  dsimp only [t79194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117655_ok,t117656_ok,t117657_ok,t117658_ok]
  decide +kernel
def t79193 : CertTree := (.branch false t117651 [(1,t117652),(3,t117653),(6,t117654)])
theorem t79193_ok : checkTreeNode 11 72 10 [1,0,4,0,2,5,0,8,3,6] [] [] t79193 = true := by
  dsimp only [t79193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117651_ok,t117652_ok,t117653_ok,t117654_ok]
  decide +kernel
def t79192 : CertTree := (.branch false t117647 [(1,t117648),(3,t117649),(7,t117650)])
theorem t79192_ok : checkTreeNode 11 72 10 [1,0,4,0,2,5,8,0,3,6] [] [] t79192 = true := by
  dsimp only [t79192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117647_ok,t117648_ok,t117649_ok,t117650_ok]
  decide +kernel
def t79191 : CertTree := (.branch false t117643 [(1,t117644),(3,t117645),(6,t117646)])
theorem t79191_ok : checkTreeNode 11 72 10 [1,0,4,0,2,5,0,6,3,8] [] [] t79191 = true := by
  dsimp only [t79191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117643_ok,t117644_ok,t117645_ok,t117646_ok]
  decide +kernel
def t79190 : CertTree := (.advance 0 3 t117642)
theorem t79190_ok : checkTreeNode 11 72 10 [1,5,4,0,2,0,7,0,3,8] [] [] t79190 = true := by
  dsimp only [t79190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117642_ok]
  decide +kernel
def t45818 : CertTree := (.branch false t79212 [(1,t79213),(2,t79214),(5,t79215),(6,t79216)])
theorem t45818_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,0,7,3,5] [] [] t45818 = true := by
  dsimp only [t45818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79212_ok,t79213_ok,t79214_ok,t79215_ok,t79216_ok]
  decide +kernel
def t45817 : CertTree := (.branch false t79207 [(1,t79208),(2,t79209),(5,t79210),(7,t79211)])
theorem t45817_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,7,0,3,5] [] [] t45817 = true := by
  dsimp only [t45817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79207_ok,t79208_ok,t79209_ok,t79210_ok,t79211_ok]
  decide +kernel
def t45816 : CertTree := (.branch false t79203 [(1,t79204),(2,t79205),(5,t79206)])
theorem t45816_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,5,8,3,7] [] [] t45816 = true := by
  dsimp only [t45816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79203_ok,t79204_ok,t79205_ok,t79206_ok]
  decide +kernel
def t45815 : CertTree := (.conflictDup 4 6 8 10)
theorem t45815_ok : checkTreeNode 11 72 9 [1,0,0,4,2,8,5,0,3,7] [] [] t45815 = true := by
  decide +kernel
def t45814 : CertTree := (.dual 40 [(2,p 0x2a520e548314398818c3162882),(3,p 0x1529071e398a1cc4162882)] [])
theorem t45814_ok : checkTreeNode 11 72 9 [1,0,8,4,2,0,5,0,3,7] [] [] t45814 = true := by
  decide +kernel
def t45813 : CertTree := (.advance 0 2 t79202)
theorem t45813_ok : checkTreeNode 11 72 9 [1,8,0,4,2,0,5,0,3,7] [] [] t45813 = true := by
  dsimp only [t45813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79202_ok]
  decide +kernel
def t45812 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t45812_ok : checkTreeNode 11 72 9 [1,0,0,4,2,0,5,0,3,7] [8] [] t45812 = true := by
  decide +kernel
def t45811 : CertTree := (.advance 4 6 t79201)
theorem t45811_ok : checkTreeNode 11 72 9 [1,0,4,0,2,7,6,0,3,5] [] [] t45811 = true := by
  dsimp only [t45811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79201_ok]
  decide +kernel
def t45810 : CertTree := (.advance 3 5 t79200)
theorem t45810_ok : checkTreeNode 11 72 9 [1,0,4,7,2,0,6,0,3,5] [] [] t45810 = true := by
  dsimp only [t45810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79200_ok]
  decide +kernel
def t45809 : CertTree := (.branch false t79195 [(3,t79196),(5,t79197),(6,t79198),(7,t79199)])
theorem t45809_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,0,0,3,5] [] [] t45809 = true := by
  dsimp only [t45809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79195_ok,t79196_ok,t79197_ok,t79198_ok,t79199_ok]
  decide +kernel
def t45808 : CertTree := (.advance 8 10 t79194)
theorem t45808_ok : checkTreeNode 11 72 9 [1,7,4,0,2,0,5,0,3,6] [] [] t45808 = true := by
  dsimp only [t45808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79194_ok]
  decide +kernel
def t45807 : CertTree := (.conflictDup 0 3 8 10)
theorem t45807_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,5,0,3,8] [] [] t45807 = true := by
  decide +kernel
def t45806 : CertTree := (.conflictDup 0 3 7 9)
theorem t45806_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,5,8,3,0] [] [] t45806 = true := by
  decide +kernel
def t45805 : CertTree := (.conflictDup 1 3 4 6)
theorem t45805_ok : checkTreeNode 11 72 9 [1,6,4,0,2,8,5,0,3,0] [] [] t45805 = true := by
  decide +kernel
def t45804 : CertTree := (.conflictDup 1 3 3 5)
theorem t45804_ok : checkTreeNode 11 72 9 [1,6,4,8,2,0,5,0,3,0] [] [] t45804 = true := by
  decide +kernel
def t45803 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45803_ok : checkTreeNode 11 72 9 [1,6,4,0,2,0,5,0,3,0] [8] [] t45803 = true := by
  decide +kernel
def t45802 : CertTree := (.advance 8 10 t79193)
theorem t45802_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,0,8,3,6] [] [] t45802 = true := by
  dsimp only [t45802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79193_ok]
  decide +kernel
def t45801 : CertTree := (.advance 8 10 t79192)
theorem t45801_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,8,0,3,6] [] [] t45801 = true := by
  dsimp only [t45801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79192_ok]
  decide +kernel
def t45800 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t45800_ok : checkTreeNode 11 72 9 [1,0,4,8,2,5,0,0,3,6] [] [] t45800 = true := by
  decide +kernel
def t45799 : CertTree := (.conflictDup 0 2 8 10)
theorem t45799_ok : checkTreeNode 11 72 9 [1,8,4,0,2,5,0,0,3,6] [] [] t45799 = true := by
  decide +kernel
def t45798 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t45798_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,0,0,3,6] [8] [] t45798 = true := by
  decide +kernel
def t45797 : CertTree := (.advance 7 9 t79191)
theorem t45797_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,0,6,3,8] [] [] t45797 = true := by
  dsimp only [t45797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79191_ok]
  decide +kernel
def t45796 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t45796_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,8,6,3,0] [] [] t45796 = true := by
  decide +kernel
def t45795 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t45795_ok : checkTreeNode 11 72 9 [1,0,4,8,2,5,0,6,3,0] [] [] t45795 = true := by
  decide +kernel
def t45794 : CertTree := (.conflictDup 0 2 7 9)
theorem t45794_ok : checkTreeNode 11 72 9 [1,8,4,0,2,5,0,6,3,0] [] [] t45794 = true := by
  decide +kernel
def t45793 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t45793_ok : checkTreeNode 11 72 9 [1,0,4,0,2,5,0,6,3,0] [8] [] t45793 = true := by
  decide +kernel
def t45792 : CertTree := (.advance 1 3 t79190)
theorem t45792_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,7,0,3,8] [] [] t45792 = true := by
  dsimp only [t45792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79190_ok]
  decide +kernel
def t45791 : CertTree := (.dual 10004 [(455,p 0xa94a48a520528e4c931468c41852082902),(2727,p 0x54a52452903463142908)] [])
theorem t45791_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,7,8,3,0] [] [] t45791 = true := by
  decide +kernel
def t45790 : CertTree := (.conflictDup 0 3 4 6)
theorem t45790_ok : checkTreeNode 11 72 9 [1,5,4,0,2,8,7,0,3,0] [] [] t45790 = true := by
  decide +kernel
def t45789 : CertTree := (.conflictDup 0 3 3 5)
theorem t45789_ok : checkTreeNode 11 72 9 [1,5,4,8,2,0,7,0,3,0] [] [] t45789 = true := by
  decide +kernel
def t45788 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45788_ok : checkTreeNode 11 72 9 [1,5,4,0,2,0,7,0,3,0] [8] [] t45788 = true := by
  decide +kernel
def t22711 : CertTree := (.advance 8 10 t45818)
theorem t22711_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,0,7,3,5] [] [] t22711 = true := by
  dsimp only [t22711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45818_ok]
  decide +kernel
def t22710 : CertTree := (.advance 8 10 t45817)
theorem t22710_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,7,0,3,5] [] [] t22710 = true := by
  dsimp only [t22710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45817_ok]
  decide +kernel
def t22709 : CertTree := (.dual 10005 [(417,p 0x55528e614728a39079a3082),(833,p 0x4c739c48a1082),(833,p 0x44739c48a1082),(1250,p 0x44739c38a1082)] [])
theorem t22709_ok : checkTreeNode 11 72 8 [1,0,0,4,2,7,0,0,3,5] [] [] t22709 = true := by
  decide +kernel
def t22708 : CertTree := (.dual 8 [(1,p 0x555447314398818c3162882),(1,p 0x4210)] [])
theorem t22708_ok : checkTreeNode 11 72 8 [1,0,7,4,2,0,0,0,3,5] [] [] t22708 = true := by
  decide +kernel
def t22707 : CertTree := (.conflictDup 0 2 8 10)
theorem t22707_ok : checkTreeNode 11 72 8 [1,7,0,4,2,0,0,0,3,5] [] [] t22707 = true := by
  decide +kernel
def t22706 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t22706_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,0,0,3,5] [7] [] t22706 = true := by
  decide +kernel
def t22705 : CertTree := (.dual 10000 [(3333,p 0x2668c628631058a1082),(1667,p 0xa1082)] [])
theorem t22705_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,0,5,3,7] [] [] t22705 = true := by
  decide +kernel
def t22704 : CertTree := (.dual 20 [(1,p 0x15294914a40a51c99262883105962882),(1,p 0x15294914a40a51c99062873105962882),(2,p 0x54a52438a1082)] [])
theorem t22704_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,7,5,3,0] [] [] t22704 = true := by
  decide +kernel
def t22703 : CertTree := (.dual 50 [(2,p 0x15294914a41528e612728939069a2882),(1,p 0x15294914a41520e60e72873906962882),(2,p 0x15294914a4151ce60e72873905962882),(3,p 0x54a5241084),(5,p 0xa5281084),(17,p 0x5294)] [])
theorem t22703_ok : checkTreeNode 11 72 8 [1,0,0,4,2,7,0,5,3,0] [] [] t22703 = true := by
  decide +kernel
def t22702 : CertTree := (.dual 10000 [(385,p 0x15294914a4154c731439881cc3162882),(1153,p 0xa94a48a5209a2318a18c4122082),(385,p 0x294a1e318c),(4615,p 0x5294)] [])
theorem t22702_ok : checkTreeNode 11 72 8 [1,0,7,4,2,0,0,5,3,0] [] [] t22702 = true := by
  decide +kernel
def t22701 : CertTree := (.conflictDup 0 2 7 9)
theorem t22701_ok : checkTreeNode 11 72 8 [1,7,0,4,2,0,0,5,3,0] [] [] t22701 = true := by
  decide +kernel
def t22700 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873106962882),(2,p 0x2a529229482a88e62863105922082),(2,p 0x15294914a40f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t22700_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,0,5,3,0] [7] [] t22700 = true := by
  decide +kernel
def t22699 : CertTree := (.branch false t45812 [(1,t45813),(2,t45814),(5,t45815),(7,t45816)])
theorem t22699_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,5,0,3,7] [] [] t22699 = true := by
  dsimp only [t22699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45812_ok,t45813_ok,t45814_ok,t45815_ok,t45816_ok]
  decide +kernel
def t22698 : CertTree := (.dual 20 [(1,p 0x15294914a40a51c99262883105962882),(1,p 0x15294914a40a51c99062873105962882),(2,p 0x54a52438a1082)] [])
theorem t22698_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,5,7,3,0] [] [] t22698 = true := by
  decide +kernel
def t22697 : CertTree := (.dual 50 [(2,p 0x1529492a520e290612828941069a2882),(1,p 0x54a524a9483884186962882),(2,p 0x2a529254a41c5962882),(3,p 0xa94a4884201084),(2,p 0x14a5084201084),(3,p 0xa5281084),(17,p 0x5294)] [])
theorem t22697_ok : checkTreeNode 11 72 8 [1,0,0,4,2,7,5,0,3,0] [] [] t22697 = true := by
  decide +kernel
def t22696 : CertTree := (.dual 50 [(2,p 0x1529492a520e549314498818c31a2882),(1,p 0x1529492a520e447314398818c3162882),(2,p 0xa94a49529071e398a1cc4162882),(3,p 0xa94a4884201084),(2,p 0x14a5084201084),(3,p 0xa5281084),(17,p 0x5294)] [])
theorem t22696_ok : checkTreeNode 11 72 8 [1,0,7,4,2,0,5,0,3,0] [] [] t22696 = true := by
  decide +kernel
def t22695 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t22695_ok : checkTreeNode 11 72 8 [1,7,0,4,2,0,5,0,3,0] [] [] t22695 = true := by
  decide +kernel
def t22694 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t22694_ok : checkTreeNode 11 72 8 [1,0,0,4,2,0,5,0,3,0] [7] [] t22694 = true := by
  decide +kernel
def t22693 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22693_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,7,6,3,5] [] [] t22693 = true := by
  decide +kernel
def t22692 : CertTree := (.conflictDup 4 6 7 9)
theorem t22692_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,0,6,3,5] [] [] t22692 = true := by
  decide +kernel
def t22691 : CertTree := (.conflictDup 3 5 7 9)
theorem t22691_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,0,6,3,5] [] [] t22691 = true := by
  decide +kernel
def t22690 : CertTree := (.conflictDup 0 2 8 10)
theorem t22690_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,0,6,3,5] [] [] t22690 = true := by
  decide +kernel
def t22689 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22689_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,0,6,3,5] [7] [] t22689 = true := by
  decide +kernel
def t22688 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22688_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,6,7,3,5] [] [] t22688 = true := by
  decide +kernel
def t22687 : CertTree := (.advance 8 10 t45811)
theorem t22687_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,6,0,3,5] [] [] t22687 = true := by
  dsimp only [t22687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45811_ok]
  decide +kernel
def t22686 : CertTree := (.advance 8 10 t45810)
theorem t22686_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,6,0,3,5] [] [] t22686 = true := by
  dsimp only [t22686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45810_ok]
  decide +kernel
def t22685 : CertTree := (.conflictDup 0 2 8 10)
theorem t22685_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,6,0,3,5] [] [] t22685 = true := by
  decide +kernel
def t22684 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t22684_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,6,0,3,5] [7] [] t22684 = true := by
  decide +kernel
def t22683 : CertTree := (.advance 8 10 t45809)
theorem t22683_ok : checkTreeNode 11 72 8 [1,6,4,0,2,0,0,0,3,5] [] [] t22683 = true := by
  dsimp only [t22683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45809_ok]
  decide +kernel
def t22682 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22682_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,7,5,3,6] [] [] t22682 = true := by
  decide +kernel
def t22681 : CertTree := (.conflictDup 4 6 8 10)
theorem t22681_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,0,5,3,6] [] [] t22681 = true := by
  decide +kernel
def t22680 : CertTree := (.conflictDup 3 5 8 10)
theorem t22680_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,0,5,3,6] [] [] t22680 = true := by
  decide +kernel
def t22679 : CertTree := (.conflictDup 0 2 7 9)
theorem t22679_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,0,5,3,6] [] [] t22679 = true := by
  decide +kernel
def t22678 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22678_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,0,5,3,6] [7] [] t22678 = true := by
  decide +kernel
def t22677 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22677_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,5,7,3,6] [] [] t22677 = true := by
  decide +kernel
def t22676 : CertTree := (.conflictDup 4 6 8 10)
theorem t22676_ok : checkTreeNode 11 72 8 [1,0,4,0,2,7,5,0,3,6] [] [] t22676 = true := by
  decide +kernel
def t22675 : CertTree := (.conflictDup 3 5 8 10)
theorem t22675_ok : checkTreeNode 11 72 8 [1,0,4,7,2,0,5,0,3,6] [] [] t22675 = true := by
  decide +kernel
def t22674 : CertTree := (.advance 0 2 t45808)
theorem t22674_ok : checkTreeNode 11 72 8 [1,7,4,0,2,0,5,0,3,6] [] [] t22674 = true := by
  dsimp only [t22674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45808_ok]
  decide +kernel
def t22673 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t22673_ok : checkTreeNode 11 72 8 [1,0,4,0,2,0,5,0,3,6] [7] [] t22673 = true := by
  decide +kernel
def t22672 : CertTree := (.branch false t45803 [(3,t45804),(5,t45805),(7,t45806),(9,t45807)])
theorem t22672_ok : checkTreeNode 11 72 8 [1,6,4,0,2,0,5,0,3,0] [] [] t22672 = true := by
  dsimp only [t22672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45803_ok,t45804_ok,t45805_ok,t45806_ok,t45807_ok]
  decide +kernel
def t22671 : CertTree := (.branch false t45798 [(1,t45799),(3,t45800),(6,t45801),(7,t45802)])
theorem t22671_ok : checkTreeNode 11 72 8 [1,0,4,0,2,5,0,0,3,6] [] [] t22671 = true := by
  dsimp only [t22671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45798_ok,t45799_ok,t45800_ok,t45801_ok,t45802_ok]
  decide +kernel
def t22670 : CertTree := (.branch false t45793 [(1,t45794),(3,t45795),(6,t45796),(9,t45797)])
theorem t22670_ok : checkTreeNode 11 72 8 [1,0,4,0,2,5,0,6,3,0] [] [] t22670 = true := by
  dsimp only [t22670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45793_ok,t45794_ok,t45795_ok,t45796_ok,t45797_ok]
  decide +kernel
def t22669 : CertTree := (.conflictDup 0 3 8 10)
theorem t22669_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,0,0,3,7] [] [] t22669 = true := by
  decide +kernel
def t22668 : CertTree := (.conflictDup 0 3 7 9)
theorem t22668_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,0,7,3,0] [] [] t22668 = true := by
  decide +kernel
def t22667 : CertTree := (.branch false t45788 [(3,t45789),(5,t45790),(7,t45791),(9,t45792)])
theorem t22667_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,7,0,3,0] [] [] t22667 = true := by
  dsimp only [t22667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45788_ok,t45789_ok,t45790_ok,t45791_ok,t45792_ok]
  decide +kernel
def t22666 : CertTree := (.conflictDup 1 3 4 6)
theorem t22666_ok : checkTreeNode 11 72 8 [1,5,4,0,2,7,0,0,3,0] [] [] t22666 = true := by
  decide +kernel
def t22665 : CertTree := (.conflictDup 1 3 3 5)
theorem t22665_ok : checkTreeNode 11 72 8 [1,5,4,7,2,0,0,0,3,0] [] [] t22665 = true := by
  decide +kernel
def t22664 : CertTree := (.dual 30 [(1,p 0x2a529255554831478c41852082902),(2,p 0x2a529255544731468a41842082102),(2,p 0x2a529254f3c63142908),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t22664_ok : checkTreeNode 11 72 8 [1,5,4,0,2,0,0,0,3,0] [7] [] t22664 = true := by
  decide +kernel
def t8717 : CertTree := (.branch false t22706 [(1,t22707),(2,t22708),(5,t22709),(6,t22710),(7,t22711)])
theorem t8717_ok : checkTreeNode 11 72 7 [1,0,0,4,2,0,0,0,3,5] [] [] t8717 = true := by
  dsimp only [t8717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22706_ok,t22707_ok,t22708_ok,t22709_ok,t22710_ok,t22711_ok]
  decide +kernel
def t8716 : CertTree := (.branch false t22700 [(1,t22701),(2,t22702),(5,t22703),(6,t22704),(9,t22705)])
theorem t8716_ok : checkTreeNode 11 72 7 [1,0,0,4,2,0,0,5,3,0] [] [] t8716 = true := by
  dsimp only [t8716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22700_ok,t22701_ok,t22702_ok,t22703_ok,t22704_ok,t22705_ok]
  decide +kernel
def t8715 : CertTree := (.branch false t22694 [(1,t22695),(2,t22696),(5,t22697),(7,t22698),(9,t22699)])
theorem t8715_ok : checkTreeNode 11 72 7 [1,0,0,4,2,0,5,0,3,0] [] [] t8715 = true := by
  dsimp only [t8715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22694_ok,t22695_ok,t22696_ok,t22697_ok,t22698_ok,t22699_ok]
  decide +kernel
def t8714 : CertTree := (.branch false t22689 [(1,t22690),(3,t22691),(5,t22692),(6,t22693)])
theorem t8714_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,0,6,3,5] [] [] t8714 = true := by
  dsimp only [t8714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22689_ok,t22690_ok,t22691_ok,t22692_ok,t22693_ok]
  decide +kernel
def t8713 : CertTree := (.branch false t22684 [(1,t22685),(3,t22686),(5,t22687),(7,t22688)])
theorem t8713_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,6,0,3,5] [] [] t8713 = true := by
  dsimp only [t8713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22684_ok,t22685_ok,t22686_ok,t22687_ok,t22688_ok]
  decide +kernel
def t8712 : CertTree := (.conflictDup 4 6 8 10)
theorem t8712_ok : checkTreeNode 11 72 7 [1,0,4,0,2,6,0,0,3,5] [] [] t8712 = true := by
  decide +kernel
def t8711 : CertTree := (.conflictDup 3 5 8 10)
theorem t8711_ok : checkTreeNode 11 72 7 [1,0,4,6,2,0,0,0,3,5] [] [] t8711 = true := by
  decide +kernel
def t8710 : CertTree := (.advance 0 2 t22683)
theorem t8710_ok : checkTreeNode 11 72 7 [1,6,4,0,2,0,0,0,3,5] [] [] t8710 = true := by
  dsimp only [t8710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22683_ok]
  decide +kernel
def t8709 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t8709_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,0,0,3,5] [6] [] t8709 = true := by
  decide +kernel
def t8708 : CertTree := (.branch false t22678 [(1,t22679),(3,t22680),(5,t22681),(6,t22682)])
theorem t8708_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,0,5,3,6] [] [] t8708 = true := by
  dsimp only [t8708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22678_ok,t22679_ok,t22680_ok,t22681_ok,t22682_ok]
  decide +kernel
def t8707 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t8707_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,6,5,3,0] [] [] t8707 = true := by
  decide +kernel
def t8706 : CertTree := (.conflictDup 4 6 7 9)
theorem t8706_ok : checkTreeNode 11 72 7 [1,0,4,0,2,6,0,5,3,0] [] [] t8706 = true := by
  decide +kernel
def t8705 : CertTree := (.conflictDup 3 5 7 9)
theorem t8705_ok : checkTreeNode 11 72 7 [1,0,4,6,2,0,0,5,3,0] [] [] t8705 = true := by
  decide +kernel
def t8704 : CertTree := (.dual 10003 [(213,p 0x15294914a4154c931478c41862082902),(213,p 0x15294914a4154c931468a41852082902),(2765,p 0x15294914a4113463142908)] [])
theorem t8704_ok : checkTreeNode 11 72 7 [1,6,4,0,2,0,0,5,3,0] [] [] t8704 = true := by
  decide +kernel
def t8703 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t8703_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,0,5,3,0] [6] [] t8703 = true := by
  decide +kernel
def t8702 : CertTree := (.branch false t22673 [(1,t22674),(3,t22675),(5,t22676),(7,t22677)])
theorem t8702_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,5,0,3,6] [] [] t8702 = true := by
  dsimp only [t8702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22673_ok,t22674_ok,t22675_ok,t22676_ok,t22677_ok]
  decide +kernel
def t8701 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t8701_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,5,6,3,0] [] [] t8701 = true := by
  decide +kernel
def t8700 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t8700_ok : checkTreeNode 11 72 7 [1,0,4,0,2,6,5,0,3,0] [] [] t8700 = true := by
  decide +kernel
def t8699 : CertTree := (.dual 5000 [(156,p 0x1529492a520e548314398818c3162882),(469,p 0x1529492a520e3c7314398818c3162882),(2344,p 0x5294)] [])
theorem t8699_ok : checkTreeNode 11 72 7 [1,0,4,6,2,0,5,0,3,0] [] [] t8699 = true := by
  decide +kernel
def t8698 : CertTree := (.advance 0 2 t22672)
theorem t8698_ok : checkTreeNode 11 72 7 [1,6,4,0,2,0,5,0,3,0] [] [] t8698 = true := by
  dsimp only [t8698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22672_ok]
  decide +kernel
def t8697 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t8697_ok : checkTreeNode 11 72 7 [1,0,4,0,2,0,5,0,3,0] [6] [] t8697 = true := by
  decide +kernel
def t8696 : CertTree := (.advance 4 6 t22671)
theorem t8696_ok : checkTreeNode 11 72 7 [1,0,4,0,2,5,0,0,3,6] [] [] t8696 = true := by
  dsimp only [t8696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22671_ok]
  decide +kernel
def t8695 : CertTree := (.advance 4 6 t22670)
theorem t8695_ok : checkTreeNode 11 72 7 [1,0,4,0,2,5,0,6,3,0] [] [] t8695 = true := by
  dsimp only [t8695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22670_ok]
  decide +kernel
def t8694 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t8694_ok : checkTreeNode 11 72 7 [1,0,4,0,2,5,6,0,3,0] [] [] t8694 = true := by
  decide +kernel
def t8693 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t8693_ok : checkTreeNode 11 72 7 [1,0,4,6,2,5,0,0,3,0] [] [] t8693 = true := by
  decide +kernel
def t8692 : CertTree := (.conflictDup 0 2 4 6)
theorem t8692_ok : checkTreeNode 11 72 7 [1,6,4,0,2,5,0,0,3,0] [] [] t8692 = true := by
  decide +kernel
def t8691 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t8691_ok : checkTreeNode 11 72 7 [1,0,4,0,2,5,0,0,3,0] [6] [] t8691 = true := by
  decide +kernel
def t8690 : CertTree := (.branch false t22664 [(3,t22665),(5,t22666),(6,t22667),(7,t22668),(9,t22669)])
theorem t8690_ok : checkTreeNode 11 72 7 [1,5,4,0,2,0,0,0,3,0] [] [] t8690 = true := by
  dsimp only [t8690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22664_ok,t22665_ok,t22666_ok,t22667_ok,t22668_ok,t22669_ok]
  decide +kernel
def t2612 : CertTree := (.advance 3 5 t8717)
theorem t2612_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,0,0,3,5] [] [] t2612 = true := by
  dsimp only [t2612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8717_ok]
  decide +kernel
def t2611 : CertTree := (.advance 3 5 t8716)
theorem t2611_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,0,5,3,0] [] [] t2611 = true := by
  dsimp only [t2611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8716_ok]
  decide +kernel
def t2610 : CertTree := (.advance 3 5 t8715)
theorem t2610_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,5,0,3,0] [] [] t2610 = true := by
  dsimp only [t2610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8715_ok]
  decide +kernel
def t2609 : CertTree := (.dual 10004 [(650,p 0x2a529255528e612728939069a3082),(73,p 0x2a529254f1ce60e728739069a3082),(606,p 0x2a52924c739c48a1082),(58,p 0xa94a48942048a1082),(607,p 0x1529490a1082)] [])
theorem t2609_ok : checkTreeNode 11 72 6 [1,0,0,4,2,5,0,0,3,0] [] [] t2609 = true := by
  decide +kernel
def t2608 : CertTree := (.dual 5000 [(156,p 0x2a5292555548314398818c3162882),(469,p 0x2a52925553c7314398818c3162882)] [])
theorem t2608_ok : checkTreeNode 11 72 6 [1,0,5,4,2,0,0,0,3,0] [] [] t2608 = true := by
  decide +kernel
def t2607 : CertTree := (.conflictDup 0 2 3 5)
theorem t2607_ok : checkTreeNode 11 72 6 [1,5,0,4,2,0,0,0,3,0] [] [] t2607 = true := by
  decide +kernel
def t2606 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873106962882),(2,p 0x54a524aaa88e62863105922082),(2,p 0x2a529254f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t2606_ok : checkTreeNode 11 72 6 [1,0,0,4,2,0,0,0,3,0] [5] [] t2606 = true := by
  decide +kernel
def t2605 : CertTree := (.branch false t8709 [(1,t8710),(3,t8711),(5,t8712),(6,t8713),(7,t8714)])
theorem t2605_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,0,0,3,5] [] [] t2605 = true := by
  dsimp only [t2605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8709_ok,t8710_ok,t8711_ok,t8712_ok,t8713_ok,t8714_ok]
  decide +kernel
def t2604 : CertTree := (.branch false t8703 [(1,t8704),(3,t8705),(5,t8706),(6,t8707),(9,t8708)])
theorem t2604_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,0,5,3,0] [] [] t2604 = true := by
  dsimp only [t2604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8703_ok,t8704_ok,t8705_ok,t8706_ok,t8707_ok,t8708_ok]
  decide +kernel
def t2603 : CertTree := (.branch false t8697 [(1,t8698),(3,t8699),(5,t8700),(7,t8701),(9,t8702)])
theorem t2603_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,5,0,3,0] [] [] t2603 = true := by
  dsimp only [t2603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8697_ok,t8698_ok,t8699_ok,t8700_ok,t8701_ok,t8702_ok]
  decide +kernel
def t2602 : CertTree := (.branch false t8691 [(1,t8692),(3,t8693),(6,t8694),(7,t8695),(9,t8696)])
theorem t2602_ok : checkTreeNode 11 72 6 [1,0,4,0,2,5,0,0,3,0] [] [] t2602 = true := by
  dsimp only [t2602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8691_ok,t8692_ok,t8693_ok,t8694_ok,t8695_ok,t8696_ok]
  decide +kernel
def t2601 : CertTree := (.dual 5000 [(156,p 0x2a5292555548314398818c3162882),(469,p 0x2a52925553c7314398818c3162882)] [])
theorem t2601_ok : checkTreeNode 11 72 6 [1,0,4,5,2,0,0,0,3,0] [] [] t2601 = true := by
  decide +kernel
def t2600 : CertTree := (.advance 0 2 t8690)
theorem t2600_ok : checkTreeNode 11 72 6 [1,5,4,0,2,0,0,0,3,0] [] [] t2600 = true := by
  dsimp only [t2600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8690_ok]
  decide +kernel
def t2599 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t2599_ok : checkTreeNode 11 72 6 [1,0,4,0,2,0,0,0,3,0] [5] [] t2599 = true := by
  decide +kernel
def t549 : CertTree := (.branch false t2606 [(1,t2607),(2,t2608),(5,t2609),(6,t2610),(7,t2611),(9,t2612)])
theorem t549_ok : checkTreeNode 11 72 5 [1,0,0,4,2,0,0,0,3,0] [] [] t549 = true := by
  dsimp only [t549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2606_ok,t2607_ok,t2608_ok,t2609_ok,t2610_ok,t2611_ok,t2612_ok]
  decide +kernel
def t548 : CertTree := (.branch false t2599 [(1,t2600),(3,t2601),(5,t2602),(6,t2603),(7,t2604),(9,t2605)])
theorem t548_ok : checkTreeNode 11 72 5 [1,0,4,0,2,0,0,0,3,0] [] [] t548 = true := by
  dsimp only [t548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2599_ok,t2600_ok,t2601_ok,t2602_ok,t2603_ok,t2604_ok,t2605_ok]
  decide +kernel
end Pure11L72
