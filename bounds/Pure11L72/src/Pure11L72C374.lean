import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228454 : CertTree := (.conflictDup 3 5 7 10)
theorem t228454_ok : checkTreeNode 11 72 16 [7,6,4,15,1,8,12,11,3,2] [] [] t228454 = true := by
  decide +kernel
def t228453 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228453_ok : checkTreeNode 11 72 16 [7,6,4,0,1,8,12,11,3,2] [15] [] t228453 = true := by
  decide +kernel
def t225800 : CertTree := (.branch false t228453 [(3,t228454)])
theorem t225800_ok : checkTreeNode 11 72 15 [7,6,4,0,1,8,12,11,3,2] [] [] t225800 = true := by
  dsimp only [t225800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228453_ok,t228454_ok]
  decide +kernel
def t220292 : CertTree := (.advance 7 9 t225800)
theorem t220292_ok : checkTreeNode 11 72 14 [7,6,4,0,1,8,12,11,3,2] [] [] t220292 = true := by
  dsimp only [t220292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225800_ok]
  decide +kernel
def t220291 : CertTree := (.conflictDup 0 3 5 7)
theorem t220291_ok : checkTreeNode 11 72 14 [6,11,4,0,1,8,13,7,3,2] [] [] t220291 = true := by
  decide +kernel
def t220290 : CertTree := (.conflictDup 0 2 2 4)
theorem t220290_ok : checkTreeNode 11 72 14 [6,11,4,13,1,8,0,7,3,2] [] [] t220290 = true := by
  decide +kernel
def t220289 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t220289_ok : checkTreeNode 11 72 14 [6,11,4,0,1,8,0,7,3,2] [13] [] t220289 = true := by
  decide +kernel
def t207590 : CertTree := (.advance 0 2 t220292)
theorem t207590_ok : checkTreeNode 11 72 13 [7,6,4,0,1,8,12,11,3,2] [] [] t207590 = true := by
  dsimp only [t207590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220292_ok]
  decide +kernel
def t207589 : CertTree := (.conflictDup 2 4 7 10)
theorem t207589_ok : checkTreeNode 11 72 13 [7,6,4,12,1,8,0,11,3,2] [] [] t207589 = true := by
  decide +kernel
def t207588 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t207588_ok : checkTreeNode 11 72 13 [7,6,4,0,1,8,0,11,3,2] [12] [] t207588 = true := by
  decide +kernel
def t207587 : CertTree := (.conflictDup 0 3 7 10)
theorem t207587_ok : checkTreeNode 11 72 13 [7,6,4,0,1,8,11,12,3,2] [] [] t207587 = true := by
  decide +kernel
def t207586 : CertTree := (.conflictDup 0 2 3 5)
theorem t207586_ok : checkTreeNode 11 72 13 [7,6,4,12,1,8,11,0,3,2] [] [] t207586 = true := by
  decide +kernel
def t207585 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t207585_ok : checkTreeNode 11 72 13 [7,6,4,0,1,8,11,0,3,2] [12] [] t207585 = true := by
  decide +kernel
def t207584 : CertTree := (.branch false t220289 [(3,t220290),(6,t220291)])
theorem t207584_ok : checkTreeNode 11 72 13 [6,11,4,0,1,8,0,7,3,2] [] [] t207584 = true := by
  dsimp only [t207584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220289_ok,t220290_ok,t220291_ok]
  decide +kernel
def t207583 : CertTree := (.conflictDup 2 4 7 10)
theorem t207583_ok : checkTreeNode 11 72 13 [6,9,4,12,1,7,10,11,3,2] [] [] t207583 = true := by
  decide +kernel
def t207582 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t207582_ok : checkTreeNode 11 72 13 [6,9,4,0,1,7,10,11,3,2] [12] [] t207582 = true := by
  decide +kernel
def t207581 : CertTree := (.conflictDup 0 3 7 10)
theorem t207581_ok : checkTreeNode 11 72 13 [6,7,4,0,1,8,10,12,3,2] [] [] t207581 = true := by
  decide +kernel
def t207580 : CertTree := (.conflictDup 0 2 3 5)
theorem t207580_ok : checkTreeNode 11 72 13 [6,7,4,12,1,8,10,0,3,2] [] [] t207580 = true := by
  decide +kernel
def t207579 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t207579_ok : checkTreeNode 11 72 13 [6,7,4,0,1,8,10,0,3,2] [12] [] t207579 = true := by
  decide +kernel
def t183207 : CertTree := (.branch false t207588 [(3,t207589),(6,t207590)])
theorem t183207_ok : checkTreeNode 11 72 12 [7,6,4,0,1,8,0,11,3,2] [] [] t183207 = true := by
  dsimp only [t183207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207588_ok,t207589_ok,t207590_ok]
  decide +kernel
def t183206 : CertTree := (.branch false t207585 [(3,t207586),(7,t207587)])
theorem t183206_ok : checkTreeNode 11 72 12 [7,6,4,0,1,8,11,0,3,2] [] [] t183206 = true := by
  dsimp only [t183206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207585_ok,t207586_ok,t207587_ok]
  decide +kernel
def t183205 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t183205_ok : checkTreeNode 11 72 12 [7,6,4,11,1,8,0,0,3,2] [] [] t183205 = true := by
  decide +kernel
def t183204 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t183204_ok : checkTreeNode 11 72 12 [7,6,4,0,1,8,0,0,3,2] [11] [] t183204 = true := by
  decide +kernel
def t183203 : CertTree := (.dual 10002 [(1667,p 0xd18830e1882),(3333,p 0x1084)] [])
theorem t183203_ok : checkTreeNode 11 72 12 [6,0,4,0,1,8,11,7,3,2] [] [] t183203 = true := by
  decide +kernel
def t183202 : CertTree := (.conflictDup 3 5 7 10)
theorem t183202_ok : checkTreeNode 11 72 12 [6,0,4,11,1,8,0,7,3,2] [] [] t183202 = true := by
  decide +kernel
def t183201 : CertTree := (.advance 7 10 t207584)
theorem t183201_ok : checkTreeNode 11 72 12 [6,11,4,0,1,8,0,7,3,2] [] [] t183201 = true := by
  dsimp only [t183201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207584_ok]
  decide +kernel
def t183200 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t183200_ok : checkTreeNode 11 72 12 [6,0,4,0,1,8,0,7,3,2] [11] [] t183200 = true := by
  decide +kernel
def t183199 : CertTree := (.conflictDup 5 7 7 10)
theorem t183199_ok : checkTreeNode 11 72 12 [6,8,4,0,1,9,7,11,3,2] [] [] t183199 = true := by
  decide +kernel
def t183198 : CertTree := (.conflictDup 2 5 5 7)
theorem t183198_ok : checkTreeNode 11 72 12 [6,8,4,11,1,9,7,0,3,2] [] [] t183198 = true := by
  decide +kernel
def t183197 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t183197_ok : checkTreeNode 11 72 12 [6,8,4,0,1,9,7,0,3,2] [11] [] t183197 = true := by
  decide +kernel
def t183196 : CertTree := (.branch false t207582 [(3,t207583)])
theorem t183196_ok : checkTreeNode 11 72 12 [6,9,4,0,1,7,10,11,3,2] [] [] t183196 = true := by
  dsimp only [t183196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207582_ok,t207583_ok]
  decide +kernel
def t183195 : CertTree := (.conflictDup 0 3 3 6)
theorem t183195_ok : checkTreeNode 11 72 12 [6,9,4,11,1,7,10,0,3,2] [] [] t183195 = true := by
  decide +kernel
def t183194 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t183194_ok : checkTreeNode 11 72 12 [6,9,4,0,1,7,10,0,3,2] [11] [] t183194 = true := by
  decide +kernel
def t183193 : CertTree := (.branch false t207579 [(3,t207580),(7,t207581)])
theorem t183193_ok : checkTreeNode 11 72 12 [6,7,4,0,1,8,10,0,3,2] [] [] t183193 = true := by
  dsimp only [t183193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207579_ok,t207580_ok,t207581_ok]
  decide +kernel
def t150296 : CertTree := (.branch false t183204 [(3,t183205),(6,t183206),(7,t183207)])
theorem t150296_ok : checkTreeNode 11 72 11 [7,6,4,0,1,8,0,0,3,2] [] [] t150296 = true := by
  dsimp only [t150296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183204_ok,t183205_ok,t183206_ok,t183207_ok]
  decide +kernel
def t150295 : CertTree := (.branch false t183200 [(1,t183201),(3,t183202),(6,t183203)])
theorem t150295_ok : checkTreeNode 11 72 11 [6,0,4,0,1,8,0,7,3,2] [] [] t150295 = true := by
  dsimp only [t150295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183200_ok,t183201_ok,t183202_ok,t183203_ok]
  decide +kernel
def t150294 : CertTree := (.conflictDup 5 7 7 10)
theorem t150294_ok : checkTreeNode 11 72 11 [6,0,4,0,1,8,7,10,3,2] [] [] t150294 = true := by
  decide +kernel
def t150293 : CertTree := (.conflictDup 2 5 5 7)
theorem t150293_ok : checkTreeNode 11 72 11 [6,0,4,10,1,8,7,0,3,2] [] [] t150293 = true := by
  decide +kernel
def t150292 : CertTree := (.conflictDup 0 2 4 7)
theorem t150292_ok : checkTreeNode 11 72 11 [6,10,4,0,1,8,7,0,3,2] [] [] t150292 = true := by
  decide +kernel
def t150291 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t150291_ok : checkTreeNode 11 72 11 [6,0,4,0,1,8,7,0,3,2] [10] [] t150291 = true := by
  decide +kernel
def t150290 : CertTree := (.branch false t183197 [(3,t183198),(7,t183199)])
theorem t150290_ok : checkTreeNode 11 72 11 [6,8,4,0,1,9,7,0,3,2] [] [] t150290 = true := by
  dsimp only [t150290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183197_ok,t183198_ok,t183199_ok]
  decide +kernel
def t150289 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t150289_ok : checkTreeNode 11 72 11 [6,0,4,0,1,7,10,9,3,2] [] [] t150289 = true := by
  decide +kernel
def t150288 : CertTree := (.conflictDup 2 4 7 10)
theorem t150288_ok : checkTreeNode 11 72 11 [6,0,4,10,1,7,0,9,3,2] [] [] t150288 = true := by
  decide +kernel
def t150287 : CertTree := (.conflictDup 1 3 7 10)
theorem t150287_ok : checkTreeNode 11 72 11 [6,10,4,0,1,7,0,9,3,2] [] [] t150287 = true := by
  decide +kernel
def t150286 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t150286_ok : checkTreeNode 11 72 11 [6,0,4,0,1,7,0,9,3,2] [10] [] t150286 = true := by
  decide +kernel
def t150285 : CertTree := (.dual 6 [(1,p 0xd18830e1882)] [])
theorem t150285_ok : checkTreeNode 11 72 11 [6,0,4,0,1,7,9,10,3,2] [] [] t150285 = true := by
  decide +kernel
def t150284 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t150284_ok : checkTreeNode 11 72 11 [6,0,4,10,1,7,9,0,3,2] [] [] t150284 = true := by
  decide +kernel
def t150283 : CertTree := (.conflictDup 0 2 5 7)
theorem t150283_ok : checkTreeNode 11 72 11 [6,10,4,0,1,7,9,0,3,2] [] [] t150283 = true := by
  decide +kernel
def t150282 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t150282_ok : checkTreeNode 11 72 11 [6,0,4,0,1,7,9,0,3,2] [10] [] t150282 = true := by
  decide +kernel
def t150281 : CertTree := (.conflictDup 0 2 7 10)
theorem t150281_ok : checkTreeNode 11 72 11 [6,9,4,0,1,7,0,10,3,2] [] [] t150281 = true := by
  decide +kernel
def t150280 : CertTree := (.branch false t183194 [(3,t183195),(7,t183196)])
theorem t150280_ok : checkTreeNode 11 72 11 [6,9,4,0,1,7,10,0,3,2] [] [] t150280 = true := by
  dsimp only [t150280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183194_ok,t183195_ok,t183196_ok]
  decide +kernel
def t150279 : CertTree := (.conflictDup 0 2 2 5)
theorem t150279_ok : checkTreeNode 11 72 11 [6,9,4,10,1,7,0,0,3,2] [] [] t150279 = true := by
  decide +kernel
def t150278 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t150278_ok : checkTreeNode 11 72 11 [6,9,4,0,1,7,0,0,3,2] [10] [] t150278 = true := by
  decide +kernel
def t150277 : CertTree := (.conflictDup 0 2 7 9)
theorem t150277_ok : checkTreeNode 11 72 11 [6,7,4,0,1,8,0,10,3,2] [] [] t150277 = true := by
  decide +kernel
def t150276 : CertTree := (.advance 1 3 t183193)
theorem t150276_ok : checkTreeNode 11 72 11 [6,7,4,0,1,8,10,0,3,2] [] [] t150276 = true := by
  dsimp only [t150276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183193_ok]
  decide +kernel
def t150275 : CertTree := (.conflictDup 1 3 3 5)
theorem t150275_ok : checkTreeNode 11 72 11 [6,7,4,10,1,8,0,0,3,2] [] [] t150275 = true := by
  decide +kernel
def t150274 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t150274_ok : checkTreeNode 11 72 11 [6,7,4,0,1,8,0,0,3,2] [10] [] t150274 = true := by
  decide +kernel
def t111114 : CertTree := (.conflictDup 0 2 6 8)
theorem t111114_ok : checkTreeNode 11 72 10 [8,7,4,0,1,0,6,9,3,2] [] [] t111114 = true := by
  decide +kernel
def t111113 : CertTree := (.conflictDup 0 2 5 7)
theorem t111113_ok : checkTreeNode 11 72 10 [8,7,4,0,1,9,6,0,3,2] [] [] t111113 = true := by
  decide +kernel
def t111112 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t111112_ok : checkTreeNode 11 72 10 [8,7,4,9,1,0,6,0,3,2] [] [] t111112 = true := by
  decide +kernel
def t111111 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111111_ok : checkTreeNode 11 72 10 [8,7,4,0,1,0,6,0,3,2] [9] [] t111111 = true := by
  decide +kernel
def t111110 : CertTree := (.conflictDup 1 3 7 9)
theorem t111110_ok : checkTreeNode 11 72 10 [7,8,4,0,1,0,6,9,3,2] [] [] t111110 = true := by
  decide +kernel
def t111109 : CertTree := (.conflictDup 0 2 5 7)
theorem t111109_ok : checkTreeNode 11 72 10 [7,8,4,0,1,9,6,0,3,2] [] [] t111109 = true := by
  decide +kernel
def t111108 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t111108_ok : checkTreeNode 11 72 10 [7,8,4,9,1,0,6,0,3,2] [] [] t111108 = true := by
  decide +kernel
def t111107 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111107_ok : checkTreeNode 11 72 10 [7,8,4,0,1,0,6,0,3,2] [9] [] t111107 = true := by
  decide +kernel
def t111106 : CertTree := (.conflictDup 0 2 7 10)
theorem t111106_ok : checkTreeNode 11 72 10 [8,6,4,0,1,0,7,9,3,2] [] [] t111106 = true := by
  decide +kernel
def t111105 : CertTree := (.conflictDup 1 3 4 6)
theorem t111105_ok : checkTreeNode 11 72 10 [8,6,4,0,1,9,7,0,3,2] [] [] t111105 = true := by
  decide +kernel
def t111104 : CertTree := (.conflictDup 1 3 3 5)
theorem t111104_ok : checkTreeNode 11 72 10 [8,6,4,9,1,0,7,0,3,2] [] [] t111104 = true := by
  decide +kernel
def t111103 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111103_ok : checkTreeNode 11 72 10 [8,6,4,0,1,0,7,0,3,2] [9] [] t111103 = true := by
  decide +kernel
def t111102 : CertTree := (.conflictDup 0 3 6 8)
theorem t111102_ok : checkTreeNode 11 72 10 [7,6,4,0,1,0,8,9,3,2] [] [] t111102 = true := by
  decide +kernel
def t111101 : CertTree := (.conflictDup 0 3 5 7)
theorem t111101_ok : checkTreeNode 11 72 10 [7,6,4,0,1,9,8,0,3,2] [] [] t111101 = true := by
  decide +kernel
def t111100 : CertTree := (.conflictDup 1 3 3 5)
theorem t111100_ok : checkTreeNode 11 72 10 [7,6,4,9,1,0,8,0,3,2] [] [] t111100 = true := by
  decide +kernel
def t111099 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111099_ok : checkTreeNode 11 72 10 [7,6,4,0,1,0,8,0,3,2] [9] [] t111099 = true := by
  decide +kernel
def t111098 : CertTree := (.advance 1 3 t150296)
theorem t111098_ok : checkTreeNode 11 72 10 [7,6,4,0,1,8,0,0,3,2] [] [] t111098 = true := by
  dsimp only [t111098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150296_ok]
  decide +kernel
def t111097 : CertTree := (.advance 7 9 t150295)
theorem t111097_ok : checkTreeNode 11 72 10 [6,0,4,0,1,8,0,7,3,2] [] [] t111097 = true := by
  dsimp only [t111097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150295_ok]
  decide +kernel
def t111096 : CertTree := (.branch false t150291 [(1,t150292),(3,t150293),(7,t150294)])
theorem t111096_ok : checkTreeNode 11 72 10 [6,0,4,0,1,8,7,0,3,2] [] [] t111096 = true := by
  dsimp only [t111096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150291_ok,t150292_ok,t150293_ok,t150294_ok]
  decide +kernel
def t111095 : CertTree := (.conflictDup 0 2 7 10)
theorem t111095_ok : checkTreeNode 11 72 10 [6,8,4,0,1,0,7,9,3,2] [] [] t111095 = true := by
  decide +kernel
def t111094 : CertTree := (.advance 4 6 t150290)
theorem t111094_ok : checkTreeNode 11 72 10 [6,8,4,0,1,9,7,0,3,2] [] [] t111094 = true := by
  dsimp only [t111094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150290_ok]
  decide +kernel
def t111093 : CertTree := (.conflictDup 0 2 2 5)
theorem t111093_ok : checkTreeNode 11 72 10 [6,8,4,9,1,0,7,0,3,2] [] [] t111093 = true := by
  decide +kernel
def t111092 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111092_ok : checkTreeNode 11 72 10 [6,8,4,0,1,0,7,0,3,2] [9] [] t111092 = true := by
  decide +kernel
def t111091 : CertTree := (.branch false t150286 [(1,t150287),(3,t150288),(6,t150289)])
theorem t111091_ok : checkTreeNode 11 72 10 [6,0,4,0,1,7,0,9,3,2] [] [] t111091 = true := by
  dsimp only [t111091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150286_ok,t150287_ok,t150288_ok,t150289_ok]
  decide +kernel
def t111090 : CertTree := (.branch false t150282 [(1,t150283),(3,t150284),(7,t150285)])
theorem t111090_ok : checkTreeNode 11 72 10 [6,0,4,0,1,7,9,0,3,2] [] [] t111090 = true := by
  dsimp only [t111090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150282_ok,t150283_ok,t150284_ok,t150285_ok]
  decide +kernel
def t111089 : CertTree := (.dual 3 [(1,p 0xa9e39cc1ce50e1082)] [])
theorem t111089_ok : checkTreeNode 11 72 10 [6,0,4,9,1,7,0,0,3,2] [] [] t111089 = true := by
  decide +kernel
def t111088 : CertTree := (.branch false t150278 [(3,t150279),(6,t150280),(7,t150281)])
theorem t111088_ok : checkTreeNode 11 72 10 [6,9,4,0,1,7,0,0,3,2] [] [] t111088 = true := by
  dsimp only [t111088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150278_ok,t150279_ok,t150280_ok,t150281_ok]
  decide +kernel
def t111087 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t111087_ok : checkTreeNode 11 72 10 [6,0,4,0,1,7,0,0,3,2] [9] [] t111087 = true := by
  decide +kernel
def t111086 : CertTree := (.conflictDup 0 3 6 8)
theorem t111086_ok : checkTreeNode 11 72 10 [6,7,4,0,1,0,8,9,3,2] [] [] t111086 = true := by
  decide +kernel
def t111085 : CertTree := (.conflictDup 0 3 5 7)
theorem t111085_ok : checkTreeNode 11 72 10 [6,7,4,0,1,9,8,0,3,2] [] [] t111085 = true := by
  decide +kernel
def t111084 : CertTree := (.conflictDup 0 2 2 4)
theorem t111084_ok : checkTreeNode 11 72 10 [6,7,4,9,1,0,8,0,3,2] [] [] t111084 = true := by
  decide +kernel
def t111083 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t111083_ok : checkTreeNode 11 72 10 [6,7,4,0,1,0,8,0,3,2] [9] [] t111083 = true := by
  decide +kernel
def t111082 : CertTree := (.branch false t150274 [(3,t150275),(6,t150276),(7,t150277)])
theorem t111082_ok : checkTreeNode 11 72 10 [6,7,4,0,1,8,0,0,3,2] [] [] t111082 = true := by
  dsimp only [t111082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150274_ok,t150275_ok,t150276_ok,t150277_ok]
  decide +kernel
def t71373 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t71373_ok : checkTreeNode 11 72 9 [7,0,4,0,1,0,8,6,3,2] [] [] t71373 = true := by
  decide +kernel
def t71372 : CertTree := (.conflictDup 4 6 7 9)
theorem t71372_ok : checkTreeNode 11 72 9 [7,0,4,0,1,8,0,6,3,2] [] [] t71372 = true := by
  decide +kernel
def t71371 : CertTree := (.conflictDup 3 5 7 9)
theorem t71371_ok : checkTreeNode 11 72 9 [7,0,4,8,1,0,0,6,3,2] [] [] t71371 = true := by
  decide +kernel
def t71370 : CertTree := (.dual 4 [(1,p 0x4cd18c5162906),(1,p 0x79a318a)] [])
theorem t71370_ok : checkTreeNode 11 72 9 [7,8,4,0,1,0,0,6,3,2] [] [] t71370 = true := by
  decide +kernel
def t71369 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t71369_ok : checkTreeNode 11 72 9 [7,0,4,0,1,0,0,6,3,2] [8] [] t71369 = true := by
  decide +kernel
def t71368 : CertTree := (.conflictDup 1 3 7 9)
theorem t71368_ok : checkTreeNode 11 72 9 [0,7,4,0,1,0,6,8,3,2] [] [] t71368 = true := by
  decide +kernel
def t71367 : CertTree := (.dual 10003 [(667,p 0x2a520e290614828f1c830c410b),(666,p 0x29080a4205),(667,p 0x3)] [])
theorem t71367_ok : checkTreeNode 11 72 9 [0,7,4,0,1,8,6,0,3,2] [] [] t71367 = true := by
  decide +kernel
def t71366 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t71366_ok : checkTreeNode 11 72 9 [0,7,4,8,1,0,6,0,3,2] [] [] t71366 = true := by
  decide +kernel
def t71365 : CertTree := (.branch false t111111 [(3,t111112),(5,t111113),(7,t111114)])
theorem t71365_ok : checkTreeNode 11 72 9 [8,7,4,0,1,0,6,0,3,2] [] [] t71365 = true := by
  dsimp only [t71365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111111_ok,t111112_ok,t111113_ok,t111114_ok]
  decide +kernel
def t71364 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t71364_ok : checkTreeNode 11 72 9 [0,7,4,0,1,0,6,0,3,2] [8] [] t71364 = true := by
  decide +kernel
def t71363 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t71363_ok : checkTreeNode 11 72 9 [7,0,4,0,1,0,6,8,3,2] [] [] t71363 = true := by
  decide +kernel
def t71362 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t71362_ok : checkTreeNode 11 72 9 [7,0,4,0,1,8,6,0,3,2] [] [] t71362 = true := by
  decide +kernel
def t71361 : CertTree := (.dual 6 [(1,p 0x2a520e3c7314318818c3161882)] [])
theorem t71361_ok : checkTreeNode 11 72 9 [7,0,4,8,1,0,6,0,3,2] [] [] t71361 = true := by
  decide +kernel
def t71360 : CertTree := (.branch false t111107 [(3,t111108),(5,t111109),(7,t111110)])
theorem t71360_ok : checkTreeNode 11 72 9 [7,8,4,0,1,0,6,0,3,2] [] [] t71360 = true := by
  dsimp only [t71360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111107_ok,t111108_ok,t111109_ok,t111110_ok]
  decide +kernel
def t71359 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t71359_ok : checkTreeNode 11 72 9 [7,0,4,0,1,0,6,0,3,2] [8] [] t71359 = true := by
  decide +kernel
def t71358 : CertTree := (.dual 16 [(2,p 0x88e628b14830a4107),(1,p 0x78e62891083084107),(1,p 0x1cc6084207),(4,p 0x3)] [])
theorem t71358_ok : checkTreeNode 11 72 9 [0,6,4,0,1,0,7,8,3,2] [] [] t71358 = true := by
  decide +kernel
def t71357 : CertTree := (.dual 10003 [(667,p 0x2a520e290614828f1c830c410b),(666,p 0x29080a4205),(667,p 0x3)] [])
theorem t71357_ok : checkTreeNode 11 72 9 [0,6,4,0,1,8,7,0,3,2] [] [] t71357 = true := by
  decide +kernel
def t71356 : CertTree := (.dual 30 [(1,p 0x1529072a418a1cc40c618b),(2,p 0xa9483911cc50c6209),(2,p 0xa42078c6287),(1,p 0xc6305),(9,p 0x3)] [])
theorem t71356_ok : checkTreeNode 11 72 9 [0,6,4,8,1,0,7,0,3,2] [] [] t71356 = true := by
  decide +kernel
def t71355 : CertTree := (.branch false t111103 [(3,t111104),(5,t111105),(7,t111106)])
theorem t71355_ok : checkTreeNode 11 72 9 [8,6,4,0,1,0,7,0,3,2] [] [] t71355 = true := by
  dsimp only [t71355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111103_ok,t111104_ok,t111105_ok,t111106_ok]
  decide +kernel
def t71354 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f18830a410b),(2,p 0x54a41c88e628d1483084109),(2,p 0x14840f18c50a4207),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t71354_ok : checkTreeNode 11 72 9 [0,6,4,0,1,0,7,0,3,2] [8] [] t71354 = true := by
  decide +kernel
def t71353 : CertTree := (.conflictDup 0 2 7 10)
theorem t71353_ok : checkTreeNode 11 72 9 [7,6,4,0,1,0,0,8,3,2] [] [] t71353 = true := by
  decide +kernel
def t71352 : CertTree := (.branch false t111099 [(3,t111100),(5,t111101),(7,t111102)])
theorem t71352_ok : checkTreeNode 11 72 9 [7,6,4,0,1,0,8,0,3,2] [] [] t71352 = true := by
  dsimp only [t71352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111099_ok,t111100_ok,t111101_ok,t111102_ok]
  decide +kernel
def t71351 : CertTree := (.advance 4 6 t111098)
theorem t71351_ok : checkTreeNode 11 72 9 [7,6,4,0,1,8,0,0,3,2] [] [] t71351 = true := by
  dsimp only [t71351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111098_ok]
  decide +kernel
def t71350 : CertTree := (.conflictDup 0 2 2 5)
theorem t71350_ok : checkTreeNode 11 72 9 [7,6,4,8,1,0,0,0,3,2] [] [] t71350 = true := by
  decide +kernel
def t71349 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t71349_ok : checkTreeNode 11 72 9 [7,6,4,0,1,0,0,0,3,2] [8] [] t71349 = true := by
  decide +kernel
def t71348 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t71348_ok : checkTreeNode 11 72 9 [6,0,4,0,1,0,8,7,3,2] [] [] t71348 = true := by
  decide +kernel
def t71347 : CertTree := (.advance 4 6 t111097)
theorem t71347_ok : checkTreeNode 11 72 9 [6,0,4,0,1,8,0,7,3,2] [] [] t71347 = true := by
  dsimp only [t71347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111097_ok]
  decide +kernel
def t71346 : CertTree := (.conflictDup 2 4 7 10)
theorem t71346_ok : checkTreeNode 11 72 9 [6,0,4,8,1,0,0,7,3,2] [] [] t71346 = true := by
  decide +kernel
def t71345 : CertTree := (.conflictDup 1 3 7 10)
theorem t71345_ok : checkTreeNode 11 72 9 [6,8,4,0,1,0,0,7,3,2] [] [] t71345 = true := by
  decide +kernel
def t71344 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t71344_ok : checkTreeNode 11 72 9 [6,0,4,0,1,0,0,7,3,2] [8] [] t71344 = true := by
  decide +kernel
def t71343 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t71343_ok : checkTreeNode 11 72 9 [6,0,4,0,1,0,7,8,3,2] [] [] t71343 = true := by
  decide +kernel
def t71342 : CertTree := (.advance 4 6 t111096)
theorem t71342_ok : checkTreeNode 11 72 9 [6,0,4,0,1,8,7,0,3,2] [] [] t71342 = true := by
  dsimp only [t71342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111096_ok]
  decide +kernel
def t71341 : CertTree := (.dual 6 [(1,p 0x2a520e3c7314318818c3161882)] [])
theorem t71341_ok : checkTreeNode 11 72 9 [6,0,4,8,1,0,7,0,3,2] [] [] t71341 = true := by
  decide +kernel
def t71340 : CertTree := (.branch false t111092 [(3,t111093),(5,t111094),(7,t111095)])
theorem t71340_ok : checkTreeNode 11 72 9 [6,8,4,0,1,0,7,0,3,2] [] [] t71340 = true := by
  dsimp only [t71340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111092_ok,t111093_ok,t111094_ok,t111095_ok]
  decide +kernel
def t71339 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t71339_ok : checkTreeNode 11 72 9 [6,0,4,0,1,0,7,0,3,2] [8] [] t71339 = true := by
  decide +kernel
def t71338 : CertTree := (.branch false t111087 [(1,t111088),(3,t111089),(6,t111090),(7,t111091)])
theorem t71338_ok : checkTreeNode 11 72 9 [6,0,4,0,1,7,0,0,3,2] [] [] t71338 = true := by
  dsimp only [t71338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111087_ok,t111088_ok,t111089_ok,t111090_ok,t111091_ok]
  decide +kernel
def t71337 : CertTree := (.conflictDup 0 2 7 10)
theorem t71337_ok : checkTreeNode 11 72 9 [6,7,4,0,1,0,0,8,3,2] [] [] t71337 = true := by
  decide +kernel
def t71336 : CertTree := (.branch false t111083 [(3,t111084),(5,t111085),(7,t111086)])
theorem t71336_ok : checkTreeNode 11 72 9 [6,7,4,0,1,0,8,0,3,2] [] [] t71336 = true := by
  dsimp only [t71336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111083_ok,t111084_ok,t111085_ok,t111086_ok]
  decide +kernel
def t71335 : CertTree := (.advance 4 6 t111082)
theorem t71335_ok : checkTreeNode 11 72 9 [6,7,4,0,1,8,0,0,3,2] [] [] t71335 = true := by
  dsimp only [t71335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111082_ok]
  decide +kernel
def t71334 : CertTree := (.conflictDup 0 2 2 5)
theorem t71334_ok : checkTreeNode 11 72 9 [6,7,4,8,1,0,0,0,3,2] [] [] t71334 = true := by
  decide +kernel
def t71333 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t71333_ok : checkTreeNode 11 72 9 [6,7,4,0,1,0,0,0,3,2] [8] [] t71333 = true := by
  decide +kernel
def t39335 : CertTree := (.dual 4 [(1,p 0xf1cc51629061c7)] [])
theorem t39335_ok : checkTreeNode 11 72 8 [0,0,4,0,1,0,7,6,3,2] [] [] t39335 = true := by
  decide +kernel
def t39334 : CertTree := (.dual 10000 [(714,p 0x2a51cc28e51e390634d),(715,p 0x1c7),(3571,p 0x3)] [])
theorem t39334_ok : checkTreeNode 11 72 8 [0,0,4,0,1,7,0,6,3,2] [] [] t39334 = true := by
  decide +kernel
def t39333 : CertTree := (.conflictDup 2 4 7 10)
theorem t39333_ok : checkTreeNode 11 72 8 [0,0,4,7,1,0,0,6,3,2] [] [] t39333 = true := by
  decide +kernel
def t39332 : CertTree := (.conflictDup 1 3 7 10)
theorem t39332_ok : checkTreeNode 11 72 8 [0,7,4,0,1,0,0,6,3,2] [] [] t39332 = true := by
  decide +kernel
def t39331 : CertTree := (.branch false t71369 [(1,t71370),(3,t71371),(5,t71372),(6,t71373)])
theorem t39331_ok : checkTreeNode 11 72 8 [7,0,4,0,1,0,0,6,3,2] [] [] t39331 = true := by
  dsimp only [t39331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71369_ok,t71370_ok,t71371_ok,t71372_ok,t71373_ok]
  decide +kernel
def t39330 : CertTree := (.dual 30 [(1,p 0x55520c51e31062cb),(2,p 0x5511cc51a2906249),(2,p 0xf3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t39330_ok : checkTreeNode 11 72 8 [0,0,4,0,1,0,0,6,3,2] [7] [] t39330 = true := by
  decide +kernel
def t39329 : CertTree := (.dual 4 [(1,p 0xf1cc51629061c7)] [])
theorem t39329_ok : checkTreeNode 11 72 8 [0,0,4,0,1,0,6,7,3,2] [] [] t39329 = true := by
  decide +kernel
def t39328 : CertTree := (.dual 10000 [(714,p 0x54a41c520c29051e390634d),(715,p 0x4a101c7),(3571,p 0x3)] [])
theorem t39328_ok : checkTreeNode 11 72 8 [0,0,4,0,1,7,6,0,3,2] [] [] t39328 = true := by
  decide +kernel
def t39327 : CertTree := (.dual 9999 [(667,p 0x2a520e4c731439882c9),(666,p 0x2a520e4473143988249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t39327_ok : checkTreeNode 11 72 8 [0,0,4,7,1,0,6,0,3,2] [] [] t39327 = true := by
  decide +kernel
def t39326 : CertTree := (.branch false t71364 [(0,t71365),(3,t71366),(5,t71367),(7,t71368)])
theorem t39326_ok : checkTreeNode 11 72 8 [0,7,4,0,1,0,6,0,3,2] [] [] t39326 = true := by
  dsimp only [t39326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71364_ok,t71365_ok,t71366_ok,t71367_ok,t71368_ok]
  decide +kernel
def t39325 : CertTree := (.branch false t71359 [(1,t71360),(3,t71361),(5,t71362),(7,t71363)])
theorem t39325_ok : checkTreeNode 11 72 8 [7,0,4,0,1,0,6,0,3,2] [] [] t39325 = true := by
  dsimp only [t39325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71359_ok,t71360_ok,t71361_ok,t71362_ok,t71363_ok]
  decide +kernel
def t39324 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t39324_ok : checkTreeNode 11 72 8 [0,0,4,0,1,0,6,0,3,2] [7] [] t39324 = true := by
  decide +kernel
def t39323 : CertTree := (.conflictDup 1 3 7 9)
theorem t39323_ok : checkTreeNode 11 72 8 [0,6,4,0,1,0,0,7,3,2] [] [] t39323 = true := by
  decide +kernel
def t39322 : CertTree := (.branch false t71354 [(0,t71355),(3,t71356),(5,t71357),(7,t71358)])
theorem t39322_ok : checkTreeNode 11 72 8 [0,6,4,0,1,0,7,0,3,2] [] [] t39322 = true := by
  dsimp only [t39322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71354_ok,t71355_ok,t71356_ok,t71357_ok,t71358_ok]
  decide +kernel
def t39321 : CertTree := (.dual 10003 [(698,p 0x55528e614728f18830c410b),(116,p 0x5531ce60e728d18830a4107),(349,p 0x151ce70a4205),(5465,p 0x3)] [])
theorem t39321_ok : checkTreeNode 11 72 8 [0,6,4,0,1,7,0,0,3,2] [] [] t39321 = true := by
  decide +kernel
def t39320 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t39320_ok : checkTreeNode 11 72 8 [0,6,4,7,1,0,0,0,3,2] [] [] t39320 = true := by
  decide +kernel
def t39319 : CertTree := (.branch false t71349 [(3,t71350),(5,t71351),(6,t71352),(7,t71353)])
theorem t39319_ok : checkTreeNode 11 72 8 [7,6,4,0,1,0,0,0,3,2] [] [] t39319 = true := by
  dsimp only [t39319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71349_ok,t71350_ok,t71351_ok,t71352_ok,t71353_ok]
  decide +kernel
def t39318 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t39318_ok : checkTreeNode 11 72 8 [0,6,4,0,1,0,0,0,3,2] [7] [] t39318 = true := by
  decide +kernel
def t39317 : CertTree := (.branch false t71344 [(1,t71345),(3,t71346),(5,t71347),(6,t71348)])
theorem t39317_ok : checkTreeNode 11 72 8 [6,0,4,0,1,0,0,7,3,2] [] [] t39317 = true := by
  dsimp only [t39317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71344_ok,t71345_ok,t71346_ok,t71347_ok,t71348_ok]
  decide +kernel
def t39316 : CertTree := (.branch false t71339 [(1,t71340),(3,t71341),(5,t71342),(7,t71343)])
theorem t39316_ok : checkTreeNode 11 72 8 [6,0,4,0,1,0,7,0,3,2] [] [] t39316 = true := by
  dsimp only [t39316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71339_ok,t71340_ok,t71341_ok,t71342_ok,t71343_ok]
  decide +kernel
def t39315 : CertTree := (.advance 4 6 t71338)
theorem t39315_ok : checkTreeNode 11 72 8 [6,0,4,0,1,7,0,0,3,2] [] [] t39315 = true := by
  dsimp only [t39315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71338_ok]
  decide +kernel
def t39314 : CertTree := (.dual 9999 [(1176,p 0x5553c7314398818c3162882),(589,p 0xa9e68c62863101084),(1176,p 0x2239ce)] [])
theorem t39314_ok : checkTreeNode 11 72 8 [6,0,4,7,1,0,0,0,3,2] [] [] t39314 = true := by
  decide +kernel
def t39313 : CertTree := (.branch false t71333 [(3,t71334),(5,t71335),(6,t71336),(7,t71337)])
theorem t39313_ok : checkTreeNode 11 72 8 [6,7,4,0,1,0,0,0,3,2] [] [] t39313 = true := by
  dsimp only [t39313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71333_ok,t71334_ok,t71335_ok,t71336_ok,t71337_ok]
  decide +kernel
def t39312 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t39312_ok : checkTreeNode 11 72 8 [6,0,4,0,1,0,0,0,3,2] [7] [] t39312 = true := by
  decide +kernel
def t18982 : CertTree := (.branch false t39330 [(0,t39331),(1,t39332),(3,t39333),(5,t39334),(6,t39335)])
theorem t18982_ok : checkTreeNode 11 72 7 [0,0,4,0,1,0,0,6,3,2] [] [] t18982 = true := by
  dsimp only [t18982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39330_ok,t39331_ok,t39332_ok,t39333_ok,t39334_ok,t39335_ok]
  decide +kernel
def t18981 : CertTree := (.branch false t39324 [(0,t39325),(1,t39326),(3,t39327),(5,t39328),(7,t39329)])
theorem t18981_ok : checkTreeNode 11 72 7 [0,0,4,0,1,0,6,0,3,2] [] [] t18981 = true := by
  dsimp only [t18981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39324_ok,t39325_ok,t39326_ok,t39327_ok,t39328_ok,t39329_ok]
  decide +kernel
def t18980 : CertTree := (.dual 9999 [(714,p 0xaaa51cc28e51e390634d),(1429,p 0x4210143),(4286,p 0x3)] [])
theorem t18980_ok : checkTreeNode 11 72 7 [0,0,4,0,1,6,0,0,3,2] [] [] t18980 = true := by
  decide +kernel
def t18979 : CertTree := (.dual 50 [(2,p 0xaaaa926289310318634b),(1,p 0xaaa88e628731031862cb),(2,p 0x5553c731439882cb),(5,p 0x4210143),(3,p 0x143),(17,p 0x3)] [])
theorem t18979_ok : checkTreeNode 11 72 7 [0,0,4,6,1,0,0,0,3,2] [] [] t18979 = true := by
  decide +kernel
def t18978 : CertTree := (.branch false t39318 [(0,t39319),(3,t39320),(5,t39321),(6,t39322),(7,t39323)])
theorem t18978_ok : checkTreeNode 11 72 7 [0,6,4,0,1,0,0,0,3,2] [] [] t18978 = true := by
  dsimp only [t18978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39318_ok,t39319_ok,t39320_ok,t39321_ok,t39322_ok,t39323_ok]
  decide +kernel
def t18977 : CertTree := (.branch false t39312 [(1,t39313),(3,t39314),(5,t39315),(6,t39316),(7,t39317)])
theorem t18977_ok : checkTreeNode 11 72 7 [6,0,4,0,1,0,0,0,3,2] [] [] t18977 = true := by
  dsimp only [t18977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39312_ok,t39313_ok,t39314_ok,t39315_ok,t39316_ok,t39317_ok]
  decide +kernel
def t18976 : CertTree := (.dual 30 [(1,p 0x1555520c51e31062cb),(2,p 0x155511cc51a2906249),(2,p 0x54f3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t18976_ok : checkTreeNode 11 72 7 [0,0,4,0,1,0,0,0,3,2] [6] [] t18976 = true := by
  decide +kernel
def t6917 : CertTree := (.branch false t18976 [(0,t18977),(1,t18978),(3,t18979),(5,t18980),(6,t18981),(7,t18982)])
theorem t6917_ok : checkTreeNode 11 72 6 [0,0,4,0,1,0,0,0,3,2] [] [] t6917 = true := by
  dsimp only [t6917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18976_ok,t18977_ok,t18978_ok,t18979_ok,t18980_ok,t18981_ok,t18982_ok]
  decide +kernel
def t1972 : CertTree := (.conflictDup 4 6 8 10)
theorem t1972_ok : checkTreeNode 11 72 5 [0,0,0,0,1,4,0,0,3,2] [] [] t1972 = true := by
  decide +kernel
def t1971 : CertTree := (.conflictDup 3 5 8 10)
theorem t1971_ok : checkTreeNode 11 72 5 [0,0,0,4,1,0,0,0,3,2] [] [] t1971 = true := by
  decide +kernel
def t1970 : CertTree := (.advance 8 10 t6917)
theorem t1970_ok : checkTreeNode 11 72 5 [0,0,4,0,1,0,0,0,3,2] [] [] t1970 = true := by
  dsimp only [t1970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6917_ok]
  decide +kernel
end Pure11L72
