import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226152 : CertTree := (.conflictDup 2 5 7 10)
theorem t226152_ok : checkTreeNode 11 72 16 [1,5,15,7,2,10,4,13,8,3] [] [] t226152 = true := by
  decide +kernel
def t226151 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t226151_ok : checkTreeNode 11 72 16 [1,5,0,7,2,10,4,13,8,3] [15] [] t226151 = true := by
  decide +kernel
def t221046 : CertTree := (.branch false t226151 [(2,t226152)])
theorem t221046_ok : checkTreeNode 11 72 15 [1,5,0,7,2,10,4,13,8,3] [] [] t221046 = true := by
  dsimp only [t221046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226151_ok,t226152_ok]
  decide +kernel
def t220991 : CertTree := (.conflictDup 1 3 7 10)
theorem t220991_ok : checkTreeNode 11 72 15 [1,9,12,0,2,6,5,14,3,4] [] [] t220991 = true := by
  decide +kernel
def t220990 : CertTree := (.conflictDup 0 3 3 6)
theorem t220990_ok : checkTreeNode 11 72 15 [1,9,12,14,2,6,5,0,3,4] [] [] t220990 = true := by
  decide +kernel
def t220989 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t220989_ok : checkTreeNode 11 72 15 [1,9,12,0,2,6,5,0,3,4] [14] [] t220989 = true := by
  decide +kernel
def t209311 : CertTree := (.conflictDup 4 6 7 9)
theorem t209311_ok : checkTreeNode 11 72 14 [1,5,0,9,2,13,4,8,7,3] [] [] t209311 = true := by
  decide +kernel
def t209310 : CertTree := (.conflictDup 1 3 7 10)
theorem t209310_ok : checkTreeNode 11 72 14 [1,5,13,9,2,0,4,8,7,3] [] [] t209310 = true := by
  decide +kernel
def t209309 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t209309_ok : checkTreeNode 11 72 14 [1,5,0,9,2,0,4,8,7,3] [13] [] t209309 = true := by
  decide +kernel
def t209308 : CertTree := (.conflictDup 4 7 7 10)
theorem t209308_ok : checkTreeNode 11 72 14 [1,5,0,8,2,13,4,7,9,3] [] [] t209308 = true := by
  decide +kernel
def t209307 : CertTree := (.conflictDup 0 3 7 10)
theorem t209307_ok : checkTreeNode 11 72 14 [1,5,13,8,2,0,4,7,9,3] [] [] t209307 = true := by
  decide +kernel
def t209306 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t209306_ok : checkTreeNode 11 72 14 [1,5,0,8,2,0,4,7,9,3] [13] [] t209306 = true := by
  decide +kernel
def t209305 : CertTree := (.advance 5 7 t221046)
theorem t209305_ok : checkTreeNode 11 72 14 [1,5,0,7,2,10,4,13,8,3] [] [] t209305 = true := by
  dsimp only [t209305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221046_ok]
  decide +kernel
def t209304 : CertTree := (.conflictDup 0 3 3 6)
theorem t209304_ok : checkTreeNode 11 72 14 [1,5,13,7,2,10,4,0,8,3] [] [] t209304 = true := by
  decide +kernel
def t209303 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t209303_ok : checkTreeNode 11 72 14 [1,5,0,7,2,10,4,0,8,3] [13] [] t209303 = true := by
  decide +kernel
def t209161 : CertTree := (.branch false t220989 [(3,t220990),(7,t220991)])
theorem t209161_ok : checkTreeNode 11 72 14 [1,9,12,0,2,6,5,0,3,4] [] [] t209161 = true := by
  dsimp only [t209161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220989_ok,t220990_ok,t220991_ok]
  decide +kernel
def t209160 : CertTree := (.conflictDup 3 6 6 10)
theorem t209160_ok : checkTreeNode 11 72 14 [1,10,0,6,2,13,5,9,3,4] [] [] t209160 = true := by
  decide +kernel
def t209159 : CertTree := (.conflictDup 2 5 6 10)
theorem t209159_ok : checkTreeNode 11 72 14 [1,10,13,6,2,0,5,9,3,4] [] [] t209159 = true := by
  decide +kernel
def t209158 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t209158_ok : checkTreeNode 11 72 14 [1,10,0,6,2,0,5,9,3,4] [13] [] t209158 = true := by
  decide +kernel
def t186837 : CertTree := (.branch false t209309 [(2,t209310),(5,t209311)])
theorem t186837_ok : checkTreeNode 11 72 13 [1,5,0,9,2,0,4,8,7,3] [] [] t186837 = true := by
  dsimp only [t186837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209309_ok,t209310_ok,t209311_ok]
  decide +kernel
def t186836 : CertTree := (.conflictDup 1 4 7 10)
theorem t186836_ok : checkTreeNode 11 72 13 [1,5,8,9,2,0,4,12,7,3] [] [] t186836 = true := by
  decide +kernel
def t186835 : CertTree := (.conflictDup 0 3 4 6)
theorem t186835_ok : checkTreeNode 11 72 13 [1,5,8,9,2,12,4,0,7,3] [] [] t186835 = true := by
  decide +kernel
def t186834 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t186834_ok : checkTreeNode 11 72 13 [1,5,8,9,2,0,4,0,7,3] [12] [] t186834 = true := by
  decide +kernel
def t186833 : CertTree := (.branch false t209306 [(2,t209307),(5,t209308)])
theorem t186833_ok : checkTreeNode 11 72 13 [1,5,0,8,2,0,4,7,9,3] [] [] t186833 = true := by
  dsimp only [t186833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209306_ok,t209307_ok,t209308_ok]
  decide +kernel
def t186832 : CertTree := (.conflictDup 3 6 7 10)
theorem t186832_ok : checkTreeNode 11 72 13 [1,5,0,7,2,12,4,10,8,3] [] [] t186832 = true := by
  decide +kernel
def t186831 : CertTree := (.conflictDup 2 5 7 10)
theorem t186831_ok : checkTreeNode 11 72 13 [1,5,12,7,2,0,4,10,8,3] [] [] t186831 = true := by
  decide +kernel
def t186830 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186830_ok : checkTreeNode 11 72 13 [1,5,0,7,2,0,4,10,8,3] [12] [] t186830 = true := by
  decide +kernel
def t186829 : CertTree := (.branch false t209303 [(2,t209304),(7,t209305)])
theorem t186829_ok : checkTreeNode 11 72 13 [1,5,0,7,2,10,4,0,8,3] [] [] t186829 = true := by
  dsimp only [t186829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209303_ok,t209304_ok,t209305_ok]
  decide +kernel
def t186828 : CertTree := (.conflictDup 0 4 7 10)
theorem t186828_ok : checkTreeNode 11 72 13 [1,5,10,7,2,0,4,12,8,3] [] [] t186828 = true := by
  decide +kernel
def t186827 : CertTree := (.conflictDup 0 3 5 7)
theorem t186827_ok : checkTreeNode 11 72 13 [1,5,10,7,2,12,4,0,8,3] [] [] t186827 = true := by
  decide +kernel
def t186826 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t186826_ok : checkTreeNode 11 72 13 [1,5,10,7,2,0,4,0,8,3] [12] [] t186826 = true := by
  decide +kernel
def t186584 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t186584_ok : checkTreeNode 11 72 13 [1,9,0,0,2,6,5,12,3,4] [] [] t186584 = true := by
  decide +kernel
def t186583 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t186583_ok : checkTreeNode 11 72 13 [1,9,0,12,2,6,5,0,3,4] [] [] t186583 = true := by
  decide +kernel
def t186582 : CertTree := (.advance 4 7 t209161)
theorem t186582_ok : checkTreeNode 11 72 13 [1,9,12,0,2,6,5,0,3,4] [] [] t186582 = true := by
  dsimp only [t186582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209161_ok]
  decide +kernel
def t186581 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t186581_ok : checkTreeNode 11 72 13 [1,9,0,0,2,6,5,0,3,4] [12] [] t186581 = true := by
  decide +kernel
def t186580 : CertTree := (.branch false t209158 [(2,t209159),(5,t209160)])
theorem t186580_ok : checkTreeNode 11 72 13 [1,10,0,6,2,0,5,9,3,4] [] [] t186580 = true := by
  dsimp only [t186580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209158_ok,t209159_ok,t209160_ok]
  decide +kernel
def t186579 : CertTree := (.conflictDup 1 3 7 10)
theorem t186579_ok : checkTreeNode 11 72 13 [1,10,9,6,2,0,5,12,3,4] [] [] t186579 = true := by
  decide +kernel
def t186578 : CertTree := (.conflictDup 2 5 5 7)
theorem t186578_ok : checkTreeNode 11 72 13 [1,10,9,6,2,12,5,0,3,4] [] [] t186578 = true := by
  decide +kernel
def t186577 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t186577_ok : checkTreeNode 11 72 13 [1,10,9,6,2,0,5,0,3,4] [12] [] t186577 = true := by
  decide +kernel
def t186576 : CertTree := (.conflictDup 4 6 7 9)
theorem t186576_ok : checkTreeNode 11 72 13 [1,9,0,6,2,12,5,11,3,4] [] [] t186576 = true := by
  decide +kernel
def t186575 : CertTree := (.conflictDup 2 4 7 10)
theorem t186575_ok : checkTreeNode 11 72 13 [1,9,12,6,2,0,5,11,3,4] [] [] t186575 = true := by
  decide +kernel
def t186574 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186574_ok : checkTreeNode 11 72 13 [1,9,0,6,2,0,5,11,3,4] [12] [] t186574 = true := by
  decide +kernel
def t186573 : CertTree := (.conflictDup 3 6 7 10)
theorem t186573_ok : checkTreeNode 11 72 13 [1,9,0,6,2,11,5,12,3,4] [] [] t186573 = true := by
  decide +kernel
def t186572 : CertTree := (.conflictDup 2 4 4 7)
theorem t186572_ok : checkTreeNode 11 72 13 [1,9,12,6,2,11,5,0,3,4] [] [] t186572 = true := by
  decide +kernel
def t186571 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c618830c2)] [])
theorem t186571_ok : checkTreeNode 11 72 13 [1,9,0,6,2,11,5,0,3,4] [12] [] t186571 = true := by
  decide +kernel
def t186570 : CertTree := (.conflictDup 2 5 7 10)
theorem t186570_ok : checkTreeNode 11 72 13 [1,9,11,6,2,0,5,12,3,4] [] [] t186570 = true := by
  decide +kernel
def t186569 : CertTree := (.conflictDup 2 4 5 7)
theorem t186569_ok : checkTreeNode 11 72 13 [1,9,11,6,2,12,5,0,3,4] [] [] t186569 = true := by
  decide +kernel
def t186568 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186568_ok : checkTreeNode 11 72 13 [1,9,11,6,2,0,5,0,3,4] [12] [] t186568 = true := by
  decide +kernel
def t155636 : CertTree := (.conflictDup 0 3 4 6)
theorem t155636_ok : checkTreeNode 11 72 12 [1,7,5,0,2,11,4,10,6,3] [] [] t155636 = true := by
  decide +kernel
def t155635 : CertTree := (.conflictDup 2 4 7 9)
theorem t155635_ok : checkTreeNode 11 72 12 [1,7,5,11,2,0,4,10,6,3] [] [] t155635 = true := by
  decide +kernel
def t155634 : CertTree := (.dual 5 [(1,p 0xf18c5162106),(1,p 0x3463142908)] [])
theorem t155634_ok : checkTreeNode 11 72 12 [1,7,5,0,2,0,4,10,6,3] [11] [] t155634 = true := by
  decide +kernel
def t155633 : CertTree := (.advance 6 8 t186837)
theorem t155633_ok : checkTreeNode 11 72 12 [1,5,0,9,2,0,4,8,7,3] [] [] t155633 = true := by
  dsimp only [t155633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186837_ok]
  decide +kernel
def t155632 : CertTree := (.branch false t186834 [(5,t186835),(7,t186836)])
theorem t155632_ok : checkTreeNode 11 72 12 [1,5,8,9,2,0,4,0,7,3] [] [] t155632 = true := by
  dsimp only [t155632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186834_ok,t186835_ok,t186836_ok]
  decide +kernel
def t155631 : CertTree := (.advance 8 10 t186833)
theorem t155631_ok : checkTreeNode 11 72 12 [1,5,0,8,2,0,4,7,9,3] [] [] t155631 = true := by
  dsimp only [t155631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186833_ok]
  decide +kernel
def t155630 : CertTree := (.branch false t186830 [(2,t186831),(5,t186832)])
theorem t155630_ok : checkTreeNode 11 72 12 [1,5,0,7,2,0,4,10,8,3] [] [] t155630 = true := by
  dsimp only [t155630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186830_ok,t186831_ok,t186832_ok]
  decide +kernel
def t155629 : CertTree := (.advance 4 6 t186829)
theorem t155629_ok : checkTreeNode 11 72 12 [1,5,0,7,2,10,4,0,8,3] [] [] t155629 = true := by
  dsimp only [t155629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186829_ok]
  decide +kernel
def t155628 : CertTree := (.branch false t186826 [(5,t186827),(7,t186828)])
theorem t155628_ok : checkTreeNode 11 72 12 [1,5,10,7,2,0,4,0,8,3] [] [] t155628 = true := by
  dsimp only [t155628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186826_ok,t186827_ok,t186828_ok]
  decide +kernel
def t155627 : CertTree := (.conflictDup 4 6 8 10)
theorem t155627_ok : checkTreeNode 11 72 12 [1,5,0,7,2,11,4,8,10,3] [] [] t155627 = true := by
  decide +kernel
def t155626 : CertTree := (.conflictDup 2 4 7 9)
theorem t155626_ok : checkTreeNode 11 72 12 [1,5,11,7,2,0,4,8,10,3] [] [] t155626 = true := by
  decide +kernel
def t155625 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t155625_ok : checkTreeNode 11 72 12 [1,5,0,7,2,0,4,8,10,3] [11] [] t155625 = true := by
  decide +kernel
def t155624 : CertTree := (.conflictDup 1 4 7 10)
theorem t155624_ok : checkTreeNode 11 72 12 [1,5,10,7,2,0,4,8,11,3] [] [] t155624 = true := by
  decide +kernel
def t155623 : CertTree := (.conflictDup 0 4 5 8)
theorem t155623_ok : checkTreeNode 11 72 12 [1,5,10,7,2,11,4,8,0,3] [] [] t155623 = true := by
  decide +kernel
def t155622 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t155622_ok : checkTreeNode 11 72 12 [1,5,10,7,2,0,4,8,0,3] [11] [] t155622 = true := by
  decide +kernel
def t155621 : CertTree := (.conflictDup 4 7 8 10)
theorem t155621_ok : checkTreeNode 11 72 12 [1,5,0,7,2,8,4,0,11,3] [] [] t155621 = true := by
  decide +kernel
def t155620 : CertTree := (.dual 20 [(1,p 0x15292814938a498524a3c718838c2),(5,p 0xa4a418c6)] [])
theorem t155620_ok : checkTreeNode 11 72 12 [1,5,0,7,2,8,4,11,0,3] [] [] t155620 = true := by
  decide +kernel
def t155619 : CertTree := (.conflictDup 0 3 3 6)
theorem t155619_ok : checkTreeNode 11 72 12 [1,5,11,7,2,8,4,0,0,3] [] [] t155619 = true := by
  decide +kernel
def t155618 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t155618_ok : checkTreeNode 11 72 12 [1,5,0,7,2,8,4,0,0,3] [11] [] t155618 = true := by
  decide +kernel
def t155315 : CertTree := (.branch false t186581 [(2,t186582),(3,t186583),(7,t186584)])
theorem t155315_ok : checkTreeNode 11 72 12 [1,9,0,0,2,6,5,0,3,4] [] [] t155315 = true := by
  dsimp only [t155315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186581_ok,t186582_ok,t186583_ok,t186584_ok]
  decide +kernel
def t155314 : CertTree := (.advance 7 9 t186580)
theorem t155314_ok : checkTreeNode 11 72 12 [1,10,0,6,2,0,5,9,3,4] [] [] t155314 = true := by
  dsimp only [t155314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186580_ok]
  decide +kernel
def t155313 : CertTree := (.branch false t186577 [(5,t186578),(7,t186579)])
theorem t155313_ok : checkTreeNode 11 72 12 [1,10,9,6,2,0,5,0,3,4] [] [] t155313 = true := by
  dsimp only [t155313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186577_ok,t186578_ok,t186579_ok]
  decide +kernel
def t155312 : CertTree := (.branch false t186574 [(2,t186575),(5,t186576)])
theorem t155312_ok : checkTreeNode 11 72 12 [1,9,0,6,2,0,5,11,3,4] [] [] t155312 = true := by
  dsimp only [t155312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186574_ok,t186575_ok,t186576_ok]
  decide +kernel
def t155311 : CertTree := (.branch false t186571 [(2,t186572),(7,t186573)])
theorem t155311_ok : checkTreeNode 11 72 12 [1,9,0,6,2,11,5,0,3,4] [] [] t155311 = true := by
  dsimp only [t155311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186571_ok,t186572_ok,t186573_ok]
  decide +kernel
def t155310 : CertTree := (.branch false t186568 [(5,t186569),(7,t186570)])
theorem t155310_ok : checkTreeNode 11 72 12 [1,9,11,6,2,0,5,0,3,4] [] [] t155310 = true := by
  dsimp only [t155310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186568_ok,t186569_ok,t186570_ok]
  decide +kernel
def t155309 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t155309_ok : checkTreeNode 11 72 12 [1,9,0,6,2,0,5,0,3,4] [11] [] t155309 = true := by
  decide +kernel
def t155308 : CertTree := (.conflictDup 2 5 7 10)
theorem t155308_ok : checkTreeNode 11 72 12 [1,8,6,10,2,0,5,11,3,4] [] [] t155308 = true := by
  decide +kernel
def t155307 : CertTree := (.conflictDup 2 4 5 7)
theorem t155307_ok : checkTreeNode 11 72 12 [1,8,6,10,2,11,5,0,3,4] [] [] t155307 = true := by
  decide +kernel
def t155306 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t155306_ok : checkTreeNode 11 72 12 [1,8,6,10,2,0,5,0,3,4] [11] [] t155306 = true := by
  decide +kernel
def t118194 : CertTree := (.branch false t155634 [(3,t155635),(5,t155636)])
theorem t118194_ok : checkTreeNode 11 72 11 [1,7,5,0,2,0,4,10,6,3] [] [] t118194 = true := by
  dsimp only [t118194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155634_ok,t155635_ok,t155636_ok]
  decide +kernel
def t118193 : CertTree := (.conflictDup 1 3 4 6)
theorem t118193_ok : checkTreeNode 11 72 11 [1,7,5,0,2,10,4,0,6,3] [] [] t118193 = true := by
  decide +kernel
def t118192 : CertTree := (.conflictDup 1 3 3 5)
theorem t118192_ok : checkTreeNode 11 72 11 [1,7,5,10,2,0,4,0,6,3] [] [] t118192 = true := by
  decide +kernel
def t118191 : CertTree := (.dual 11 [(1,p 0x2a520e44831468a41852082902),(1,p 0x26420e3c73142908)] [])
theorem t118191_ok : checkTreeNode 11 72 11 [1,7,5,0,2,0,4,0,6,3] [10] [] t118191 = true := by
  decide +kernel
def t118190 : CertTree := (.advance 3 5 t155633)
theorem t118190_ok : checkTreeNode 11 72 11 [1,5,0,9,2,0,4,8,7,3] [] [] t118190 = true := by
  dsimp only [t118190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155633_ok]
  decide +kernel
def t118189 : CertTree := (.advance 3 5 t155632)
theorem t118189_ok : checkTreeNode 11 72 11 [1,5,8,9,2,0,4,0,7,3] [] [] t118189 = true := by
  dsimp only [t118189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155632_ok]
  decide +kernel
def t118188 : CertTree := (.advance 6 8 t155631)
theorem t118188_ok : checkTreeNode 11 72 11 [1,5,0,8,2,0,4,7,9,3] [] [] t118188 = true := by
  dsimp only [t118188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155631_ok]
  decide +kernel
def t118187 : CertTree := (.conflictDup 4 6 8 10)
theorem t118187_ok : checkTreeNode 11 72 11 [1,5,8,0,2,10,4,7,9,3] [] [] t118187 = true := by
  decide +kernel
def t118186 : CertTree := (.conflictDup 3 5 8 10)
theorem t118186_ok : checkTreeNode 11 72 11 [1,5,8,10,2,0,4,7,9,3] [] [] t118186 = true := by
  decide +kernel
def t118185 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t118185_ok : checkTreeNode 11 72 11 [1,5,8,0,2,0,4,7,9,3] [10] [] t118185 = true := by
  decide +kernel
def t118184 : CertTree := (.conflictDup 4 7 8 10)
theorem t118184_ok : checkTreeNode 11 72 11 [1,5,0,0,2,7,4,8,10,3] [] [] t118184 = true := by
  decide +kernel
def t118183 : CertTree := (.conflictDup 3 5 6 8)
theorem t118183_ok : checkTreeNode 11 72 11 [1,5,0,10,2,7,4,8,0,3] [] [] t118183 = true := by
  decide +kernel
def t118182 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t118182_ok : checkTreeNode 11 72 11 [1,5,10,0,2,7,4,8,0,3] [] [] t118182 = true := by
  decide +kernel
def t118181 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t118181_ok : checkTreeNode 11 72 11 [1,5,0,0,2,7,4,8,0,3] [10] [] t118181 = true := by
  decide +kernel
def t118180 : CertTree := (.advance 8 10 t155630)
theorem t118180_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,4,10,8,3] [] [] t118180 = true := by
  dsimp only [t118180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155630_ok]
  decide +kernel
def t118179 : CertTree := (.advance 8 10 t155629)
theorem t118179_ok : checkTreeNode 11 72 11 [1,5,0,7,2,10,4,0,8,3] [] [] t118179 = true := by
  dsimp only [t118179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155629_ok]
  decide +kernel
def t118178 : CertTree := (.advance 8 10 t155628)
theorem t118178_ok : checkTreeNode 11 72 11 [1,5,10,7,2,0,4,0,8,3] [] [] t118178 = true := by
  dsimp only [t118178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155628_ok]
  decide +kernel
def t118177 : CertTree := (.dual 10 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x421034631418c6)] [])
theorem t118177_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,4,0,8,3] [10] [] t118177 = true := by
  decide +kernel
def t118176 : CertTree := (.branch false t155625 [(2,t155626),(5,t155627)])
theorem t118176_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,4,8,10,3] [] [] t118176 = true := by
  dsimp only [t118176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155625_ok,t155626_ok,t155627_ok]
  decide +kernel
def t118175 : CertTree := (.conflictDup 4 6 6 8)
theorem t118175_ok : checkTreeNode 11 72 11 [1,5,0,7,2,10,4,8,0,3] [] [] t118175 = true := by
  decide +kernel
def t118174 : CertTree := (.branch false t155622 [(5,t155623),(8,t155624)])
theorem t118174_ok : checkTreeNode 11 72 11 [1,5,10,7,2,0,4,8,0,3] [] [] t118174 = true := by
  dsimp only [t118174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155622_ok,t155623_ok,t155624_ok]
  decide +kernel
def t118173 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t118173_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,4,8,0,3] [10] [] t118173 = true := by
  decide +kernel
def t118172 : CertTree := (.branch false t155618 [(2,t155619),(7,t155620),(8,t155621)])
theorem t118172_ok : checkTreeNode 11 72 11 [1,5,0,7,2,8,4,0,0,3] [] [] t118172 = true := by
  dsimp only [t118172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155618_ok,t155619_ok,t155620_ok,t155621_ok]
  decide +kernel
def t117850 : CertTree := (.conflictDup 4 6 7 10)
theorem t117850_ok : checkTreeNode 11 72 11 [1,0,6,0,2,10,9,5,3,4] [] [] t117850 = true := by
  decide +kernel
def t117849 : CertTree := (.conflictDup 3 5 7 10)
theorem t117849_ok : checkTreeNode 11 72 11 [1,0,6,10,2,0,9,5,3,4] [] [] t117849 = true := by
  decide +kernel
def t117848 : CertTree := (.conflictDup 0 3 6 9)
theorem t117848_ok : checkTreeNode 11 72 11 [1,10,6,0,2,0,9,5,3,4] [] [] t117848 = true := by
  decide +kernel
def t117847 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t117847_ok : checkTreeNode 11 72 11 [1,0,6,0,2,0,9,5,3,4] [10] [] t117847 = true := by
  decide +kernel
def t117846 : CertTree := (.dual 8 [(1,p 0xd14830e1882),(1,p 0xb10830e1882)] [])
theorem t117846_ok : checkTreeNode 11 72 11 [1,0,6,0,2,9,10,5,3,4] [] [] t117846 = true := by
  decide +kernel
def t117845 : CertTree := (.conflictDup 3 5 7 10)
theorem t117845_ok : checkTreeNode 11 72 11 [1,0,6,10,2,9,0,5,3,4] [] [] t117845 = true := by
  decide +kernel
def t117844 : CertTree := (.conflictDup 0 2 4 6)
theorem t117844_ok : checkTreeNode 11 72 11 [1,10,6,0,2,9,0,5,3,4] [] [] t117844 = true := by
  decide +kernel
def t117843 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t117843_ok : checkTreeNode 11 72 11 [1,0,6,0,2,9,0,5,3,4] [10] [] t117843 = true := by
  decide +kernel
def t117842 : CertTree := (.conflictDup 2 4 6 8)
theorem t117842_ok : checkTreeNode 11 72 11 [1,0,6,9,2,0,10,5,3,4] [] [] t117842 = true := by
  decide +kernel
def t117841 : CertTree := (.conflictDup 4 6 7 10)
theorem t117841_ok : checkTreeNode 11 72 11 [1,0,6,9,2,10,0,5,3,4] [] [] t117841 = true := by
  decide +kernel
def t117840 : CertTree := (.conflictDup 0 2 3 5)
theorem t117840_ok : checkTreeNode 11 72 11 [1,10,6,9,2,0,0,5,3,4] [] [] t117840 = true := by
  decide +kernel
def t117839 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t117839_ok : checkTreeNode 11 72 11 [1,0,6,9,2,0,0,5,3,4] [10] [] t117839 = true := by
  decide +kernel
def t117838 : CertTree := (.conflictDup 4 7 7 9)
theorem t117838_ok : checkTreeNode 11 72 11 [1,0,9,0,2,6,5,10,3,4] [] [] t117838 = true := by
  decide +kernel
def t117837 : CertTree := (.dual 9998 [(714,p 0xa94838a418520a25041a2882),(3572,p 0x1084)] [])
theorem t117837_ok : checkTreeNode 11 72 11 [1,0,9,10,2,6,5,0,3,4] [] [] t117837 = true := by
  decide +kernel
def t117836 : CertTree := (.conflictDup 0 2 5 7)
theorem t117836_ok : checkTreeNode 11 72 11 [1,10,9,0,2,6,5,0,3,4] [] [] t117836 = true := by
  decide +kernel
def t117835 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t117835_ok : checkTreeNode 11 72 11 [1,0,9,0,2,6,5,0,3,4] [10] [] t117835 = true := by
  decide +kernel
def t117834 : CertTree := (.advance 5 7 t155315)
theorem t117834_ok : checkTreeNode 11 72 11 [1,9,0,0,2,6,5,0,3,4] [] [] t117834 = true := by
  dsimp only [t117834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155315_ok]
  decide +kernel
def t117833 : CertTree := (.conflictDup 4 6 7 9)
theorem t117833_ok : checkTreeNode 11 72 11 [1,0,0,6,2,10,5,9,3,4] [] [] t117833 = true := by
  decide +kernel
def t117832 : CertTree := (.conflictDup 2 4 7 10)
theorem t117832_ok : checkTreeNode 11 72 11 [1,0,10,6,2,0,5,9,3,4] [] [] t117832 = true := by
  decide +kernel
def t117831 : CertTree := (.advance 0 2 t155314)
theorem t117831_ok : checkTreeNode 11 72 11 [1,10,0,6,2,0,5,9,3,4] [] [] t117831 = true := by
  dsimp only [t117831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155314_ok]
  decide +kernel
def t117830 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t117830_ok : checkTreeNode 11 72 11 [1,0,0,6,2,0,5,9,3,4] [10] [] t117830 = true := by
  decide +kernel
def t117829 : CertTree := (.conflictDup 3 6 7 10)
theorem t117829_ok : checkTreeNode 11 72 11 [1,0,0,6,2,9,5,10,3,4] [] [] t117829 = true := by
  decide +kernel
def t117828 : CertTree := (.conflictDup 2 4 4 7)
theorem t117828_ok : checkTreeNode 11 72 11 [1,0,10,6,2,9,5,0,3,4] [] [] t117828 = true := by
  decide +kernel
def t117827 : CertTree := (.conflictDup 0 2 4 6)
theorem t117827_ok : checkTreeNode 11 72 11 [1,10,0,6,2,9,5,0,3,4] [] [] t117827 = true := by
  decide +kernel
def t117826 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t117826_ok : checkTreeNode 11 72 11 [1,0,0,6,2,9,5,0,3,4] [10] [] t117826 = true := by
  decide +kernel
def t117825 : CertTree := (.conflictDup 2 5 7 10)
theorem t117825_ok : checkTreeNode 11 72 11 [1,0,9,6,2,0,5,10,3,4] [] [] t117825 = true := by
  decide +kernel
def t117824 : CertTree := (.conflictDup 2 4 5 7)
theorem t117824_ok : checkTreeNode 11 72 11 [1,0,9,6,2,10,5,0,3,4] [] [] t117824 = true := by
  decide +kernel
def t117823 : CertTree := (.advance 0 2 t155313)
theorem t117823_ok : checkTreeNode 11 72 11 [1,10,9,6,2,0,5,0,3,4] [] [] t117823 = true := by
  dsimp only [t117823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155313_ok]
  decide +kernel
def t117822 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t117822_ok : checkTreeNode 11 72 11 [1,0,9,6,2,0,5,0,3,4] [10] [] t117822 = true := by
  decide +kernel
def t117821 : CertTree := (.branch false t155309 [(2,t155310),(5,t155311),(7,t155312)])
theorem t117821_ok : checkTreeNode 11 72 11 [1,9,0,6,2,0,5,0,3,4] [] [] t117821 = true := by
  dsimp only [t117821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155309_ok,t155310_ok,t155311_ok,t155312_ok]
  decide +kernel
def t117820 : CertTree := (.conflictDup 0 3 6 8)
theorem t117820_ok : checkTreeNode 11 72 11 [1,8,6,0,2,0,5,10,3,4] [] [] t117820 = true := by
  decide +kernel
def t117819 : CertTree := (.conflictDup 0 3 5 7)
theorem t117819_ok : checkTreeNode 11 72 11 [1,8,6,0,2,10,5,0,3,4] [] [] t117819 = true := by
  decide +kernel
def t117818 : CertTree := (.branch false t155306 [(5,t155307),(7,t155308)])
theorem t117818_ok : checkTreeNode 11 72 11 [1,8,6,10,2,0,5,0,3,4] [] [] t117818 = true := by
  dsimp only [t117818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155306_ok,t155307_ok,t155308_ok]
  decide +kernel
def t117817 : CertTree := (.dual 10000 [(526,p 0x2a520e44831478a41852082902),(527,p 0xa94838f1cc51a2906),(526,p 0xa92838f1cc5162906)] [])
theorem t117817_ok : checkTreeNode 11 72 11 [1,8,6,0,2,0,5,0,3,4] [10] [] t117817 = true := by
  decide +kernel
def t79676 : CertTree := (.branch false t118191 [(3,t118192),(5,t118193),(7,t118194)])
theorem t79676_ok : checkTreeNode 11 72 10 [1,7,5,0,2,0,4,0,6,3] [] [] t79676 = true := by
  dsimp only [t79676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118191_ok,t118192_ok,t118193_ok,t118194_ok]
  decide +kernel
def t79675 : CertTree := (.conflictDup 1 3 8 10)
theorem t79675_ok : checkTreeNode 11 72 10 [1,7,5,0,2,0,4,6,9,3] [] [] t79675 = true := by
  decide +kernel
def t79674 : CertTree := (.conflictDup 0 3 5 7)
theorem t79674_ok : checkTreeNode 11 72 10 [1,7,5,0,2,9,4,6,0,3] [] [] t79674 = true := by
  decide +kernel
def t79673 : CertTree := (.dual 9999 [(278,p 0xa94940a49c88e62863103186),(833,p 0x54a4a0524e4473143188),(278,p 0x2a52503c73143188),(555,p 0x1529281e318a)] [])
theorem t79673_ok : checkTreeNode 11 72 10 [1,7,5,9,2,0,4,6,0,3] [] [] t79673 = true := by
  decide +kernel
def t79672 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t79672_ok : checkTreeNode 11 72 10 [1,7,5,0,2,0,4,6,0,3] [9] [] t79672 = true := by
  decide +kernel
def t79671 : CertTree := (.conflictDup 2 5 6 8)
theorem t79671_ok : checkTreeNode 11 72 10 [1,0,5,6,2,0,4,9,7,3] [] [] t79671 = true := by
  decide +kernel
def t79670 : CertTree := (.conflictDup 2 5 5 7)
theorem t79670_ok : checkTreeNode 11 72 10 [1,0,5,6,2,9,4,0,7,3] [] [] t79670 = true := by
  decide +kernel
def t79669 : CertTree := (.conflictDup 0 2 8 10)
theorem t79669_ok : checkTreeNode 11 72 10 [1,9,5,6,2,0,4,0,7,3] [] [] t79669 = true := by
  decide +kernel
def t79668 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t79668_ok : checkTreeNode 11 72 10 [1,0,5,6,2,0,4,0,7,3] [9] [] t79668 = true := by
  decide +kernel
def t79667 : CertTree := (.conflictDup 4 7 7 9)
theorem t79667_ok : checkTreeNode 11 72 10 [1,5,0,0,2,9,4,8,7,3] [] [] t79667 = true := by
  decide +kernel
def t79666 : CertTree := (.advance 8 10 t118190)
theorem t79666_ok : checkTreeNode 11 72 10 [1,5,0,9,2,0,4,8,7,3] [] [] t79666 = true := by
  dsimp only [t79666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118190_ok]
  decide +kernel
def t79665 : CertTree := (.conflictDup 0 3 7 9)
theorem t79665_ok : checkTreeNode 11 72 10 [1,5,9,0,2,0,4,8,7,3] [] [] t79665 = true := by
  decide +kernel
def t79664 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t79664_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,4,8,7,3] [9] [] t79664 = true := by
  decide +kernel
def t79663 : CertTree := (.conflictDup 1 3 6 8)
theorem t79663_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,4,9,7,3] [] [] t79663 = true := by
  decide +kernel
def t79662 : CertTree := (.conflictDup 1 3 5 7)
theorem t79662_ok : checkTreeNode 11 72 10 [1,5,8,0,2,9,4,0,7,3] [] [] t79662 = true := by
  decide +kernel
def t79661 : CertTree := (.advance 8 10 t118189)
theorem t79661_ok : checkTreeNode 11 72 10 [1,5,8,9,2,0,4,0,7,3] [] [] t79661 = true := by
  dsimp only [t79661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118189_ok]
  decide +kernel
def t79660 : CertTree := (.dual 40 [(3,p 0x2a520e44831478a41852082902),(2,p 0xa92838f1cc5162106),(2,p 0x26420e3c73142908)] [])
theorem t79660_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,4,0,7,3] [9] [] t79660 = true := by
  decide +kernel
def t79659 : CertTree := (.conflictDup 5 7 8 10)
theorem t79659_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,4,7,9,3] [] [] t79659 = true := by
  decide +kernel
def t79658 : CertTree := (.conflictDup 3 5 6 8)
theorem t79658_ok : checkTreeNode 11 72 10 [1,5,0,9,2,8,4,7,0,3] [] [] t79658 = true := by
  decide +kernel
def t79657 : CertTree := (.conflictDup 1 3 4 7)
theorem t79657_ok : checkTreeNode 11 72 10 [1,5,9,0,2,8,4,7,0,3] [] [] t79657 = true := by
  decide +kernel
def t79656 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t79656_ok : checkTreeNode 11 72 10 [1,5,0,0,2,8,4,7,0,3] [9] [] t79656 = true := by
  decide +kernel
def t79655 : CertTree := (.advance 3 5 t118188)
theorem t79655_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,4,7,9,3] [] [] t79655 = true := by
  dsimp only [t79655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118188_ok]
  decide +kernel
def t79654 : CertTree := (.conflictDup 4 6 6 8)
theorem t79654_ok : checkTreeNode 11 72 10 [1,5,0,8,2,9,4,7,0,3] [] [] t79654 = true := by
  decide +kernel
def t79653 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t79653_ok : checkTreeNode 11 72 10 [1,5,9,8,2,0,4,7,0,3] [] [] t79653 = true := by
  decide +kernel
def t79652 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t79652_ok : checkTreeNode 11 72 10 [1,5,0,8,2,0,4,7,0,3] [9] [] t79652 = true := by
  decide +kernel
def t79651 : CertTree := (.branch false t118185 [(3,t118186),(5,t118187)])
theorem t79651_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,4,7,9,3] [] [] t79651 = true := by
  dsimp only [t79651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118185_ok,t118186_ok,t118187_ok]
  decide +kernel
def t79650 : CertTree := (.conflictDup 4 6 6 8)
theorem t79650_ok : checkTreeNode 11 72 10 [1,5,8,0,2,9,4,7,0,3] [] [] t79650 = true := by
  decide +kernel
def t79649 : CertTree := (.conflictDup 3 5 6 8)
theorem t79649_ok : checkTreeNode 11 72 10 [1,5,8,9,2,0,4,7,0,3] [] [] t79649 = true := by
  decide +kernel
def t79648 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t79648_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,4,7,0,3] [9] [] t79648 = true := by
  decide +kernel
def t79647 : CertTree := (.branch false t118181 [(2,t118182),(3,t118183),(8,t118184)])
theorem t79647_ok : checkTreeNode 11 72 10 [1,5,0,0,2,7,4,8,0,3] [] [] t79647 = true := by
  dsimp only [t79647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118181_ok,t118182_ok,t118183_ok,t118184_ok]
  decide +kernel
def t79646 : CertTree := (.branch false t118177 [(2,t118178),(5,t118179),(7,t118180)])
theorem t79646_ok : checkTreeNode 11 72 10 [1,5,0,7,2,0,4,0,8,3] [] [] t79646 = true := by
  dsimp only [t79646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118177_ok,t118178_ok,t118179_ok,t118180_ok]
  decide +kernel
def t79645 : CertTree := (.branch false t118173 [(2,t118174),(5,t118175),(8,t118176)])
theorem t79645_ok : checkTreeNode 11 72 10 [1,5,0,7,2,0,4,8,0,3] [] [] t79645 = true := by
  dsimp only [t79645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118173_ok,t118174_ok,t118175_ok,t118176_ok]
  decide +kernel
def t79644 : CertTree := (.advance 4 6 t118172)
theorem t79644_ok : checkTreeNode 11 72 10 [1,5,0,7,2,8,4,0,0,3] [] [] t79644 = true := by
  dsimp only [t79644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118172_ok]
  decide +kernel
def t79643 : CertTree := (.conflictDup 0 3 6 8)
theorem t79643_ok : checkTreeNode 11 72 10 [1,5,7,0,2,0,4,9,8,3] [] [] t79643 = true := by
  decide +kernel
def t79642 : CertTree := (.conflictDup 4 6 8 10)
theorem t79642_ok : checkTreeNode 11 72 10 [1,5,7,0,2,9,4,0,8,3] [] [] t79642 = true := by
  decide +kernel
def t79641 : CertTree := (.conflictDup 3 5 8 10)
theorem t79641_ok : checkTreeNode 11 72 10 [1,5,7,9,2,0,4,0,8,3] [] [] t79641 = true := by
  decide +kernel
def t79640 : CertTree := (.dual 40 [(3,p 0x2a520e44831478a41852082902),(2,p 0xa92838f1cc5162106),(2,p 0x26420e3c73142908)] [])
theorem t79640_ok : checkTreeNode 11 72 10 [1,5,7,0,2,0,4,0,8,3] [9] [] t79640 = true := by
  decide +kernel
def t79357 : CertTree := (.branch false t117847 [(1,t117848),(3,t117849),(5,t117850)])
theorem t79357_ok : checkTreeNode 11 72 10 [1,0,6,0,2,0,9,5,3,4] [] [] t79357 = true := by
  dsimp only [t79357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117847_ok,t117848_ok,t117849_ok,t117850_ok]
  decide +kernel
def t79356 : CertTree := (.branch false t117843 [(1,t117844),(3,t117845),(6,t117846)])
theorem t79356_ok : checkTreeNode 11 72 10 [1,0,6,0,2,9,0,5,3,4] [] [] t79356 = true := by
  dsimp only [t79356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117843_ok,t117844_ok,t117845_ok,t117846_ok]
  decide +kernel
def t79355 : CertTree := (.branch false t117839 [(1,t117840),(5,t117841),(6,t117842)])
theorem t79355_ok : checkTreeNode 11 72 10 [1,0,6,9,2,0,0,5,3,4] [] [] t79355 = true := by
  dsimp only [t79355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117839_ok,t117840_ok,t117841_ok,t117842_ok]
  decide +kernel
def t79354 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t79354_ok : checkTreeNode 11 72 10 [1,9,6,0,2,0,0,5,3,4] [] [] t79354 = true := by
  decide +kernel
def t79353 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t79353_ok : checkTreeNode 11 72 10 [1,0,6,0,2,0,0,5,3,4] [9] [] t79353 = true := by
  decide +kernel
def t79352 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t79352_ok : checkTreeNode 11 72 10 [1,0,0,0,2,6,5,9,3,4] [] [] t79352 = true := by
  decide +kernel
def t79351 : CertTree := (.conflictDup 3 5 5 7)
theorem t79351_ok : checkTreeNode 11 72 10 [1,0,0,9,2,6,5,0,3,4] [] [] t79351 = true := by
  decide +kernel
def t79350 : CertTree := (.branch false t117835 [(1,t117836),(3,t117837),(7,t117838)])
theorem t79350_ok : checkTreeNode 11 72 10 [1,0,9,0,2,6,5,0,3,4] [] [] t79350 = true := by
  dsimp only [t79350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117835_ok,t117836_ok,t117837_ok,t117838_ok]
  decide +kernel
def t79349 : CertTree := (.advance 0 2 t117834)
theorem t79349_ok : checkTreeNode 11 72 10 [1,9,0,0,2,6,5,0,3,4] [] [] t79349 = true := by
  dsimp only [t79349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117834_ok]
  decide +kernel
def t79348 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t79348_ok : checkTreeNode 11 72 10 [1,0,0,0,2,6,5,0,3,4] [9] [] t79348 = true := by
  decide +kernel
def t79347 : CertTree := (.branch false t117830 [(1,t117831),(2,t117832),(5,t117833)])
theorem t79347_ok : checkTreeNode 11 72 10 [1,0,0,6,2,0,5,9,3,4] [] [] t79347 = true := by
  dsimp only [t79347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117830_ok,t117831_ok,t117832_ok,t117833_ok]
  decide +kernel
def t79346 : CertTree := (.branch false t117826 [(1,t117827),(2,t117828),(7,t117829)])
theorem t79346_ok : checkTreeNode 11 72 10 [1,0,0,6,2,9,5,0,3,4] [] [] t79346 = true := by
  dsimp only [t79346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117826_ok,t117827_ok,t117828_ok,t117829_ok]
  decide +kernel
def t79345 : CertTree := (.branch false t117822 [(1,t117823),(5,t117824),(7,t117825)])
theorem t79345_ok : checkTreeNode 11 72 10 [1,0,9,6,2,0,5,0,3,4] [] [] t79345 = true := by
  dsimp only [t79345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117822_ok,t117823_ok,t117824_ok,t117825_ok]
  decide +kernel
def t79344 : CertTree := (.advance 0 2 t117821)
theorem t79344_ok : checkTreeNode 11 72 10 [1,9,0,6,2,0,5,0,3,4] [] [] t79344 = true := by
  dsimp only [t79344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117821_ok]
  decide +kernel
def t79343 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t79343_ok : checkTreeNode 11 72 10 [1,0,0,6,2,0,5,0,3,4] [9] [] t79343 = true := by
  decide +kernel
def t79342 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t79342_ok : checkTreeNode 11 72 10 [1,0,6,0,2,8,5,9,3,4] [] [] t79342 = true := by
  decide +kernel
def t79341 : CertTree := (.conflictDup 2 4 4 7)
theorem t79341_ok : checkTreeNode 11 72 10 [1,0,6,9,2,8,5,0,3,4] [] [] t79341 = true := by
  decide +kernel
def t79340 : CertTree := (.conflictDup 1 3 4 7)
theorem t79340_ok : checkTreeNode 11 72 10 [1,9,6,0,2,8,5,0,3,4] [] [] t79340 = true := by
  decide +kernel
def t79339 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t79339_ok : checkTreeNode 11 72 10 [1,0,6,0,2,8,5,0,3,4] [9] [] t79339 = true := by
  decide +kernel
def t79338 : CertTree := (.conflictDup 2 5 7 10)
theorem t79338_ok : checkTreeNode 11 72 10 [1,0,6,8,2,0,5,9,3,4] [] [] t79338 = true := by
  decide +kernel
def t79337 : CertTree := (.conflictDup 2 4 5 7)
theorem t79337_ok : checkTreeNode 11 72 10 [1,0,6,8,2,9,5,0,3,4] [] [] t79337 = true := by
  decide +kernel
def t79336 : CertTree := (.conflictDup 0 2 3 5)
theorem t79336_ok : checkTreeNode 11 72 10 [1,9,6,8,2,0,5,0,3,4] [] [] t79336 = true := by
  decide +kernel
def t79335 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t79335_ok : checkTreeNode 11 72 10 [1,0,6,8,2,0,5,0,3,4] [9] [] t79335 = true := by
  decide +kernel
def t79334 : CertTree := (.branch false t117817 [(3,t117818),(5,t117819),(7,t117820)])
theorem t79334_ok : checkTreeNode 11 72 10 [1,8,6,0,2,0,5,0,3,4] [] [] t79334 = true := by
  dsimp only [t79334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117817_ok,t117818_ok,t117819_ok,t117820_ok]
  decide +kernel
def t46167 : CertTree := (.advance 8 10 t79676)
theorem t46167_ok : checkTreeNode 11 72 9 [1,7,5,0,2,0,4,0,6,3] [] [] t46167 = true := by
  dsimp only [t46167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79676_ok]
  decide +kernel
def t46166 : CertTree := (.conflictDup 2 5 7 9)
theorem t46166_ok : checkTreeNode 11 72 9 [1,0,5,7,2,0,4,6,8,3] [] [] t46166 = true := by
  decide +kernel
def t46165 : CertTree := (.conflictDup 4 6 6 8)
theorem t46165_ok : checkTreeNode 11 72 9 [1,0,5,7,2,8,4,6,0,3] [] [] t46165 = true := by
  decide +kernel
def t46164 : CertTree := (.conflictDup 0 2 3 5)
theorem t46164_ok : checkTreeNode 11 72 9 [1,8,5,7,2,0,4,6,0,3] [] [] t46164 = true := by
  decide +kernel
def t46163 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t46163_ok : checkTreeNode 11 72 9 [1,0,5,7,2,0,4,6,0,3] [8] [] t46163 = true := by
  decide +kernel
def t46162 : CertTree := (.branch false t79672 [(3,t79673),(5,t79674),(8,t79675)])
theorem t46162_ok : checkTreeNode 11 72 9 [1,7,5,0,2,0,4,6,0,3] [] [] t46162 = true := by
  dsimp only [t46162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79672_ok,t79673_ok,t79674_ok,t79675_ok]
  decide +kernel
def t46161 : CertTree := (.branch false t79668 [(1,t79669),(5,t79670),(7,t79671)])
theorem t46161_ok : checkTreeNode 11 72 9 [1,0,5,6,2,0,4,0,7,3] [] [] t46161 = true := by
  dsimp only [t46161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79668_ok,t79669_ok,t79670_ok,t79671_ok]
  decide +kernel
def t46160 : CertTree := (.conflictDup 1 3 8 10)
theorem t46160_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,4,0,8,3] [] [] t46160 = true := by
  decide +kernel
def t46159 : CertTree := (.conflictDup 0 3 6 8)
theorem t46159_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,4,8,0,3] [] [] t46159 = true := by
  decide +kernel
def t46158 : CertTree := (.conflictDup 0 3 5 7)
theorem t46158_ok : checkTreeNode 11 72 9 [1,6,5,0,2,8,4,0,0,3] [] [] t46158 = true := by
  decide +kernel
def t46157 : CertTree := (.dual 5 [(1,p 0xaaa4a0e3c73143188)] [])
theorem t46157_ok : checkTreeNode 11 72 9 [1,6,5,8,2,0,4,0,0,3] [] [] t46157 = true := by
  decide +kernel
def t46156 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t46156_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,4,0,0,3] [8] [] t46156 = true := by
  decide +kernel
def t46155 : CertTree := (.branch false t79664 [(2,t79665),(3,t79666),(5,t79667)])
theorem t46155_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,4,8,7,3] [] [] t46155 = true := by
  dsimp only [t46155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79664_ok,t79665_ok,t79666_ok,t79667_ok]
  decide +kernel
def t46154 : CertTree := (.conflictDup 4 6 8 10)
theorem t46154_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,4,0,7,3] [] [] t46154 = true := by
  decide +kernel
def t46153 : CertTree := (.conflictDup 3 5 8 10)
theorem t46153_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,4,0,7,3] [] [] t46153 = true := by
  decide +kernel
def t46152 : CertTree := (.branch false t79660 [(3,t79661),(5,t79662),(7,t79663)])
theorem t46152_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,4,0,7,3] [] [] t46152 = true := by
  dsimp only [t46152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79660_ok,t79661_ok,t79662_ok,t79663_ok]
  decide +kernel
def t46151 : CertTree := (.dual 10000 [(833,p 0x54a41c890628f2c518828c2),(417,p 0x54941c78e628b1c318818c2),(417,p 0x4c841c78e628b1c318818c2)] [])
theorem t46151_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,4,0,7,3] [8] [] t46151 = true := by
  decide +kernel
def t46150 : CertTree := (.conflictDup 6 8 8 10)
theorem t46150_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,4,7,8,3] [] [] t46150 = true := by
  decide +kernel
def t46149 : CertTree := (.branch false t79656 [(2,t79657),(3,t79658),(8,t79659)])
theorem t46149_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,4,7,0,3] [] [] t46149 = true := by
  dsimp only [t46149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79656_ok,t79657_ok,t79658_ok,t79659_ok]
  decide +kernel
def t46148 : CertTree := (.branch false t79652 [(2,t79653),(5,t79654),(8,t79655)])
theorem t46148_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,4,7,0,3] [] [] t46148 = true := by
  dsimp only [t46148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79652_ok,t79653_ok,t79654_ok,t79655_ok]
  decide +kernel
def t46147 : CertTree := (.branch false t79648 [(3,t79649),(5,t79650),(8,t79651)])
theorem t46147_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,4,7,0,3] [] [] t46147 = true := by
  dsimp only [t46147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79648_ok,t79649_ok,t79650_ok,t79651_ok]
  decide +kernel
def t46146 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t46146_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,4,7,0,3] [8] [] t46146 = true := by
  decide +kernel
def t46145 : CertTree := (.conflictDup 5 7 8 10)
theorem t46145_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,4,0,8,3] [] [] t46145 = true := by
  decide +kernel
def t46144 : CertTree := (.advance 4 6 t79647)
theorem t46144_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,4,8,0,3] [] [] t46144 = true := by
  dsimp only [t46144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79647_ok]
  decide +kernel
def t46143 : CertTree := (.dual 9998 [(526,p 0x555290714830a41442083c718838c2),(527,p 0x1544841c18c6),(1579,p 0x54842018c6),(526,p 0x264210)] [])
theorem t46143_ok : checkTreeNode 11 72 9 [1,5,0,8,2,7,4,0,0,3] [] [] t46143 = true := by
  decide +kernel
def t46142 : CertTree := (.conflictDup 1 3 4 7)
theorem t46142_ok : checkTreeNode 11 72 9 [1,5,8,0,2,7,4,0,0,3] [] [] t46142 = true := by
  decide +kernel
def t46141 : CertTree := (.dual 9999 [(833,p 0xaaa520e250610828f2c518828c2),(834,p 0x2a890838b1c318818c2)] [])
theorem t46141_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,4,0,0,3] [8] [] t46141 = true := by
  decide +kernel
def t46140 : CertTree := (.advance 3 5 t79646)
theorem t46140_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,4,0,8,3] [] [] t46140 = true := by
  dsimp only [t46140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79646_ok]
  decide +kernel
def t46139 : CertTree := (.advance 3 5 t79645)
theorem t46139_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,4,8,0,3] [] [] t46139 = true := by
  dsimp only [t46139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79645_ok]
  decide +kernel
def t46138 : CertTree := (.advance 3 5 t79644)
theorem t46138_ok : checkTreeNode 11 72 9 [1,5,0,7,2,8,4,0,0,3] [] [] t46138 = true := by
  dsimp only [t46138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79644_ok]
  decide +kernel
def t46137 : CertTree := (.dual 5 [(1,p 0xaaa4a0e3c73143188)] [])
theorem t46137_ok : checkTreeNode 11 72 9 [1,5,8,7,2,0,4,0,0,3] [] [] t46137 = true := by
  decide +kernel
def t46136 : CertTree := (.dual 9 [(1,p 0xaaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] [])
theorem t46136_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,4,0,0,3] [8] [] t46136 = true := by
  decide +kernel
def t46135 : CertTree := (.branch false t79640 [(3,t79641),(5,t79642),(7,t79643)])
theorem t46135_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,4,0,8,3] [] [] t46135 = true := by
  dsimp only [t46135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79640_ok,t79641_ok,t79642_ok,t79643_ok]
  decide +kernel
def t46134 : CertTree := (.conflictDup 1 3 6 8)
theorem t46134_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,4,8,0,3] [] [] t46134 = true := by
  decide +kernel
def t46133 : CertTree := (.conflictDup 1 3 5 7)
theorem t46133_ok : checkTreeNode 11 72 9 [1,5,7,0,2,8,4,0,0,3] [] [] t46133 = true := by
  decide +kernel
def t46132 : CertTree := (.dual 5 [(1,p 0xaaa4a0e3c73143188)] [])
theorem t46132_ok : checkTreeNode 11 72 9 [1,5,7,8,2,0,4,0,0,3] [] [] t46132 = true := by
  decide +kernel
def t46131 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t46131_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,4,0,0,3] [8] [] t46131 = true := by
  decide +kernel
def t45909 : CertTree := (.branch false t79353 [(1,t79354),(3,t79355),(5,t79356),(6,t79357)])
theorem t45909_ok : checkTreeNode 11 72 9 [1,0,6,0,2,0,0,5,3,4] [] [] t45909 = true := by
  dsimp only [t45909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79353_ok,t79354_ok,t79355_ok,t79356_ok,t79357_ok]
  decide +kernel
def t45908 : CertTree := (.branch false t79348 [(1,t79349),(2,t79350),(3,t79351),(7,t79352)])
theorem t45908_ok : checkTreeNode 11 72 9 [1,0,0,0,2,6,5,0,3,4] [] [] t45908 = true := by
  dsimp only [t45908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79348_ok,t79349_ok,t79350_ok,t79351_ok,t79352_ok]
  decide +kernel
def t45907 : CertTree := (.branch false t79343 [(1,t79344),(2,t79345),(5,t79346),(7,t79347)])
theorem t45907_ok : checkTreeNode 11 72 9 [1,0,0,6,2,0,5,0,3,4] [] [] t45907 = true := by
  dsimp only [t45907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79343_ok,t79344_ok,t79345_ok,t79346_ok,t79347_ok]
  decide +kernel
def t45906 : CertTree := (.dual 10000 [(2500,p 0x78e628b14830e1882)] [])
theorem t45906_ok : checkTreeNode 11 72 9 [1,0,6,0,2,0,5,8,3,4] [] [] t45906 = true := by
  decide +kernel
def t45905 : CertTree := (.branch false t79339 [(1,t79340),(3,t79341),(7,t79342)])
theorem t45905_ok : checkTreeNode 11 72 9 [1,0,6,0,2,8,5,0,3,4] [] [] t45905 = true := by
  dsimp only [t45905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79339_ok,t79340_ok,t79341_ok,t79342_ok]
  decide +kernel
def t45904 : CertTree := (.branch false t79335 [(1,t79336),(5,t79337),(7,t79338)])
theorem t45904_ok : checkTreeNode 11 72 9 [1,0,6,8,2,0,5,0,3,4] [] [] t45904 = true := by
  dsimp only [t45904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79335_ok,t79336_ok,t79337_ok,t79338_ok]
  decide +kernel
def t45903 : CertTree := (.advance 0 2 t79334)
theorem t45903_ok : checkTreeNode 11 72 9 [1,8,6,0,2,0,5,0,3,4] [] [] t45903 = true := by
  dsimp only [t45903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79334_ok]
  decide +kernel
def t45902 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x942078e628b14830e1882)] [])
theorem t45902_ok : checkTreeNode 11 72 9 [1,0,6,0,2,0,5,0,3,4] [8] [] t45902 = true := by
  decide +kernel
def t22916 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22916_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,4,7,6,3] [] [] t22916 = true := by
  decide +kernel
def t22915 : CertTree := (.conflictDup 4 6 8 10)
theorem t22915_ok : checkTreeNode 11 72 8 [1,0,5,0,2,7,4,0,6,3] [] [] t22915 = true := by
  decide +kernel
def t22914 : CertTree := (.conflictDup 3 5 8 10)
theorem t22914_ok : checkTreeNode 11 72 8 [1,0,5,7,2,0,4,0,6,3] [] [] t22914 = true := by
  decide +kernel
def t22913 : CertTree := (.advance 0 2 t46167)
theorem t22913_ok : checkTreeNode 11 72 8 [1,7,5,0,2,0,4,0,6,3] [] [] t22913 = true := by
  dsimp only [t22913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46167_ok]
  decide +kernel
def t22912 : CertTree := (.dual 4 [(1,p 0x54841c78e628b14830e1882)] [])
theorem t22912_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,4,0,6,3] [7] [] t22912 = true := by
  decide +kernel
def t22911 : CertTree := (.conflictDup 6 8 8 10)
theorem t22911_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,4,6,7,3] [] [] t22911 = true := by
  decide +kernel
def t22910 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t22910_ok : checkTreeNode 11 72 8 [1,0,5,0,2,7,4,6,0,3] [] [] t22910 = true := by
  decide +kernel
def t22909 : CertTree := (.branch false t46163 [(1,t46164),(5,t46165),(8,t46166)])
theorem t22909_ok : checkTreeNode 11 72 8 [1,0,5,7,2,0,4,6,0,3] [] [] t22909 = true := by
  dsimp only [t22909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46163_ok,t46164_ok,t46165_ok,t46166_ok]
  decide +kernel
def t22908 : CertTree := (.advance 0 2 t46162)
theorem t22908_ok : checkTreeNode 11 72 8 [1,7,5,0,2,0,4,6,0,3] [] [] t22908 = true := by
  dsimp only [t22908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46162_ok]
  decide +kernel
def t22907 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22907_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,4,6,0,3] [7] [] t22907 = true := by
  decide +kernel
def t22906 : CertTree := (.conflictDup 5 7 8 10)
theorem t22906_ok : checkTreeNode 11 72 8 [1,0,5,0,2,6,4,0,7,3] [] [] t22906 = true := by
  decide +kernel
def t22905 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t22905_ok : checkTreeNode 11 72 8 [1,0,5,0,2,6,4,7,0,3] [] [] t22905 = true := by
  decide +kernel
def t22904 : CertTree := (.conflictDup 2 4 4 7)
theorem t22904_ok : checkTreeNode 11 72 8 [1,0,5,7,2,6,4,0,0,3] [] [] t22904 = true := by
  decide +kernel
def t22903 : CertTree := (.conflictDup 1 3 4 7)
theorem t22903_ok : checkTreeNode 11 72 8 [1,7,5,0,2,6,4,0,0,3] [] [] t22903 = true := by
  decide +kernel
def t22902 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t22902_ok : checkTreeNode 11 72 8 [1,0,5,0,2,6,4,0,0,3] [7] [] t22902 = true := by
  decide +kernel
def t22901 : CertTree := (.advance 3 5 t46161)
theorem t22901_ok : checkTreeNode 11 72 8 [1,0,5,6,2,0,4,0,7,3] [] [] t22901 = true := by
  dsimp only [t22901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46161_ok]
  decide +kernel
def t22900 : CertTree := (.conflictDup 2 4 6 8)
theorem t22900_ok : checkTreeNode 11 72 8 [1,0,5,6,2,0,4,7,0,3] [] [] t22900 = true := by
  decide +kernel
def t22899 : CertTree := (.conflictDup 2 4 5 7)
theorem t22899_ok : checkTreeNode 11 72 8 [1,0,5,6,2,7,4,0,0,3] [] [] t22899 = true := by
  decide +kernel
def t22898 : CertTree := (.conflictDup 0 2 3 5)
theorem t22898_ok : checkTreeNode 11 72 8 [1,7,5,6,2,0,4,0,0,3] [] [] t22898 = true := by
  decide +kernel
def t22897 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t22897_ok : checkTreeNode 11 72 8 [1,0,5,6,2,0,4,0,0,3] [7] [] t22897 = true := by
  decide +kernel
def t22896 : CertTree := (.branch false t46156 [(3,t46157),(5,t46158),(7,t46159),(8,t46160)])
theorem t22896_ok : checkTreeNode 11 72 8 [1,6,5,0,2,0,4,0,0,3] [] [] t22896 = true := by
  dsimp only [t22896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46156_ok,t46157_ok,t46158_ok,t46159_ok,t46160_ok]
  decide +kernel
def t22895 : CertTree := (.branch false t46151 [(2,t46152),(3,t46153),(5,t46154),(7,t46155)])
theorem t22895_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,4,0,7,3] [] [] t22895 = true := by
  dsimp only [t22895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46151_ok,t46152_ok,t46153_ok,t46154_ok,t46155_ok]
  decide +kernel
def t22894 : CertTree := (.branch false t46146 [(2,t46147),(3,t46148),(5,t46149),(8,t46150)])
theorem t22894_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,4,7,0,3] [] [] t22894 = true := by
  dsimp only [t22894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46146_ok,t46147_ok,t46148_ok,t46149_ok,t46150_ok]
  decide +kernel
def t22893 : CertTree := (.branch false t46141 [(2,t46142),(3,t46143),(7,t46144),(8,t46145)])
theorem t22893_ok : checkTreeNode 11 72 8 [1,5,0,0,2,7,4,0,0,3] [] [] t22893 = true := by
  dsimp only [t22893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46141_ok,t46142_ok,t46143_ok,t46144_ok,t46145_ok]
  decide +kernel
def t22892 : CertTree := (.branch false t46136 [(2,t46137),(5,t46138),(7,t46139),(8,t46140)])
theorem t22892_ok : checkTreeNode 11 72 8 [1,5,0,7,2,0,4,0,0,3] [] [] t22892 = true := by
  dsimp only [t22892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46136_ok,t46137_ok,t46138_ok,t46139_ok,t46140_ok]
  decide +kernel
def t22891 : CertTree := (.branch false t46131 [(3,t46132),(5,t46133),(7,t46134),(8,t46135)])
theorem t22891_ok : checkTreeNode 11 72 8 [1,5,7,0,2,0,4,0,0,3] [] [] t22891 = true := by
  dsimp only [t22891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46131_ok,t46132_ok,t46133_ok,t46134_ok,t46135_ok]
  decide +kernel
def t22890 : CertTree := (.dual 10000 [(143,p 0x1554a41c990628f34518828c2),(286,p 0x1554a41c890628f34518828c2),(142,p 0x1554a41c890628f2c418820c2),(429,p 0x1554a41c88e628d2c418820c2),(571,p 0x1554841c78e628b1c318818c2)] [])
theorem t22890_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,4,0,0,3] [7] [] t22890 = true := by
  decide +kernel
def t22760 : CertTree := (.advance 7 9 t45909)
theorem t22760_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,0,5,3,4] [] [] t22760 = true := by
  dsimp only [t22760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45909_ok]
  decide +kernel
def t22759 : CertTree := (.advance 4 6 t45908)
theorem t22759_ok : checkTreeNode 11 72 8 [1,0,0,0,2,6,5,0,3,4] [] [] t22759 = true := by
  dsimp only [t22759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45908_ok]
  decide +kernel
def t22758 : CertTree := (.advance 3 5 t45907)
theorem t22758_ok : checkTreeNode 11 72 8 [1,0,0,6,2,0,5,0,3,4] [] [] t22758 = true := by
  dsimp only [t22758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45907_ok]
  decide +kernel
def t22757 : CertTree := (.branch false t45902 [(1,t45903),(3,t45904),(5,t45905),(7,t45906)])
theorem t22757_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,5,0,3,4] [] [] t22757 = true := by
  dsimp only [t22757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45902_ok,t45903_ok,t45904_ok,t45905_ok,t45906_ok]
  decide +kernel
def t8816 : CertTree := (.branch false t22912 [(1,t22913),(3,t22914),(5,t22915),(7,t22916)])
theorem t8816_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,4,0,6,3] [] [] t8816 = true := by
  dsimp only [t8816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22912_ok,t22913_ok,t22914_ok,t22915_ok,t22916_ok]
  decide +kernel
def t8815 : CertTree := (.branch false t22907 [(1,t22908),(3,t22909),(5,t22910),(8,t22911)])
theorem t8815_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,4,6,0,3] [] [] t8815 = true := by
  dsimp only [t8815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22907_ok,t22908_ok,t22909_ok,t22910_ok,t22911_ok]
  decide +kernel
def t8814 : CertTree := (.branch false t22902 [(1,t22903),(3,t22904),(7,t22905),(8,t22906)])
theorem t8814_ok : checkTreeNode 11 72 7 [1,0,5,0,2,6,4,0,0,3] [] [] t8814 = true := by
  dsimp only [t8814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22902_ok,t22903_ok,t22904_ok,t22905_ok,t22906_ok]
  decide +kernel
def t8813 : CertTree := (.branch false t22897 [(1,t22898),(5,t22899),(7,t22900),(8,t22901)])
theorem t8813_ok : checkTreeNode 11 72 7 [1,0,5,6,2,0,4,0,0,3] [] [] t8813 = true := by
  dsimp only [t8813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22897_ok,t22898_ok,t22899_ok,t22900_ok,t22901_ok]
  decide +kernel
def t8812 : CertTree := (.advance 0 2 t22896)
theorem t8812_ok : checkTreeNode 11 72 7 [1,6,5,0,2,0,4,0,0,3] [] [] t8812 = true := by
  dsimp only [t8812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22896_ok]
  decide +kernel
def t8811 : CertTree := (.dual 9998 [(217,p 0x1554a41c990628f1883162882),(1087,p 0x1554a41c88e628d1483122082),(435,p 0xa90840f18c50e1882)] [])
theorem t8811_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,4,0,0,3] [6] [] t8811 = true := by
  decide +kernel
def t8810 : CertTree := (.branch false t22890 [(2,t22891),(3,t22892),(5,t22893),(7,t22894),(8,t22895)])
theorem t8810_ok : checkTreeNode 11 72 7 [1,5,0,0,2,0,4,0,0,3] [] [] t8810 = true := by
  dsimp only [t8810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22890_ok,t22891_ok,t22892_ok,t22893_ok,t22894_ok,t22895_ok]
  decide +kernel
def t8771 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(833,p 0xf1cc51638a1082),(833,p 0x1638a1082)] [])
theorem t8771_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,6,5,3,4] [] [] t8771 = true := by
  decide +kernel
def t8770 : CertTree := (.conflictDup 4 6 7 9)
theorem t8770_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,0,5,3,4] [] [] t8770 = true := by
  decide +kernel
def t8769 : CertTree := (.conflictDup 3 5 7 9)
theorem t8769_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,0,5,3,4] [] [] t8769 = true := by
  decide +kernel
def t8768 : CertTree := (.advance 8 10 t22760)
theorem t8768_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,0,5,3,4] [] [] t8768 = true := by
  dsimp only [t8768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22760_ok]
  decide +kernel
def t8767 : CertTree := (.conflictDup 0 2 8 10)
theorem t8767_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,0,5,3,4] [] [] t8767 = true := by
  decide +kernel
def t8766 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t8766_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,0,5,3,4] [6] [] t8766 = true := by
  decide +kernel
def t8765 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(833,p 0xf1cc51638a1082),(833,p 0x1638a1082)] [])
theorem t8765_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,5,6,3,4] [] [] t8765 = true := by
  decide +kernel
def t8764 : CertTree := (.advance 8 10 t22759)
theorem t8764_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,5,0,3,4] [] [] t8764 = true := by
  dsimp only [t8764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22759_ok]
  decide +kernel
def t8763 : CertTree := (.advance 8 10 t22758)
theorem t8763_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,5,0,3,4] [] [] t8763 = true := by
  dsimp only [t8763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22758_ok]
  decide +kernel
def t8762 : CertTree := (.advance 8 10 t22757)
theorem t8762_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,5,0,3,4] [] [] t8762 = true := by
  dsimp only [t8762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22757_ok]
  decide +kernel
def t8761 : CertTree := (.conflictDup 0 2 8 10)
theorem t8761_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,5,0,3,4] [] [] t8761 = true := by
  decide +kernel
def t8760 : CertTree := (.dual 10000 [(333,p 0xa94839520c51e6962882),(1334,p 0xa92838f1cc51658e1882),(1000,p 0x318c10840a1082)] [])
theorem t8760_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,5,0,3,4] [6] [] t8760 = true := by
  decide +kernel
def t2665 : CertTree := (.branch false t8811 [(1,t8812),(3,t8813),(5,t8814),(7,t8815),(8,t8816)])
theorem t2665_ok : checkTreeNode 11 72 6 [1,0,5,0,2,0,4,0,0,3] [] [] t2665 = true := by
  dsimp only [t2665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8811_ok,t8812_ok,t8813_ok,t8814_ok,t8815_ok,t8816_ok]
  decide +kernel
def t2664 : CertTree := (.advance 0 2 t8810)
theorem t2664_ok : checkTreeNode 11 72 6 [1,5,0,0,2,0,4,0,0,3] [] [] t2664 = true := by
  dsimp only [t2664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8810_ok]
  decide +kernel
def t2663 : CertTree := (.dual 10002 [(1364,p 0x2aa9483911cc51a5922082),(454,p 0xa90840f18c51238a1082),(455,p 0x525218c60a1082)] [])
theorem t2663_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,4,0,0,3] [5] [] t2663 = true := by
  decide +kernel
def t2640 : CertTree := (.branch false t8766 [(1,t8767),(2,t8768),(3,t8769),(5,t8770),(6,t8771)])
theorem t2640_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,0,5,3,4] [] [] t2640 = true := by
  dsimp only [t2640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8766_ok,t8767_ok,t8768_ok,t8769_ok,t8770_ok,t8771_ok]
  decide +kernel
def t2639 : CertTree := (.branch false t8760 [(1,t8761),(2,t8762),(3,t8763),(5,t8764),(7,t8765)])
theorem t2639_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,5,0,3,4] [] [] t2639 = true := by
  dsimp only [t2639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8760_ok,t8761_ok,t8762_ok,t8763_ok,t8764_ok,t8765_ok]
  decide +kernel
end Pure11L72
