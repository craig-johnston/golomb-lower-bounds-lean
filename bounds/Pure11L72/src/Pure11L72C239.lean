import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203226 : CertTree := (.conflictDup 4 6 8 10)
theorem t203226_ok : checkTreeNode 11 72 13 [2,6,1,0,4,12,10,3,11,5] [] [] t203226 = true := by
  decide +kernel
def t203225 : CertTree := (.conflictDup 3 5 8 10)
theorem t203225_ok : checkTreeNode 11 72 13 [2,6,1,12,4,0,10,3,11,5] [] [] t203225 = true := by
  decide +kernel
def t203224 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203224_ok : checkTreeNode 11 72 13 [2,6,1,0,4,0,10,3,11,5] [12] [] t203224 = true := by
  decide +kernel
def t203223 : CertTree := (.conflictDup 4 6 7 9)
theorem t203223_ok : checkTreeNode 11 72 13 [2,6,1,0,4,11,10,3,12,5] [] [] t203223 = true := by
  decide +kernel
def t203222 : CertTree := (.conflictDup 2 4 6 8)
theorem t203222_ok : checkTreeNode 11 72 13 [2,6,1,12,4,11,10,3,0,5] [] [] t203222 = true := by
  decide +kernel
def t203221 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203221_ok : checkTreeNode 11 72 13 [2,6,1,0,4,11,10,3,0,5] [12] [] t203221 = true := by
  decide +kernel
def t203220 : CertTree := (.conflictDup 5 7 8 10)
theorem t203220_ok : checkTreeNode 11 72 13 [2,6,1,0,5,12,3,10,11,4] [] [] t203220 = true := by
  decide +kernel
def t203219 : CertTree := (.conflictDup 0 4 7 9)
theorem t203219_ok : checkTreeNode 11 72 13 [2,6,1,12,5,0,3,10,11,4] [] [] t203219 = true := by
  decide +kernel
def t203218 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203218_ok : checkTreeNode 11 72 13 [2,6,1,0,5,0,3,10,11,4] [12] [] t203218 = true := by
  decide +kernel
def t203217 : CertTree := (.conflictDup 4 6 8 10)
theorem t203217_ok : checkTreeNode 11 72 13 [2,6,1,0,5,11,3,10,12,4] [] [] t203217 = true := by
  decide +kernel
def t203216 : CertTree := (.conflictDup 2 4 6 8)
theorem t203216_ok : checkTreeNode 11 72 13 [2,6,1,12,5,11,3,10,0,4] [] [] t203216 = true := by
  decide +kernel
def t203215 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203215_ok : checkTreeNode 11 72 13 [2,6,1,0,5,11,3,10,0,4] [12] [] t203215 = true := by
  decide +kernel
def t177110 : CertTree := (.branch false t203224 [(3,t203225),(5,t203226)])
theorem t177110_ok : checkTreeNode 11 72 12 [2,6,1,0,4,0,10,3,11,5] [] [] t177110 = true := by
  dsimp only [t177110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203224_ok,t203225_ok,t203226_ok]
  decide +kernel
def t177109 : CertTree := (.branch false t203221 [(3,t203222),(8,t203223)])
theorem t177109_ok : checkTreeNode 11 72 12 [2,6,1,0,4,11,10,3,0,5] [] [] t177109 = true := by
  dsimp only [t177109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203221_ok,t203222_ok,t203223_ok]
  decide +kernel
def t177108 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t177108_ok : checkTreeNode 11 72 12 [2,6,1,11,4,0,10,3,0,5] [] [] t177108 = true := by
  decide +kernel
def t177107 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177107_ok : checkTreeNode 11 72 12 [2,6,1,0,4,0,10,3,0,5] [11] [] t177107 = true := by
  decide +kernel
def t177106 : CertTree := (.conflictDup 4 6 7 9)
theorem t177106_ok : checkTreeNode 11 72 12 [2,6,1,0,4,10,0,3,11,5] [] [] t177106 = true := by
  decide +kernel
def t177105 : CertTree := (.conflictDup 4 6 6 8)
theorem t177105_ok : checkTreeNode 11 72 12 [2,6,1,0,4,10,11,3,0,5] [] [] t177105 = true := by
  decide +kernel
def t177104 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177104_ok : checkTreeNode 11 72 12 [2,6,1,11,4,10,0,3,0,5] [] [] t177104 = true := by
  decide +kernel
def t177103 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177103_ok : checkTreeNode 11 72 12 [2,6,1,0,4,10,0,3,0,5] [11] [] t177103 = true := by
  decide +kernel
def t177102 : CertTree := (.conflictDup 6 8 8 10)
theorem t177102_ok : checkTreeNode 11 72 12 [2,6,1,0,5,0,3,11,10,4] [] [] t177102 = true := by
  decide +kernel
def t177101 : CertTree := (.conflictDup 5 7 8 10)
theorem t177101_ok : checkTreeNode 11 72 12 [2,6,1,0,5,11,3,0,10,4] [] [] t177101 = true := by
  decide +kernel
def t177100 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t177100_ok : checkTreeNode 11 72 12 [2,6,1,11,5,0,3,0,10,4] [] [] t177100 = true := by
  decide +kernel
def t177099 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t177099_ok : checkTreeNode 11 72 12 [2,6,1,0,5,0,3,0,10,4] [11] [] t177099 = true := by
  decide +kernel
def t177098 : CertTree := (.branch false t203218 [(3,t203219),(5,t203220)])
theorem t177098_ok : checkTreeNode 11 72 12 [2,6,1,0,5,0,3,10,11,4] [] [] t177098 = true := by
  dsimp only [t177098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203218_ok,t203219_ok,t203220_ok]
  decide +kernel
def t177097 : CertTree := (.branch false t203215 [(3,t203216),(8,t203217)])
theorem t177097_ok : checkTreeNode 11 72 12 [2,6,1,0,5,11,3,10,0,4] [] [] t177097 = true := by
  dsimp only [t177097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203215_ok,t203216_ok,t203217_ok]
  decide +kernel
def t177096 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t177096_ok : checkTreeNode 11 72 12 [2,6,1,11,5,0,3,10,0,4] [] [] t177096 = true := by
  decide +kernel
def t177095 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177095_ok : checkTreeNode 11 72 12 [2,6,1,0,5,0,3,10,0,4] [11] [] t177095 = true := by
  decide +kernel
def t142637 : CertTree := (.dual 2 [(1,p 0x44d18c5122106)] [])
theorem t142637_ok : checkTreeNode 11 72 11 [2,6,1,0,4,0,0,3,10,5] [] [] t142637 = true := by
  decide +kernel
def t142636 : CertTree := (.branch false t177107 [(3,t177108),(5,t177109),(8,t177110)])
theorem t142636_ok : checkTreeNode 11 72 11 [2,6,1,0,4,0,10,3,0,5] [] [] t142636 = true := by
  dsimp only [t142636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177107_ok,t177108_ok,t177109_ok,t177110_ok]
  decide +kernel
def t142635 : CertTree := (.branch false t177103 [(3,t177104),(6,t177105),(8,t177106)])
theorem t142635_ok : checkTreeNode 11 72 11 [2,6,1,0,4,10,0,3,0,5] [] [] t142635 = true := by
  dsimp only [t142635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177103_ok,t177104_ok,t177105_ok,t177106_ok]
  decide +kernel
def t142634 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t142634_ok : checkTreeNode 11 72 11 [2,6,1,10,4,0,0,3,0,5] [] [] t142634 = true := by
  decide +kernel
def t142633 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t142633_ok : checkTreeNode 11 72 11 [2,6,1,0,4,0,0,3,0,5] [10] [] t142633 = true := by
  decide +kernel
def t142632 : CertTree := (.dual 10000 [(385,p 0x1e39481ca3162882),(1153,p 0x1a314814a3122082)] [])
theorem t142632_ok : checkTreeNode 11 72 11 [2,0,1,6,0,8,3,10,5,4] [] [] t142632 = true := by
  decide +kernel
def t142631 : CertTree := (.dual 5001 [(682,p 0x2a520e2106122082),(227,p 0x21080e1882)] [])
theorem t142631_ok : checkTreeNode 11 72 11 [2,0,1,6,10,8,3,0,5,4] [] [] t142631 = true := by
  decide +kernel
def t142630 : CertTree := (.conflictDup 1 3 5 7)
theorem t142630_ok : checkTreeNode 11 72 11 [2,10,1,6,0,8,3,0,5,4] [] [] t142630 = true := by
  decide +kernel
def t142629 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142629_ok : checkTreeNode 11 72 11 [2,0,1,6,0,8,3,0,5,4] [10] [] t142629 = true := by
  decide +kernel
def t142628 : CertTree := (.branch false t177099 [(3,t177100),(5,t177101),(7,t177102)])
theorem t142628_ok : checkTreeNode 11 72 11 [2,6,1,0,5,0,3,0,10,4] [] [] t142628 = true := by
  dsimp only [t142628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177099_ok,t177100_ok,t177101_ok,t177102_ok]
  decide +kernel
def t142627 : CertTree := (.branch false t177095 [(3,t177096),(5,t177097),(8,t177098)])
theorem t142627_ok : checkTreeNode 11 72 11 [2,6,1,0,5,0,3,10,0,4] [] [] t142627 = true := by
  dsimp only [t142627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177095_ok,t177096_ok,t177097_ok,t177098_ok]
  decide +kernel
def t142626 : CertTree := (.dual 2 [(1,p 0x5512107122106)] [])
theorem t142626_ok : checkTreeNode 11 72 11 [2,6,1,0,5,10,3,0,0,4] [] [] t142626 = true := by
  decide +kernel
def t142625 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t142625_ok : checkTreeNode 11 72 11 [2,6,1,10,5,0,3,0,0,4] [] [] t142625 = true := by
  decide +kernel
def t142624 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t142624_ok : checkTreeNode 11 72 11 [2,6,1,0,5,0,3,0,0,4] [10] [] t142624 = true := by
  decide +kernel
def t103199 : CertTree := (.branch false t142633 [(3,t142634),(5,t142635),(6,t142636),(8,t142637)])
theorem t103199_ok : checkTreeNode 11 72 10 [2,6,1,0,4,0,0,3,0,5] [] [] t103199 = true := by
  dsimp only [t103199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142633_ok,t142634_ok,t142635_ok,t142636_ok,t142637_ok]
  decide +kernel
def t103198 : CertTree := (.conflictDup 6 8 8 10)
theorem t103198_ok : checkTreeNode 11 72 10 [2,0,1,0,4,6,9,3,5,7] [] [] t103198 = true := by
  decide +kernel
def t103197 : CertTree := (.conflictDup 2 4 4 6)
theorem t103197_ok : checkTreeNode 11 72 10 [2,0,1,9,4,6,0,3,5,7] [] [] t103197 = true := by
  decide +kernel
def t103196 : CertTree := (.conflictDup 0 3 8 10)
theorem t103196_ok : checkTreeNode 11 72 10 [2,9,1,0,4,6,0,3,5,7] [] [] t103196 = true := by
  decide +kernel
def t103195 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103195_ok : checkTreeNode 11 72 10 [2,0,1,0,4,6,0,3,5,7] [9] [] t103195 = true := by
  decide +kernel
def t103194 : CertTree := (.branch false t142629 [(1,t142630),(4,t142631),(7,t142632)])
theorem t103194_ok : checkTreeNode 11 72 10 [2,0,1,6,0,8,3,0,5,4] [] [] t103194 = true := by
  dsimp only [t103194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142629_ok,t142630_ok,t142631_ok,t142632_ok]
  decide +kernel
def t103193 : CertTree := (.conflictDup 4 7 7 9)
theorem t103193_ok : checkTreeNode 11 72 10 [2,0,1,0,7,5,3,9,6,4] [] [] t103193 = true := by
  decide +kernel
def t103192 : CertTree := (.conflictDup 2 4 8 10)
theorem t103192_ok : checkTreeNode 11 72 10 [2,0,1,9,7,5,3,0,6,4] [] [] t103192 = true := by
  decide +kernel
def t103191 : CertTree := (.conflictDup 1 3 8 10)
theorem t103191_ok : checkTreeNode 11 72 10 [2,9,1,0,7,5,3,0,6,4] [] [] t103191 = true := by
  decide +kernel
def t103190 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103190_ok : checkTreeNode 11 72 10 [2,0,1,0,7,5,3,0,6,4] [9] [] t103190 = true := by
  decide +kernel
def t103189 : CertTree := (.branch false t142624 [(3,t142625),(5,t142626),(7,t142627),(8,t142628)])
theorem t103189_ok : checkTreeNode 11 72 10 [2,6,1,0,5,0,3,0,0,4] [] [] t103189 = true := by
  dsimp only [t103189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142624_ok,t142625_ok,t142626_ok,t142627_ok,t142628_ok]
  decide +kernel
def t103188 : CertTree := (.conflictDup 6 8 8 10)
theorem t103188_ok : checkTreeNode 11 72 10 [2,0,1,5,0,7,3,9,8,4] [] [] t103188 = true := by
  decide +kernel
def t103187 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t103187_ok : checkTreeNode 11 72 10 [2,0,1,5,9,7,3,0,8,4] [] [] t103187 = true := by
  decide +kernel
def t103186 : CertTree := (.conflictDup 0 3 8 10)
theorem t103186_ok : checkTreeNode 11 72 10 [2,9,1,5,0,7,3,0,8,4] [] [] t103186 = true := by
  decide +kernel
def t103185 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103185_ok : checkTreeNode 11 72 10 [2,0,1,5,0,7,3,0,8,4] [9] [] t103185 = true := by
  decide +kernel
def t63985 : CertTree := (.advance 0 3 t103199)
theorem t63985_ok : checkTreeNode 11 72 9 [2,6,1,0,4,0,0,3,0,5] [] [] t63985 = true := by
  dsimp only [t63985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103199_ok]
  decide +kernel
def t63984 : CertTree := (.branch false t103195 [(1,t103196),(3,t103197),(6,t103198)])
theorem t63984_ok : checkTreeNode 11 72 9 [2,0,1,0,4,6,0,3,5,7] [] [] t63984 = true := by
  dsimp only [t63984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103195_ok,t103196_ok,t103197_ok,t103198_ok]
  decide +kernel
def t63983 : CertTree := (.conflictDup 5 7 8 10)
theorem t63983_ok : checkTreeNode 11 72 9 [2,0,1,0,4,5,8,3,7,6] [] [] t63983 = true := by
  decide +kernel
def t63982 : CertTree := (.conflictDup 2 5 8 10)
theorem t63982_ok : checkTreeNode 11 72 9 [2,0,1,8,4,5,0,3,7,6] [] [] t63982 = true := by
  decide +kernel
def t63981 : CertTree := (.conflictDup 0 2 7 9)
theorem t63981_ok : checkTreeNode 11 72 9 [2,8,1,0,4,5,0,3,7,6] [] [] t63981 = true := by
  decide +kernel
def t63980 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63980_ok : checkTreeNode 11 72 9 [2,0,1,0,4,5,0,3,7,6] [8] [] t63980 = true := by
  decide +kernel
def t63979 : CertTree := (.conflictDup 4 6 7 9)
theorem t63979_ok : checkTreeNode 11 72 9 [2,0,1,0,6,7,3,8,5,4] [] [] t63979 = true := by
  decide +kernel
def t63978 : CertTree := (.conflictDup 2 4 8 10)
theorem t63978_ok : checkTreeNode 11 72 9 [2,0,1,8,6,7,3,0,5,4] [] [] t63978 = true := by
  decide +kernel
def t63977 : CertTree := (.conflictDup 1 3 8 10)
theorem t63977_ok : checkTreeNode 11 72 9 [2,8,1,0,6,7,3,0,5,4] [] [] t63977 = true := by
  decide +kernel
def t63976 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t63976_ok : checkTreeNode 11 72 9 [2,0,1,0,6,7,3,0,5,4] [8] [] t63976 = true := by
  decide +kernel
def t63975 : CertTree := (.dual 6 [(1,p 0x89e314814a3122082)] [])
theorem t63975_ok : checkTreeNode 11 72 9 [2,0,1,6,0,0,3,8,5,4] [] [] t63975 = true := by
  decide +kernel
def t63974 : CertTree := (.advance 8 10 t103194)
theorem t63974_ok : checkTreeNode 11 72 9 [2,0,1,6,0,8,3,0,5,4] [] [] t63974 = true := by
  dsimp only [t63974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103194_ok]
  decide +kernel
def t63973 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t63973_ok : checkTreeNode 11 72 9 [2,0,1,6,8,0,3,0,5,4] [] [] t63973 = true := by
  decide +kernel
def t63972 : CertTree := (.conflictDup 1 3 8 10)
theorem t63972_ok : checkTreeNode 11 72 9 [2,8,1,6,0,0,3,0,5,4] [] [] t63972 = true := by
  decide +kernel
def t63971 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t63971_ok : checkTreeNode 11 72 9 [2,0,1,6,0,0,3,0,5,4] [8] [] t63971 = true := by
  decide +kernel
def t63970 : CertTree := (.branch false t103190 [(1,t103191),(3,t103192),(7,t103193)])
theorem t63970_ok : checkTreeNode 11 72 9 [2,0,1,0,7,5,3,0,6,4] [] [] t63970 = true := by
  dsimp only [t63970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103190_ok,t103191_ok,t103192_ok,t103193_ok]
  decide +kernel
def t63969 : CertTree := (.advance 0 3 t103189)
theorem t63969_ok : checkTreeNode 11 72 9 [2,6,1,0,5,0,3,0,0,4] [] [] t63969 = true := by
  dsimp only [t63969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103189_ok]
  decide +kernel
def t63968 : CertTree := (.conflictDup 6 8 8 10)
theorem t63968_ok : checkTreeNode 11 72 9 [2,0,1,5,0,0,3,8,7,4] [] [] t63968 = true := by
  decide +kernel
def t63967 : CertTree := (.conflictDup 5 7 8 10)
theorem t63967_ok : checkTreeNode 11 72 9 [2,0,1,5,0,8,3,0,7,4] [] [] t63967 = true := by
  decide +kernel
def t63966 : CertTree := (.dual 10002 [(417,p 0x2a520e44731439881cc3162882),(972,p 0x15290722398a18c4122082),(139,p 0x890838f18c5122082)] [])
theorem t63966_ok : checkTreeNode 11 72 9 [2,0,1,5,8,0,3,0,7,4] [] [] t63966 = true := by
  decide +kernel
def t63965 : CertTree := (.conflictDup 0 3 8 10)
theorem t63965_ok : checkTreeNode 11 72 9 [2,8,1,5,0,0,3,0,7,4] [] [] t63965 = true := by
  decide +kernel
def t63964 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t63964_ok : checkTreeNode 11 72 9 [2,0,1,5,0,0,3,0,7,4] [8] [] t63964 = true := by
  decide +kernel
def t63963 : CertTree := (.branch false t103185 [(1,t103186),(4,t103187),(7,t103188)])
theorem t63963_ok : checkTreeNode 11 72 9 [2,0,1,5,0,7,3,0,8,4] [] [] t63963 = true := by
  dsimp only [t63963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103185_ok,t103186_ok,t103187_ok,t103188_ok]
  decide +kernel
def t63962 : CertTree := (.dual 9999 [(385,p 0x54a4a0524e292622394818a3162882),(384,p 0x54a4a0524e29261e314818a3122082),(769,p 0x2a525025271a294814a3122082)] [])
theorem t63962_ok : checkTreeNode 11 72 9 [2,0,1,5,0,7,3,8,0,4] [] [] t63962 = true := by
  decide +kernel
def t63961 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t63961_ok : checkTreeNode 11 72 9 [2,0,1,5,8,7,3,0,0,4] [] [] t63961 = true := by
  decide +kernel
def t63960 : CertTree := (.conflictDup 0 2 5 7)
theorem t63960_ok : checkTreeNode 11 72 9 [2,8,1,5,0,7,3,0,0,4] [] [] t63960 = true := by
  decide +kernel
def t63959 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t63959_ok : checkTreeNode 11 72 9 [2,0,1,5,0,7,3,0,0,4] [8] [] t63959 = true := by
  decide +kernel
def t32853 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32853_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,7,3,6,5] [] [] t32853 = true := by
  decide +kernel
def t32852 : CertTree := (.conflictDup 4 6 8 10)
theorem t32852_ok : checkTreeNode 11 72 8 [2,0,1,0,4,7,0,3,6,5] [] [] t32852 = true := by
  decide +kernel
def t32851 : CertTree := (.conflictDup 3 5 8 10)
theorem t32851_ok : checkTreeNode 11 72 8 [2,0,1,7,4,0,0,3,6,5] [] [] t32851 = true := by
  decide +kernel
def t32850 : CertTree := (.conflictDup 0 2 7 9)
theorem t32850_ok : checkTreeNode 11 72 8 [2,7,1,0,4,0,0,3,6,5] [] [] t32850 = true := by
  decide +kernel
def t32849 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32849_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,0,3,6,5] [7] [] t32849 = true := by
  decide +kernel
def t32848 : CertTree := (.conflictDup 4 6 7 9)
theorem t32848_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,0,3,7,5] [] [] t32848 = true := by
  decide +kernel
def t32847 : CertTree := (.conflictDup 4 6 6 8)
theorem t32847_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,7,3,0,5] [] [] t32847 = true := by
  decide +kernel
def t32846 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t32846_ok : checkTreeNode 11 72 8 [2,0,1,7,4,6,0,3,0,5] [] [] t32846 = true := by
  decide +kernel
def t32845 : CertTree := (.conflictDup 0 3 4 6)
theorem t32845_ok : checkTreeNode 11 72 8 [2,7,1,0,4,6,0,3,0,5] [] [] t32845 = true := by
  decide +kernel
def t32844 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t32844_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,0,3,0,5] [7] [] t32844 = true := by
  decide +kernel
def t32843 : CertTree := (.advance 0 2 t63985)
theorem t32843_ok : checkTreeNode 11 72 8 [2,6,1,0,4,0,0,3,0,5] [] [] t32843 = true := by
  dsimp only [t32843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63985_ok]
  decide +kernel
def t32842 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32842_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,7,3,5,6] [] [] t32842 = true := by
  decide +kernel
def t32841 : CertTree := (.conflictDup 4 6 8 10)
theorem t32841_ok : checkTreeNode 11 72 8 [2,0,1,0,4,7,0,3,5,6] [] [] t32841 = true := by
  decide +kernel
def t32840 : CertTree := (.conflictDup 3 5 8 10)
theorem t32840_ok : checkTreeNode 11 72 8 [2,0,1,7,4,0,0,3,5,6] [] [] t32840 = true := by
  decide +kernel
def t32839 : CertTree := (.conflictDup 1 3 7 9)
theorem t32839_ok : checkTreeNode 11 72 8 [2,7,1,0,4,0,0,3,5,6] [] [] t32839 = true := by
  decide +kernel
def t32838 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t32838_ok : checkTreeNode 11 72 8 [2,0,1,0,4,0,0,3,5,6] [7] [] t32838 = true := by
  decide +kernel
def t32837 : CertTree := (.advance 7 9 t63984)
theorem t32837_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,0,3,5,7] [] [] t32837 = true := by
  dsimp only [t32837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63984_ok]
  decide +kernel
def t32836 : CertTree := (.conflictDup 4 6 6 8)
theorem t32836_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,7,3,5,0] [] [] t32836 = true := by
  decide +kernel
def t32835 : CertTree := (.conflictDup 2 4 7 9)
theorem t32835_ok : checkTreeNode 11 72 8 [2,0,1,7,4,6,0,3,5,0] [] [] t32835 = true := by
  decide +kernel
def t32834 : CertTree := (.conflictDup 1 3 7 9)
theorem t32834_ok : checkTreeNode 11 72 8 [2,7,1,0,4,6,0,3,5,0] [] [] t32834 = true := by
  decide +kernel
def t32833 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t32833_ok : checkTreeNode 11 72 8 [2,0,1,0,4,6,0,3,5,0] [7] [] t32833 = true := by
  decide +kernel
def t32832 : CertTree := (.branch false t63980 [(1,t63981),(3,t63982),(6,t63983)])
theorem t32832_ok : checkTreeNode 11 72 8 [2,0,1,0,4,5,0,3,7,6] [] [] t32832 = true := by
  dsimp only [t32832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63980_ok,t63981_ok,t63982_ok,t63983_ok]
  decide +kernel
def t32831 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t32831_ok : checkTreeNode 11 72 8 [2,0,1,0,4,5,7,3,0,6] [] [] t32831 = true := by
  decide +kernel
def t32830 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t32830_ok : checkTreeNode 11 72 8 [2,0,1,7,4,5,0,3,0,6] [] [] t32830 = true := by
  decide +kernel
def t32829 : CertTree := (.conflictDup 0 2 4 6)
theorem t32829_ok : checkTreeNode 11 72 8 [2,7,1,0,4,5,0,3,0,6] [] [] t32829 = true := by
  decide +kernel
def t32828 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t32828_ok : checkTreeNode 11 72 8 [2,0,1,0,4,5,0,3,0,6] [7] [] t32828 = true := by
  decide +kernel
def t32827 : CertTree := (.dual 20 [(4,p 0x88e628b14830e1882),(1,p 0xb14830e1882)] [])
theorem t32827_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,3,7,5,4] [] [] t32827 = true := by
  decide +kernel
def t32826 : CertTree := (.branch false t63976 [(1,t63977),(3,t63978),(7,t63979)])
theorem t32826_ok : checkTreeNode 11 72 8 [2,0,1,0,6,7,3,0,5,4] [] [] t32826 = true := by
  dsimp only [t32826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63976_ok,t63977_ok,t63978_ok,t63979_ok]
  decide +kernel
def t32825 : CertTree := (.dual 10002 [(476,p 0x2a520e4c831439881cc3162882),(238,p 0x2a520e3c731439881cc3162882),(715,p 0xa94838f1cc5122082)] [])
theorem t32825_ok : checkTreeNode 11 72 8 [2,0,1,7,6,0,3,0,5,4] [] [] t32825 = true := by
  decide +kernel
def t32824 : CertTree := (.conflictDup 0 2 8 10)
theorem t32824_ok : checkTreeNode 11 72 8 [2,7,1,0,6,0,3,0,5,4] [] [] t32824 = true := by
  decide +kernel
def t32823 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32823_ok : checkTreeNode 11 72 8 [2,0,1,0,6,0,3,0,5,4] [7] [] t32823 = true := by
  decide +kernel
def t32822 : CertTree := (.branch false t63971 [(1,t63972),(4,t63973),(5,t63974),(7,t63975)])
theorem t32822_ok : checkTreeNode 11 72 8 [2,0,1,6,0,0,3,0,5,4] [] [] t32822 = true := by
  dsimp only [t32822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63971_ok,t63972_ok,t63973_ok,t63974_ok,t63975_ok]
  decide +kernel
def t32821 : CertTree := (.conflictDup 6 8 8 10)
theorem t32821_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,3,7,6,4] [] [] t32821 = true := by
  decide +kernel
def t32820 : CertTree := (.advance 5 7 t63970)
theorem t32820_ok : checkTreeNode 11 72 8 [2,0,1,0,7,5,3,0,6,4] [] [] t32820 = true := by
  dsimp only [t32820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63970_ok]
  decide +kernel
def t32819 : CertTree := (.conflictDup 2 4 5 7)
theorem t32819_ok : checkTreeNode 11 72 8 [2,0,1,7,0,5,3,0,6,4] [] [] t32819 = true := by
  decide +kernel
def t32818 : CertTree := (.conflictDup 0 3 8 10)
theorem t32818_ok : checkTreeNode 11 72 8 [2,7,1,0,0,5,3,0,6,4] [] [] t32818 = true := by
  decide +kernel
def t32817 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t32817_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,3,0,6,4] [7] [] t32817 = true := by
  decide +kernel
def t32816 : CertTree := (.conflictDup 4 6 8 10)
theorem t32816_ok : checkTreeNode 11 72 8 [2,0,1,0,6,5,3,0,7,4] [] [] t32816 = true := by
  decide +kernel
def t32815 : CertTree := (.dual 40 [(1,p 0x54a4a0524e292614929120831a3082),(6,p 0x15292812938b14830e1882)] [])
theorem t32815_ok : checkTreeNode 11 72 8 [2,0,1,0,6,5,3,7,0,4] [] [] t32815 = true := by
  decide +kernel
def t32814 : CertTree := (.conflictDup 2 4 5 7)
theorem t32814_ok : checkTreeNode 11 72 8 [2,0,1,7,6,5,3,0,0,4] [] [] t32814 = true := by
  decide +kernel
def t32813 : CertTree := (.conflictDup 1 3 5 7)
theorem t32813_ok : checkTreeNode 11 72 8 [2,7,1,0,6,5,3,0,0,4] [] [] t32813 = true := by
  decide +kernel
def t32812 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t32812_ok : checkTreeNode 11 72 8 [2,0,1,0,6,5,3,0,0,4] [7] [] t32812 = true := by
  decide +kernel
def t32811 : CertTree := (.conflictDup 6 8 8 10)
theorem t32811_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,3,7,6,4] [] [] t32811 = true := by
  decide +kernel
def t32810 : CertTree := (.conflictDup 5 7 8 10)
theorem t32810_ok : checkTreeNode 11 72 8 [2,0,1,0,5,7,3,0,6,4] [] [] t32810 = true := by
  decide +kernel
def t32809 : CertTree := (.dual 9999 [(385,p 0x2a520e44731439881cc3162882),(769,p 0x15290722398a18c4122082),(384,p 0x1525071e398a18c4122082)] [])
theorem t32809_ok : checkTreeNode 11 72 8 [2,0,1,7,5,0,3,0,6,4] [] [] t32809 = true := by
  decide +kernel
def t32808 : CertTree := (.conflictDup 0 3 8 10)
theorem t32808_ok : checkTreeNode 11 72 8 [2,7,1,0,5,0,3,0,6,4] [] [] t32808 = true := by
  decide +kernel
def t32807 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t32807_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,3,0,6,4] [7] [] t32807 = true := by
  decide +kernel
def t32806 : CertTree := (.conflictDup 4 6 8 10)
theorem t32806_ok : checkTreeNode 11 72 8 [2,0,1,0,5,6,3,0,7,4] [] [] t32806 = true := by
  decide +kernel
def t32805 : CertTree := (.dual 40 [(1,p 0x54a4a0524e292614929120831a3082),(6,p 0x15292812938b14830e1882)] [])
theorem t32805_ok : checkTreeNode 11 72 8 [2,0,1,0,5,6,3,7,0,4] [] [] t32805 = true := by
  decide +kernel
def t32804 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t32804_ok : checkTreeNode 11 72 8 [2,0,1,7,5,6,3,0,0,4] [] [] t32804 = true := by
  decide +kernel
def t32803 : CertTree := (.conflictDup 0 2 5 7)
theorem t32803_ok : checkTreeNode 11 72 8 [2,7,1,0,5,6,3,0,0,4] [] [] t32803 = true := by
  decide +kernel
def t32802 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t32802_ok : checkTreeNode 11 72 8 [2,0,1,0,5,6,3,0,0,4] [7] [] t32802 = true := by
  decide +kernel
def t32801 : CertTree := (.advance 0 2 t63969)
theorem t32801_ok : checkTreeNode 11 72 8 [2,6,1,0,5,0,3,0,0,4] [] [] t32801 = true := by
  dsimp only [t32801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63969_ok]
  decide +kernel
def t32800 : CertTree := (.branch false t63964 [(1,t63965),(4,t63966),(5,t63967),(7,t63968)])
theorem t32800_ok : checkTreeNode 11 72 8 [2,0,1,5,0,0,3,0,7,4] [] [] t32800 = true := by
  dsimp only [t32800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63964_ok,t63965_ok,t63966_ok,t63967_ok,t63968_ok]
  decide +kernel
def t32799 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t32799_ok : checkTreeNode 11 72 8 [2,0,1,5,0,0,3,7,0,4] [] [] t32799 = true := by
  decide +kernel
def t32798 : CertTree := (.branch false t63959 [(1,t63960),(4,t63961),(7,t63962),(8,t63963)])
theorem t32798_ok : checkTreeNode 11 72 8 [2,0,1,5,0,7,3,0,0,4] [] [] t32798 = true := by
  dsimp only [t32798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63959_ok,t63960_ok,t63961_ok,t63962_ok,t63963_ok]
  decide +kernel
def t32797 : CertTree := (.dual 9999 [(385,p 0xaaa520e44731439881cc3162882),(769,p 0x555290722398a18c4122082),(384,p 0x55525071e398a18c4122082)] [])
theorem t32797_ok : checkTreeNode 11 72 8 [2,0,1,5,7,0,3,0,0,4] [] [] t32797 = true := by
  decide +kernel
def t32796 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t32796_ok : checkTreeNode 11 72 8 [2,7,1,5,0,0,3,0,0,4] [] [] t32796 = true := by
  decide +kernel
def t32795 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t32795_ok : checkTreeNode 11 72 8 [2,0,1,5,0,0,3,0,0,4] [7] [] t32795 = true := by
  decide +kernel
def t14071 : CertTree := (.branch false t32849 [(1,t32850),(3,t32851),(5,t32852),(6,t32853)])
theorem t14071_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,0,3,6,5] [] [] t14071 = true := by
  dsimp only [t14071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32849_ok,t32850_ok,t32851_ok,t32852_ok,t32853_ok]
  decide +kernel
def t14070 : CertTree := (.dual 10002 [(833,p 0xa94940a49c890628b1483162882),(834,p 0xa94940a49c890628b14830e1882)] [])
theorem t14070_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,6,3,0,5] [] [] t14070 = true := by
  decide +kernel
def t14069 : CertTree := (.branch false t32844 [(1,t32845),(3,t32846),(6,t32847),(8,t32848)])
theorem t14069_ok : checkTreeNode 11 72 7 [2,0,1,0,4,6,0,3,0,5] [] [] t14069 = true := by
  dsimp only [t14069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32844_ok,t32845_ok,t32846_ok,t32847_ok,t32848_ok]
  decide +kernel
def t14068 : CertTree := (.dual 40 [(2,p 0xa949415548314398818c3162882),(3,p 0xa9494153c7314318818c3162882),(6,p 0x4a52)] [])
theorem t14068_ok : checkTreeNode 11 72 7 [2,0,1,6,4,0,0,3,0,5] [] [] t14068 = true := by
  decide +kernel
def t14067 : CertTree := (.advance 1 3 t32843)
theorem t14067_ok : checkTreeNode 11 72 7 [2,6,1,0,4,0,0,3,0,5] [] [] t14067 = true := by
  dsimp only [t14067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32843_ok]
  decide +kernel
def t14066 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14066_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,0,3,0,5] [6] [] t14066 = true := by
  decide +kernel
def t14065 : CertTree := (.branch false t32838 [(1,t32839),(3,t32840),(5,t32841),(6,t32842)])
theorem t14065_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,0,3,5,6] [] [] t14065 = true := by
  dsimp only [t14065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32838_ok,t32839_ok,t32840_ok,t32841_ok,t32842_ok]
  decide +kernel
def t14064 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t14064_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,6,3,5,0] [] [] t14064 = true := by
  decide +kernel
def t14063 : CertTree := (.branch false t32833 [(1,t32834),(3,t32835),(6,t32836),(9,t32837)])
theorem t14063_ok : checkTreeNode 11 72 7 [2,0,1,0,4,6,0,3,5,0] [] [] t14063 = true := by
  dsimp only [t14063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32833_ok,t32834_ok,t32835_ok,t32836_ok,t32837_ok]
  decide +kernel
def t14062 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398818c3162882),(2,p 0xa94a48a520aa2398a18c4122082),(2,p 0x54a52452903cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t14062_ok : checkTreeNode 11 72 7 [2,0,1,6,4,0,0,3,5,0] [] [] t14062 = true := by
  decide +kernel
def t14061 : CertTree := (.conflictDup 0 2 7 9)
theorem t14061_ok : checkTreeNode 11 72 7 [2,6,1,0,4,0,0,3,5,0] [] [] t14061 = true := by
  decide +kernel
def t14060 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t14060_ok : checkTreeNode 11 72 7 [2,0,1,0,4,0,0,3,5,0] [6] [] t14060 = true := by
  decide +kernel
def t14059 : CertTree := (.branch false t32828 [(1,t32829),(3,t32830),(6,t32831),(8,t32832)])
theorem t14059_ok : checkTreeNode 11 72 7 [2,0,1,0,4,5,0,3,0,6] [] [] t14059 = true := by
  dsimp only [t14059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32828_ok,t32829_ok,t32830_ok,t32831_ok,t32832_ok]
  decide +kernel
def t14058 : CertTree := (.conflictDup 4 6 7 9)
theorem t14058_ok : checkTreeNode 11 72 7 [2,0,1,0,4,5,0,3,6,0] [] [] t14058 = true := by
  decide +kernel
def t14057 : CertTree := (.conflictDup 4 6 6 8)
theorem t14057_ok : checkTreeNode 11 72 7 [2,0,1,0,4,5,6,3,0,0] [] [] t14057 = true := by
  decide +kernel
def t14056 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t14056_ok : checkTreeNode 11 72 7 [2,0,1,6,4,5,0,3,0,0] [] [] t14056 = true := by
  decide +kernel
def t14055 : CertTree := (.conflictDup 0 3 4 6)
theorem t14055_ok : checkTreeNode 11 72 7 [2,6,1,0,4,5,0,3,0,0] [] [] t14055 = true := by
  decide +kernel
def t14054 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t14054_ok : checkTreeNode 11 72 7 [2,0,1,0,4,5,0,3,0,0] [6] [] t14054 = true := by
  decide +kernel
def t14053 : CertTree := (.conflictDup 6 8 8 10)
theorem t14053_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,3,6,5,4] [] [] t14053 = true := by
  decide +kernel
def t14052 : CertTree := (.conflictDup 5 7 8 10)
theorem t14052_ok : checkTreeNode 11 72 7 [2,0,1,0,0,6,3,0,5,4] [] [] t14052 = true := by
  decide +kernel
def t14051 : CertTree := (.branch false t32823 [(1,t32824),(3,t32825),(5,t32826),(7,t32827)])
theorem t14051_ok : checkTreeNode 11 72 7 [2,0,1,0,6,0,3,0,5,4] [] [] t14051 = true := by
  dsimp only [t14051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32823_ok,t32824_ok,t32825_ok,t32826_ok,t32827_ok]
  decide +kernel
def t14050 : CertTree := (.advance 2 4 t32822)
theorem t14050_ok : checkTreeNode 11 72 7 [2,0,1,6,0,0,3,0,5,4] [] [] t14050 = true := by
  dsimp only [t14050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32822_ok]
  decide +kernel
def t14049 : CertTree := (.conflictDup 0 3 8 10)
theorem t14049_ok : checkTreeNode 11 72 7 [2,6,1,0,0,0,3,0,5,4] [] [] t14049 = true := by
  decide +kernel
def t14048 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14048_ok : checkTreeNode 11 72 7 [2,0,1,0,0,0,3,0,5,4] [6] [] t14048 = true := by
  decide +kernel
def t14047 : CertTree := (.branch false t32817 [(1,t32818),(3,t32819),(4,t32820),(7,t32821)])
theorem t14047_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,3,0,6,4] [] [] t14047 = true := by
  dsimp only [t14047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32817_ok,t32818_ok,t32819_ok,t32820_ok,t32821_ok]
  decide +kernel
def t14046 : CertTree := (.dual 10003 [(541,p 0xa94940a49c524c44f1883162882),(405,p 0xa94940a49c524c44b1483122082),(811,p 0x2a4a5034910830e1882)] [])
theorem t14046_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,3,6,0,4] [] [] t14046 = true := by
  decide +kernel
def t14045 : CertTree := (.branch false t32812 [(1,t32813),(3,t32814),(7,t32815),(8,t32816)])
theorem t14045_ok : checkTreeNode 11 72 7 [2,0,1,0,6,5,3,0,0,4] [] [] t14045 = true := by
  dsimp only [t14045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32812_ok,t32813_ok,t32814_ok,t32815_ok,t32816_ok]
  decide +kernel
def t14044 : CertTree := (.dual 10004 [(385,p 0xaaa520e29061e39481ca3162882),(641,p 0xaaa520e29061e39481ca3122082),(769,p 0x1521080e1882),(256,p 0x4a52)] [])
theorem t14044_ok : checkTreeNode 11 72 7 [2,0,1,6,0,5,3,0,0,4] [] [] t14044 = true := by
  decide +kernel
def t14043 : CertTree := (.conflictDup 0 2 5 7)
theorem t14043_ok : checkTreeNode 11 72 7 [2,6,1,0,0,5,3,0,0,4] [] [] t14043 = true := by
  decide +kernel
def t14042 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t14042_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,3,0,0,4] [6] [] t14042 = true := by
  decide +kernel
def t14041 : CertTree := (.branch false t32807 [(1,t32808),(3,t32809),(5,t32810),(7,t32811)])
theorem t14041_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,3,0,6,4] [] [] t14041 = true := by
  dsimp only [t14041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32807_ok,t32808_ok,t32809_ok,t32810_ok,t32811_ok]
  decide +kernel
def t14040 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483122082)] [])
theorem t14040_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,3,6,0,4] [] [] t14040 = true := by
  decide +kernel
def t14039 : CertTree := (.branch false t32802 [(1,t32803),(3,t32804),(7,t32805),(8,t32806)])
theorem t14039_ok : checkTreeNode 11 72 7 [2,0,1,0,5,6,3,0,0,4] [] [] t14039 = true := by
  dsimp only [t14039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32802_ok,t32803_ok,t32804_ok,t32805_ok,t32806_ok]
  decide +kernel
def t14038 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882),(2,p 0x4a52)] [])
theorem t14038_ok : checkTreeNode 11 72 7 [2,0,1,6,5,0,3,0,0,4] [] [] t14038 = true := by
  decide +kernel
def t14037 : CertTree := (.advance 1 3 t32801)
theorem t14037_ok : checkTreeNode 11 72 7 [2,6,1,0,5,0,3,0,0,4] [] [] t14037 = true := by
  dsimp only [t14037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32801_ok]
  decide +kernel
def t14036 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t14036_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,3,0,0,4] [6] [] t14036 = true := by
  decide +kernel
def t14035 : CertTree := (.branch false t32795 [(1,t32796),(4,t32797),(5,t32798),(7,t32799),(8,t32800)])
theorem t14035_ok : checkTreeNode 11 72 7 [2,0,1,5,0,0,3,0,0,4] [] [] t14035 = true := by
  dsimp only [t14035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32795_ok,t32796_ok,t32797_ok,t32798_ok,t32799_ok,t32800_ok]
  decide +kernel
def t4617 : CertTree := (.branch false t14066 [(1,t14067),(3,t14068),(5,t14069),(6,t14070),(8,t14071)])
theorem t4617_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,0,3,0,5] [] [] t4617 = true := by
  dsimp only [t4617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14066_ok,t14067_ok,t14068_ok,t14069_ok,t14070_ok,t14071_ok]
  decide +kernel
def t4616 : CertTree := (.branch false t14060 [(1,t14061),(3,t14062),(5,t14063),(6,t14064),(9,t14065)])
theorem t4616_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,0,3,5,0] [] [] t4616 = true := by
  dsimp only [t4616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14060_ok,t14061_ok,t14062_ok,t14063_ok,t14064_ok,t14065_ok]
  decide +kernel
def t4615 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t4615_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,5,3,0,0] [] [] t4615 = true := by
  decide +kernel
def t4614 : CertTree := (.branch false t14054 [(1,t14055),(3,t14056),(6,t14057),(8,t14058),(9,t14059)])
theorem t4614_ok : checkTreeNode 11 72 6 [2,0,1,0,4,5,0,3,0,0] [] [] t4614 = true := by
  dsimp only [t4614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14054_ok,t14055_ok,t14056_ok,t14057_ok,t14058_ok,t14059_ok]
  decide +kernel
def t4613 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398818c3162882),(2,p 0x1554a4a0aa2398a18c4122082),(2,p 0xaaa52503cf18c50e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t4613_ok : checkTreeNode 11 72 6 [2,0,1,5,4,0,0,3,0,0] [] [] t4613 = true := by
  decide +kernel
def t4612 : CertTree := (.dual 10002 [(483,p 0x2aa9494154c831468c41862083102),(827,p 0x2aa9494113c631458841842082102),(69,p 0x2a99294113463142108),(1518,p 0x553252822318c),(69,p 0x154c94a0318c),(3931,p 0x5294)] [])
theorem t4612_ok : checkTreeNode 11 72 6 [2,5,1,0,4,0,0,3,0,0] [] [] t4612 = true := by
  decide +kernel
def t4611 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t4611_ok : checkTreeNode 11 72 6 [2,0,1,0,4,0,0,3,0,0] [5] [] t4611 = true := by
  decide +kernel
def t4610 : CertTree := (.branch false t14048 [(1,t14049),(3,t14050),(4,t14051),(5,t14052),(7,t14053)])
theorem t4610_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,3,0,5,4] [] [] t4610 = true := by
  dsimp only [t4610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14048_ok,t14049_ok,t14050_ok,t14051_ok,t14052_ok,t14053_ok]
  decide +kernel
def t4609 : CertTree := (.dual 6 [(1,p 0x15292814939144b1483122082)] [])
theorem t4609_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,3,5,0,4] [] [] t4609 = true := by
  decide +kernel
def t4608 : CertTree := (.branch false t14042 [(1,t14043),(3,t14044),(4,t14045),(7,t14046),(8,t14047)])
theorem t4608_ok : checkTreeNode 11 72 6 [2,0,1,0,0,5,3,0,0,4] [] [] t4608 = true := by
  dsimp only [t4608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14042_ok,t14043_ok,t14044_ok,t14045_ok,t14046_ok,t14047_ok]
  decide +kernel
def t4607 : CertTree := (.branch false t14036 [(1,t14037),(3,t14038),(5,t14039),(7,t14040),(8,t14041)])
theorem t4607_ok : checkTreeNode 11 72 6 [2,0,1,0,5,0,3,0,0,4] [] [] t4607 = true := by
  dsimp only [t4607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14036_ok,t14037_ok,t14038_ok,t14039_ok,t14040_ok,t14041_ok]
  decide +kernel
def t4606 : CertTree := (.advance 2 4 t14035)
theorem t4606_ok : checkTreeNode 11 72 6 [2,0,1,5,0,0,3,0,0,4] [] [] t4606 = true := by
  dsimp only [t4606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14035_ok]
  decide +kernel
def t4605 : CertTree := (.dual 2 [(1,p 0x55121071e5922106),(1,p 0x294a)] [])
theorem t4605_ok : checkTreeNode 11 72 6 [2,5,1,0,0,0,3,0,0,4] [] [] t4605 = true := by
  decide +kernel
def t4604 : CertTree := (.dual 30 [(1,p 0x2aa94839544f1883162882),(2,p 0x2aa9483913cd1483122082),(2,p 0x2a52103cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t4604_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,3,0,0,4] [5] [] t4604 = true := by
  decide +kernel
def t1163 : CertTree := (.branch false t4611 [(1,t4612),(3,t4613),(5,t4614),(6,t4615),(8,t4616),(9,t4617)])
theorem t1163_ok : checkTreeNode 11 72 5 [2,0,1,0,4,0,0,3,0,0] [] [] t1163 = true := by
  dsimp only [t1163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4611_ok,t4612_ok,t4613_ok,t4614_ok,t4615_ok,t4616_ok,t4617_ok]
  decide +kernel
def t1162 : CertTree := (.dual 10002 [(833,p 0x55529282a89e314818a3122082),(834,p 0x55529282689a314814a3122082),(416,p 0xaa64a50)] [])
theorem t1162_ok : checkTreeNode 11 72 5 [2,0,1,4,0,0,0,3,0,0] [] [] t1162 = true := by
  decide +kernel
def t1161 : CertTree := (.dual 10002 [(1429,p 0x55529282689a58a41842082102),(1428,p 0x5532528226962108),(2857,p 0x294a1a294a),(1429,p 0x5294)] [])
theorem t1161_ok : checkTreeNode 11 72 5 [2,4,1,0,0,0,0,3,0,0] [] [] t1161 = true := by
  decide +kernel
def t1160 : CertTree := (.dual 30 [(1,p 0xaaa525055544f1883162882),(2,p 0xaaa52505513cd1483122082),(2,p 0x2aa94940f3cd14840e1882),(1,p 0xa94948f34b10840a1082),(9,p 0x5294)] [])
theorem t1160_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,0,3,0,0] [4] [] t1160 = true := by
  decide +kernel
def t1159 : CertTree := (.branch false t4604 [(1,t4605),(3,t4606),(4,t4607),(5,t4608),(7,t4609),(8,t4610)])
theorem t1159_ok : checkTreeNode 11 72 5 [2,0,1,0,0,0,3,0,0,4] [] [] t1159 = true := by
  dsimp only [t1159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4604_ok,t4605_ok,t4606_ok,t4607_ok,t4608_ok,t4609_ok,t4610_ok]
  decide +kernel
end Pure11L72
