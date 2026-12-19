import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230363 : CertTree := (.conflictDup 1 4 6 10)
theorem t230363_ok : checkTreeNode 11 72 19 [1,10,3,18,2,6,15,7,5,4] [17] [] t230363 = true := by
  decide +kernel
def t230362 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230362_ok : checkTreeNode 11 72 19 [1,10,3,0,2,6,15,7,5,4] [18,17] [] t230362 = true := by
  decide +kernel
def t229890 : CertTree := (.conflictDup 0 4 6 10)
theorem t229890_ok : checkTreeNode 11 72 18 [1,10,3,17,2,6,15,7,5,4] [] [] t229890 = true := by
  decide +kernel
def t229889 : CertTree := (.branch false t230362 [(3,t230363)])
theorem t229889_ok : checkTreeNode 11 72 18 [1,10,3,0,2,6,15,7,5,4] [17] [] t229889 = true := by
  dsimp only [t229889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230362_ok,t230363_ok]
  decide +kernel
def t228614 : CertTree := (.branch false t229889 [(3,t229890)])
theorem t228614_ok : checkTreeNode 11 72 17 [1,10,3,0,2,6,15,7,5,4] [] [] t228614 = true := by
  dsimp only [t228614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229889_ok,t229890_ok]
  decide +kernel
def t226083 : CertTree := (.advance 7 10 t228614)
theorem t226083_ok : checkTreeNode 11 72 16 [1,10,3,0,2,6,15,7,5,4] [] [] t226083 = true := by
  dsimp only [t226083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228614_ok]
  decide +kernel
def t226082 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t226082_ok : checkTreeNode 11 72 16 [1,10,3,15,2,6,0,7,5,4] [] [] t226082 = true := by
  decide +kernel
def t226081 : CertTree := (.dual 2 [(1,p 0x1ce7122106)] [])
theorem t226081_ok : checkTreeNode 11 72 16 [1,10,3,0,2,6,0,7,5,4] [15] [] t226081 = true := by
  decide +kernel
def t220861 : CertTree := (.branch false t226081 [(3,t226082),(6,t226083)])
theorem t220861_ok : checkTreeNode 11 72 15 [1,10,3,0,2,6,0,7,5,4] [] [] t220861 = true := by
  dsimp only [t220861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226081_ok,t226082_ok,t226083_ok]
  decide +kernel
def t220860 : CertTree := (.conflictDup 4 6 6 8)
theorem t220860_ok : checkTreeNode 11 72 15 [1,6,3,0,2,14,11,5,8,4] [] [] t220860 = true := by
  decide +kernel
def t220859 : CertTree := (.conflictDup 2 4 7 10)
theorem t220859_ok : checkTreeNode 11 72 15 [1,6,3,14,2,0,11,5,8,4] [] [] t220859 = true := by
  decide +kernel
def t220858 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t220858_ok : checkTreeNode 11 72 15 [1,6,3,0,2,0,11,5,8,4] [14] [] t220858 = true := by
  decide +kernel
def t208934 : CertTree := (.conflictDup 4 7 7 10)
theorem t208934_ok : checkTreeNode 11 72 14 [1,7,3,0,2,13,6,12,5,4] [] [] t208934 = true := by
  decide +kernel
def t208933 : CertTree := (.conflictDup 1 4 6 9)
theorem t208933_ok : checkTreeNode 11 72 14 [1,7,3,13,2,0,6,12,5,4] [] [] t208933 = true := by
  decide +kernel
def t208932 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t208932_ok : checkTreeNode 11 72 14 [1,7,3,0,2,0,6,12,5,4] [13] [] t208932 = true := by
  decide +kernel
def t208931 : CertTree := (.conflictDup 5 7 7 9)
theorem t208931_ok : checkTreeNode 11 72 14 [1,7,3,0,2,12,6,13,5,4] [] [] t208931 = true := by
  decide +kernel
def t208930 : CertTree := (.conflictDup 2 5 5 7)
theorem t208930_ok : checkTreeNode 11 72 14 [1,7,3,13,2,12,6,0,5,4] [] [] t208930 = true := by
  decide +kernel
def t208929 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t208929_ok : checkTreeNode 11 72 14 [1,7,3,0,2,12,6,0,5,4] [13] [] t208929 = true := by
  decide +kernel
def t208928 : CertTree := (.advance 0 3 t220861)
theorem t208928_ok : checkTreeNode 11 72 14 [1,10,3,0,2,6,0,7,5,4] [] [] t208928 = true := by
  dsimp only [t208928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220861_ok]
  decide +kernel
def t208927 : CertTree := (.branch false t220858 [(3,t220859),(5,t220860)])
theorem t208927_ok : checkTreeNode 11 72 14 [1,6,3,0,2,0,11,5,8,4] [] [] t208927 = true := by
  dsimp only [t208927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220858_ok,t220859_ok,t220860_ok]
  decide +kernel
def t186169 : CertTree := (.branch false t208932 [(3,t208933),(5,t208934)])
theorem t186169_ok : checkTreeNode 11 72 13 [1,7,3,0,2,0,6,12,5,4] [] [] t186169 = true := by
  dsimp only [t186169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208932_ok,t208933_ok,t208934_ok]
  decide +kernel
def t186168 : CertTree := (.branch false t208929 [(3,t208930),(7,t208931)])
theorem t186168_ok : checkTreeNode 11 72 13 [1,7,3,0,2,12,6,0,5,4] [] [] t186168 = true := by
  dsimp only [t186168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208929_ok,t208930_ok,t208931_ok]
  decide +kernel
def t186167 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t186167_ok : checkTreeNode 11 72 13 [1,7,3,12,2,0,6,0,5,4] [] [] t186167 = true := by
  decide +kernel
def t186166 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t186166_ok : checkTreeNode 11 72 13 [1,7,3,0,2,0,6,0,5,4] [12] [] t186166 = true := by
  decide +kernel
def t186165 : CertTree := (.advance 1 3 t208928)
theorem t186165_ok : checkTreeNode 11 72 13 [1,10,3,0,2,6,0,7,5,4] [] [] t186165 = true := by
  dsimp only [t186165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208928_ok]
  decide +kernel
def t186164 : CertTree := (.advance 7 9 t208927)
theorem t186164_ok : checkTreeNode 11 72 13 [1,6,3,0,2,0,11,5,8,4] [] [] t186164 = true := by
  dsimp only [t186164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208927_ok]
  decide +kernel
def t186163 : CertTree := (.conflictDup 5 7 7 10)
theorem t186163_ok : checkTreeNode 11 72 13 [1,6,3,0,2,12,8,5,11,4] [] [] t186163 = true := by
  decide +kernel
def t186162 : CertTree := (.conflictDup 2 4 8 10)
theorem t186162_ok : checkTreeNode 11 72 13 [1,6,3,12,2,0,8,5,11,4] [] [] t186162 = true := by
  decide +kernel
def t186161 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186161_ok : checkTreeNode 11 72 13 [1,6,3,0,2,0,8,5,11,4] [12] [] t186161 = true := by
  decide +kernel
def t154780 : CertTree := (.branch false t186166 [(3,t186167),(5,t186168),(7,t186169)])
theorem t154780_ok : checkTreeNode 11 72 12 [1,7,3,0,2,0,6,0,5,4] [] [] t154780 = true := by
  dsimp only [t154780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186166_ok,t186167_ok,t186168_ok,t186169_ok]
  decide +kernel
def t154779 : CertTree := (.advance 7 9 t186165)
theorem t154779_ok : checkTreeNode 11 72 12 [1,10,3,0,2,6,0,7,5,4] [] [] t154779 = true := by
  dsimp only [t154779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186165_ok]
  decide +kernel
def t154778 : CertTree := (.advance 8 10 t186164)
theorem t154778_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,11,5,8,4] [] [] t154778 = true := by
  dsimp only [t154778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186164_ok]
  decide +kernel
def t154777 : CertTree := (.conflictDup 4 6 7 9)
theorem t154777_ok : checkTreeNode 11 72 12 [1,6,3,0,2,11,0,5,8,4] [] [] t154777 = true := by
  decide +kernel
def t154776 : CertTree := (.conflictDup 3 5 7 9)
theorem t154776_ok : checkTreeNode 11 72 12 [1,6,3,11,2,0,0,5,8,4] [] [] t154776 = true := by
  decide +kernel
def t154775 : CertTree := (.dual 16 [(1,p 0x154c931468c41852082902),(2,p 0x133463142908),(1,p 0x3463142908)] [])
theorem t154775_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,0,5,8,4] [11] [] t154775 = true := by
  decide +kernel
def t154774 : CertTree := (.branch false t186161 [(3,t186162),(5,t186163)])
theorem t154774_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,8,5,11,4] [] [] t154774 = true := by
  dsimp only [t154774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186161_ok,t186162_ok,t186163_ok]
  decide +kernel
def t154773 : CertTree := (.conflictDup 4 6 6 8)
theorem t154773_ok : checkTreeNode 11 72 12 [1,6,3,0,2,11,8,5,0,4] [] [] t154773 = true := by
  decide +kernel
def t154772 : CertTree := (.conflictDup 3 5 6 8)
theorem t154772_ok : checkTreeNode 11 72 12 [1,6,3,11,2,0,8,5,0,4] [] [] t154772 = true := by
  decide +kernel
def t154771 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t154771_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,8,5,0,4] [11] [] t154771 = true := by
  decide +kernel
def t117162 : CertTree := (.advance 0 3 t154780)
theorem t117162_ok : checkTreeNode 11 72 11 [1,7,3,0,2,0,6,0,5,4] [] [] t117162 = true := by
  dsimp only [t117162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154780_ok]
  decide +kernel
def t117161 : CertTree := (.conflictDup 5 7 7 10)
theorem t117161_ok : checkTreeNode 11 72 11 [1,0,3,0,2,6,10,7,5,4] [] [] t117161 = true := by
  decide +kernel
def t117160 : CertTree := (.conflictDup 3 5 7 9)
theorem t117160_ok : checkTreeNode 11 72 11 [1,0,3,10,2,6,0,7,5,4] [] [] t117160 = true := by
  decide +kernel
def t117159 : CertTree := (.advance 0 2 t154779)
theorem t117159_ok : checkTreeNode 11 72 11 [1,10,3,0,2,6,0,7,5,4] [] [] t117159 = true := by
  dsimp only [t117159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154779_ok]
  decide +kernel
def t117158 : CertTree := (.dual 14 [(1,p 0x1528e614728f1c831a3082)] [])
theorem t117158_ok : checkTreeNode 11 72 11 [1,0,3,0,2,6,0,7,5,4] [10] [] t117158 = true := by
  decide +kernel
def t117157 : CertTree := (.conflictDup 4 7 7 9)
theorem t117157_ok : checkTreeNode 11 72 11 [1,0,3,0,2,6,7,10,5,4] [] [] t117157 = true := by
  decide +kernel
def t117156 : CertTree := (.conflictDup 2 4 5 7)
theorem t117156_ok : checkTreeNode 11 72 11 [1,0,3,10,2,6,7,0,5,4] [] [] t117156 = true := by
  decide +kernel
def t117155 : CertTree := (.conflictDup 1 3 5 7)
theorem t117155_ok : checkTreeNode 11 72 11 [1,10,3,0,2,6,7,0,5,4] [] [] t117155 = true := by
  decide +kernel
def t117154 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t117154_ok : checkTreeNode 11 72 11 [1,0,3,0,2,6,7,0,5,4] [10] [] t117154 = true := by
  decide +kernel
def t117153 : CertTree := (.branch false t154775 [(3,t154776),(5,t154777),(6,t154778)])
theorem t117153_ok : checkTreeNode 11 72 11 [1,6,3,0,2,0,0,5,8,4] [] [] t117153 = true := by
  dsimp only [t117153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154775_ok,t154776_ok,t154777_ok,t154778_ok]
  decide +kernel
def t117152 : CertTree := (.branch false t154771 [(3,t154772),(5,t154773),(8,t154774)])
theorem t117152_ok : checkTreeNode 11 72 11 [1,6,3,0,2,0,8,5,0,4] [] [] t117152 = true := by
  dsimp only [t117152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154771_ok,t154772_ok,t154773_ok,t154774_ok]
  decide +kernel
def t78650 : CertTree := (.advance 1 3 t117162)
theorem t78650_ok : checkTreeNode 11 72 10 [1,7,3,0,2,0,6,0,5,4] [] [] t78650 = true := by
  dsimp only [t78650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117162_ok]
  decide +kernel
def t78649 : CertTree := (.branch false t117158 [(1,t117159),(3,t117160),(6,t117161)])
theorem t78649_ok : checkTreeNode 11 72 10 [1,0,3,0,2,6,0,7,5,4] [] [] t78649 = true := by
  dsimp only [t78649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117158_ok,t117159_ok,t117160_ok,t117161_ok]
  decide +kernel
def t78648 : CertTree := (.branch false t117154 [(1,t117155),(3,t117156),(7,t117157)])
theorem t78648_ok : checkTreeNode 11 72 10 [1,0,3,0,2,6,7,0,5,4] [] [] t78648 = true := by
  dsimp only [t78648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117154_ok,t117155_ok,t117156_ok,t117157_ok]
  decide +kernel
def t78647 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t78647_ok : checkTreeNode 11 72 10 [1,0,3,0,2,6,9,5,7,4] [] [] t78647 = true := by
  decide +kernel
def t78646 : CertTree := (.conflictDup 3 5 8 10)
theorem t78646_ok : checkTreeNode 11 72 10 [1,0,3,9,2,6,0,5,7,4] [] [] t78646 = true := by
  decide +kernel
def t78645 : CertTree := (.conflictDup 1 3 7 9)
theorem t78645_ok : checkTreeNode 11 72 10 [1,9,3,0,2,6,0,5,7,4] [] [] t78645 = true := by
  decide +kernel
def t78644 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78644_ok : checkTreeNode 11 72 10 [1,0,3,0,2,6,0,5,7,4] [9] [] t78644 = true := by
  decide +kernel
def t78643 : CertTree := (.advance 0 3 t117153)
theorem t78643_ok : checkTreeNode 11 72 10 [1,6,3,0,2,0,0,5,8,4] [] [] t78643 = true := by
  dsimp only [t78643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117153_ok]
  decide +kernel
def t78642 : CertTree := (.advance 0 3 t117152)
theorem t78642_ok : checkTreeNode 11 72 10 [1,6,3,0,2,0,8,5,0,4] [] [] t78642 = true := by
  dsimp only [t78642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117152_ok]
  decide +kernel
def t45238 : CertTree := (.advance 8 10 t78650)
theorem t45238_ok : checkTreeNode 11 72 9 [1,7,3,0,2,0,6,0,5,4] [] [] t45238 = true := by
  dsimp only [t45238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78650_ok]
  decide +kernel
def t45237 : CertTree := (.advance 8 10 t78649)
theorem t45237_ok : checkTreeNode 11 72 9 [1,0,3,0,2,6,0,7,5,4] [] [] t45237 = true := by
  dsimp only [t45237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78649_ok]
  decide +kernel
def t45236 : CertTree := (.advance 8 10 t78648)
theorem t45236_ok : checkTreeNode 11 72 9 [1,0,3,0,2,6,7,0,5,4] [] [] t45236 = true := by
  dsimp only [t45236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78648_ok]
  decide +kernel
def t45235 : CertTree := (.conflictDup 5 7 7 10)
theorem t45235_ok : checkTreeNode 11 72 9 [1,0,3,0,2,7,8,5,6,4] [] [] t45235 = true := by
  decide +kernel
def t45234 : CertTree := (.conflictDup 3 5 8 10)
theorem t45234_ok : checkTreeNode 11 72 9 [1,0,3,8,2,7,0,5,6,4] [] [] t45234 = true := by
  decide +kernel
def t45233 : CertTree := (.conflictDup 1 3 7 9)
theorem t45233_ok : checkTreeNode 11 72 9 [1,8,3,0,2,7,0,5,6,4] [] [] t45233 = true := by
  decide +kernel
def t45232 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t45232_ok : checkTreeNode 11 72 9 [1,0,3,0,2,7,0,5,6,4] [8] [] t45232 = true := by
  decide +kernel
def t45231 : CertTree := (.branch false t78644 [(1,t78645),(3,t78646),(6,t78647)])
theorem t45231_ok : checkTreeNode 11 72 9 [1,0,3,0,2,6,0,5,7,4] [] [] t45231 = true := by
  dsimp only [t45231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78644_ok,t78645_ok,t78646_ok,t78647_ok]
  decide +kernel
def t45230 : CertTree := (.advance 1 3 t78643)
theorem t45230_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,0,5,8,4] [] [] t45230 = true := by
  dsimp only [t45230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78643_ok]
  decide +kernel
def t45229 : CertTree := (.advance 1 3 t78642)
theorem t45229_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,8,5,0,4] [] [] t45229 = true := by
  dsimp only [t45229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78642_ok]
  decide +kernel
def t45228 : CertTree := (.conflictDup 0 3 4 6)
theorem t45228_ok : checkTreeNode 11 72 9 [1,6,3,0,2,8,0,5,0,4] [] [] t45228 = true := by
  decide +kernel
def t45227 : CertTree := (.conflictDup 0 3 3 5)
theorem t45227_ok : checkTreeNode 11 72 9 [1,6,3,8,2,0,0,5,0,4] [] [] t45227 = true := by
  decide +kernel
def t45226 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t45226_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,0,5,0,4] [8] [] t45226 = true := by
  decide +kernel
def t22288 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22288_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,7,6,5,4] [] [] t22288 = true := by
  decide +kernel
def t22287 : CertTree := (.conflictDup 4 6 8 10)
theorem t22287_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,0,6,5,4] [] [] t22287 = true := by
  decide +kernel
def t22286 : CertTree := (.conflictDup 3 5 8 10)
theorem t22286_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,0,6,5,4] [] [] t22286 = true := by
  decide +kernel
def t22285 : CertTree := (.conflictDup 0 3 7 9)
theorem t22285_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,0,6,5,4] [] [] t22285 = true := by
  decide +kernel
def t22284 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22284_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,0,6,5,4] [7] [] t22284 = true := by
  decide +kernel
def t22283 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22283_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,6,7,5,4] [] [] t22283 = true := by
  decide +kernel
def t22282 : CertTree := (.conflictDup 4 6 8 10)
theorem t22282_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,6,0,5,4] [] [] t22282 = true := by
  decide +kernel
def t22281 : CertTree := (.conflictDup 3 5 8 10)
theorem t22281_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,6,0,5,4] [] [] t22281 = true := by
  decide +kernel
def t22280 : CertTree := (.advance 0 2 t45238)
theorem t22280_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,6,0,5,4] [] [] t22280 = true := by
  dsimp only [t22280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45238_ok]
  decide +kernel
def t22279 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t22279_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,6,0,5,4] [7] [] t22279 = true := by
  decide +kernel
def t22278 : CertTree := (.advance 4 6 t45237)
theorem t22278_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,0,7,5,4] [] [] t22278 = true := by
  dsimp only [t22278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45237_ok]
  decide +kernel
def t22277 : CertTree := (.advance 4 6 t45236)
theorem t22277_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,7,0,5,4] [] [] t22277 = true := by
  dsimp only [t22277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45236_ok]
  decide +kernel
def t22276 : CertTree := (.conflictDup 3 5 8 10)
theorem t22276_ok : checkTreeNode 11 72 8 [1,0,3,7,2,6,0,0,5,4] [] [] t22276 = true := by
  decide +kernel
def t22275 : CertTree := (.conflictDup 0 2 4 6)
theorem t22275_ok : checkTreeNode 11 72 8 [1,7,3,0,2,6,0,0,5,4] [] [] t22275 = true := by
  decide +kernel
def t22274 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t22274_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,0,0,5,4] [7] [] t22274 = true := by
  decide +kernel
def t22273 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22273_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,7,5,6,4] [] [] t22273 = true := by
  decide +kernel
def t22272 : CertTree := (.branch false t45232 [(1,t45233),(3,t45234),(6,t45235)])
theorem t22272_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,0,5,6,4] [] [] t22272 = true := by
  dsimp only [t22272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45232_ok,t45233_ok,t45234_ok,t45235_ok]
  decide +kernel
def t22271 : CertTree := (.conflictDup 2 4 8 10)
theorem t22271_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,0,5,6,4] [] [] t22271 = true := by
  decide +kernel
def t22270 : CertTree := (.conflictDup 1 3 8 10)
theorem t22270_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,0,5,6,4] [] [] t22270 = true := by
  decide +kernel
def t22269 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22269_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,0,5,6,4] [7] [] t22269 = true := by
  decide +kernel
def t22268 : CertTree := (.conflictDup 6 8 8 10)
theorem t22268_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,6,5,7,4] [] [] t22268 = true := by
  decide +kernel
def t22267 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t22267_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,6,5,0,4] [] [] t22267 = true := by
  decide +kernel
def t22266 : CertTree := (.dual 8 [(1,p 0x54a4a0524e447314398818c3162882)] [])
theorem t22266_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,6,5,0,4] [] [] t22266 = true := by
  decide +kernel
def t22265 : CertTree := (.conflictDup 0 3 6 8)
theorem t22265_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,6,5,0,4] [] [] t22265 = true := by
  decide +kernel
def t22264 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22264_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,6,5,0,4] [7] [] t22264 = true := by
  decide +kernel
def t22263 : CertTree := (.advance 4 6 t45231)
theorem t22263_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,0,5,7,4] [] [] t22263 = true := by
  dsimp only [t22263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45231_ok]
  decide +kernel
def t22262 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t22262_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,7,5,0,4] [] [] t22262 = true := by
  decide +kernel
def t22261 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t22261_ok : checkTreeNode 11 72 8 [1,0,3,7,2,6,0,5,0,4] [] [] t22261 = true := by
  decide +kernel
def t22260 : CertTree := (.conflictDup 0 2 4 6)
theorem t22260_ok : checkTreeNode 11 72 8 [1,7,3,0,2,6,0,5,0,4] [] [] t22260 = true := by
  decide +kernel
def t22259 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t22259_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,0,5,0,4] [7] [] t22259 = true := by
  decide +kernel
def t22258 : CertTree := (.branch false t45226 [(3,t45227),(5,t45228),(6,t45229),(8,t45230)])
theorem t22258_ok : checkTreeNode 11 72 8 [1,6,3,0,2,0,0,5,0,4] [] [] t22258 = true := by
  dsimp only [t22258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45226_ok,t45227_ok,t45228_ok,t45229_ok,t45230_ok]
  decide +kernel
def t8481 : CertTree := (.branch false t22284 [(1,t22285),(3,t22286),(5,t22287),(6,t22288)])
theorem t8481_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,0,6,5,4] [] [] t8481 = true := by
  dsimp only [t8481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22284_ok,t22285_ok,t22286_ok,t22287_ok,t22288_ok]
  decide +kernel
def t8480 : CertTree := (.branch false t22279 [(1,t22280),(3,t22281),(5,t22282),(7,t22283)])
theorem t8480_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,6,0,5,4] [] [] t8480 = true := by
  dsimp only [t8480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22279_ok,t22280_ok,t22281_ok,t22282_ok,t22283_ok]
  decide +kernel
def t8479 : CertTree := (.branch false t22274 [(1,t22275),(3,t22276),(6,t22277),(7,t22278)])
theorem t8479_ok : checkTreeNode 11 72 7 [1,0,3,0,2,6,0,0,5,4] [] [] t8479 = true := by
  dsimp only [t8479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22274_ok,t22275_ok,t22276_ok,t22277_ok,t22278_ok]
  decide +kernel
def t8478 : CertTree := (.conflictDup 2 4 8 10)
theorem t8478_ok : checkTreeNode 11 72 7 [1,0,3,6,2,0,0,0,5,4] [] [] t8478 = true := by
  decide +kernel
def t8477 : CertTree := (.conflictDup 1 3 8 10)
theorem t8477_ok : checkTreeNode 11 72 7 [1,6,3,0,2,0,0,0,5,4] [] [] t8477 = true := by
  decide +kernel
def t8476 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t8476_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,0,0,5,4] [6] [] t8476 = true := by
  decide +kernel
def t8475 : CertTree := (.branch false t22269 [(1,t22270),(3,t22271),(5,t22272),(6,t22273)])
theorem t8475_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,0,5,6,4] [] [] t8475 = true := by
  dsimp only [t8475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22269_ok,t22270_ok,t22271_ok,t22272_ok,t22273_ok]
  decide +kernel
def t8474 : CertTree := (.branch false t22264 [(1,t22265),(3,t22266),(5,t22267),(8,t22268)])
theorem t8474_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,6,5,0,4] [] [] t8474 = true := by
  dsimp only [t8474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22264_ok,t22265_ok,t22266_ok,t22267_ok,t22268_ok]
  decide +kernel
def t8473 : CertTree := (.branch false t22259 [(1,t22260),(3,t22261),(6,t22262),(8,t22263)])
theorem t8473_ok : checkTreeNode 11 72 7 [1,0,3,0,2,6,0,5,0,4] [] [] t8473 = true := by
  dsimp only [t8473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22259_ok,t22260_ok,t22261_ok,t22262_ok,t22263_ok]
  decide +kernel
def t8472 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882),(2,p 0x4a52)] [])
theorem t8472_ok : checkTreeNode 11 72 7 [1,0,3,6,2,0,0,5,0,4] [] [] t8472 = true := by
  decide +kernel
def t8471 : CertTree := (.advance 0 2 t22258)
theorem t8471_ok : checkTreeNode 11 72 7 [1,6,3,0,2,0,0,5,0,4] [] [] t8471 = true := by
  dsimp only [t8471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22258_ok]
  decide +kernel
def t8470 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t8470_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,0,5,0,4] [6] [] t8470 = true := by
  decide +kernel
def t2634 : CertTree := (.dual 30 [(1,p 0x1555520c51e6962882),(2,p 0x155511cc51a5922082),(2,p 0x153cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t2634_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,0,0,3,4] [5] [] t2634 = true := by
  decide +kernel
def t2511 : CertTree := (.branch false t8476 [(1,t8477),(3,t8478),(5,t8479),(6,t8480),(7,t8481)])
theorem t2511_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,0,0,5,4] [] [] t2511 = true := by
  dsimp only [t2511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8476_ok,t8477_ok,t8478_ok,t8479_ok,t8480_ok,t8481_ok]
  decide +kernel
def t2510 : CertTree := (.branch false t8470 [(1,t8471),(3,t8472),(5,t8473),(6,t8474),(8,t8475)])
theorem t2510_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,0,5,0,4] [] [] t2510 = true := by
  dsimp only [t2510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8470_ok,t8471_ok,t8472_ok,t8473_ok,t8474_ok,t8475_ok]
  decide +kernel
end Pure11L72
