import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230521 : CertTree := (.conflictDup 1 4 7 10)
theorem t230521_ok : checkTreeNode 11 72 19 [2,9,1,15,5,8,6,18,4,3] [17] [] t230521 = true := by
  decide +kernel
def t230520 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230520_ok : checkTreeNode 11 72 19 [2,9,1,15,5,8,6,0,4,3] [18,17] [] t230520 = true := by
  decide +kernel
def t230215 : CertTree := (.conflictDup 2 5 7 9)
theorem t230215_ok : checkTreeNode 11 72 18 [2,9,1,15,5,8,6,17,4,3] [] [] t230215 = true := by
  decide +kernel
def t230214 : CertTree := (.branch false t230520 [(7,t230521)])
theorem t230214_ok : checkTreeNode 11 72 18 [2,9,1,15,5,8,6,0,4,3] [17] [] t230214 = true := by
  dsimp only [t230214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230520_ok,t230521_ok]
  decide +kernel
def t230213 : CertTree := (.conflictDup 2 5 7 10)
theorem t230213_ok : checkTreeNode 11 72 18 [2,9,1,17,5,8,6,16,4,3] [15] [] t230213 = true := by
  decide +kernel
def t230212 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230212_ok : checkTreeNode 11 72 18 [2,9,1,0,5,8,6,16,4,3] [17,15] [] t230212 = true := by
  decide +kernel
def t229585 : CertTree := (.branch false t230214 [(7,t230215)])
theorem t229585_ok : checkTreeNode 11 72 17 [2,9,1,15,5,8,6,0,4,3] [] [] t229585 = true := by
  dsimp only [t229585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230214_ok,t230215_ok]
  decide +kernel
def t229584 : CertTree := (.branch false t230212 [(3,t230213)])
theorem t229584_ok : checkTreeNode 11 72 17 [2,9,1,0,5,8,6,16,4,3] [15] [] t229584 = true := by
  dsimp only [t229584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230212_ok,t230213_ok]
  decide +kernel
def t229583 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t229583_ok : checkTreeNode 11 72 17 [2,9,1,16,5,8,6,0,4,3] [15] [] t229583 = true := by
  decide +kernel
def t229582 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t229582_ok : checkTreeNode 11 72 17 [2,9,1,0,5,8,6,0,4,3] [16,15] [] t229582 = true := by
  decide +kernel
def t227957 : CertTree := (.conflictDup 4 7 7 9)
theorem t227957_ok : checkTreeNode 11 72 16 [2,9,1,0,5,8,6,15,4,3] [] [] t227957 = true := by
  decide +kernel
def t227956 : CertTree := (.advance 2 4 t229585)
theorem t227956_ok : checkTreeNode 11 72 16 [2,9,1,15,5,8,6,0,4,3] [] [] t227956 = true := by
  dsimp only [t227956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229585_ok]
  decide +kernel
def t227955 : CertTree := (.branch false t229582 [(3,t229583),(7,t229584)])
theorem t227955_ok : checkTreeNode 11 72 16 [2,9,1,0,5,8,6,0,4,3] [15] [] t227955 = true := by
  dsimp only [t227955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229582_ok,t229583_ok,t229584_ok]
  decide +kernel
def t227954 : CertTree := (.conflictDup 4 6 7 9)
theorem t227954_ok : checkTreeNode 11 72 16 [2,8,1,12,5,14,6,15,4,3] [] [] t227954 = true := by
  decide +kernel
def t227953 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227953_ok : checkTreeNode 11 72 16 [2,8,1,12,5,14,6,0,4,3] [15] [] t227953 = true := by
  decide +kernel
def t224811 : CertTree := (.branch false t227955 [(3,t227956),(7,t227957)])
theorem t224811_ok : checkTreeNode 11 72 15 [2,9,1,0,5,8,6,0,4,3] [] [] t224811 = true := by
  dsimp only [t224811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227955_ok,t227956_ok,t227957_ok]
  decide +kernel
def t224810 : CertTree := (.conflictDup 1 4 7 10)
theorem t224810_ok : checkTreeNode 11 72 15 [2,8,1,12,5,0,6,14,4,3] [] [] t224810 = true := by
  decide +kernel
def t224809 : CertTree := (.branch false t227953 [(7,t227954)])
theorem t224809_ok : checkTreeNode 11 72 15 [2,8,1,12,5,14,6,0,4,3] [] [] t224809 = true := by
  dsimp only [t224809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227953_ok,t227954_ok]
  decide +kernel
def t224808 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t224808_ok : checkTreeNode 11 72 15 [2,8,1,12,5,0,6,0,4,3] [14] [] t224808 = true := by
  decide +kernel
def t217760 : CertTree := (.advance 5 7 t224811)
theorem t217760_ok : checkTreeNode 11 72 14 [2,9,1,0,5,8,6,0,4,3] [] [] t217760 = true := by
  dsimp only [t217760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224811_ok]
  decide +kernel
def t217759 : CertTree := (.conflictDup 5 7 7 10)
theorem t217759_ok : checkTreeNode 11 72 14 [2,8,1,0,5,13,6,12,4,3] [] [] t217759 = true := by
  decide +kernel
def t217758 : CertTree := (.conflictDup 2 5 7 10)
theorem t217758_ok : checkTreeNode 11 72 14 [2,8,1,13,5,0,6,12,4,3] [] [] t217758 = true := by
  decide +kernel
def t217757 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t217757_ok : checkTreeNode 11 72 14 [2,8,1,0,5,0,6,12,4,3] [13] [] t217757 = true := by
  decide +kernel
def t217756 : CertTree := (.conflictDup 4 6 7 9)
theorem t217756_ok : checkTreeNode 11 72 14 [2,8,1,0,5,12,6,13,4,3] [] [] t217756 = true := by
  decide +kernel
def t217755 : CertTree := (.conflictDup 3 5 5 7)
theorem t217755_ok : checkTreeNode 11 72 14 [2,8,1,13,5,12,6,0,4,3] [] [] t217755 = true := by
  decide +kernel
def t217754 : CertTree := (.dual 6 [(1,p 0x54a41c58a41842082102)] [])
theorem t217754_ok : checkTreeNode 11 72 14 [2,8,1,0,5,12,6,0,4,3] [13] [] t217754 = true := by
  decide +kernel
def t217753 : CertTree := (.branch false t224808 [(5,t224809),(7,t224810)])
theorem t217753_ok : checkTreeNode 11 72 14 [2,8,1,12,5,0,6,0,4,3] [] [] t217753 = true := by
  dsimp only [t217753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224808_ok,t224809_ok,t224810_ok]
  decide +kernel
def t203354 : CertTree := (.conflictDup 2 6 6 10)
theorem t203354_ok : checkTreeNode 11 72 13 [2,0,1,8,11,5,12,6,4,3] [] [] t203354 = true := by
  decide +kernel
def t203353 : CertTree := (.conflictDup 1 3 7 10)
theorem t203353_ok : checkTreeNode 11 72 13 [2,12,1,8,11,5,0,6,4,3] [] [] t203353 = true := by
  decide +kernel
def t203352 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t203352_ok : checkTreeNode 11 72 13 [2,0,1,8,11,5,0,6,4,3] [12] [] t203352 = true := by
  decide +kernel
def t203351 : CertTree := (.conflictDup 4 7 7 10)
theorem t203351_ok : checkTreeNode 11 72 13 [2,0,1,9,8,5,6,12,4,3] [] [] t203351 = true := by
  decide +kernel
def t203350 : CertTree := (.conflictDup 1 3 4 6)
theorem t203350_ok : checkTreeNode 11 72 13 [2,12,1,9,8,5,6,0,4,3] [] [] t203350 = true := by
  decide +kernel
def t203349 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t203349_ok : checkTreeNode 11 72 13 [2,0,1,9,8,5,6,0,4,3] [12] [] t203349 = true := by
  decide +kernel
def t203348 : CertTree := (.conflictDup 2 5 7 10)
theorem t203348_ok : checkTreeNode 11 72 13 [2,0,1,8,10,5,6,12,4,3] [] [] t203348 = true := by
  decide +kernel
def t203347 : CertTree := (.conflictDup 1 4 4 7)
theorem t203347_ok : checkTreeNode 11 72 13 [2,12,1,8,10,5,6,0,4,3] [] [] t203347 = true := by
  decide +kernel
def t203346 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t203346_ok : checkTreeNode 11 72 13 [2,0,1,8,10,5,6,0,4,3] [12] [] t203346 = true := by
  decide +kernel
def t203345 : CertTree := (.advance 4 6 t217760)
theorem t203345_ok : checkTreeNode 11 72 13 [2,9,1,0,5,8,6,0,4,3] [] [] t203345 = true := by
  dsimp only [t203345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217760_ok]
  decide +kernel
def t203344 : CertTree := (.branch false t217757 [(3,t217758),(5,t217759)])
theorem t203344_ok : checkTreeNode 11 72 13 [2,8,1,0,5,0,6,12,4,3] [] [] t203344 = true := by
  dsimp only [t203344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217757_ok,t217758_ok,t217759_ok]
  decide +kernel
def t203343 : CertTree := (.branch false t217754 [(3,t217755),(7,t217756)])
theorem t203343_ok : checkTreeNode 11 72 13 [2,8,1,0,5,12,6,0,4,3] [] [] t203343 = true := by
  dsimp only [t203343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217754_ok,t217755_ok,t217756_ok]
  decide +kernel
def t203342 : CertTree := (.advance 2 4 t217753)
theorem t203342_ok : checkTreeNode 11 72 13 [2,8,1,12,5,0,6,0,4,3] [] [] t203342 = true := by
  dsimp only [t203342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t217753_ok]
  decide +kernel
def t203341 : CertTree := (.dual 7 [(1,p 0x2a520e44731468a41842082102)] [])
theorem t203341_ok : checkTreeNode 11 72 13 [2,8,1,0,5,0,6,0,4,3] [12] [] t203341 = true := by
  decide +kernel
def t203340 : CertTree := (.conflictDup 1 4 7 10)
theorem t203340_ok : checkTreeNode 11 72 13 [2,12,1,5,8,9,10,11,4,3] [] [] t203340 = true := by
  decide +kernel
def t203339 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t203339_ok : checkTreeNode 11 72 13 [2,0,1,5,8,9,10,11,4,3] [12] [] t203339 = true := by
  decide +kernel
def t177300 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t177300_ok : checkTreeNode 11 72 12 [2,0,1,8,0,5,11,6,4,3] [] [] t177300 = true := by
  decide +kernel
def t177299 : CertTree := (.branch false t203352 [(1,t203353),(6,t203354)])
theorem t177299_ok : checkTreeNode 11 72 12 [2,0,1,8,11,5,0,6,4,3] [] [] t177299 = true := by
  dsimp only [t177299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203352_ok,t203353_ok,t203354_ok]
  decide +kernel
def t177298 : CertTree := (.conflictDup 0 2 7 10)
theorem t177298_ok : checkTreeNode 11 72 12 [2,11,1,8,0,5,0,6,4,3] [] [] t177298 = true := by
  decide +kernel
def t177297 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t177297_ok : checkTreeNode 11 72 12 [2,0,1,8,0,5,0,6,4,3] [11] [] t177297 = true := by
  decide +kernel
def t177296 : CertTree := (.branch false t203349 [(1,t203350),(7,t203351)])
theorem t177296_ok : checkTreeNode 11 72 12 [2,0,1,9,8,5,6,0,4,3] [] [] t177296 = true := by
  dsimp only [t177296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203349_ok,t203350_ok,t203351_ok]
  decide +kernel
def t177295 : CertTree := (.branch false t203346 [(1,t203347),(7,t203348)])
theorem t177295_ok : checkTreeNode 11 72 12 [2,0,1,8,10,5,6,0,4,3] [] [] t177295 = true := by
  dsimp only [t177295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203346_ok,t203347_ok,t203348_ok]
  decide +kernel
def t177294 : CertTree := (.advance 0 3 t203345)
theorem t177294_ok : checkTreeNode 11 72 12 [2,9,1,0,5,8,6,0,4,3] [] [] t177294 = true := by
  dsimp only [t177294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203345_ok]
  decide +kernel
def t177293 : CertTree := (.branch false t203341 [(3,t203342),(5,t203343),(7,t203344)])
theorem t177293_ok : checkTreeNode 11 72 12 [2,8,1,0,5,0,6,0,4,3] [] [] t177293 = true := by
  dsimp only [t177293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203341_ok,t203342_ok,t203343_ok,t203344_ok]
  decide +kernel
def t177292 : CertTree := (.conflictDup 4 6 6 9)
theorem t177292_ok : checkTreeNode 11 72 12 [2,0,1,5,11,10,9,8,4,3] [] [] t177292 = true := by
  decide +kernel
def t177291 : CertTree := (.conflictDup 1 3 7 9)
theorem t177291_ok : checkTreeNode 11 72 12 [2,11,1,5,0,10,9,8,4,3] [] [] t177291 = true := by
  decide +kernel
def t177290 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177290_ok : checkTreeNode 11 72 12 [2,0,1,5,0,10,9,8,4,3] [11] [] t177290 = true := by
  decide +kernel
def t177289 : CertTree := (.conflictDup 3 6 6 10)
theorem t177289_ok : checkTreeNode 11 72 12 [2,0,1,5,11,9,10,8,4,3] [] [] t177289 = true := by
  decide +kernel
def t177288 : CertTree := (.conflictDup 1 3 7 9)
theorem t177288_ok : checkTreeNode 11 72 12 [2,11,1,5,0,9,10,8,4,3] [] [] t177288 = true := by
  decide +kernel
def t177287 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177287_ok : checkTreeNode 11 72 12 [2,0,1,5,0,9,10,8,4,3] [11] [] t177287 = true := by
  decide +kernel
def t177286 : CertTree := (.conflictDup 3 5 7 10)
theorem t177286_ok : checkTreeNode 11 72 12 [2,0,1,5,11,10,8,9,4,3] [] [] t177286 = true := by
  decide +kernel
def t177285 : CertTree := (.conflictDup 0 2 7 9)
theorem t177285_ok : checkTreeNode 11 72 12 [2,11,1,5,0,10,8,9,4,3] [] [] t177285 = true := by
  decide +kernel
def t177284 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177284_ok : checkTreeNode 11 72 12 [2,0,1,5,0,10,8,9,4,3] [11] [] t177284 = true := by
  decide +kernel
def t177283 : CertTree := (.conflictDup 3 5 7 9)
theorem t177283_ok : checkTreeNode 11 72 12 [2,0,1,5,10,9,8,11,4,3] [] [] t177283 = true := by
  decide +kernel
def t177282 : CertTree := (.conflictDup 1 4 5 7)
theorem t177282_ok : checkTreeNode 11 72 12 [2,11,1,5,10,9,8,0,4,3] [] [] t177282 = true := by
  decide +kernel
def t177281 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177281_ok : checkTreeNode 11 72 12 [2,0,1,5,10,9,8,0,4,3] [11] [] t177281 = true := by
  decide +kernel
def t177280 : CertTree := (.conflictDup 5 7 7 10)
theorem t177280_ok : checkTreeNode 11 72 12 [2,0,1,5,9,10,8,11,4,3] [] [] t177280 = true := by
  decide +kernel
def t177279 : CertTree := (.conflictDup 0 4 4 6)
theorem t177279_ok : checkTreeNode 11 72 12 [2,11,1,5,9,10,8,0,4,3] [] [] t177279 = true := by
  decide +kernel
def t177278 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177278_ok : checkTreeNode 11 72 12 [2,0,1,5,9,10,8,0,4,3] [11] [] t177278 = true := by
  decide +kernel
def t177277 : CertTree := (.conflictDup 3 5 7 10)
theorem t177277_ok : checkTreeNode 11 72 12 [2,0,1,5,11,8,10,9,4,3] [] [] t177277 = true := by
  decide +kernel
def t177276 : CertTree := (.conflictDup 0 2 7 9)
theorem t177276_ok : checkTreeNode 11 72 12 [2,11,1,5,0,8,10,9,4,3] [] [] t177276 = true := by
  decide +kernel
def t177275 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t177275_ok : checkTreeNode 11 72 12 [2,0,1,5,0,8,10,9,4,3] [11] [] t177275 = true := by
  decide +kernel
def t177274 : CertTree := (.conflictDup 4 6 7 10)
theorem t177274_ok : checkTreeNode 11 72 12 [2,0,1,5,10,8,9,11,4,3] [] [] t177274 = true := by
  decide +kernel
def t177273 : CertTree := (.conflictDup 1 4 5 7)
theorem t177273_ok : checkTreeNode 11 72 12 [2,11,1,5,10,8,9,0,4,3] [] [] t177273 = true := by
  decide +kernel
def t177272 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177272_ok : checkTreeNode 11 72 12 [2,0,1,5,10,8,9,0,4,3] [11] [] t177272 = true := by
  decide +kernel
def t177271 : CertTree := (.conflictDup 5 7 7 10)
theorem t177271_ok : checkTreeNode 11 72 12 [2,0,1,5,9,8,10,11,4,3] [] [] t177271 = true := by
  decide +kernel
def t177270 : CertTree := (.conflictDup 1 4 4 6)
theorem t177270_ok : checkTreeNode 11 72 12 [2,11,1,5,9,8,10,0,4,3] [] [] t177270 = true := by
  decide +kernel
def t177269 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177269_ok : checkTreeNode 11 72 12 [2,0,1,5,9,8,10,0,4,3] [11] [] t177269 = true := by
  decide +kernel
def t177268 : CertTree := (.conflictDup 4 6 7 10)
theorem t177268_ok : checkTreeNode 11 72 12 [2,0,1,5,8,10,9,11,4,3] [] [] t177268 = true := by
  decide +kernel
def t177267 : CertTree := (.conflictDup 0 4 5 7)
theorem t177267_ok : checkTreeNode 11 72 12 [2,11,1,5,8,10,9,0,4,3] [] [] t177267 = true := by
  decide +kernel
def t177266 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177266_ok : checkTreeNode 11 72 12 [2,0,1,5,8,10,9,0,4,3] [11] [] t177266 = true := by
  decide +kernel
def t177265 : CertTree := (.branch false t203339 [(1,t203340)])
theorem t177265_ok : checkTreeNode 11 72 12 [2,0,1,5,8,9,10,11,4,3] [] [] t177265 = true := by
  dsimp only [t177265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203339_ok,t203340_ok]
  decide +kernel
def t177264 : CertTree := (.conflictDup 0 4 5 7)
theorem t177264_ok : checkTreeNode 11 72 12 [2,11,1,5,8,9,10,0,4,3] [] [] t177264 = true := by
  decide +kernel
def t177263 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t177263_ok : checkTreeNode 11 72 12 [2,0,1,5,8,9,10,0,4,3] [11] [] t177263 = true := by
  decide +kernel
def t142923 : CertTree := (.branch false t177297 [(1,t177298),(4,t177299),(6,t177300)])
theorem t142923_ok : checkTreeNode 11 72 11 [2,0,1,8,0,5,0,6,4,3] [] [] t142923 = true := by
  dsimp only [t142923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177297_ok,t177298_ok,t177299_ok,t177300_ok]
  decide +kernel
def t142922 : CertTree := (.advance 5 7 t177296)
theorem t142922_ok : checkTreeNode 11 72 11 [2,0,1,9,8,5,6,0,4,3] [] [] t142922 = true := by
  dsimp only [t142922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177296_ok]
  decide +kernel
def t142921 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t142921_ok : checkTreeNode 11 72 11 [2,0,1,8,0,5,6,10,4,3] [] [] t142921 = true := by
  decide +kernel
def t142920 : CertTree := (.advance 5 7 t177295)
theorem t142920_ok : checkTreeNode 11 72 11 [2,0,1,8,10,5,6,0,4,3] [] [] t142920 = true := by
  dsimp only [t142920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177295_ok]
  decide +kernel
def t142919 : CertTree := (.conflictDup 1 3 5 7)
theorem t142919_ok : checkTreeNode 11 72 11 [2,10,1,8,0,5,6,0,4,3] [] [] t142919 = true := by
  decide +kernel
def t142918 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142918_ok : checkTreeNode 11 72 11 [2,0,1,8,0,5,6,0,4,3] [10] [] t142918 = true := by
  decide +kernel
def t142917 : CertTree := (.conflictDup 3 6 6 9)
theorem t142917_ok : checkTreeNode 11 72 11 [2,0,1,10,6,5,9,8,4,3] [] [] t142917 = true := by
  decide +kernel
def t142916 : CertTree := (.conflictDup 0 2 7 9)
theorem t142916_ok : checkTreeNode 11 72 11 [2,10,1,0,6,5,9,8,4,3] [] [] t142916 = true := by
  decide +kernel
def t142915 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t142915_ok : checkTreeNode 11 72 11 [2,0,1,0,6,5,9,8,4,3] [10] [] t142915 = true := by
  decide +kernel
def t142914 : CertTree := (.conflictDup 3 5 7 9)
theorem t142914_ok : checkTreeNode 11 72 11 [2,0,1,8,6,5,0,10,4,3] [] [] t142914 = true := by
  decide +kernel
def t142913 : CertTree := (.conflictDup 2 5 5 7)
theorem t142913_ok : checkTreeNode 11 72 11 [2,0,1,8,6,5,10,0,4,3] [] [] t142913 = true := by
  decide +kernel
def t142912 : CertTree := (.conflictDup 1 3 4 6)
theorem t142912_ok : checkTreeNode 11 72 11 [2,10,1,8,6,5,0,0,4,3] [] [] t142912 = true := by
  decide +kernel
def t142911 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t142911_ok : checkTreeNode 11 72 11 [2,0,1,8,6,5,0,0,4,3] [10] [] t142911 = true := by
  decide +kernel
def t142910 : CertTree := (.advance 0 2 t177294)
theorem t142910_ok : checkTreeNode 11 72 11 [2,9,1,0,5,8,6,0,4,3] [] [] t142910 = true := by
  dsimp only [t142910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177294_ok]
  decide +kernel
def t142909 : CertTree := (.conflictDup 2 5 7 9)
theorem t142909_ok : checkTreeNode 11 72 11 [2,0,1,8,5,0,6,10,4,3] [] [] t142909 = true := by
  decide +kernel
def t142908 : CertTree := (.dual 10003 [(714,p 0x2a520e2106162882),(715,p 0x2a520e2106122082)] [])
theorem t142908_ok : checkTreeNode 11 72 11 [2,0,1,8,5,10,6,0,4,3] [] [] t142908 = true := by
  decide +kernel
def t142907 : CertTree := (.conflictDup 0 3 3 5)
theorem t142907_ok : checkTreeNode 11 72 11 [2,10,1,8,5,0,6,0,4,3] [] [] t142907 = true := by
  decide +kernel
def t142906 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t142906_ok : checkTreeNode 11 72 11 [2,0,1,8,5,0,6,0,4,3] [10] [] t142906 = true := by
  decide +kernel
def t142905 : CertTree := (.advance 0 3 t177293)
theorem t142905_ok : checkTreeNode 11 72 11 [2,8,1,0,5,0,6,0,4,3] [] [] t142905 = true := by
  dsimp only [t142905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177293_ok]
  decide +kernel
def t142904 : CertTree := (.conflictDup 2 5 7 10)
theorem t142904_ok : checkTreeNode 11 72 11 [2,0,1,10,5,6,8,9,4,3] [] [] t142904 = true := by
  decide +kernel
def t142903 : CertTree := (.conflictDup 0 3 7 9)
theorem t142903_ok : checkTreeNode 11 72 11 [2,10,1,0,5,6,8,9,4,3] [] [] t142903 = true := by
  decide +kernel
def t142902 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t142902_ok : checkTreeNode 11 72 11 [2,0,1,0,5,6,8,9,4,3] [10] [] t142902 = true := by
  decide +kernel
def t142901 : CertTree := (.branch false t177290 [(1,t177291),(4,t177292)])
theorem t142901_ok : checkTreeNode 11 72 11 [2,0,1,5,0,10,9,8,4,3] [] [] t142901 = true := by
  dsimp only [t142901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177290_ok,t177291_ok,t177292_ok]
  decide +kernel
def t142900 : CertTree := (.conflictDup 3 5 7 10)
theorem t142900_ok : checkTreeNode 11 72 11 [2,0,1,5,10,0,9,8,4,3] [] [] t142900 = true := by
  decide +kernel
def t142899 : CertTree := (.conflictDup 0 2 7 9)
theorem t142899_ok : checkTreeNode 11 72 11 [2,10,1,5,0,0,9,8,4,3] [] [] t142899 = true := by
  decide +kernel
def t142898 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t142898_ok : checkTreeNode 11 72 11 [2,0,1,5,0,0,9,8,4,3] [10] [] t142898 = true := by
  decide +kernel
def t142897 : CertTree := (.branch false t177287 [(1,t177288),(4,t177289)])
theorem t142897_ok : checkTreeNode 11 72 11 [2,0,1,5,0,9,10,8,4,3] [] [] t142897 = true := by
  dsimp only [t142897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177287_ok,t177288_ok,t177289_ok]
  decide +kernel
def t142896 : CertTree := (.conflictDup 3 5 7 10)
theorem t142896_ok : checkTreeNode 11 72 11 [2,0,1,5,10,9,0,8,4,3] [] [] t142896 = true := by
  decide +kernel
def t142895 : CertTree := (.conflictDup 0 2 7 9)
theorem t142895_ok : checkTreeNode 11 72 11 [2,10,1,5,0,9,0,8,4,3] [] [] t142895 = true := by
  decide +kernel
def t142894 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t142894_ok : checkTreeNode 11 72 11 [2,0,1,5,0,9,0,8,4,3] [10] [] t142894 = true := by
  decide +kernel
def t142893 : CertTree := (.branch false t177284 [(1,t177285),(4,t177286)])
theorem t142893_ok : checkTreeNode 11 72 11 [2,0,1,5,0,10,8,9,4,3] [] [] t142893 = true := by
  dsimp only [t142893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177284_ok,t177285_ok,t177286_ok]
  decide +kernel
def t142892 : CertTree := (.conflictDup 2 5 7 10)
theorem t142892_ok : checkTreeNode 11 72 11 [2,0,1,5,10,0,8,9,4,3] [] [] t142892 = true := by
  decide +kernel
def t142891 : CertTree := (.conflictDup 1 4 7 10)
theorem t142891_ok : checkTreeNode 11 72 11 [2,10,1,5,0,0,8,9,4,3] [] [] t142891 = true := by
  decide +kernel
def t142890 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t142890_ok : checkTreeNode 11 72 11 [2,0,1,5,0,0,8,9,4,3] [10] [] t142890 = true := by
  decide +kernel
def t142889 : CertTree := (.conflictDup 5 7 7 10)
theorem t142889_ok : checkTreeNode 11 72 11 [2,0,1,5,0,9,8,10,4,3] [] [] t142889 = true := by
  decide +kernel
def t142888 : CertTree := (.branch false t177281 [(1,t177282),(7,t177283)])
theorem t142888_ok : checkTreeNode 11 72 11 [2,0,1,5,10,9,8,0,4,3] [] [] t142888 = true := by
  dsimp only [t142888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177281_ok,t177282_ok,t177283_ok]
  decide +kernel
def t142887 : CertTree := (.dual 4 [(1,p 0x2a420e3452902946)] [])
theorem t142887_ok : checkTreeNode 11 72 11 [2,10,1,5,0,9,8,0,4,3] [] [] t142887 = true := by
  decide +kernel
def t142886 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142886_ok : checkTreeNode 11 72 11 [2,0,1,5,0,9,8,0,4,3] [10] [] t142886 = true := by
  decide +kernel
def t142885 : CertTree := (.conflictDup 3 5 7 9)
theorem t142885_ok : checkTreeNode 11 72 11 [2,0,1,5,9,0,8,10,4,3] [] [] t142885 = true := by
  decide +kernel
def t142884 : CertTree := (.branch false t177278 [(1,t177279),(7,t177280)])
theorem t142884_ok : checkTreeNode 11 72 11 [2,0,1,5,9,10,8,0,4,3] [] [] t142884 = true := by
  dsimp only [t142884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177278_ok,t177279_ok,t177280_ok]
  decide +kernel
def t142883 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t142883_ok : checkTreeNode 11 72 11 [2,10,1,5,9,0,8,0,4,3] [] [] t142883 = true := by
  decide +kernel
def t142882 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t142882_ok : checkTreeNode 11 72 11 [2,0,1,5,9,0,8,0,4,3] [10] [] t142882 = true := by
  decide +kernel
def t142881 : CertTree := (.branch false t177275 [(1,t177276),(4,t177277)])
theorem t142881_ok : checkTreeNode 11 72 11 [2,0,1,5,0,8,10,9,4,3] [] [] t142881 = true := by
  dsimp only [t142881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177275_ok,t177276_ok,t177277_ok]
  decide +kernel
def t142880 : CertTree := (.conflictDup 2 5 7 10)
theorem t142880_ok : checkTreeNode 11 72 11 [2,0,1,5,10,8,0,9,4,3] [] [] t142880 = true := by
  decide +kernel
def t142879 : CertTree := (.conflictDup 1 4 7 10)
theorem t142879_ok : checkTreeNode 11 72 11 [2,10,1,5,0,8,0,9,4,3] [] [] t142879 = true := by
  decide +kernel
def t142878 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t142878_ok : checkTreeNode 11 72 11 [2,0,1,5,0,8,0,9,4,3] [10] [] t142878 = true := by
  decide +kernel
def t142877 : CertTree := (.conflictDup 5 7 7 10)
theorem t142877_ok : checkTreeNode 11 72 11 [2,0,1,5,0,8,9,10,4,3] [] [] t142877 = true := by
  decide +kernel
def t142876 : CertTree := (.branch false t177272 [(1,t177273),(7,t177274)])
theorem t142876_ok : checkTreeNode 11 72 11 [2,0,1,5,10,8,9,0,4,3] [] [] t142876 = true := by
  dsimp only [t142876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177272_ok,t177273_ok,t177274_ok]
  decide +kernel
def t142875 : CertTree := (.dual 4 [(1,p 0x2a420e3452902946)] [])
theorem t142875_ok : checkTreeNode 11 72 11 [2,10,1,5,0,8,9,0,4,3] [] [] t142875 = true := by
  decide +kernel
def t142874 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142874_ok : checkTreeNode 11 72 11 [2,0,1,5,0,8,9,0,4,3] [10] [] t142874 = true := by
  decide +kernel
def t142873 : CertTree := (.conflictDup 4 6 7 10)
theorem t142873_ok : checkTreeNode 11 72 11 [2,0,1,5,9,8,0,10,4,3] [] [] t142873 = true := by
  decide +kernel
def t142872 : CertTree := (.branch false t177269 [(1,t177270),(7,t177271)])
theorem t142872_ok : checkTreeNode 11 72 11 [2,0,1,5,9,8,10,0,4,3] [] [] t142872 = true := by
  dsimp only [t142872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177269_ok,t177270_ok,t177271_ok]
  decide +kernel
def t142871 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t142871_ok : checkTreeNode 11 72 11 [2,10,1,5,9,8,0,0,4,3] [] [] t142871 = true := by
  decide +kernel
def t142870 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t142870_ok : checkTreeNode 11 72 11 [2,0,1,5,9,8,0,0,4,3] [10] [] t142870 = true := by
  decide +kernel
def t142869 : CertTree := (.conflictDup 2 5 7 9)
theorem t142869_ok : checkTreeNode 11 72 11 [2,0,1,5,8,0,9,10,4,3] [] [] t142869 = true := by
  decide +kernel
def t142868 : CertTree := (.branch false t177266 [(1,t177267),(7,t177268)])
theorem t142868_ok : checkTreeNode 11 72 11 [2,0,1,5,8,10,9,0,4,3] [] [] t142868 = true := by
  dsimp only [t142868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177266_ok,t177267_ok,t177268_ok]
  decide +kernel
def t142867 : CertTree := (.conflictDup 0 3 3 5)
theorem t142867_ok : checkTreeNode 11 72 11 [2,10,1,5,8,0,9,0,4,3] [] [] t142867 = true := by
  decide +kernel
def t142866 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t142866_ok : checkTreeNode 11 72 11 [2,0,1,5,8,0,9,0,4,3] [10] [] t142866 = true := by
  decide +kernel
def t142865 : CertTree := (.conflictDup 4 6 7 10)
theorem t142865_ok : checkTreeNode 11 72 11 [2,0,1,5,8,9,0,10,4,3] [] [] t142865 = true := by
  decide +kernel
def t142864 : CertTree := (.branch false t177263 [(1,t177264),(7,t177265)])
theorem t142864_ok : checkTreeNode 11 72 11 [2,0,1,5,8,9,10,0,4,3] [] [] t142864 = true := by
  dsimp only [t142864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177263_ok,t177264_ok,t177265_ok]
  decide +kernel
def t142863 : CertTree := (.conflictDup 0 3 3 5)
theorem t142863_ok : checkTreeNode 11 72 11 [2,10,1,5,8,9,0,0,4,3] [] [] t142863 = true := by
  decide +kernel
def t142862 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t142862_ok : checkTreeNode 11 72 11 [2,0,1,5,8,9,0,0,4,3] [10] [] t142862 = true := by
  decide +kernel
def t140765 : CertTree := (.conflictDup 5 7 7 10)
theorem t140765_ok : checkTreeNode 11 72 11 [0,1,3,0,6,8,9,10,5,2] [] [] t140765 = true := by
  decide +kernel
def t140764 : CertTree := (.conflictDup 1 4 4 6)
theorem t140764_ok : checkTreeNode 11 72 11 [0,1,3,10,6,8,9,0,5,2] [] [] t140764 = true := by
  decide +kernel
def t140763 : CertTree := (.conflictDup 0 3 4 6)
theorem t140763_ok : checkTreeNode 11 72 11 [10,1,3,0,6,8,9,0,5,2] [] [] t140763 = true := by
  decide +kernel
def t140762 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f18830a410b),(2,p 0x15290710830d1483084109),(2,p 0x29080a4207),(1,p 0x84205),(9,p 0x3)] [])
theorem t140762_ok : checkTreeNode 11 72 11 [0,1,3,0,6,8,9,0,5,2] [10] [] t140762 = true := by
  decide +kernel
def t103462 : CertTree := (.advance 7 9 t142923)
theorem t103462_ok : checkTreeNode 11 72 10 [2,0,1,8,0,5,0,6,4,3] [] [] t103462 = true := by
  dsimp only [t103462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142923_ok]
  decide +kernel
def t103461 : CertTree := (.conflictDup 4 6 7 9)
theorem t103461_ok : checkTreeNode 11 72 10 [2,0,1,0,8,5,6,9,4,3] [] [] t103461 = true := by
  decide +kernel
def t103460 : CertTree := (.advance 2 4 t142922)
theorem t103460_ok : checkTreeNode 11 72 10 [2,0,1,9,8,5,6,0,4,3] [] [] t103460 = true := by
  dsimp only [t103460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142922_ok]
  decide +kernel
def t103459 : CertTree := (.conflictDup 0 2 5 7)
theorem t103459_ok : checkTreeNode 11 72 10 [2,9,1,0,8,5,6,0,4,3] [] [] t103459 = true := by
  decide +kernel
def t103458 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t103458_ok : checkTreeNode 11 72 10 [2,0,1,0,8,5,6,0,4,3] [9] [] t103458 = true := by
  decide +kernel
def t103457 : CertTree := (.branch false t142918 [(1,t142919),(4,t142920),(7,t142921)])
theorem t103457_ok : checkTreeNode 11 72 10 [2,0,1,8,0,5,6,0,4,3] [] [] t103457 = true := by
  dsimp only [t103457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142918_ok,t142919_ok,t142920_ok,t142921_ok]
  decide +kernel
def t103456 : CertTree := (.branch false t142915 [(1,t142916),(3,t142917)])
theorem t103456_ok : checkTreeNode 11 72 10 [2,0,1,0,6,5,9,8,4,3] [] [] t103456 = true := by
  dsimp only [t103456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142915_ok,t142916_ok,t142917_ok]
  decide +kernel
def t103455 : CertTree := (.conflictDup 3 5 7 10)
theorem t103455_ok : checkTreeNode 11 72 10 [2,0,1,9,6,5,0,8,4,3] [] [] t103455 = true := by
  decide +kernel
def t103454 : CertTree := (.conflictDup 0 3 7 9)
theorem t103454_ok : checkTreeNode 11 72 10 [2,9,1,0,6,5,0,8,4,3] [] [] t103454 = true := by
  decide +kernel
def t103453 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103453_ok : checkTreeNode 11 72 10 [2,0,1,0,6,5,0,8,4,3] [9] [] t103453 = true := by
  decide +kernel
def t103452 : CertTree := (.conflictDup 5 7 7 9)
theorem t103452_ok : checkTreeNode 11 72 10 [2,0,1,0,6,5,8,9,4,3] [] [] t103452 = true := by
  decide +kernel
def t103451 : CertTree := (.dual 10002 [(385,p 0x54a41c520c21051a2882),(384,p 0x2a520e25061a2882),(385,p 0x2a520e2506162882)] [])
theorem t103451_ok : checkTreeNode 11 72 10 [2,0,1,9,6,5,8,0,4,3] [] [] t103451 = true := by
  decide +kernel
def t103450 : CertTree := (.conflictDup 0 2 4 6)
theorem t103450_ok : checkTreeNode 11 72 10 [2,9,1,0,6,5,8,0,4,3] [] [] t103450 = true := by
  decide +kernel
def t103449 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t103449_ok : checkTreeNode 11 72 10 [2,0,1,0,6,5,8,0,4,3] [9] [] t103449 = true := by
  decide +kernel
def t103448 : CertTree := (.branch false t142911 [(1,t142912),(6,t142913),(7,t142914)])
theorem t103448_ok : checkTreeNode 11 72 10 [2,0,1,8,6,5,0,0,4,3] [] [] t103448 = true := by
  dsimp only [t103448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142911_ok,t142912_ok,t142913_ok,t142914_ok]
  decide +kernel
def t103447 : CertTree := (.conflictDup 4 6 7 9)
theorem t103447_ok : checkTreeNode 11 72 10 [2,0,1,0,5,8,6,9,4,3] [] [] t103447 = true := by
  decide +kernel
def t103446 : CertTree := (.conflictDup 3 5 5 7)
theorem t103446_ok : checkTreeNode 11 72 10 [2,0,1,9,5,8,6,0,4,3] [] [] t103446 = true := by
  decide +kernel
def t103445 : CertTree := (.advance 1 3 t142910)
theorem t103445_ok : checkTreeNode 11 72 10 [2,9,1,0,5,8,6,0,4,3] [] [] t103445 = true := by
  dsimp only [t103445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142910_ok]
  decide +kernel
def t103444 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t103444_ok : checkTreeNode 11 72 10 [2,0,1,0,5,8,6,0,4,3] [9] [] t103444 = true := by
  decide +kernel
def t103443 : CertTree := (.branch false t142906 [(1,t142907),(5,t142908),(7,t142909)])
theorem t103443_ok : checkTreeNode 11 72 10 [2,0,1,8,5,0,6,0,4,3] [] [] t103443 = true := by
  dsimp only [t103443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142906_ok,t142907_ok,t142908_ok,t142909_ok]
  decide +kernel
def t103442 : CertTree := (.advance 0 2 t142905)
theorem t103442_ok : checkTreeNode 11 72 10 [2,8,1,0,5,0,6,0,4,3] [] [] t103442 = true := by
  dsimp only [t103442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142905_ok]
  decide +kernel
def t103441 : CertTree := (.conflictDup 5 7 7 10)
theorem t103441_ok : checkTreeNode 11 72 10 [2,0,1,0,5,6,9,8,4,3] [] [] t103441 = true := by
  decide +kernel
def t103440 : CertTree := (.conflictDup 2 5 7 10)
theorem t103440_ok : checkTreeNode 11 72 10 [2,0,1,9,5,6,0,8,4,3] [] [] t103440 = true := by
  decide +kernel
def t103439 : CertTree := (.conflictDup 0 3 7 9)
theorem t103439_ok : checkTreeNode 11 72 10 [2,9,1,0,5,6,0,8,4,3] [] [] t103439 = true := by
  decide +kernel
def t103438 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t103438_ok : checkTreeNode 11 72 10 [2,0,1,0,5,6,0,8,4,3] [9] [] t103438 = true := by
  decide +kernel
def t103437 : CertTree := (.branch false t142902 [(1,t142903),(3,t142904)])
theorem t103437_ok : checkTreeNode 11 72 10 [2,0,1,0,5,6,8,9,4,3] [] [] t103437 = true := by
  dsimp only [t103437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142902_ok,t142903_ok,t142904_ok]
  decide +kernel
def t103436 : CertTree := (.conflictDup 3 5 5 7)
theorem t103436_ok : checkTreeNode 11 72 10 [2,0,1,9,5,6,8,0,4,3] [] [] t103436 = true := by
  decide +kernel
def t103435 : CertTree := (.conflictDup 0 2 4 6)
theorem t103435_ok : checkTreeNode 11 72 10 [2,9,1,0,5,6,8,0,4,3] [] [] t103435 = true := by
  decide +kernel
def t103434 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t103434_ok : checkTreeNode 11 72 10 [2,0,1,0,5,6,8,0,4,3] [9] [] t103434 = true := by
  decide +kernel
def t103433 : CertTree := (.branch false t142898 [(1,t142899),(4,t142900),(5,t142901)])
theorem t103433_ok : checkTreeNode 11 72 10 [2,0,1,5,0,0,9,8,4,3] [] [] t103433 = true := by
  dsimp only [t103433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142898_ok,t142899_ok,t142900_ok,t142901_ok]
  decide +kernel
def t103432 : CertTree := (.branch false t142894 [(1,t142895),(4,t142896),(6,t142897)])
theorem t103432_ok : checkTreeNode 11 72 10 [2,0,1,5,0,9,0,8,4,3] [] [] t103432 = true := by
  dsimp only [t103432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142894_ok,t142895_ok,t142896_ok,t142897_ok]
  decide +kernel
def t103431 : CertTree := (.conflictDup 2 5 7 10)
theorem t103431_ok : checkTreeNode 11 72 10 [2,0,1,5,9,0,0,8,4,3] [] [] t103431 = true := by
  decide +kernel
def t103430 : CertTree := (.conflictDup 1 4 7 10)
theorem t103430_ok : checkTreeNode 11 72 10 [2,9,1,5,0,0,0,8,4,3] [] [] t103430 = true := by
  decide +kernel
def t103429 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t103429_ok : checkTreeNode 11 72 10 [2,0,1,5,0,0,0,8,4,3] [9] [] t103429 = true := by
  decide +kernel
def t103428 : CertTree := (.branch false t142890 [(1,t142891),(4,t142892),(5,t142893)])
theorem t103428_ok : checkTreeNode 11 72 10 [2,0,1,5,0,0,8,9,4,3] [] [] t103428 = true := by
  dsimp only [t103428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142890_ok,t142891_ok,t142892_ok,t142893_ok]
  decide +kernel
def t103427 : CertTree := (.branch false t142886 [(1,t142887),(4,t142888),(7,t142889)])
theorem t103427_ok : checkTreeNode 11 72 10 [2,0,1,5,0,9,8,0,4,3] [] [] t103427 = true := by
  dsimp only [t103427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142886_ok,t142887_ok,t142888_ok,t142889_ok]
  decide +kernel
def t103426 : CertTree := (.branch false t142882 [(1,t142883),(5,t142884),(7,t142885)])
theorem t103426_ok : checkTreeNode 11 72 10 [2,0,1,5,9,0,8,0,4,3] [] [] t103426 = true := by
  dsimp only [t103426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142882_ok,t142883_ok,t142884_ok,t142885_ok]
  decide +kernel
def t103425 : CertTree := (.dual 3 [(1,p 0xa42079a2948)] [])
theorem t103425_ok : checkTreeNode 11 72 10 [2,9,1,5,0,0,8,0,4,3] [] [] t103425 = true := by
  decide +kernel
def t103424 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103424_ok : checkTreeNode 11 72 10 [2,0,1,5,0,0,8,0,4,3] [9] [] t103424 = true := by
  decide +kernel
def t103423 : CertTree := (.branch false t142878 [(1,t142879),(4,t142880),(6,t142881)])
theorem t103423_ok : checkTreeNode 11 72 10 [2,0,1,5,0,8,0,9,4,3] [] [] t103423 = true := by
  dsimp only [t103423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142878_ok,t142879_ok,t142880_ok,t142881_ok]
  decide +kernel
def t103422 : CertTree := (.branch false t142874 [(1,t142875),(4,t142876),(7,t142877)])
theorem t103422_ok : checkTreeNode 11 72 10 [2,0,1,5,0,8,9,0,4,3] [] [] t103422 = true := by
  dsimp only [t103422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142874_ok,t142875_ok,t142876_ok,t142877_ok]
  decide +kernel
def t103421 : CertTree := (.branch false t142870 [(1,t142871),(6,t142872),(7,t142873)])
theorem t103421_ok : checkTreeNode 11 72 10 [2,0,1,5,9,8,0,0,4,3] [] [] t103421 = true := by
  dsimp only [t103421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142870_ok,t142871_ok,t142872_ok,t142873_ok]
  decide +kernel
def t103420 : CertTree := (.dual 5 [(1,p 0x5511ce61a2948),(1,p 0x44739c294a),(1,p 0x739c294a)] [])
theorem t103420_ok : checkTreeNode 11 72 10 [2,9,1,5,0,8,0,0,4,3] [] [] t103420 = true := by
  decide +kernel
def t103419 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t103419_ok : checkTreeNode 11 72 10 [2,0,1,5,0,8,0,0,4,3] [9] [] t103419 = true := by
  decide +kernel
def t103418 : CertTree := (.conflictDup 3 5 7 9)
theorem t103418_ok : checkTreeNode 11 72 10 [2,0,1,5,8,0,0,9,4,3] [] [] t103418 = true := by
  decide +kernel
def t103417 : CertTree := (.branch false t142866 [(1,t142867),(5,t142868),(7,t142869)])
theorem t103417_ok : checkTreeNode 11 72 10 [2,0,1,5,8,0,9,0,4,3] [] [] t103417 = true := by
  dsimp only [t103417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142866_ok,t142867_ok,t142868_ok,t142869_ok]
  decide +kernel
def t103416 : CertTree := (.branch false t142862 [(1,t142863),(6,t142864),(7,t142865)])
theorem t103416_ok : checkTreeNode 11 72 10 [2,0,1,5,8,9,0,0,4,3] [] [] t103416 = true := by
  dsimp only [t103416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142862_ok,t142863_ok,t142864_ok,t142865_ok]
  decide +kernel
def t103415 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t103415_ok : checkTreeNode 11 72 10 [2,9,1,5,8,0,0,0,4,3] [] [] t103415 = true := by
  decide +kernel
def t103414 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t103414_ok : checkTreeNode 11 72 10 [2,0,1,5,8,0,0,0,4,3] [9] [] t103414 = true := by
  decide +kernel
def t101444 : CertTree := (.conflictDup 4 6 7 9)
theorem t101444_ok : checkTreeNode 11 72 10 [0,1,3,0,6,8,0,9,5,2] [] [] t101444 = true := by
  decide +kernel
def t101443 : CertTree := (.branch false t140762 [(0,t140763),(3,t140764),(7,t140765)])
theorem t101443_ok : checkTreeNode 11 72 10 [0,1,3,0,6,8,9,0,5,2] [] [] t101443 = true := by
  dsimp only [t101443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140762_ok,t140763_ok,t140764_ok,t140765_ok]
  decide +kernel
def t101442 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e50e720b),(2,p 0x55520e60e7289),(2,p 0x2a78e7307),(1,p 0xe7385),(9,p 0x3)] [])
theorem t101442_ok : checkTreeNode 11 72 10 [0,1,3,9,6,8,0,0,5,2] [] [] t101442 = true := by
  decide +kernel
def t101441 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t101441_ok : checkTreeNode 11 72 10 [9,1,3,0,6,8,0,0,5,2] [] [] t101441 = true := by
  decide +kernel
def t101440 : CertTree := (.dual 30 [(1,p 0x55528e610728f18830a410b),(2,p 0x55520e60e728d1483084109),(2,p 0x54f1ce60a4207),(1,p 0x1ce7084205),(9,p 0x3)] [])
theorem t101440_ok : checkTreeNode 11 72 10 [0,1,3,0,6,8,0,0,5,2] [9] [] t101440 = true := by
  decide +kernel
def t64269 : CertTree := (.conflictDup 5 7 7 10)
theorem t64269_ok : checkTreeNode 11 72 9 [2,0,1,0,0,5,8,6,4,3] [] [] t64269 = true := by
  decide +kernel
def t64268 : CertTree := (.conflictDup 4 6 7 10)
theorem t64268_ok : checkTreeNode 11 72 9 [2,0,1,0,8,5,0,6,4,3] [] [] t64268 = true := by
  decide +kernel
def t64267 : CertTree := (.advance 2 4 t103462)
theorem t64267_ok : checkTreeNode 11 72 9 [2,0,1,8,0,5,0,6,4,3] [] [] t64267 = true := by
  dsimp only [t64267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103462_ok]
  decide +kernel
def t64266 : CertTree := (.conflictDup 0 2 7 9)
theorem t64266_ok : checkTreeNode 11 72 9 [2,8,1,0,0,5,0,6,4,3] [] [] t64266 = true := by
  decide +kernel
def t64265 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t64265_ok : checkTreeNode 11 72 9 [2,0,1,0,0,5,0,6,4,3] [8] [] t64265 = true := by
  decide +kernel
def t64264 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t64264_ok : checkTreeNode 11 72 9 [2,0,1,0,0,5,6,8,4,3] [] [] t64264 = true := by
  decide +kernel
def t64263 : CertTree := (.branch false t103458 [(1,t103459),(3,t103460),(7,t103461)])
theorem t64263_ok : checkTreeNode 11 72 9 [2,0,1,0,8,5,6,0,4,3] [] [] t64263 = true := by
  dsimp only [t64263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103458_ok,t103459_ok,t103460_ok,t103461_ok]
  decide +kernel
def t64262 : CertTree := (.advance 2 4 t103457)
theorem t64262_ok : checkTreeNode 11 72 9 [2,0,1,8,0,5,6,0,4,3] [] [] t64262 = true := by
  dsimp only [t64262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103457_ok]
  decide +kernel
def t64261 : CertTree := (.conflictDup 0 3 5 7)
theorem t64261_ok : checkTreeNode 11 72 9 [2,8,1,0,0,5,6,0,4,3] [] [] t64261 = true := by
  decide +kernel
def t64260 : CertTree := (.dual 7 [(1,p 0x54a41c420c3cd1483122082)] [])
theorem t64260_ok : checkTreeNode 11 72 9 [2,0,1,0,0,5,6,0,4,3] [8] [] t64260 = true := by
  decide +kernel
def t64259 : CertTree := (.branch false t103453 [(1,t103454),(3,t103455),(6,t103456)])
theorem t64259_ok : checkTreeNode 11 72 9 [2,0,1,0,6,5,0,8,4,3] [] [] t64259 = true := by
  dsimp only [t64259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103453_ok,t103454_ok,t103455_ok,t103456_ok]
  decide +kernel
def t64258 : CertTree := (.branch false t103449 [(1,t103450),(3,t103451),(7,t103452)])
theorem t64258_ok : checkTreeNode 11 72 9 [2,0,1,0,6,5,8,0,4,3] [] [] t64258 = true := by
  dsimp only [t64258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103449_ok,t103450_ok,t103451_ok,t103452_ok]
  decide +kernel
def t64257 : CertTree := (.advance 2 4 t103448)
theorem t64257_ok : checkTreeNode 11 72 9 [2,0,1,8,6,5,0,0,4,3] [] [] t64257 = true := by
  dsimp only [t64257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103448_ok]
  decide +kernel
def t64256 : CertTree := (.conflictDup 0 3 4 6)
theorem t64256_ok : checkTreeNode 11 72 9 [2,8,1,0,6,5,0,0,4,3] [] [] t64256 = true := by
  decide +kernel
def t64255 : CertTree := (.dual 13 [(1,p 0x55528e610728f1883162882),(1,p 0xa9e39cc14840e1882)] [])
theorem t64255_ok : checkTreeNode 11 72 9 [2,0,1,0,6,5,0,0,4,3] [8] [] t64255 = true := by
  decide +kernel
def t64254 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t64254_ok : checkTreeNode 11 72 9 [2,0,1,0,5,0,8,6,4,3] [] [] t64254 = true := by
  decide +kernel
def t64253 : CertTree := (.conflictDup 4 6 7 10)
theorem t64253_ok : checkTreeNode 11 72 9 [2,0,1,0,5,8,0,6,4,3] [] [] t64253 = true := by
  decide +kernel
def t64252 : CertTree := (.conflictDup 3 5 7 10)
theorem t64252_ok : checkTreeNode 11 72 9 [2,0,1,8,5,0,0,6,4,3] [] [] t64252 = true := by
  decide +kernel
def t64251 : CertTree := (.conflictDup 0 2 7 9)
theorem t64251_ok : checkTreeNode 11 72 9 [2,8,1,0,5,0,0,6,4,3] [] [] t64251 = true := by
  decide +kernel
def t64250 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t64250_ok : checkTreeNode 11 72 9 [2,0,1,0,5,0,0,6,4,3] [8] [] t64250 = true := by
  decide +kernel
def t64249 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t64249_ok : checkTreeNode 11 72 9 [2,0,1,0,5,0,6,8,4,3] [] [] t64249 = true := by
  decide +kernel
def t64248 : CertTree := (.branch false t103444 [(1,t103445),(3,t103446),(7,t103447)])
theorem t64248_ok : checkTreeNode 11 72 9 [2,0,1,0,5,8,6,0,4,3] [] [] t64248 = true := by
  dsimp only [t64248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103444_ok,t103445_ok,t103446_ok,t103447_ok]
  decide +kernel
def t64247 : CertTree := (.advance 2 4 t103443)
theorem t64247_ok : checkTreeNode 11 72 9 [2,0,1,8,5,0,6,0,4,3] [] [] t64247 = true := by
  dsimp only [t64247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103443_ok]
  decide +kernel
def t64246 : CertTree := (.advance 1 3 t103442)
theorem t64246_ok : checkTreeNode 11 72 9 [2,8,1,0,5,0,6,0,4,3] [] [] t64246 = true := by
  dsimp only [t64246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103442_ok]
  decide +kernel
def t64245 : CertTree := (.dual 7 [(1,p 0x54a41c88e628d1483122082)] [])
theorem t64245_ok : checkTreeNode 11 72 9 [2,0,1,0,5,0,6,0,4,3] [8] [] t64245 = true := by
  decide +kernel
def t64244 : CertTree := (.branch false t103438 [(1,t103439),(3,t103440),(6,t103441)])
theorem t64244_ok : checkTreeNode 11 72 9 [2,0,1,0,5,6,0,8,4,3] [] [] t64244 = true := by
  dsimp only [t64244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103438_ok,t103439_ok,t103440_ok,t103441_ok]
  decide +kernel
def t64243 : CertTree := (.branch false t103434 [(1,t103435),(3,t103436),(7,t103437)])
theorem t64243_ok : checkTreeNode 11 72 9 [2,0,1,0,5,6,8,0,4,3] [] [] t64243 = true := by
  dsimp only [t64243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103434_ok,t103435_ok,t103436_ok,t103437_ok]
  decide +kernel
def t64242 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t64242_ok : checkTreeNode 11 72 9 [2,0,1,8,5,6,0,0,4,3] [] [] t64242 = true := by
  decide +kernel
def t64241 : CertTree := (.conflictDup 0 3 4 6)
theorem t64241_ok : checkTreeNode 11 72 9 [2,8,1,0,5,6,0,0,4,3] [] [] t64241 = true := by
  decide +kernel
def t64240 : CertTree := (.dual 13 [(1,p 0x55528e610728f1883162882),(1,p 0xa9e39cc14840e1882)] [])
theorem t64240_ok : checkTreeNode 11 72 9 [2,0,1,0,5,6,0,0,4,3] [8] [] t64240 = true := by
  decide +kernel
def t64239 : CertTree := (.branch false t103429 [(1,t103430),(4,t103431),(5,t103432),(6,t103433)])
theorem t64239_ok : checkTreeNode 11 72 9 [2,0,1,5,0,0,0,8,4,3] [] [] t64239 = true := by
  dsimp only [t64239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103429_ok,t103430_ok,t103431_ok,t103432_ok,t103433_ok]
  decide +kernel
def t64238 : CertTree := (.branch false t103424 [(1,t103425),(4,t103426),(5,t103427),(7,t103428)])
theorem t64238_ok : checkTreeNode 11 72 9 [2,0,1,5,0,0,8,0,4,3] [] [] t64238 = true := by
  dsimp only [t64238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103424_ok,t103425_ok,t103426_ok,t103427_ok,t103428_ok]
  decide +kernel
def t64237 : CertTree := (.branch false t103419 [(1,t103420),(4,t103421),(6,t103422),(7,t103423)])
theorem t64237_ok : checkTreeNode 11 72 9 [2,0,1,5,0,8,0,0,4,3] [] [] t64237 = true := by
  dsimp only [t64237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103419_ok,t103420_ok,t103421_ok,t103422_ok,t103423_ok]
  decide +kernel
def t64236 : CertTree := (.branch false t103414 [(1,t103415),(5,t103416),(6,t103417),(7,t103418)])
theorem t64236_ok : checkTreeNode 11 72 9 [2,0,1,5,8,0,0,0,4,3] [] [] t64236 = true := by
  dsimp only [t64236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103414_ok,t103415_ok,t103416_ok,t103417_ok,t103418_ok]
  decide +kernel
def t64235 : CertTree := (.dual 5 [(1,p 0xaa279a2948),(1,p 0x2279a294a),(1,p 0x79a294a)] [])
theorem t64235_ok : checkTreeNode 11 72 9 [2,8,1,5,0,0,0,0,4,3] [] [] t64235 = true := by
  decide +kernel
def t64234 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t64234_ok : checkTreeNode 11 72 9 [2,0,1,5,0,0,0,0,4,3] [8] [] t64234 = true := by
  decide +kernel
def t62583 : CertTree := (.dual 10000 [(294,p 0x2a78e628b14830a4109),(1471,p 0x2278e628b1083084107),(588,p 0x1e78c62891083084107),(294,p 0xf18c6084207),(882,p 0x78c6305)] [])
theorem t62583_ok : checkTreeNode 11 72 9 [0,1,3,0,6,0,0,8,5,2] [] [] t62583 = true := by
  decide +kernel
def t62582 : CertTree := (.dual 10002 [(1667,p 0x54941c78e628b14830a4107),(1666,p 0x21080c6305),(834,p 0xc6305)] [])
theorem t62582_ok : checkTreeNode 11 72 9 [0,1,3,0,6,0,8,0,5,2] [] [] t62582 = true := by
  decide +kernel
def t62581 : CertTree := (.branch false t101440 [(0,t101441),(3,t101442),(6,t101443),(7,t101444)])
theorem t62581_ok : checkTreeNode 11 72 9 [0,1,3,0,6,8,0,0,5,2] [] [] t62581 = true := by
  dsimp only [t62581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101440_ok,t101441_ok,t101442_ok,t101443_ok,t101444_ok]
  decide +kernel
def t62580 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t62580_ok : checkTreeNode 11 72 9 [0,1,3,8,6,0,0,0,5,2] [] [] t62580 = true := by
  decide +kernel
def t62579 : CertTree := (.dual 5 [(1,p 0x2a89e318a2c420c2104),(1,p 0x113c63182108),(1,p 0x1e318c)] [])
theorem t62579_ok : checkTreeNode 11 72 9 [8,1,3,0,6,0,0,0,5,2] [] [] t62579 = true := by
  decide +kernel
def t62578 : CertTree := (.dual 30 [(1,p 0xaaaa90628f18830a410b),(2,p 0xaaa88e628d1483084109),(2,p 0x153cf18c50a4207),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t62578_ok : checkTreeNode 11 72 9 [0,1,3,0,6,0,0,0,5,2] [8] [] t62578 = true := by
  decide +kernel
def t33251 : CertTree := (.branch false t64265 [(1,t64266),(3,t64267),(4,t64268),(6,t64269)])
theorem t33251_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,0,6,4,3] [] [] t33251 = true := by
  dsimp only [t33251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64265_ok,t64266_ok,t64267_ok,t64268_ok,t64269_ok]
  decide +kernel
def t33250 : CertTree := (.branch false t64260 [(1,t64261),(3,t64262),(4,t64263),(7,t64264)])
theorem t33250_ok : checkTreeNode 11 72 8 [2,0,1,0,0,5,6,0,4,3] [] [] t33250 = true := by
  dsimp only [t33250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64260_ok,t64261_ok,t64262_ok,t64263_ok,t64264_ok]
  decide +kernel
def t33249 : CertTree := (.branch false t64255 [(1,t64256),(3,t64257),(6,t64258),(7,t64259)])
theorem t33249_ok : checkTreeNode 11 72 8 [2,0,1,0,6,5,0,0,4,3] [] [] t33249 = true := by
  dsimp only [t33249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64255_ok,t64256_ok,t64257_ok,t64258_ok,t64259_ok]
  decide +kernel
def t33248 : CertTree := (.branch false t64250 [(1,t64251),(3,t64252),(5,t64253),(6,t64254)])
theorem t33248_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,0,6,4,3] [] [] t33248 = true := by
  dsimp only [t33248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64250_ok,t64251_ok,t64252_ok,t64253_ok,t64254_ok]
  decide +kernel
def t33247 : CertTree := (.branch false t64245 [(1,t64246),(3,t64247),(5,t64248),(7,t64249)])
theorem t33247_ok : checkTreeNode 11 72 8 [2,0,1,0,5,0,6,0,4,3] [] [] t33247 = true := by
  dsimp only [t33247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64245_ok,t64246_ok,t64247_ok,t64248_ok,t64249_ok]
  decide +kernel
def t33246 : CertTree := (.branch false t64240 [(1,t64241),(3,t64242),(6,t64243),(7,t64244)])
theorem t33246_ok : checkTreeNode 11 72 8 [2,0,1,0,5,6,0,0,4,3] [] [] t33246 = true := by
  dsimp only [t33246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64240_ok,t64241_ok,t64242_ok,t64243_ok,t64244_ok]
  decide +kernel
def t33245 : CertTree := (.branch false t64234 [(1,t64235),(4,t64236),(5,t64237),(6,t64238),(7,t64239)])
theorem t33245_ok : checkTreeNode 11 72 8 [2,0,1,5,0,0,0,0,4,3] [] [] t33245 = true := by
  dsimp only [t33245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64234_ok,t64235_ok,t64236_ok,t64237_ok,t64238_ok,t64239_ok]
  decide +kernel
def t31957 : CertTree := (.branch false t62578 [(0,t62579),(3,t62580),(5,t62581),(6,t62582),(7,t62583)])
theorem t31957_ok : checkTreeNode 11 72 8 [0,1,3,0,6,0,0,0,5,2] [] [] t31957 = true := by
  dsimp only [t31957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62578_ok,t62579_ok,t62580_ok,t62581_ok,t62582_ok,t62583_ok]
  decide +kernel
def t14353 : CertTree := (.advance 8 10 t33251)
theorem t14353_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,0,6,4,3] [] [] t14353 = true := by
  dsimp only [t14353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33251_ok]
  decide +kernel
def t14352 : CertTree := (.advance 8 10 t33250)
theorem t14352_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,6,0,4,3] [] [] t14352 = true := by
  dsimp only [t14352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33250_ok]
  decide +kernel
def t14351 : CertTree := (.advance 8 10 t33249)
theorem t14351_ok : checkTreeNode 11 72 7 [2,0,1,0,6,5,0,0,4,3] [] [] t14351 = true := by
  dsimp only [t14351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33249_ok]
  decide +kernel
def t14350 : CertTree := (.conflictDup 2 4 8 10)
theorem t14350_ok : checkTreeNode 11 72 7 [2,0,1,6,0,5,0,0,4,3] [] [] t14350 = true := by
  decide +kernel
def t14349 : CertTree := (.conflictDup 1 3 8 10)
theorem t14349_ok : checkTreeNode 11 72 7 [2,6,1,0,0,5,0,0,4,3] [] [] t14349 = true := by
  decide +kernel
def t14348 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t14348_ok : checkTreeNode 11 72 7 [2,0,1,0,0,5,0,0,4,3] [6] [] t14348 = true := by
  decide +kernel
def t14347 : CertTree := (.advance 8 10 t33248)
theorem t14347_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,0,6,4,3] [] [] t14347 = true := by
  dsimp only [t14347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33248_ok]
  decide +kernel
def t14346 : CertTree := (.advance 8 10 t33247)
theorem t14346_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,6,0,4,3] [] [] t14346 = true := by
  dsimp only [t14346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33247_ok]
  decide +kernel
def t14345 : CertTree := (.advance 8 10 t33246)
theorem t14345_ok : checkTreeNode 11 72 7 [2,0,1,0,5,6,0,0,4,3] [] [] t14345 = true := by
  dsimp only [t14345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33246_ok]
  decide +kernel
def t14344 : CertTree := (.conflictDup 2 4 8 10)
theorem t14344_ok : checkTreeNode 11 72 7 [2,0,1,6,5,0,0,0,4,3] [] [] t14344 = true := by
  decide +kernel
def t14343 : CertTree := (.conflictDup 1 3 8 10)
theorem t14343_ok : checkTreeNode 11 72 7 [2,6,1,0,5,0,0,0,4,3] [] [] t14343 = true := by
  decide +kernel
def t14342 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14342_ok : checkTreeNode 11 72 7 [2,0,1,0,5,0,0,0,4,3] [6] [] t14342 = true := by
  decide +kernel
def t14341 : CertTree := (.advance 8 10 t33245)
theorem t14341_ok : checkTreeNode 11 72 7 [2,0,1,5,0,0,0,0,4,3] [] [] t14341 = true := by
  dsimp only [t14341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33245_ok]
  decide +kernel
def t13392 : CertTree := (.dual 10000 [(294,p 0x54f3cb14830a4109),(1471,p 0x44f3cb1083084107),(588,p 0x3cf3491083084107),(294,p 0x79a5884207),(882,p 0x1e68a5285)] [])
theorem t13392_ok : checkTreeNode 11 72 7 [0,1,3,0,0,0,0,6,5,2] [] [] t13392 = true := by
  decide +kernel
def t13391 : CertTree := (.dual 11 [(1,p 0xa9483913cd14830a4109),(1,p 0xa90838f3491083084107),(2,p 0x68a5285)] [])
theorem t13391_ok : checkTreeNode 11 72 7 [0,1,3,0,0,0,6,0,5,2] [] [] t13391 = true := by
  decide +kernel
def t13390 : CertTree := (.dual 10000 [(1667,p 0xaa239cc3cb1083084107),(833,p 0xa9e39cc3491083084107),(833,p 0x113c73986884207)] [])
theorem t13390_ok : checkTreeNode 11 72 7 [0,1,3,0,0,6,0,0,5,2] [] [] t13390 = true := by
  decide +kernel
def t13389 : CertTree := (.advance 8 10 t31957)
theorem t13389_ok : checkTreeNode 11 72 7 [0,1,3,0,6,0,0,0,5,2] [] [] t13389 = true := by
  dsimp only [t13389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31957_ok]
  decide +kernel
def t13388 : CertTree := (.dual 9999 [(833,p 0xaaa99e314818a30a5109),(417,p 0x55344d18a40c5189),(208,p 0x5513cd14a40a5189),(209,p 0x78c6303),(416,p 0xe7383),(3542,p 0x3)] [])
theorem t13388_ok : checkTreeNode 11 72 7 [0,1,3,6,0,0,0,0,5,2] [] [] t13388 = true := by
  decide +kernel
def t13387 : CertTree := (.conflictDup 0 2 8 10)
theorem t13387_ok : checkTreeNode 11 72 7 [6,1,3,0,0,0,0,0,5,2] [] [] t13387 = true := by
  decide +kernel
def t13386 : CertTree := (.dual 30 [(1,p 0x1555544f18830a410b),(2,p 0x155513cd1483084109),(2,p 0x2a79e68a4207),(1,p 0x79a5884205),(9,p 0x3)] [])
theorem t13386_ok : checkTreeNode 11 72 7 [0,1,3,0,0,0,0,0,5,2] [6] [] t13386 = true := by
  decide +kernel
def t4707 : CertTree := (.branch false t14348 [(1,t14349),(3,t14350),(4,t14351),(6,t14352),(7,t14353)])
theorem t4707_ok : checkTreeNode 11 72 6 [2,0,1,0,0,5,0,0,4,3] [] [] t4707 = true := by
  dsimp only [t4707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14348_ok,t14349_ok,t14350_ok,t14351_ok,t14352_ok,t14353_ok]
  decide +kernel
def t4706 : CertTree := (.branch false t14342 [(1,t14343),(3,t14344),(5,t14345),(6,t14346),(7,t14347)])
theorem t4706_ok : checkTreeNode 11 72 6 [2,0,1,0,5,0,0,0,4,3] [] [] t4706 = true := by
  dsimp only [t4706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14342_ok,t14343_ok,t14344_ok,t14345_ok,t14346_ok,t14347_ok]
  decide +kernel
def t4705 : CertTree := (.advance 2 4 t14341)
theorem t4705_ok : checkTreeNode 11 72 6 [2,0,1,5,0,0,0,0,4,3] [] [] t4705 = true := by
  dsimp only [t4705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14341_ok]
  decide +kernel
def t4704 : CertTree := (.conflictDup 0 2 8 10)
theorem t4704_ok : checkTreeNode 11 72 6 [2,5,1,0,0,0,0,0,4,3] [] [] t4704 = true := by
  decide +kernel
def t4703 : CertTree := (.dual 30 [(1,p 0x1555544f1883162882),(2,p 0x155513cd1483122082),(2,p 0x54f3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t4703_ok : checkTreeNode 11 72 6 [2,0,1,0,0,0,0,0,4,3] [5] [] t4703 = true := by
  decide +kernel
def t4331 : CertTree := (.branch false t13386 [(0,t13387),(3,t13388),(4,t13389),(5,t13390),(6,t13391),(7,t13392)])
theorem t4331_ok : checkTreeNode 11 72 6 [0,1,3,0,0,0,0,0,5,2] [] [] t4331 = true := by
  dsimp only [t4331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13386_ok,t13387_ok,t13388_ok,t13389_ok,t13390_ok,t13391_ok,t13392_ok]
  decide +kernel
end Pure11L72
