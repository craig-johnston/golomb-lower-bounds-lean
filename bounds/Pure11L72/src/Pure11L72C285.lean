import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230531 : CertTree := (.conflictDup 2 5 5 7)
theorem t230531_ok : checkTreeNode 11 72 19 [2,10,14,1,6,18,3,8,5,4] [] [] t230531 = true := by
  decide +kernel
def t230530 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t230530_ok : checkTreeNode 11 72 19 [2,10,14,1,6,0,3,8,5,4] [18] [] t230530 = true := by
  decide +kernel
def t230247 : CertTree := (.branch false t230530 [(5,t230531)])
theorem t230247_ok : checkTreeNode 11 72 18 [2,10,14,1,6,0,3,8,5,4] [] [] t230247 = true := by
  dsimp only [t230247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230530_ok,t230531_ok]
  decide +kernel
def t229637 : CertTree := (.advance 7 10 t230247)
theorem t229637_ok : checkTreeNode 11 72 17 [2,10,14,1,6,0,3,8,5,4] [] [] t229637 = true := by
  dsimp only [t229637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230247_ok]
  decide +kernel
def t228089 : CertTree := (.advance 6 9 t229637)
theorem t228089_ok : checkTreeNode 11 72 16 [2,10,14,1,6,0,3,8,5,4] [] [] t228089 = true := by
  dsimp only [t228089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229637_ok]
  decide +kernel
def t228088 : CertTree := (.conflictDup 1 4 6 10)
theorem t228088_ok : checkTreeNode 11 72 16 [2,5,15,1,10,13,3,6,8,4] [] [] t228088 = true := by
  decide +kernel
def t228087 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228087_ok : checkTreeNode 11 72 16 [2,5,0,1,10,13,3,6,8,4] [15] [] t228087 = true := by
  decide +kernel
def t225038 : CertTree := (.conflictDup 5 7 7 10)
theorem t225038_ok : checkTreeNode 11 72 15 [2,10,0,1,6,14,3,8,5,4] [] [] t225038 = true := by
  decide +kernel
def t225037 : CertTree := (.advance 2 4 t228089)
theorem t225037_ok : checkTreeNode 11 72 15 [2,10,14,1,6,0,3,8,5,4] [] [] t225037 = true := by
  dsimp only [t225037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228089_ok]
  decide +kernel
def t225036 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225036_ok : checkTreeNode 11 72 15 [2,10,0,1,6,0,3,8,5,4] [14] [] t225036 = true := by
  decide +kernel
def t225035 : CertTree := (.branch false t228087 [(2,t228088)])
theorem t225035_ok : checkTreeNode 11 72 15 [2,5,0,1,10,13,3,6,8,4] [] [] t225035 = true := by
  dsimp only [t225035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228087_ok,t228088_ok]
  decide +kernel
def t218323 : CertTree := (.branch false t225036 [(2,t225037),(5,t225038)])
theorem t218323_ok : checkTreeNode 11 72 14 [2,10,0,1,6,0,3,8,5,4] [] [] t218323 = true := by
  dsimp only [t218323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225036_ok,t225037_ok,t225038_ok]
  decide +kernel
def t218322 : CertTree := (.conflictDup 0 3 7 9)
theorem t218322_ok : checkTreeNode 11 72 14 [2,10,6,1,0,8,3,13,5,4] [] [] t218322 = true := by
  decide +kernel
def t218321 : CertTree := (.dual 9 [(1,p 0x54a41c520c)] [])
theorem t218321_ok : checkTreeNode 11 72 14 [2,10,6,1,13,8,3,0,5,4] [] [] t218321 = true := by
  decide +kernel
def t218320 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218320_ok : checkTreeNode 11 72 14 [2,10,6,1,0,8,3,0,5,4] [13] [] t218320 = true := by
  decide +kernel
def t218319 : CertTree := (.conflictDup 3 7 7 10)
theorem t218319_ok : checkTreeNode 11 72 14 [2,6,0,1,11,7,3,13,5,4] [] [] t218319 = true := by
  decide +kernel
def t218318 : CertTree := (.conflictDup 0 3 4 7)
theorem t218318_ok : checkTreeNode 11 72 14 [2,6,13,1,11,7,3,0,5,4] [] [] t218318 = true := by
  decide +kernel
def t218317 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t218317_ok : checkTreeNode 11 72 14 [2,6,0,1,11,7,3,0,5,4] [13] [] t218317 = true := by
  decide +kernel
def t218316 : CertTree := (.conflictDup 1 4 7 9)
theorem t218316_ok : checkTreeNode 11 72 14 [2,6,11,1,0,7,3,13,5,4] [] [] t218316 = true := by
  decide +kernel
def t218315 : CertTree := (.conflictDup 0 4 4 6)
theorem t218315_ok : checkTreeNode 11 72 14 [2,6,11,1,13,7,3,0,5,4] [] [] t218315 = true := by
  decide +kernel
def t218314 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218314_ok : checkTreeNode 11 72 14 [2,6,11,1,0,7,3,0,5,4] [13] [] t218314 = true := by
  decide +kernel
def t218313 : CertTree := (.conflictDup 4 7 7 9)
theorem t218313_ok : checkTreeNode 11 72 14 [2,7,0,1,11,5,3,13,6,4] [] [] t218313 = true := by
  decide +kernel
def t218312 : CertTree := (.conflictDup 1 3 3 7)
theorem t218312_ok : checkTreeNode 11 72 14 [2,7,13,1,11,5,3,0,6,4] [] [] t218312 = true := by
  decide +kernel
def t218311 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218311_ok : checkTreeNode 11 72 14 [2,7,0,1,11,5,3,0,6,4] [13] [] t218311 = true := by
  decide +kernel
def t218310 : CertTree := (.conflictDup 1 4 7 9)
theorem t218310_ok : checkTreeNode 11 72 14 [2,7,11,1,0,5,3,13,6,4] [] [] t218310 = true := by
  decide +kernel
def t218309 : CertTree := (.conflictDup 0 4 4 7)
theorem t218309_ok : checkTreeNode 11 72 14 [2,7,11,1,13,5,3,0,6,4] [] [] t218309 = true := by
  decide +kernel
def t218308 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218308_ok : checkTreeNode 11 72 14 [2,7,11,1,0,5,3,0,6,4] [13] [] t218308 = true := by
  decide +kernel
def t218307 : CertTree := (.conflictDup 5 7 7 9)
theorem t218307_ok : checkTreeNode 11 72 14 [2,8,0,1,5,13,3,9,7,4] [] [] t218307 = true := by
  decide +kernel
def t218306 : CertTree := (.conflictDup 0 3 6 10)
theorem t218306_ok : checkTreeNode 11 72 14 [2,8,13,1,5,0,3,9,7,4] [] [] t218306 = true := by
  decide +kernel
def t218305 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218305_ok : checkTreeNode 11 72 14 [2,8,0,1,5,0,3,9,7,4] [13] [] t218305 = true := by
  decide +kernel
def t218304 : CertTree := (.advance 7 9 t225035)
theorem t218304_ok : checkTreeNode 11 72 14 [2,5,0,1,10,13,3,6,8,4] [] [] t218304 = true := by
  dsimp only [t218304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225035_ok]
  decide +kernel
def t218303 : CertTree := (.conflictDup 1 3 7 10)
theorem t218303_ok : checkTreeNode 11 72 14 [2,5,13,1,10,0,3,6,8,4] [] [] t218303 = true := by
  decide +kernel
def t218302 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218302_ok : checkTreeNode 11 72 14 [2,5,0,1,10,0,3,6,8,4] [13] [] t218302 = true := by
  decide +kernel
def t218301 : CertTree := (.conflictDup 4 6 6 8)
theorem t218301_ok : checkTreeNode 11 72 14 [2,5,0,1,10,6,3,13,8,4] [] [] t218301 = true := by
  decide +kernel
def t218300 : CertTree := (.conflictDup 1 4 4 7)
theorem t218300_ok : checkTreeNode 11 72 14 [2,5,13,1,10,6,3,0,8,4] [] [] t218300 = true := by
  decide +kernel
def t218299 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218299_ok : checkTreeNode 11 72 14 [2,5,0,1,10,6,3,0,8,4] [13] [] t218299 = true := by
  decide +kernel
def t218298 : CertTree := (.conflictDup 1 4 6 8)
theorem t218298_ok : checkTreeNode 11 72 14 [2,5,10,1,0,6,3,13,8,4] [] [] t218298 = true := by
  decide +kernel
def t218297 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t218297_ok : checkTreeNode 11 72 14 [2,5,10,1,13,6,3,0,8,4] [] [] t218297 = true := by
  decide +kernel
def t218296 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218296_ok : checkTreeNode 11 72 14 [2,5,10,1,0,6,3,0,8,4] [13] [] t218296 = true := by
  decide +kernel
def t204111 : CertTree := (.advance 7 9 t218323)
theorem t204111_ok : checkTreeNode 11 72 13 [2,10,0,1,6,0,3,8,5,4] [] [] t204111 = true := by
  dsimp only [t204111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218323_ok]
  decide +kernel
def t204110 : CertTree := (.conflictDup 3 6 6 9)
theorem t204110_ok : checkTreeNode 11 72 13 [2,8,0,1,6,12,3,11,5,4] [] [] t204110 = true := by
  decide +kernel
def t204109 : CertTree := (.conflictDup 1 3 7 10)
theorem t204109_ok : checkTreeNode 11 72 13 [2,8,12,1,6,0,3,11,5,4] [] [] t204109 = true := by
  decide +kernel
def t204108 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204108_ok : checkTreeNode 11 72 13 [2,8,0,1,6,0,3,11,5,4] [12] [] t204108 = true := by
  decide +kernel
def t204107 : CertTree := (.conflictDup 3 7 7 10)
theorem t204107_ok : checkTreeNode 11 72 13 [2,8,0,1,6,11,3,12,5,4] [] [] t204107 = true := by
  decide +kernel
def t204106 : CertTree := (.conflictDup 1 3 4 7)
theorem t204106_ok : checkTreeNode 11 72 13 [2,8,12,1,6,11,3,0,5,4] [] [] t204106 = true := by
  decide +kernel
def t204105 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204105_ok : checkTreeNode 11 72 13 [2,8,0,1,6,11,3,0,5,4] [12] [] t204105 = true := by
  decide +kernel
def t204104 : CertTree := (.branch false t218320 [(4,t218321),(7,t218322)])
theorem t204104_ok : checkTreeNode 11 72 13 [2,10,6,1,0,8,3,0,5,4] [] [] t204104 = true := by
  dsimp only [t204104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218320_ok,t218321_ok,t218322_ok]
  decide +kernel
def t204103 : CertTree := (.branch false t218317 [(2,t218318),(7,t218319)])
theorem t204103_ok : checkTreeNode 11 72 13 [2,6,0,1,11,7,3,0,5,4] [] [] t204103 = true := by
  dsimp only [t204103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218317_ok,t218318_ok,t218319_ok]
  decide +kernel
def t204102 : CertTree := (.branch false t218314 [(4,t218315),(7,t218316)])
theorem t204102_ok : checkTreeNode 11 72 13 [2,6,11,1,0,7,3,0,5,4] [] [] t204102 = true := by
  dsimp only [t204102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218314_ok,t218315_ok,t218316_ok]
  decide +kernel
def t204101 : CertTree := (.branch false t218311 [(2,t218312),(7,t218313)])
theorem t204101_ok : checkTreeNode 11 72 13 [2,7,0,1,11,5,3,0,6,4] [] [] t204101 = true := by
  dsimp only [t204101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218311_ok,t218312_ok,t218313_ok]
  decide +kernel
def t204100 : CertTree := (.branch false t218308 [(4,t218309),(7,t218310)])
theorem t204100_ok : checkTreeNode 11 72 13 [2,7,11,1,0,5,3,0,6,4] [] [] t204100 = true := by
  dsimp only [t204100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218308_ok,t218309_ok,t218310_ok]
  decide +kernel
def t204099 : CertTree := (.branch false t218305 [(2,t218306),(5,t218307)])
theorem t204099_ok : checkTreeNode 11 72 13 [2,8,0,1,5,0,3,9,7,4] [] [] t204099 = true := by
  dsimp only [t204099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218305_ok,t218306_ok,t218307_ok]
  decide +kernel
def t204098 : CertTree := (.conflictDup 3 6 7 10)
theorem t204098_ok : checkTreeNode 11 72 13 [2,5,0,1,8,12,3,11,6,4] [] [] t204098 = true := by
  decide +kernel
def t204097 : CertTree := (.conflictDup 2 5 7 10)
theorem t204097_ok : checkTreeNode 11 72 13 [2,5,12,1,8,0,3,11,6,4] [] [] t204097 = true := by
  decide +kernel
def t204096 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204096_ok : checkTreeNode 11 72 13 [2,5,0,1,8,0,3,11,6,4] [12] [] t204096 = true := by
  decide +kernel
def t204095 : CertTree := (.conflictDup 4 7 7 10)
theorem t204095_ok : checkTreeNode 11 72 13 [2,5,0,1,8,11,3,12,6,4] [] [] t204095 = true := by
  decide +kernel
def t204094 : CertTree := (.conflictDup 0 3 4 6)
theorem t204094_ok : checkTreeNode 11 72 13 [2,5,12,1,8,11,3,0,6,4] [] [] t204094 = true := by
  decide +kernel
def t204093 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204093_ok : checkTreeNode 11 72 13 [2,5,0,1,8,11,3,0,6,4] [12] [] t204093 = true := by
  decide +kernel
def t204092 : CertTree := (.branch false t218302 [(2,t218303),(5,t218304)])
theorem t204092_ok : checkTreeNode 11 72 13 [2,5,0,1,10,0,3,6,8,4] [] [] t204092 = true := by
  dsimp only [t204092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218302_ok,t218303_ok,t218304_ok]
  decide +kernel
def t204091 : CertTree := (.branch false t218299 [(2,t218300),(7,t218301)])
theorem t204091_ok : checkTreeNode 11 72 13 [2,5,0,1,10,6,3,0,8,4] [] [] t204091 = true := by
  dsimp only [t204091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218299_ok,t218300_ok,t218301_ok]
  decide +kernel
def t204090 : CertTree := (.branch false t218296 [(4,t218297),(7,t218298)])
theorem t204090_ok : checkTreeNode 11 72 13 [2,5,10,1,0,6,3,0,8,4] [] [] t204090 = true := by
  dsimp only [t204090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218296_ok,t218297_ok,t218298_ok]
  decide +kernel
def t178488 : CertTree := (.advance 0 2 t204111)
theorem t178488_ok : checkTreeNode 11 72 12 [2,10,0,1,6,0,3,8,5,4] [] [] t178488 = true := by
  dsimp only [t178488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204111_ok]
  decide +kernel
def t178487 : CertTree := (.branch false t204108 [(2,t204109),(5,t204110)])
theorem t178487_ok : checkTreeNode 11 72 12 [2,8,0,1,6,0,3,11,5,4] [] [] t178487 = true := by
  dsimp only [t178487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204108_ok,t204109_ok,t204110_ok]
  decide +kernel
def t178486 : CertTree := (.branch false t204105 [(2,t204106),(7,t204107)])
theorem t178486_ok : checkTreeNode 11 72 12 [2,8,0,1,6,11,3,0,5,4] [] [] t178486 = true := by
  dsimp only [t178486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204105_ok,t204106_ok,t204107_ok]
  decide +kernel
def t178485 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t178485_ok : checkTreeNode 11 72 12 [2,8,11,1,6,0,3,0,5,4] [] [] t178485 = true := by
  decide +kernel
def t178484 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178484_ok : checkTreeNode 11 72 12 [2,8,0,1,6,0,3,0,5,4] [11] [] t178484 = true := by
  decide +kernel
def t178483 : CertTree := (.advance 0 2 t204104)
theorem t178483_ok : checkTreeNode 11 72 12 [2,10,6,1,0,8,3,0,5,4] [] [] t178483 = true := by
  dsimp only [t178483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204104_ok]
  decide +kernel
def t178482 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t178482_ok : checkTreeNode 11 72 12 [2,6,0,1,0,7,3,11,5,4] [] [] t178482 = true := by
  decide +kernel
def t178481 : CertTree := (.advance 3 5 t204103)
theorem t178481_ok : checkTreeNode 11 72 12 [2,6,0,1,11,7,3,0,5,4] [] [] t178481 = true := by
  dsimp only [t178481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204103_ok]
  decide +kernel
def t178480 : CertTree := (.advance 2 4 t204102)
theorem t178480_ok : checkTreeNode 11 72 12 [2,6,11,1,0,7,3,0,5,4] [] [] t178480 = true := by
  dsimp only [t178480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204102_ok]
  decide +kernel
def t178479 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t178479_ok : checkTreeNode 11 72 12 [2,6,0,1,0,7,3,0,5,4] [11] [] t178479 = true := by
  decide +kernel
def t178478 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t178478_ok : checkTreeNode 11 72 12 [2,7,0,1,0,5,3,11,6,4] [] [] t178478 = true := by
  decide +kernel
def t178477 : CertTree := (.advance 3 5 t204101)
theorem t178477_ok : checkTreeNode 11 72 12 [2,7,0,1,11,5,3,0,6,4] [] [] t178477 = true := by
  dsimp only [t178477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204101_ok]
  decide +kernel
def t178476 : CertTree := (.advance 2 4 t204100)
theorem t178476_ok : checkTreeNode 11 72 12 [2,7,11,1,0,5,3,0,6,4] [] [] t178476 = true := by
  dsimp only [t178476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204100_ok]
  decide +kernel
def t178475 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2)] [])
theorem t178475_ok : checkTreeNode 11 72 12 [2,7,0,1,0,5,3,0,6,4] [11] [] t178475 = true := by
  decide +kernel
def t178474 : CertTree := (.advance 6 8 t204099)
theorem t178474_ok : checkTreeNode 11 72 12 [2,8,0,1,5,0,3,9,7,4] [] [] t178474 = true := by
  dsimp only [t178474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204099_ok]
  decide +kernel
def t178473 : CertTree := (.dual 9999 [(1111,p 0x2c518828c2)] [])
theorem t178473_ok : checkTreeNode 11 72 12 [2,7,0,1,5,11,3,10,8,4] [] [] t178473 = true := by
  decide +kernel
def t178472 : CertTree := (.conflictDup 2 4 8 10)
theorem t178472_ok : checkTreeNode 11 72 12 [2,7,11,1,5,0,3,10,8,4] [] [] t178472 = true := by
  decide +kernel
def t178471 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t178471_ok : checkTreeNode 11 72 12 [2,7,0,1,5,0,3,10,8,4] [11] [] t178471 = true := by
  decide +kernel
def t178470 : CertTree := (.branch false t204096 [(2,t204097),(5,t204098)])
theorem t178470_ok : checkTreeNode 11 72 12 [2,5,0,1,8,0,3,11,6,4] [] [] t178470 = true := by
  dsimp only [t178470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204096_ok,t204097_ok,t204098_ok]
  decide +kernel
def t178469 : CertTree := (.branch false t204093 [(2,t204094),(7,t204095)])
theorem t178469_ok : checkTreeNode 11 72 12 [2,5,0,1,8,11,3,0,6,4] [] [] t178469 = true := by
  dsimp only [t178469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204093_ok,t204094_ok,t204095_ok]
  decide +kernel
def t178468 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t178468_ok : checkTreeNode 11 72 12 [2,5,11,1,8,0,3,0,6,4] [] [] t178468 = true := by
  decide +kernel
def t178467 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178467_ok : checkTreeNode 11 72 12 [2,5,0,1,8,0,3,0,6,4] [11] [] t178467 = true := by
  decide +kernel
def t178466 : CertTree := (.advance 8 10 t204092)
theorem t178466_ok : checkTreeNode 11 72 12 [2,5,0,1,10,0,3,6,8,4] [] [] t178466 = true := by
  dsimp only [t178466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204092_ok]
  decide +kernel
def t178465 : CertTree := (.advance 8 10 t204091)
theorem t178465_ok : checkTreeNode 11 72 12 [2,5,0,1,10,6,3,0,8,4] [] [] t178465 = true := by
  dsimp only [t178465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204091_ok]
  decide +kernel
def t178464 : CertTree := (.advance 8 10 t204090)
theorem t178464_ok : checkTreeNode 11 72 12 [2,5,10,1,0,6,3,0,8,4] [] [] t178464 = true := by
  dsimp only [t178464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204090_ok]
  decide +kernel
def t144609 : CertTree := (.conflictDup 3 6 7 10)
theorem t144609_ok : checkTreeNode 11 72 11 [2,0,0,1,6,10,3,8,5,4] [] [] t144609 = true := by
  decide +kernel
def t144608 : CertTree := (.conflictDup 2 5 7 10)
theorem t144608_ok : checkTreeNode 11 72 11 [2,0,10,1,6,0,3,8,5,4] [] [] t144608 = true := by
  decide +kernel
def t144607 : CertTree := (.advance 6 8 t178488)
theorem t144607_ok : checkTreeNode 11 72 11 [2,10,0,1,6,0,3,8,5,4] [] [] t144607 = true := by
  dsimp only [t144607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178488_ok]
  decide +kernel
def t144606 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t144606_ok : checkTreeNode 11 72 11 [2,0,0,1,6,0,3,8,5,4] [10] [] t144606 = true := by
  decide +kernel
def t144605 : CertTree := (.branch false t178484 [(2,t178485),(5,t178486),(7,t178487)])
theorem t144605_ok : checkTreeNode 11 72 11 [2,8,0,1,6,0,3,0,5,4] [] [] t144605 = true := by
  dsimp only [t144605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178484_ok,t178485_ok,t178486_ok,t178487_ok]
  decide +kernel
def t144604 : CertTree := (.dual 10002 [(833,p 0x1e314818a3122082),(834,p 0x1e294814a3122082)] [])
theorem t144604_ok : checkTreeNode 11 72 11 [2,0,6,1,0,8,3,10,5,4] [] [] t144604 = true := by
  decide +kernel
def t144603 : CertTree := (.conflictDup 3 5 5 7)
theorem t144603_ok : checkTreeNode 11 72 11 [2,0,6,1,10,8,3,0,5,4] [] [] t144603 = true := by
  decide +kernel
def t144602 : CertTree := (.advance 5 7 t178483)
theorem t144602_ok : checkTreeNode 11 72 11 [2,10,6,1,0,8,3,0,5,4] [] [] t144602 = true := by
  dsimp only [t144602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178483_ok]
  decide +kernel
def t144601 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t144601_ok : checkTreeNode 11 72 11 [2,0,6,1,0,8,3,0,5,4] [10] [] t144601 = true := by
  decide +kernel
def t144600 : CertTree := (.branch false t178479 [(2,t178480),(4,t178481),(7,t178482)])
theorem t144600_ok : checkTreeNode 11 72 11 [2,6,0,1,0,7,3,0,5,4] [] [] t144600 = true := by
  dsimp only [t144600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178479_ok,t178480_ok,t178481_ok,t178482_ok]
  decide +kernel
def t144599 : CertTree := (.branch false t178475 [(2,t178476),(4,t178477),(7,t178478)])
theorem t144599_ok : checkTreeNode 11 72 11 [2,7,0,1,0,5,3,0,6,4] [] [] t144599 = true := by
  dsimp only [t144599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178475_ok,t178476_ok,t178477_ok,t178478_ok]
  decide +kernel
def t144598 : CertTree := (.advance 8 10 t178474)
theorem t144598_ok : checkTreeNode 11 72 11 [2,8,0,1,5,0,3,9,7,4] [] [] t144598 = true := by
  dsimp only [t144598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178474_ok]
  decide +kernel
def t144597 : CertTree := (.branch false t178471 [(2,t178472),(5,t178473)])
theorem t144597_ok : checkTreeNode 11 72 11 [2,7,0,1,5,0,3,10,8,4] [] [] t144597 = true := by
  dsimp only [t144597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178471_ok,t178472_ok,t178473_ok]
  decide +kernel
def t144596 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c718830c2)] [])
theorem t144596_ok : checkTreeNode 11 72 11 [2,7,0,1,5,10,3,0,8,4] [] [] t144596 = true := by
  decide +kernel
def t144595 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t144595_ok : checkTreeNode 11 72 11 [2,7,10,1,5,0,3,0,8,4] [] [] t144595 = true := by
  decide +kernel
def t144594 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t144594_ok : checkTreeNode 11 72 11 [2,7,0,1,5,0,3,0,8,4] [10] [] t144594 = true := by
  decide +kernel
def t144593 : CertTree := (.branch false t178467 [(2,t178468),(5,t178469),(7,t178470)])
theorem t144593_ok : checkTreeNode 11 72 11 [2,5,0,1,8,0,3,0,6,4] [] [] t144593 = true := by
  dsimp only [t144593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178467_ok,t178468_ok,t178469_ok,t178470_ok]
  decide +kernel
def t144592 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t144592_ok : checkTreeNode 11 72 11 [2,5,0,1,0,10,3,6,8,4] [] [] t144592 = true := by
  decide +kernel
def t144591 : CertTree := (.advance 3 5 t178466)
theorem t144591_ok : checkTreeNode 11 72 11 [2,5,0,1,10,0,3,6,8,4] [] [] t144591 = true := by
  dsimp only [t144591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178466_ok]
  decide +kernel
def t144590 : CertTree := (.conflictDup 0 4 7 10)
theorem t144590_ok : checkTreeNode 11 72 11 [2,5,10,1,0,0,3,6,8,4] [] [] t144590 = true := by
  decide +kernel
def t144589 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t144589_ok : checkTreeNode 11 72 11 [2,5,0,1,0,0,3,6,8,4] [10] [] t144589 = true := by
  decide +kernel
def t144588 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t144588_ok : checkTreeNode 11 72 11 [2,5,0,1,0,6,3,10,8,4] [] [] t144588 = true := by
  decide +kernel
def t144587 : CertTree := (.advance 3 5 t178465)
theorem t144587_ok : checkTreeNode 11 72 11 [2,5,0,1,10,6,3,0,8,4] [] [] t144587 = true := by
  dsimp only [t144587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178465_ok]
  decide +kernel
def t144586 : CertTree := (.advance 2 4 t178464)
theorem t144586_ok : checkTreeNode 11 72 11 [2,5,10,1,0,6,3,0,8,4] [] [] t144586 = true := by
  dsimp only [t144586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178464_ok]
  decide +kernel
def t144585 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t144585_ok : checkTreeNode 11 72 11 [2,5,0,1,0,6,3,0,8,4] [10] [] t144585 = true := by
  decide +kernel
def t105365 : CertTree := (.branch false t144606 [(1,t144607),(2,t144608),(5,t144609)])
theorem t105365_ok : checkTreeNode 11 72 10 [2,0,0,1,6,0,3,8,5,4] [] [] t105365 = true := by
  dsimp only [t105365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144606_ok,t144607_ok,t144608_ok,t144609_ok]
  decide +kernel
def t105364 : CertTree := (.advance 0 2 t144605)
theorem t105364_ok : checkTreeNode 11 72 10 [2,8,0,1,6,0,3,0,5,4] [] [] t105364 = true := by
  dsimp only [t105364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144605_ok]
  decide +kernel
def t105363 : CertTree := (.branch false t144601 [(1,t144602),(4,t144603),(7,t144604)])
theorem t105363_ok : checkTreeNode 11 72 10 [2,0,6,1,0,8,3,0,5,4] [] [] t105363 = true := by
  dsimp only [t105363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144601_ok,t144602_ok,t144603_ok,t144604_ok]
  decide +kernel
def t105362 : CertTree := (.advance 5 7 t144600)
theorem t105362_ok : checkTreeNode 11 72 10 [2,6,0,1,0,7,3,0,5,4] [] [] t105362 = true := by
  dsimp only [t105362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144600_ok]
  decide +kernel
def t105361 : CertTree := (.advance 8 10 t144599)
theorem t105361_ok : checkTreeNode 11 72 10 [2,7,0,1,0,5,3,0,6,4] [] [] t105361 = true := by
  dsimp only [t105361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144599_ok]
  decide +kernel
def t105360 : CertTree := (.advance 0 2 t144598)
theorem t105360_ok : checkTreeNode 11 72 10 [2,8,0,1,5,0,3,9,7,4] [] [] t105360 = true := by
  dsimp only [t105360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144598_ok]
  decide +kernel
def t105359 : CertTree := (.dual 9998 [(513,p 0x1529071483094144a083c718830c2),(256,p 0x1529071483094144a0834618828c2)] [])
theorem t105359_ok : checkTreeNode 11 72 10 [2,8,0,1,5,9,3,0,7,4] [] [] t105359 = true := by
  decide +kernel
def t105358 : CertTree := (.conflictDup 0 2 2 4)
theorem t105358_ok : checkTreeNode 11 72 10 [2,8,9,1,5,0,3,0,7,4] [] [] t105358 = true := by
  decide +kernel
def t105357 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t105357_ok : checkTreeNode 11 72 10 [2,8,0,1,5,0,3,0,7,4] [9] [] t105357 = true := by
  decide +kernel
def t105356 : CertTree := (.branch false t144594 [(2,t144595),(5,t144596),(7,t144597)])
theorem t105356_ok : checkTreeNode 11 72 10 [2,7,0,1,5,0,3,0,8,4] [] [] t105356 = true := by
  dsimp only [t105356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144594_ok,t144595_ok,t144596_ok,t144597_ok]
  decide +kernel
def t105355 : CertTree := (.conflictDup 6 8 8 10)
theorem t105355_ok : checkTreeNode 11 72 10 [2,0,5,1,0,7,3,9,8,4] [] [] t105355 = true := by
  decide +kernel
def t105354 : CertTree := (.conflictDup 3 5 5 7)
theorem t105354_ok : checkTreeNode 11 72 10 [2,0,5,1,9,7,3,0,8,4] [] [] t105354 = true := by
  decide +kernel
def t105353 : CertTree := (.dual 2 [(1,p 0x112107162948)] [])
theorem t105353_ok : checkTreeNode 11 72 10 [2,9,5,1,0,7,3,0,8,4] [] [] t105353 = true := by
  decide +kernel
def t105352 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105352_ok : checkTreeNode 11 72 10 [2,0,5,1,0,7,3,0,8,4] [9] [] t105352 = true := by
  decide +kernel
def t105351 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105351_ok : checkTreeNode 11 72 10 [2,5,0,1,0,9,3,8,6,4] [] [] t105351 = true := by
  decide +kernel
def t105350 : CertTree := (.conflictDup 3 5 8 10)
theorem t105350_ok : checkTreeNode 11 72 10 [2,5,0,1,9,0,3,8,6,4] [] [] t105350 = true := by
  decide +kernel
def t105349 : CertTree := (.conflictDup 2 4 8 10)
theorem t105349_ok : checkTreeNode 11 72 10 [2,5,9,1,0,0,3,8,6,4] [] [] t105349 = true := by
  decide +kernel
def t105348 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105348_ok : checkTreeNode 11 72 10 [2,5,0,1,0,0,3,8,6,4] [9] [] t105348 = true := by
  decide +kernel
def t105347 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t105347_ok : checkTreeNode 11 72 10 [2,5,0,1,0,8,3,9,6,4] [] [] t105347 = true := by
  decide +kernel
def t105346 : CertTree := (.conflictDup 3 5 8 10)
theorem t105346_ok : checkTreeNode 11 72 10 [2,5,0,1,9,8,3,0,6,4] [] [] t105346 = true := by
  decide +kernel
def t105345 : CertTree := (.conflictDup 2 4 8 10)
theorem t105345_ok : checkTreeNode 11 72 10 [2,5,9,1,0,8,3,0,6,4] [] [] t105345 = true := by
  decide +kernel
def t105344 : CertTree := (.dual 10002 [(196,p 0x2a520e29062641483c718838c2),(588,p 0x2a520e25061e394824418820c2),(589,p 0x264a0e21061e314824418820c2)] [])
theorem t105344_ok : checkTreeNode 11 72 10 [2,5,0,1,0,8,3,0,6,4] [9] [] t105344 = true := by
  decide +kernel
def t105343 : CertTree := (.advance 8 10 t144593)
theorem t105343_ok : checkTreeNode 11 72 10 [2,5,0,1,8,0,3,0,6,4] [] [] t105343 = true := by
  dsimp only [t105343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144593_ok]
  decide +kernel
def t105342 : CertTree := (.branch false t144589 [(2,t144590),(4,t144591),(5,t144592)])
theorem t105342_ok : checkTreeNode 11 72 10 [2,5,0,1,0,0,3,6,8,4] [] [] t105342 = true := by
  dsimp only [t105342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144589_ok,t144590_ok,t144591_ok,t144592_ok]
  decide +kernel
def t105341 : CertTree := (.branch false t144585 [(2,t144586),(4,t144587),(7,t144588)])
theorem t105341_ok : checkTreeNode 11 72 10 [2,5,0,1,0,6,3,0,8,4] [] [] t105341 = true := by
  dsimp only [t105341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144585_ok,t144586_ok,t144587_ok,t144588_ok]
  decide +kernel
def t66330 : CertTree := (.advance 8 10 t105365)
theorem t66330_ok : checkTreeNode 11 72 9 [2,0,0,1,6,0,3,8,5,4] [] [] t66330 = true := by
  dsimp only [t66330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105365_ok]
  decide +kernel
def t66329 : CertTree := (.dual 10005 [(667,p 0x2a520e290614828a41079e3882),(1000,p 0xa1082)] [])
theorem t66329_ok : checkTreeNode 11 72 9 [2,0,0,1,6,8,3,0,5,4] [] [] t66329 = true := by
  decide +kernel
def t66328 : CertTree := (.conflictDup 2 4 8 10)
theorem t66328_ok : checkTreeNode 11 72 9 [2,0,8,1,6,0,3,0,5,4] [] [] t66328 = true := by
  decide +kernel
def t66327 : CertTree := (.advance 8 10 t105364)
theorem t66327_ok : checkTreeNode 11 72 9 [2,8,0,1,6,0,3,0,5,4] [] [] t66327 = true := by
  dsimp only [t66327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105364_ok]
  decide +kernel
def t66326 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t66326_ok : checkTreeNode 11 72 9 [2,0,0,1,6,0,3,0,5,4] [8] [] t66326 = true := by
  decide +kernel
def t66325 : CertTree := (.dual 10002 [(1111,p 0x89e314818a3122082),(556,p 0x89a294814a3122082)] [])
theorem t66325_ok : checkTreeNode 11 72 9 [2,0,6,1,0,0,3,8,5,4] [] [] t66325 = true := by
  decide +kernel
def t66324 : CertTree := (.advance 8 10 t105363)
theorem t66324_ok : checkTreeNode 11 72 9 [2,0,6,1,0,8,3,0,5,4] [] [] t66324 = true := by
  dsimp only [t66324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105363_ok]
  decide +kernel
def t66323 : CertTree := (.conflictDup 3 5 8 10)
theorem t66323_ok : checkTreeNode 11 72 9 [2,0,6,1,8,0,3,0,5,4] [] [] t66323 = true := by
  decide +kernel
def t66322 : CertTree := (.dual 10002 [(1429,p 0xa92838f2c52902946),(2857,p 0x84207962948),(1428,p 0x318c)] [])
theorem t66322_ok : checkTreeNode 11 72 9 [2,8,6,1,0,0,3,0,5,4] [] [] t66322 = true := by
  decide +kernel
def t66321 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t66321_ok : checkTreeNode 11 72 9 [2,0,6,1,0,0,3,0,5,4] [8] [] t66321 = true := by
  decide +kernel
def t66320 : CertTree := (.advance 8 10 t105362)
theorem t66320_ok : checkTreeNode 11 72 9 [2,6,0,1,0,7,3,0,5,4] [] [] t66320 = true := by
  dsimp only [t66320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105362_ok]
  decide +kernel
def t66319 : CertTree := (.advance 0 2 t105361)
theorem t66319_ok : checkTreeNode 11 72 9 [2,7,0,1,0,5,3,0,6,4] [] [] t66319 = true := by
  dsimp only [t66319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105361_ok]
  decide +kernel
def t66318 : CertTree := (.conflictDup 6 8 8 10)
theorem t66318_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,3,8,7,4] [] [] t66318 = true := by
  decide +kernel
def t66317 : CertTree := (.conflictDup 5 7 8 10)
theorem t66317_ok : checkTreeNode 11 72 9 [2,0,0,1,5,8,3,0,7,4] [] [] t66317 = true := by
  decide +kernel
def t66316 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t66316_ok : checkTreeNode 11 72 9 [2,0,8,1,5,0,3,0,7,4] [] [] t66316 = true := by
  decide +kernel
def t66315 : CertTree := (.branch false t105357 [(2,t105358),(5,t105359),(7,t105360)])
theorem t66315_ok : checkTreeNode 11 72 9 [2,8,0,1,5,0,3,0,7,4] [] [] t66315 = true := by
  dsimp only [t66315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105357_ok,t105358_ok,t105359_ok,t105360_ok]
  decide +kernel
def t66314 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t66314_ok : checkTreeNode 11 72 9 [2,0,0,1,5,0,3,0,7,4] [8] [] t66314 = true := by
  decide +kernel
def t66313 : CertTree := (.advance 0 2 t105356)
theorem t66313_ok : checkTreeNode 11 72 9 [2,7,0,1,5,0,3,0,8,4] [] [] t66313 = true := by
  dsimp only [t66313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105356_ok]
  decide +kernel
def t66312 : CertTree := (.dual 10000 [(741,p 0x54a4a0524e4c831441882c518828c2),(370,p 0x54a4a0524e44731439882c518828c2),(2593,p 0x4a52)] [])
theorem t66312_ok : checkTreeNode 11 72 9 [2,7,0,1,5,0,3,8,0,4] [] [] t66312 = true := by
  decide +kernel
def t66311 : CertTree := (.dual 10 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x4a52)] [])
theorem t66311_ok : checkTreeNode 11 72 9 [2,7,0,1,5,8,3,0,0,4] [] [] t66311 = true := by
  decide +kernel
def t66310 : CertTree := (.conflictDup 0 2 2 4)
theorem t66310_ok : checkTreeNode 11 72 9 [2,7,8,1,5,0,3,0,0,4] [] [] t66310 = true := by
  decide +kernel
def t66309 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t66309_ok : checkTreeNode 11 72 9 [2,7,0,1,5,0,3,0,0,4] [8] [] t66309 = true := by
  decide +kernel
def t66308 : CertTree := (.conflictDup 6 8 8 10)
theorem t66308_ok : checkTreeNode 11 72 9 [2,0,5,1,0,0,3,8,7,4] [] [] t66308 = true := by
  decide +kernel
def t66307 : CertTree := (.conflictDup 5 7 8 10)
theorem t66307_ok : checkTreeNode 11 72 9 [2,0,5,1,0,8,3,0,7,4] [] [] t66307 = true := by
  decide +kernel
def t66306 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t66306_ok : checkTreeNode 11 72 9 [2,0,5,1,8,0,3,0,7,4] [] [] t66306 = true := by
  decide +kernel
def t66305 : CertTree := (.dual 8 [(1,p 0xa9483913c62902946),(1,p 0x84207962948)] [])
theorem t66305_ok : checkTreeNode 11 72 9 [2,8,5,1,0,0,3,0,7,4] [] [] t66305 = true := by
  decide +kernel
def t66304 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t66304_ok : checkTreeNode 11 72 9 [2,0,5,1,0,0,3,0,7,4] [8] [] t66304 = true := by
  decide +kernel
def t66303 : CertTree := (.branch false t105352 [(1,t105353),(4,t105354),(7,t105355)])
theorem t66303_ok : checkTreeNode 11 72 9 [2,0,5,1,0,7,3,0,8,4] [] [] t66303 = true := by
  dsimp only [t66303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105352_ok,t105353_ok,t105354_ok,t105355_ok]
  decide +kernel
def t66302 : CertTree := (.dual 10003 [(102,p 0x54a4a0524e292622394818a3162882),(1225,p 0x54a4a0524e25261e314818a3122082),(306,p 0x525214a5122082)] [])
theorem t66302_ok : checkTreeNode 11 72 9 [2,0,5,1,0,7,3,8,0,4] [] [] t66302 = true := by
  decide +kernel
def t66301 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t66301_ok : checkTreeNode 11 72 9 [2,0,5,1,8,7,3,0,0,4] [] [] t66301 = true := by
  decide +kernel
def t66300 : CertTree := (.conflictDup 0 2 5 7)
theorem t66300_ok : checkTreeNode 11 72 9 [2,8,5,1,0,7,3,0,0,4] [] [] t66300 = true := by
  decide +kernel
def t66299 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t66299_ok : checkTreeNode 11 72 9 [2,0,5,1,0,7,3,0,0,4] [8] [] t66299 = true := by
  decide +kernel
def t66298 : CertTree := (.branch false t105348 [(2,t105349),(4,t105350),(5,t105351)])
theorem t66298_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,3,8,6,4] [] [] t66298 = true := by
  dsimp only [t66298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105348_ok,t105349_ok,t105350_ok,t105351_ok]
  decide +kernel
def t66297 : CertTree := (.branch false t105344 [(2,t105345),(4,t105346),(7,t105347)])
theorem t66297_ok : checkTreeNode 11 72 9 [2,5,0,1,0,8,3,0,6,4] [] [] t66297 = true := by
  dsimp only [t66297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105344_ok,t105345_ok,t105346_ok,t105347_ok]
  decide +kernel
def t66296 : CertTree := (.advance 3 5 t105343)
theorem t66296_ok : checkTreeNode 11 72 9 [2,5,0,1,8,0,3,0,6,4] [] [] t66296 = true := by
  dsimp only [t66296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105343_ok]
  decide +kernel
def t66295 : CertTree := (.dual 11 [(1,p 0x54a41c8962948),(4,p 0x84207962948)] [])
theorem t66295_ok : checkTreeNode 11 72 9 [2,5,8,1,0,0,3,0,6,4] [] [] t66295 = true := by
  decide +kernel
def t66294 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t66294_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,3,0,6,4] [8] [] t66294 = true := by
  decide +kernel
def t66293 : CertTree := (.advance 6 8 t105342)
theorem t66293_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,3,6,8,4] [] [] t66293 = true := by
  dsimp only [t66293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105342_ok]
  decide +kernel
def t66292 : CertTree := (.dual 7 [(1,p 0x54a4a0524e25261e39482c418820c2)] [])
theorem t66292_ok : checkTreeNode 11 72 9 [2,5,0,1,0,8,3,6,0,4] [] [] t66292 = true := by
  decide +kernel
def t66291 : CertTree := (.conflictDup 3 5 6 8)
theorem t66291_ok : checkTreeNode 11 72 9 [2,5,0,1,8,0,3,6,0,4] [] [] t66291 = true := by
  decide +kernel
def t66290 : CertTree := (.conflictDup 2 4 6 8)
theorem t66290_ok : checkTreeNode 11 72 9 [2,5,8,1,0,0,3,6,0,4] [] [] t66290 = true := by
  decide +kernel
def t66289 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t66289_ok : checkTreeNode 11 72 9 [2,5,0,1,0,0,3,6,0,4] [8] [] t66289 = true := by
  decide +kernel
def t66288 : CertTree := (.advance 5 7 t105341)
theorem t66288_ok : checkTreeNode 11 72 9 [2,5,0,1,0,6,3,0,8,4] [] [] t66288 = true := by
  dsimp only [t66288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105341_ok]
  decide +kernel
def t66287 : CertTree := (.dual 7 [(1,p 0x54a4a0524e25261e39482c418820c2)] [])
theorem t66287_ok : checkTreeNode 11 72 9 [2,5,0,1,0,6,3,8,0,4] [] [] t66287 = true := by
  decide +kernel
def t66286 : CertTree := (.conflictDup 3 5 5 7)
theorem t66286_ok : checkTreeNode 11 72 9 [2,5,0,1,8,6,3,0,0,4] [] [] t66286 = true := by
  decide +kernel
def t66285 : CertTree := (.conflictDup 2 4 5 7)
theorem t66285_ok : checkTreeNode 11 72 9 [2,5,8,1,0,6,3,0,0,4] [] [] t66285 = true := by
  decide +kernel
def t66284 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t66284_ok : checkTreeNode 11 72 9 [2,5,0,1,0,6,3,0,0,4] [8] [] t66284 = true := by
  decide +kernel
def t35108 : CertTree := (.branch false t66326 [(1,t66327),(2,t66328),(5,t66329),(7,t66330)])
theorem t35108_ok : checkTreeNode 11 72 8 [2,0,0,1,6,0,3,0,5,4] [] [] t35108 = true := by
  dsimp only [t35108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66326_ok,t66327_ok,t66328_ok,t66329_ok,t66330_ok]
  decide +kernel
def t35107 : CertTree := (.branch false t66321 [(1,t66322),(4,t66323),(5,t66324),(7,t66325)])
theorem t35107_ok : checkTreeNode 11 72 8 [2,0,6,1,0,0,3,0,5,4] [] [] t35107 = true := by
  dsimp only [t35107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66321_ok,t66322_ok,t66323_ok,t66324_ok,t66325_ok]
  decide +kernel
def t35106 : CertTree := (.dual 2 [(1,p 0xf2c529020c6)] [])
theorem t35106_ok : checkTreeNode 11 72 8 [2,6,0,1,0,0,3,7,5,4] [] [] t35106 = true := by
  decide +kernel
def t35105 : CertTree := (.advance 0 2 t66320)
theorem t35105_ok : checkTreeNode 11 72 8 [2,6,0,1,0,7,3,0,5,4] [] [] t35105 = true := by
  dsimp only [t35105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66320_ok]
  decide +kernel
def t35104 : CertTree := (.conflictDup 0 2 3 5)
theorem t35104_ok : checkTreeNode 11 72 8 [2,6,0,1,7,0,3,0,5,4] [] [] t35104 = true := by
  decide +kernel
def t35103 : CertTree := (.conflictDup 0 2 2 4)
theorem t35103_ok : checkTreeNode 11 72 8 [2,6,7,1,0,0,3,0,5,4] [] [] t35103 = true := by
  decide +kernel
def t35102 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t35102_ok : checkTreeNode 11 72 8 [2,6,0,1,0,0,3,0,5,4] [7] [] t35102 = true := by
  decide +kernel
def t35101 : CertTree := (.conflictDup 6 8 8 10)
theorem t35101_ok : checkTreeNode 11 72 8 [2,0,0,1,0,5,3,7,6,4] [] [] t35101 = true := by
  decide +kernel
def t35100 : CertTree := (.conflictDup 3 5 5 7)
theorem t35100_ok : checkTreeNode 11 72 8 [2,0,0,1,7,5,3,0,6,4] [] [] t35100 = true := by
  decide +kernel
def t35099 : CertTree := (.conflictDup 2 4 5 7)
theorem t35099_ok : checkTreeNode 11 72 8 [2,0,7,1,0,5,3,0,6,4] [] [] t35099 = true := by
  decide +kernel
def t35098 : CertTree := (.advance 5 7 t66319)
theorem t35098_ok : checkTreeNode 11 72 8 [2,7,0,1,0,5,3,0,6,4] [] [] t35098 = true := by
  dsimp only [t35098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66319_ok]
  decide +kernel
def t35097 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t35097_ok : checkTreeNode 11 72 8 [2,0,0,1,0,5,3,0,6,4] [7] [] t35097 = true := by
  decide +kernel
def t35096 : CertTree := (.branch false t66314 [(1,t66315),(2,t66316),(5,t66317),(7,t66318)])
theorem t35096_ok : checkTreeNode 11 72 8 [2,0,0,1,5,0,3,0,7,4] [] [] t35096 = true := by
  dsimp only [t35096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66314_ok,t66315_ok,t66316_ok,t66317_ok,t66318_ok]
  decide +kernel
def t35095 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c89062883105962882),(556,p 0x25290a1082)] [])
theorem t35095_ok : checkTreeNode 11 72 8 [2,0,0,1,5,0,3,7,0,4] [] [] t35095 = true := by
  decide +kernel
def t35094 : CertTree := (.dual 8 [(1,p 0x2aa9483884185922082),(1,p 0x54842038a1082)] [])
theorem t35094_ok : checkTreeNode 11 72 8 [2,0,0,1,5,7,3,0,0,4] [] [] t35094 = true := by
  decide +kernel
def t35093 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t35093_ok : checkTreeNode 11 72 8 [2,0,7,1,5,0,3,0,0,4] [] [] t35093 = true := by
  decide +kernel
def t35092 : CertTree := (.branch false t66309 [(2,t66310),(5,t66311),(7,t66312),(8,t66313)])
theorem t35092_ok : checkTreeNode 11 72 8 [2,7,0,1,5,0,3,0,0,4] [] [] t35092 = true := by
  dsimp only [t35092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66309_ok,t66310_ok,t66311_ok,t66312_ok,t66313_ok]
  decide +kernel
def t35091 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873106962882),(2,p 0x1554a41c88e62863105922082),(2,p 0x2a52103c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t35091_ok : checkTreeNode 11 72 8 [2,0,0,1,5,0,3,0,0,4] [7] [] t35091 = true := by
  decide +kernel
def t35090 : CertTree := (.branch false t66304 [(1,t66305),(4,t66306),(5,t66307),(7,t66308)])
theorem t35090_ok : checkTreeNode 11 72 8 [2,0,5,1,0,0,3,0,7,4] [] [] t35090 = true := by
  dsimp only [t35090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66304_ok,t66305_ok,t66306_ok,t66307_ok,t66308_ok]
  decide +kernel
def t35089 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t35089_ok : checkTreeNode 11 72 8 [2,0,5,1,0,0,3,7,0,4] [] [] t35089 = true := by
  decide +kernel
def t35088 : CertTree := (.branch false t66299 [(1,t66300),(4,t66301),(7,t66302),(8,t66303)])
theorem t35088_ok : checkTreeNode 11 72 8 [2,0,5,1,0,7,3,0,0,4] [] [] t35088 = true := by
  dsimp only [t35088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66299_ok,t66300_ok,t66301_ok,t66302_ok,t66303_ok]
  decide +kernel
def t35087 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t35087_ok : checkTreeNode 11 72 8 [2,0,5,1,7,0,3,0,0,4] [] [] t35087 = true := by
  decide +kernel
def t35086 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t35086_ok : checkTreeNode 11 72 8 [2,7,5,1,0,0,3,0,0,4] [] [] t35086 = true := by
  decide +kernel
def t35085 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t35085_ok : checkTreeNode 11 72 8 [2,0,5,1,0,0,3,0,0,4] [7] [] t35085 = true := by
  decide +kernel
def t35084 : CertTree := (.branch false t66294 [(2,t66295),(4,t66296),(5,t66297),(7,t66298)])
theorem t35084_ok : checkTreeNode 11 72 8 [2,5,0,1,0,0,3,0,6,4] [] [] t35084 = true := by
  dsimp only [t35084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66294_ok,t66295_ok,t66296_ok,t66297_ok,t66298_ok]
  decide +kernel
def t35083 : CertTree := (.branch false t66289 [(2,t66290),(4,t66291),(5,t66292),(8,t66293)])
theorem t35083_ok : checkTreeNode 11 72 8 [2,5,0,1,0,0,3,6,0,4] [] [] t35083 = true := by
  dsimp only [t35083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66289_ok,t66290_ok,t66291_ok,t66292_ok,t66293_ok]
  decide +kernel
def t35082 : CertTree := (.branch false t66284 [(2,t66285),(4,t66286),(7,t66287),(8,t66288)])
theorem t35082_ok : checkTreeNode 11 72 8 [2,5,0,1,0,6,3,0,0,4] [] [] t35082 = true := by
  dsimp only [t35082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66284_ok,t66285_ok,t66286_ok,t66287_ok,t66288_ok]
  decide +kernel
def t15684 : CertTree := (.conflictDup 6 8 8 10)
theorem t15684_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,3,6,5,4] [] [] t15684 = true := by
  decide +kernel
def t15683 : CertTree := (.conflictDup 5 7 8 10)
theorem t15683_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,3,0,5,4] [] [] t15683 = true := by
  decide +kernel
def t15682 : CertTree := (.advance 3 5 t35108)
theorem t15682_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,3,0,5,4] [] [] t15682 = true := by
  dsimp only [t15682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35108_ok]
  decide +kernel
def t15681 : CertTree := (.advance 2 4 t35107)
theorem t15681_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,3,0,5,4] [] [] t15681 = true := by
  dsimp only [t15681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35107_ok]
  decide +kernel
def t15680 : CertTree := (.branch false t35102 [(2,t35103),(4,t35104),(5,t35105),(7,t35106)])
theorem t15680_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,3,0,5,4] [] [] t15680 = true := by
  dsimp only [t15680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35102_ok,t35103_ok,t35104_ok,t35105_ok,t35106_ok]
  decide +kernel
def t15679 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t15679_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,3,0,5,4] [6] [] t15679 = true := by
  decide +kernel
def t15678 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t15678_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,3,5,6,4] [] [] t15678 = true := by
  decide +kernel
def t15677 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905922082),(1,p 0x54a4a0524e3c62905922082),(1,p 0x54a4a0524e3c62904922082)] [])
theorem t15677_ok : checkTreeNode 11 72 7 [2,0,0,1,0,6,3,5,0,4] [] [] t15677 = true := by
  decide +kernel
def t15676 : CertTree := (.dual 9997 [(588,p 0xa94940a49c99062883105962882),(588,p 0xa94940a49c88e62873105962082),(1177,p 0x94a41084),(1176,p 0x4a52)] [])
theorem t15676_ok : checkTreeNode 11 72 7 [2,0,0,1,6,0,3,5,0,4] [] [] t15676 = true := by
  decide +kernel
def t15675 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t15675_ok : checkTreeNode 11 72 7 [2,0,6,1,0,0,3,5,0,4] [] [] t15675 = true := by
  decide +kernel
def t15674 : CertTree := (.conflictDup 0 2 6 8)
theorem t15674_ok : checkTreeNode 11 72 7 [2,6,0,1,0,0,3,5,0,4] [] [] t15674 = true := by
  decide +kernel
def t15673 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t15673_ok : checkTreeNode 11 72 7 [2,0,0,1,0,0,3,5,0,4] [6] [] t15673 = true := by
  decide +kernel
def t15672 : CertTree := (.branch false t35097 [(1,t35098),(2,t35099),(4,t35100),(7,t35101)])
theorem t15672_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,3,0,6,4] [] [] t15672 = true := by
  dsimp only [t15672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35097_ok,t35098_ok,t35099_ok,t35100_ok,t35101_ok]
  decide +kernel
def t15671 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905922082),(1,p 0x54a4a0524e3c62905922082),(1,p 0x54a4a0524e3c62904922082)] [])
theorem t15671_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,3,6,0,4] [] [] t15671 = true := by
  decide +kernel
def t15670 : CertTree := (.dual 9998 [(690,p 0xaaa520e25061082884106962882),(344,p 0x2aa9483884185962882),(690,p 0x1321080a1082),(345,p 0x94a41084)] [])
theorem t15670_ok : checkTreeNode 11 72 7 [2,0,0,1,6,5,3,0,0,4] [] [] t15670 = true := by
  decide +kernel
def t15669 : CertTree := (.dual 10002 [(1071,p 0xaaa520e25061e394818a3122082),(358,p 0x553210710830d18a4122082),(714,p 0x29290a1082)] [])
theorem t15669_ok : checkTreeNode 11 72 7 [2,0,6,1,0,5,3,0,0,4] [] [] t15669 = true := by
  decide +kernel
def t15668 : CertTree := (.conflictDup 0 2 5 7)
theorem t15668_ok : checkTreeNode 11 72 7 [2,6,0,1,0,5,3,0,0,4] [] [] t15668 = true := by
  decide +kernel
def t15667 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t15667_ok : checkTreeNode 11 72 7 [2,0,0,1,0,5,3,0,0,4] [6] [] t15667 = true := by
  decide +kernel
def t15666 : CertTree := (.branch false t35091 [(1,t35092),(2,t35093),(5,t35094),(7,t35095),(8,t35096)])
theorem t15666_ok : checkTreeNode 11 72 7 [2,0,0,1,5,0,3,0,0,4] [] [] t15666 = true := by
  dsimp only [t15666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35091_ok,t35092_ok,t35093_ok,t35094_ok,t35095_ok,t35096_ok]
  decide +kernel
def t15665 : CertTree := (.branch false t35085 [(1,t35086),(4,t35087),(5,t35088),(7,t35089),(8,t35090)])
theorem t15665_ok : checkTreeNode 11 72 7 [2,0,5,1,0,0,3,0,0,4] [] [] t15665 = true := by
  dsimp only [t15665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35085_ok,t35086_ok,t35087_ok,t35088_ok,t35089_ok,t35090_ok]
  decide +kernel
def t15664 : CertTree := (.advance 0 2 t35084)
theorem t15664_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,3,0,6,4] [] [] t15664 = true := by
  dsimp only [t15664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35084_ok]
  decide +kernel
def t15663 : CertTree := (.advance 0 2 t35083)
theorem t15663_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,3,6,0,4] [] [] t15663 = true := by
  dsimp only [t15663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35083_ok]
  decide +kernel
def t15662 : CertTree := (.advance 0 2 t35082)
theorem t15662_ok : checkTreeNode 11 72 7 [2,5,0,1,0,6,3,0,0,4] [] [] t15662 = true := by
  dsimp only [t15662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35082_ok]
  decide +kernel
def t15661 : CertTree := (.conflictDup 0 2 3 5)
theorem t15661_ok : checkTreeNode 11 72 7 [2,5,0,1,6,0,3,0,0,4] [] [] t15661 = true := by
  decide +kernel
def t15660 : CertTree := (.conflictDup 0 2 2 4)
theorem t15660_ok : checkTreeNode 11 72 7 [2,5,6,1,0,0,3,0,0,4] [] [] t15660 = true := by
  decide +kernel
def t15659 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t15659_ok : checkTreeNode 11 72 7 [2,5,0,1,0,0,3,0,0,4] [6] [] t15659 = true := by
  decide +kernel
def t5375 : CertTree := (.branch false t15679 [(1,t15680),(2,t15681),(4,t15682),(5,t15683),(7,t15684)])
theorem t5375_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,3,0,5,4] [] [] t5375 = true := by
  dsimp only [t5375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15679_ok,t15680_ok,t15681_ok,t15682_ok,t15683_ok,t15684_ok]
  decide +kernel
def t5374 : CertTree := (.branch false t15673 [(1,t15674),(2,t15675),(4,t15676),(5,t15677),(8,t15678)])
theorem t5374_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,3,5,0,4] [] [] t5374 = true := by
  dsimp only [t5374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15673_ok,t15674_ok,t15675_ok,t15676_ok,t15677_ok,t15678_ok]
  decide +kernel
def t5373 : CertTree := (.branch false t15667 [(1,t15668),(2,t15669),(4,t15670),(7,t15671),(8,t15672)])
theorem t5373_ok : checkTreeNode 11 72 6 [2,0,0,1,0,5,3,0,0,4] [] [] t5373 = true := by
  dsimp only [t5373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15667_ok,t15668_ok,t15669_ok,t15670_ok,t15671_ok,t15672_ok]
  decide +kernel
def t5372 : CertTree := (.advance 3 5 t15666)
theorem t5372_ok : checkTreeNode 11 72 6 [2,0,0,1,5,0,3,0,0,4] [] [] t5372 = true := by
  dsimp only [t5372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15666_ok]
  decide +kernel
def t5371 : CertTree := (.advance 2 4 t15665)
theorem t5371_ok : checkTreeNode 11 72 6 [2,0,5,1,0,0,3,0,0,4] [] [] t5371 = true := by
  dsimp only [t5371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15665_ok]
  decide +kernel
def t5370 : CertTree := (.branch false t15659 [(2,t15660),(4,t15661),(5,t15662),(7,t15663),(8,t15664)])
theorem t5370_ok : checkTreeNode 11 72 6 [2,5,0,1,0,0,3,0,0,4] [] [] t5370 = true := by
  dsimp only [t5370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15659_ok,t15660_ok,t15661_ok,t15662_ok,t15663_ok,t15664_ok]
  decide +kernel
def t5369 : CertTree := (.dual 30 [(1,p 0x2aa9483954472906962882),(2,p 0x2aa9483913c62905922082),(2,p 0xa94840f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t5369_ok : checkTreeNode 11 72 6 [2,0,0,1,0,0,3,0,0,4] [5] [] t5369 = true := by
  decide +kernel
def t1434 : CertTree := (.dual 30 [(1,p 0xaaa52505554472906962882),(2,p 0xaaa52505513c62905922082),(2,p 0xaaa52503cf34529038e1882),(1,p 0x2a52523cd14a50a1082),(9,p 0x5294)] [])
theorem t1434_ok : checkTreeNode 11 72 5 [2,0,0,1,0,0,0,3,0,0] [4] [] t1434 = true := by
  decide +kernel
def t1433 : CertTree := (.branch false t5369 [(1,t5370),(2,t5371),(4,t5372),(5,t5373),(7,t5374),(8,t5375)])
theorem t1433_ok : checkTreeNode 11 72 5 [2,0,0,1,0,0,3,0,0,4] [] [] t1433 = true := by
  dsimp only [t1433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5369_ok,t5370_ok,t5371_ok,t5372_ok,t5373_ok,t5374_ok,t5375_ok]
  decide +kernel
end Pure11L72
