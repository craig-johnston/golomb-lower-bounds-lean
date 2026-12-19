import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229406 : CertTree := (.conflictDup 3 5 7 10)
theorem t229406_ok : checkTreeNode 11 72 17 [2,1,9,16,6,8,7,4,13,5] [] [] t229406 = true := by
  decide +kernel
def t229405 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229405_ok : checkTreeNode 11 72 17 [2,1,9,0,6,8,7,4,13,5] [16] [] t229405 = true := by
  decide +kernel
def t229404 : CertTree := (.conflictDup 2 4 6 8)
theorem t229404_ok : checkTreeNode 11 72 17 [2,1,8,12,6,7,16,4,10,5] [] [] t229404 = true := by
  decide +kernel
def t229403 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229403_ok : checkTreeNode 11 72 17 [2,1,8,12,6,7,0,4,10,5] [16] [] t229403 = true := by
  decide +kernel
def t227511 : CertTree := (.branch false t229405 [(3,t229406)])
theorem t227511_ok : checkTreeNode 11 72 16 [2,1,9,0,6,8,7,4,13,5] [] [] t227511 = true := by
  dsimp only [t227511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229405_ok,t229406_ok]
  decide +kernel
def t227510 : CertTree := (.branch false t229403 [(6,t229404)])
theorem t227510_ok : checkTreeNode 11 72 16 [2,1,8,12,6,7,0,4,10,5] [] [] t227510 = true := by
  dsimp only [t227510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229403_ok,t229404_ok]
  decide +kernel
def t227509 : CertTree := (.conflictDup 1 3 7 10)
theorem t227509_ok : checkTreeNode 11 72 16 [2,1,15,6,8,10,9,4,7,5] [] [] t227509 = true := by
  decide +kernel
def t227508 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t227508_ok : checkTreeNode 11 72 16 [2,1,0,6,8,10,9,4,7,5] [15] [] t227508 = true := by
  decide +kernel
def t223930 : CertTree := (.advance 5 7 t227511)
theorem t223930_ok : checkTreeNode 11 72 15 [2,1,9,0,6,8,7,4,13,5] [] [] t223930 = true := by
  dsimp only [t223930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227511_ok]
  decide +kernel
def t223929 : CertTree := (.advance 8 10 t227510)
theorem t223929_ok : checkTreeNode 11 72 15 [2,1,8,12,6,7,0,4,10,5] [] [] t223929 = true := by
  dsimp only [t223929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227510_ok]
  decide +kernel
def t223928 : CertTree := (.conflictDup 3 5 7 10)
theorem t223928_ok : checkTreeNode 11 72 15 [2,1,7,14,6,12,9,4,11,5] [] [] t223928 = true := by
  decide +kernel
def t223927 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t223927_ok : checkTreeNode 11 72 15 [2,1,7,0,6,12,9,4,11,5] [14] [] t223927 = true := by
  decide +kernel
def t223926 : CertTree := (.branch false t227508 [(2,t227509)])
theorem t223926_ok : checkTreeNode 11 72 15 [2,1,0,6,8,10,9,4,7,5] [] [] t223926 = true := by
  dsimp only [t223926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227508_ok,t227509_ok]
  decide +kernel
def t215484 : CertTree := (.advance 4 6 t223930)
theorem t215484_ok : checkTreeNode 11 72 14 [2,1,9,0,6,8,7,4,13,5] [] [] t215484 = true := by
  dsimp only [t215484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223930_ok]
  decide +kernel
def t215483 : CertTree := (.conflictDup 3 5 5 8)
theorem t215483_ok : checkTreeNode 11 72 14 [2,1,9,13,6,8,7,4,0,5] [] [] t215483 = true := by
  decide +kernel
def t215482 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t215482_ok : checkTreeNode 11 72 14 [2,1,9,0,6,8,7,4,0,5] [13] [] t215482 = true := by
  decide +kernel
def t215481 : CertTree := (.advance 7 9 t223929)
theorem t215481_ok : checkTreeNode 11 72 14 [2,1,8,12,6,7,0,4,10,5] [] [] t215481 = true := by
  dsimp only [t215481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223929_ok]
  decide +kernel
def t215480 : CertTree := (.branch false t223927 [(3,t223928)])
theorem t215480_ok : checkTreeNode 11 72 14 [2,1,7,0,6,12,9,4,11,5] [] [] t215480 = true := by
  dsimp only [t215480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223927_ok,t223928_ok]
  decide +kernel
def t215479 : CertTree := (.conflictDup 0 3 7 10)
theorem t215479_ok : checkTreeNode 11 72 14 [2,1,13,6,9,8,10,4,7,5] [] [] t215479 = true := by
  decide +kernel
def t215478 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215478_ok : checkTreeNode 11 72 14 [2,1,0,6,9,8,10,4,7,5] [13] [] t215478 = true := by
  decide +kernel
def t215477 : CertTree := (.advance 3 5 t223926)
theorem t215477_ok : checkTreeNode 11 72 14 [2,1,0,6,8,10,9,4,7,5] [] [] t215477 = true := by
  dsimp only [t215477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223926_ok]
  decide +kernel
def t198176 : CertTree := (.branch false t215482 [(3,t215483),(8,t215484)])
theorem t198176_ok : checkTreeNode 11 72 13 [2,1,9,0,6,8,7,4,0,5] [] [] t198176 = true := by
  dsimp only [t198176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215482_ok,t215483_ok,t215484_ok]
  decide +kernel
def t198175 : CertTree := (.conflictDup 5 7 7 10)
theorem t198175_ok : checkTreeNode 11 72 13 [2,1,8,0,6,7,12,4,10,5] [] [] t198175 = true := by
  decide +kernel
def t198174 : CertTree := (.advance 4 6 t215481)
theorem t198174_ok : checkTreeNode 11 72 13 [2,1,8,12,6,7,0,4,10,5] [] [] t198174 = true := by
  dsimp only [t198174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215481_ok]
  decide +kernel
def t198173 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t198173_ok : checkTreeNode 11 72 13 [2,1,8,0,6,7,0,4,10,5] [12] [] t198173 = true := by
  decide +kernel
def t198172 : CertTree := (.conflictDup 5 7 8 10)
theorem t198172_ok : checkTreeNode 11 72 13 [2,1,8,0,6,7,10,4,12,5] [] [] t198172 = true := by
  decide +kernel
def t198171 : CertTree := (.conflictDup 1 4 5 8)
theorem t198171_ok : checkTreeNode 11 72 13 [2,1,8,12,6,7,10,4,0,5] [] [] t198171 = true := by
  decide +kernel
def t198170 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198170_ok : checkTreeNode 11 72 13 [2,1,8,0,6,7,10,4,0,5] [12] [] t198170 = true := by
  decide +kernel
def t198169 : CertTree := (.advance 6 8 t215480)
theorem t198169_ok : checkTreeNode 11 72 13 [2,1,7,0,6,12,9,4,11,5] [] [] t198169 = true := by
  dsimp only [t198169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215480_ok]
  decide +kernel
def t198168 : CertTree := (.conflictDup 1 4 7 10)
theorem t198168_ok : checkTreeNode 11 72 13 [2,1,7,12,6,0,9,4,11,5] [] [] t198168 = true := by
  decide +kernel
def t198167 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198167_ok : checkTreeNode 11 72 13 [2,1,7,0,6,0,9,4,11,5] [12] [] t198167 = true := by
  decide +kernel
def t198166 : CertTree := (.conflictDup 4 6 8 10)
theorem t198166_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,9,4,12,5] [] [] t198166 = true := by
  decide +kernel
def t198165 : CertTree := (.conflictDup 1 4 5 7)
theorem t198165_ok : checkTreeNode 11 72 13 [2,1,7,12,6,11,9,4,0,5] [] [] t198165 = true := by
  decide +kernel
def t198164 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198164_ok : checkTreeNode 11 72 13 [2,1,7,0,6,11,9,4,0,5] [12] [] t198164 = true := by
  decide +kernel
def t198163 : CertTree := (.conflictDup 3 5 8 10)
theorem t198163_ok : checkTreeNode 11 72 13 [2,1,7,11,6,9,0,4,12,5] [] [] t198163 = true := by
  decide +kernel
def t198162 : CertTree := (.conflictDup 1 5 5 8)
theorem t198162_ok : checkTreeNode 11 72 13 [2,1,7,11,6,9,12,4,0,5] [] [] t198162 = true := by
  decide +kernel
def t198161 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t198161_ok : checkTreeNode 11 72 13 [2,1,7,11,6,9,0,4,0,5] [12] [] t198161 = true := by
  decide +kernel
def t198160 : CertTree := (.branch false t215478 [(2,t215479)])
theorem t198160_ok : checkTreeNode 11 72 13 [2,1,0,6,9,8,10,4,7,5] [] [] t198160 = true := by
  dsimp only [t198160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215478_ok,t215479_ok]
  decide +kernel
def t198159 : CertTree := (.advance 6 8 t215477)
theorem t198159_ok : checkTreeNode 11 72 13 [2,1,0,6,8,10,9,4,7,5] [] [] t198159 = true := by
  dsimp only [t198159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215477_ok]
  decide +kernel
def t170404 : CertTree := (.advance 0 3 t198176)
theorem t170404_ok : checkTreeNode 11 72 12 [2,1,9,0,6,8,7,4,0,5] [] [] t170404 = true := by
  dsimp only [t170404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198176_ok]
  decide +kernel
def t170403 : CertTree := (.branch false t198173 [(3,t198174),(6,t198175)])
theorem t170403_ok : checkTreeNode 11 72 12 [2,1,8,0,6,7,0,4,10,5] [] [] t170403 = true := by
  dsimp only [t170403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198173_ok,t198174_ok,t198175_ok]
  decide +kernel
def t170402 : CertTree := (.branch false t198170 [(3,t198171),(8,t198172)])
theorem t170402_ok : checkTreeNode 11 72 12 [2,1,8,0,6,7,10,4,0,5] [] [] t170402 = true := by
  dsimp only [t170402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198170_ok,t198171_ok,t198172_ok]
  decide +kernel
def t170401 : CertTree := (.branch false t198167 [(3,t198168),(5,t198169)])
theorem t170401_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,9,4,11,5] [] [] t170401 = true := by
  dsimp only [t170401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198167_ok,t198168_ok,t198169_ok]
  decide +kernel
def t170400 : CertTree := (.branch false t198164 [(3,t198165),(8,t198166)])
theorem t170400_ok : checkTreeNode 11 72 12 [2,1,7,0,6,11,9,4,0,5] [] [] t170400 = true := by
  dsimp only [t170400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198164_ok,t198165_ok,t198166_ok]
  decide +kernel
def t170399 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t170399_ok : checkTreeNode 11 72 12 [2,1,7,11,6,0,9,4,0,5] [] [] t170399 = true := by
  decide +kernel
def t170398 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t170398_ok : checkTreeNode 11 72 12 [2,1,7,0,6,0,9,4,0,5] [11] [] t170398 = true := by
  decide +kernel
def t170397 : CertTree := (.conflictDup 4 6 7 9)
theorem t170397_ok : checkTreeNode 11 72 12 [2,1,7,0,6,9,0,4,11,5] [] [] t170397 = true := by
  decide +kernel
def t170396 : CertTree := (.conflictDup 4 6 6 8)
theorem t170396_ok : checkTreeNode 11 72 12 [2,1,7,0,6,9,11,4,0,5] [] [] t170396 = true := by
  decide +kernel
def t170395 : CertTree := (.branch false t198161 [(6,t198162),(8,t198163)])
theorem t170395_ok : checkTreeNode 11 72 12 [2,1,7,11,6,9,0,4,0,5] [] [] t170395 = true := by
  dsimp only [t170395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198161_ok,t198162_ok,t198163_ok]
  decide +kernel
def t170394 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t170394_ok : checkTreeNode 11 72 12 [2,1,7,0,6,9,0,4,0,5] [11] [] t170394 = true := by
  decide +kernel
def t170393 : CertTree := (.advance 8 10 t198160)
theorem t170393_ok : checkTreeNode 11 72 12 [2,1,0,6,9,8,10,4,7,5] [] [] t170393 = true := by
  dsimp only [t170393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198160_ok]
  decide +kernel
def t170392 : CertTree := (.advance 8 10 t198159)
theorem t170392_ok : checkTreeNode 11 72 12 [2,1,0,6,8,10,9,4,7,5] [] [] t170392 = true := by
  dsimp only [t170392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198159_ok]
  decide +kernel
def t170391 : CertTree := (.conflictDup 0 3 8 10)
theorem t170391_ok : checkTreeNode 11 72 12 [2,1,11,6,10,7,8,4,9,5] [] [] t170391 = true := by
  decide +kernel
def t170390 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t170390_ok : checkTreeNode 11 72 12 [2,1,0,6,10,7,8,4,9,5] [11] [] t170390 = true := by
  decide +kernel
def t134367 : CertTree := (.conflictDup 3 5 7 10)
theorem t134367_ok : checkTreeNode 11 72 11 [2,1,0,10,6,8,9,4,7,5] [] [] t134367 = true := by
  decide +kernel
def t134366 : CertTree := (.conflictDup 1 3 7 9)
theorem t134366_ok : checkTreeNode 11 72 11 [2,1,10,0,6,8,9,4,7,5] [] [] t134366 = true := by
  decide +kernel
def t134365 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t134365_ok : checkTreeNode 11 72 11 [2,1,0,0,6,8,9,4,7,5] [10] [] t134365 = true := by
  decide +kernel
def t134364 : CertTree := (.conflictDup 4 6 6 8)
theorem t134364_ok : checkTreeNode 11 72 11 [2,1,0,9,6,8,10,4,7,5] [] [] t134364 = true := by
  decide +kernel
def t134363 : CertTree := (.conflictDup 1 3 7 9)
theorem t134363_ok : checkTreeNode 11 72 11 [2,1,10,9,6,8,0,4,7,5] [] [] t134363 = true := by
  decide +kernel
def t134362 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134362_ok : checkTreeNode 11 72 11 [2,1,0,9,6,8,0,4,7,5] [10] [] t134362 = true := by
  decide +kernel
def t134361 : CertTree := (.conflictDup 4 6 7 10)
theorem t134361_ok : checkTreeNode 11 72 11 [2,1,0,8,6,10,9,4,7,5] [] [] t134361 = true := by
  decide +kernel
def t134360 : CertTree := (.conflictDup 1 3 7 9)
theorem t134360_ok : checkTreeNode 11 72 11 [2,1,10,8,6,0,9,4,7,5] [] [] t134360 = true := by
  decide +kernel
def t134359 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134359_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,9,4,7,5] [10] [] t134359 = true := by
  decide +kernel
def t134358 : CertTree := (.conflictDup 3 5 6 8)
theorem t134358_ok : checkTreeNode 11 72 11 [2,1,0,8,6,9,10,4,7,5] [] [] t134358 = true := by
  decide +kernel
def t134357 : CertTree := (.conflictDup 1 3 7 9)
theorem t134357_ok : checkTreeNode 11 72 11 [2,1,10,8,6,9,0,4,7,5] [] [] t134357 = true := by
  decide +kernel
def t134356 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134356_ok : checkTreeNode 11 72 11 [2,1,0,8,6,9,0,4,7,5] [10] [] t134356 = true := by
  decide +kernel
def t134355 : CertTree := (.conflictDup 3 5 5 7)
theorem t134355_ok : checkTreeNode 11 72 11 [2,1,0,10,6,9,7,4,8,5] [] [] t134355 = true := by
  decide +kernel
def t134354 : CertTree := (.conflictDup 0 3 8 10)
theorem t134354_ok : checkTreeNode 11 72 11 [2,1,10,0,6,9,7,4,8,5] [] [] t134354 = true := by
  decide +kernel
def t134353 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t134353_ok : checkTreeNode 11 72 11 [2,1,0,0,6,9,7,4,8,5] [10] [] t134353 = true := by
  decide +kernel
def t134352 : CertTree := (.conflictDup 5 7 7 10)
theorem t134352_ok : checkTreeNode 11 72 11 [2,1,0,9,6,10,7,4,8,5] [] [] t134352 = true := by
  decide +kernel
def t134351 : CertTree := (.conflictDup 0 3 8 10)
theorem t134351_ok : checkTreeNode 11 72 11 [2,1,10,9,6,0,7,4,8,5] [] [] t134351 = true := by
  decide +kernel
def t134350 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134350_ok : checkTreeNode 11 72 11 [2,1,0,9,6,0,7,4,8,5] [10] [] t134350 = true := by
  decide +kernel
def t134349 : CertTree := (.advance 6 8 t170404)
theorem t134349_ok : checkTreeNode 11 72 11 [2,1,9,0,6,8,7,4,0,5] [] [] t134349 = true := by
  dsimp only [t134349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170404_ok]
  decide +kernel
def t134348 : CertTree := (.conflictDup 4 6 8 10)
theorem t134348_ok : checkTreeNode 11 72 11 [2,1,0,8,6,9,7,4,10,5] [] [] t134348 = true := by
  decide +kernel
def t134347 : CertTree := (.conflictDup 1 3 6 8)
theorem t134347_ok : checkTreeNode 11 72 11 [2,1,10,8,6,9,7,4,0,5] [] [] t134347 = true := by
  decide +kernel
def t134346 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134346_ok : checkTreeNode 11 72 11 [2,1,0,8,6,9,7,4,0,5] [10] [] t134346 = true := by
  decide +kernel
def t134345 : CertTree := (.advance 0 3 t170403)
theorem t134345_ok : checkTreeNode 11 72 11 [2,1,8,0,6,7,0,4,10,5] [] [] t134345 = true := by
  dsimp only [t134345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170403_ok]
  decide +kernel
def t134344 : CertTree := (.advance 0 3 t170402)
theorem t134344_ok : checkTreeNode 11 72 11 [2,1,8,0,6,7,10,4,0,5] [] [] t134344 = true := by
  dsimp only [t134344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170402_ok]
  decide +kernel
def t134343 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t134343_ok : checkTreeNode 11 72 11 [2,1,8,10,6,7,0,4,0,5] [] [] t134343 = true := by
  decide +kernel
def t134342 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t134342_ok : checkTreeNode 11 72 11 [2,1,8,0,6,7,0,4,0,5] [10] [] t134342 = true := by
  decide +kernel
def t134341 : CertTree := (.conflictDup 4 6 8 10)
theorem t134341_ok : checkTreeNode 11 72 11 [2,1,0,7,6,9,8,4,10,5] [] [] t134341 = true := by
  decide +kernel
def t134340 : CertTree := (.conflictDup 2 4 5 7)
theorem t134340_ok : checkTreeNode 11 72 11 [2,1,10,7,6,9,8,4,0,5] [] [] t134340 = true := by
  decide +kernel
def t134339 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134339_ok : checkTreeNode 11 72 11 [2,1,0,7,6,9,8,4,0,5] [10] [] t134339 = true := by
  decide +kernel
def t134338 : CertTree := (.branch false t170398 [(3,t170399),(5,t170400),(8,t170401)])
theorem t134338_ok : checkTreeNode 11 72 11 [2,1,7,0,6,0,9,4,0,5] [] [] t134338 = true := by
  dsimp only [t134338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170398_ok,t170399_ok,t170400_ok,t170401_ok]
  decide +kernel
def t134337 : CertTree := (.branch false t170394 [(3,t170395),(6,t170396),(8,t170397)])
theorem t134337_ok : checkTreeNode 11 72 11 [2,1,7,0,6,9,0,4,0,5] [] [] t134337 = true := by
  dsimp only [t134337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170394_ok,t170395_ok,t170396_ok,t170397_ok]
  decide +kernel
def t134336 : CertTree := (.conflictDup 3 5 7 10)
theorem t134336_ok : checkTreeNode 11 72 11 [2,1,0,6,10,8,9,4,7,5] [] [] t134336 = true := by
  decide +kernel
def t134335 : CertTree := (.conflictDup 2 4 7 10)
theorem t134335_ok : checkTreeNode 11 72 11 [2,1,10,6,0,8,9,4,7,5] [] [] t134335 = true := by
  decide +kernel
def t134334 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134334_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,9,4,7,5] [10] [] t134334 = true := by
  decide +kernel
def t134333 : CertTree := (.advance 7 9 t170393)
theorem t134333_ok : checkTreeNode 11 72 11 [2,1,0,6,9,8,10,4,7,5] [] [] t134333 = true := by
  dsimp only [t134333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170393_ok]
  decide +kernel
def t134332 : CertTree := (.conflictDup 2 4 7 10)
theorem t134332_ok : checkTreeNode 11 72 11 [2,1,10,6,9,8,0,4,7,5] [] [] t134332 = true := by
  decide +kernel
def t134331 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134331_ok : checkTreeNode 11 72 11 [2,1,0,6,9,8,0,4,7,5] [10] [] t134331 = true := by
  decide +kernel
def t134330 : CertTree := (.advance 7 9 t170392)
theorem t134330_ok : checkTreeNode 11 72 11 [2,1,0,6,8,10,9,4,7,5] [] [] t134330 = true := by
  dsimp only [t134330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170392_ok]
  decide +kernel
def t134329 : CertTree := (.conflictDup 2 4 7 10)
theorem t134329_ok : checkTreeNode 11 72 11 [2,1,10,6,8,0,9,4,7,5] [] [] t134329 = true := by
  decide +kernel
def t134328 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134328_ok : checkTreeNode 11 72 11 [2,1,0,6,8,0,9,4,7,5] [10] [] t134328 = true := by
  decide +kernel
def t134327 : CertTree := (.conflictDup 3 5 6 8)
theorem t134327_ok : checkTreeNode 11 72 11 [2,1,0,6,8,9,10,4,7,5] [] [] t134327 = true := by
  decide +kernel
def t134326 : CertTree := (.conflictDup 2 4 7 10)
theorem t134326_ok : checkTreeNode 11 72 11 [2,1,10,6,8,9,0,4,7,5] [] [] t134326 = true := by
  decide +kernel
def t134325 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134325_ok : checkTreeNode 11 72 11 [2,1,0,6,8,9,0,4,7,5] [10] [] t134325 = true := by
  decide +kernel
def t134324 : CertTree := (.conflictDup 4 6 6 9)
theorem t134324_ok : checkTreeNode 11 72 11 [2,1,0,6,10,9,7,4,8,5] [] [] t134324 = true := by
  decide +kernel
def t134323 : CertTree := (.conflictDup 0 3 8 10)
theorem t134323_ok : checkTreeNode 11 72 11 [2,1,10,6,0,9,7,4,8,5] [] [] t134323 = true := by
  decide +kernel
def t134322 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134322_ok : checkTreeNode 11 72 11 [2,1,0,6,0,9,7,4,8,5] [10] [] t134322 = true := by
  decide +kernel
def t134321 : CertTree := (.conflictDup 5 7 7 10)
theorem t134321_ok : checkTreeNode 11 72 11 [2,1,0,6,9,10,7,4,8,5] [] [] t134321 = true := by
  decide +kernel
def t134320 : CertTree := (.conflictDup 0 3 8 10)
theorem t134320_ok : checkTreeNode 11 72 11 [2,1,10,6,9,0,7,4,8,5] [] [] t134320 = true := by
  decide +kernel
def t134319 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134319_ok : checkTreeNode 11 72 11 [2,1,0,6,9,0,7,4,8,5] [10] [] t134319 = true := by
  decide +kernel
def t134318 : CertTree := (.conflictDup 4 6 7 10)
theorem t134318_ok : checkTreeNode 11 72 11 [2,1,0,6,10,8,7,4,9,5] [] [] t134318 = true := by
  decide +kernel
def t134317 : CertTree := (.conflictDup 0 3 7 9)
theorem t134317_ok : checkTreeNode 11 72 11 [2,1,10,6,0,8,7,4,9,5] [] [] t134317 = true := by
  decide +kernel
def t134316 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134316_ok : checkTreeNode 11 72 11 [2,1,0,6,0,8,7,4,9,5] [10] [] t134316 = true := by
  decide +kernel
def t134315 : CertTree := (.conflictDup 3 5 7 9)
theorem t134315_ok : checkTreeNode 11 72 11 [2,1,0,6,8,9,7,4,10,5] [] [] t134315 = true := by
  decide +kernel
def t134314 : CertTree := (.conflictDup 1 3 6 8)
theorem t134314_ok : checkTreeNode 11 72 11 [2,1,10,6,8,9,7,4,0,5] [] [] t134314 = true := by
  decide +kernel
def t134313 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134313_ok : checkTreeNode 11 72 11 [2,1,0,6,8,9,7,4,0,5] [10] [] t134313 = true := by
  decide +kernel
def t134312 : CertTree := (.conflictDup 5 7 7 10)
theorem t134312_ok : checkTreeNode 11 72 11 [2,1,0,6,9,7,10,4,8,5] [] [] t134312 = true := by
  decide +kernel
def t134311 : CertTree := (.conflictDup 0 3 8 10)
theorem t134311_ok : checkTreeNode 11 72 11 [2,1,10,6,9,7,0,4,8,5] [] [] t134311 = true := by
  decide +kernel
def t134310 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134310_ok : checkTreeNode 11 72 11 [2,1,0,6,9,7,0,4,8,5] [10] [] t134310 = true := by
  decide +kernel
def t134309 : CertTree := (.branch false t170390 [(2,t170391)])
theorem t134309_ok : checkTreeNode 11 72 11 [2,1,0,6,10,7,8,4,9,5] [] [] t134309 = true := by
  dsimp only [t134309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170390_ok,t170391_ok]
  decide +kernel
def t134308 : CertTree := (.conflictDup 0 3 7 9)
theorem t134308_ok : checkTreeNode 11 72 11 [2,1,10,6,0,7,8,4,9,5] [] [] t134308 = true := by
  decide +kernel
def t134307 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134307_ok : checkTreeNode 11 72 11 [2,1,0,6,0,7,8,4,9,5] [10] [] t134307 = true := by
  decide +kernel
def t134306 : CertTree := (.conflictDup 4 6 8 10)
theorem t134306_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,9,4,10,5] [] [] t134306 = true := by
  decide +kernel
def t134305 : CertTree := (.conflictDup 0 3 6 8)
theorem t134305_ok : checkTreeNode 11 72 11 [2,1,10,6,8,7,9,4,0,5] [] [] t134305 = true := by
  decide +kernel
def t134304 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134304_ok : checkTreeNode 11 72 11 [2,1,0,6,8,7,9,4,0,5] [10] [] t134304 = true := by
  decide +kernel
def t134303 : CertTree := (.conflictDup 3 6 6 9)
theorem t134303_ok : checkTreeNode 11 72 11 [2,1,0,6,7,9,8,4,10,5] [] [] t134303 = true := by
  decide +kernel
def t134302 : CertTree := (.conflictDup 1 4 5 7)
theorem t134302_ok : checkTreeNode 11 72 11 [2,1,10,6,7,9,8,4,0,5] [] [] t134302 = true := by
  decide +kernel
def t134301 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134301_ok : checkTreeNode 11 72 11 [2,1,0,6,7,9,8,4,0,5] [10] [] t134301 = true := by
  decide +kernel
def t95190 : CertTree := (.branch false t134365 [(2,t134366),(3,t134367)])
theorem t95190_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,9,4,7,5] [] [] t95190 = true := by
  dsimp only [t95190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134365_ok,t134366_ok,t134367_ok]
  decide +kernel
def t95189 : CertTree := (.branch false t134362 [(2,t134363),(6,t134364)])
theorem t95189_ok : checkTreeNode 11 72 10 [2,1,0,9,6,8,0,4,7,5] [] [] t95189 = true := by
  dsimp only [t95189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134362_ok,t134363_ok,t134364_ok]
  decide +kernel
def t95188 : CertTree := (.conflictDup 0 3 8 10)
theorem t95188_ok : checkTreeNode 11 72 10 [2,1,9,0,6,8,0,4,7,5] [] [] t95188 = true := by
  decide +kernel
def t95187 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t95187_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,0,4,7,5] [9] [] t95187 = true := by
  decide +kernel
def t95186 : CertTree := (.branch false t134359 [(2,t134360),(5,t134361)])
theorem t95186_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,9,4,7,5] [] [] t95186 = true := by
  dsimp only [t95186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134359_ok,t134360_ok,t134361_ok]
  decide +kernel
def t95185 : CertTree := (.branch false t134356 [(2,t134357),(6,t134358)])
theorem t95185_ok : checkTreeNode 11 72 10 [2,1,0,8,6,9,0,4,7,5] [] [] t95185 = true := by
  dsimp only [t95185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134356_ok,t134357_ok,t134358_ok]
  decide +kernel
def t95184 : CertTree := (.conflictDup 0 3 8 10)
theorem t95184_ok : checkTreeNode 11 72 10 [2,1,9,8,6,0,0,4,7,5] [] [] t95184 = true := by
  decide +kernel
def t95183 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t95183_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,0,4,7,5] [9] [] t95183 = true := by
  decide +kernel
def t95182 : CertTree := (.branch false t134353 [(2,t134354),(3,t134355)])
theorem t95182_ok : checkTreeNode 11 72 10 [2,1,0,0,6,9,7,4,8,5] [] [] t95182 = true := by
  dsimp only [t95182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134353_ok,t134354_ok,t134355_ok]
  decide +kernel
def t95181 : CertTree := (.branch false t134350 [(2,t134351),(5,t134352)])
theorem t95181_ok : checkTreeNode 11 72 10 [2,1,0,9,6,0,7,4,8,5] [] [] t95181 = true := by
  dsimp only [t95181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134350_ok,t134351_ok,t134352_ok]
  decide +kernel
def t95180 : CertTree := (.conflictDup 0 3 7 9)
theorem t95180_ok : checkTreeNode 11 72 10 [2,1,9,0,6,0,7,4,8,5] [] [] t95180 = true := by
  decide +kernel
def t95179 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95179_ok : checkTreeNode 11 72 10 [2,1,0,0,6,0,7,4,8,5] [9] [] t95179 = true := by
  decide +kernel
def t95178 : CertTree := (.conflictDup 4 6 8 10)
theorem t95178_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,7,4,9,5] [] [] t95178 = true := by
  decide +kernel
def t95177 : CertTree := (.conflictDup 3 5 5 7)
theorem t95177_ok : checkTreeNode 11 72 10 [2,1,0,9,6,8,7,4,0,5] [] [] t95177 = true := by
  decide +kernel
def t95176 : CertTree := (.advance 1 3 t134349)
theorem t95176_ok : checkTreeNode 11 72 10 [2,1,9,0,6,8,7,4,0,5] [] [] t95176 = true := by
  dsimp only [t95176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134349_ok]
  decide +kernel
def t95175 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t95175_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,7,4,0,5] [9] [] t95175 = true := by
  decide +kernel
def t95174 : CertTree := (.conflictDup 3 5 8 10)
theorem t95174_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,7,4,9,5] [] [] t95174 = true := by
  decide +kernel
def t95173 : CertTree := (.branch false t134346 [(2,t134347),(8,t134348)])
theorem t95173_ok : checkTreeNode 11 72 10 [2,1,0,8,6,9,7,4,0,5] [] [] t95173 = true := by
  dsimp only [t95173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134346_ok,t134347_ok,t134348_ok]
  decide +kernel
def t95172 : CertTree := (.dual 10002 [(357,p 0x54a4a0524e4483143988),(1072,p 0x54a4a0524e4473143188),(714,p 0xa4a4318c)] [])
theorem t95172_ok : checkTreeNode 11 72 10 [2,1,9,8,6,0,7,4,0,5] [] [] t95172 = true := by
  decide +kernel
def t95171 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t95171_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,7,4,0,5] [9] [] t95171 = true := by
  decide +kernel
def t95170 : CertTree := (.conflictDup 4 6 7 9)
theorem t95170_ok : checkTreeNode 11 72 10 [2,1,0,0,6,7,8,4,9,5] [] [] t95170 = true := by
  decide +kernel
def t95169 : CertTree := (.conflictDup 3 5 5 7)
theorem t95169_ok : checkTreeNode 11 72 10 [2,1,0,9,6,7,8,4,0,5] [] [] t95169 = true := by
  decide +kernel
def t95168 : CertTree := (.conflictDup 0 3 6 8)
theorem t95168_ok : checkTreeNode 11 72 10 [2,1,9,0,6,7,8,4,0,5] [] [] t95168 = true := by
  decide +kernel
def t95167 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t95167_ok : checkTreeNode 11 72 10 [2,1,0,0,6,7,8,4,0,5] [9] [] t95167 = true := by
  decide +kernel
def t95166 : CertTree := (.conflictDup 3 5 8 10)
theorem t95166_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,0,4,9,5] [] [] t95166 = true := by
  decide +kernel
def t95165 : CertTree := (.conflictDup 4 6 6 8)
theorem t95165_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,9,4,0,5] [] [] t95165 = true := by
  decide +kernel
def t95164 : CertTree := (.dual 9998 [(789,p 0x54a4a0a90730839439c8),(264,p 0x1529282239cc),(1052,p 0x54a4a041ce)] [])
theorem t95164_ok : checkTreeNode 11 72 10 [2,1,9,8,6,7,0,4,0,5] [] [] t95164 = true := by
  decide +kernel
def t95163 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t95163_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,0,4,0,5] [9] [] t95163 = true := by
  decide +kernel
def t95162 : CertTree := (.branch false t134342 [(3,t134343),(6,t134344),(8,t134345)])
theorem t95162_ok : checkTreeNode 11 72 10 [2,1,8,0,6,7,0,4,0,5] [] [] t95162 = true := by
  dsimp only [t95162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134342_ok,t134343_ok,t134344_ok,t134345_ok]
  decide +kernel
def t95161 : CertTree := (.conflictDup 3 5 7 9)
theorem t95161_ok : checkTreeNode 11 72 10 [2,1,0,7,6,0,8,4,9,5] [] [] t95161 = true := by
  decide +kernel
def t95160 : CertTree := (.branch false t134339 [(2,t134340),(8,t134341)])
theorem t95160_ok : checkTreeNode 11 72 10 [2,1,0,7,6,9,8,4,0,5] [] [] t95160 = true := by
  dsimp only [t95160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134339_ok,t134340_ok,t134341_ok]
  decide +kernel
def t95159 : CertTree := (.conflictDup 0 3 6 8)
theorem t95159_ok : checkTreeNode 11 72 10 [2,1,9,7,6,0,8,4,0,5] [] [] t95159 = true := by
  decide +kernel
def t95158 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t95158_ok : checkTreeNode 11 72 10 [2,1,0,7,6,0,8,4,0,5] [9] [] t95158 = true := by
  decide +kernel
def t95157 : CertTree := (.conflictDup 4 6 8 10)
theorem t95157_ok : checkTreeNode 11 72 10 [2,1,0,7,6,8,0,4,9,5] [] [] t95157 = true := by
  decide +kernel
def t95156 : CertTree := (.conflictDup 3 5 6 8)
theorem t95156_ok : checkTreeNode 11 72 10 [2,1,0,7,6,8,9,4,0,5] [] [] t95156 = true := by
  decide +kernel
def t95155 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t95155_ok : checkTreeNode 11 72 10 [2,1,9,7,6,8,0,4,0,5] [] [] t95155 = true := by
  decide +kernel
def t95154 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t95154_ok : checkTreeNode 11 72 10 [2,1,0,7,6,8,0,4,0,5] [9] [] t95154 = true := by
  decide +kernel
def t95153 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t95153_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,0,4,9,5] [] [] t95153 = true := by
  decide +kernel
def t95152 : CertTree := (.advance 0 3 t134338)
theorem t95152_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,9,4,0,5] [] [] t95152 = true := by
  dsimp only [t95152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134338_ok]
  decide +kernel
def t95151 : CertTree := (.advance 0 3 t134337)
theorem t95151_ok : checkTreeNode 11 72 10 [2,1,7,0,6,9,0,4,0,5] [] [] t95151 = true := by
  dsimp only [t95151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134337_ok]
  decide +kernel
def t95150 : CertTree := (.dual 10000 [(147,p 0x54a4a0aa2418a1cc40c61863083182),(1029,p 0xa9494154473143188),(736,p 0xa9494113463143188)] [])
theorem t95150_ok : checkTreeNode 11 72 10 [2,1,7,9,6,0,0,4,0,5] [] [] t95150 = true := by
  decide +kernel
def t95149 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t95149_ok : checkTreeNode 11 72 10 [2,1,7,0,6,0,0,4,0,5] [9] [] t95149 = true := by
  decide +kernel
def t95148 : CertTree := (.branch false t134334 [(2,t134335),(4,t134336)])
theorem t95148_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,9,4,7,5] [] [] t95148 = true := by
  dsimp only [t95148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134334_ok,t134335_ok,t134336_ok]
  decide +kernel
def t95147 : CertTree := (.branch false t134331 [(2,t134332),(6,t134333)])
theorem t95147_ok : checkTreeNode 11 72 10 [2,1,0,6,9,8,0,4,7,5] [] [] t95147 = true := by
  dsimp only [t95147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134331_ok,t134332_ok,t134333_ok]
  decide +kernel
def t95146 : CertTree := (.conflictDup 0 3 8 10)
theorem t95146_ok : checkTreeNode 11 72 10 [2,1,9,6,0,8,0,4,7,5] [] [] t95146 = true := by
  decide +kernel
def t95145 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95145_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,0,4,7,5] [9] [] t95145 = true := by
  decide +kernel
def t95144 : CertTree := (.branch false t134328 [(2,t134329),(5,t134330)])
theorem t95144_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,9,4,7,5] [] [] t95144 = true := by
  dsimp only [t95144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134328_ok,t134329_ok,t134330_ok]
  decide +kernel
def t95143 : CertTree := (.branch false t134325 [(2,t134326),(6,t134327)])
theorem t95143_ok : checkTreeNode 11 72 10 [2,1,0,6,8,9,0,4,7,5] [] [] t95143 = true := by
  dsimp only [t95143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134325_ok,t134326_ok,t134327_ok]
  decide +kernel
def t95142 : CertTree := (.conflictDup 0 3 8 10)
theorem t95142_ok : checkTreeNode 11 72 10 [2,1,9,6,8,0,0,4,7,5] [] [] t95142 = true := by
  decide +kernel
def t95141 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t95141_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,0,4,7,5] [9] [] t95141 = true := by
  decide +kernel
def t95140 : CertTree := (.branch false t134322 [(2,t134323),(4,t134324)])
theorem t95140_ok : checkTreeNode 11 72 10 [2,1,0,6,0,9,7,4,8,5] [] [] t95140 = true := by
  dsimp only [t95140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134322_ok,t134323_ok,t134324_ok]
  decide +kernel
def t95139 : CertTree := (.branch false t134319 [(2,t134320),(5,t134321)])
theorem t95139_ok : checkTreeNode 11 72 10 [2,1,0,6,9,0,7,4,8,5] [] [] t95139 = true := by
  dsimp only [t95139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134319_ok,t134320_ok,t134321_ok]
  decide +kernel
def t95138 : CertTree := (.conflictDup 0 3 7 9)
theorem t95138_ok : checkTreeNode 11 72 10 [2,1,9,6,0,0,7,4,8,5] [] [] t95138 = true := by
  decide +kernel
def t95137 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t95137_ok : checkTreeNode 11 72 10 [2,1,0,6,0,0,7,4,8,5] [9] [] t95137 = true := by
  decide +kernel
def t95136 : CertTree := (.branch false t134316 [(2,t134317),(4,t134318)])
theorem t95136_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,7,4,9,5] [] [] t95136 = true := by
  dsimp only [t95136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134316_ok,t134317_ok,t134318_ok]
  decide +kernel
def t95135 : CertTree := (.conflictDup 3 5 5 7)
theorem t95135_ok : checkTreeNode 11 72 10 [2,1,0,6,9,8,7,4,0,5] [] [] t95135 = true := by
  decide +kernel
def t95134 : CertTree := (.conflictDup 2 4 5 7)
theorem t95134_ok : checkTreeNode 11 72 10 [2,1,9,6,0,8,7,4,0,5] [] [] t95134 = true := by
  decide +kernel
def t95133 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95133_ok : checkTreeNode 11 72 10 [2,1,0,6,0,8,7,4,0,5] [9] [] t95133 = true := by
  decide +kernel
def t95132 : CertTree := (.conflictDup 3 5 8 10)
theorem t95132_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,7,4,9,5] [] [] t95132 = true := by
  decide +kernel
def t95131 : CertTree := (.branch false t134313 [(2,t134314),(8,t134315)])
theorem t95131_ok : checkTreeNode 11 72 10 [2,1,0,6,8,9,7,4,0,5] [] [] t95131 = true := by
  dsimp only [t95131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134313_ok,t134314_ok,t134315_ok]
  decide +kernel
def t95130 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t95130_ok : checkTreeNode 11 72 10 [2,1,9,6,8,0,7,4,0,5] [] [] t95130 = true := by
  decide +kernel
def t95129 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t95129_ok : checkTreeNode 11 72 10 [2,1,0,6,8,0,7,4,0,5] [9] [] t95129 = true := by
  decide +kernel
def t95128 : CertTree := (.conflictDup 6 8 8 10)
theorem t95128_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,9,4,8,5] [] [] t95128 = true := by
  decide +kernel
def t95127 : CertTree := (.branch false t134310 [(2,t134311),(6,t134312)])
theorem t95127_ok : checkTreeNode 11 72 10 [2,1,0,6,9,7,0,4,8,5] [] [] t95127 = true := by
  dsimp only [t95127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134310_ok,t134311_ok,t134312_ok]
  decide +kernel
def t95126 : CertTree := (.conflictDup 0 3 7 9)
theorem t95126_ok : checkTreeNode 11 72 10 [2,1,9,6,0,7,0,4,8,5] [] [] t95126 = true := by
  decide +kernel
def t95125 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95125_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,0,4,8,5] [9] [] t95125 = true := by
  decide +kernel
def t95124 : CertTree := (.branch false t134307 [(2,t134308),(4,t134309)])
theorem t95124_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,8,4,9,5] [] [] t95124 = true := by
  dsimp only [t95124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134307_ok,t134308_ok,t134309_ok]
  decide +kernel
def t95123 : CertTree := (.conflictDup 3 5 5 7)
theorem t95123_ok : checkTreeNode 11 72 10 [2,1,0,6,9,7,8,4,0,5] [] [] t95123 = true := by
  decide +kernel
def t95122 : CertTree := (.conflictDup 0 3 6 8)
theorem t95122_ok : checkTreeNode 11 72 10 [2,1,9,6,0,7,8,4,0,5] [] [] t95122 = true := by
  decide +kernel
def t95121 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95121_ok : checkTreeNode 11 72 10 [2,1,0,6,0,7,8,4,0,5] [9] [] t95121 = true := by
  decide +kernel
def t95120 : CertTree := (.conflictDup 3 5 8 10)
theorem t95120_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,0,4,9,5] [] [] t95120 = true := by
  decide +kernel
def t95119 : CertTree := (.branch false t134304 [(2,t134305),(8,t134306)])
theorem t95119_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,9,4,0,5] [] [] t95119 = true := by
  dsimp only [t95119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134304_ok,t134305_ok,t134306_ok]
  decide +kernel
def t95118 : CertTree := (.conflictDup 2 4 4 6)
theorem t95118_ok : checkTreeNode 11 72 10 [2,1,9,6,8,7,0,4,0,5] [] [] t95118 = true := by
  decide +kernel
def t95117 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t95117_ok : checkTreeNode 11 72 10 [2,1,0,6,8,7,0,4,0,5] [9] [] t95117 = true := by
  decide +kernel
def t95116 : CertTree := (.conflictDup 3 5 7 9)
theorem t95116_ok : checkTreeNode 11 72 10 [2,1,0,6,7,0,8,4,9,5] [] [] t95116 = true := by
  decide +kernel
def t95115 : CertTree := (.branch false t134301 [(2,t134302),(8,t134303)])
theorem t95115_ok : checkTreeNode 11 72 10 [2,1,0,6,7,9,8,4,0,5] [] [] t95115 = true := by
  dsimp only [t95115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134301_ok,t134302_ok,t134303_ok]
  decide +kernel
def t95114 : CertTree := (.conflictDup 0 3 6 8)
theorem t95114_ok : checkTreeNode 11 72 10 [2,1,9,6,7,0,8,4,0,5] [] [] t95114 = true := by
  decide +kernel
def t95113 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t95113_ok : checkTreeNode 11 72 10 [2,1,0,6,7,0,8,4,0,5] [9] [] t95113 = true := by
  decide +kernel
def t95112 : CertTree := (.conflictDup 3 5 7 9)
theorem t95112_ok : checkTreeNode 11 72 10 [2,1,0,6,7,8,0,4,9,5] [] [] t95112 = true := by
  decide +kernel
def t95111 : CertTree := (.conflictDup 3 5 6 8)
theorem t95111_ok : checkTreeNode 11 72 10 [2,1,0,6,7,8,9,4,0,5] [] [] t95111 = true := by
  decide +kernel
def t95110 : CertTree := (.conflictDup 2 4 4 6)
theorem t95110_ok : checkTreeNode 11 72 10 [2,1,9,6,7,8,0,4,0,5] [] [] t95110 = true := by
  decide +kernel
def t95109 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t95109_ok : checkTreeNode 11 72 10 [2,1,0,6,7,8,0,4,0,5] [9] [] t95109 = true := by
  decide +kernel
def t58038 : CertTree := (.conflictDup 6 8 8 10)
theorem t58038_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,8,4,7,5] [] [] t58038 = true := by
  decide +kernel
def t58037 : CertTree := (.branch false t95187 [(2,t95188),(3,t95189),(6,t95190)])
theorem t58037_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,0,4,7,5] [] [] t58037 = true := by
  dsimp only [t58037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95187_ok,t95188_ok,t95189_ok,t95190_ok]
  decide +kernel
def t58036 : CertTree := (.branch false t95183 [(2,t95184),(5,t95185),(6,t95186)])
theorem t58036_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,0,4,7,5] [] [] t58036 = true := by
  dsimp only [t58036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95183_ok,t95184_ok,t95185_ok,t95186_ok]
  decide +kernel
def t58035 : CertTree := (.conflictDup 0 3 7 9)
theorem t58035_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,0,4,7,5] [] [] t58035 = true := by
  decide +kernel
def t58034 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t58034_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,0,4,7,5] [8] [] t58034 = true := by
  decide +kernel
def t58033 : CertTree := (.branch false t95179 [(2,t95180),(3,t95181),(5,t95182)])
theorem t58033_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,7,4,8,5] [] [] t58033 = true := by
  dsimp only [t58033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95179_ok,t95180_ok,t95181_ok,t95182_ok]
  decide +kernel
def t58032 : CertTree := (.branch false t95175 [(2,t95176),(3,t95177),(8,t95178)])
theorem t58032_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,7,4,0,5] [] [] t58032 = true := by
  dsimp only [t58032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95175_ok,t95176_ok,t95177_ok,t95178_ok]
  decide +kernel
def t58031 : CertTree := (.branch false t95171 [(2,t95172),(5,t95173),(8,t95174)])
theorem t58031_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,7,4,0,5] [] [] t58031 = true := by
  dsimp only [t58031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95171_ok,t95172_ok,t95173_ok,t95174_ok]
  decide +kernel
def t58030 : CertTree := (.conflictDup 0 3 6 8)
theorem t58030_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,7,4,0,5] [] [] t58030 = true := by
  decide +kernel
def t58029 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t58029_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,7,4,0,5] [8] [] t58029 = true := by
  decide +kernel
def t58028 : CertTree := (.conflictDup 4 6 8 10)
theorem t58028_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,0,4,8,5] [] [] t58028 = true := by
  decide +kernel
def t58027 : CertTree := (.branch false t95167 [(2,t95168),(3,t95169),(8,t95170)])
theorem t58027_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,8,4,0,5] [] [] t58027 = true := by
  dsimp only [t58027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95167_ok,t95168_ok,t95169_ok,t95170_ok]
  decide +kernel
def t58026 : CertTree := (.branch false t95163 [(2,t95164),(6,t95165),(8,t95166)])
theorem t58026_ok : checkTreeNode 11 72 9 [2,1,0,8,6,7,0,4,0,5] [] [] t58026 = true := by
  dsimp only [t58026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95163_ok,t95164_ok,t95165_ok,t95166_ok]
  decide +kernel
def t58025 : CertTree := (.advance 1 3 t95162)
theorem t58025_ok : checkTreeNode 11 72 9 [2,1,8,0,6,7,0,4,0,5] [] [] t58025 = true := by
  dsimp only [t58025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95162_ok]
  decide +kernel
def t58024 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t58024_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,0,4,0,5] [8] [] t58024 = true := by
  decide +kernel
def t58023 : CertTree := (.conflictDup 3 5 8 10)
theorem t58023_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,0,4,8,5] [] [] t58023 = true := by
  decide +kernel
def t58022 : CertTree := (.branch false t95158 [(2,t95159),(5,t95160),(8,t95161)])
theorem t58022_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,8,4,0,5] [] [] t58022 = true := by
  dsimp only [t58022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95158_ok,t95159_ok,t95160_ok,t95161_ok]
  decide +kernel
def t58021 : CertTree := (.branch false t95154 [(2,t95155),(6,t95156),(8,t95157)])
theorem t58021_ok : checkTreeNode 11 72 9 [2,1,0,7,6,8,0,4,0,5] [] [] t58021 = true := by
  dsimp only [t58021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95154_ok,t95155_ok,t95156_ok,t95157_ok]
  decide +kernel
def t58020 : CertTree := (.dual 10000 [(1081,p 0xa9494154473143188),(270,p 0xa9494134463143188),(541,p 0x54a4a089a318a)] [])
theorem t58020_ok : checkTreeNode 11 72 9 [2,1,8,7,6,0,0,4,0,5] [] [] t58020 = true := by
  decide +kernel
def t58019 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t58019_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,0,4,0,5] [8] [] t58019 = true := by
  decide +kernel
def t58018 : CertTree := (.branch false t95149 [(3,t95150),(5,t95151),(6,t95152),(8,t95153)])
theorem t58018_ok : checkTreeNode 11 72 9 [2,1,7,0,6,0,0,4,0,5] [] [] t58018 = true := by
  dsimp only [t58018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95149_ok,t95150_ok,t95151_ok,t95152_ok,t95153_ok]
  decide +kernel
def t58017 : CertTree := (.conflictDup 6 8 8 10)
theorem t58017_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,8,4,7,5] [] [] t58017 = true := by
  decide +kernel
def t58016 : CertTree := (.branch false t95145 [(2,t95146),(4,t95147),(6,t95148)])
theorem t58016_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,0,4,7,5] [] [] t58016 = true := by
  dsimp only [t58016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95145_ok,t95146_ok,t95147_ok,t95148_ok]
  decide +kernel
def t58015 : CertTree := (.branch false t95141 [(2,t95142),(5,t95143),(6,t95144)])
theorem t58015_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,0,4,7,5] [] [] t58015 = true := by
  dsimp only [t58015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95141_ok,t95142_ok,t95143_ok,t95144_ok]
  decide +kernel
def t58014 : CertTree := (.conflictDup 0 3 7 9)
theorem t58014_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,0,4,7,5] [] [] t58014 = true := by
  decide +kernel
def t58013 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t58013_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,0,4,7,5] [8] [] t58013 = true := by
  decide +kernel
def t58012 : CertTree := (.branch false t95137 [(2,t95138),(4,t95139),(5,t95140)])
theorem t58012_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,7,4,8,5] [] [] t58012 = true := by
  dsimp only [t58012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95137_ok,t95138_ok,t95139_ok,t95140_ok]
  decide +kernel
def t58011 : CertTree := (.branch false t95133 [(2,t95134),(4,t95135),(8,t95136)])
theorem t58011_ok : checkTreeNode 11 72 9 [2,1,0,6,0,8,7,4,0,5] [] [] t58011 = true := by
  dsimp only [t58011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95133_ok,t95134_ok,t95135_ok,t95136_ok]
  decide +kernel
def t58010 : CertTree := (.branch false t95129 [(2,t95130),(5,t95131),(8,t95132)])
theorem t58010_ok : checkTreeNode 11 72 9 [2,1,0,6,8,0,7,4,0,5] [] [] t58010 = true := by
  dsimp only [t58010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95129_ok,t95130_ok,t95131_ok,t95132_ok]
  decide +kernel
def t58009 : CertTree := (.conflictDup 0 3 6 8)
theorem t58009_ok : checkTreeNode 11 72 9 [2,1,8,6,0,0,7,4,0,5] [] [] t58009 = true := by
  decide +kernel
def t58008 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t58008_ok : checkTreeNode 11 72 9 [2,1,0,6,0,0,7,4,0,5] [8] [] t58008 = true := by
  decide +kernel
def t58007 : CertTree := (.branch false t95125 [(2,t95126),(4,t95127),(6,t95128)])
theorem t58007_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,0,4,8,5] [] [] t58007 = true := by
  dsimp only [t58007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95125_ok,t95126_ok,t95127_ok,t95128_ok]
  decide +kernel
def t58006 : CertTree := (.branch false t95121 [(2,t95122),(4,t95123),(8,t95124)])
theorem t58006_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,8,4,0,5] [] [] t58006 = true := by
  dsimp only [t58006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95121_ok,t95122_ok,t95123_ok,t95124_ok]
  decide +kernel
def t58005 : CertTree := (.branch false t95117 [(2,t95118),(6,t95119),(8,t95120)])
theorem t58005_ok : checkTreeNode 11 72 9 [2,1,0,6,8,7,0,4,0,5] [] [] t58005 = true := by
  dsimp only [t58005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95117_ok,t95118_ok,t95119_ok,t95120_ok]
  decide +kernel
def t58004 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t58004_ok : checkTreeNode 11 72 9 [2,1,8,6,0,7,0,4,0,5] [] [] t58004 = true := by
  decide +kernel
def t58003 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t58003_ok : checkTreeNode 11 72 9 [2,1,0,6,0,7,0,4,0,5] [8] [] t58003 = true := by
  decide +kernel
def t58002 : CertTree := (.conflictDup 3 5 8 10)
theorem t58002_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,0,4,8,5] [] [] t58002 = true := by
  decide +kernel
def t58001 : CertTree := (.branch false t95113 [(2,t95114),(5,t95115),(8,t95116)])
theorem t58001_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,8,4,0,5] [] [] t58001 = true := by
  dsimp only [t58001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95113_ok,t95114_ok,t95115_ok,t95116_ok]
  decide +kernel
def t58000 : CertTree := (.branch false t95109 [(2,t95110),(6,t95111),(8,t95112)])
theorem t58000_ok : checkTreeNode 11 72 9 [2,1,0,6,7,8,0,4,0,5] [] [] t58000 = true := by
  dsimp only [t58000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95109_ok,t95110_ok,t95111_ok,t95112_ok]
  decide +kernel
def t57999 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t57999_ok : checkTreeNode 11 72 9 [2,1,8,6,7,0,0,4,0,5] [] [] t57999 = true := by
  decide +kernel
def t57998 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t57998_ok : checkTreeNode 11 72 9 [2,1,0,6,7,0,0,4,0,5] [8] [] t57998 = true := by
  decide +kernel
def t29723 : CertTree := (.branch false t58034 [(2,t58035),(3,t58036),(5,t58037),(6,t58038)])
theorem t29723_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,0,4,7,5] [] [] t29723 = true := by
  dsimp only [t29723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58034_ok,t58035_ok,t58036_ok,t58037_ok,t58038_ok]
  decide +kernel
def t29722 : CertTree := (.branch false t58029 [(2,t58030),(3,t58031),(5,t58032),(8,t58033)])
theorem t29722_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,7,4,0,5] [] [] t29722 = true := by
  dsimp only [t29722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58029_ok,t58030_ok,t58031_ok,t58032_ok,t58033_ok]
  decide +kernel
def t29721 : CertTree := (.branch false t58024 [(2,t58025),(3,t58026),(6,t58027),(8,t58028)])
theorem t29721_ok : checkTreeNode 11 72 8 [2,1,0,0,6,7,0,4,0,5] [] [] t29721 = true := by
  dsimp only [t29721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58024_ok,t58025_ok,t58026_ok,t58027_ok,t58028_ok]
  decide +kernel
def t29720 : CertTree := (.branch false t58019 [(2,t58020),(5,t58021),(6,t58022),(8,t58023)])
theorem t29720_ok : checkTreeNode 11 72 8 [2,1,0,7,6,0,0,4,0,5] [] [] t29720 = true := by
  dsimp only [t29720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58019_ok,t58020_ok,t58021_ok,t58022_ok,t58023_ok]
  decide +kernel
def t29719 : CertTree := (.advance 1 3 t58018)
theorem t29719_ok : checkTreeNode 11 72 8 [2,1,7,0,6,0,0,4,0,5] [] [] t29719 = true := by
  dsimp only [t29719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58018_ok]
  decide +kernel
def t29718 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t29718_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,0,4,0,5] [7] [] t29718 = true := by
  decide +kernel
def t29717 : CertTree := (.branch false t58013 [(2,t58014),(4,t58015),(5,t58016),(6,t58017)])
theorem t29717_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,0,4,7,5] [] [] t29717 = true := by
  dsimp only [t29717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58013_ok,t58014_ok,t58015_ok,t58016_ok,t58017_ok]
  decide +kernel
def t29716 : CertTree := (.branch false t58008 [(2,t58009),(4,t58010),(5,t58011),(8,t58012)])
theorem t29716_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,7,4,0,5] [] [] t29716 = true := by
  dsimp only [t29716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58008_ok,t58009_ok,t58010_ok,t58011_ok,t58012_ok]
  decide +kernel
def t29715 : CertTree := (.branch false t58003 [(2,t58004),(4,t58005),(6,t58006),(8,t58007)])
theorem t29715_ok : checkTreeNode 11 72 8 [2,1,0,6,0,7,0,4,0,5] [] [] t29715 = true := by
  dsimp only [t29715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58003_ok,t58004_ok,t58005_ok,t58006_ok,t58007_ok]
  decide +kernel
def t29714 : CertTree := (.branch false t57998 [(2,t57999),(5,t58000),(6,t58001),(8,t58002)])
theorem t29714_ok : checkTreeNode 11 72 8 [2,1,0,6,7,0,0,4,0,5] [] [] t29714 = true := by
  dsimp only [t29714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57998_ok,t57999_ok,t58000_ok,t58001_ok,t58002_ok]
  decide +kernel
def t29713 : CertTree := (.dual 10001 [(1667,p 0x2a52504513462902946),(833,p 0x152928227962948)] [])
theorem t29713_ok : checkTreeNode 11 72 8 [2,1,7,6,0,0,0,4,0,5] [] [] t29713 = true := by
  decide +kernel
def t29712 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t29712_ok : checkTreeNode 11 72 8 [2,1,0,6,0,0,0,4,0,5] [7] [] t29712 = true := by
  decide +kernel
def t12294 : CertTree := (.branch false t29718 [(2,t29719),(3,t29720),(5,t29721),(6,t29722),(8,t29723)])
theorem t12294_ok : checkTreeNode 11 72 7 [2,1,0,0,6,0,0,4,0,5] [] [] t12294 = true := by
  dsimp only [t12294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29718_ok,t29719_ok,t29720_ok,t29721_ok,t29722_ok,t29723_ok]
  decide +kernel
def t12293 : CertTree := (.branch false t29712 [(2,t29713),(4,t29714),(5,t29715),(6,t29716),(8,t29717)])
theorem t12293_ok : checkTreeNode 11 72 7 [2,1,0,6,0,0,0,4,0,5] [] [] t12293 = true := by
  dsimp only [t12293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29712_ok,t29713_ok,t29714_ok,t29715_ok,t29716_ok,t29717_ok]
  decide +kernel
end Pure11L72
