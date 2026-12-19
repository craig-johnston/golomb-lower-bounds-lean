import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230505 : CertTree := (.conflictDup 2 5 7 10)
theorem t230505_ok : checkTreeNode 11 72 19 [3,1,11,10,6,8,5,18,7,2] [17] [] t230505 = true := by
  decide +kernel
def t230504 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230504_ok : checkTreeNode 11 72 19 [3,1,11,10,6,8,5,0,7,2] [18,17] [] t230504 = true := by
  decide +kernel
def t230192 : CertTree := (.conflictDup 3 6 7 9)
theorem t230192_ok : checkTreeNode 11 72 18 [3,1,11,10,6,8,5,17,7,2] [] [] t230192 = true := by
  decide +kernel
def t230191 : CertTree := (.branch false t230504 [(7,t230505)])
theorem t230191_ok : checkTreeNode 11 72 18 [3,1,11,10,6,8,5,0,7,2] [17] [] t230191 = true := by
  dsimp only [t230191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230504_ok,t230505_ok]
  decide +kernel
def t229522 : CertTree := (.branch false t230191 [(7,t230192)])
theorem t229522_ok : checkTreeNode 11 72 17 [3,1,11,10,6,8,5,0,7,2] [] [] t229522 = true := by
  dsimp only [t229522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230191_ok,t230192_ok]
  decide +kernel
def t227784 : CertTree := (.advance 3 5 t229522)
theorem t227784_ok : checkTreeNode 11 72 16 [3,1,11,10,6,8,5,0,7,2] [] [] t227784 = true := by
  dsimp only [t227784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229522_ok]
  decide +kernel
def t224487 : CertTree := (.advance 0 3 t227784)
theorem t224487_ok : checkTreeNode 11 72 15 [3,1,11,10,6,8,5,0,7,2] [] [] t224487 = true := by
  dsimp only [t224487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227784_ok]
  decide +kernel
def t224486 : CertTree := (.conflictDup 1 4 6 9)
theorem t224486_ok : checkTreeNode 11 72 15 [3,1,14,9,6,7,5,11,8,2] [] [] t224486 = true := by
  decide +kernel
def t224485 : CertTree := (.dual 5 [(1,p 0x24418818c2)] [])
theorem t224485_ok : checkTreeNode 11 72 15 [3,1,0,9,6,7,5,11,8,2] [14] [] t224485 = true := by
  decide +kernel
def t224484 : CertTree := (.conflictDup 3 6 7 9)
theorem t224484_ok : checkTreeNode 11 72 15 [3,1,0,9,6,7,5,14,8,2] [11] [] t224484 = true := by
  decide +kernel
def t224483 : CertTree := (.conflictDup 0 3 4 7)
theorem t224483_ok : checkTreeNode 11 72 15 [3,1,14,9,6,7,5,0,8,2] [11] [] t224483 = true := by
  decide +kernel
def t224482 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224482_ok : checkTreeNode 11 72 15 [3,1,0,9,6,7,5,0,8,2] [14,11] [] t224482 = true := by
  decide +kernel
def t224481 : CertTree := (.conflictDup 0 5 7 10)
theorem t224481_ok : checkTreeNode 11 72 15 [3,1,7,9,6,13,5,14,10,2] [] [] t224481 = true := by
  decide +kernel
def t224480 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t224480_ok : checkTreeNode 11 72 15 [3,1,7,9,6,13,5,0,10,2] [14] [] t224480 = true := by
  decide +kernel
def t216923 : CertTree := (.advance 4 6 t224487)
theorem t216923_ok : checkTreeNode 11 72 14 [3,1,11,10,6,8,5,0,7,2] [] [] t216923 = true := by
  dsimp only [t216923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224487_ok]
  decide +kernel
def t216922 : CertTree := (.branch false t224485 [(2,t224486)])
theorem t216922_ok : checkTreeNode 11 72 14 [3,1,0,9,6,7,5,11,8,2] [] [] t216922 = true := by
  dsimp only [t216922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224485_ok,t224486_ok]
  decide +kernel
def t216921 : CertTree := (.branch false t224482 [(2,t224483),(7,t224484)])
theorem t216921_ok : checkTreeNode 11 72 14 [3,1,0,9,6,7,5,0,8,2] [11] [] t216921 = true := by
  dsimp only [t216921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224482_ok,t224483_ok,t224484_ok]
  decide +kernel
def t216920 : CertTree := (.conflictDup 4 6 7 9)
theorem t216920_ok : checkTreeNode 11 72 14 [3,1,7,0,6,13,5,9,10,2] [] [] t216920 = true := by
  decide +kernel
def t216919 : CertTree := (.conflictDup 1 4 7 10)
theorem t216919_ok : checkTreeNode 11 72 14 [3,1,7,13,6,0,5,9,10,2] [] [] t216919 = true := by
  decide +kernel
def t216918 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t216918_ok : checkTreeNode 11 72 14 [3,1,7,0,6,0,5,9,10,2] [13] [] t216918 = true := by
  decide +kernel
def t216917 : CertTree := (.conflictDup 5 7 8 10)
theorem t216917_ok : checkTreeNode 11 72 14 [3,1,7,12,6,10,5,9,13,2] [] [] t216917 = true := by
  decide +kernel
def t216916 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t216916_ok : checkTreeNode 11 72 14 [3,1,7,12,6,10,5,9,0,2] [13] [] t216916 = true := by
  decide +kernel
def t216915 : CertTree := (.conflictDup 1 5 7 9)
theorem t216915_ok : checkTreeNode 11 72 14 [3,1,7,9,6,0,5,13,10,2] [] [] t216915 = true := by
  decide +kernel
def t216914 : CertTree := (.branch false t224480 [(7,t224481)])
theorem t216914_ok : checkTreeNode 11 72 14 [3,1,7,9,6,13,5,0,10,2] [] [] t216914 = true := by
  dsimp only [t216914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224480_ok,t224481_ok]
  decide +kernel
def t216913 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t216913_ok : checkTreeNode 11 72 14 [3,1,7,9,6,0,5,0,10,2] [13] [] t216913 = true := by
  decide +kernel
def t201398 : CertTree := (.conflictDup 5 7 7 10)
theorem t201398_ok : checkTreeNode 11 72 13 [3,1,10,0,6,12,5,8,7,2] [] [] t201398 = true := by
  decide +kernel
def t201397 : CertTree := (.conflictDup 2 4 6 10)
theorem t201397_ok : checkTreeNode 11 72 13 [3,1,10,12,6,0,5,8,7,2] [] [] t201397 = true := by
  decide +kernel
def t201396 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t201396_ok : checkTreeNode 11 72 13 [3,1,10,0,6,0,5,8,7,2] [12] [] t201396 = true := by
  decide +kernel
def t201395 : CertTree := (.advance 5 7 t216923)
theorem t201395_ok : checkTreeNode 11 72 13 [3,1,11,10,6,8,5,0,7,2] [] [] t201395 = true := by
  dsimp only [t201395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216923_ok]
  decide +kernel
def t201394 : CertTree := (.conflictDup 4 7 7 9)
theorem t201394_ok : checkTreeNode 11 72 13 [3,1,0,10,6,8,5,12,7,2] [11] [] t201394 = true := by
  decide +kernel
def t201393 : CertTree := (.conflictDup 1 3 5 7)
theorem t201393_ok : checkTreeNode 11 72 13 [3,1,12,10,6,8,5,0,7,2] [11] [] t201393 = true := by
  decide +kernel
def t201392 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201392_ok : checkTreeNode 11 72 13 [3,1,0,10,6,8,5,0,7,2] [12,11] [] t201392 = true := by
  decide +kernel
def t201391 : CertTree := (.conflictDup 5 7 7 9)
theorem t201391_ok : checkTreeNode 11 72 13 [3,1,0,8,6,12,5,10,7,2] [11] [] t201391 = true := by
  decide +kernel
def t201390 : CertTree := (.conflictDup 0 4 6 10)
theorem t201390_ok : checkTreeNode 11 72 13 [3,1,12,8,6,0,5,10,7,2] [11] [] t201390 = true := by
  decide +kernel
def t201389 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201389_ok : checkTreeNode 11 72 13 [3,1,0,8,6,0,5,10,7,2] [12,11] [] t201389 = true := by
  decide +kernel
def t201388 : CertTree := (.conflictDup 4 7 7 10)
theorem t201388_ok : checkTreeNode 11 72 13 [3,1,0,8,6,10,5,12,7,2] [11] [] t201388 = true := by
  decide +kernel
def t201387 : CertTree := (.conflictDup 1 4 4 7)
theorem t201387_ok : checkTreeNode 11 72 13 [3,1,12,8,6,10,5,0,7,2] [11] [] t201387 = true := by
  decide +kernel
def t201386 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201386_ok : checkTreeNode 11 72 13 [3,1,0,8,6,10,5,0,7,2] [12,11] [] t201386 = true := by
  decide +kernel
def t201385 : CertTree := (.conflictDup 4 6 7 9)
theorem t201385_ok : checkTreeNode 11 72 13 [3,1,0,8,6,12,5,11,7,2] [10] [] t201385 = true := by
  decide +kernel
def t201384 : CertTree := (.conflictDup 2 4 7 10)
theorem t201384_ok : checkTreeNode 11 72 13 [3,1,12,8,6,0,5,11,7,2] [10] [] t201384 = true := by
  decide +kernel
def t201383 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201383_ok : checkTreeNode 11 72 13 [3,1,0,8,6,0,5,11,7,2] [12,10] [] t201383 = true := by
  decide +kernel
def t201382 : CertTree := (.conflictDup 4 6 6 8)
theorem t201382_ok : checkTreeNode 11 72 13 [3,1,0,8,6,11,5,12,7,2] [10] [] t201382 = true := by
  decide +kernel
def t201381 : CertTree := (.conflictDup 0 3 5 7)
theorem t201381_ok : checkTreeNode 11 72 13 [3,1,12,8,6,11,5,0,7,2] [10] [] t201381 = true := by
  decide +kernel
def t201380 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201380_ok : checkTreeNode 11 72 13 [3,1,0,8,6,11,5,0,7,2] [12,10] [] t201380 = true := by
  decide +kernel
def t201379 : CertTree := (.advance 4 6 t216922)
theorem t201379_ok : checkTreeNode 11 72 13 [3,1,0,9,6,7,5,11,8,2] [] [] t201379 = true := by
  dsimp only [t201379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216922_ok]
  decide +kernel
def t201378 : CertTree := (.advance 4 6 t216921)
theorem t201378_ok : checkTreeNode 11 72 13 [3,1,0,9,6,7,5,0,8,2] [11] [] t201378 = true := by
  dsimp only [t201378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216921_ok]
  decide +kernel
def t201377 : CertTree := (.conflictDup 2 4 7 9)
theorem t201377_ok : checkTreeNode 11 72 13 [3,1,12,7,6,9,5,11,8,2] [] [] t201377 = true := by
  decide +kernel
def t201376 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t201376_ok : checkTreeNode 11 72 13 [3,1,0,7,6,9,5,11,8,2] [12] [] t201376 = true := by
  decide +kernel
def t201375 : CertTree := (.branch false t216918 [(3,t216919),(5,t216920)])
theorem t201375_ok : checkTreeNode 11 72 13 [3,1,7,0,6,0,5,9,10,2] [] [] t201375 = true := by
  dsimp only [t201375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216918_ok,t216919_ok,t216920_ok]
  decide +kernel
def t201374 : CertTree := (.conflictDup 6 8 8 10)
theorem t201374_ok : checkTreeNode 11 72 13 [3,1,7,0,6,10,5,9,12,2] [] [] t201374 = true := by
  decide +kernel
def t201373 : CertTree := (.branch false t216916 [(8,t216917)])
theorem t201373_ok : checkTreeNode 11 72 13 [3,1,7,12,6,10,5,9,0,2] [] [] t201373 = true := by
  dsimp only [t201373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216916_ok,t216917_ok]
  decide +kernel
def t201372 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t201372_ok : checkTreeNode 11 72 13 [3,1,7,0,6,10,5,9,0,2] [12] [] t201372 = true := by
  decide +kernel
def t201371 : CertTree := (.conflictDup 6 8 8 10)
theorem t201371_ok : checkTreeNode 11 72 13 [3,1,7,10,6,0,5,9,12,2] [] [] t201371 = true := by
  decide +kernel
def t201370 : CertTree := (.conflictDup 2 4 5 7)
theorem t201370_ok : checkTreeNode 11 72 13 [3,1,7,10,6,12,5,9,0,2] [] [] t201370 = true := by
  decide +kernel
def t201369 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t201369_ok : checkTreeNode 11 72 13 [3,1,7,10,6,0,5,9,0,2] [12] [] t201369 = true := by
  decide +kernel
def t201368 : CertTree := (.branch false t216913 [(5,t216914),(7,t216915)])
theorem t201368_ok : checkTreeNode 11 72 13 [3,1,7,9,6,0,5,0,10,2] [] [] t201368 = true := by
  dsimp only [t201368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216913_ok,t216914_ok,t216915_ok]
  decide +kernel
def t201367 : CertTree := (.conflictDup 3 6 6 9)
theorem t201367_ok : checkTreeNode 11 72 13 [3,1,0,6,10,8,5,12,7,2] [11] [] t201367 = true := by
  decide +kernel
def t201366 : CertTree := (.conflictDup 1 3 5 7)
theorem t201366_ok : checkTreeNode 11 72 13 [3,1,12,6,10,8,5,0,7,2] [11] [] t201366 = true := by
  decide +kernel
def t201365 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201365_ok : checkTreeNode 11 72 13 [3,1,0,6,10,8,5,0,7,2] [12,11] [] t201365 = true := by
  decide +kernel
def t201364 : CertTree := (.conflictDup 1 4 6 8)
theorem t201364_ok : checkTreeNode 11 72 13 [3,1,10,6,0,8,5,12,7,2] [] [] t201364 = true := by
  decide +kernel
def t201363 : CertTree := (.conflictDup 0 4 4 6)
theorem t201363_ok : checkTreeNode 11 72 13 [3,1,10,6,12,8,5,0,7,2] [] [] t201363 = true := by
  decide +kernel
def t201362 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t201362_ok : checkTreeNode 11 72 13 [3,1,10,6,0,8,5,0,7,2] [12] [] t201362 = true := by
  decide +kernel
def t201361 : CertTree := (.conflictDup 3 6 6 9)
theorem t201361_ok : checkTreeNode 11 72 13 [3,1,0,6,8,10,5,12,7,2] [11] [] t201361 = true := by
  decide +kernel
def t201360 : CertTree := (.conflictDup 2 4 4 6)
theorem t201360_ok : checkTreeNode 11 72 13 [3,1,12,6,8,10,5,0,7,2] [11] [] t201360 = true := by
  decide +kernel
def t201359 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t201359_ok : checkTreeNode 11 72 13 [3,1,0,6,8,10,5,0,7,2] [12,11] [] t201359 = true := by
  decide +kernel
def t174884 : CertTree := (.conflictDup 4 6 7 10)
theorem t174884_ok : checkTreeNode 11 72 12 [3,1,0,10,6,11,5,8,7,2] [] [] t174884 = true := by
  decide +kernel
def t174883 : CertTree := (.conflictDup 0 3 7 9)
theorem t174883_ok : checkTreeNode 11 72 12 [3,1,11,10,6,0,5,8,7,2] [] [] t174883 = true := by
  decide +kernel
def t174882 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t174882_ok : checkTreeNode 11 72 12 [3,1,0,10,6,0,5,8,7,2] [11] [] t174882 = true := by
  decide +kernel
def t174881 : CertTree := (.branch false t201396 [(3,t201397),(5,t201398)])
theorem t174881_ok : checkTreeNode 11 72 12 [3,1,10,0,6,0,5,8,7,2] [] [] t174881 = true := by
  dsimp only [t174881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201396_ok,t201397_ok,t201398_ok]
  decide +kernel
def t174880 : CertTree := (.conflictDup 3 5 6 8)
theorem t174880_ok : checkTreeNode 11 72 12 [3,1,0,10,6,8,5,11,7,2] [] [] t174880 = true := by
  decide +kernel
def t174879 : CertTree := (.advance 1 3 t201395)
theorem t174879_ok : checkTreeNode 11 72 12 [3,1,11,10,6,8,5,0,7,2] [] [] t174879 = true := by
  dsimp only [t174879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201395_ok]
  decide +kernel
def t174878 : CertTree := (.branch false t201392 [(2,t201393),(7,t201394)])
theorem t174878_ok : checkTreeNode 11 72 12 [3,1,0,10,6,8,5,0,7,2] [11] [] t174878 = true := by
  dsimp only [t174878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201392_ok,t201393_ok,t201394_ok]
  decide +kernel
def t174877 : CertTree := (.conflictDup 4 6 7 9)
theorem t174877_ok : checkTreeNode 11 72 12 [3,1,0,8,6,11,5,10,7,2] [] [] t174877 = true := by
  decide +kernel
def t174876 : CertTree := (.conflictDup 2 4 7 10)
theorem t174876_ok : checkTreeNode 11 72 12 [3,1,11,8,6,0,5,10,7,2] [] [] t174876 = true := by
  decide +kernel
def t174875 : CertTree := (.branch false t201389 [(2,t201390),(5,t201391)])
theorem t174875_ok : checkTreeNode 11 72 12 [3,1,0,8,6,0,5,10,7,2] [11] [] t174875 = true := by
  dsimp only [t174875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201389_ok,t201390_ok,t201391_ok]
  decide +kernel
def t174874 : CertTree := (.conflictDup 4 6 6 8)
theorem t174874_ok : checkTreeNode 11 72 12 [3,1,0,8,6,10,5,11,7,2] [] [] t174874 = true := by
  decide +kernel
def t174873 : CertTree := (.conflictDup 0 3 5 7)
theorem t174873_ok : checkTreeNode 11 72 12 [3,1,11,8,6,10,5,0,7,2] [] [] t174873 = true := by
  decide +kernel
def t174872 : CertTree := (.branch false t201386 [(2,t201387),(7,t201388)])
theorem t174872_ok : checkTreeNode 11 72 12 [3,1,0,8,6,10,5,0,7,2] [11] [] t174872 = true := by
  dsimp only [t174872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201386_ok,t201387_ok,t201388_ok]
  decide +kernel
def t174871 : CertTree := (.branch false t201383 [(2,t201384),(5,t201385)])
theorem t174871_ok : checkTreeNode 11 72 12 [3,1,0,8,6,0,5,11,7,2] [10] [] t174871 = true := by
  dsimp only [t174871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201383_ok,t201384_ok,t201385_ok]
  decide +kernel
def t174870 : CertTree := (.branch false t201380 [(2,t201381),(7,t201382)])
theorem t174870_ok : checkTreeNode 11 72 12 [3,1,0,8,6,11,5,0,7,2] [10] [] t174870 = true := by
  dsimp only [t174870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201380_ok,t201381_ok,t201382_ok]
  decide +kernel
def t174869 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t174869_ok : checkTreeNode 11 72 12 [3,1,11,8,6,0,5,0,7,2] [10] [] t174869 = true := by
  decide +kernel
def t174868 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t174868_ok : checkTreeNode 11 72 12 [3,1,0,8,6,0,5,0,7,2] [11,10] [] t174868 = true := by
  decide +kernel
def t174867 : CertTree := (.conflictDup 3 5 6 8)
theorem t174867_ok : checkTreeNode 11 72 12 [3,1,0,10,6,0,5,11,7,2] [8] [] t174867 = true := by
  decide +kernel
def t174866 : CertTree := (.conflictDup 3 5 5 7)
theorem t174866_ok : checkTreeNode 11 72 12 [3,1,0,10,6,11,5,0,7,2] [8] [] t174866 = true := by
  decide +kernel
def t174865 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t174865_ok : checkTreeNode 11 72 12 [3,1,11,10,6,0,5,0,7,2] [8] [] t174865 = true := by
  decide +kernel
def t174864 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t174864_ok : checkTreeNode 11 72 12 [3,1,0,10,6,0,5,0,7,2] [11,8] [] t174864 = true := by
  decide +kernel
def t174863 : CertTree := (.conflictDup 0 3 8 10)
theorem t174863_ok : checkTreeNode 11 72 12 [3,1,9,8,6,0,5,7,11,2] [] [] t174863 = true := by
  decide +kernel
def t174862 : CertTree := (.conflictDup 2 5 5 8)
theorem t174862_ok : checkTreeNode 11 72 12 [3,1,9,8,6,11,5,7,0,2] [] [] t174862 = true := by
  decide +kernel
def t174861 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t174861_ok : checkTreeNode 11 72 12 [3,1,9,8,6,0,5,7,0,2] [11] [] t174861 = true := by
  decide +kernel
def t174860 : CertTree := (.conflictDup 3 5 7 9)
theorem t174860_ok : checkTreeNode 11 72 12 [3,1,0,11,6,7,5,9,8,2] [] [] t174860 = true := by
  decide +kernel
def t174859 : CertTree := (.conflictDup 1 3 5 7)
theorem t174859_ok : checkTreeNode 11 72 12 [3,1,11,0,6,7,5,9,8,2] [] [] t174859 = true := by
  decide +kernel
def t174858 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t174858_ok : checkTreeNode 11 72 12 [3,1,0,0,6,7,5,9,8,2] [11] [] t174858 = true := by
  decide +kernel
def t174857 : CertTree := (.advance 5 7 t201379)
theorem t174857_ok : checkTreeNode 11 72 12 [3,1,0,9,6,7,5,11,8,2] [] [] t174857 = true := by
  dsimp only [t174857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201379_ok]
  decide +kernel
def t174856 : CertTree := (.conflictDup 1 3 5 7)
theorem t174856_ok : checkTreeNode 11 72 12 [3,1,11,9,6,7,5,0,8,2] [] [] t174856 = true := by
  decide +kernel
def t174855 : CertTree := (.advance 5 7 t201378)
theorem t174855_ok : checkTreeNode 11 72 12 [3,1,0,9,6,7,5,0,8,2] [11] [] t174855 = true := by
  dsimp only [t174855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201378_ok]
  decide +kernel
def t174854 : CertTree := (.conflictDup 4 6 7 9)
theorem t174854_ok : checkTreeNode 11 72 12 [3,1,0,7,6,11,5,9,8,2] [] [] t174854 = true := by
  decide +kernel
def t174853 : CertTree := (.conflictDup 1 4 7 10)
theorem t174853_ok : checkTreeNode 11 72 12 [3,1,11,7,6,0,5,9,8,2] [] [] t174853 = true := by
  decide +kernel
def t174852 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t174852_ok : checkTreeNode 11 72 12 [3,1,0,7,6,0,5,9,8,2] [11] [] t174852 = true := by
  decide +kernel
def t174851 : CertTree := (.branch false t201376 [(2,t201377)])
theorem t174851_ok : checkTreeNode 11 72 12 [3,1,0,7,6,9,5,11,8,2] [] [] t174851 = true := by
  dsimp only [t174851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201376_ok,t201377_ok]
  decide +kernel
def t174850 : CertTree := (.conflictDup 0 3 4 6)
theorem t174850_ok : checkTreeNode 11 72 12 [3,1,11,7,6,9,5,0,8,2] [] [] t174850 = true := by
  decide +kernel
def t174849 : CertTree := (.dual 8 [(1,p 0xa948388418420a2c518820c2)] [])
theorem t174849_ok : checkTreeNode 11 72 12 [3,1,0,7,6,9,5,0,8,2] [11] [] t174849 = true := by
  decide +kernel
def t174848 : CertTree := (.advance 8 10 t201375)
theorem t174848_ok : checkTreeNode 11 72 12 [3,1,7,0,6,0,5,9,10,2] [] [] t174848 = true := by
  dsimp only [t174848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201375_ok]
  decide +kernel
def t174847 : CertTree := (.branch false t201372 [(3,t201373),(8,t201374)])
theorem t174847_ok : checkTreeNode 11 72 12 [3,1,7,0,6,10,5,9,0,2] [] [] t174847 = true := by
  dsimp only [t174847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201372_ok,t201373_ok,t201374_ok]
  decide +kernel
def t174846 : CertTree := (.branch false t201369 [(5,t201370),(8,t201371)])
theorem t174846_ok : checkTreeNode 11 72 12 [3,1,7,10,6,0,5,9,0,2] [] [] t174846 = true := by
  dsimp only [t174846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201369_ok,t201370_ok,t201371_ok]
  decide +kernel
def t174845 : CertTree := (.advance 8 10 t201368)
theorem t174845_ok : checkTreeNode 11 72 12 [3,1,7,9,6,0,5,0,10,2] [] [] t174845 = true := by
  dsimp only [t174845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201368_ok]
  decide +kernel
def t174844 : CertTree := (.conflictDup 3 5 5 7)
theorem t174844_ok : checkTreeNode 11 72 12 [3,1,0,6,10,11,5,8,7,2] [] [] t174844 = true := by
  decide +kernel
def t174843 : CertTree := (.conflictDup 2 4 7 10)
theorem t174843_ok : checkTreeNode 11 72 12 [3,1,11,6,10,0,5,8,7,2] [] [] t174843 = true := by
  decide +kernel
def t174842 : CertTree := (.dual 6 [(1,p 0x1e318a24418820c2)] [])
theorem t174842_ok : checkTreeNode 11 72 12 [3,1,0,6,10,0,5,8,7,2] [11] [] t174842 = true := by
  decide +kernel
def t174841 : CertTree := (.conflictDup 4 6 7 10)
theorem t174841_ok : checkTreeNode 11 72 12 [3,1,0,6,11,8,5,10,7,2] [] [] t174841 = true := by
  decide +kernel
def t174840 : CertTree := (.conflictDup 2 4 7 9)
theorem t174840_ok : checkTreeNode 11 72 12 [3,1,11,6,0,8,5,10,7,2] [] [] t174840 = true := by
  decide +kernel
def t174839 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t174839_ok : checkTreeNode 11 72 12 [3,1,0,6,0,8,5,10,7,2] [11] [] t174839 = true := by
  decide +kernel
def t174838 : CertTree := (.conflictDup 4 6 7 9)
theorem t174838_ok : checkTreeNode 11 72 12 [3,1,0,6,10,8,5,11,7,2] [] [] t174838 = true := by
  decide +kernel
def t174837 : CertTree := (.conflictDup 1 4 4 6)
theorem t174837_ok : checkTreeNode 11 72 12 [3,1,11,6,10,8,5,0,7,2] [] [] t174837 = true := by
  decide +kernel
def t174836 : CertTree := (.branch false t201365 [(2,t201366),(7,t201367)])
theorem t174836_ok : checkTreeNode 11 72 12 [3,1,0,6,10,8,5,0,7,2] [11] [] t174836 = true := by
  dsimp only [t174836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201365_ok,t201366_ok,t201367_ok]
  decide +kernel
def t174835 : CertTree := (.branch false t201362 [(4,t201363),(7,t201364)])
theorem t174835_ok : checkTreeNode 11 72 12 [3,1,10,6,0,8,5,0,7,2] [] [] t174835 = true := by
  dsimp only [t174835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201362_ok,t201363_ok,t201364_ok]
  decide +kernel
def t174834 : CertTree := (.conflictDup 4 6 7 10)
theorem t174834_ok : checkTreeNode 11 72 12 [3,1,0,6,8,11,5,10,7,2] [] [] t174834 = true := by
  decide +kernel
def t174833 : CertTree := (.conflictDup 2 4 7 9)
theorem t174833_ok : checkTreeNode 11 72 12 [3,1,11,6,8,0,5,10,7,2] [] [] t174833 = true := by
  decide +kernel
def t174832 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t174832_ok : checkTreeNode 11 72 12 [3,1,0,6,8,0,5,10,7,2] [11] [] t174832 = true := by
  decide +kernel
def t174831 : CertTree := (.conflictDup 4 6 7 9)
theorem t174831_ok : checkTreeNode 11 72 12 [3,1,0,6,8,10,5,11,7,2] [] [] t174831 = true := by
  decide +kernel
def t174830 : CertTree := (.conflictDup 0 3 5 7)
theorem t174830_ok : checkTreeNode 11 72 12 [3,1,11,6,8,10,5,0,7,2] [] [] t174830 = true := by
  decide +kernel
def t174829 : CertTree := (.branch false t201359 [(2,t201360),(7,t201361)])
theorem t174829_ok : checkTreeNode 11 72 12 [3,1,0,6,8,10,5,0,7,2] [11] [] t174829 = true := by
  dsimp only [t174829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201359_ok,t201360_ok,t201361_ok]
  decide +kernel
def t174828 : CertTree := (.conflictDup 3 5 7 10)
theorem t174828_ok : checkTreeNode 11 72 12 [3,1,0,6,11,9,5,7,8,2] [] [] t174828 = true := by
  decide +kernel
def t174827 : CertTree := (.conflictDup 2 4 7 10)
theorem t174827_ok : checkTreeNode 11 72 12 [3,1,11,6,0,9,5,7,8,2] [] [] t174827 = true := by
  decide +kernel
def t174826 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t174826_ok : checkTreeNode 11 72 12 [3,1,0,6,0,9,5,7,8,2] [11] [] t174826 = true := by
  decide +kernel
def t174825 : CertTree := (.conflictDup 3 5 7 9)
theorem t174825_ok : checkTreeNode 11 72 12 [3,1,0,6,11,7,5,9,8,2] [] [] t174825 = true := by
  decide +kernel
def t174824 : CertTree := (.conflictDup 2 4 7 9)
theorem t174824_ok : checkTreeNode 11 72 12 [3,1,11,6,0,7,5,9,8,2] [] [] t174824 = true := by
  decide +kernel
def t174823 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t174823_ok : checkTreeNode 11 72 12 [3,1,0,6,0,7,5,9,8,2] [11] [] t174823 = true := by
  decide +kernel
def t174822 : CertTree := (.conflictDup 4 7 7 10)
theorem t174822_ok : checkTreeNode 11 72 12 [3,1,0,6,9,7,5,11,8,2] [] [] t174822 = true := by
  decide +kernel
def t174821 : CertTree := (.conflictDup 1 3 5 7)
theorem t174821_ok : checkTreeNode 11 72 12 [3,1,11,6,9,7,5,0,8,2] [] [] t174821 = true := by
  decide +kernel
def t174820 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t174820_ok : checkTreeNode 11 72 12 [3,1,0,6,9,7,5,0,8,2] [11] [] t174820 = true := by
  decide +kernel
def t174819 : CertTree := (.conflictDup 3 6 6 10)
theorem t174819_ok : checkTreeNode 11 72 12 [3,1,0,6,7,11,5,9,8,2] [] [] t174819 = true := by
  decide +kernel
def t174818 : CertTree := (.conflictDup 2 4 7 9)
theorem t174818_ok : checkTreeNode 11 72 12 [3,1,11,6,7,0,5,9,8,2] [] [] t174818 = true := by
  decide +kernel
def t174817 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2)] [])
theorem t174817_ok : checkTreeNode 11 72 12 [3,1,0,6,7,0,5,9,8,2] [11] [] t174817 = true := by
  decide +kernel
def t174816 : CertTree := (.conflictDup 4 7 7 10)
theorem t174816_ok : checkTreeNode 11 72 12 [3,1,0,6,7,9,5,11,8,2] [] [] t174816 = true := by
  decide +kernel
def t174815 : CertTree := (.conflictDup 0 4 4 7)
theorem t174815_ok : checkTreeNode 11 72 12 [3,1,11,6,7,9,5,0,8,2] [] [] t174815 = true := by
  decide +kernel
def t174814 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t174814_ok : checkTreeNode 11 72 12 [3,1,0,6,7,9,5,0,8,2] [11] [] t174814 = true := by
  decide +kernel
def t140220 : CertTree := (.conflictDup 5 7 7 9)
theorem t140220_ok : checkTreeNode 11 72 11 [3,1,0,0,6,10,5,8,7,2] [] [] t140220 = true := by
  decide +kernel
def t140219 : CertTree := (.branch false t174882 [(2,t174883),(5,t174884)])
theorem t140219_ok : checkTreeNode 11 72 11 [3,1,0,10,6,0,5,8,7,2] [] [] t140219 = true := by
  dsimp only [t140219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174882_ok,t174883_ok,t174884_ok]
  decide +kernel
def t140218 : CertTree := (.advance 1 3 t174881)
theorem t140218_ok : checkTreeNode 11 72 11 [3,1,10,0,6,0,5,8,7,2] [] [] t140218 = true := by
  dsimp only [t140218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174881_ok]
  decide +kernel
def t140217 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t140217_ok : checkTreeNode 11 72 11 [3,1,0,0,6,0,5,8,7,2] [10] [] t140217 = true := by
  decide +kernel
def t140216 : CertTree := (.conflictDup 4 7 7 10)
theorem t140216_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,5,10,7,2] [] [] t140216 = true := by
  decide +kernel
def t140215 : CertTree := (.branch false t174878 [(2,t174879),(7,t174880)])
theorem t140215_ok : checkTreeNode 11 72 11 [3,1,0,10,6,8,5,0,7,2] [] [] t140215 = true := by
  dsimp only [t140215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174878_ok,t174879_ok,t174880_ok]
  decide +kernel
def t140214 : CertTree := (.conflictDup 0 3 4 6)
theorem t140214_ok : checkTreeNode 11 72 11 [3,1,10,0,6,8,5,0,7,2] [] [] t140214 = true := by
  decide +kernel
def t140213 : CertTree := (.dual 3 [(1,p 0x990838b1c318818c2)] [])
theorem t140213_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,5,0,7,2] [10] [] t140213 = true := by
  decide +kernel
def t140212 : CertTree := (.branch false t174875 [(2,t174876),(5,t174877)])
theorem t140212_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,5,10,7,2] [] [] t140212 = true := by
  dsimp only [t140212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174875_ok,t174876_ok,t174877_ok]
  decide +kernel
def t140211 : CertTree := (.branch false t174872 [(2,t174873),(7,t174874)])
theorem t140211_ok : checkTreeNode 11 72 11 [3,1,0,8,6,10,5,0,7,2] [] [] t140211 = true := by
  dsimp only [t140211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174872_ok,t174873_ok,t174874_ok]
  decide +kernel
def t140210 : CertTree := (.conflictDup 0 3 3 5)
theorem t140210_ok : checkTreeNode 11 72 11 [3,1,10,8,6,0,5,0,7,2] [] [] t140210 = true := by
  decide +kernel
def t140209 : CertTree := (.branch false t174868 [(2,t174869),(5,t174870),(7,t174871)])
theorem t140209_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,5,0,7,2] [10] [] t140209 = true := by
  dsimp only [t140209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174868_ok,t174869_ok,t174870_ok,t174871_ok]
  decide +kernel
def t140208 : CertTree := (.dual 4 [(1,p 0x78e628b24318818c2)] [])
theorem t140208_ok : checkTreeNode 11 72 11 [3,1,0,0,6,0,5,10,7,2] [8] [] t140208 = true := by
  decide +kernel
def t140207 : CertTree := (.dual 9 [(2,p 0xa90838b1c318818c2),(1,p 0x10840b1c318818c2)] [])
theorem t140207_ok : checkTreeNode 11 72 11 [3,1,0,0,6,10,5,0,7,2] [8] [] t140207 = true := by
  decide +kernel
def t140206 : CertTree := (.branch false t174864 [(2,t174865),(5,t174866),(7,t174867)])
theorem t140206_ok : checkTreeNode 11 72 11 [3,1,0,10,6,0,5,0,7,2] [8] [] t140206 = true := by
  dsimp only [t140206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174864_ok,t174865_ok,t174866_ok,t174867_ok]
  decide +kernel
def t140205 : CertTree := (.dual 8 [(1,p 0x2a520e3c731458a41842082102),(2,p 0x1084063182108),(2,p 0x318c)] [])
theorem t140205_ok : checkTreeNode 11 72 11 [3,1,10,0,6,0,5,0,7,2] [8] [] t140205 = true := by
  decide +kernel
def t140204 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t140204_ok : checkTreeNode 11 72 11 [3,1,0,0,6,0,5,0,7,2] [10,8] [] t140204 = true := by
  decide +kernel
def t140203 : CertTree := (.conflictDup 3 5 7 9)
theorem t140203_ok : checkTreeNode 11 72 11 [3,1,0,10,6,8,5,7,9,2] [] [] t140203 = true := by
  decide +kernel
def t140202 : CertTree := (.conflictDup 1 3 8 10)
theorem t140202_ok : checkTreeNode 11 72 11 [3,1,10,0,6,8,5,7,9,2] [] [] t140202 = true := by
  decide +kernel
def t140201 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t140201_ok : checkTreeNode 11 72 11 [3,1,0,0,6,8,5,7,9,2] [10] [] t140201 = true := by
  decide +kernel
def t140200 : CertTree := (.conflictDup 6 8 8 10)
theorem t140200_ok : checkTreeNode 11 72 11 [3,1,0,9,6,8,5,7,10,2] [] [] t140200 = true := by
  decide +kernel
def t140199 : CertTree := (.conflictDup 1 4 5 8)
theorem t140199_ok : checkTreeNode 11 72 11 [3,1,10,9,6,8,5,7,0,2] [] [] t140199 = true := by
  decide +kernel
def t140198 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140198_ok : checkTreeNode 11 72 11 [3,1,0,9,6,8,5,7,0,2] [10] [] t140198 = true := by
  decide +kernel
def t140197 : CertTree := (.conflictDup 4 6 7 9)
theorem t140197_ok : checkTreeNode 11 72 11 [3,1,0,8,6,10,5,7,9,2] [] [] t140197 = true := by
  decide +kernel
def t140196 : CertTree := (.conflictDup 1 3 8 10)
theorem t140196_ok : checkTreeNode 11 72 11 [3,1,10,8,6,0,5,7,9,2] [] [] t140196 = true := by
  decide +kernel
def t140195 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t140195_ok : checkTreeNode 11 72 11 [3,1,0,8,6,0,5,7,9,2] [10] [] t140195 = true := by
  decide +kernel
def t140194 : CertTree := (.branch false t174861 [(5,t174862),(8,t174863)])
theorem t140194_ok : checkTreeNode 11 72 11 [3,1,9,8,6,0,5,7,0,2] [] [] t140194 = true := by
  dsimp only [t140194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174861_ok,t174862_ok,t174863_ok]
  decide +kernel
def t140193 : CertTree := (.branch false t174858 [(2,t174859),(3,t174860)])
theorem t140193_ok : checkTreeNode 11 72 11 [3,1,0,0,6,7,5,9,8,2] [] [] t140193 = true := by
  dsimp only [t140193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174858_ok,t174859_ok,t174860_ok]
  decide +kernel
def t140192 : CertTree := (.branch false t174855 [(2,t174856),(7,t174857)])
theorem t140192_ok : checkTreeNode 11 72 11 [3,1,0,9,6,7,5,0,8,2] [] [] t140192 = true := by
  dsimp only [t140192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174855_ok,t174856_ok,t174857_ok]
  decide +kernel
def t140191 : CertTree := (.conflictDup 3 6 7 10)
theorem t140191_ok : checkTreeNode 11 72 11 [3,1,0,8,6,7,5,10,9,2] [] [] t140191 = true := by
  decide +kernel
def t140190 : CertTree := (.conflictDup 1 3 8 10)
theorem t140190_ok : checkTreeNode 11 72 11 [3,1,10,8,6,7,5,0,9,2] [] [] t140190 = true := by
  decide +kernel
def t140189 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t140189_ok : checkTreeNode 11 72 11 [3,1,0,8,6,7,5,0,9,2] [10] [] t140189 = true := by
  decide +kernel
def t140188 : CertTree := (.branch false t174852 [(2,t174853),(5,t174854)])
theorem t140188_ok : checkTreeNode 11 72 11 [3,1,0,7,6,0,5,9,8,2] [] [] t140188 = true := by
  dsimp only [t140188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174852_ok,t174853_ok,t174854_ok]
  decide +kernel
def t140187 : CertTree := (.branch false t174849 [(2,t174850),(7,t174851)])
theorem t140187_ok : checkTreeNode 11 72 11 [3,1,0,7,6,9,5,0,8,2] [] [] t140187 = true := by
  dsimp only [t140187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174849_ok,t174850_ok,t174851_ok]
  decide +kernel
def t140186 : CertTree := (.advance 0 3 t174848)
theorem t140186_ok : checkTreeNode 11 72 11 [3,1,7,0,6,0,5,9,10,2] [] [] t140186 = true := by
  dsimp only [t140186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174848_ok]
  decide +kernel
def t140185 : CertTree := (.advance 0 3 t174847)
theorem t140185_ok : checkTreeNode 11 72 11 [3,1,7,0,6,10,5,9,0,2] [] [] t140185 = true := by
  dsimp only [t140185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174847_ok]
  decide +kernel
def t140184 : CertTree := (.advance 0 3 t174846)
theorem t140184_ok : checkTreeNode 11 72 11 [3,1,7,10,6,0,5,9,0,2] [] [] t140184 = true := by
  dsimp only [t140184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174846_ok]
  decide +kernel
def t140183 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t140183_ok : checkTreeNode 11 72 11 [3,1,7,0,6,0,5,9,0,2] [10] [] t140183 = true := by
  decide +kernel
def t140182 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t140182_ok : checkTreeNode 11 72 11 [3,1,7,0,6,9,5,0,10,2] [] [] t140182 = true := by
  decide +kernel
def t140181 : CertTree := (.conflictDup 4 6 6 8)
theorem t140181_ok : checkTreeNode 11 72 11 [3,1,7,0,6,9,5,10,0,2] [] [] t140181 = true := by
  decide +kernel
def t140180 : CertTree := (.dual 2 [(1,p 0xaa2420e)] [])
theorem t140180_ok : checkTreeNode 11 72 11 [3,1,7,10,6,9,5,0,0,2] [] [] t140180 = true := by
  decide +kernel
def t140179 : CertTree := (.dual 10005 [(417,p 0x555290714830a41488e41872083902),(2291,p 0x1544841c2108),(625,p 0xa4a42108)] [])
theorem t140179_ok : checkTreeNode 11 72 11 [3,1,7,0,6,9,5,0,0,2] [10] [] t140179 = true := by
  decide +kernel
def t140178 : CertTree := (.advance 0 3 t174845)
theorem t140178_ok : checkTreeNode 11 72 11 [3,1,7,9,6,0,5,0,10,2] [] [] t140178 = true := by
  dsimp only [t140178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174845_ok]
  decide +kernel
def t140177 : CertTree := (.conflictDup 3 5 6 8)
theorem t140177_ok : checkTreeNode 11 72 11 [3,1,7,9,6,0,5,10,0,2] [] [] t140177 = true := by
  decide +kernel
def t140176 : CertTree := (.conflictDup 3 5 5 7)
theorem t140176_ok : checkTreeNode 11 72 11 [3,1,7,9,6,10,5,0,0,2] [] [] t140176 = true := by
  decide +kernel
def t140175 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t140175_ok : checkTreeNode 11 72 11 [3,1,7,9,6,0,5,0,0,2] [10] [] t140175 = true := by
  decide +kernel
def t140174 : CertTree := (.conflictDup 5 7 7 9)
theorem t140174_ok : checkTreeNode 11 72 11 [3,1,0,6,0,10,5,8,7,2] [] [] t140174 = true := by
  decide +kernel
def t140173 : CertTree := (.branch false t174842 [(2,t174843),(5,t174844)])
theorem t140173_ok : checkTreeNode 11 72 11 [3,1,0,6,10,0,5,8,7,2] [] [] t140173 = true := by
  dsimp only [t140173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174842_ok,t174843_ok,t174844_ok]
  decide +kernel
def t140172 : CertTree := (.conflictDup 1 4 7 10)
theorem t140172_ok : checkTreeNode 11 72 11 [3,1,10,6,0,0,5,8,7,2] [] [] t140172 = true := by
  decide +kernel
def t140171 : CertTree := (.dual 10002 [(1667,p 0x79a314824418820c2),(3333,p 0x1a294a)] [])
theorem t140171_ok : checkTreeNode 11 72 11 [3,1,0,6,0,0,5,8,7,2] [10] [] t140171 = true := by
  decide +kernel
def t140170 : CertTree := (.branch false t174839 [(2,t174840),(4,t174841)])
theorem t140170_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,5,10,7,2] [] [] t140170 = true := by
  dsimp only [t140170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174839_ok,t174840_ok,t174841_ok]
  decide +kernel
def t140169 : CertTree := (.branch false t174836 [(2,t174837),(7,t174838)])
theorem t140169_ok : checkTreeNode 11 72 11 [3,1,0,6,10,8,5,0,7,2] [] [] t140169 = true := by
  dsimp only [t140169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174836_ok,t174837_ok,t174838_ok]
  decide +kernel
def t140168 : CertTree := (.advance 1 3 t174835)
theorem t140168_ok : checkTreeNode 11 72 11 [3,1,10,6,0,8,5,0,7,2] [] [] t140168 = true := by
  dsimp only [t140168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174835_ok]
  decide +kernel
def t140167 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t140167_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,5,0,7,2] [10] [] t140167 = true := by
  decide +kernel
def t140166 : CertTree := (.branch false t174832 [(2,t174833),(5,t174834)])
theorem t140166_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,5,10,7,2] [] [] t140166 = true := by
  dsimp only [t140166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174832_ok,t174833_ok,t174834_ok]
  decide +kernel
def t140165 : CertTree := (.branch false t174829 [(2,t174830),(7,t174831)])
theorem t140165_ok : checkTreeNode 11 72 11 [3,1,0,6,8,10,5,0,7,2] [] [] t140165 = true := by
  dsimp only [t140165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174829_ok,t174830_ok,t174831_ok]
  decide +kernel
def t140164 : CertTree := (.conflictDup 0 3 3 5)
theorem t140164_ok : checkTreeNode 11 72 11 [3,1,10,6,8,0,5,0,7,2] [] [] t140164 = true := by
  decide +kernel
def t140163 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t140163_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,5,0,7,2] [10] [] t140163 = true := by
  decide +kernel
def t140162 : CertTree := (.branch false t174826 [(2,t174827),(4,t174828)])
theorem t140162_ok : checkTreeNode 11 72 11 [3,1,0,6,0,9,5,7,8,2] [] [] t140162 = true := by
  dsimp only [t140162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174826_ok,t174827_ok,t174828_ok]
  decide +kernel
def t140161 : CertTree := (.conflictDup 4 6 7 10)
theorem t140161_ok : checkTreeNode 11 72 11 [3,1,0,6,10,8,5,7,9,2] [] [] t140161 = true := by
  decide +kernel
def t140160 : CertTree := (.conflictDup 1 3 8 10)
theorem t140160_ok : checkTreeNode 11 72 11 [3,1,10,6,0,8,5,7,9,2] [] [] t140160 = true := by
  decide +kernel
def t140159 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t140159_ok : checkTreeNode 11 72 11 [3,1,0,6,0,8,5,7,9,2] [10] [] t140159 = true := by
  decide +kernel
def t140158 : CertTree := (.conflictDup 6 8 8 10)
theorem t140158_ok : checkTreeNode 11 72 11 [3,1,0,6,9,8,5,7,10,2] [] [] t140158 = true := by
  decide +kernel
def t140157 : CertTree := (.conflictDup 0 4 5 8)
theorem t140157_ok : checkTreeNode 11 72 11 [3,1,10,6,9,8,5,7,0,2] [] [] t140157 = true := by
  decide +kernel
def t140156 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140156_ok : checkTreeNode 11 72 11 [3,1,0,6,9,8,5,7,0,2] [10] [] t140156 = true := by
  decide +kernel
def t140155 : CertTree := (.conflictDup 4 6 7 10)
theorem t140155_ok : checkTreeNode 11 72 11 [3,1,0,6,8,10,5,7,9,2] [] [] t140155 = true := by
  decide +kernel
def t140154 : CertTree := (.conflictDup 1 3 8 10)
theorem t140154_ok : checkTreeNode 11 72 11 [3,1,10,6,8,0,5,7,9,2] [] [] t140154 = true := by
  decide +kernel
def t140153 : CertTree := (.dual 8 [(1,p 0x44731431882c518820c2),(1,p 0x318c)] [])
theorem t140153_ok : checkTreeNode 11 72 11 [3,1,0,6,8,0,5,7,9,2] [10] [] t140153 = true := by
  decide +kernel
def t140152 : CertTree := (.branch false t174823 [(2,t174824),(4,t174825)])
theorem t140152_ok : checkTreeNode 11 72 11 [3,1,0,6,0,7,5,9,8,2] [] [] t140152 = true := by
  dsimp only [t140152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174823_ok,t174824_ok,t174825_ok]
  decide +kernel
def t140151 : CertTree := (.branch false t174820 [(2,t174821),(7,t174822)])
theorem t140151_ok : checkTreeNode 11 72 11 [3,1,0,6,9,7,5,0,8,2] [] [] t140151 = true := by
  dsimp only [t140151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174820_ok,t174821_ok,t174822_ok]
  decide +kernel
def t140150 : CertTree := (.conflictDup 4 6 7 9)
theorem t140150_ok : checkTreeNode 11 72 11 [3,1,0,6,10,7,5,8,9,2] [] [] t140150 = true := by
  decide +kernel
def t140149 : CertTree := (.conflictDup 1 3 8 10)
theorem t140149_ok : checkTreeNode 11 72 11 [3,1,10,6,0,7,5,8,9,2] [] [] t140149 = true := by
  decide +kernel
def t140148 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t140148_ok : checkTreeNode 11 72 11 [3,1,0,6,0,7,5,8,9,2] [10] [] t140148 = true := by
  decide +kernel
def t140147 : CertTree := (.conflictDup 5 7 8 10)
theorem t140147_ok : checkTreeNode 11 72 11 [3,1,0,6,9,7,5,8,10,2] [] [] t140147 = true := by
  decide +kernel
def t140146 : CertTree := (.conflictDup 0 4 5 8)
theorem t140146_ok : checkTreeNode 11 72 11 [3,1,10,6,9,7,5,8,0,2] [] [] t140146 = true := by
  decide +kernel
def t140145 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t140145_ok : checkTreeNode 11 72 11 [3,1,0,6,9,7,5,8,0,2] [10] [] t140145 = true := by
  decide +kernel
def t140144 : CertTree := (.conflictDup 3 6 7 10)
theorem t140144_ok : checkTreeNode 11 72 11 [3,1,0,6,8,7,5,10,9,2] [] [] t140144 = true := by
  decide +kernel
def t140143 : CertTree := (.conflictDup 1 3 8 10)
theorem t140143_ok : checkTreeNode 11 72 11 [3,1,10,6,8,7,5,0,9,2] [] [] t140143 = true := by
  decide +kernel
def t140142 : CertTree := (.dual 8 [(1,p 0x54a41c420c2c518820c2),(1,p 0x4210)] [])
theorem t140142_ok : checkTreeNode 11 72 11 [3,1,0,6,8,7,5,0,9,2] [10] [] t140142 = true := by
  decide +kernel
def t140141 : CertTree := (.branch false t174817 [(2,t174818),(5,t174819)])
theorem t140141_ok : checkTreeNode 11 72 11 [3,1,0,6,7,0,5,9,8,2] [] [] t140141 = true := by
  dsimp only [t140141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174817_ok,t174818_ok,t174819_ok]
  decide +kernel
def t140140 : CertTree := (.branch false t174814 [(2,t174815),(7,t174816)])
theorem t140140_ok : checkTreeNode 11 72 11 [3,1,0,6,7,9,5,0,8,2] [] [] t140140 = true := by
  dsimp only [t140140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174814_ok,t174815_ok,t174816_ok]
  decide +kernel
def t101045 : CertTree := (.branch false t140217 [(2,t140218),(3,t140219),(5,t140220)])
theorem t101045_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,5,8,7,2] [] [] t101045 = true := by
  dsimp only [t101045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140217_ok,t140218_ok,t140219_ok,t140220_ok]
  decide +kernel
def t101044 : CertTree := (.branch false t140213 [(2,t140214),(3,t140215),(7,t140216)])
theorem t101044_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,5,0,7,2] [] [] t101044 = true := by
  dsimp only [t101044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140213_ok,t140214_ok,t140215_ok,t140216_ok]
  decide +kernel
def t101043 : CertTree := (.branch false t140209 [(2,t140210),(5,t140211),(7,t140212)])
theorem t101043_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,5,0,7,2] [] [] t101043 = true := by
  dsimp only [t101043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140209_ok,t140210_ok,t140211_ok,t140212_ok]
  decide +kernel
def t101042 : CertTree := (.branch false t140204 [(2,t140205),(3,t140206),(5,t140207),(7,t140208)])
theorem t101042_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,5,0,7,2] [8] [] t101042 = true := by
  dsimp only [t101042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140204_ok,t140205_ok,t140206_ok,t140207_ok,t140208_ok]
  decide +kernel
def t101041 : CertTree := (.conflictDup 4 6 7 9)
theorem t101041_ok : checkTreeNode 11 72 10 [3,1,0,0,6,9,5,7,8,2] [] [] t101041 = true := by
  decide +kernel
def t101040 : CertTree := (.conflictDup 3 5 7 9)
theorem t101040_ok : checkTreeNode 11 72 10 [3,1,0,9,6,0,5,7,8,2] [] [] t101040 = true := by
  decide +kernel
def t101039 : CertTree := (.conflictDup 1 3 8 10)
theorem t101039_ok : checkTreeNode 11 72 10 [3,1,9,0,6,0,5,7,8,2] [] [] t101039 = true := by
  decide +kernel
def t101038 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t101038_ok : checkTreeNode 11 72 10 [3,1,0,0,6,0,5,7,8,2] [9] [] t101038 = true := by
  decide +kernel
def t101037 : CertTree := (.branch false t140201 [(2,t140202),(3,t140203)])
theorem t101037_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,5,7,9,2] [] [] t101037 = true := by
  dsimp only [t101037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140201_ok,t140202_ok,t140203_ok]
  decide +kernel
def t101036 : CertTree := (.branch false t140198 [(2,t140199),(8,t140200)])
theorem t101036_ok : checkTreeNode 11 72 10 [3,1,0,9,6,8,5,7,0,2] [] [] t101036 = true := by
  dsimp only [t101036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140198_ok,t140199_ok,t140200_ok]
  decide +kernel
def t101035 : CertTree := (.conflictDup 0 3 5 7)
theorem t101035_ok : checkTreeNode 11 72 10 [3,1,9,0,6,8,5,7,0,2] [] [] t101035 = true := by
  decide +kernel
def t101034 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t101034_ok : checkTreeNode 11 72 10 [3,1,0,0,6,8,5,7,0,2] [9] [] t101034 = true := by
  decide +kernel
def t101033 : CertTree := (.branch false t140195 [(2,t140196),(5,t140197)])
theorem t101033_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,5,7,9,2] [] [] t101033 = true := by
  dsimp only [t101033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140195_ok,t140196_ok,t140197_ok]
  decide +kernel
def t101032 : CertTree := (.conflictDup 3 5 5 7)
theorem t101032_ok : checkTreeNode 11 72 10 [3,1,0,8,6,9,5,7,0,2] [] [] t101032 = true := by
  decide +kernel
def t101031 : CertTree := (.advance 1 3 t140194)
theorem t101031_ok : checkTreeNode 11 72 10 [3,1,9,8,6,0,5,7,0,2] [] [] t101031 = true := by
  dsimp only [t101031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140194_ok]
  decide +kernel
def t101030 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t101030_ok : checkTreeNode 11 72 10 [3,1,0,8,6,0,5,7,0,2] [9] [] t101030 = true := by
  decide +kernel
def t101029 : CertTree := (.advance 8 10 t140193)
theorem t101029_ok : checkTreeNode 11 72 10 [3,1,0,0,6,7,5,9,8,2] [] [] t101029 = true := by
  dsimp only [t101029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140193_ok]
  decide +kernel
def t101028 : CertTree := (.advance 8 10 t140192)
theorem t101028_ok : checkTreeNode 11 72 10 [3,1,0,9,6,7,5,0,8,2] [] [] t101028 = true := by
  dsimp only [t101028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140192_ok]
  decide +kernel
def t101027 : CertTree := (.conflictDup 1 3 8 10)
theorem t101027_ok : checkTreeNode 11 72 10 [3,1,9,0,6,7,5,0,8,2] [] [] t101027 = true := by
  decide +kernel
def t101026 : CertTree := (.dual 10001 [(667,p 0x15290710830d1c318818c2),(2666,p 0x890838b1c318818c2),(2667,p 0x2108)] [])
theorem t101026_ok : checkTreeNode 11 72 10 [3,1,0,0,6,7,5,0,8,2] [9] [] t101026 = true := by
  decide +kernel
def t101025 : CertTree := (.branch false t140189 [(2,t140190),(7,t140191)])
theorem t101025_ok : checkTreeNode 11 72 10 [3,1,0,8,6,7,5,0,9,2] [] [] t101025 = true := by
  dsimp only [t101025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140189_ok,t140190_ok,t140191_ok]
  decide +kernel
def t101024 : CertTree := (.conflictDup 3 5 6 8)
theorem t101024_ok : checkTreeNode 11 72 10 [3,1,0,8,6,7,5,9,0,2] [] [] t101024 = true := by
  decide +kernel
def t101023 : CertTree := (.conflictDup 1 4 4 7)
theorem t101023_ok : checkTreeNode 11 72 10 [3,1,9,8,6,7,5,0,0,2] [] [] t101023 = true := by
  decide +kernel
def t101022 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t101022_ok : checkTreeNode 11 72 10 [3,1,0,8,6,7,5,0,0,2] [9] [] t101022 = true := by
  decide +kernel
def t101021 : CertTree := (.advance 8 10 t140188)
theorem t101021_ok : checkTreeNode 11 72 10 [3,1,0,7,6,0,5,9,8,2] [] [] t101021 = true := by
  dsimp only [t101021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140188_ok]
  decide +kernel
def t101020 : CertTree := (.advance 8 10 t140187)
theorem t101020_ok : checkTreeNode 11 72 10 [3,1,0,7,6,9,5,0,8,2] [] [] t101020 = true := by
  dsimp only [t101020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140187_ok]
  decide +kernel
def t101019 : CertTree := (.conflictDup 1 3 8 10)
theorem t101019_ok : checkTreeNode 11 72 10 [3,1,9,7,6,0,5,0,8,2] [] [] t101019 = true := by
  decide +kernel
def t101018 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t101018_ok : checkTreeNode 11 72 10 [3,1,0,7,6,0,5,0,8,2] [9] [] t101018 = true := by
  decide +kernel
def t101017 : CertTree := (.conflictDup 0 3 8 10)
theorem t101017_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,5,0,9,2] [] [] t101017 = true := by
  decide +kernel
def t101016 : CertTree := (.branch false t140183 [(3,t140184),(5,t140185),(8,t140186)])
theorem t101016_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,5,9,0,2] [] [] t101016 = true := by
  dsimp only [t101016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140183_ok,t140184_ok,t140185_ok,t140186_ok]
  decide +kernel
def t101015 : CertTree := (.branch false t140179 [(3,t140180),(7,t140181),(8,t140182)])
theorem t101015_ok : checkTreeNode 11 72 10 [3,1,7,0,6,9,5,0,0,2] [] [] t101015 = true := by
  dsimp only [t101015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140179_ok,t140180_ok,t140181_ok,t140182_ok]
  decide +kernel
def t101014 : CertTree := (.branch false t140175 [(5,t140176),(7,t140177),(8,t140178)])
theorem t101014_ok : checkTreeNode 11 72 10 [3,1,7,9,6,0,5,0,0,2] [] [] t101014 = true := by
  dsimp only [t101014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140175_ok,t140176_ok,t140177_ok,t140178_ok]
  decide +kernel
def t101013 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t101013_ok : checkTreeNode 11 72 10 [3,1,7,0,6,0,5,0,0,2] [9] [] t101013 = true := by
  decide +kernel
def t101012 : CertTree := (.branch false t140171 [(2,t140172),(4,t140173),(5,t140174)])
theorem t101012_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,5,8,7,2] [] [] t101012 = true := by
  dsimp only [t101012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140171_ok,t140172_ok,t140173_ok,t140174_ok]
  decide +kernel
def t101011 : CertTree := (.branch false t140167 [(2,t140168),(4,t140169),(7,t140170)])
theorem t101011_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,5,0,7,2] [] [] t101011 = true := by
  dsimp only [t101011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140167_ok,t140168_ok,t140169_ok,t140170_ok]
  decide +kernel
def t101010 : CertTree := (.branch false t140163 [(2,t140164),(5,t140165),(7,t140166)])
theorem t101010_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,5,0,7,2] [] [] t101010 = true := by
  dsimp only [t101010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140163_ok,t140164_ok,t140165_ok,t140166_ok]
  decide +kernel
def t101009 : CertTree := (.advance 8 10 t140162)
theorem t101009_ok : checkTreeNode 11 72 10 [3,1,0,6,0,9,5,7,8,2] [] [] t101009 = true := by
  dsimp only [t101009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140162_ok]
  decide +kernel
def t101008 : CertTree := (.conflictDup 3 5 7 9)
theorem t101008_ok : checkTreeNode 11 72 10 [3,1,0,6,9,0,5,7,8,2] [] [] t101008 = true := by
  decide +kernel
def t101007 : CertTree := (.conflictDup 1 3 8 10)
theorem t101007_ok : checkTreeNode 11 72 10 [3,1,9,6,0,0,5,7,8,2] [] [] t101007 = true := by
  decide +kernel
def t101006 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t101006_ok : checkTreeNode 11 72 10 [3,1,0,6,0,0,5,7,8,2] [9] [] t101006 = true := by
  decide +kernel
def t101005 : CertTree := (.branch false t140159 [(2,t140160),(4,t140161)])
theorem t101005_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,5,7,9,2] [] [] t101005 = true := by
  dsimp only [t101005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140159_ok,t140160_ok,t140161_ok]
  decide +kernel
def t101004 : CertTree := (.branch false t140156 [(2,t140157),(8,t140158)])
theorem t101004_ok : checkTreeNode 11 72 10 [3,1,0,6,9,8,5,7,0,2] [] [] t101004 = true := by
  dsimp only [t101004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140156_ok,t140157_ok,t140158_ok]
  decide +kernel
def t101003 : CertTree := (.conflictDup 0 3 5 7)
theorem t101003_ok : checkTreeNode 11 72 10 [3,1,9,6,0,8,5,7,0,2] [] [] t101003 = true := by
  decide +kernel
def t101002 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t101002_ok : checkTreeNode 11 72 10 [3,1,0,6,0,8,5,7,0,2] [9] [] t101002 = true := by
  decide +kernel
def t101001 : CertTree := (.branch false t140153 [(2,t140154),(5,t140155)])
theorem t101001_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,5,7,9,2] [] [] t101001 = true := by
  dsimp only [t101001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140153_ok,t140154_ok,t140155_ok]
  decide +kernel
def t101000 : CertTree := (.conflictDup 3 5 5 7)
theorem t101000_ok : checkTreeNode 11 72 10 [3,1,0,6,8,9,5,7,0,2] [] [] t101000 = true := by
  decide +kernel
def t100999 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t100999_ok : checkTreeNode 11 72 10 [3,1,9,6,8,0,5,7,0,2] [] [] t100999 = true := by
  decide +kernel
def t100998 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t100998_ok : checkTreeNode 11 72 10 [3,1,0,6,8,0,5,7,0,2] [9] [] t100998 = true := by
  decide +kernel
def t100997 : CertTree := (.advance 8 10 t140152)
theorem t100997_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,5,9,8,2] [] [] t100997 = true := by
  dsimp only [t100997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140152_ok]
  decide +kernel
def t100996 : CertTree := (.advance 8 10 t140151)
theorem t100996_ok : checkTreeNode 11 72 10 [3,1,0,6,9,7,5,0,8,2] [] [] t100996 = true := by
  dsimp only [t100996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140151_ok]
  decide +kernel
def t100995 : CertTree := (.conflictDup 1 3 8 10)
theorem t100995_ok : checkTreeNode 11 72 10 [3,1,9,6,0,7,5,0,8,2] [] [] t100995 = true := by
  decide +kernel
def t100994 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t100994_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,5,0,8,2] [9] [] t100994 = true := by
  decide +kernel
def t100993 : CertTree := (.branch false t140148 [(2,t140149),(4,t140150)])
theorem t100993_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,5,8,9,2] [] [] t100993 = true := by
  dsimp only [t100993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140148_ok,t140149_ok,t140150_ok]
  decide +kernel
def t100992 : CertTree := (.branch false t140145 [(2,t140146),(8,t140147)])
theorem t100992_ok : checkTreeNode 11 72 10 [3,1,0,6,9,7,5,8,0,2] [] [] t100992 = true := by
  dsimp only [t100992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140145_ok,t140146_ok,t140147_ok]
  decide +kernel
def t100991 : CertTree := (.conflictDup 0 3 6 8)
theorem t100991_ok : checkTreeNode 11 72 10 [3,1,9,6,0,7,5,8,0,2] [] [] t100991 = true := by
  decide +kernel
def t100990 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t100990_ok : checkTreeNode 11 72 10 [3,1,0,6,0,7,5,8,0,2] [9] [] t100990 = true := by
  decide +kernel
def t100989 : CertTree := (.branch false t140142 [(2,t140143),(7,t140144)])
theorem t100989_ok : checkTreeNode 11 72 10 [3,1,0,6,8,7,5,0,9,2] [] [] t100989 = true := by
  dsimp only [t100989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140142_ok,t140143_ok,t140144_ok]
  decide +kernel
def t100988 : CertTree := (.conflictDup 3 5 6 8)
theorem t100988_ok : checkTreeNode 11 72 10 [3,1,0,6,8,7,5,9,0,2] [] [] t100988 = true := by
  decide +kernel
def t100987 : CertTree := (.conflictDup 2 4 4 6)
theorem t100987_ok : checkTreeNode 11 72 10 [3,1,9,6,8,7,5,0,0,2] [] [] t100987 = true := by
  decide +kernel
def t100986 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t100986_ok : checkTreeNode 11 72 10 [3,1,0,6,8,7,5,0,0,2] [9] [] t100986 = true := by
  decide +kernel
def t100985 : CertTree := (.advance 8 10 t140141)
theorem t100985_ok : checkTreeNode 11 72 10 [3,1,0,6,7,0,5,9,8,2] [] [] t100985 = true := by
  dsimp only [t100985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140141_ok]
  decide +kernel
def t100984 : CertTree := (.advance 8 10 t140140)
theorem t100984_ok : checkTreeNode 11 72 10 [3,1,0,6,7,9,5,0,8,2] [] [] t100984 = true := by
  dsimp only [t100984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140140_ok]
  decide +kernel
def t100983 : CertTree := (.conflictDup 1 3 8 10)
theorem t100983_ok : checkTreeNode 11 72 10 [3,1,9,6,7,0,5,0,8,2] [] [] t100983 = true := by
  decide +kernel
def t100982 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t100982_ok : checkTreeNode 11 72 10 [3,1,0,6,7,0,5,0,8,2] [9] [] t100982 = true := by
  decide +kernel
def t62369 : CertTree := (.advance 8 10 t101045)
theorem t62369_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,5,8,7,2] [] [] t62369 = true := by
  dsimp only [t62369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101045_ok]
  decide +kernel
def t62368 : CertTree := (.advance 8 10 t101044)
theorem t62368_ok : checkTreeNode 11 72 9 [3,1,0,0,6,8,5,0,7,2] [] [] t62368 = true := by
  dsimp only [t62368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101044_ok]
  decide +kernel
def t62367 : CertTree := (.advance 8 10 t101043)
theorem t62367_ok : checkTreeNode 11 72 9 [3,1,0,8,6,0,5,0,7,2] [] [] t62367 = true := by
  dsimp only [t62367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101043_ok]
  decide +kernel
def t62366 : CertTree := (.conflictDup 1 3 8 10)
theorem t62366_ok : checkTreeNode 11 72 9 [3,1,8,0,6,0,5,0,7,2] [] [] t62366 = true := by
  decide +kernel
def t62365 : CertTree := (.advance 8 10 t101042)
theorem t62365_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,5,0,7,2] [8] [] t62365 = true := by
  dsimp only [t62365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101042_ok]
  decide +kernel
def t62364 : CertTree := (.branch false t101038 [(2,t101039),(3,t101040),(5,t101041)])
theorem t62364_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,5,7,8,2] [] [] t62364 = true := by
  dsimp only [t62364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101038_ok,t101039_ok,t101040_ok,t101041_ok]
  decide +kernel
def t62363 : CertTree := (.branch false t101034 [(2,t101035),(3,t101036),(8,t101037)])
theorem t62363_ok : checkTreeNode 11 72 9 [3,1,0,0,6,8,5,7,0,2] [] [] t62363 = true := by
  dsimp only [t62363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101034_ok,t101035_ok,t101036_ok,t101037_ok]
  decide +kernel
def t62362 : CertTree := (.branch false t101030 [(2,t101031),(5,t101032),(8,t101033)])
theorem t62362_ok : checkTreeNode 11 72 9 [3,1,0,8,6,0,5,7,0,2] [] [] t62362 = true := by
  dsimp only [t62362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101030_ok,t101031_ok,t101032_ok,t101033_ok]
  decide +kernel
def t62361 : CertTree := (.conflictDup 0 3 6 8)
theorem t62361_ok : checkTreeNode 11 72 9 [3,1,8,0,6,0,5,7,0,2] [] [] t62361 = true := by
  decide +kernel
def t62360 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t62360_ok : checkTreeNode 11 72 9 [3,1,0,0,6,0,5,7,0,2] [8] [] t62360 = true := by
  decide +kernel
def t62359 : CertTree := (.branch false t101026 [(2,t101027),(3,t101028),(7,t101029)])
theorem t62359_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,5,0,8,2] [] [] t62359 = true := by
  dsimp only [t62359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101026_ok,t101027_ok,t101028_ok,t101029_ok]
  decide +kernel
def t62358 : CertTree := (.conflictDup 4 6 6 8)
theorem t62358_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,5,8,0,2] [] [] t62358 = true := by
  decide +kernel
def t62357 : CertTree := (.branch false t101022 [(2,t101023),(7,t101024),(8,t101025)])
theorem t62357_ok : checkTreeNode 11 72 9 [3,1,0,8,6,7,5,0,0,2] [] [] t62357 = true := by
  dsimp only [t62357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101022_ok,t101023_ok,t101024_ok,t101025_ok]
  decide +kernel
def t62356 : CertTree := (.conflictDup 0 3 5 7)
theorem t62356_ok : checkTreeNode 11 72 9 [3,1,8,0,6,7,5,0,0,2] [] [] t62356 = true := by
  decide +kernel
def t62355 : CertTree := (.dual 11 [(1,p 0xaaa520e290610828f2c518820c2),(1,p 0xa90840b1c318818c2)] [])
theorem t62355_ok : checkTreeNode 11 72 9 [3,1,0,0,6,7,5,0,0,2] [8] [] t62355 = true := by
  decide +kernel
def t62354 : CertTree := (.branch false t101018 [(2,t101019),(5,t101020),(7,t101021)])
theorem t62354_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,5,0,8,2] [] [] t62354 = true := by
  dsimp only [t62354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101018_ok,t101019_ok,t101020_ok,t101021_ok]
  decide +kernel
def t62353 : CertTree := (.conflictDup 3 5 6 8)
theorem t62353_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,5,8,0,2] [] [] t62353 = true := by
  decide +kernel
def t62352 : CertTree := (.conflictDup 3 5 5 7)
theorem t62352_ok : checkTreeNode 11 72 9 [3,1,0,7,6,8,5,0,0,2] [] [] t62352 = true := by
  decide +kernel
def t62351 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143188),(834,p 0xaaa420e3c73143188),(833,p 0x548420318c)] [])
theorem t62351_ok : checkTreeNode 11 72 9 [3,1,8,7,6,0,5,0,0,2] [] [] t62351 = true := by
  decide +kernel
def t62350 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t62350_ok : checkTreeNode 11 72 9 [3,1,0,7,6,0,5,0,0,2] [8] [] t62350 = true := by
  decide +kernel
def t62349 : CertTree := (.branch false t101013 [(3,t101014),(5,t101015),(7,t101016),(8,t101017)])
theorem t62349_ok : checkTreeNode 11 72 9 [3,1,7,0,6,0,5,0,0,2] [] [] t62349 = true := by
  dsimp only [t62349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101013_ok,t101014_ok,t101015_ok,t101016_ok,t101017_ok]
  decide +kernel
def t62348 : CertTree := (.advance 8 10 t101012)
theorem t62348_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,5,8,7,2] [] [] t62348 = true := by
  dsimp only [t62348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101012_ok]
  decide +kernel
def t62347 : CertTree := (.advance 8 10 t101011)
theorem t62347_ok : checkTreeNode 11 72 9 [3,1,0,6,0,8,5,0,7,2] [] [] t62347 = true := by
  dsimp only [t62347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101011_ok]
  decide +kernel
def t62346 : CertTree := (.advance 8 10 t101010)
theorem t62346_ok : checkTreeNode 11 72 9 [3,1,0,6,8,0,5,0,7,2] [] [] t62346 = true := by
  dsimp only [t62346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101010_ok]
  decide +kernel
def t62345 : CertTree := (.conflictDup 1 3 8 10)
theorem t62345_ok : checkTreeNode 11 72 9 [3,1,8,6,0,0,5,0,7,2] [] [] t62345 = true := by
  decide +kernel
def t62344 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t62344_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,5,0,7,2] [8] [] t62344 = true := by
  decide +kernel
def t62343 : CertTree := (.branch false t101006 [(2,t101007),(4,t101008),(5,t101009)])
theorem t62343_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,5,7,8,2] [] [] t62343 = true := by
  dsimp only [t62343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101006_ok,t101007_ok,t101008_ok,t101009_ok]
  decide +kernel
def t62342 : CertTree := (.branch false t101002 [(2,t101003),(4,t101004),(8,t101005)])
theorem t62342_ok : checkTreeNode 11 72 9 [3,1,0,6,0,8,5,7,0,2] [] [] t62342 = true := by
  dsimp only [t62342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101002_ok,t101003_ok,t101004_ok,t101005_ok]
  decide +kernel
def t62341 : CertTree := (.branch false t100998 [(2,t100999),(5,t101000),(8,t101001)])
theorem t62341_ok : checkTreeNode 11 72 9 [3,1,0,6,8,0,5,7,0,2] [] [] t62341 = true := by
  dsimp only [t62341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100998_ok,t100999_ok,t101000_ok,t101001_ok]
  decide +kernel
def t62340 : CertTree := (.conflictDup 0 3 6 8)
theorem t62340_ok : checkTreeNode 11 72 9 [3,1,8,6,0,0,5,7,0,2] [] [] t62340 = true := by
  decide +kernel
def t62339 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t62339_ok : checkTreeNode 11 72 9 [3,1,0,6,0,0,5,7,0,2] [8] [] t62339 = true := by
  decide +kernel
def t62338 : CertTree := (.branch false t100994 [(2,t100995),(4,t100996),(7,t100997)])
theorem t62338_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,5,0,8,2] [] [] t62338 = true := by
  dsimp only [t62338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100994_ok,t100995_ok,t100996_ok,t100997_ok]
  decide +kernel
def t62337 : CertTree := (.branch false t100990 [(2,t100991),(4,t100992),(8,t100993)])
theorem t62337_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,5,8,0,2] [] [] t62337 = true := by
  dsimp only [t62337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100990_ok,t100991_ok,t100992_ok,t100993_ok]
  decide +kernel
def t62336 : CertTree := (.branch false t100986 [(2,t100987),(7,t100988),(8,t100989)])
theorem t62336_ok : checkTreeNode 11 72 9 [3,1,0,6,8,7,5,0,0,2] [] [] t62336 = true := by
  dsimp only [t62336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100986_ok,t100987_ok,t100988_ok,t100989_ok]
  decide +kernel
def t62335 : CertTree := (.conflictDup 0 3 5 7)
theorem t62335_ok : checkTreeNode 11 72 9 [3,1,8,6,0,7,5,0,0,2] [] [] t62335 = true := by
  decide +kernel
def t62334 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t62334_ok : checkTreeNode 11 72 9 [3,1,0,6,0,7,5,0,0,2] [8] [] t62334 = true := by
  decide +kernel
def t62333 : CertTree := (.branch false t100982 [(2,t100983),(5,t100984),(7,t100985)])
theorem t62333_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,5,0,8,2] [] [] t62333 = true := by
  dsimp only [t62333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100982_ok,t100983_ok,t100984_ok,t100985_ok]
  decide +kernel
def t62332 : CertTree := (.conflictDup 3 5 6 8)
theorem t62332_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,5,8,0,2] [] [] t62332 = true := by
  decide +kernel
def t62331 : CertTree := (.conflictDup 3 5 5 7)
theorem t62331_ok : checkTreeNode 11 72 9 [3,1,0,6,7,8,5,0,0,2] [] [] t62331 = true := by
  decide +kernel
def t62330 : CertTree := (.dual 2 [(1,p 0x1544841c398c)] [])
theorem t62330_ok : checkTreeNode 11 72 9 [3,1,8,6,7,0,5,0,0,2] [] [] t62330 = true := by
  decide +kernel
def t62329 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t62329_ok : checkTreeNode 11 72 9 [3,1,0,6,7,0,5,0,0,2] [8] [] t62329 = true := by
  decide +kernel
def t31852 : CertTree := (.branch false t62365 [(2,t62366),(3,t62367),(5,t62368),(7,t62369)])
theorem t31852_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,5,0,7,2] [] [] t31852 = true := by
  dsimp only [t31852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62365_ok,t62366_ok,t62367_ok,t62368_ok,t62369_ok]
  decide +kernel
def t31851 : CertTree := (.branch false t62360 [(2,t62361),(3,t62362),(5,t62363),(8,t62364)])
theorem t31851_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,5,7,0,2] [] [] t31851 = true := by
  dsimp only [t31851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62360_ok,t62361_ok,t62362_ok,t62363_ok,t62364_ok]
  decide +kernel
def t31850 : CertTree := (.branch false t62355 [(2,t62356),(3,t62357),(7,t62358),(8,t62359)])
theorem t31850_ok : checkTreeNode 11 72 8 [3,1,0,0,6,7,5,0,0,2] [] [] t31850 = true := by
  dsimp only [t31850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62355_ok,t62356_ok,t62357_ok,t62358_ok,t62359_ok]
  decide +kernel
def t31849 : CertTree := (.branch false t62350 [(2,t62351),(5,t62352),(7,t62353),(8,t62354)])
theorem t31849_ok : checkTreeNode 11 72 8 [3,1,0,7,6,0,5,0,0,2] [] [] t31849 = true := by
  dsimp only [t31849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62350_ok,t62351_ok,t62352_ok,t62353_ok,t62354_ok]
  decide +kernel
def t31848 : CertTree := (.advance 1 3 t62349)
theorem t31848_ok : checkTreeNode 11 72 8 [3,1,7,0,6,0,5,0,0,2] [] [] t31848 = true := by
  dsimp only [t31848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62349_ok]
  decide +kernel
def t31847 : CertTree := (.dual 80 [(1,p 0x1554a41ca90628f2c518828c2),(8,p 0x1554a41c88e628d2c418820c2),(3,p 0x1554841c78e628b1c318818c2),(2,p 0x54842078c628b1c318818c2),(4,p 0x1494863182108)] [])
theorem t31847_ok : checkTreeNode 11 72 8 [3,1,0,0,6,0,5,0,0,2] [7] [] t31847 = true := by
  decide +kernel
def t31846 : CertTree := (.branch false t62344 [(2,t62345),(4,t62346),(5,t62347),(7,t62348)])
theorem t31846_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,5,0,7,2] [] [] t31846 = true := by
  dsimp only [t31846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62344_ok,t62345_ok,t62346_ok,t62347_ok,t62348_ok]
  decide +kernel
def t31845 : CertTree := (.branch false t62339 [(2,t62340),(4,t62341),(5,t62342),(8,t62343)])
theorem t31845_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,5,7,0,2] [] [] t31845 = true := by
  dsimp only [t31845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62339_ok,t62340_ok,t62341_ok,t62342_ok,t62343_ok]
  decide +kernel
def t31844 : CertTree := (.branch false t62334 [(2,t62335),(4,t62336),(7,t62337),(8,t62338)])
theorem t31844_ok : checkTreeNode 11 72 8 [3,1,0,6,0,7,5,0,0,2] [] [] t31844 = true := by
  dsimp only [t31844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62334_ok,t62335_ok,t62336_ok,t62337_ok,t62338_ok]
  decide +kernel
def t31843 : CertTree := (.branch false t62329 [(2,t62330),(5,t62331),(7,t62332),(8,t62333)])
theorem t31843_ok : checkTreeNode 11 72 8 [3,1,0,6,7,0,5,0,0,2] [] [] t31843 = true := by
  dsimp only [t31843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62329_ok,t62330_ok,t62331_ok,t62332_ok,t62333_ok]
  decide +kernel
def t31842 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t31842_ok : checkTreeNode 11 72 8 [3,1,7,6,0,0,5,0,0,2] [] [] t31842 = true := by
  decide +kernel
def t31841 : CertTree := (.dual 9999 [(667,p 0x1554a41c99e39482c518820c2),(666,p 0x1554a41c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t31841_ok : checkTreeNode 11 72 8 [3,1,0,6,0,0,5,0,0,2] [7] [] t31841 = true := by
  decide +kernel
def t13340 : CertTree := (.branch false t31847 [(2,t31848),(3,t31849),(5,t31850),(7,t31851),(8,t31852)])
theorem t13340_ok : checkTreeNode 11 72 7 [3,1,0,0,6,0,5,0,0,2] [] [] t13340 = true := by
  dsimp only [t13340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31847_ok,t31848_ok,t31849_ok,t31850_ok,t31851_ok,t31852_ok]
  decide +kernel
def t13339 : CertTree := (.branch false t31841 [(2,t31842),(4,t31843),(5,t31844),(7,t31845),(8,t31846)])
theorem t13339_ok : checkTreeNode 11 72 7 [3,1,0,6,0,0,5,0,0,2] [] [] t13339 = true := by
  dsimp only [t13339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31841_ok,t31842_ok,t31843_ok,t31844_ok,t31845_ok,t31846_ok]
  decide +kernel
end Pure11L72
