import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229892 : CertTree := (.conflictDup 2 4 5 7)
theorem t229892_ok : checkTreeNode 11 72 18 [1,5,17,7,2,14,10,3,8,4] [] [] t229892 = true := by
  decide +kernel
def t229891 : CertTree := (.dual 1 [] [])
theorem t229891_ok : checkTreeNode 11 72 18 [1,5,0,7,2,14,10,3,8,4] [17] [] t229891 = true := by
  decide +kernel
def t228625 : CertTree := (.branch false t229891 [(2,t229892)])
theorem t228625_ok : checkTreeNode 11 72 17 [1,5,0,7,2,14,10,3,8,4] [] [] t228625 = true := by
  dsimp only [t228625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229891_ok,t229892_ok]
  decide +kernel
def t226110 : CertTree := (.conflictDup 2 5 6 9)
theorem t226110_ok : checkTreeNode 11 72 16 [1,11,8,14,2,5,15,3,6,4] [] [] t226110 = true := by
  decide +kernel
def t226109 : CertTree := (.dual 7 [(1,p 0x4c839841ca)] [])
theorem t226109_ok : checkTreeNode 11 72 16 [1,11,8,14,2,5,0,3,6,4] [15] [] t226109 = true := by
  decide +kernel
def t226108 : CertTree := (.advance 4 6 t228625)
theorem t226108_ok : checkTreeNode 11 72 16 [1,5,0,7,2,14,10,3,8,4] [] [] t226108 = true := by
  dsimp only [t226108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228625_ok]
  decide +kernel
def t220933 : CertTree := (.conflictDup 1 3 5 7)
theorem t220933_ok : checkTreeNode 11 72 15 [1,11,8,0,2,5,14,3,6,4] [] [] t220933 = true := by
  decide +kernel
def t220932 : CertTree := (.branch false t226109 [(6,t226110)])
theorem t220932_ok : checkTreeNode 11 72 15 [1,11,8,14,2,5,0,3,6,4] [] [] t220932 = true := by
  dsimp only [t220932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226109_ok,t226110_ok]
  decide +kernel
def t220931 : CertTree := (.dual 10 [(1,p 0x2a51cc20e51a2906),(5,p 0x2108)] [])
theorem t220931_ok : checkTreeNode 11 72 15 [1,11,8,0,2,5,0,3,6,4] [14] [] t220931 = true := by
  decide +kernel
def t220930 : CertTree := (.advance 7 10 t226108)
theorem t220930_ok : checkTreeNode 11 72 15 [1,5,0,7,2,14,10,3,8,4] [] [] t220930 = true := by
  dsimp only [t220930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226108_ok]
  decide +kernel
def t220929 : CertTree := (.conflictDup 2 4 6 9)
theorem t220929_ok : checkTreeNode 11 72 15 [1,5,14,7,2,0,10,3,8,4] [] [] t220929 = true := by
  decide +kernel
def t220928 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t220928_ok : checkTreeNode 11 72 15 [1,5,0,7,2,0,10,3,8,4] [14] [] t220928 = true := by
  decide +kernel
def t209045 : CertTree := (.branch false t220931 [(3,t220932),(6,t220933)])
theorem t209045_ok : checkTreeNode 11 72 14 [1,11,8,0,2,5,0,3,6,4] [] [] t209045 = true := by
  dsimp only [t209045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220931_ok,t220932_ok,t220933_ok]
  decide +kernel
def t209044 : CertTree := (.conflictDup 0 3 7 10)
theorem t209044_ok : checkTreeNode 11 72 14 [1,5,13,8,2,7,11,3,12,4] [] [] t209044 = true := by
  decide +kernel
def t209043 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t209043_ok : checkTreeNode 11 72 14 [1,5,0,8,2,7,11,3,12,4] [13] [] t209043 = true := by
  decide +kernel
def t209042 : CertTree := (.branch false t220928 [(2,t220929),(5,t220930)])
theorem t209042_ok : checkTreeNode 11 72 14 [1,5,0,7,2,0,10,3,8,4] [] [] t209042 = true := by
  dsimp only [t209042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220928_ok,t220929_ok,t220930_ok]
  decide +kernel
def t209041 : CertTree := (.conflictDup 4 7 7 10)
theorem t209041_ok : checkTreeNode 11 72 14 [1,5,0,7,2,10,8,3,13,4] [] [] t209041 = true := by
  decide +kernel
def t209040 : CertTree := (.conflictDup 1 3 5 7)
theorem t209040_ok : checkTreeNode 11 72 14 [1,5,13,7,2,10,8,3,0,4] [] [] t209040 = true := by
  decide +kernel
def t209039 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t209039_ok : checkTreeNode 11 72 14 [1,5,0,7,2,10,8,3,0,4] [13] [] t209039 = true := by
  decide +kernel
def t186395 : CertTree := (.conflictDup 4 6 8 10)
theorem t186395_ok : checkTreeNode 11 72 13 [1,6,0,9,2,12,5,3,10,4] [] [] t186395 = true := by
  decide +kernel
def t186394 : CertTree := (.conflictDup 1 3 6 9)
theorem t186394_ok : checkTreeNode 11 72 13 [1,6,12,9,2,0,5,3,10,4] [] [] t186394 = true := by
  decide +kernel
def t186393 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186393_ok : checkTreeNode 11 72 13 [1,6,0,9,2,0,5,3,10,4] [12] [] t186393 = true := by
  decide +kernel
def t186392 : CertTree := (.advance 7 10 t209045)
theorem t186392_ok : checkTreeNode 11 72 13 [1,11,8,0,2,5,0,3,6,4] [] [] t186392 = true := by
  dsimp only [t186392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209045_ok]
  decide +kernel
def t186391 : CertTree := (.conflictDup 5 7 8 10)
theorem t186391_ok : checkTreeNode 11 72 13 [1,5,8,0,2,9,7,3,12,4] [] [] t186391 = true := by
  decide +kernel
def t186390 : CertTree := (.conflictDup 0 3 3 5)
theorem t186390_ok : checkTreeNode 11 72 13 [1,5,8,12,2,9,7,3,0,4] [] [] t186390 = true := by
  decide +kernel
def t186389 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t186389_ok : checkTreeNode 11 72 13 [1,5,8,0,2,9,7,3,0,4] [12] [] t186389 = true := by
  decide +kernel
def t186388 : CertTree := (.conflictDup 6 8 8 10)
theorem t186388_ok : checkTreeNode 11 72 13 [1,5,0,8,2,7,12,3,11,4] [] [] t186388 = true := by
  decide +kernel
def t186387 : CertTree := (.conflictDup 0 3 7 10)
theorem t186387_ok : checkTreeNode 11 72 13 [1,5,12,8,2,7,0,3,11,4] [] [] t186387 = true := by
  decide +kernel
def t186386 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t186386_ok : checkTreeNode 11 72 13 [1,5,0,8,2,7,0,3,11,4] [12] [] t186386 = true := by
  decide +kernel
def t186385 : CertTree := (.branch false t209043 [(2,t209044)])
theorem t186385_ok : checkTreeNode 11 72 13 [1,5,0,8,2,7,11,3,12,4] [] [] t186385 = true := by
  dsimp only [t186385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209043_ok,t209044_ok]
  decide +kernel
def t186384 : CertTree := (.conflictDup 0 3 5 7)
theorem t186384_ok : checkTreeNode 11 72 13 [1,5,12,8,2,7,11,3,0,4] [] [] t186384 = true := by
  decide +kernel
def t186383 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186383_ok : checkTreeNode 11 72 13 [1,5,0,8,2,7,11,3,0,4] [12] [] t186383 = true := by
  decide +kernel
def t186382 : CertTree := (.advance 6 8 t209042)
theorem t186382_ok : checkTreeNode 11 72 13 [1,5,0,7,2,0,10,3,8,4] [] [] t186382 = true := by
  dsimp only [t186382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209042_ok]
  decide +kernel
def t186381 : CertTree := (.conflictDup 4 6 8 10)
theorem t186381_ok : checkTreeNode 11 72 13 [1,5,0,7,2,12,8,3,10,4] [] [] t186381 = true := by
  decide +kernel
def t186380 : CertTree := (.conflictDup 1 3 7 10)
theorem t186380_ok : checkTreeNode 11 72 13 [1,5,12,7,2,0,8,3,10,4] [] [] t186380 = true := by
  decide +kernel
def t186379 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t186379_ok : checkTreeNode 11 72 13 [1,5,0,7,2,0,8,3,10,4] [12] [] t186379 = true := by
  decide +kernel
def t186378 : CertTree := (.branch false t209039 [(2,t209040),(8,t209041)])
theorem t186378_ok : checkTreeNode 11 72 13 [1,5,0,7,2,10,8,3,0,4] [] [] t186378 = true := by
  dsimp only [t186378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209039_ok,t209040_ok,t209041_ok]
  decide +kernel
def t186377 : CertTree := (.conflictDup 6 8 8 10)
theorem t186377_ok : checkTreeNode 11 72 13 [1,5,0,7,2,8,12,3,11,4] [] [] t186377 = true := by
  decide +kernel
def t186376 : CertTree := (.conflictDup 0 3 7 10)
theorem t186376_ok : checkTreeNode 11 72 13 [1,5,12,7,2,8,0,3,11,4] [] [] t186376 = true := by
  decide +kernel
def t186375 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t186375_ok : checkTreeNode 11 72 13 [1,5,0,7,2,8,0,3,11,4] [12] [] t186375 = true := by
  decide +kernel
def t186374 : CertTree := (.conflictDup 5 7 7 10)
theorem t186374_ok : checkTreeNode 11 72 13 [1,5,0,7,2,8,11,3,12,4] [] [] t186374 = true := by
  decide +kernel
def t186373 : CertTree := (.conflictDup 2 4 5 7)
theorem t186373_ok : checkTreeNode 11 72 13 [1,5,12,7,2,8,11,3,0,4] [] [] t186373 = true := by
  decide +kernel
def t186372 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186372_ok : checkTreeNode 11 72 13 [1,5,0,7,2,8,11,3,0,4] [12] [] t186372 = true := by
  decide +kernel
def t155123 : CertTree := (.branch false t186393 [(2,t186394),(5,t186395)])
theorem t155123_ok : checkTreeNode 11 72 12 [1,6,0,9,2,0,5,3,10,4] [] [] t155123 = true := by
  dsimp only [t155123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186393_ok,t186394_ok,t186395_ok]
  decide +kernel
def t155122 : CertTree := (.conflictDup 4 6 7 9)
theorem t155122_ok : checkTreeNode 11 72 12 [1,6,9,0,2,11,5,3,10,4] [] [] t155122 = true := by
  decide +kernel
def t155121 : CertTree := (.conflictDup 3 5 7 9)
theorem t155121_ok : checkTreeNode 11 72 12 [1,6,9,11,2,0,5,3,10,4] [] [] t155121 = true := by
  decide +kernel
def t155120 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t155120_ok : checkTreeNode 11 72 12 [1,6,9,0,2,0,5,3,10,4] [11] [] t155120 = true := by
  decide +kernel
def t155119 : CertTree := (.conflictDup 1 3 8 10)
theorem t155119_ok : checkTreeNode 11 72 12 [1,6,9,10,2,0,5,3,11,4] [] [] t155119 = true := by
  decide +kernel
def t155118 : CertTree := (.conflictDup 2 4 5 8)
theorem t155118_ok : checkTreeNode 11 72 12 [1,6,9,10,2,11,5,3,0,4] [] [] t155118 = true := by
  decide +kernel
def t155117 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t155117_ok : checkTreeNode 11 72 12 [1,6,9,10,2,0,5,3,0,4] [11] [] t155117 = true := by
  decide +kernel
def t155116 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t155116_ok : checkTreeNode 11 72 12 [1,0,8,0,2,5,11,3,6,4] [] [] t155116 = true := by
  decide +kernel
def t155115 : CertTree := (.conflictDup 3 5 7 10)
theorem t155115_ok : checkTreeNode 11 72 12 [1,0,8,11,2,5,0,3,6,4] [] [] t155115 = true := by
  decide +kernel
def t155114 : CertTree := (.advance 0 2 t186392)
theorem t155114_ok : checkTreeNode 11 72 12 [1,11,8,0,2,5,0,3,6,4] [] [] t155114 = true := by
  dsimp only [t155114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186392_ok]
  decide +kernel
def t155113 : CertTree := (.dual 16 [(1,p 0x1524e612728d1883162882),(2,p 0x49ce14840e1082),(1,p 0x14840a1082)] [])
theorem t155113_ok : checkTreeNode 11 72 12 [1,0,8,0,2,5,0,3,6,4] [11] [] t155113 = true := by
  decide +kernel
def t155112 : CertTree := (.branch false t186389 [(3,t186390),(8,t186391)])
theorem t155112_ok : checkTreeNode 11 72 12 [1,5,8,0,2,9,7,3,0,4] [] [] t155112 = true := by
  dsimp only [t155112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186389_ok,t186390_ok,t186391_ok]
  decide +kernel
def t155111 : CertTree := (.branch false t186386 [(2,t186387),(6,t186388)])
theorem t155111_ok : checkTreeNode 11 72 12 [1,5,0,8,2,7,0,3,11,4] [] [] t155111 = true := by
  dsimp only [t155111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186386_ok,t186387_ok,t186388_ok]
  decide +kernel
def t155110 : CertTree := (.branch false t186383 [(2,t186384),(8,t186385)])
theorem t155110_ok : checkTreeNode 11 72 12 [1,5,0,8,2,7,11,3,0,4] [] [] t155110 = true := by
  dsimp only [t155110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186383_ok,t186384_ok,t186385_ok]
  decide +kernel
def t155109 : CertTree := (.conflictDup 0 3 3 6)
theorem t155109_ok : checkTreeNode 11 72 12 [1,5,11,8,2,7,0,3,0,4] [] [] t155109 = true := by
  decide +kernel
def t155108 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t155108_ok : checkTreeNode 11 72 12 [1,5,0,8,2,7,0,3,0,4] [11] [] t155108 = true := by
  decide +kernel
def t155107 : CertTree := (.advance 8 10 t186382)
theorem t155107_ok : checkTreeNode 11 72 12 [1,5,0,7,2,0,10,3,8,4] [] [] t155107 = true := by
  dsimp only [t155107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186382_ok]
  decide +kernel
def t155106 : CertTree := (.branch false t186379 [(2,t186380),(5,t186381)])
theorem t155106_ok : checkTreeNode 11 72 12 [1,5,0,7,2,0,8,3,10,4] [] [] t155106 = true := by
  dsimp only [t155106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186379_ok,t186380_ok,t186381_ok]
  decide +kernel
def t155105 : CertTree := (.advance 4 6 t186378)
theorem t155105_ok : checkTreeNode 11 72 12 [1,5,0,7,2,10,8,3,0,4] [] [] t155105 = true := by
  dsimp only [t155105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186378_ok]
  decide +kernel
def t155104 : CertTree := (.branch false t186375 [(2,t186376),(6,t186377)])
theorem t155104_ok : checkTreeNode 11 72 12 [1,5,0,7,2,8,0,3,11,4] [] [] t155104 = true := by
  dsimp only [t155104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186375_ok,t186376_ok,t186377_ok]
  decide +kernel
def t155103 : CertTree := (.branch false t186372 [(2,t186373),(8,t186374)])
theorem t155103_ok : checkTreeNode 11 72 12 [1,5,0,7,2,8,11,3,0,4] [] [] t155103 = true := by
  dsimp only [t155103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186372_ok,t186373_ok,t186374_ok]
  decide +kernel
def t155102 : CertTree := (.conflictDup 0 3 3 6)
theorem t155102_ok : checkTreeNode 11 72 12 [1,5,11,7,2,8,0,3,0,4] [] [] t155102 = true := by
  decide +kernel
def t155101 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t155101_ok : checkTreeNode 11 72 12 [1,5,0,7,2,8,0,3,0,4] [11] [] t155101 = true := by
  decide +kernel
def t117595 : CertTree := (.conflictDup 4 6 7 9)
theorem t117595_ok : checkTreeNode 11 72 11 [1,6,0,0,2,10,5,3,9,4] [] [] t117595 = true := by
  decide +kernel
def t117594 : CertTree := (.conflictDup 3 5 7 9)
theorem t117594_ok : checkTreeNode 11 72 11 [1,6,0,10,2,0,5,3,9,4] [] [] t117594 = true := by
  decide +kernel
def t117593 : CertTree := (.conflictDup 1 3 7 10)
theorem t117593_ok : checkTreeNode 11 72 11 [1,6,10,0,2,0,5,3,9,4] [] [] t117593 = true := by
  decide +kernel
def t117592 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117592_ok : checkTreeNode 11 72 11 [1,6,0,0,2,0,5,3,9,4] [10] [] t117592 = true := by
  decide +kernel
def t117591 : CertTree := (.advance 3 5 t155123)
theorem t117591_ok : checkTreeNode 11 72 11 [1,6,0,9,2,0,5,3,10,4] [] [] t117591 = true := by
  dsimp only [t117591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155123_ok]
  decide +kernel
def t117590 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t117590_ok : checkTreeNode 11 72 11 [1,6,0,9,2,10,5,3,0,4] [] [] t117590 = true := by
  decide +kernel
def t117589 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t117589_ok : checkTreeNode 11 72 11 [1,6,10,9,2,0,5,3,0,4] [] [] t117589 = true := by
  decide +kernel
def t117588 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t117588_ok : checkTreeNode 11 72 11 [1,6,0,9,2,0,5,3,0,4] [10] [] t117588 = true := by
  decide +kernel
def t117587 : CertTree := (.branch false t155120 [(3,t155121),(5,t155122)])
theorem t117587_ok : checkTreeNode 11 72 11 [1,6,9,0,2,0,5,3,10,4] [] [] t117587 = true := by
  dsimp only [t117587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155120_ok,t155121_ok,t155122_ok]
  decide +kernel
def t117586 : CertTree := (.conflictDup 1 3 5 7)
theorem t117586_ok : checkTreeNode 11 72 11 [1,6,9,0,2,10,5,3,0,4] [] [] t117586 = true := by
  decide +kernel
def t117585 : CertTree := (.branch false t155117 [(5,t155118),(8,t155119)])
theorem t117585_ok : checkTreeNode 11 72 11 [1,6,9,10,2,0,5,3,0,4] [] [] t117585 = true := by
  dsimp only [t117585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155117_ok,t155118_ok,t155119_ok]
  decide +kernel
def t117584 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t117584_ok : checkTreeNode 11 72 11 [1,6,9,0,2,0,5,3,0,4] [10] [] t117584 = true := by
  decide +kernel
def t117583 : CertTree := (.branch false t155113 [(1,t155114),(3,t155115),(6,t155116)])
theorem t117583_ok : checkTreeNode 11 72 11 [1,0,8,0,2,5,0,3,6,4] [] [] t117583 = true := by
  dsimp only [t117583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155113_ok,t155114_ok,t155115_ok,t155116_ok]
  decide +kernel
def t117582 : CertTree := (.conflictDup 1 3 8 10)
theorem t117582_ok : checkTreeNode 11 72 11 [1,8,6,0,2,5,0,3,10,4] [] [] t117582 = true := by
  decide +kernel
def t117581 : CertTree := (.conflictDup 0 3 5 7)
theorem t117581_ok : checkTreeNode 11 72 11 [1,8,6,0,2,5,10,3,0,4] [] [] t117581 = true := by
  decide +kernel
def t117580 : CertTree := (.dual 8 [(1,p 0x54a4a0990730839439c8)] [])
theorem t117580_ok : checkTreeNode 11 72 11 [1,8,6,10,2,5,0,3,0,4] [] [] t117580 = true := by
  decide +kernel
def t117579 : CertTree := (.dual 14 [(1,p 0x54a4a0a94730a39488c41862083102)] [])
theorem t117579_ok : checkTreeNode 11 72 11 [1,8,6,0,2,5,0,3,0,4] [10] [] t117579 = true := by
  decide +kernel
def t117578 : CertTree := (.conflictDup 4 6 8 10)
theorem t117578_ok : checkTreeNode 11 72 11 [1,0,0,5,2,10,6,3,8,4] [] [] t117578 = true := by
  decide +kernel
def t117577 : CertTree := (.conflictDup 2 4 7 10)
theorem t117577_ok : checkTreeNode 11 72 11 [1,0,10,5,2,0,6,3,8,4] [] [] t117577 = true := by
  decide +kernel
def t117576 : CertTree := (.conflictDup 0 2 7 9)
theorem t117576_ok : checkTreeNode 11 72 11 [1,10,0,5,2,0,6,3,8,4] [] [] t117576 = true := by
  decide +kernel
def t117575 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t117575_ok : checkTreeNode 11 72 11 [1,0,0,5,2,0,6,3,8,4] [10] [] t117575 = true := by
  decide +kernel
def t117574 : CertTree := (.conflictDup 0 3 7 9)
theorem t117574_ok : checkTreeNode 11 72 11 [1,7,5,0,2,0,6,3,10,4] [] [] t117574 = true := by
  decide +kernel
def t117573 : CertTree := (.conflictDup 1 3 4 6)
theorem t117573_ok : checkTreeNode 11 72 11 [1,7,5,0,2,10,6,3,0,4] [] [] t117573 = true := by
  decide +kernel
def t117572 : CertTree := (.conflictDup 1 3 3 5)
theorem t117572_ok : checkTreeNode 11 72 11 [1,7,5,10,2,0,6,3,0,4] [] [] t117572 = true := by
  decide +kernel
def t117571 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t117571_ok : checkTreeNode 11 72 11 [1,7,5,0,2,0,6,3,0,4] [10] [] t117571 = true := by
  decide +kernel
def t117570 : CertTree := (.advance 4 6 t155112)
theorem t117570_ok : checkTreeNode 11 72 11 [1,5,8,0,2,9,7,3,0,4] [] [] t117570 = true := by
  dsimp only [t117570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155112_ok]
  decide +kernel
def t117569 : CertTree := (.dual 10000 [(5000,p 0x58e18c4)] [])
theorem t117569_ok : checkTreeNode 11 72 11 [1,5,0,0,2,7,10,3,8,4] [] [] t117569 = true := by
  decide +kernel
def t117568 : CertTree := (.conflictDup 3 5 8 10)
theorem t117568_ok : checkTreeNode 11 72 11 [1,5,0,10,2,7,0,3,8,4] [] [] t117568 = true := by
  decide +kernel
def t117567 : CertTree := (.conflictDup 1 3 7 10)
theorem t117567_ok : checkTreeNode 11 72 11 [1,5,10,0,2,7,0,3,8,4] [] [] t117567 = true := by
  decide +kernel
def t117566 : CertTree := (.dual 2 [(1,p 0x1ce71618c6),(1,p 0x739c18c6)] [])
theorem t117566_ok : checkTreeNode 11 72 11 [1,5,0,0,2,7,0,3,8,4] [10] [] t117566 = true := by
  decide +kernel
def t117565 : CertTree := (.conflictDup 4 7 7 10)
theorem t117565_ok : checkTreeNode 11 72 11 [1,5,0,0,2,7,8,3,10,4] [] [] t117565 = true := by
  decide +kernel
def t117564 : CertTree := (.dual 10005 [(556,p 0x15292814938a498524a34618830c2),(1111,p 0x2a52501c318818c2)] [])
theorem t117564_ok : checkTreeNode 11 72 11 [1,5,0,10,2,7,8,3,0,4] [] [] t117564 = true := by
  decide +kernel
def t117563 : CertTree := (.conflictDup 1 3 5 7)
theorem t117563_ok : checkTreeNode 11 72 11 [1,5,10,0,2,7,8,3,0,4] [] [] t117563 = true := by
  decide +kernel
def t117562 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t117562_ok : checkTreeNode 11 72 11 [1,5,0,0,2,7,8,3,0,4] [10] [] t117562 = true := by
  decide +kernel
def t117561 : CertTree := (.branch false t155108 [(2,t155109),(6,t155110),(8,t155111)])
theorem t117561_ok : checkTreeNode 11 72 11 [1,5,0,8,2,7,0,3,0,4] [] [] t117561 = true := by
  dsimp only [t117561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155108_ok,t155109_ok,t155110_ok,t155111_ok]
  decide +kernel
def t117560 : CertTree := (.conflictDup 0 3 8 10)
theorem t117560_ok : checkTreeNode 11 72 11 [1,5,8,0,2,7,0,3,10,4] [] [] t117560 = true := by
  decide +kernel
def t117559 : CertTree := (.conflictDup 1 3 6 8)
theorem t117559_ok : checkTreeNode 11 72 11 [1,5,8,0,2,7,10,3,0,4] [] [] t117559 = true := by
  decide +kernel
def t117558 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t117558_ok : checkTreeNode 11 72 11 [1,5,8,10,2,7,0,3,0,4] [] [] t117558 = true := by
  decide +kernel
def t117557 : CertTree := (.dual 14 [(1,p 0x54a4a0a94730a39488c41862083102)] [])
theorem t117557_ok : checkTreeNode 11 72 11 [1,5,8,0,2,7,0,3,0,4] [10] [] t117557 = true := by
  decide +kernel
def t117556 : CertTree := (.advance 7 9 t155107)
theorem t117556_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,10,3,8,4] [] [] t117556 = true := by
  dsimp only [t117556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155107_ok]
  decide +kernel
def t117555 : CertTree := (.conflictDup 4 6 8 10)
theorem t117555_ok : checkTreeNode 11 72 11 [1,5,0,7,2,10,0,3,8,4] [] [] t117555 = true := by
  decide +kernel
def t117554 : CertTree := (.conflictDup 1 3 7 10)
theorem t117554_ok : checkTreeNode 11 72 11 [1,5,10,7,2,0,0,3,8,4] [] [] t117554 = true := by
  decide +kernel
def t117553 : CertTree := (.dual 4 [(1,p 0x1134631420c6),(1,p 0x3c631820c6),(1,p 0x1e318c)] [])
theorem t117553_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,0,3,8,4] [10] [] t117553 = true := by
  decide +kernel
def t117552 : CertTree := (.advance 6 8 t155106)
theorem t117552_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,8,3,10,4] [] [] t117552 = true := by
  dsimp only [t117552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155106_ok]
  decide +kernel
def t117551 : CertTree := (.advance 6 8 t155105)
theorem t117551_ok : checkTreeNode 11 72 11 [1,5,0,7,2,10,8,3,0,4] [] [] t117551 = true := by
  dsimp only [t117551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155105_ok]
  decide +kernel
def t117550 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t117550_ok : checkTreeNode 11 72 11 [1,5,10,7,2,0,8,3,0,4] [] [] t117550 = true := by
  decide +kernel
def t117549 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t117549_ok : checkTreeNode 11 72 11 [1,5,0,7,2,0,8,3,0,4] [10] [] t117549 = true := by
  decide +kernel
def t117548 : CertTree := (.branch false t155101 [(2,t155102),(6,t155103),(8,t155104)])
theorem t117548_ok : checkTreeNode 11 72 11 [1,5,0,7,2,8,0,3,0,4] [] [] t117548 = true := by
  dsimp only [t117548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155101_ok,t155102_ok,t155103_ok,t155104_ok]
  decide +kernel
def t79137 : CertTree := (.branch false t117592 [(2,t117593),(3,t117594),(5,t117595)])
theorem t79137_ok : checkTreeNode 11 72 10 [1,6,0,0,2,0,5,3,9,4] [] [] t79137 = true := by
  dsimp only [t79137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117592_ok,t117593_ok,t117594_ok,t117595_ok]
  decide +kernel
def t79136 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614929134518828c2),(715,p 0xa94940b1c318818c2)] [])
theorem t79136_ok : checkTreeNode 11 72 10 [1,6,0,0,2,9,5,3,0,4] [] [] t79136 = true := by
  decide +kernel
def t79135 : CertTree := (.branch false t117588 [(2,t117589),(5,t117590),(8,t117591)])
theorem t79135_ok : checkTreeNode 11 72 10 [1,6,0,9,2,0,5,3,0,4] [] [] t79135 = true := by
  dsimp only [t79135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117588_ok,t117589_ok,t117590_ok,t117591_ok]
  decide +kernel
def t79134 : CertTree := (.branch false t117584 [(3,t117585),(5,t117586),(8,t117587)])
theorem t79134_ok : checkTreeNode 11 72 10 [1,6,9,0,2,0,5,3,0,4] [] [] t79134 = true := by
  dsimp only [t79134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117584_ok,t117585_ok,t117586_ok,t117587_ok]
  decide +kernel
def t79133 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t79133_ok : checkTreeNode 11 72 10 [1,6,0,0,2,0,5,3,0,4] [9] [] t79133 = true := by
  decide +kernel
def t79132 : CertTree := (.advance 8 10 t117583)
theorem t79132_ok : checkTreeNode 11 72 10 [1,0,8,0,2,5,0,3,6,4] [] [] t79132 = true := by
  dsimp only [t79132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117583_ok]
  decide +kernel
def t79131 : CertTree := (.conflictDup 6 8 8 10)
theorem t79131_ok : checkTreeNode 11 72 10 [1,0,6,0,2,5,9,3,8,4] [] [] t79131 = true := by
  decide +kernel
def t79130 : CertTree := (.conflictDup 2 4 7 10)
theorem t79130_ok : checkTreeNode 11 72 10 [1,0,6,9,2,5,0,3,8,4] [] [] t79130 = true := by
  decide +kernel
def t79129 : CertTree := (.conflictDup 1 3 7 10)
theorem t79129_ok : checkTreeNode 11 72 10 [1,9,6,0,2,5,0,3,8,4] [] [] t79129 = true := by
  decide +kernel
def t79128 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t79128_ok : checkTreeNode 11 72 10 [1,0,6,0,2,5,0,3,8,4] [9] [] t79128 = true := by
  decide +kernel
def t79127 : CertTree := (.branch false t117579 [(3,t117580),(6,t117581),(8,t117582)])
theorem t79127_ok : checkTreeNode 11 72 10 [1,8,6,0,2,5,0,3,0,4] [] [] t79127 = true := by
  dsimp only [t79127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117579_ok,t117580_ok,t117581_ok,t117582_ok]
  decide +kernel
def t79126 : CertTree := (.branch false t117575 [(1,t117576),(2,t117577),(5,t117578)])
theorem t79126_ok : checkTreeNode 11 72 10 [1,0,0,5,2,0,6,3,8,4] [] [] t79126 = true := by
  dsimp only [t79126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117575_ok,t117576_ok,t117577_ok,t117578_ok]
  decide +kernel
def t79125 : CertTree := (.branch false t117571 [(3,t117572),(5,t117573),(8,t117574)])
theorem t79125_ok : checkTreeNode 11 72 10 [1,7,5,0,2,0,6,3,0,4] [] [] t79125 = true := by
  dsimp only [t79125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117571_ok,t117572_ok,t117573_ok,t117574_ok]
  decide +kernel
def t79124 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t79124_ok : checkTreeNode 11 72 10 [1,0,5,0,2,6,9,3,7,4] [] [] t79124 = true := by
  decide +kernel
def t79123 : CertTree := (.conflictDup 3 5 8 10)
theorem t79123_ok : checkTreeNode 11 72 10 [1,0,5,9,2,6,0,3,7,4] [] [] t79123 = true := by
  decide +kernel
def t79122 : CertTree := (.conflictDup 1 3 7 10)
theorem t79122_ok : checkTreeNode 11 72 10 [1,9,5,0,2,6,0,3,7,4] [] [] t79122 = true := by
  decide +kernel
def t79121 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t79121_ok : checkTreeNode 11 72 10 [1,0,5,0,2,6,0,3,7,4] [9] [] t79121 = true := by
  decide +kernel
def t79120 : CertTree := (.conflictDup 0 3 7 9)
theorem t79120_ok : checkTreeNode 11 72 10 [1,6,5,0,2,8,0,3,9,4] [] [] t79120 = true := by
  decide +kernel
def t79119 : CertTree := (.conflictDup 0 3 6 8)
theorem t79119_ok : checkTreeNode 11 72 10 [1,6,5,0,2,8,9,3,0,4] [] [] t79119 = true := by
  decide +kernel
def t79118 : CertTree := (.conflictDup 1 3 3 5)
theorem t79118_ok : checkTreeNode 11 72 10 [1,6,5,9,2,8,0,3,0,4] [] [] t79118 = true := by
  decide +kernel
def t79117 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t79117_ok : checkTreeNode 11 72 10 [1,6,5,0,2,8,0,3,0,4] [9] [] t79117 = true := by
  decide +kernel
def t79116 : CertTree := (.conflictDup 4 6 7 9)
theorem t79116_ok : checkTreeNode 11 72 10 [1,5,0,0,2,9,7,3,8,4] [] [] t79116 = true := by
  decide +kernel
def t79115 : CertTree := (.conflictDup 3 5 7 9)
theorem t79115_ok : checkTreeNode 11 72 10 [1,5,0,9,2,0,7,3,8,4] [] [] t79115 = true := by
  decide +kernel
def t79114 : CertTree := (.conflictDup 0 3 7 10)
theorem t79114_ok : checkTreeNode 11 72 10 [1,5,9,0,2,0,7,3,8,4] [] [] t79114 = true := by
  decide +kernel
def t79113 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t79113_ok : checkTreeNode 11 72 10 [1,5,0,0,2,0,7,3,8,4] [9] [] t79113 = true := by
  decide +kernel
def t79112 : CertTree := (.conflictDup 1 3 8 10)
theorem t79112_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,7,3,9,4] [] [] t79112 = true := by
  decide +kernel
def t79111 : CertTree := (.advance 6 8 t117570)
theorem t79111_ok : checkTreeNode 11 72 10 [1,5,8,0,2,9,7,3,0,4] [] [] t79111 = true := by
  dsimp only [t79111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117570_ok]
  decide +kernel
def t79110 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t79110_ok : checkTreeNode 11 72 10 [1,5,8,9,2,0,7,3,0,4] [] [] t79110 = true := by
  decide +kernel
def t79109 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t79109_ok : checkTreeNode 11 72 10 [1,5,8,0,2,0,7,3,0,4] [9] [] t79109 = true := by
  decide +kernel
def t79108 : CertTree := (.branch false t117566 [(2,t117567),(3,t117568),(6,t117569)])
theorem t79108_ok : checkTreeNode 11 72 10 [1,5,0,0,2,7,0,3,8,4] [] [] t79108 = true := by
  dsimp only [t79108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117566_ok,t117567_ok,t117568_ok,t117569_ok]
  decide +kernel
def t79107 : CertTree := (.branch false t117562 [(2,t117563),(3,t117564),(8,t117565)])
theorem t79107_ok : checkTreeNode 11 72 10 [1,5,0,0,2,7,8,3,0,4] [] [] t79107 = true := by
  dsimp only [t79107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117562_ok,t117563_ok,t117564_ok,t117565_ok]
  decide +kernel
def t79106 : CertTree := (.advance 3 5 t117561)
theorem t79106_ok : checkTreeNode 11 72 10 [1,5,0,8,2,7,0,3,0,4] [] [] t79106 = true := by
  dsimp only [t79106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117561_ok]
  decide +kernel
def t79105 : CertTree := (.branch false t117557 [(3,t117558),(6,t117559),(8,t117560)])
theorem t79105_ok : checkTreeNode 11 72 10 [1,5,8,0,2,7,0,3,0,4] [] [] t79105 = true := by
  dsimp only [t79105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117557_ok,t117558_ok,t117559_ok,t117560_ok]
  decide +kernel
def t79104 : CertTree := (.branch false t117553 [(2,t117554),(5,t117555),(6,t117556)])
theorem t79104_ok : checkTreeNode 11 72 10 [1,5,0,7,2,0,0,3,8,4] [] [] t79104 = true := by
  dsimp only [t79104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117553_ok,t117554_ok,t117555_ok,t117556_ok]
  decide +kernel
def t79103 : CertTree := (.branch false t117549 [(2,t117550),(5,t117551),(8,t117552)])
theorem t79103_ok : checkTreeNode 11 72 10 [1,5,0,7,2,0,8,3,0,4] [] [] t79103 = true := by
  dsimp only [t79103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117549_ok,t117550_ok,t117551_ok,t117552_ok]
  decide +kernel
def t79102 : CertTree := (.advance 4 6 t117548)
theorem t79102_ok : checkTreeNode 11 72 10 [1,5,0,7,2,8,0,3,0,4] [] [] t79102 = true := by
  dsimp only [t79102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117548_ok]
  decide +kernel
def t79101 : CertTree := (.conflictDup 0 3 8 10)
theorem t79101_ok : checkTreeNode 11 72 10 [1,5,7,0,2,0,8,3,9,4] [] [] t79101 = true := by
  decide +kernel
def t79100 : CertTree := (.conflictDup 4 6 6 8)
theorem t79100_ok : checkTreeNode 11 72 10 [1,5,7,0,2,9,8,3,0,4] [] [] t79100 = true := by
  decide +kernel
def t79099 : CertTree := (.conflictDup 3 5 6 8)
theorem t79099_ok : checkTreeNode 11 72 10 [1,5,7,9,2,0,8,3,0,4] [] [] t79099 = true := by
  decide +kernel
def t79098 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t79098_ok : checkTreeNode 11 72 10 [1,5,7,0,2,0,8,3,0,4] [9] [] t79098 = true := by
  decide +kernel
def t79097 : CertTree := (.conflictDup 0 3 8 10)
theorem t79097_ok : checkTreeNode 11 72 10 [1,5,7,0,2,8,0,3,9,4] [] [] t79097 = true := by
  decide +kernel
def t79096 : CertTree := (.conflictDup 1 3 6 8)
theorem t79096_ok : checkTreeNode 11 72 10 [1,5,7,0,2,8,9,3,0,4] [] [] t79096 = true := by
  decide +kernel
def t79095 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t79095_ok : checkTreeNode 11 72 10 [1,5,7,9,2,8,0,3,0,4] [] [] t79095 = true := by
  decide +kernel
def t79094 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t79094_ok : checkTreeNode 11 72 10 [1,5,7,0,2,8,0,3,0,4] [9] [] t79094 = true := by
  decide +kernel
def t45726 : CertTree := (.branch false t79133 [(2,t79134),(3,t79135),(5,t79136),(8,t79137)])
theorem t45726_ok : checkTreeNode 11 72 9 [1,6,0,0,2,0,5,3,0,4] [] [] t45726 = true := by
  dsimp only [t45726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79133_ok,t79134_ok,t79135_ok,t79136_ok,t79137_ok]
  decide +kernel
def t45725 : CertTree := (.conflictDup 5 7 7 10)
theorem t45725_ok : checkTreeNode 11 72 9 [1,0,0,0,2,5,8,3,6,4] [] [] t45725 = true := by
  decide +kernel
def t45724 : CertTree := (.conflictDup 3 5 8 10)
theorem t45724_ok : checkTreeNode 11 72 9 [1,0,0,8,2,5,0,3,6,4] [] [] t45724 = true := by
  decide +kernel
def t45723 : CertTree := (.advance 7 9 t79132)
theorem t45723_ok : checkTreeNode 11 72 9 [1,0,8,0,2,5,0,3,6,4] [] [] t45723 = true := by
  dsimp only [t45723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79132_ok]
  decide +kernel
def t45722 : CertTree := (.conflictDup 0 2 7 9)
theorem t45722_ok : checkTreeNode 11 72 9 [1,8,0,0,2,5,0,3,6,4] [] [] t45722 = true := by
  decide +kernel
def t45721 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t45721_ok : checkTreeNode 11 72 9 [1,0,0,0,2,5,0,3,6,4] [8] [] t45721 = true := by
  decide +kernel
def t45720 : CertTree := (.branch false t79128 [(1,t79129),(3,t79130),(6,t79131)])
theorem t45720_ok : checkTreeNode 11 72 9 [1,0,6,0,2,5,0,3,8,4] [] [] t45720 = true := by
  dsimp only [t45720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79128_ok,t79129_ok,t79130_ok,t79131_ok]
  decide +kernel
def t45719 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t45719_ok : checkTreeNode 11 72 9 [1,0,6,0,2,5,8,3,0,4] [] [] t45719 = true := by
  decide +kernel
def t45718 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc1ce50e1882),(833,p 0xa94940f1ce60e1882)] [])
theorem t45718_ok : checkTreeNode 11 72 9 [1,0,6,8,2,5,0,3,0,4] [] [] t45718 = true := by
  decide +kernel
def t45717 : CertTree := (.advance 0 2 t79127)
theorem t45717_ok : checkTreeNode 11 72 9 [1,8,6,0,2,5,0,3,0,4] [] [] t45717 = true := by
  dsimp only [t45717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79127_ok]
  decide +kernel
def t45716 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t45716_ok : checkTreeNode 11 72 9 [1,0,6,0,2,5,0,3,0,4] [8] [] t45716 = true := by
  decide +kernel
def t45715 : CertTree := (.dual 4 [(1,p 0x34631458a1082),(1,p 0x34631438a1082)] [])
theorem t45715_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,8,3,6,4] [] [] t45715 = true := by
  decide +kernel
def t45714 : CertTree := (.conflictDup 4 6 8 10)
theorem t45714_ok : checkTreeNode 11 72 9 [1,0,0,5,2,8,0,3,6,4] [] [] t45714 = true := by
  decide +kernel
def t45713 : CertTree := (.conflictDup 2 4 7 10)
theorem t45713_ok : checkTreeNode 11 72 9 [1,0,8,5,2,0,0,3,6,4] [] [] t45713 = true := by
  decide +kernel
def t45712 : CertTree := (.conflictDup 0 2 7 9)
theorem t45712_ok : checkTreeNode 11 72 9 [1,8,0,5,2,0,0,3,6,4] [] [] t45712 = true := by
  decide +kernel
def t45711 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t45711_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,0,3,6,4] [8] [] t45711 = true := by
  decide +kernel
def t45710 : CertTree := (.advance 6 8 t79126)
theorem t45710_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,6,3,8,4] [] [] t45710 = true := by
  dsimp only [t45710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79126_ok]
  decide +kernel
def t45709 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t45709_ok : checkTreeNode 11 72 9 [1,0,0,5,2,8,6,3,0,4] [] [] t45709 = true := by
  decide +kernel
def t45708 : CertTree := (.dual 40 [(2,p 0x54a4a0524e4c8314418818c3162882),(3,p 0x2a5250292722398a18c4162882),(8,p 0x4a52)] [])
theorem t45708_ok : checkTreeNode 11 72 9 [1,0,8,5,2,0,6,3,0,4] [] [] t45708 = true := by
  decide +kernel
def t45707 : CertTree := (.conflictDup 0 2 6 8)
theorem t45707_ok : checkTreeNode 11 72 9 [1,8,0,5,2,0,6,3,0,4] [] [] t45707 = true := by
  decide +kernel
def t45706 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t45706_ok : checkTreeNode 11 72 9 [1,0,0,5,2,0,6,3,0,4] [8] [] t45706 = true := by
  decide +kernel
def t45705 : CertTree := (.advance 6 8 t79125)
theorem t45705_ok : checkTreeNode 11 72 9 [1,7,5,0,2,0,6,3,0,4] [] [] t45705 = true := by
  dsimp only [t45705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79125_ok]
  decide +kernel
def t45704 : CertTree := (.branch false t79121 [(1,t79122),(3,t79123),(6,t79124)])
theorem t45704_ok : checkTreeNode 11 72 9 [1,0,5,0,2,6,0,3,7,4] [] [] t45704 = true := by
  dsimp only [t45704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79121_ok,t79122_ok,t79123_ok,t79124_ok]
  decide +kernel
def t45703 : CertTree := (.conflictDup 0 3 8 10)
theorem t45703_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,0,3,8,4] [] [] t45703 = true := by
  decide +kernel
def t45702 : CertTree := (.conflictDup 1 3 6 8)
theorem t45702_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,8,3,0,4] [] [] t45702 = true := by
  decide +kernel
def t45701 : CertTree := (.branch false t79117 [(3,t79118),(6,t79119),(8,t79120)])
theorem t45701_ok : checkTreeNode 11 72 9 [1,6,5,0,2,8,0,3,0,4] [] [] t45701 = true := by
  dsimp only [t45701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79117_ok,t79118_ok,t79119_ok,t79120_ok]
  decide +kernel
def t45700 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t45700_ok : checkTreeNode 11 72 9 [1,6,5,8,2,0,0,3,0,4] [] [] t45700 = true := by
  decide +kernel
def t45699 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t45699_ok : checkTreeNode 11 72 9 [1,6,5,0,2,0,0,3,0,4] [8] [] t45699 = true := by
  decide +kernel
def t45698 : CertTree := (.conflictDup 6 8 8 10)
theorem t45698_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,8,3,7,4] [] [] t45698 = true := by
  decide +kernel
def t45697 : CertTree := (.conflictDup 4 6 7 9)
theorem t45697_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,0,3,7,4] [] [] t45697 = true := by
  decide +kernel
def t45696 : CertTree := (.conflictDup 3 5 7 9)
theorem t45696_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,0,3,7,4] [] [] t45696 = true := by
  decide +kernel
def t45695 : CertTree := (.conflictDup 0 3 7 10)
theorem t45695_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,0,3,7,4] [] [] t45695 = true := by
  decide +kernel
def t45694 : CertTree := (.dual 16 [(1,p 0x2a992628d34518828c2),(2,p 0x1334631458e18c4),(1,p 0xd18c51618c6),(1,p 0x18c6)] [])
theorem t45694_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,0,3,7,4] [8] [] t45694 = true := by
  decide +kernel
def t45693 : CertTree := (.branch false t79113 [(2,t79114),(3,t79115),(5,t79116)])
theorem t45693_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,7,3,8,4] [] [] t45693 = true := by
  dsimp only [t45693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79113_ok,t79114_ok,t79115_ok,t79116_ok]
  decide +kernel
def t45692 : CertTree := (.conflictDup 4 6 6 8)
theorem t45692_ok : checkTreeNode 11 72 9 [1,5,0,0,2,8,7,3,0,4] [] [] t45692 = true := by
  decide +kernel
def t45691 : CertTree := (.conflictDup 3 5 6 8)
theorem t45691_ok : checkTreeNode 11 72 9 [1,5,0,8,2,0,7,3,0,4] [] [] t45691 = true := by
  decide +kernel
def t45690 : CertTree := (.branch false t79109 [(3,t79110),(5,t79111),(8,t79112)])
theorem t45690_ok : checkTreeNode 11 72 9 [1,5,8,0,2,0,7,3,0,4] [] [] t45690 = true := by
  dsimp only [t45690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79109_ok,t79110_ok,t79111_ok,t79112_ok]
  decide +kernel
def t45689 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t45689_ok : checkTreeNode 11 72 9 [1,5,0,0,2,0,7,3,0,4] [8] [] t45689 = true := by
  decide +kernel
def t45688 : CertTree := (.advance 4 6 t79108)
theorem t45688_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,0,3,8,4] [] [] t45688 = true := by
  dsimp only [t45688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79108_ok]
  decide +kernel
def t45687 : CertTree := (.advance 4 6 t79107)
theorem t45687_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,8,3,0,4] [] [] t45687 = true := by
  dsimp only [t45687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79107_ok]
  decide +kernel
def t45686 : CertTree := (.advance 4 6 t79106)
theorem t45686_ok : checkTreeNode 11 72 9 [1,5,0,8,2,7,0,3,0,4] [] [] t45686 = true := by
  dsimp only [t45686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79106_ok]
  decide +kernel
def t45685 : CertTree := (.advance 4 6 t79105)
theorem t45685_ok : checkTreeNode 11 72 9 [1,5,8,0,2,7,0,3,0,4] [] [] t45685 = true := by
  dsimp only [t45685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79105_ok]
  decide +kernel
def t45684 : CertTree := (.dual 8 [(1,p 0xa94941120e60e728d24418818c2),(1,p 0x54a4a088e730d1c318818c2)] [])
theorem t45684_ok : checkTreeNode 11 72 9 [1,5,0,0,2,7,0,3,0,4] [8] [] t45684 = true := by
  decide +kernel
def t45683 : CertTree := (.advance 3 5 t79104)
theorem t45683_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,0,3,8,4] [] [] t45683 = true := by
  dsimp only [t45683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79104_ok]
  decide +kernel
def t45682 : CertTree := (.advance 3 5 t79103)
theorem t45682_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,8,3,0,4] [] [] t45682 = true := by
  dsimp only [t45682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79103_ok]
  decide +kernel
def t45681 : CertTree := (.advance 3 5 t79102)
theorem t45681_ok : checkTreeNode 11 72 9 [1,5,0,7,2,8,0,3,0,4] [] [] t45681 = true := by
  dsimp only [t45681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79102_ok]
  decide +kernel
def t45680 : CertTree := (.dual 4 [(1,p 0xa9494113c63143188)] [])
theorem t45680_ok : checkTreeNode 11 72 9 [1,5,8,7,2,0,0,3,0,4] [] [] t45680 = true := by
  decide +kernel
def t45679 : CertTree := (.dual 9 [(1,p 0xa94941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t45679_ok : checkTreeNode 11 72 9 [1,5,0,7,2,0,0,3,0,4] [8] [] t45679 = true := by
  decide +kernel
def t45678 : CertTree := (.conflictDup 1 3 8 10)
theorem t45678_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,0,3,8,4] [] [] t45678 = true := by
  decide +kernel
def t45677 : CertTree := (.branch false t79098 [(3,t79099),(5,t79100),(8,t79101)])
theorem t45677_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,8,3,0,4] [] [] t45677 = true := by
  dsimp only [t45677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79098_ok,t79099_ok,t79100_ok,t79101_ok]
  decide +kernel
def t45676 : CertTree := (.branch false t79094 [(3,t79095),(6,t79096),(8,t79097)])
theorem t45676_ok : checkTreeNode 11 72 9 [1,5,7,0,2,8,0,3,0,4] [] [] t45676 = true := by
  dsimp only [t45676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79094_ok,t79095_ok,t79096_ok,t79097_ok]
  decide +kernel
def t45675 : CertTree := (.dual 4 [(1,p 0xa9494113c63143188)] [])
theorem t45675_ok : checkTreeNode 11 72 9 [1,5,7,8,2,0,0,3,0,4] [] [] t45675 = true := by
  decide +kernel
def t45674 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t45674_ok : checkTreeNode 11 72 9 [1,5,7,0,2,0,0,3,0,4] [8] [] t45674 = true := by
  decide +kernel
def t22627 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22627_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,7,3,5,4] [] [] t22627 = true := by
  decide +kernel
def t22626 : CertTree := (.conflictDup 4 6 8 10)
theorem t22626_ok : checkTreeNode 11 72 8 [1,0,6,0,2,7,0,3,5,4] [] [] t22626 = true := by
  decide +kernel
def t22625 : CertTree := (.conflictDup 3 5 8 10)
theorem t22625_ok : checkTreeNode 11 72 8 [1,0,6,7,2,0,0,3,5,4] [] [] t22625 = true := by
  decide +kernel
def t22624 : CertTree := (.conflictDup 0 2 7 9)
theorem t22624_ok : checkTreeNode 11 72 8 [1,7,6,0,2,0,0,3,5,4] [] [] t22624 = true := by
  decide +kernel
def t22623 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22623_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,0,3,5,4] [7] [] t22623 = true := by
  decide +kernel
def t22622 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22622_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,5,3,7,4] [] [] t22622 = true := by
  decide +kernel
def t22621 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t22621_ok : checkTreeNode 11 72 8 [1,0,6,0,2,7,5,3,0,4] [] [] t22621 = true := by
  decide +kernel
def t22620 : CertTree := (.dual 8 [(1,p 0x2a5250292722418a1cc4162882),(2,p 0x4a52)] [])
theorem t22620_ok : checkTreeNode 11 72 8 [1,0,6,7,2,0,5,3,0,4] [] [] t22620 = true := by
  decide +kernel
def t22619 : CertTree := (.conflictDup 0 2 6 8)
theorem t22619_ok : checkTreeNode 11 72 8 [1,7,6,0,2,0,5,3,0,4] [] [] t22619 = true := by
  decide +kernel
def t22618 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22618_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,5,3,0,4] [7] [] t22618 = true := by
  decide +kernel
def t22617 : CertTree := (.advance 6 8 t45726)
theorem t22617_ok : checkTreeNode 11 72 8 [1,6,0,0,2,0,5,3,0,4] [] [] t22617 = true := by
  dsimp only [t22617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45726_ok]
  decide +kernel
def t22616 : CertTree := (.branch false t45721 [(1,t45722),(2,t45723),(3,t45724),(6,t45725)])
theorem t22616_ok : checkTreeNode 11 72 8 [1,0,0,0,2,5,0,3,6,4] [] [] t22616 = true := by
  dsimp only [t22616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45721_ok,t45722_ok,t45723_ok,t45724_ok,t45725_ok]
  decide +kernel
def t22615 : CertTree := (.branch false t45716 [(1,t45717),(3,t45718),(6,t45719),(8,t45720)])
theorem t22615_ok : checkTreeNode 11 72 8 [1,0,6,0,2,5,0,3,0,4] [] [] t22615 = true := by
  dsimp only [t22615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45716_ok,t45717_ok,t45718_ok,t45719_ok,t45720_ok]
  decide +kernel
def t22614 : CertTree := (.branch false t45711 [(1,t45712),(2,t45713),(5,t45714),(6,t45715)])
theorem t22614_ok : checkTreeNode 11 72 8 [1,0,0,5,2,0,0,3,6,4] [] [] t22614 = true := by
  dsimp only [t22614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45711_ok,t45712_ok,t45713_ok,t45714_ok,t45715_ok]
  decide +kernel
def t22613 : CertTree := (.branch false t45706 [(1,t45707),(2,t45708),(5,t45709),(8,t45710)])
theorem t22613_ok : checkTreeNode 11 72 8 [1,0,0,5,2,0,6,3,0,4] [] [] t22613 = true := by
  dsimp only [t22613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45706_ok,t45707_ok,t45708_ok,t45709_ok,t45710_ok]
  decide +kernel
def t22612 : CertTree := (.conflictDup 6 8 8 10)
theorem t22612_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,7,3,6,4] [] [] t22612 = true := by
  decide +kernel
def t22611 : CertTree := (.conflictDup 4 6 7 9)
theorem t22611_ok : checkTreeNode 11 72 8 [1,0,5,0,2,7,0,3,6,4] [] [] t22611 = true := by
  decide +kernel
def t22610 : CertTree := (.conflictDup 3 5 7 9)
theorem t22610_ok : checkTreeNode 11 72 8 [1,0,5,7,2,0,0,3,6,4] [] [] t22610 = true := by
  decide +kernel
def t22609 : CertTree := (.conflictDup 0 3 7 10)
theorem t22609_ok : checkTreeNode 11 72 8 [1,7,5,0,2,0,0,3,6,4] [] [] t22609 = true := by
  decide +kernel
def t22608 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22608_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,0,3,6,4] [7] [] t22608 = true := by
  decide +kernel
def t22607 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22607_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,6,3,7,4] [] [] t22607 = true := by
  decide +kernel
def t22606 : CertTree := (.conflictDup 4 6 6 8)
theorem t22606_ok : checkTreeNode 11 72 8 [1,0,5,0,2,7,6,3,0,4] [] [] t22606 = true := by
  decide +kernel
def t22605 : CertTree := (.conflictDup 3 5 6 8)
theorem t22605_ok : checkTreeNode 11 72 8 [1,0,5,7,2,0,6,3,0,4] [] [] t22605 = true := by
  decide +kernel
def t22604 : CertTree := (.advance 0 2 t45705)
theorem t22604_ok : checkTreeNode 11 72 8 [1,7,5,0,2,0,6,3,0,4] [] [] t22604 = true := by
  dsimp only [t22604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45705_ok]
  decide +kernel
def t22603 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22603_ok : checkTreeNode 11 72 8 [1,0,5,0,2,0,6,3,0,4] [7] [] t22603 = true := by
  decide +kernel
def t22602 : CertTree := (.advance 4 6 t45704)
theorem t22602_ok : checkTreeNode 11 72 8 [1,0,5,0,2,6,0,3,7,4] [] [] t22602 = true := by
  dsimp only [t22602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45704_ok]
  decide +kernel
def t22601 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t22601_ok : checkTreeNode 11 72 8 [1,0,5,0,2,6,7,3,0,4] [] [] t22601 = true := by
  decide +kernel
def t22600 : CertTree := (.dual 10003 [(755,p 0x2a525054a39849ca20e41a3082),(188,p 0x2a4a501ce70a1082),(755,p 0x1525280a1082),(189,p 0x29290a1082)] [])
theorem t22600_ok : checkTreeNode 11 72 8 [1,0,5,7,2,6,0,3,0,4] [] [] t22600 = true := by
  decide +kernel
def t22599 : CertTree := (.conflictDup 0 2 4 6)
theorem t22599_ok : checkTreeNode 11 72 8 [1,7,5,0,2,6,0,3,0,4] [] [] t22599 = true := by
  decide +kernel
def t22598 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t22598_ok : checkTreeNode 11 72 8 [1,0,5,0,2,6,0,3,0,4] [7] [] t22598 = true := by
  decide +kernel
def t22597 : CertTree := (.branch false t45699 [(3,t45700),(5,t45701),(6,t45702),(8,t45703)])
theorem t22597_ok : checkTreeNode 11 72 8 [1,6,5,0,2,0,0,3,0,4] [] [] t22597 = true := by
  dsimp only [t22597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45699_ok,t45700_ok,t45701_ok,t45702_ok,t45703_ok]
  decide +kernel
def t22596 : CertTree := (.branch false t45694 [(2,t45695),(3,t45696),(5,t45697),(6,t45698)])
theorem t22596_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,0,3,7,4] [] [] t22596 = true := by
  dsimp only [t22596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45694_ok,t45695_ok,t45696_ok,t45697_ok,t45698_ok]
  decide +kernel
def t22595 : CertTree := (.branch false t45689 [(2,t45690),(3,t45691),(5,t45692),(8,t45693)])
theorem t22595_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,7,3,0,4] [] [] t22595 = true := by
  dsimp only [t22595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45689_ok,t45690_ok,t45691_ok,t45692_ok,t45693_ok]
  decide +kernel
def t22594 : CertTree := (.branch false t45684 [(2,t45685),(3,t45686),(6,t45687),(8,t45688)])
theorem t22594_ok : checkTreeNode 11 72 8 [1,5,0,0,2,7,0,3,0,4] [] [] t22594 = true := by
  dsimp only [t22594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45684_ok,t45685_ok,t45686_ok,t45687_ok,t45688_ok]
  decide +kernel
def t22593 : CertTree := (.branch false t45679 [(2,t45680),(5,t45681),(6,t45682),(8,t45683)])
theorem t22593_ok : checkTreeNode 11 72 8 [1,5,0,7,2,0,0,3,0,4] [] [] t22593 = true := by
  dsimp only [t22593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45679_ok,t45680_ok,t45681_ok,t45682_ok,t45683_ok]
  decide +kernel
def t22592 : CertTree := (.branch false t45674 [(3,t45675),(5,t45676),(6,t45677),(8,t45678)])
theorem t22592_ok : checkTreeNode 11 72 8 [1,5,7,0,2,0,0,3,0,4] [] [] t22592 = true := by
  dsimp only [t22592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45674_ok,t45675_ok,t45676_ok,t45677_ok,t45678_ok]
  decide +kernel
def t22591 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t22591_ok : checkTreeNode 11 72 8 [1,5,0,0,2,0,0,3,0,4] [7] [] t22591 = true := by
  decide +kernel
def t8682 : CertTree := (.conflictDup 6 8 8 10)
theorem t8682_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,6,3,5,4] [] [] t8682 = true := by
  decide +kernel
def t8681 : CertTree := (.conflictDup 4 6 7 9)
theorem t8681_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,0,3,5,4] [] [] t8681 = true := by
  decide +kernel
def t8680 : CertTree := (.conflictDup 3 5 7 9)
theorem t8680_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,0,3,5,4] [] [] t8680 = true := by
  decide +kernel
def t8679 : CertTree := (.branch false t22623 [(1,t22624),(3,t22625),(5,t22626),(6,t22627)])
theorem t8679_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,0,3,5,4] [] [] t8679 = true := by
  dsimp only [t8679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22623_ok,t22624_ok,t22625_ok,t22626_ok,t22627_ok]
  decide +kernel
def t8678 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] [])
theorem t8678_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,0,3,5,4] [] [] t8678 = true := by
  decide +kernel
def t8677 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t8677_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,0,3,5,4] [6] [] t8677 = true := by
  decide +kernel
def t8676 : CertTree := (.dual 10002 [(1667,p 0x1120c51658e1882),(1666,p 0x1638a1082)] [])
theorem t8676_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,5,3,6,4] [] [] t8676 = true := by
  decide +kernel
def t8675 : CertTree := (.conflictDup 4 6 6 8)
theorem t8675_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,5,3,0,4] [] [] t8675 = true := by
  decide +kernel
def t8674 : CertTree := (.conflictDup 3 5 6 8)
theorem t8674_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,5,3,0,4] [] [] t8674 = true := by
  decide +kernel
def t8673 : CertTree := (.branch false t22618 [(1,t22619),(3,t22620),(5,t22621),(8,t22622)])
theorem t8673_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,5,3,0,4] [] [] t8673 = true := by
  dsimp only [t8673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22618_ok,t22619_ok,t22620_ok,t22621_ok,t22622_ok]
  decide +kernel
def t8672 : CertTree := (.advance 0 2 t22617)
theorem t8672_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,5,3,0,4] [] [] t8672 = true := by
  dsimp only [t8672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22617_ok]
  decide +kernel
def t8671 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t8671_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,5,3,0,4] [6] [] t8671 = true := by
  decide +kernel
def t8670 : CertTree := (.advance 4 6 t22616)
theorem t8670_ok : checkTreeNode 11 72 7 [1,0,0,0,2,5,0,3,6,4] [] [] t8670 = true := by
  dsimp only [t8670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22616_ok]
  decide +kernel
def t8669 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t8669_ok : checkTreeNode 11 72 7 [1,0,0,0,2,5,6,3,0,4] [] [] t8669 = true := by
  decide +kernel
def t8668 : CertTree := (.dual 9999 [(769,p 0xa94941528e612728839069a3082),(769,p 0x5494a038a1082),(193,p 0x1525280a1082),(192,p 0x25290a1082)] [])
theorem t8668_ok : checkTreeNode 11 72 7 [1,0,0,6,2,5,0,3,0,4] [] [] t8668 = true := by
  decide +kernel
def t8667 : CertTree := (.advance 4 6 t22615)
theorem t8667_ok : checkTreeNode 11 72 7 [1,0,6,0,2,5,0,3,0,4] [] [] t8667 = true := by
  dsimp only [t8667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22615_ok]
  decide +kernel
def t8666 : CertTree := (.conflictDup 0 2 4 6)
theorem t8666_ok : checkTreeNode 11 72 7 [1,6,0,0,2,5,0,3,0,4] [] [] t8666 = true := by
  decide +kernel
def t8665 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t8665_ok : checkTreeNode 11 72 7 [1,0,0,0,2,5,0,3,0,4] [6] [] t8665 = true := by
  decide +kernel
def t8664 : CertTree := (.advance 3 5 t22614)
theorem t8664_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,0,3,6,4] [] [] t8664 = true := by
  dsimp only [t8664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22614_ok]
  decide +kernel
def t8663 : CertTree := (.advance 3 5 t22613)
theorem t8663_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,6,3,0,4] [] [] t8663 = true := by
  dsimp only [t8663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22613_ok]
  decide +kernel
def t8662 : CertTree := (.dual 9999 [(769,p 0xa94941528e612728839069a3082),(769,p 0x5494a038a1082),(193,p 0x1525280a1082),(192,p 0x25290a1082)] [])
theorem t8662_ok : checkTreeNode 11 72 7 [1,0,0,5,2,6,0,3,0,4] [] [] t8662 = true := by
  decide +kernel
def t8661 : CertTree := (.dual 20 [(1,p 0xa949415448314398818c3162882),(1,p 0xa949415447314318818c3162882),(2,p 0x2a525044d18c50a1082)] [])
theorem t8661_ok : checkTreeNode 11 72 7 [1,0,6,5,2,0,0,3,0,4] [] [] t8661 = true := by
  decide +kernel
def t8660 : CertTree := (.conflictDup 0 2 3 5)
theorem t8660_ok : checkTreeNode 11 72 7 [1,6,0,5,2,0,0,3,0,4] [] [] t8660 = true := by
  decide +kernel
def t8659 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t8659_ok : checkTreeNode 11 72 7 [1,0,0,5,2,0,0,3,0,4] [6] [] t8659 = true := by
  decide +kernel
def t8658 : CertTree := (.branch false t22608 [(1,t22609),(3,t22610),(5,t22611),(6,t22612)])
theorem t8658_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,0,3,6,4] [] [] t8658 = true := by
  dsimp only [t8658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22608_ok,t22609_ok,t22610_ok,t22611_ok,t22612_ok]
  decide +kernel
def t8657 : CertTree := (.branch false t22603 [(1,t22604),(3,t22605),(5,t22606),(8,t22607)])
theorem t8657_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,6,3,0,4] [] [] t8657 = true := by
  dsimp only [t8657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22603_ok,t22604_ok,t22605_ok,t22606_ok,t22607_ok]
  decide +kernel
def t8656 : CertTree := (.branch false t22598 [(1,t22599),(3,t22600),(6,t22601),(8,t22602)])
theorem t8656_ok : checkTreeNode 11 72 7 [1,0,5,0,2,6,0,3,0,4] [] [] t8656 = true := by
  dsimp only [t8656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22598_ok,t22599_ok,t22600_ok,t22601_ok,t22602_ok]
  decide +kernel
def t8655 : CertTree := (.dual 20 [(1,p 0xa949415448314398818c3162882),(1,p 0xa949415447314318818c3162882),(2,p 0x2a525044d18c50a1082)] [])
theorem t8655_ok : checkTreeNode 11 72 7 [1,0,5,6,2,0,0,3,0,4] [] [] t8655 = true := by
  decide +kernel
def t8654 : CertTree := (.advance 0 2 t22597)
theorem t8654_ok : checkTreeNode 11 72 7 [1,6,5,0,2,0,0,3,0,4] [] [] t8654 = true := by
  dsimp only [t8654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22597_ok]
  decide +kernel
def t8653 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t8653_ok : checkTreeNode 11 72 7 [1,0,5,0,2,0,0,3,0,4] [6] [] t8653 = true := by
  decide +kernel
def t8652 : CertTree := (.branch false t22591 [(2,t22592),(3,t22593),(5,t22594),(6,t22595),(8,t22596)])
theorem t8652_ok : checkTreeNode 11 72 7 [1,5,0,0,2,0,0,3,0,4] [] [] t8652 = true := by
  dsimp only [t8652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22591_ok,t22592_ok,t22593_ok,t22594_ok,t22595_ok,t22596_ok]
  decide +kernel
def t2597 : CertTree := (.branch false t8677 [(1,t8678),(2,t8679),(3,t8680),(5,t8681),(6,t8682)])
theorem t2597_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,0,3,5,4] [] [] t2597 = true := by
  dsimp only [t2597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8677_ok,t8678_ok,t8679_ok,t8680_ok,t8681_ok,t8682_ok]
  decide +kernel
def t2596 : CertTree := (.branch false t8671 [(1,t8672),(2,t8673),(3,t8674),(5,t8675),(8,t8676)])
theorem t2596_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,5,3,0,4] [] [] t2596 = true := by
  dsimp only [t2596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8671_ok,t8672_ok,t8673_ok,t8674_ok,t8675_ok,t8676_ok]
  decide +kernel
def t2595 : CertTree := (.branch false t8665 [(1,t8666),(2,t8667),(3,t8668),(6,t8669),(8,t8670)])
theorem t2595_ok : checkTreeNode 11 72 6 [1,0,0,0,2,5,0,3,0,4] [] [] t2595 = true := by
  dsimp only [t2595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8665_ok,t8666_ok,t8667_ok,t8668_ok,t8669_ok,t8670_ok]
  decide +kernel
def t2594 : CertTree := (.branch false t8659 [(1,t8660),(2,t8661),(5,t8662),(6,t8663),(8,t8664)])
theorem t2594_ok : checkTreeNode 11 72 6 [1,0,0,5,2,0,0,3,0,4] [] [] t2594 = true := by
  dsimp only [t2594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8659_ok,t8660_ok,t8661_ok,t8662_ok,t8663_ok,t8664_ok]
  decide +kernel
def t2593 : CertTree := (.branch false t8653 [(1,t8654),(3,t8655),(5,t8656),(6,t8657),(8,t8658)])
theorem t2593_ok : checkTreeNode 11 72 6 [1,0,5,0,2,0,0,3,0,4] [] [] t2593 = true := by
  dsimp only [t2593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8653_ok,t8654_ok,t8655_ok,t8656_ok,t8657_ok,t8658_ok]
  decide +kernel
def t2592 : CertTree := (.advance 0 2 t8652)
theorem t2592_ok : checkTreeNode 11 72 6 [1,5,0,0,2,0,0,3,0,4] [] [] t2592 = true := by
  dsimp only [t2592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8652_ok]
  decide +kernel
def t2591 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e6962882),(2,p 0x2a52505511cc51a5922082),(2,p 0x2a52503cf18c51638e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t2591_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,0,3,0,4] [5] [] t2591 = true := by
  decide +kernel
def t546 : CertTree := (.dual 30 [(1,p 0xa94a49555520c51e6962882),(2,p 0xa94a4955511cc51a5922082),(2,p 0xa94a4953cf18c51638e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t546_ok : checkTreeNode 11 72 5 [1,0,0,0,2,0,0,0,3,0] [4] [] t546 = true := by
  decide +kernel
def t545 : CertTree := (.branch false t2591 [(1,t2592),(2,t2593),(3,t2594),(5,t2595),(6,t2596),(8,t2597)])
theorem t545_ok : checkTreeNode 11 72 5 [1,0,0,0,2,0,0,3,0,4] [] [] t545 = true := by
  dsimp only [t545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2591_ok,t2592_ok,t2593_ok,t2594_ok,t2595_ok,t2596_ok,t2597_ok]
  decide +kernel
end Pure11L72
