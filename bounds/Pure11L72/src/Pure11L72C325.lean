import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229729 : CertTree := (.conflictDup 2 4 7 10)
theorem t229729_ok : checkTreeNode 11 72 17 [2,5,3,16,1,11,14,6,9,4] [] [] t229729 = true := by
  decide +kernel
def t229728 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229728_ok : checkTreeNode 11 72 17 [2,5,3,0,1,11,14,6,9,4] [16] [] t229728 = true := by
  decide +kernel
def t228284 : CertTree := (.branch false t229728 [(3,t229729)])
theorem t228284_ok : checkTreeNode 11 72 16 [2,5,3,0,1,11,14,6,9,4] [] [] t228284 = true := by
  dsimp only [t228284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229728_ok,t229729_ok]
  decide +kernel
def t228283 : CertTree := (.conflictDup 3 6 7 10)
theorem t228283_ok : checkTreeNode 11 72 16 [2,5,3,15,1,11,6,14,9,4] [] [] t228283 = true := by
  decide +kernel
def t228282 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228282_ok : checkTreeNode 11 72 16 [2,5,3,0,1,11,6,14,9,4] [15] [] t228282 = true := by
  decide +kernel
def t225368 : CertTree := (.conflictDup 4 7 7 10)
theorem t225368_ok : checkTreeNode 11 72 15 [2,8,3,0,1,6,14,12,5,4] [] [] t225368 = true := by
  decide +kernel
def t225367 : CertTree := (.conflictDup 3 6 7 10)
theorem t225367_ok : checkTreeNode 11 72 15 [2,8,3,14,1,6,0,12,5,4] [] [] t225367 = true := by
  decide +kernel
def t225366 : CertTree := (.dual 8 [(1,p 0x890730839468c41842082102),(2,p 0x39ce)] [])
theorem t225366_ok : checkTreeNode 11 72 15 [2,8,3,0,1,6,0,12,5,4] [14] [] t225366 = true := by
  decide +kernel
def t225365 : CertTree := (.conflictDup 4 7 7 9)
theorem t225365_ok : checkTreeNode 11 72 15 [2,8,3,0,1,6,12,14,5,4] [] [] t225365 = true := by
  decide +kernel
def t225364 : CertTree := (.conflictDup 2 5 5 7)
theorem t225364_ok : checkTreeNode 11 72 15 [2,8,3,14,1,6,12,0,5,4] [] [] t225364 = true := by
  decide +kernel
def t225363 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t225363_ok : checkTreeNode 11 72 15 [2,8,3,0,1,6,12,0,5,4] [14] [] t225363 = true := by
  decide +kernel
def t225362 : CertTree := (.advance 7 9 t228284)
theorem t225362_ok : checkTreeNode 11 72 15 [2,5,3,0,1,11,14,6,9,4] [] [] t225362 = true := by
  dsimp only [t225362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228284_ok]
  decide +kernel
def t225361 : CertTree := (.conflictDup 3 5 7 9)
theorem t225361_ok : checkTreeNode 11 72 15 [2,5,3,14,1,11,0,6,9,4] [] [] t225361 = true := by
  decide +kernel
def t225360 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t225360_ok : checkTreeNode 11 72 15 [2,5,3,0,1,11,0,6,9,4] [14] [] t225360 = true := by
  decide +kernel
def t225359 : CertTree := (.conflictDup 2 4 8 10)
theorem t225359_ok : checkTreeNode 11 72 15 [2,5,3,14,1,11,9,6,13,4] [] [] t225359 = true := by
  decide +kernel
def t225358 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t225358_ok : checkTreeNode 11 72 15 [2,5,3,0,1,11,9,6,13,4] [14] [] t225358 = true := by
  decide +kernel
def t225357 : CertTree := (.branch false t228282 [(3,t228283)])
theorem t225357_ok : checkTreeNode 11 72 15 [2,5,3,0,1,11,6,14,9,4] [] [] t225357 = true := by
  dsimp only [t225357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228282_ok,t228283_ok]
  decide +kernel
def t225356 : CertTree := (.conflictDup 2 4 5 7)
theorem t225356_ok : checkTreeNode 11 72 15 [2,5,3,14,1,11,6,0,9,4] [] [] t225356 = true := by
  decide +kernel
def t225355 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t225355_ok : checkTreeNode 11 72 15 [2,5,3,0,1,11,6,0,9,4] [14] [] t225355 = true := by
  decide +kernel
def t219303 : CertTree := (.branch false t225366 [(3,t225367),(6,t225368)])
theorem t219303_ok : checkTreeNode 11 72 14 [2,8,3,0,1,6,0,12,5,4] [] [] t219303 = true := by
  dsimp only [t219303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225366_ok,t225367_ok,t225368_ok]
  decide +kernel
def t219302 : CertTree := (.branch false t225363 [(3,t225364),(7,t225365)])
theorem t219302_ok : checkTreeNode 11 72 14 [2,8,3,0,1,6,12,0,5,4] [] [] t219302 = true := by
  dsimp only [t219302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225363_ok,t225364_ok,t225365_ok]
  decide +kernel
def t219301 : CertTree := (.conflictDup 4 6 8 10)
theorem t219301_ok : checkTreeNode 11 72 14 [2,6,3,0,1,13,7,5,10,4] [] [] t219301 = true := by
  decide +kernel
def t219300 : CertTree := (.conflictDup 3 5 8 10)
theorem t219300_ok : checkTreeNode 11 72 14 [2,6,3,13,1,0,7,5,10,4] [] [] t219300 = true := by
  decide +kernel
def t219299 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t219299_ok : checkTreeNode 11 72 14 [2,6,3,0,1,0,7,5,10,4] [13] [] t219299 = true := by
  decide +kernel
def t219298 : CertTree := (.conflictDup 4 6 8 10)
theorem t219298_ok : checkTreeNode 11 72 14 [2,6,3,0,1,13,5,7,10,4] [] [] t219298 = true := by
  decide +kernel
def t219297 : CertTree := (.conflictDup 3 5 8 10)
theorem t219297_ok : checkTreeNode 11 72 14 [2,6,3,13,1,0,5,7,10,4] [] [] t219297 = true := by
  decide +kernel
def t219296 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t219296_ok : checkTreeNode 11 72 14 [2,6,3,0,1,0,5,7,10,4] [13] [] t219296 = true := by
  decide +kernel
def t219295 : CertTree := (.conflictDup 4 7 7 9)
theorem t219295_ok : checkTreeNode 11 72 14 [2,7,3,0,1,5,13,8,11,4] [] [] t219295 = true := by
  decide +kernel
def t219294 : CertTree := (.conflictDup 1 4 7 10)
theorem t219294_ok : checkTreeNode 11 72 14 [2,7,3,13,1,5,0,8,11,4] [] [] t219294 = true := by
  decide +kernel
def t219293 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t219293_ok : checkTreeNode 11 72 14 [2,7,3,0,1,5,0,8,11,4] [13] [] t219293 = true := by
  decide +kernel
def t219292 : CertTree := (.branch false t225360 [(3,t225361),(6,t225362)])
theorem t219292_ok : checkTreeNode 11 72 14 [2,5,3,0,1,11,0,6,9,4] [] [] t219292 = true := by
  dsimp only [t219292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225360_ok,t225361_ok,t225362_ok]
  decide +kernel
def t219291 : CertTree := (.branch false t225358 [(3,t225359)])
theorem t219291_ok : checkTreeNode 11 72 14 [2,5,3,0,1,11,9,6,13,4] [] [] t219291 = true := by
  dsimp only [t219291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225358_ok,t225359_ok]
  decide +kernel
def t219290 : CertTree := (.conflictDup 1 4 4 7)
theorem t219290_ok : checkTreeNode 11 72 14 [2,5,3,13,1,11,9,6,0,4] [] [] t219290 = true := by
  decide +kernel
def t219289 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t219289_ok : checkTreeNode 11 72 14 [2,5,3,0,1,11,9,6,0,4] [13] [] t219289 = true := by
  decide +kernel
def t219288 : CertTree := (.branch false t225355 [(3,t225356),(7,t225357)])
theorem t219288_ok : checkTreeNode 11 72 14 [2,5,3,0,1,11,6,0,9,4] [] [] t219288 = true := by
  dsimp only [t219288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225355_ok,t225356_ok,t225357_ok]
  decide +kernel
def t219287 : CertTree := (.conflictDup 5 7 8 10)
theorem t219287_ok : checkTreeNode 11 72 14 [2,5,3,0,1,11,6,9,13,4] [] [] t219287 = true := by
  decide +kernel
def t219286 : CertTree := (.conflictDup 2 5 5 7)
theorem t219286_ok : checkTreeNode 11 72 14 [2,5,3,13,1,11,6,9,0,4] [] [] t219286 = true := by
  decide +kernel
def t219285 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t219285_ok : checkTreeNode 11 72 14 [2,5,3,0,1,11,6,9,0,4] [13] [] t219285 = true := by
  decide +kernel
def t205925 : CertTree := (.advance 0 3 t219303)
theorem t205925_ok : checkTreeNode 11 72 13 [2,8,3,0,1,6,0,12,5,4] [] [] t205925 = true := by
  dsimp only [t205925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219303_ok]
  decide +kernel
def t205924 : CertTree := (.advance 0 3 t219302)
theorem t205924_ok : checkTreeNode 11 72 13 [2,8,3,0,1,6,12,0,5,4] [] [] t205924 = true := by
  dsimp only [t205924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219302_ok]
  decide +kernel
def t205923 : CertTree := (.conflictDup 0 3 3 5)
theorem t205923_ok : checkTreeNode 11 72 13 [2,8,3,12,1,6,0,0,5,4] [] [] t205923 = true := by
  decide +kernel
def t205922 : CertTree := (.dual 10000 [(667,p 0x2aa90730839468a41852082902),(666,p 0x154c739839ca2c520c2904),(1334,p 0x2239ce)] [])
theorem t205922_ok : checkTreeNode 11 72 13 [2,8,3,0,1,6,0,0,5,4] [12] [] t205922 = true := by
  decide +kernel
def t205921 : CertTree := (.branch false t219299 [(3,t219300),(5,t219301)])
theorem t205921_ok : checkTreeNode 11 72 13 [2,6,3,0,1,0,7,5,10,4] [] [] t205921 = true := by
  dsimp only [t205921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219299_ok,t219300_ok,t219301_ok]
  decide +kernel
def t205920 : CertTree := (.branch false t219296 [(3,t219297),(5,t219298)])
theorem t205920_ok : checkTreeNode 11 72 13 [2,6,3,0,1,0,5,7,10,4] [] [] t205920 = true := by
  dsimp only [t205920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219296_ok,t219297_ok,t219298_ok]
  decide +kernel
def t205919 : CertTree := (.branch false t219293 [(3,t219294),(6,t219295)])
theorem t205919_ok : checkTreeNode 11 72 13 [2,7,3,0,1,5,0,8,11,4] [] [] t205919 = true := by
  dsimp only [t205919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219293_ok,t219294_ok,t219295_ok]
  decide +kernel
def t205918 : CertTree := (.conflictDup 4 6 8 10)
theorem t205918_ok : checkTreeNode 11 72 13 [2,5,3,0,1,12,11,6,9,4] [] [] t205918 = true := by
  decide +kernel
def t205917 : CertTree := (.conflictDup 3 5 8 10)
theorem t205917_ok : checkTreeNode 11 72 13 [2,5,3,12,1,0,11,6,9,4] [] [] t205917 = true := by
  decide +kernel
def t205916 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205916_ok : checkTreeNode 11 72 13 [2,5,3,0,1,0,11,6,9,4] [12] [] t205916 = true := by
  decide +kernel
def t205915 : CertTree := (.advance 8 10 t219292)
theorem t205915_ok : checkTreeNode 11 72 13 [2,5,3,0,1,11,0,6,9,4] [] [] t205915 = true := by
  dsimp only [t205915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219292_ok]
  decide +kernel
def t205914 : CertTree := (.branch false t219289 [(3,t219290),(8,t219291)])
theorem t205914_ok : checkTreeNode 11 72 13 [2,5,3,0,1,11,9,6,0,4] [] [] t205914 = true := by
  dsimp only [t205914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219289_ok,t219290_ok,t219291_ok]
  decide +kernel
def t205913 : CertTree := (.conflictDup 4 6 8 10)
theorem t205913_ok : checkTreeNode 11 72 13 [2,5,3,0,1,12,6,11,9,4] [] [] t205913 = true := by
  decide +kernel
def t205912 : CertTree := (.conflictDup 3 5 8 10)
theorem t205912_ok : checkTreeNode 11 72 13 [2,5,3,12,1,0,6,11,9,4] [] [] t205912 = true := by
  decide +kernel
def t205911 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t205911_ok : checkTreeNode 11 72 13 [2,5,3,0,1,0,6,11,9,4] [12] [] t205911 = true := by
  decide +kernel
def t205910 : CertTree := (.advance 8 10 t219288)
theorem t205910_ok : checkTreeNode 11 72 13 [2,5,3,0,1,11,6,0,9,4] [] [] t205910 = true := by
  dsimp only [t205910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219288_ok]
  decide +kernel
def t205909 : CertTree := (.branch false t219285 [(3,t219286),(8,t219287)])
theorem t205909_ok : checkTreeNode 11 72 13 [2,5,3,0,1,11,6,9,0,4] [] [] t205909 = true := by
  dsimp only [t205909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219285_ok,t219286_ok,t219287_ok]
  decide +kernel
def t181117 : CertTree := (.branch false t205922 [(3,t205923),(6,t205924),(7,t205925)])
theorem t181117_ok : checkTreeNode 11 72 12 [2,8,3,0,1,6,0,0,5,4] [] [] t181117 = true := by
  dsimp only [t181117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205922_ok,t205923_ok,t205924_ok,t205925_ok]
  decide +kernel
def t181116 : CertTree := (.advance 6 8 t205921)
theorem t181116_ok : checkTreeNode 11 72 12 [2,6,3,0,1,0,7,5,10,4] [] [] t181116 = true := by
  dsimp only [t181116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205921_ok]
  decide +kernel
def t181115 : CertTree := (.advance 6 8 t205920)
theorem t181115_ok : checkTreeNode 11 72 12 [2,6,3,0,1,0,5,7,10,4] [] [] t181115 = true := by
  dsimp only [t181115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205920_ok]
  decide +kernel
def t181114 : CertTree := (.advance 0 3 t205919)
theorem t181114_ok : checkTreeNode 11 72 12 [2,7,3,0,1,5,0,8,11,4] [] [] t181114 = true := by
  dsimp only [t181114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205919_ok]
  decide +kernel
def t181113 : CertTree := (.dual 4999 [(357,p 0x2a5250292712930949478e41862083102),(2143,p 0x4a52)] [])
theorem t181113_ok : checkTreeNode 11 72 12 [2,7,3,0,1,5,11,8,0,4] [] [] t181113 = true := by
  decide +kernel
def t181112 : CertTree := (.conflictDup 0 3 3 5)
theorem t181112_ok : checkTreeNode 11 72 12 [2,7,3,11,1,5,0,8,0,4] [] [] t181112 = true := by
  decide +kernel
def t181111 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t181111_ok : checkTreeNode 11 72 12 [2,7,3,0,1,5,0,8,0,4] [11] [] t181111 = true := by
  decide +kernel
def t181110 : CertTree := (.branch false t205916 [(3,t205917),(5,t205918)])
theorem t181110_ok : checkTreeNode 11 72 12 [2,5,3,0,1,0,11,6,9,4] [] [] t181110 = true := by
  dsimp only [t181110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205916_ok,t205917_ok,t205918_ok]
  decide +kernel
def t181109 : CertTree := (.advance 4 6 t205915)
theorem t181109_ok : checkTreeNode 11 72 12 [2,5,3,0,1,11,0,6,9,4] [] [] t181109 = true := by
  dsimp only [t181109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205915_ok]
  decide +kernel
def t181108 : CertTree := (.conflictDup 1 4 7 10)
theorem t181108_ok : checkTreeNode 11 72 12 [2,5,3,11,1,0,0,6,9,4] [] [] t181108 = true := by
  decide +kernel
def t181107 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t181107_ok : checkTreeNode 11 72 12 [2,5,3,0,1,0,0,6,9,4] [11] [] t181107 = true := by
  decide +kernel
def t181106 : CertTree := (.conflictDup 6 8 8 10)
theorem t181106_ok : checkTreeNode 11 72 12 [2,5,3,0,1,0,9,6,11,4] [] [] t181106 = true := by
  decide +kernel
def t181105 : CertTree := (.advance 4 6 t205914)
theorem t181105_ok : checkTreeNode 11 72 12 [2,5,3,0,1,11,9,6,0,4] [] [] t181105 = true := by
  dsimp only [t181105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205914_ok]
  decide +kernel
def t181104 : CertTree := (.conflictDup 2 5 6 8)
theorem t181104_ok : checkTreeNode 11 72 12 [2,5,3,11,1,0,9,6,0,4] [] [] t181104 = true := by
  decide +kernel
def t181103 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t181103_ok : checkTreeNode 11 72 12 [2,5,3,0,1,0,9,6,0,4] [11] [] t181103 = true := by
  decide +kernel
def t181102 : CertTree := (.branch false t205911 [(3,t205912),(5,t205913)])
theorem t181102_ok : checkTreeNode 11 72 12 [2,5,3,0,1,0,6,11,9,4] [] [] t181102 = true := by
  dsimp only [t181102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205911_ok,t205912_ok,t205913_ok]
  decide +kernel
def t181101 : CertTree := (.advance 4 6 t205910)
theorem t181101_ok : checkTreeNode 11 72 12 [2,5,3,0,1,11,6,0,9,4] [] [] t181101 = true := by
  dsimp only [t181101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205910_ok]
  decide +kernel
def t181100 : CertTree := (.dual 6 [(1,p 0x2a4a0e3c73143988)] [])
theorem t181100_ok : checkTreeNode 11 72 12 [2,5,3,11,1,0,6,0,9,4] [] [] t181100 = true := by
  decide +kernel
def t181099 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t181099_ok : checkTreeNode 11 72 12 [2,5,3,0,1,0,6,0,9,4] [11] [] t181099 = true := by
  decide +kernel
def t181098 : CertTree := (.conflictDup 6 8 8 10)
theorem t181098_ok : checkTreeNode 11 72 12 [2,5,3,0,1,0,6,9,11,4] [] [] t181098 = true := by
  decide +kernel
def t181097 : CertTree := (.advance 4 6 t205909)
theorem t181097_ok : checkTreeNode 11 72 12 [2,5,3,0,1,11,6,9,0,4] [] [] t181097 = true := by
  dsimp only [t181097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205909_ok]
  decide +kernel
def t181096 : CertTree := (.conflictDup 2 5 6 8)
theorem t181096_ok : checkTreeNode 11 72 12 [2,5,3,11,1,0,6,9,0,4] [] [] t181096 = true := by
  decide +kernel
def t181095 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t181095_ok : checkTreeNode 11 72 12 [2,5,3,0,1,0,6,9,0,4] [11] [] t181095 = true := by
  decide +kernel
def t147496 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t147496_ok : checkTreeNode 11 72 11 [2,0,3,0,1,7,10,6,5,4] [] [] t147496 = true := by
  decide +kernel
def t147495 : CertTree := (.conflictDup 3 5 7 9)
theorem t147495_ok : checkTreeNode 11 72 11 [2,0,3,10,1,7,0,6,5,4] [] [] t147495 = true := by
  decide +kernel
def t147494 : CertTree := (.conflictDup 0 3 7 10)
theorem t147494_ok : checkTreeNode 11 72 11 [2,10,3,0,1,7,0,6,5,4] [] [] t147494 = true := by
  decide +kernel
def t147493 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t147493_ok : checkTreeNode 11 72 11 [2,0,3,0,1,7,0,6,5,4] [10] [] t147493 = true := by
  decide +kernel
def t147492 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t147492_ok : checkTreeNode 11 72 11 [2,0,3,0,1,7,6,10,5,4] [] [] t147492 = true := by
  decide +kernel
def t147491 : CertTree := (.conflictDup 2 4 5 7)
theorem t147491_ok : checkTreeNode 11 72 11 [2,0,3,10,1,7,6,0,5,4] [] [] t147491 = true := by
  decide +kernel
def t147490 : CertTree := (.conflictDup 1 3 5 7)
theorem t147490_ok : checkTreeNode 11 72 11 [2,10,3,0,1,7,6,0,5,4] [] [] t147490 = true := by
  decide +kernel
def t147489 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t147489_ok : checkTreeNode 11 72 11 [2,0,3,0,1,7,6,0,5,4] [10] [] t147489 = true := by
  decide +kernel
def t147488 : CertTree := (.conflictDup 4 7 7 10)
theorem t147488_ok : checkTreeNode 11 72 11 [2,0,3,0,1,6,10,8,5,4] [] [] t147488 = true := by
  decide +kernel
def t147487 : CertTree := (.conflictDup 3 6 7 10)
theorem t147487_ok : checkTreeNode 11 72 11 [2,0,3,10,1,6,0,8,5,4] [] [] t147487 = true := by
  decide +kernel
def t147486 : CertTree := (.conflictDup 1 3 7 9)
theorem t147486_ok : checkTreeNode 11 72 11 [2,10,3,0,1,6,0,8,5,4] [] [] t147486 = true := by
  decide +kernel
def t147485 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t147485_ok : checkTreeNode 11 72 11 [2,0,3,0,1,6,0,8,5,4] [10] [] t147485 = true := by
  decide +kernel
def t147484 : CertTree := (.conflictDup 4 7 7 9)
theorem t147484_ok : checkTreeNode 11 72 11 [2,0,3,0,1,6,8,10,5,4] [] [] t147484 = true := by
  decide +kernel
def t147483 : CertTree := (.conflictDup 2 5 5 7)
theorem t147483_ok : checkTreeNode 11 72 11 [2,0,3,10,1,6,8,0,5,4] [] [] t147483 = true := by
  decide +kernel
def t147482 : CertTree := (.conflictDup 0 3 4 7)
theorem t147482_ok : checkTreeNode 11 72 11 [2,10,3,0,1,6,8,0,5,4] [] [] t147482 = true := by
  decide +kernel
def t147481 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t147481_ok : checkTreeNode 11 72 11 [2,0,3,0,1,6,8,0,5,4] [10] [] t147481 = true := by
  decide +kernel
def t147480 : CertTree := (.advance 1 3 t181117)
theorem t147480_ok : checkTreeNode 11 72 11 [2,8,3,0,1,6,0,0,5,4] [] [] t147480 = true := by
  dsimp only [t147480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181117_ok]
  decide +kernel
def t147479 : CertTree := (.advance 0 3 t181116)
theorem t147479_ok : checkTreeNode 11 72 11 [2,6,3,0,1,0,7,5,10,4] [] [] t147479 = true := by
  dsimp only [t147479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181116_ok]
  decide +kernel
def t147478 : CertTree := (.conflictDup 0 3 4 6)
theorem t147478_ok : checkTreeNode 11 72 11 [2,6,3,0,1,10,7,5,0,4] [] [] t147478 = true := by
  decide +kernel
def t147477 : CertTree := (.conflictDup 0 3 3 5)
theorem t147477_ok : checkTreeNode 11 72 11 [2,6,3,10,1,0,7,5,0,4] [] [] t147477 = true := by
  decide +kernel
def t147476 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t147476_ok : checkTreeNode 11 72 11 [2,6,3,0,1,0,7,5,0,4] [10] [] t147476 = true := by
  decide +kernel
def t147475 : CertTree := (.advance 0 3 t181115)
theorem t147475_ok : checkTreeNode 11 72 11 [2,6,3,0,1,0,5,7,10,4] [] [] t147475 = true := by
  dsimp only [t147475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181115_ok]
  decide +kernel
def t147474 : CertTree := (.conflictDup 0 3 4 6)
theorem t147474_ok : checkTreeNode 11 72 11 [2,6,3,0,1,10,5,7,0,4] [] [] t147474 = true := by
  decide +kernel
def t147473 : CertTree := (.conflictDup 0 3 3 5)
theorem t147473_ok : checkTreeNode 11 72 11 [2,6,3,10,1,0,5,7,0,4] [] [] t147473 = true := by
  decide +kernel
def t147472 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t147472_ok : checkTreeNode 11 72 11 [2,6,3,0,1,0,5,7,0,4] [10] [] t147472 = true := by
  decide +kernel
def t147471 : CertTree := (.branch false t181111 [(3,t181112),(6,t181113),(8,t181114)])
theorem t147471_ok : checkTreeNode 11 72 11 [2,7,3,0,1,5,0,8,0,4] [] [] t147471 = true := by
  dsimp only [t147471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181111_ok,t181112_ok,t181113_ok,t181114_ok]
  decide +kernel
def t147470 : CertTree := (.branch false t181107 [(3,t181108),(5,t181109),(6,t181110)])
theorem t147470_ok : checkTreeNode 11 72 11 [2,5,3,0,1,0,0,6,9,4] [] [] t147470 = true := by
  dsimp only [t147470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181107_ok,t181108_ok,t181109_ok,t181110_ok]
  decide +kernel
def t147469 : CertTree := (.branch false t181103 [(3,t181104),(5,t181105),(8,t181106)])
theorem t147469_ok : checkTreeNode 11 72 11 [2,5,3,0,1,0,9,6,0,4] [] [] t147469 = true := by
  dsimp only [t147469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181103_ok,t181104_ok,t181105_ok,t181106_ok]
  decide +kernel
def t147468 : CertTree := (.branch false t181099 [(3,t181100),(5,t181101),(7,t181102)])
theorem t147468_ok : checkTreeNode 11 72 11 [2,5,3,0,1,0,6,0,9,4] [] [] t147468 = true := by
  dsimp only [t147468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181099_ok,t181100_ok,t181101_ok,t181102_ok]
  decide +kernel
def t147467 : CertTree := (.branch false t181095 [(3,t181096),(5,t181097),(8,t181098)])
theorem t147467_ok : checkTreeNode 11 72 11 [2,5,3,0,1,0,6,9,0,4] [] [] t147467 = true := by
  dsimp only [t147467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181095_ok,t181096_ok,t181097_ok,t181098_ok]
  decide +kernel
def t108221 : CertTree := (.branch false t147493 [(1,t147494),(3,t147495),(6,t147496)])
theorem t108221_ok : checkTreeNode 11 72 10 [2,0,3,0,1,7,0,6,5,4] [] [] t108221 = true := by
  dsimp only [t108221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147493_ok,t147494_ok,t147495_ok,t147496_ok]
  decide +kernel
def t108220 : CertTree := (.branch false t147489 [(1,t147490),(3,t147491),(7,t147492)])
theorem t108220_ok : checkTreeNode 11 72 10 [2,0,3,0,1,7,6,0,5,4] [] [] t108220 = true := by
  dsimp only [t108220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147489_ok,t147490_ok,t147491_ok,t147492_ok]
  decide +kernel
def t108219 : CertTree := (.branch false t147485 [(1,t147486),(3,t147487),(6,t147488)])
theorem t108219_ok : checkTreeNode 11 72 10 [2,0,3,0,1,6,0,8,5,4] [] [] t108219 = true := by
  dsimp only [t108219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147485_ok,t147486_ok,t147487_ok,t147488_ok]
  decide +kernel
def t108218 : CertTree := (.branch false t147481 [(1,t147482),(3,t147483),(7,t147484)])
theorem t108218_ok : checkTreeNode 11 72 10 [2,0,3,0,1,6,8,0,5,4] [] [] t108218 = true := by
  dsimp only [t108218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147481_ok,t147482_ok,t147483_ok,t147484_ok]
  decide +kernel
def t108217 : CertTree := (.advance 0 2 t147480)
theorem t108217_ok : checkTreeNode 11 72 10 [2,8,3,0,1,6,0,0,5,4] [] [] t108217 = true := by
  dsimp only [t108217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147480_ok]
  decide +kernel
def t108216 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t108216_ok : checkTreeNode 11 72 10 [2,0,3,0,1,7,9,5,6,4] [] [] t108216 = true := by
  decide +kernel
def t108215 : CertTree := (.conflictDup 3 5 8 10)
theorem t108215_ok : checkTreeNode 11 72 10 [2,0,3,9,1,7,0,5,6,4] [] [] t108215 = true := by
  decide +kernel
def t108214 : CertTree := (.conflictDup 0 2 7 9)
theorem t108214_ok : checkTreeNode 11 72 10 [2,9,3,0,1,7,0,5,6,4] [] [] t108214 = true := by
  decide +kernel
def t108213 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108213_ok : checkTreeNode 11 72 10 [2,0,3,0,1,7,0,5,6,4] [9] [] t108213 = true := by
  decide +kernel
def t108212 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t108212_ok : checkTreeNode 11 72 10 [2,0,3,0,1,6,9,5,8,4] [] [] t108212 = true := by
  decide +kernel
def t108211 : CertTree := (.conflictDup 2 4 8 10)
theorem t108211_ok : checkTreeNode 11 72 10 [2,0,3,9,1,6,0,5,8,4] [] [] t108211 = true := by
  decide +kernel
def t108210 : CertTree := (.conflictDup 1 3 8 10)
theorem t108210_ok : checkTreeNode 11 72 10 [2,9,3,0,1,6,0,5,8,4] [] [] t108210 = true := by
  decide +kernel
def t108209 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108209_ok : checkTreeNode 11 72 10 [2,0,3,0,1,6,0,5,8,4] [9] [] t108209 = true := by
  decide +kernel
def t108208 : CertTree := (.conflictDup 0 3 8 10)
theorem t108208_ok : checkTreeNode 11 72 10 [2,8,3,0,1,6,0,5,9,4] [] [] t108208 = true := by
  decide +kernel
def t108207 : CertTree := (.dual 10001 [(1667,p 0x1529281a2906),(833,p 0x54a4a02908)] [])
theorem t108207_ok : checkTreeNode 11 72 10 [2,8,3,0,1,6,9,5,0,4] [] [] t108207 = true := by
  decide +kernel
def t108206 : CertTree := (.conflictDup 0 2 3 5)
theorem t108206_ok : checkTreeNode 11 72 10 [2,8,3,9,1,6,0,5,0,4] [] [] t108206 = true := by
  decide +kernel
def t108205 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t108205_ok : checkTreeNode 11 72 10 [2,8,3,0,1,6,0,5,0,4] [9] [] t108205 = true := by
  decide +kernel
def t108204 : CertTree := (.branch false t147476 [(3,t147477),(5,t147478),(8,t147479)])
theorem t108204_ok : checkTreeNode 11 72 10 [2,6,3,0,1,0,7,5,0,4] [] [] t108204 = true := by
  dsimp only [t108204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147476_ok,t147477_ok,t147478_ok,t147479_ok]
  decide +kernel
def t108203 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t108203_ok : checkTreeNode 11 72 10 [2,0,3,0,1,7,5,9,6,4] [] [] t108203 = true := by
  decide +kernel
def t108202 : CertTree := (.conflictDup 3 5 8 10)
theorem t108202_ok : checkTreeNode 11 72 10 [2,0,3,9,1,7,5,0,6,4] [] [] t108202 = true := by
  decide +kernel
def t108201 : CertTree := (.conflictDup 1 3 5 7)
theorem t108201_ok : checkTreeNode 11 72 10 [2,9,3,0,1,7,5,0,6,4] [] [] t108201 = true := by
  decide +kernel
def t108200 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t108200_ok : checkTreeNode 11 72 10 [2,0,3,0,1,7,5,0,6,4] [9] [] t108200 = true := by
  decide +kernel
def t108199 : CertTree := (.branch false t147472 [(3,t147473),(5,t147474),(8,t147475)])
theorem t108199_ok : checkTreeNode 11 72 10 [2,6,3,0,1,0,5,7,0,4] [] [] t108199 = true := by
  dsimp only [t108199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147472_ok,t147473_ok,t147474_ok,t147475_ok]
  decide +kernel
def t108198 : CertTree := (.conflictDup 4 7 7 9)
theorem t108198_ok : checkTreeNode 11 72 10 [2,0,3,0,1,5,9,8,7,4] [] [] t108198 = true := by
  decide +kernel
def t108197 : CertTree := (.conflictDup 3 6 7 9)
theorem t108197_ok : checkTreeNode 11 72 10 [2,0,3,9,1,5,0,8,7,4] [] [] t108197 = true := by
  decide +kernel
def t108196 : CertTree := (.conflictDup 0 2 8 10)
theorem t108196_ok : checkTreeNode 11 72 10 [2,9,3,0,1,5,0,8,7,4] [] [] t108196 = true := by
  decide +kernel
def t108195 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108195_ok : checkTreeNode 11 72 10 [2,0,3,0,1,5,0,8,7,4] [9] [] t108195 = true := by
  decide +kernel
def t108194 : CertTree := (.dual 10002 [(1667,p 0xd18830e1882),(833,p 0xe1882)] [])
theorem t108194_ok : checkTreeNode 11 72 10 [2,0,3,0,1,5,8,9,7,4] [] [] t108194 = true := by
  decide +kernel
def t108193 : CertTree := (.conflictDup 2 5 5 7)
theorem t108193_ok : checkTreeNode 11 72 10 [2,0,3,9,1,5,8,0,7,4] [] [] t108193 = true := by
  decide +kernel
def t108192 : CertTree := (.conflictDup 0 2 8 10)
theorem t108192_ok : checkTreeNode 11 72 10 [2,9,3,0,1,5,8,0,7,4] [] [] t108192 = true := by
  decide +kernel
def t108191 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t108191_ok : checkTreeNode 11 72 10 [2,0,3,0,1,5,8,0,7,4] [9] [] t108191 = true := by
  decide +kernel
def t108190 : CertTree := (.conflictDup 4 7 7 9)
theorem t108190_ok : checkTreeNode 11 72 10 [2,0,3,0,1,5,9,7,8,4] [] [] t108190 = true := by
  decide +kernel
def t108189 : CertTree := (.conflictDup 2 4 8 10)
theorem t108189_ok : checkTreeNode 11 72 10 [2,0,3,9,1,5,0,7,8,4] [] [] t108189 = true := by
  decide +kernel
def t108188 : CertTree := (.conflictDup 1 3 8 10)
theorem t108188_ok : checkTreeNode 11 72 10 [2,9,3,0,1,5,0,7,8,4] [] [] t108188 = true := by
  decide +kernel
def t108187 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108187_ok : checkTreeNode 11 72 10 [2,0,3,0,1,5,0,7,8,4] [9] [] t108187 = true := by
  decide +kernel
def t108186 : CertTree := (.conflictDup 0 3 8 10)
theorem t108186_ok : checkTreeNode 11 72 10 [2,8,3,0,1,5,0,7,9,4] [] [] t108186 = true := by
  decide +kernel
def t108185 : CertTree := (.dual 10005 [(667,p 0x2a5250292714930a49488e41862083102),(1666,p 0x5252)] [])
theorem t108185_ok : checkTreeNode 11 72 10 [2,8,3,0,1,5,9,7,0,4] [] [] t108185 = true := by
  decide +kernel
def t108184 : CertTree := (.conflictDup 0 2 3 5)
theorem t108184_ok : checkTreeNode 11 72 10 [2,8,3,9,1,5,0,7,0,4] [] [] t108184 = true := by
  decide +kernel
def t108183 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t108183_ok : checkTreeNode 11 72 10 [2,8,3,0,1,5,0,7,0,4] [9] [] t108183 = true := by
  decide +kernel
def t108182 : CertTree := (.advance 1 3 t147471)
theorem t108182_ok : checkTreeNode 11 72 10 [2,7,3,0,1,5,0,8,0,4] [] [] t108182 = true := by
  dsimp only [t108182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147471_ok]
  decide +kernel
def t108181 : CertTree := (.advance 0 3 t147470)
theorem t108181_ok : checkTreeNode 11 72 10 [2,5,3,0,1,0,0,6,9,4] [] [] t108181 = true := by
  dsimp only [t108181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147470_ok]
  decide +kernel
def t108180 : CertTree := (.advance 0 3 t147469)
theorem t108180_ok : checkTreeNode 11 72 10 [2,5,3,0,1,0,9,6,0,4] [] [] t108180 = true := by
  dsimp only [t108180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147469_ok]
  decide +kernel
def t108179 : CertTree := (.conflictDup 0 3 4 6)
theorem t108179_ok : checkTreeNode 11 72 10 [2,5,3,0,1,9,0,6,0,4] [] [] t108179 = true := by
  decide +kernel
def t108178 : CertTree := (.conflictDup 0 3 3 5)
theorem t108178_ok : checkTreeNode 11 72 10 [2,5,3,9,1,0,0,6,0,4] [] [] t108178 = true := by
  decide +kernel
def t108177 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t108177_ok : checkTreeNode 11 72 10 [2,5,3,0,1,0,0,6,0,4] [9] [] t108177 = true := by
  decide +kernel
def t108176 : CertTree := (.advance 0 3 t147468)
theorem t108176_ok : checkTreeNode 11 72 10 [2,5,3,0,1,0,6,0,9,4] [] [] t108176 = true := by
  dsimp only [t108176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147468_ok]
  decide +kernel
def t108175 : CertTree := (.advance 0 3 t147467)
theorem t108175_ok : checkTreeNode 11 72 10 [2,5,3,0,1,0,6,9,0,4] [] [] t108175 = true := by
  dsimp only [t108175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147467_ok]
  decide +kernel
def t108174 : CertTree := (.conflictDup 0 3 4 6)
theorem t108174_ok : checkTreeNode 11 72 10 [2,5,3,0,1,9,6,0,0,4] [] [] t108174 = true := by
  decide +kernel
def t108173 : CertTree := (.conflictDup 0 3 3 5)
theorem t108173_ok : checkTreeNode 11 72 10 [2,5,3,9,1,0,6,0,0,4] [] [] t108173 = true := by
  decide +kernel
def t108172 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t108172_ok : checkTreeNode 11 72 10 [2,5,3,0,1,0,6,0,0,4] [9] [] t108172 = true := by
  decide +kernel
def t68710 : CertTree := (.advance 8 10 t108221)
theorem t68710_ok : checkTreeNode 11 72 9 [2,0,3,0,1,7,0,6,5,4] [] [] t68710 = true := by
  dsimp only [t68710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108221_ok]
  decide +kernel
def t68709 : CertTree := (.advance 8 10 t108220)
theorem t68709_ok : checkTreeNode 11 72 9 [2,0,3,0,1,7,6,0,5,4] [] [] t68709 = true := by
  dsimp only [t68709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108220_ok]
  decide +kernel
def t68708 : CertTree := (.advance 8 10 t108219)
theorem t68708_ok : checkTreeNode 11 72 9 [2,0,3,0,1,6,0,8,5,4] [] [] t68708 = true := by
  dsimp only [t68708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108219_ok]
  decide +kernel
def t68707 : CertTree := (.advance 8 10 t108218)
theorem t68707_ok : checkTreeNode 11 72 9 [2,0,3,0,1,6,8,0,5,4] [] [] t68707 = true := by
  dsimp only [t68707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108218_ok]
  decide +kernel
def t68706 : CertTree := (.conflictDup 3 5 8 10)
theorem t68706_ok : checkTreeNode 11 72 9 [2,0,3,8,1,6,0,0,5,4] [] [] t68706 = true := by
  decide +kernel
def t68705 : CertTree := (.advance 8 10 t108217)
theorem t68705_ok : checkTreeNode 11 72 9 [2,8,3,0,1,6,0,0,5,4] [] [] t68705 = true := by
  dsimp only [t68705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108217_ok]
  decide +kernel
def t68704 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68704_ok : checkTreeNode 11 72 9 [2,0,3,0,1,6,0,0,5,4] [8] [] t68704 = true := by
  decide +kernel
def t68703 : CertTree := (.branch false t108213 [(1,t108214),(3,t108215),(6,t108216)])
theorem t68703_ok : checkTreeNode 11 72 9 [2,0,3,0,1,7,0,5,6,4] [] [] t68703 = true := by
  dsimp only [t68703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108213_ok,t108214_ok,t108215_ok,t108216_ok]
  decide +kernel
def t68702 : CertTree := (.conflictDup 0 3 8 10)
theorem t68702_ok : checkTreeNode 11 72 9 [2,7,3,0,1,0,6,5,8,4] [] [] t68702 = true := by
  decide +kernel
def t68701 : CertTree := (.conflictDup 0 2 4 6)
theorem t68701_ok : checkTreeNode 11 72 9 [2,7,3,0,1,8,6,5,0,4] [] [] t68701 = true := by
  decide +kernel
def t68700 : CertTree := (.conflictDup 2 4 6 8)
theorem t68700_ok : checkTreeNode 11 72 9 [2,7,3,8,1,0,6,5,0,4] [] [] t68700 = true := by
  decide +kernel
def t68699 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t68699_ok : checkTreeNode 11 72 9 [2,7,3,0,1,0,6,5,0,4] [8] [] t68699 = true := by
  decide +kernel
def t68698 : CertTree := (.branch false t108209 [(1,t108210),(3,t108211),(6,t108212)])
theorem t68698_ok : checkTreeNode 11 72 9 [2,0,3,0,1,6,0,5,8,4] [] [] t68698 = true := by
  dsimp only [t68698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108209_ok,t108210_ok,t108211_ok,t108212_ok]
  decide +kernel
def t68697 : CertTree := (.dual 10002 [(625,p 0x54a4a0524e29261492911c83162882),(938,p 0x2a525014840e1882)] [])
theorem t68697_ok : checkTreeNode 11 72 9 [2,0,3,0,1,6,8,5,0,4] [] [] t68697 = true := by
  decide +kernel
def t68696 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t68696_ok : checkTreeNode 11 72 9 [2,0,3,8,1,6,0,5,0,4] [] [] t68696 = true := by
  decide +kernel
def t68695 : CertTree := (.branch false t108205 [(3,t108206),(6,t108207),(8,t108208)])
theorem t68695_ok : checkTreeNode 11 72 9 [2,8,3,0,1,6,0,5,0,4] [] [] t68695 = true := by
  dsimp only [t68695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108205_ok,t108206_ok,t108207_ok,t108208_ok]
  decide +kernel
def t68694 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t68694_ok : checkTreeNode 11 72 9 [2,0,3,0,1,6,0,5,0,4] [8] [] t68694 = true := by
  decide +kernel
def t68693 : CertTree := (.advance 1 3 t108204)
theorem t68693_ok : checkTreeNode 11 72 9 [2,6,3,0,1,0,7,5,0,4] [] [] t68693 = true := by
  dsimp only [t68693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108204_ok]
  decide +kernel
def t68692 : CertTree := (.branch false t108200 [(1,t108201),(3,t108202),(7,t108203)])
theorem t68692_ok : checkTreeNode 11 72 9 [2,0,3,0,1,7,5,0,6,4] [] [] t68692 = true := by
  dsimp only [t68692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108200_ok,t108201_ok,t108202_ok,t108203_ok]
  decide +kernel
def t68691 : CertTree := (.conflictDup 0 3 8 10)
theorem t68691_ok : checkTreeNode 11 72 9 [2,7,3,0,1,0,5,6,8,4] [] [] t68691 = true := by
  decide +kernel
def t68690 : CertTree := (.conflictDup 0 2 4 6)
theorem t68690_ok : checkTreeNode 11 72 9 [2,7,3,0,1,8,5,6,0,4] [] [] t68690 = true := by
  decide +kernel
def t68689 : CertTree := (.conflictDup 2 4 6 8)
theorem t68689_ok : checkTreeNode 11 72 9 [2,7,3,8,1,0,5,6,0,4] [] [] t68689 = true := by
  decide +kernel
def t68688 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t68688_ok : checkTreeNode 11 72 9 [2,7,3,0,1,0,5,6,0,4] [8] [] t68688 = true := by
  decide +kernel
def t68687 : CertTree := (.advance 1 3 t108199)
theorem t68687_ok : checkTreeNode 11 72 9 [2,6,3,0,1,0,5,7,0,4] [] [] t68687 = true := by
  dsimp only [t68687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108199_ok]
  decide +kernel
def t68686 : CertTree := (.branch false t108195 [(1,t108196),(3,t108197),(6,t108198)])
theorem t68686_ok : checkTreeNode 11 72 9 [2,0,3,0,1,5,0,8,7,4] [] [] t68686 = true := by
  dsimp only [t68686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108195_ok,t108196_ok,t108197_ok,t108198_ok]
  decide +kernel
def t68685 : CertTree := (.branch false t108191 [(1,t108192),(3,t108193),(7,t108194)])
theorem t68685_ok : checkTreeNode 11 72 9 [2,0,3,0,1,5,8,0,7,4] [] [] t68685 = true := by
  dsimp only [t68685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108191_ok,t108192_ok,t108193_ok,t108194_ok]
  decide +kernel
def t68684 : CertTree := (.conflictDup 2 4 8 10)
theorem t68684_ok : checkTreeNode 11 72 9 [2,0,3,8,1,5,0,0,7,4] [] [] t68684 = true := by
  decide +kernel
def t68683 : CertTree := (.conflictDup 1 3 8 10)
theorem t68683_ok : checkTreeNode 11 72 9 [2,8,3,0,1,5,0,0,7,4] [] [] t68683 = true := by
  decide +kernel
def t68682 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68682_ok : checkTreeNode 11 72 9 [2,0,3,0,1,5,0,0,7,4] [8] [] t68682 = true := by
  decide +kernel
def t68681 : CertTree := (.branch false t108187 [(1,t108188),(3,t108189),(6,t108190)])
theorem t68681_ok : checkTreeNode 11 72 9 [2,0,3,0,1,5,0,7,8,4] [] [] t68681 = true := by
  dsimp only [t68681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108187_ok,t108188_ok,t108189_ok,t108190_ok]
  decide +kernel
def t68680 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t68680_ok : checkTreeNode 11 72 9 [2,0,3,0,1,5,8,7,0,4] [] [] t68680 = true := by
  decide +kernel
def t68679 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t68679_ok : checkTreeNode 11 72 9 [2,0,3,8,1,5,0,7,0,4] [] [] t68679 = true := by
  decide +kernel
def t68678 : CertTree := (.branch false t108183 [(3,t108184),(6,t108185),(8,t108186)])
theorem t68678_ok : checkTreeNode 11 72 9 [2,8,3,0,1,5,0,7,0,4] [] [] t68678 = true := by
  dsimp only [t68678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108183_ok,t108184_ok,t108185_ok,t108186_ok]
  decide +kernel
def t68677 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t68677_ok : checkTreeNode 11 72 9 [2,0,3,0,1,5,0,7,0,4] [8] [] t68677 = true := by
  decide +kernel
def t68676 : CertTree := (.conflictDup 0 3 8 10)
theorem t68676_ok : checkTreeNode 11 72 9 [2,7,3,0,1,5,0,0,8,4] [] [] t68676 = true := by
  decide +kernel
def t68675 : CertTree := (.advance 0 2 t108182)
theorem t68675_ok : checkTreeNode 11 72 9 [2,7,3,0,1,5,0,8,0,4] [] [] t68675 = true := by
  dsimp only [t68675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108182_ok]
  decide +kernel
def t68674 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t68674_ok : checkTreeNode 11 72 9 [2,7,3,0,1,5,8,0,0,4] [] [] t68674 = true := by
  decide +kernel
def t68673 : CertTree := (.conflictDup 0 2 3 5)
theorem t68673_ok : checkTreeNode 11 72 9 [2,7,3,8,1,5,0,0,0,4] [] [] t68673 = true := by
  decide +kernel
def t68672 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t68672_ok : checkTreeNode 11 72 9 [2,7,3,0,1,5,0,0,0,4] [8] [] t68672 = true := by
  decide +kernel
def t68671 : CertTree := (.branch false t108177 [(3,t108178),(5,t108179),(6,t108180),(8,t108181)])
theorem t68671_ok : checkTreeNode 11 72 9 [2,5,3,0,1,0,0,6,0,4] [] [] t68671 = true := by
  dsimp only [t68671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108177_ok,t108178_ok,t108179_ok,t108180_ok,t108181_ok]
  decide +kernel
def t68670 : CertTree := (.branch false t108172 [(3,t108173),(5,t108174),(7,t108175),(8,t108176)])
theorem t68670_ok : checkTreeNode 11 72 9 [2,5,3,0,1,0,6,0,0,4] [] [] t68670 = true := by
  dsimp only [t68670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108172_ok,t108173_ok,t108174_ok,t108175_ok,t108176_ok]
  decide +kernel
def t37043 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37043_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,7,6,5,4] [] [] t37043 = true := by
  decide +kernel
def t37042 : CertTree := (.advance 4 6 t68710)
theorem t37042_ok : checkTreeNode 11 72 8 [2,0,3,0,1,7,0,6,5,4] [] [] t37042 = true := by
  dsimp only [t37042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68710_ok]
  decide +kernel
def t37041 : CertTree := (.conflictDup 2 5 7 9)
theorem t37041_ok : checkTreeNode 11 72 8 [2,0,3,7,1,0,0,6,5,4] [] [] t37041 = true := by
  decide +kernel
def t37040 : CertTree := (.conflictDup 0 2 8 10)
theorem t37040_ok : checkTreeNode 11 72 8 [2,7,3,0,1,0,0,6,5,4] [] [] t37040 = true := by
  decide +kernel
def t37039 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37039_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,0,6,5,4] [7] [] t37039 = true := by
  decide +kernel
def t37038 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37038_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,6,7,5,4] [] [] t37038 = true := by
  decide +kernel
def t37037 : CertTree := (.advance 4 6 t68709)
theorem t37037_ok : checkTreeNode 11 72 8 [2,0,3,0,1,7,6,0,5,4] [] [] t37037 = true := by
  dsimp only [t37037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68709_ok]
  decide +kernel
def t37036 : CertTree := (.dual 10002 [(313,p 0x2a520e548314398818c3162882),(937,p 0x2a520e3c7314398818c3162882)] [])
theorem t37036_ok : checkTreeNode 11 72 8 [2,0,3,7,1,0,6,0,5,4] [] [] t37036 = true := by
  decide +kernel
def t37035 : CertTree := (.conflictDup 0 2 8 10)
theorem t37035_ok : checkTreeNode 11 72 8 [2,7,3,0,1,0,6,0,5,4] [] [] t37035 = true := by
  decide +kernel
def t37034 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37034_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,6,0,5,4] [7] [] t37034 = true := by
  decide +kernel
def t37033 : CertTree := (.branch false t68704 [(1,t68705),(3,t68706),(6,t68707),(7,t68708)])
theorem t37033_ok : checkTreeNode 11 72 8 [2,0,3,0,1,6,0,0,5,4] [] [] t37033 = true := by
  dsimp only [t37033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68704_ok,t68705_ok,t68706_ok,t68707_ok,t68708_ok]
  decide +kernel
def t37032 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37032_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,7,5,6,4] [] [] t37032 = true := by
  decide +kernel
def t37031 : CertTree := (.advance 4 6 t68703)
theorem t37031_ok : checkTreeNode 11 72 8 [2,0,3,0,1,7,0,5,6,4] [] [] t37031 = true := by
  dsimp only [t37031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68703_ok]
  decide +kernel
def t37030 : CertTree := (.conflictDup 2 4 8 10)
theorem t37030_ok : checkTreeNode 11 72 8 [2,0,3,7,1,0,0,5,6,4] [] [] t37030 = true := by
  decide +kernel
def t37029 : CertTree := (.conflictDup 1 3 8 10)
theorem t37029_ok : checkTreeNode 11 72 8 [2,7,3,0,1,0,0,5,6,4] [] [] t37029 = true := by
  decide +kernel
def t37028 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37028_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,0,5,6,4] [7] [] t37028 = true := by
  decide +kernel
def t37027 : CertTree := (.conflictDup 6 8 8 10)
theorem t37027_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,6,5,7,4] [] [] t37027 = true := by
  decide +kernel
def t37026 : CertTree := (.dual 10005 [(556,p 0x54a4a0524e292614928f18831a3082),(555,p 0x2a525018840e1882),(556,p 0x2a525014840e1882)] [])
theorem t37026_ok : checkTreeNode 11 72 8 [2,0,3,0,1,7,6,5,0,4] [] [] t37026 = true := by
  decide +kernel
def t37025 : CertTree := (.conflictDup 2 5 6 8)
theorem t37025_ok : checkTreeNode 11 72 8 [2,0,3,7,1,0,6,5,0,4] [] [] t37025 = true := by
  decide +kernel
def t37024 : CertTree := (.branch false t68699 [(3,t68700),(5,t68701),(8,t68702)])
theorem t37024_ok : checkTreeNode 11 72 8 [2,7,3,0,1,0,6,5,0,4] [] [] t37024 = true := by
  dsimp only [t37024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68699_ok,t68700_ok,t68701_ok,t68702_ok]
  decide +kernel
def t37023 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t37023_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,6,5,0,4] [7] [] t37023 = true := by
  decide +kernel
def t37022 : CertTree := (.branch false t68694 [(1,t68695),(3,t68696),(6,t68697),(8,t68698)])
theorem t37022_ok : checkTreeNode 11 72 8 [2,0,3,0,1,6,0,5,0,4] [] [] t37022 = true := by
  dsimp only [t37022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68694_ok,t68695_ok,t68696_ok,t68697_ok,t68698_ok]
  decide +kernel
def t37021 : CertTree := (.conflictDup 0 3 8 10)
theorem t37021_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,0,5,7,4] [] [] t37021 = true := by
  decide +kernel
def t37020 : CertTree := (.advance 0 2 t68693)
theorem t37020_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,7,5,0,4] [] [] t37020 = true := by
  dsimp only [t37020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68693_ok]
  decide +kernel
def t37019 : CertTree := (.conflictDup 0 2 4 6)
theorem t37019_ok : checkTreeNode 11 72 8 [2,6,3,0,1,7,0,5,0,4] [] [] t37019 = true := by
  decide +kernel
def t37018 : CertTree := (.conflictDup 0 2 3 5)
theorem t37018_ok : checkTreeNode 11 72 8 [2,6,3,7,1,0,0,5,0,4] [] [] t37018 = true := by
  decide +kernel
def t37017 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t37017_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,0,5,0,4] [7] [] t37017 = true := by
  decide +kernel
def t37016 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37016_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,5,7,6,4] [] [] t37016 = true := by
  decide +kernel
def t37015 : CertTree := (.advance 4 6 t68692)
theorem t37015_ok : checkTreeNode 11 72 8 [2,0,3,0,1,7,5,0,6,4] [] [] t37015 = true := by
  dsimp only [t37015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68692_ok]
  decide +kernel
def t37014 : CertTree := (.conflictDup 2 4 8 10)
theorem t37014_ok : checkTreeNode 11 72 8 [2,0,3,7,1,0,5,0,6,4] [] [] t37014 = true := by
  decide +kernel
def t37013 : CertTree := (.conflictDup 1 3 8 10)
theorem t37013_ok : checkTreeNode 11 72 8 [2,7,3,0,1,0,5,0,6,4] [] [] t37013 = true := by
  decide +kernel
def t37012 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37012_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,5,0,6,4] [7] [] t37012 = true := by
  decide +kernel
def t37011 : CertTree := (.conflictDup 6 8 8 10)
theorem t37011_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,5,6,7,4] [] [] t37011 = true := by
  decide +kernel
def t37010 : CertTree := (.dual 9996 [(616,p 0x54a4a0524e292614928f1c831a3082),(274,p 0x15292812938d14830e1882),(685,p 0x29290e1882)] [])
theorem t37010_ok : checkTreeNode 11 72 8 [2,0,3,0,1,7,5,6,0,4] [] [] t37010 = true := by
  decide +kernel
def t37009 : CertTree := (.conflictDup 2 5 6 8)
theorem t37009_ok : checkTreeNode 11 72 8 [2,0,3,7,1,0,5,6,0,4] [] [] t37009 = true := by
  decide +kernel
def t37008 : CertTree := (.branch false t68688 [(3,t68689),(5,t68690),(8,t68691)])
theorem t37008_ok : checkTreeNode 11 72 8 [2,7,3,0,1,0,5,6,0,4] [] [] t37008 = true := by
  dsimp only [t37008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68688_ok,t68689_ok,t68690_ok,t68691_ok]
  decide +kernel
def t37007 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t37007_ok : checkTreeNode 11 72 8 [2,0,3,0,1,0,5,6,0,4] [7] [] t37007 = true := by
  decide +kernel
def t37006 : CertTree := (.conflictDup 0 3 8 10)
theorem t37006_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,5,0,7,4] [] [] t37006 = true := by
  decide +kernel
def t37005 : CertTree := (.advance 0 2 t68687)
theorem t37005_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,5,7,0,4] [] [] t37005 = true := by
  dsimp only [t37005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68687_ok]
  decide +kernel
def t37004 : CertTree := (.conflictDup 0 2 4 6)
theorem t37004_ok : checkTreeNode 11 72 8 [2,6,3,0,1,7,5,0,0,4] [] [] t37004 = true := by
  decide +kernel
def t37003 : CertTree := (.conflictDup 0 2 3 5)
theorem t37003_ok : checkTreeNode 11 72 8 [2,6,3,7,1,0,5,0,0,4] [] [] t37003 = true := by
  decide +kernel
def t37002 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t37002_ok : checkTreeNode 11 72 8 [2,6,3,0,1,0,5,0,0,4] [7] [] t37002 = true := by
  decide +kernel
def t37001 : CertTree := (.branch false t68682 [(1,t68683),(3,t68684),(6,t68685),(7,t68686)])
theorem t37001_ok : checkTreeNode 11 72 8 [2,0,3,0,1,5,0,0,7,4] [] [] t37001 = true := by
  dsimp only [t37001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68682_ok,t68683_ok,t68684_ok,t68685_ok,t68686_ok]
  decide +kernel
def t37000 : CertTree := (.branch false t68677 [(1,t68678),(3,t68679),(6,t68680),(8,t68681)])
theorem t37000_ok : checkTreeNode 11 72 8 [2,0,3,0,1,5,0,7,0,4] [] [] t37000 = true := by
  dsimp only [t37000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68677_ok,t68678_ok,t68679_ok,t68680_ok,t68681_ok]
  decide +kernel
def t36999 : CertTree := (.dual 9996 [(616,p 0xaaa520e290614828f1c831a3082),(274,p 0xaaa4a0e210610828d14830e1882),(685,p 0x1521080e1882)] [])
theorem t36999_ok : checkTreeNode 11 72 8 [2,0,3,0,1,5,7,0,0,4] [] [] t36999 = true := by
  decide +kernel
def t36998 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t36998_ok : checkTreeNode 11 72 8 [2,0,3,7,1,5,0,0,0,4] [] [] t36998 = true := by
  decide +kernel
def t36997 : CertTree := (.branch false t68672 [(3,t68673),(6,t68674),(7,t68675),(8,t68676)])
theorem t36997_ok : checkTreeNode 11 72 8 [2,7,3,0,1,5,0,0,0,4] [] [] t36997 = true := by
  dsimp only [t36997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68672_ok,t68673_ok,t68674_ok,t68675_ok,t68676_ok]
  decide +kernel
def t36996 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t36996_ok : checkTreeNode 11 72 8 [2,0,3,0,1,5,0,0,0,4] [7] [] t36996 = true := by
  decide +kernel
def t36995 : CertTree := (.advance 1 3 t68671)
theorem t36995_ok : checkTreeNode 11 72 8 [2,5,3,0,1,0,0,6,0,4] [] [] t36995 = true := by
  dsimp only [t36995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68671_ok]
  decide +kernel
def t36994 : CertTree := (.advance 1 3 t68670)
theorem t36994_ok : checkTreeNode 11 72 8 [2,5,3,0,1,0,6,0,0,4] [] [] t36994 = true := by
  dsimp only [t36994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68670_ok]
  decide +kernel
def t17271 : CertTree := (.branch false t37039 [(1,t37040),(3,t37041),(5,t37042),(6,t37043)])
theorem t17271_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,0,6,5,4] [] [] t17271 = true := by
  dsimp only [t17271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37039_ok,t37040_ok,t37041_ok,t37042_ok,t37043_ok]
  decide +kernel
def t17270 : CertTree := (.branch false t37034 [(1,t37035),(3,t37036),(5,t37037),(7,t37038)])
theorem t17270_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,6,0,5,4] [] [] t17270 = true := by
  dsimp only [t17270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37034_ok,t37035_ok,t37036_ok,t37037_ok,t37038_ok]
  decide +kernel
def t17269 : CertTree := (.advance 4 6 t37033)
theorem t17269_ok : checkTreeNode 11 72 7 [2,0,3,0,1,6,0,0,5,4] [] [] t17269 = true := by
  dsimp only [t17269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37033_ok]
  decide +kernel
def t17268 : CertTree := (.conflictDup 2 4 8 10)
theorem t17268_ok : checkTreeNode 11 72 7 [2,0,3,6,1,0,0,0,5,4] [] [] t17268 = true := by
  decide +kernel
def t17267 : CertTree := (.conflictDup 1 3 8 10)
theorem t17267_ok : checkTreeNode 11 72 7 [2,6,3,0,1,0,0,0,5,4] [] [] t17267 = true := by
  decide +kernel
def t17266 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17266_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,0,0,5,4] [6] [] t17266 = true := by
  decide +kernel
def t17265 : CertTree := (.branch false t37028 [(1,t37029),(3,t37030),(5,t37031),(6,t37032)])
theorem t17265_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,0,5,6,4] [] [] t17265 = true := by
  dsimp only [t17265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37028_ok,t37029_ok,t37030_ok,t37031_ok,t37032_ok]
  decide +kernel
def t17264 : CertTree := (.branch false t37023 [(1,t37024),(3,t37025),(5,t37026),(8,t37027)])
theorem t17264_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,6,5,0,4] [] [] t17264 = true := by
  dsimp only [t17264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37023_ok,t37024_ok,t37025_ok,t37026_ok,t37027_ok]
  decide +kernel
def t17263 : CertTree := (.advance 4 6 t37022)
theorem t17263_ok : checkTreeNode 11 72 7 [2,0,3,0,1,6,0,5,0,4] [] [] t17263 = true := by
  dsimp only [t17263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37022_ok]
  decide +kernel
def t17262 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t17262_ok : checkTreeNode 11 72 7 [2,0,3,6,1,0,0,5,0,4] [] [] t17262 = true := by
  decide +kernel
def t17261 : CertTree := (.branch false t37017 [(3,t37018),(5,t37019),(6,t37020),(8,t37021)])
theorem t17261_ok : checkTreeNode 11 72 7 [2,6,3,0,1,0,0,5,0,4] [] [] t17261 = true := by
  dsimp only [t17261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37017_ok,t37018_ok,t37019_ok,t37020_ok,t37021_ok]
  decide +kernel
def t17260 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t17260_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,0,5,0,4] [6] [] t17260 = true := by
  decide +kernel
def t17259 : CertTree := (.branch false t37012 [(1,t37013),(3,t37014),(5,t37015),(7,t37016)])
theorem t17259_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,5,0,6,4] [] [] t17259 = true := by
  dsimp only [t17259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37012_ok,t37013_ok,t37014_ok,t37015_ok,t37016_ok]
  decide +kernel
def t17258 : CertTree := (.branch false t37007 [(1,t37008),(3,t37009),(5,t37010),(8,t37011)])
theorem t17258_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,5,6,0,4] [] [] t17258 = true := by
  dsimp only [t17258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37007_ok,t37008_ok,t37009_ok,t37010_ok,t37011_ok]
  decide +kernel
def t17257 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1882),(385,p 0x5252)] [])
theorem t17257_ok : checkTreeNode 11 72 7 [2,0,3,0,1,6,5,0,0,4] [] [] t17257 = true := by
  decide +kernel
def t17256 : CertTree := (.dual 9998 [(690,p 0xaaa520e4c8314418818c3162882),(344,p 0x555290722398a1cc4162882),(690,p 0x1321080a1082),(345,p 0x94a41084)] [])
theorem t17256_ok : checkTreeNode 11 72 7 [2,0,3,6,1,0,5,0,0,4] [] [] t17256 = true := by
  decide +kernel
def t17255 : CertTree := (.branch false t37002 [(3,t37003),(5,t37004),(7,t37005),(8,t37006)])
theorem t17255_ok : checkTreeNode 11 72 7 [2,6,3,0,1,0,5,0,0,4] [] [] t17255 = true := by
  dsimp only [t17255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37002_ok,t37003_ok,t37004_ok,t37005_ok,t37006_ok]
  decide +kernel
def t17254 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17254_ok : checkTreeNode 11 72 7 [2,0,3,0,1,0,5,0,0,4] [6] [] t17254 = true := by
  decide +kernel
def t17253 : CertTree := (.branch false t36996 [(1,t36997),(3,t36998),(6,t36999),(7,t37000),(8,t37001)])
theorem t17253_ok : checkTreeNode 11 72 7 [2,0,3,0,1,5,0,0,0,4] [] [] t17253 = true := by
  dsimp only [t17253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36996_ok,t36997_ok,t36998_ok,t36999_ok,t37000_ok,t37001_ok]
  decide +kernel
def t17252 : CertTree := (.conflictDup 0 3 8 10)
theorem t17252_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,0,0,6,4] [] [] t17252 = true := by
  decide +kernel
def t17251 : CertTree := (.advance 0 2 t36995)
theorem t17251_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,0,6,0,4] [] [] t17251 = true := by
  dsimp only [t17251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36995_ok]
  decide +kernel
def t17250 : CertTree := (.advance 0 2 t36994)
theorem t17250_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,6,0,0,4] [] [] t17250 = true := by
  dsimp only [t17250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36994_ok]
  decide +kernel
def t17249 : CertTree := (.conflictDup 0 2 4 6)
theorem t17249_ok : checkTreeNode 11 72 7 [2,5,3,0,1,6,0,0,0,4] [] [] t17249 = true := by
  decide +kernel
def t17248 : CertTree := (.conflictDup 0 2 3 5)
theorem t17248_ok : checkTreeNode 11 72 7 [2,5,3,6,1,0,0,0,0,4] [] [] t17248 = true := by
  decide +kernel
def t17247 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t17247_ok : checkTreeNode 11 72 7 [2,5,3,0,1,0,0,0,0,4] [6] [] t17247 = true := by
  decide +kernel
def t6093 : CertTree := (.branch false t17266 [(1,t17267),(3,t17268),(5,t17269),(6,t17270),(7,t17271)])
theorem t6093_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,0,0,5,4] [] [] t6093 = true := by
  dsimp only [t6093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17266_ok,t17267_ok,t17268_ok,t17269_ok,t17270_ok,t17271_ok]
  decide +kernel
def t6092 : CertTree := (.branch false t17260 [(1,t17261),(3,t17262),(5,t17263),(6,t17264),(8,t17265)])
theorem t6092_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,0,5,0,4] [] [] t6092 = true := by
  dsimp only [t6092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17260_ok,t17261_ok,t17262_ok,t17263_ok,t17264_ok,t17265_ok]
  decide +kernel
def t6091 : CertTree := (.branch false t17254 [(1,t17255),(3,t17256),(5,t17257),(7,t17258),(8,t17259)])
theorem t6091_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,5,0,0,4] [] [] t6091 = true := by
  dsimp only [t6091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17254_ok,t17255_ok,t17256_ok,t17257_ok,t17258_ok,t17259_ok]
  decide +kernel
def t6090 : CertTree := (.advance 4 6 t17253)
theorem t6090_ok : checkTreeNode 11 72 6 [2,0,3,0,1,5,0,0,0,4] [] [] t6090 = true := by
  dsimp only [t6090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17253_ok]
  decide +kernel
def t6089 : CertTree := (.dual 5000 [(156,p 0x15555548314398818c3162882),(469,p 0x155553c7314398818c3162882)] [])
theorem t6089_ok : checkTreeNode 11 72 6 [2,0,3,5,1,0,0,0,0,4] [] [] t6089 = true := by
  decide +kernel
def t6088 : CertTree := (.branch false t17247 [(3,t17248),(5,t17249),(6,t17250),(7,t17251),(8,t17252)])
theorem t6088_ok : checkTreeNode 11 72 6 [2,5,3,0,1,0,0,0,0,4] [] [] t6088 = true := by
  dsimp only [t6088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17247_ok,t17248_ok,t17249_ok,t17250_ok,t17251_ok,t17252_ok]
  decide +kernel
def t6087 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t6087_ok : checkTreeNode 11 72 6 [2,0,3,0,1,0,0,0,0,4] [5] [] t6087 = true := by
  decide +kernel
def t1701 : CertTree := (.dual 30 [(1,p 0xaaaa94839520c51e6962882),(2,p 0xaaaa9483911cc51a5922082),(2,p 0x2aa94840f18c51638e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t1701_ok : checkTreeNode 11 72 5 [2,0,0,0,1,0,3,0,0,0] [4] [] t1701 = true := by
  decide +kernel
def t1698 : CertTree := (.branch false t6087 [(1,t6088),(3,t6089),(5,t6090),(6,t6091),(7,t6092),(8,t6093)])
theorem t1698_ok : checkTreeNode 11 72 5 [2,0,3,0,1,0,0,0,0,4] [] [] t1698 = true := by
  dsimp only [t1698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6087_ok,t6088_ok,t6089_ok,t6090_ok,t6091_ok,t6092_ok,t6093_ok]
  decide +kernel
end Pure11L72
