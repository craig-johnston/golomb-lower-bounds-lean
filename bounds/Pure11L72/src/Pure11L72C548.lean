import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229402 : CertTree := (.conflictDup 1 3 7 10)
theorem t229402_ok : checkTreeNode 11 72 17 [2,1,16,9,5,10,8,4,7,6] [] [] t229402 = true := by
  decide +kernel
def t229401 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229401_ok : checkTreeNode 11 72 17 [2,1,0,9,5,10,8,4,7,6] [16] [] t229401 = true := by
  decide +kernel
def t227505 : CertTree := (.branch false t229401 [(2,t229402)])
theorem t227505_ok : checkTreeNode 11 72 16 [2,1,0,9,5,10,8,4,7,6] [] [] t227505 = true := by
  dsimp only [t227505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229401_ok,t229402_ok]
  decide +kernel
def t227504 : CertTree := (.conflictDup 0 5 6 9)
theorem t227504_ok : checkTreeNode 11 72 16 [2,1,8,13,5,7,15,4,10,6] [] [] t227504 = true := by
  decide +kernel
def t227503 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t227503_ok : checkTreeNode 11 72 16 [2,1,8,13,5,7,0,4,10,6] [15] [] t227503 = true := by
  decide +kernel
def t227502 : CertTree := (.conflictDup 0 3 7 10)
theorem t227502_ok : checkTreeNode 11 72 16 [2,1,15,7,5,11,9,4,6,8] [] [] t227502 = true := by
  decide +kernel
def t227501 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227501_ok : checkTreeNode 11 72 16 [2,1,0,7,5,11,9,4,6,8] [15] [] t227501 = true := by
  decide +kernel
def t223924 : CertTree := (.advance 4 6 t227505)
theorem t223924_ok : checkTreeNode 11 72 15 [2,1,0,9,5,10,8,4,7,6] [] [] t223924 = true := by
  dsimp only [t223924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227505_ok]
  decide +kernel
def t223923 : CertTree := (.branch false t227503 [(6,t227504)])
theorem t223923_ok : checkTreeNode 11 72 15 [2,1,8,13,5,7,0,4,10,6] [] [] t223923 = true := by
  dsimp only [t223923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227503_ok,t227504_ok]
  decide +kernel
def t223922 : CertTree := (.branch false t227501 [(2,t227502)])
theorem t223922_ok : checkTreeNode 11 72 15 [2,1,0,7,5,11,9,4,6,8] [] [] t223922 = true := by
  dsimp only [t223922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227501_ok,t227502_ok]
  decide +kernel
def t215465 : CertTree := (.advance 3 5 t223924)
theorem t215465_ok : checkTreeNode 11 72 14 [2,1,0,9,5,10,8,4,7,6] [] [] t215465 = true := by
  dsimp only [t215465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223924_ok]
  decide +kernel
def t215464 : CertTree := (.conflictDup 5 7 7 10)
theorem t215464_ok : checkTreeNode 11 72 14 [2,1,8,0,5,7,13,4,10,6] [] [] t215464 = true := by
  decide +kernel
def t215463 : CertTree := (.advance 7 9 t223923)
theorem t215463_ok : checkTreeNode 11 72 14 [2,1,8,13,5,7,0,4,10,6] [] [] t215463 = true := by
  dsimp only [t215463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223923_ok]
  decide +kernel
def t215462 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t215462_ok : checkTreeNode 11 72 14 [2,1,8,0,5,7,0,4,10,6] [13] [] t215462 = true := by
  decide +kernel
def t215461 : CertTree := (.conflictDup 5 7 7 9)
theorem t215461_ok : checkTreeNode 11 72 14 [2,1,8,0,5,7,10,4,13,6] [] [] t215461 = true := by
  decide +kernel
def t215460 : CertTree := (.conflictDup 2 4 5 8)
theorem t215460_ok : checkTreeNode 11 72 14 [2,1,8,13,5,7,10,4,0,6] [] [] t215460 = true := by
  decide +kernel
def t215459 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t215459_ok : checkTreeNode 11 72 14 [2,1,8,0,5,7,10,4,0,6] [13] [] t215459 = true := by
  decide +kernel
def t215458 : CertTree := (.conflictDup 3 5 8 10)
theorem t215458_ok : checkTreeNode 11 72 14 [2,1,7,13,5,9,11,4,12,6] [] [] t215458 = true := by
  decide +kernel
def t215457 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t215457_ok : checkTreeNode 11 72 14 [2,1,7,0,5,9,11,4,12,6] [13] [] t215457 = true := by
  decide +kernel
def t215456 : CertTree := (.advance 8 10 t223922)
theorem t215456_ok : checkTreeNode 11 72 14 [2,1,0,7,5,11,9,4,6,8] [] [] t215456 = true := by
  dsimp only [t215456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223922_ok]
  decide +kernel
def t198128 : CertTree := (.advance 8 10 t215465)
theorem t198128_ok : checkTreeNode 11 72 13 [2,1,0,9,5,10,8,4,7,6] [] [] t198128 = true := by
  dsimp only [t198128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215465_ok]
  decide +kernel
def t198127 : CertTree := (.branch false t215462 [(3,t215463),(6,t215464)])
theorem t198127_ok : checkTreeNode 11 72 13 [2,1,8,0,5,7,0,4,10,6] [] [] t198127 = true := by
  dsimp only [t198127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215462_ok,t215463_ok,t215464_ok]
  decide +kernel
def t198126 : CertTree := (.branch false t215459 [(3,t215460),(8,t215461)])
theorem t198126_ok : checkTreeNode 11 72 13 [2,1,8,0,5,7,10,4,0,6] [] [] t198126 = true := by
  dsimp only [t198126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215459_ok,t215460_ok,t215461_ok]
  decide +kernel
def t198125 : CertTree := (.conflictDup 4 6 6 8)
theorem t198125_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,12,4,9,6] [] [] t198125 = true := by
  decide +kernel
def t198124 : CertTree := (.conflictDup 2 4 7 10)
theorem t198124_ok : checkTreeNode 11 72 13 [2,1,7,12,5,11,0,4,9,6] [] [] t198124 = true := by
  decide +kernel
def t198123 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t198123_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,0,4,9,6] [12] [] t198123 = true := by
  decide +kernel
def t198122 : CertTree := (.conflictDup 4 6 8 10)
theorem t198122_ok : checkTreeNode 11 72 13 [2,1,7,0,5,12,9,4,11,6] [] [] t198122 = true := by
  decide +kernel
def t198121 : CertTree := (.conflictDup 3 5 8 10)
theorem t198121_ok : checkTreeNode 11 72 13 [2,1,7,12,5,0,9,4,11,6] [] [] t198121 = true := by
  decide +kernel
def t198120 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t198120_ok : checkTreeNode 11 72 13 [2,1,7,0,5,0,9,4,11,6] [12] [] t198120 = true := by
  decide +kernel
def t198119 : CertTree := (.conflictDup 4 6 7 9)
theorem t198119_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,9,4,12,6] [] [] t198119 = true := by
  decide +kernel
def t198118 : CertTree := (.conflictDup 2 5 5 8)
theorem t198118_ok : checkTreeNode 11 72 13 [2,1,7,12,5,11,9,4,0,6] [] [] t198118 = true := by
  decide +kernel
def t198117 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198117_ok : checkTreeNode 11 72 13 [2,1,7,0,5,11,9,4,0,6] [12] [] t198117 = true := by
  decide +kernel
def t198116 : CertTree := (.conflictDup 5 7 7 10)
theorem t198116_ok : checkTreeNode 11 72 13 [2,1,7,0,5,9,12,4,11,6] [] [] t198116 = true := by
  decide +kernel
def t198115 : CertTree := (.conflictDup 3 5 8 10)
theorem t198115_ok : checkTreeNode 11 72 13 [2,1,7,12,5,9,0,4,11,6] [] [] t198115 = true := by
  decide +kernel
def t198114 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t198114_ok : checkTreeNode 11 72 13 [2,1,7,0,5,9,0,4,11,6] [12] [] t198114 = true := by
  decide +kernel
def t198113 : CertTree := (.branch false t215457 [(3,t215458)])
theorem t198113_ok : checkTreeNode 11 72 13 [2,1,7,0,5,9,11,4,12,6] [] [] t198113 = true := by
  dsimp only [t198113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215457_ok,t215458_ok]
  decide +kernel
def t198112 : CertTree := (.conflictDup 2 5 5 8)
theorem t198112_ok : checkTreeNode 11 72 13 [2,1,7,12,5,9,11,4,0,6] [] [] t198112 = true := by
  decide +kernel
def t198111 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198111_ok : checkTreeNode 11 72 13 [2,1,7,0,5,9,11,4,0,6] [12] [] t198111 = true := by
  decide +kernel
def t198110 : CertTree := (.advance 6 8 t215456)
theorem t198110_ok : checkTreeNode 11 72 13 [2,1,0,7,5,11,9,4,6,8] [] [] t198110 = true := by
  dsimp only [t198110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215456_ok]
  decide +kernel
def t198109 : CertTree := (.conflictDup 4 6 6 9)
theorem t198109_ok : checkTreeNode 11 72 13 [2,1,0,9,5,12,6,4,7,8] [] [] t198109 = true := by
  decide +kernel
def t198108 : CertTree := (.conflictDup 0 3 8 10)
theorem t198108_ok : checkTreeNode 11 72 13 [2,1,12,9,5,0,6,4,7,8] [] [] t198108 = true := by
  decide +kernel
def t198107 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198107_ok : checkTreeNode 11 72 13 [2,1,0,9,5,0,6,4,7,8] [12] [] t198107 = true := by
  decide +kernel
def t170342 : CertTree := (.advance 6 8 t198128)
theorem t170342_ok : checkTreeNode 11 72 12 [2,1,0,9,5,10,8,4,7,6] [] [] t170342 = true := by
  dsimp only [t170342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198128_ok]
  decide +kernel
def t170341 : CertTree := (.advance 4 6 t198127)
theorem t170341_ok : checkTreeNode 11 72 12 [2,1,8,0,5,7,0,4,10,6] [] [] t170341 = true := by
  dsimp only [t170341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198127_ok]
  decide +kernel
def t170340 : CertTree := (.advance 4 6 t198126)
theorem t170340_ok : checkTreeNode 11 72 12 [2,1,8,0,5,7,10,4,0,6] [] [] t170340 = true := by
  dsimp only [t170340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198126_ok]
  decide +kernel
def t170339 : CertTree := (.conflictDup 6 8 8 10)
theorem t170339_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,11,4,9,6] [] [] t170339 = true := by
  decide +kernel
def t170338 : CertTree := (.branch false t198123 [(3,t198124),(6,t198125)])
theorem t170338_ok : checkTreeNode 11 72 12 [2,1,7,0,5,11,0,4,9,6] [] [] t170338 = true := by
  dsimp only [t170338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198123_ok,t198124_ok,t198125_ok]
  decide +kernel
def t170337 : CertTree := (.conflictDup 1 4 7 10)
theorem t170337_ok : checkTreeNode 11 72 12 [2,1,7,11,5,0,0,4,9,6] [] [] t170337 = true := by
  decide +kernel
def t170336 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t170336_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,0,4,9,6] [11] [] t170336 = true := by
  decide +kernel
def t170335 : CertTree := (.branch false t198120 [(3,t198121),(5,t198122)])
theorem t170335_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,9,4,11,6] [] [] t170335 = true := by
  dsimp only [t170335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198120_ok,t198121_ok,t198122_ok]
  decide +kernel
def t170334 : CertTree := (.branch false t198117 [(3,t198118),(8,t198119)])
theorem t170334_ok : checkTreeNode 11 72 12 [2,1,7,0,5,11,9,4,0,6] [] [] t170334 = true := by
  dsimp only [t170334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198117_ok,t198118_ok,t198119_ok]
  decide +kernel
def t170333 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t170333_ok : checkTreeNode 11 72 12 [2,1,7,11,5,0,9,4,0,6] [] [] t170333 = true := by
  decide +kernel
def t170332 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t170332_ok : checkTreeNode 11 72 12 [2,1,7,0,5,0,9,4,0,6] [11] [] t170332 = true := by
  decide +kernel
def t170331 : CertTree := (.branch false t198114 [(3,t198115),(6,t198116)])
theorem t170331_ok : checkTreeNode 11 72 12 [2,1,7,0,5,9,0,4,11,6] [] [] t170331 = true := by
  dsimp only [t170331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198114_ok,t198115_ok,t198116_ok]
  decide +kernel
def t170330 : CertTree := (.branch false t198111 [(3,t198112),(8,t198113)])
theorem t170330_ok : checkTreeNode 11 72 12 [2,1,7,0,5,9,11,4,0,6] [] [] t170330 = true := by
  dsimp only [t170330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198111_ok,t198112_ok,t198113_ok]
  decide +kernel
def t170329 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(833,p 0x1529281e39cc)] [])
theorem t170329_ok : checkTreeNode 11 72 12 [2,1,7,11,5,9,0,4,0,6] [] [] t170329 = true := by
  decide +kernel
def t170328 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t170328_ok : checkTreeNode 11 72 12 [2,1,7,0,5,9,0,4,0,6] [11] [] t170328 = true := by
  decide +kernel
def t170327 : CertTree := (.conflictDup 3 6 6 10)
theorem t170327_ok : checkTreeNode 11 72 12 [2,1,0,9,5,11,8,4,6,7] [] [] t170327 = true := by
  decide +kernel
def t170326 : CertTree := (.conflictDup 2 5 6 10)
theorem t170326_ok : checkTreeNode 11 72 12 [2,1,11,9,5,0,8,4,6,7] [] [] t170326 = true := by
  decide +kernel
def t170325 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170325_ok : checkTreeNode 11 72 12 [2,1,0,9,5,0,8,4,6,7] [11] [] t170325 = true := by
  decide +kernel
def t170324 : CertTree := (.conflictDup 6 8 8 10)
theorem t170324_ok : checkTreeNode 11 72 12 [2,1,0,8,5,7,11,4,6,9] [] [] t170324 = true := by
  decide +kernel
def t170323 : CertTree := (.conflictDup 2 4 7 10)
theorem t170323_ok : checkTreeNode 11 72 12 [2,1,11,8,5,7,0,4,6,9] [] [] t170323 = true := by
  decide +kernel
def t170322 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170322_ok : checkTreeNode 11 72 12 [2,1,0,8,5,7,0,4,6,9] [11] [] t170322 = true := by
  decide +kernel
def t170321 : CertTree := (.advance 3 5 t198110)
theorem t170321_ok : checkTreeNode 11 72 12 [2,1,0,7,5,11,9,4,6,8] [] [] t170321 = true := by
  dsimp only [t170321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198110_ok]
  decide +kernel
def t170320 : CertTree := (.conflictDup 0 3 8 10)
theorem t170320_ok : checkTreeNode 11 72 12 [2,1,11,7,5,0,9,4,6,8] [] [] t170320 = true := by
  decide +kernel
def t170319 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170319_ok : checkTreeNode 11 72 12 [2,1,0,7,5,0,9,4,6,8] [11] [] t170319 = true := by
  decide +kernel
def t170318 : CertTree := (.conflictDup 6 8 8 10)
theorem t170318_ok : checkTreeNode 11 72 12 [2,1,0,7,5,8,11,4,6,9] [] [] t170318 = true := by
  decide +kernel
def t170317 : CertTree := (.conflictDup 1 4 7 10)
theorem t170317_ok : checkTreeNode 11 72 12 [2,1,11,7,5,8,0,4,6,9] [] [] t170317 = true := by
  decide +kernel
def t170316 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t170316_ok : checkTreeNode 11 72 12 [2,1,0,7,5,8,0,4,6,9] [11] [] t170316 = true := by
  decide +kernel
def t170315 : CertTree := (.conflictDup 3 6 6 10)
theorem t170315_ok : checkTreeNode 11 72 12 [2,1,0,9,5,11,6,4,8,7] [] [] t170315 = true := by
  decide +kernel
def t170314 : CertTree := (.conflictDup 1 3 7 9)
theorem t170314_ok : checkTreeNode 11 72 12 [2,1,11,9,5,0,6,4,8,7] [] [] t170314 = true := by
  decide +kernel
def t170313 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170313_ok : checkTreeNode 11 72 12 [2,1,0,9,5,0,6,4,8,7] [11] [] t170313 = true := by
  decide +kernel
def t170312 : CertTree := (.branch false t198107 [(2,t198108),(5,t198109)])
theorem t170312_ok : checkTreeNode 11 72 12 [2,1,0,9,5,0,6,4,7,8] [] [] t170312 = true := by
  dsimp only [t170312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198107_ok,t198108_ok,t198109_ok]
  decide +kernel
def t134166 : CertTree := (.advance 7 9 t170342)
theorem t134166_ok : checkTreeNode 11 72 11 [2,1,0,9,5,10,8,4,7,6] [] [] t134166 = true := by
  dsimp only [t134166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170342_ok]
  decide +kernel
def t134165 : CertTree := (.conflictDup 0 3 8 10)
theorem t134165_ok : checkTreeNode 11 72 11 [2,1,10,9,5,0,8,4,7,6] [] [] t134165 = true := by
  decide +kernel
def t134164 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134164_ok : checkTreeNode 11 72 11 [2,1,0,9,5,0,8,4,7,6] [10] [] t134164 = true := by
  decide +kernel
def t134163 : CertTree := (.conflictDup 4 7 7 10)
theorem t134163_ok : checkTreeNode 11 72 11 [2,1,0,9,5,8,7,4,10,6] [] [] t134163 = true := by
  decide +kernel
def t134162 : CertTree := (.conflictDup 1 3 6 8)
theorem t134162_ok : checkTreeNode 11 72 11 [2,1,10,9,5,8,7,4,0,6] [] [] t134162 = true := by
  decide +kernel
def t134161 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134161_ok : checkTreeNode 11 72 11 [2,1,0,9,5,8,7,4,0,6] [10] [] t134161 = true := by
  decide +kernel
def t134160 : CertTree := (.conflictDup 5 7 8 10)
theorem t134160_ok : checkTreeNode 11 72 11 [2,1,0,8,5,9,7,4,10,6] [] [] t134160 = true := by
  decide +kernel
def t134159 : CertTree := (.conflictDup 1 3 6 8)
theorem t134159_ok : checkTreeNode 11 72 11 [2,1,10,8,5,9,7,4,0,6] [] [] t134159 = true := by
  decide +kernel
def t134158 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134158_ok : checkTreeNode 11 72 11 [2,1,0,8,5,9,7,4,0,6] [10] [] t134158 = true := by
  decide +kernel
def t134157 : CertTree := (.advance 0 3 t170341)
theorem t134157_ok : checkTreeNode 11 72 11 [2,1,8,0,5,7,0,4,10,6] [] [] t134157 = true := by
  dsimp only [t134157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170341_ok]
  decide +kernel
def t134156 : CertTree := (.advance 0 3 t170340)
theorem t134156_ok : checkTreeNode 11 72 11 [2,1,8,0,5,7,10,4,0,6] [] [] t134156 = true := by
  dsimp only [t134156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170340_ok]
  decide +kernel
def t134155 : CertTree := (.dual 10000 [(833,p 0x2a525044839841ca),(1667,p 0x1529282239cc)] [])
theorem t134155_ok : checkTreeNode 11 72 11 [2,1,8,10,5,7,0,4,0,6] [] [] t134155 = true := by
  decide +kernel
def t134154 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t134154_ok : checkTreeNode 11 72 11 [2,1,8,0,5,7,0,4,0,6] [10] [] t134154 = true := by
  decide +kernel
def t134153 : CertTree := (.branch false t170336 [(3,t170337),(5,t170338),(6,t170339)])
theorem t134153_ok : checkTreeNode 11 72 11 [2,1,7,0,5,0,0,4,9,6] [] [] t134153 = true := by
  dsimp only [t134153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170336_ok,t170337_ok,t170338_ok,t170339_ok]
  decide +kernel
def t134152 : CertTree := (.branch false t170332 [(3,t170333),(5,t170334),(8,t170335)])
theorem t134152_ok : checkTreeNode 11 72 11 [2,1,7,0,5,0,9,4,0,6] [] [] t134152 = true := by
  dsimp only [t134152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170332_ok,t170333_ok,t170334_ok,t170335_ok]
  decide +kernel
def t134151 : CertTree := (.branch false t170328 [(3,t170329),(6,t170330),(8,t170331)])
theorem t134151_ok : checkTreeNode 11 72 11 [2,1,7,0,5,9,0,4,0,6] [] [] t134151 = true := by
  dsimp only [t134151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170328_ok,t170329_ok,t170330_ok,t170331_ok]
  decide +kernel
def t134150 : CertTree := (.branch false t170325 [(2,t170326),(5,t170327)])
theorem t134150_ok : checkTreeNode 11 72 11 [2,1,0,9,5,0,8,4,6,7] [] [] t134150 = true := by
  dsimp only [t134150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170325_ok,t170326_ok,t170327_ok]
  decide +kernel
def t134149 : CertTree := (.branch false t170322 [(2,t170323),(6,t170324)])
theorem t134149_ok : checkTreeNode 11 72 11 [2,1,0,8,5,7,0,4,6,9] [] [] t134149 = true := by
  dsimp only [t134149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170322_ok,t170323_ok,t170324_ok]
  decide +kernel
def t134148 : CertTree := (.branch false t170319 [(2,t170320),(5,t170321)])
theorem t134148_ok : checkTreeNode 11 72 11 [2,1,0,7,5,0,9,4,6,8] [] [] t134148 = true := by
  dsimp only [t134148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170319_ok,t170320_ok,t170321_ok]
  decide +kernel
def t134147 : CertTree := (.branch false t170316 [(2,t170317),(6,t170318)])
theorem t134147_ok : checkTreeNode 11 72 11 [2,1,0,7,5,8,0,4,6,9] [] [] t134147 = true := by
  dsimp only [t134147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170316_ok,t170317_ok,t170318_ok]
  decide +kernel
def t134146 : CertTree := (.branch false t170313 [(2,t170314),(5,t170315)])
theorem t134146_ok : checkTreeNode 11 72 11 [2,1,0,9,5,0,6,4,8,7] [] [] t134146 = true := by
  dsimp only [t134146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170313_ok,t170314_ok,t170315_ok]
  decide +kernel
def t134145 : CertTree := (.advance 7 9 t170312)
theorem t134145_ok : checkTreeNode 11 72 11 [2,1,0,9,5,0,6,4,7,8] [] [] t134145 = true := by
  dsimp only [t134145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170312_ok]
  decide +kernel
def t134144 : CertTree := (.conflictDup 3 5 6 8)
theorem t134144_ok : checkTreeNode 11 72 11 [2,1,0,9,5,6,10,4,8,7] [] [] t134144 = true := by
  decide +kernel
def t134143 : CertTree := (.conflictDup 2 4 7 10)
theorem t134143_ok : checkTreeNode 11 72 11 [2,1,10,9,5,6,0,4,8,7] [] [] t134143 = true := by
  decide +kernel
def t134142 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134142_ok : checkTreeNode 11 72 11 [2,1,0,9,5,6,0,4,8,7] [10] [] t134142 = true := by
  decide +kernel
def t134141 : CertTree := (.conflictDup 4 6 8 10)
theorem t134141_ok : checkTreeNode 11 72 11 [2,1,0,6,5,10,9,4,8,7] [] [] t134141 = true := by
  decide +kernel
def t134140 : CertTree := (.conflictDup 0 4 7 10)
theorem t134140_ok : checkTreeNode 11 72 11 [2,1,10,6,5,0,9,4,8,7] [] [] t134140 = true := by
  decide +kernel
def t134139 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134139_ok : checkTreeNode 11 72 11 [2,1,0,6,5,0,9,4,8,7] [10] [] t134139 = true := by
  decide +kernel
def t134138 : CertTree := (.conflictDup 5 7 7 10)
theorem t134138_ok : checkTreeNode 11 72 11 [2,1,0,6,5,9,10,4,8,7] [] [] t134138 = true := by
  decide +kernel
def t134137 : CertTree := (.conflictDup 0 4 7 10)
theorem t134137_ok : checkTreeNode 11 72 11 [2,1,10,6,5,9,0,4,8,7] [] [] t134137 = true := by
  decide +kernel
def t134136 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t134136_ok : checkTreeNode 11 72 11 [2,1,0,6,5,9,0,4,8,7] [10] [] t134136 = true := by
  decide +kernel
def t134135 : CertTree := (.conflictDup 3 6 6 9)
theorem t134135_ok : checkTreeNode 11 72 11 [2,1,0,6,5,10,8,4,9,7] [] [] t134135 = true := by
  decide +kernel
def t134134 : CertTree := (.conflictDup 2 4 8 10)
theorem t134134_ok : checkTreeNode 11 72 11 [2,1,10,6,5,0,8,4,9,7] [] [] t134134 = true := by
  decide +kernel
def t134133 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134133_ok : checkTreeNode 11 72 11 [2,1,0,6,5,0,8,4,9,7] [10] [] t134133 = true := by
  decide +kernel
def t94998 : CertTree := (.conflictDup 5 7 7 10)
theorem t94998_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,8,4,7,6] [] [] t94998 = true := by
  decide +kernel
def t94997 : CertTree := (.branch false t134164 [(2,t134165),(5,t134166)])
theorem t94997_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,8,4,7,6] [] [] t94997 = true := by
  dsimp only [t94997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134164_ok,t134165_ok,t134166_ok]
  decide +kernel
def t94996 : CertTree := (.conflictDup 0 3 6 8)
theorem t94996_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,8,4,7,6] [] [] t94996 = true := by
  decide +kernel
def t94995 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94995_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,8,4,7,6] [9] [] t94995 = true := by
  decide +kernel
def t94994 : CertTree := (.conflictDup 4 6 8 10)
theorem t94994_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,7,4,8,6] [] [] t94994 = true := by
  decide +kernel
def t94993 : CertTree := (.conflictDup 3 5 8 10)
theorem t94993_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,7,4,8,6] [] [] t94993 = true := by
  decide +kernel
def t94992 : CertTree := (.conflictDup 0 3 7 9)
theorem t94992_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,7,4,8,6] [] [] t94992 = true := by
  decide +kernel
def t94991 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94991_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,7,4,8,6] [9] [] t94991 = true := by
  decide +kernel
def t94990 : CertTree := (.conflictDup 5 7 8 10)
theorem t94990_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,7,4,9,6] [] [] t94990 = true := by
  decide +kernel
def t94989 : CertTree := (.branch false t134161 [(2,t134162),(8,t134163)])
theorem t94989_ok : checkTreeNode 11 72 10 [2,1,0,9,5,8,7,4,0,6] [] [] t94989 = true := by
  dsimp only [t94989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134161_ok,t134162_ok,t134163_ok]
  decide +kernel
def t94988 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t94988_ok : checkTreeNode 11 72 10 [2,1,9,0,5,8,7,4,0,6] [] [] t94988 = true := by
  decide +kernel
def t94987 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94987_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,7,4,0,6] [9] [] t94987 = true := by
  decide +kernel
def t94986 : CertTree := (.conflictDup 3 5 7 9)
theorem t94986_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,7,4,9,6] [] [] t94986 = true := by
  decide +kernel
def t94985 : CertTree := (.branch false t134158 [(2,t134159),(8,t134160)])
theorem t94985_ok : checkTreeNode 11 72 10 [2,1,0,8,5,9,7,4,0,6] [] [] t94985 = true := by
  dsimp only [t94985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134158_ok,t134159_ok,t134160_ok]
  decide +kernel
def t94984 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t94984_ok : checkTreeNode 11 72 10 [2,1,9,8,5,0,7,4,0,6] [] [] t94984 = true := by
  decide +kernel
def t94983 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t94983_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,7,4,0,6] [9] [] t94983 = true := by
  decide +kernel
def t94982 : CertTree := (.conflictDup 3 5 7 9)
theorem t94982_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,0,4,9,6] [] [] t94982 = true := by
  decide +kernel
def t94981 : CertTree := (.conflictDup 3 5 6 8)
theorem t94981_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,9,4,0,6] [] [] t94981 = true := by
  decide +kernel
def t94980 : CertTree := (.conflictDup 0 3 4 6)
theorem t94980_ok : checkTreeNode 11 72 10 [2,1,9,8,5,7,0,4,0,6] [] [] t94980 = true := by
  decide +kernel
def t94979 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94979_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,0,4,0,6] [9] [] t94979 = true := by
  decide +kernel
def t94978 : CertTree := (.branch false t134154 [(3,t134155),(6,t134156),(8,t134157)])
theorem t94978_ok : checkTreeNode 11 72 10 [2,1,8,0,5,7,0,4,0,6] [] [] t94978 = true := by
  dsimp only [t94978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134154_ok,t134155_ok,t134156_ok,t134157_ok]
  decide +kernel
def t94977 : CertTree := (.conflictDup 4 6 7 9)
theorem t94977_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,0,4,9,6] [] [] t94977 = true := by
  decide +kernel
def t94976 : CertTree := (.conflictDup 4 6 6 8)
theorem t94976_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,9,4,0,6] [] [] t94976 = true := by
  decide +kernel
def t94975 : CertTree := (.conflictDup 0 3 3 5)
theorem t94975_ok : checkTreeNode 11 72 10 [2,1,9,7,5,8,0,4,0,6] [] [] t94975 = true := by
  decide +kernel
def t94974 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94974_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,0,4,0,6] [9] [] t94974 = true := by
  decide +kernel
def t94973 : CertTree := (.advance 0 3 t134153)
theorem t94973_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,0,4,9,6] [] [] t94973 = true := by
  dsimp only [t94973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134153_ok]
  decide +kernel
def t94972 : CertTree := (.advance 0 3 t134152)
theorem t94972_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,9,4,0,6] [] [] t94972 = true := by
  dsimp only [t94972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134152_ok]
  decide +kernel
def t94971 : CertTree := (.advance 0 3 t134151)
theorem t94971_ok : checkTreeNode 11 72 10 [2,1,7,0,5,9,0,4,0,6] [] [] t94971 = true := by
  dsimp only [t94971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134151_ok]
  decide +kernel
def t94970 : CertTree := (.dual 10000 [(147,p 0x54a4a0aa2418a1cc40c61863083182),(1029,p 0xa9494154473143188),(736,p 0xa9494113463143188)] [])
theorem t94970_ok : checkTreeNode 11 72 10 [2,1,7,9,5,0,0,4,0,6] [] [] t94970 = true := by
  decide +kernel
def t94969 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t94969_ok : checkTreeNode 11 72 10 [2,1,7,0,5,0,0,4,0,6] [9] [] t94969 = true := by
  decide +kernel
def t94968 : CertTree := (.conflictDup 5 7 7 10)
theorem t94968_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,8,4,6,7] [] [] t94968 = true := by
  decide +kernel
def t94967 : CertTree := (.advance 7 9 t134150)
theorem t94967_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,8,4,6,7] [] [] t94967 = true := by
  dsimp only [t94967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134150_ok]
  decide +kernel
def t94966 : CertTree := (.conflictDup 1 3 7 9)
theorem t94966_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,8,4,6,7] [] [] t94966 = true := by
  decide +kernel
def t94965 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94965_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,8,4,6,7] [9] [] t94965 = true := by
  decide +kernel
def t94964 : CertTree := (.conflictDup 4 6 8 10)
theorem t94964_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,7,4,6,8] [] [] t94964 = true := by
  decide +kernel
def t94963 : CertTree := (.conflictDup 3 5 8 10)
theorem t94963_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,7,4,6,8] [] [] t94963 = true := by
  decide +kernel
def t94962 : CertTree := (.conflictDup 1 3 7 9)
theorem t94962_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,7,4,6,8] [] [] t94962 = true := by
  decide +kernel
def t94961 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94961_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,7,4,6,8] [9] [] t94961 = true := by
  decide +kernel
def t94960 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t94960_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,9,4,6,8] [] [] t94960 = true := by
  decide +kernel
def t94959 : CertTree := (.conflictDup 3 5 8 10)
theorem t94959_ok : checkTreeNode 11 72 10 [2,1,0,9,5,7,0,4,6,8] [] [] t94959 = true := by
  decide +kernel
def t94958 : CertTree := (.conflictDup 1 3 7 9)
theorem t94958_ok : checkTreeNode 11 72 10 [2,1,9,0,5,7,0,4,6,8] [] [] t94958 = true := by
  decide +kernel
def t94957 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94957_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,0,4,6,8] [9] [] t94957 = true := by
  decide +kernel
def t94956 : CertTree := (.advance 7 9 t134149)
theorem t94956_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,0,4,6,9] [] [] t94956 = true := by
  dsimp only [t94956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134149_ok]
  decide +kernel
def t94955 : CertTree := (.conflictDup 3 5 6 8)
theorem t94955_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,9,4,6,0] [] [] t94955 = true := by
  decide +kernel
def t94954 : CertTree := (.conflictDup 1 3 7 9)
theorem t94954_ok : checkTreeNode 11 72 10 [2,1,9,8,5,7,0,4,6,0] [] [] t94954 = true := by
  decide +kernel
def t94953 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t94953_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,0,4,6,0] [9] [] t94953 = true := by
  decide +kernel
def t94952 : CertTree := (.advance 7 9 t134148)
theorem t94952_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,9,4,6,8] [] [] t94952 = true := by
  dsimp only [t94952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134148_ok]
  decide +kernel
def t94951 : CertTree := (.conflictDup 4 6 8 10)
theorem t94951_ok : checkTreeNode 11 72 10 [2,1,0,7,5,9,0,4,6,8] [] [] t94951 = true := by
  decide +kernel
def t94950 : CertTree := (.conflictDup 1 3 7 9)
theorem t94950_ok : checkTreeNode 11 72 10 [2,1,9,7,5,0,0,4,6,8] [] [] t94950 = true := by
  decide +kernel
def t94949 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t94949_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,0,4,6,8] [9] [] t94949 = true := by
  decide +kernel
def t94948 : CertTree := (.advance 7 9 t134147)
theorem t94948_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,0,4,6,9] [] [] t94948 = true := by
  dsimp only [t94948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134147_ok]
  decide +kernel
def t94947 : CertTree := (.conflictDup 4 6 6 8)
theorem t94947_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,9,4,6,0] [] [] t94947 = true := by
  decide +kernel
def t94946 : CertTree := (.conflictDup 1 3 7 9)
theorem t94946_ok : checkTreeNode 11 72 10 [2,1,9,7,5,8,0,4,6,0] [] [] t94946 = true := by
  decide +kernel
def t94945 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t94945_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,0,4,6,0] [9] [] t94945 = true := by
  decide +kernel
def t94944 : CertTree := (.conflictDup 5 7 8 10)
theorem t94944_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,6,4,8,7] [] [] t94944 = true := by
  decide +kernel
def t94943 : CertTree := (.advance 6 8 t134146)
theorem t94943_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,6,4,8,7] [] [] t94943 = true := by
  dsimp only [t94943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134146_ok]
  decide +kernel
def t94942 : CertTree := (.conflictDup 0 3 7 9)
theorem t94942_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,6,4,8,7] [] [] t94942 = true := by
  decide +kernel
def t94941 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94941_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,6,4,8,7] [9] [] t94941 = true := by
  decide +kernel
def t94940 : CertTree := (.conflictDup 3 5 7 9)
theorem t94940_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,6,4,9,7] [] [] t94940 = true := by
  decide +kernel
def t94939 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t94939_ok : checkTreeNode 11 72 10 [2,1,0,8,5,9,6,4,0,7] [] [] t94939 = true := by
  decide +kernel
def t94938 : CertTree := (.conflictDup 1 3 6 8)
theorem t94938_ok : checkTreeNode 11 72 10 [2,1,9,8,5,0,6,4,0,7] [] [] t94938 = true := by
  decide +kernel
def t94937 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t94937_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,6,4,0,7] [9] [] t94937 = true := by
  decide +kernel
def t94936 : CertTree := (.conflictDup 5 7 8 10)
theorem t94936_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,6,4,7,8] [] [] t94936 = true := by
  decide +kernel
def t94935 : CertTree := (.advance 6 8 t134145)
theorem t94935_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,6,4,7,8] [] [] t94935 = true := by
  dsimp only [t94935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134145_ok]
  decide +kernel
def t94934 : CertTree := (.conflictDup 1 3 6 8)
theorem t94934_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,6,4,7,8] [] [] t94934 = true := by
  decide +kernel
def t94933 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94933_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,6,4,7,8] [9] [] t94933 = true := by
  decide +kernel
def t94932 : CertTree := (.conflictDup 5 7 8 10)
theorem t94932_ok : checkTreeNode 11 72 10 [2,1,0,0,5,6,9,4,8,7] [] [] t94932 = true := by
  decide +kernel
def t94931 : CertTree := (.branch false t134142 [(2,t134143),(6,t134144)])
theorem t94931_ok : checkTreeNode 11 72 10 [2,1,0,9,5,6,0,4,8,7] [] [] t94931 = true := by
  dsimp only [t94931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134142_ok,t134143_ok,t134144_ok]
  decide +kernel
def t94930 : CertTree := (.conflictDup 0 3 7 9)
theorem t94930_ok : checkTreeNode 11 72 10 [2,1,9,0,5,6,0,4,8,7] [] [] t94930 = true := by
  decide +kernel
def t94929 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94929_ok : checkTreeNode 11 72 10 [2,1,0,0,5,6,0,4,8,7] [9] [] t94929 = true := by
  decide +kernel
def t94928 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t94928_ok : checkTreeNode 11 72 10 [2,1,0,0,5,6,8,4,9,7] [] [] t94928 = true := by
  decide +kernel
def t94927 : CertTree := (.conflictDup 3 5 5 7)
theorem t94927_ok : checkTreeNode 11 72 10 [2,1,0,9,5,6,8,4,0,7] [] [] t94927 = true := by
  decide +kernel
def t94926 : CertTree := (.conflictDup 0 3 6 8)
theorem t94926_ok : checkTreeNode 11 72 10 [2,1,9,0,5,6,8,4,0,7] [] [] t94926 = true := by
  decide +kernel
def t94925 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94925_ok : checkTreeNode 11 72 10 [2,1,0,0,5,6,8,4,0,7] [9] [] t94925 = true := by
  decide +kernel
def t94924 : CertTree := (.conflictDup 3 5 7 9)
theorem t94924_ok : checkTreeNode 11 72 10 [2,1,0,8,5,6,0,4,9,7] [] [] t94924 = true := by
  decide +kernel
def t94923 : CertTree := (.conflictDup 3 5 6 8)
theorem t94923_ok : checkTreeNode 11 72 10 [2,1,0,8,5,6,9,4,0,7] [] [] t94923 = true := by
  decide +kernel
def t94922 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t94922_ok : checkTreeNode 11 72 10 [2,1,9,8,5,6,0,4,0,7] [] [] t94922 = true := by
  decide +kernel
def t94921 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94921_ok : checkTreeNode 11 72 10 [2,1,0,8,5,6,0,4,0,7] [9] [] t94921 = true := by
  decide +kernel
def t94920 : CertTree := (.branch false t134139 [(2,t134140),(5,t134141)])
theorem t94920_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,9,4,8,7] [] [] t94920 = true := by
  dsimp only [t94920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134139_ok,t134140_ok,t134141_ok]
  decide +kernel
def t94919 : CertTree := (.branch false t134136 [(2,t134137),(6,t134138)])
theorem t94919_ok : checkTreeNode 11 72 10 [2,1,0,6,5,9,0,4,8,7] [] [] t94919 = true := by
  dsimp only [t94919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134136_ok,t134137_ok,t134138_ok]
  decide +kernel
def t94918 : CertTree := (.conflictDup 2 4 8 10)
theorem t94918_ok : checkTreeNode 11 72 10 [2,1,9,6,5,0,0,4,8,7] [] [] t94918 = true := by
  decide +kernel
def t94917 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t94917_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,0,4,8,7] [9] [] t94917 = true := by
  decide +kernel
def t94916 : CertTree := (.branch false t134133 [(2,t134134),(5,t134135)])
theorem t94916_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,8,4,9,7] [] [] t94916 = true := by
  dsimp only [t94916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134133_ok,t134134_ok,t134135_ok]
  decide +kernel
def t94915 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t94915_ok : checkTreeNode 11 72 10 [2,1,0,6,5,9,8,4,0,7] [] [] t94915 = true := by
  decide +kernel
def t94914 : CertTree := (.conflictDup 0 3 6 8)
theorem t94914_ok : checkTreeNode 11 72 10 [2,1,9,6,5,0,8,4,0,7] [] [] t94914 = true := by
  decide +kernel
def t94913 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t94913_ok : checkTreeNode 11 72 10 [2,1,0,6,5,0,8,4,0,7] [9] [] t94913 = true := by
  decide +kernel
def t94912 : CertTree := (.conflictDup 4 6 7 9)
theorem t94912_ok : checkTreeNode 11 72 10 [2,1,0,6,5,8,0,4,9,7] [] [] t94912 = true := by
  decide +kernel
def t94911 : CertTree := (.conflictDup 4 6 6 8)
theorem t94911_ok : checkTreeNode 11 72 10 [2,1,0,6,5,8,9,4,0,7] [] [] t94911 = true := by
  decide +kernel
def t94910 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t94910_ok : checkTreeNode 11 72 10 [2,1,9,6,5,8,0,4,0,7] [] [] t94910 = true := by
  decide +kernel
def t94909 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94909_ok : checkTreeNode 11 72 10 [2,1,0,6,5,8,0,4,0,7] [9] [] t94909 = true := by
  decide +kernel
def t57851 : CertTree := (.branch false t94995 [(2,t94996),(3,t94997),(5,t94998)])
theorem t57851_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,8,4,7,6] [] [] t57851 = true := by
  dsimp only [t57851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94995_ok,t94996_ok,t94997_ok,t94998_ok]
  decide +kernel
def t57850 : CertTree := (.conflictDup 4 6 8 10)
theorem t57850_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,0,4,7,6] [] [] t57850 = true := by
  decide +kernel
def t57849 : CertTree := (.conflictDup 3 5 8 10)
theorem t57849_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,0,4,7,6] [] [] t57849 = true := by
  decide +kernel
def t57848 : CertTree := (.conflictDup 0 3 7 9)
theorem t57848_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,0,4,7,6] [] [] t57848 = true := by
  decide +kernel
def t57847 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t57847_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,0,4,7,6] [8] [] t57847 = true := by
  decide +kernel
def t57846 : CertTree := (.branch false t94991 [(2,t94992),(3,t94993),(5,t94994)])
theorem t57846_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,7,4,8,6] [] [] t57846 = true := by
  dsimp only [t57846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94991_ok,t94992_ok,t94993_ok,t94994_ok]
  decide +kernel
def t57845 : CertTree := (.branch false t94987 [(2,t94988),(3,t94989),(8,t94990)])
theorem t57845_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,7,4,0,6] [] [] t57845 = true := by
  dsimp only [t57845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94987_ok,t94988_ok,t94989_ok,t94990_ok]
  decide +kernel
def t57844 : CertTree := (.branch false t94983 [(2,t94984),(5,t94985),(8,t94986)])
theorem t57844_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,7,4,0,6] [] [] t57844 = true := by
  dsimp only [t57844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94983_ok,t94984_ok,t94985_ok,t94986_ok]
  decide +kernel
def t57843 : CertTree := (.conflictDup 0 3 6 8)
theorem t57843_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,7,4,0,6] [] [] t57843 = true := by
  decide +kernel
def t57842 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t57842_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,7,4,0,6] [8] [] t57842 = true := by
  decide +kernel
def t57841 : CertTree := (.conflictDup 4 6 7 9)
theorem t57841_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,0,4,8,6] [] [] t57841 = true := by
  decide +kernel
def t57840 : CertTree := (.conflictDup 4 6 6 8)
theorem t57840_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,8,4,0,6] [] [] t57840 = true := by
  decide +kernel
def t57839 : CertTree := (.branch false t94979 [(2,t94980),(6,t94981),(8,t94982)])
theorem t57839_ok : checkTreeNode 11 72 9 [2,1,0,8,5,7,0,4,0,6] [] [] t57839 = true := by
  dsimp only [t57839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94979_ok,t94980_ok,t94981_ok,t94982_ok]
  decide +kernel
def t57838 : CertTree := (.advance 1 3 t94978)
theorem t57838_ok : checkTreeNode 11 72 9 [2,1,8,0,5,7,0,4,0,6] [] [] t57838 = true := by
  dsimp only [t57838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94978_ok]
  decide +kernel
def t57837 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t57837_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,0,4,0,6] [8] [] t57837 = true := by
  decide +kernel
def t57836 : CertTree := (.conflictDup 3 5 7 9)
theorem t57836_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,0,4,8,6] [] [] t57836 = true := by
  decide +kernel
def t57835 : CertTree := (.conflictDup 3 5 6 8)
theorem t57835_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,8,4,0,6] [] [] t57835 = true := by
  decide +kernel
def t57834 : CertTree := (.branch false t94974 [(2,t94975),(6,t94976),(8,t94977)])
theorem t57834_ok : checkTreeNode 11 72 9 [2,1,0,7,5,8,0,4,0,6] [] [] t57834 = true := by
  dsimp only [t57834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94974_ok,t94975_ok,t94976_ok,t94977_ok]
  decide +kernel
def t57833 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t57833_ok : checkTreeNode 11 72 9 [2,1,8,7,5,0,0,4,0,6] [] [] t57833 = true := by
  decide +kernel
def t57832 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t57832_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,0,4,0,6] [8] [] t57832 = true := by
  decide +kernel
def t57831 : CertTree := (.branch false t94969 [(3,t94970),(5,t94971),(6,t94972),(8,t94973)])
theorem t57831_ok : checkTreeNode 11 72 9 [2,1,7,0,5,0,0,4,0,6] [] [] t57831 = true := by
  dsimp only [t57831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94969_ok,t94970_ok,t94971_ok,t94972_ok,t94973_ok]
  decide +kernel
def t57830 : CertTree := (.branch false t94965 [(2,t94966),(3,t94967),(5,t94968)])
theorem t57830_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,8,4,6,7] [] [] t57830 = true := by
  dsimp only [t57830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94965_ok,t94966_ok,t94967_ok,t94968_ok]
  decide +kernel
def t57829 : CertTree := (.conflictDup 4 6 8 10)
theorem t57829_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,0,4,6,7] [] [] t57829 = true := by
  decide +kernel
def t57828 : CertTree := (.conflictDup 3 5 8 10)
theorem t57828_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,0,4,6,7] [] [] t57828 = true := by
  decide +kernel
def t57827 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t57827_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,0,4,6,7] [] [] t57827 = true := by
  decide +kernel
def t57826 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t57826_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,0,4,6,7] [8] [] t57826 = true := by
  decide +kernel
def t57825 : CertTree := (.branch false t94961 [(2,t94962),(3,t94963),(5,t94964)])
theorem t57825_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,7,4,6,8] [] [] t57825 = true := by
  dsimp only [t57825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94961_ok,t94962_ok,t94963_ok,t94964_ok]
  decide +kernel
def t57824 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57824_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,7,4,6,0] [] [] t57824 = true := by
  decide +kernel
def t57823 : CertTree := (.dual 9999 [(370,p 0xa94a48a520528e4c931441882c518828c2),(741,p 0xa94a48a520528e4c831431882c518828c2)] [])
theorem t57823_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,7,4,6,0] [] [] t57823 = true := by
  decide +kernel
def t57822 : CertTree := (.conflictDup 0 3 6 8)
theorem t57822_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,7,4,6,0] [] [] t57822 = true := by
  decide +kernel
def t57821 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t57821_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,7,4,6,0] [8] [] t57821 = true := by
  decide +kernel
def t57820 : CertTree := (.branch false t94957 [(2,t94958),(3,t94959),(6,t94960)])
theorem t57820_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,0,4,6,8] [] [] t57820 = true := by
  dsimp only [t57820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94957_ok,t94958_ok,t94959_ok,t94960_ok]
  decide +kernel
def t57819 : CertTree := (.conflictDup 4 6 6 8)
theorem t57819_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,8,4,6,0] [] [] t57819 = true := by
  decide +kernel
def t57818 : CertTree := (.branch false t94953 [(2,t94954),(6,t94955),(9,t94956)])
theorem t57818_ok : checkTreeNode 11 72 9 [2,1,0,8,5,7,0,4,6,0] [] [] t57818 = true := by
  dsimp only [t57818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94953_ok,t94954_ok,t94955_ok,t94956_ok]
  decide +kernel
def t57817 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839478c41852082902),(2,p 0xa94a48a520a90730739468a41842082102),(2,p 0x54a52452903c73982908),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t57817_ok : checkTreeNode 11 72 9 [2,1,8,0,5,7,0,4,6,0] [] [] t57817 = true := by
  decide +kernel
def t57816 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t57816_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,0,4,6,0] [8] [] t57816 = true := by
  decide +kernel
def t57815 : CertTree := (.branch false t94949 [(2,t94950),(5,t94951),(6,t94952)])
theorem t57815_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,0,4,6,8] [] [] t57815 = true := by
  dsimp only [t57815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94949_ok,t94950_ok,t94951_ok,t94952_ok]
  decide +kernel
def t57814 : CertTree := (.conflictDup 3 5 6 8)
theorem t57814_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,8,4,6,0] [] [] t57814 = true := by
  decide +kernel
def t57813 : CertTree := (.branch false t94945 [(2,t94946),(6,t94947),(9,t94948)])
theorem t57813_ok : checkTreeNode 11 72 9 [2,1,0,7,5,8,0,4,6,0] [] [] t57813 = true := by
  dsimp only [t57813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94945_ok,t94946_ok,t94947_ok,t94948_ok]
  decide +kernel
def t57812 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t57812_ok : checkTreeNode 11 72 9 [2,1,8,7,5,0,0,4,6,0] [] [] t57812 = true := by
  decide +kernel
def t57811 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t57811_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,0,4,6,0] [8] [] t57811 = true := by
  decide +kernel
def t57810 : CertTree := (.branch false t94941 [(2,t94942),(3,t94943),(5,t94944)])
theorem t57810_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,6,4,8,7] [] [] t57810 = true := by
  dsimp only [t57810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94941_ok,t94942_ok,t94943_ok,t94944_ok]
  decide +kernel
def t57809 : CertTree := (.dual 10001 [(833,p 0x2a5250292712930f2c518828c2),(834,p 0x15292812938b1c318818c2)] [])
theorem t57809_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,6,4,0,7] [] [] t57809 = true := by
  decide +kernel
def t57808 : CertTree := (.branch false t94937 [(2,t94938),(5,t94939),(8,t94940)])
theorem t57808_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,6,4,0,7] [] [] t57808 = true := by
  dsimp only [t57808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94937_ok,t94938_ok,t94939_ok,t94940_ok]
  decide +kernel
def t57807 : CertTree := (.dual 8 [(1,p 0x54a4a0524e44831458a41852082902),(2,p 0x94a4318c)] [])
theorem t57807_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,6,4,0,7] [] [] t57807 = true := by
  decide +kernel
def t57806 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t57806_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,6,4,0,7] [8] [] t57806 = true := by
  decide +kernel
def t57805 : CertTree := (.branch false t94933 [(2,t94934),(3,t94935),(5,t94936)])
theorem t57805_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,6,4,7,8] [] [] t57805 = true := by
  dsimp only [t57805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94933_ok,t94934_ok,t94935_ok,t94936_ok]
  decide +kernel
def t57804 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t57804_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,6,4,7,0] [] [] t57804 = true := by
  decide +kernel
def t57803 : CertTree := (.dual 9999 [(370,p 0xa94a48a520528e4c931441882c518828c2),(741,p 0xa94a48a520528e4c831431882c518828c2)] [])
theorem t57803_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,6,4,7,0] [] [] t57803 = true := by
  decide +kernel
def t57802 : CertTree := (.conflictDup 0 3 7 9)
theorem t57802_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,6,4,7,0] [] [] t57802 = true := by
  decide +kernel
def t57801 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t57801_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,6,4,7,0] [8] [] t57801 = true := by
  decide +kernel
def t57800 : CertTree := (.branch false t94929 [(2,t94930),(3,t94931),(6,t94932)])
theorem t57800_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,0,4,8,7] [] [] t57800 = true := by
  dsimp only [t57800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94929_ok,t94930_ok,t94931_ok,t94932_ok]
  decide +kernel
def t57799 : CertTree := (.branch false t94925 [(2,t94926),(3,t94927),(8,t94928)])
theorem t57799_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,8,4,0,7] [] [] t57799 = true := by
  dsimp only [t57799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94925_ok,t94926_ok,t94927_ok,t94928_ok]
  decide +kernel
def t57798 : CertTree := (.branch false t94921 [(2,t94922),(6,t94923),(8,t94924)])
theorem t57798_ok : checkTreeNode 11 72 9 [2,1,0,8,5,6,0,4,0,7] [] [] t57798 = true := by
  dsimp only [t57798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94921_ok,t94922_ok,t94923_ok,t94924_ok]
  decide +kernel
def t57797 : CertTree := (.conflictDup 0 3 4 6)
theorem t57797_ok : checkTreeNode 11 72 9 [2,1,8,0,5,6,0,4,0,7] [] [] t57797 = true := by
  decide +kernel
def t57796 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t57796_ok : checkTreeNode 11 72 9 [2,1,0,0,5,6,0,4,0,7] [8] [] t57796 = true := by
  decide +kernel
def t57795 : CertTree := (.branch false t94917 [(2,t94918),(5,t94919),(6,t94920)])
theorem t57795_ok : checkTreeNode 11 72 9 [2,1,0,6,5,0,0,4,8,7] [] [] t57795 = true := by
  dsimp only [t57795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94917_ok,t94918_ok,t94919_ok,t94920_ok]
  decide +kernel
def t57794 : CertTree := (.branch false t94913 [(2,t94914),(5,t94915),(8,t94916)])
theorem t57794_ok : checkTreeNode 11 72 9 [2,1,0,6,5,0,8,4,0,7] [] [] t57794 = true := by
  dsimp only [t57794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94913_ok,t94914_ok,t94915_ok,t94916_ok]
  decide +kernel
def t57793 : CertTree := (.branch false t94909 [(2,t94910),(6,t94911),(8,t94912)])
theorem t57793_ok : checkTreeNode 11 72 9 [2,1,0,6,5,8,0,4,0,7] [] [] t57793 = true := by
  dsimp only [t57793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94909_ok,t94910_ok,t94911_ok,t94912_ok]
  decide +kernel
def t57792 : CertTree := (.conflictDup 0 3 3 5)
theorem t57792_ok : checkTreeNode 11 72 9 [2,1,8,6,5,0,0,4,0,7] [] [] t57792 = true := by
  decide +kernel
def t57791 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t57791_ok : checkTreeNode 11 72 9 [2,1,0,6,5,0,0,4,0,7] [8] [] t57791 = true := by
  decide +kernel
def t29645 : CertTree := (.branch false t57847 [(2,t57848),(3,t57849),(5,t57850),(6,t57851)])
theorem t29645_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,0,4,7,6] [] [] t29645 = true := by
  dsimp only [t29645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57847_ok,t57848_ok,t57849_ok,t57850_ok,t57851_ok]
  decide +kernel
def t29644 : CertTree := (.branch false t57842 [(2,t57843),(3,t57844),(5,t57845),(8,t57846)])
theorem t29644_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,7,4,0,6] [] [] t29644 = true := by
  dsimp only [t29644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57842_ok,t57843_ok,t57844_ok,t57845_ok,t57846_ok]
  decide +kernel
def t29643 : CertTree := (.branch false t57837 [(2,t57838),(3,t57839),(6,t57840),(8,t57841)])
theorem t29643_ok : checkTreeNode 11 72 8 [2,1,0,0,5,7,0,4,0,6] [] [] t29643 = true := by
  dsimp only [t29643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57837_ok,t57838_ok,t57839_ok,t57840_ok,t57841_ok]
  decide +kernel
def t29642 : CertTree := (.branch false t57832 [(2,t57833),(5,t57834),(6,t57835),(8,t57836)])
theorem t29642_ok : checkTreeNode 11 72 8 [2,1,0,7,5,0,0,4,0,6] [] [] t29642 = true := by
  dsimp only [t29642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57832_ok,t57833_ok,t57834_ok,t57835_ok,t57836_ok]
  decide +kernel
def t29641 : CertTree := (.advance 1 3 t57831)
theorem t29641_ok : checkTreeNode 11 72 8 [2,1,7,0,5,0,0,4,0,6] [] [] t29641 = true := by
  dsimp only [t29641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57831_ok]
  decide +kernel
def t29640 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t29640_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,0,4,0,6] [7] [] t29640 = true := by
  decide +kernel
def t29639 : CertTree := (.branch false t57826 [(2,t57827),(3,t57828),(5,t57829),(6,t57830)])
theorem t29639_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,0,4,6,7] [] [] t29639 = true := by
  dsimp only [t29639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57826_ok,t57827_ok,t57828_ok,t57829_ok,t57830_ok]
  decide +kernel
def t29638 : CertTree := (.branch false t57821 [(2,t57822),(3,t57823),(5,t57824),(9,t57825)])
theorem t29638_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,7,4,6,0] [] [] t29638 = true := by
  dsimp only [t29638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57821_ok,t57822_ok,t57823_ok,t57824_ok,t57825_ok]
  decide +kernel
def t29637 : CertTree := (.branch false t57816 [(2,t57817),(3,t57818),(6,t57819),(9,t57820)])
theorem t29637_ok : checkTreeNode 11 72 8 [2,1,0,0,5,7,0,4,6,0] [] [] t29637 = true := by
  dsimp only [t29637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57816_ok,t57817_ok,t57818_ok,t57819_ok,t57820_ok]
  decide +kernel
def t29636 : CertTree := (.branch false t57811 [(2,t57812),(5,t57813),(6,t57814),(9,t57815)])
theorem t29636_ok : checkTreeNode 11 72 8 [2,1,0,7,5,0,0,4,6,0] [] [] t29636 = true := by
  dsimp only [t29636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57811_ok,t57812_ok,t57813_ok,t57814_ok,t57815_ok]
  decide +kernel
def t29635 : CertTree := (.conflictDup 0 3 7 9)
theorem t29635_ok : checkTreeNode 11 72 8 [2,1,7,0,5,0,0,4,6,0] [] [] t29635 = true := by
  decide +kernel
def t29634 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t29634_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,0,4,6,0] [7] [] t29634 = true := by
  decide +kernel
def t29633 : CertTree := (.branch false t57806 [(2,t57807),(3,t57808),(5,t57809),(8,t57810)])
theorem t29633_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,6,4,0,7] [] [] t29633 = true := by
  dsimp only [t29633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57806_ok,t57807_ok,t57808_ok,t57809_ok,t57810_ok]
  decide +kernel
def t29632 : CertTree := (.branch false t57801 [(2,t57802),(3,t57803),(5,t57804),(9,t57805)])
theorem t29632_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,6,4,7,0] [] [] t29632 = true := by
  dsimp only [t29632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57801_ok,t57802_ok,t57803_ok,t57804_ok,t57805_ok]
  decide +kernel
def t29631 : CertTree := (.dual 9999 [(256,p 0x1554a4a0524e252612928f2c518820c2),(1026,p 0x555292814938d2c418820c2),(256,p 0x555292814938b1c318818c2),(257,p 0x2a4a52),(3590,p 0x5294)] [])
theorem t29631_ok : checkTreeNode 11 72 8 [2,1,0,0,5,7,6,4,0,0] [] [] t29631 = true := by
  decide +kernel
def t29630 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t29630_ok : checkTreeNode 11 72 8 [2,1,0,7,5,0,6,4,0,0] [] [] t29630 = true := by
  decide +kernel
def t29629 : CertTree := (.conflictDup 0 3 6 8)
theorem t29629_ok : checkTreeNode 11 72 8 [2,1,7,0,5,0,6,4,0,0] [] [] t29629 = true := by
  decide +kernel
def t29628 : CertTree := (.dual 30 [(1,p 0x2aa94940a49ca90628f34518828c2),(2,p 0x2aa94940a49c88e628d2c418820c2),(2,p 0x1554a4a078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t29628_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,6,4,0,0] [7] [] t29628 = true := by
  decide +kernel
def t29627 : CertTree := (.branch false t57796 [(2,t57797),(3,t57798),(6,t57799),(8,t57800)])
theorem t29627_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,0,4,0,7] [] [] t29627 = true := by
  dsimp only [t29627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57796_ok,t57797_ok,t57798_ok,t57799_ok,t57800_ok]
  decide +kernel
def t29626 : CertTree := (.conflictDup 4 6 7 9)
theorem t29626_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,0,4,7,0] [] [] t29626 = true := by
  decide +kernel
def t29625 : CertTree := (.conflictDup 4 6 6 8)
theorem t29625_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,7,4,0,0] [] [] t29625 = true := by
  decide +kernel
def t29624 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t29624_ok : checkTreeNode 11 72 8 [2,1,0,7,5,6,0,4,0,0] [] [] t29624 = true := by
  decide +kernel
def t29623 : CertTree := (.dual 16 [(1,p 0x1554a4a0a92730939468c41862083102),(4,p 0x2a992940739c2108),(8,p 0x5294)] [])
theorem t29623_ok : checkTreeNode 11 72 8 [2,1,7,0,5,6,0,4,0,0] [] [] t29623 = true := by
  decide +kernel
def t29622 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f34518828c2),(2,p 0x2aa94941520e60e728d2c418820c2),(2,p 0x1554a4a078e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t29622_ok : checkTreeNode 11 72 8 [2,1,0,0,5,6,0,4,0,0] [7] [] t29622 = true := by
  decide +kernel
def t29621 : CertTree := (.branch false t57791 [(2,t57792),(5,t57793),(6,t57794),(8,t57795)])
theorem t29621_ok : checkTreeNode 11 72 8 [2,1,0,6,5,0,0,4,0,7] [] [] t29621 = true := by
  dsimp only [t29621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57791_ok,t57792_ok,t57793_ok,t57794_ok,t57795_ok]
  decide +kernel
def t29620 : CertTree := (.conflictDup 3 5 7 9)
theorem t29620_ok : checkTreeNode 11 72 8 [2,1,0,6,5,0,0,4,7,0] [] [] t29620 = true := by
  decide +kernel
def t29619 : CertTree := (.conflictDup 3 5 6 8)
theorem t29619_ok : checkTreeNode 11 72 8 [2,1,0,6,5,0,7,4,0,0] [] [] t29619 = true := by
  decide +kernel
def t29618 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t29618_ok : checkTreeNode 11 72 8 [2,1,0,6,5,7,0,4,0,0] [] [] t29618 = true := by
  decide +kernel
def t29617 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t29617_ok : checkTreeNode 11 72 8 [2,1,7,6,5,0,0,4,0,0] [] [] t29617 = true := by
  decide +kernel
def t29616 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t29616_ok : checkTreeNode 11 72 8 [2,1,0,6,5,0,0,4,0,0] [7] [] t29616 = true := by
  decide +kernel
def t12269 : CertTree := (.branch false t29640 [(2,t29641),(3,t29642),(5,t29643),(6,t29644),(8,t29645)])
theorem t12269_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,0,4,0,6] [] [] t12269 = true := by
  dsimp only [t12269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29640_ok,t29641_ok,t29642_ok,t29643_ok,t29644_ok,t29645_ok]
  decide +kernel
def t12268 : CertTree := (.branch false t29634 [(2,t29635),(3,t29636),(5,t29637),(6,t29638),(9,t29639)])
theorem t12268_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,0,4,6,0] [] [] t12268 = true := by
  dsimp only [t12268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29634_ok,t29635_ok,t29636_ok,t29637_ok,t29638_ok,t29639_ok]
  decide +kernel
def t12267 : CertTree := (.branch false t29628 [(2,t29629),(3,t29630),(5,t29631),(8,t29632),(9,t29633)])
theorem t12267_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,6,4,0,0] [] [] t12267 = true := by
  dsimp only [t12267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29628_ok,t29629_ok,t29630_ok,t29631_ok,t29632_ok,t29633_ok]
  decide +kernel
def t12266 : CertTree := (.branch false t29622 [(2,t29623),(3,t29624),(6,t29625),(8,t29626),(9,t29627)])
theorem t12266_ok : checkTreeNode 11 72 7 [2,1,0,0,5,6,0,4,0,0] [] [] t12266 = true := by
  dsimp only [t12266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29622_ok,t29623_ok,t29624_ok,t29625_ok,t29626_ok,t29627_ok]
  decide +kernel
def t12265 : CertTree := (.branch false t29616 [(2,t29617),(5,t29618),(6,t29619),(8,t29620),(9,t29621)])
theorem t12265_ok : checkTreeNode 11 72 7 [2,1,0,6,5,0,0,4,0,0] [] [] t12265 = true := by
  dsimp only [t12265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29616_ok,t29617_ok,t29618_ok,t29619_ok,t29620_ok,t29621_ok]
  decide +kernel
def t12264 : CertTree := (.dual 10003 [(870,p 0x2aa94941344731468a41852082902),(1304,p 0x2a99294113463142108),(869,p 0xaa64a503c63182108),(1305,p 0x1525291e318c),(3913,p 0x5294)] [])
theorem t12264_ok : checkTreeNode 11 72 7 [2,1,6,0,5,0,0,4,0,0] [] [] t12264 = true := by
  decide +kernel
def t12263 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f34518828c2),(2,p 0x55529282a88e628d2c418820c2),(2,p 0x55529281e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t12263_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,0,4,0,0] [6] [] t12263 = true := by
  decide +kernel
def t3837 : CertTree := (.branch false t12263 [(2,t12264),(3,t12265),(5,t12266),(6,t12267),(8,t12268),(9,t12269)])
theorem t3837_ok : checkTreeNode 11 72 6 [2,1,0,0,5,0,0,4,0,0] [] [] t3837 = true := by
  dsimp only [t3837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12263_ok,t12264_ok,t12265_ok,t12266_ok,t12267_ok,t12268_ok,t12269_ok]
  decide +kernel
end Pure11L72
