import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208334 : CertTree := (.conflictDup 4 7 7 10)
theorem t208334_ok : checkTreeNode 12 85 16 [1,0,2,11,10,8,6,15,5,4,3] [] [] t208334 = true := by
  decide +kernel
def t208333 : CertTree := (.conflictDup 0 3 4 6)
theorem t208333_ok : checkTreeNode 12 85 16 [1,15,2,11,10,8,6,0,5,4,3] [] [] t208333 = true := by
  decide +kernel
def t208332 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t208332_ok : checkTreeNode 12 85 16 [1,0,2,11,10,8,6,0,5,4,3] [15] [] t208332 = true := by
  decide +kernel
def t208331 : CertTree := (.conflictDup 6 8 8 11)
theorem t208331_ok : checkTreeNode 12 85 16 [1,9,2,0,8,6,15,5,13,4,3] [] [] t208331 = true := by
  decide +kernel
def t208330 : CertTree := (.conflictDup 2 4 8 10)
theorem t208330_ok : checkTreeNode 12 85 16 [1,9,2,15,8,6,0,5,13,4,3] [] [] t208330 = true := by
  decide +kernel
def t208329 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208329_ok : checkTreeNode 12 85 16 [1,9,2,0,8,6,0,5,13,4,3] [15] [] t208329 = true := by
  decide +kernel
def t208328 : CertTree := (.conflictDup 5 7 8 10)
theorem t208328_ok : checkTreeNode 12 85 16 [1,9,2,0,8,6,13,5,15,4,3] [] [] t208328 = true := by
  decide +kernel
def t208327 : CertTree := (.conflictDup 0 4 4 7)
theorem t208327_ok : checkTreeNode 12 85 16 [1,9,2,15,8,6,13,5,0,4,3] [] [] t208327 = true := by
  decide +kernel
def t208326 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208326_ok : checkTreeNode 12 85 16 [1,9,2,0,8,6,13,5,0,4,3] [15] [] t208326 = true := by
  decide +kernel
def t208325 : CertTree := (.conflictDup 4 6 8 10)
theorem t208325_ok : checkTreeNode 12 85 16 [1,8,2,14,13,6,12,5,15,4,3] [] [] t208325 = true := by
  decide +kernel
def t208324 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208324_ok : checkTreeNode 12 85 16 [1,8,2,14,13,6,12,5,0,4,3] [15] [] t208324 = true := by
  decide +kernel
def t208323 : CertTree := (.conflictDup 5 7 8 11)
theorem t208323_ok : checkTreeNode 12 85 16 [1,9,2,0,6,14,8,5,15,4,3] [] [] t208323 = true := by
  decide +kernel
def t208322 : CertTree := (.conflictDup 0 4 5 8)
theorem t208322_ok : checkTreeNode 12 85 16 [1,9,2,15,6,14,8,5,0,4,3] [] [] t208322 = true := by
  decide +kernel
def t208321 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208321_ok : checkTreeNode 12 85 16 [1,9,2,0,6,14,8,5,0,4,3] [15] [] t208321 = true := by
  decide +kernel
def t208320 : CertTree := (.conflictDup 6 8 8 11)
theorem t208320_ok : checkTreeNode 12 85 16 [1,9,2,0,6,8,15,5,13,4,3] [] [] t208320 = true := by
  decide +kernel
def t208319 : CertTree := (.conflictDup 2 4 8 10)
theorem t208319_ok : checkTreeNode 12 85 16 [1,9,2,15,6,8,0,5,13,4,3] [] [] t208319 = true := by
  decide +kernel
def t208318 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208318_ok : checkTreeNode 12 85 16 [1,9,2,0,6,8,0,5,13,4,3] [15] [] t208318 = true := by
  decide +kernel
def t208317 : CertTree := (.conflictDup 4 7 7 11)
theorem t208317_ok : checkTreeNode 12 85 16 [1,9,2,0,6,8,13,5,15,4,3] [] [] t208317 = true := by
  decide +kernel
def t208316 : CertTree := (.conflictDup 1 4 5 8)
theorem t208316_ok : checkTreeNode 12 85 16 [1,9,2,15,6,8,13,5,0,4,3] [] [] t208316 = true := by
  decide +kernel
def t208315 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208315_ok : checkTreeNode 12 85 16 [1,9,2,0,6,8,13,5,0,4,3] [15] [] t208315 = true := by
  decide +kernel
def t201964 : CertTree := (.branch false t208332 [(1,t208333),(7,t208334)])
theorem t201964_ok : checkTreeNode 12 85 15 [1,0,2,11,10,8,6,0,5,4,3] [] [] t201964 = true := by
  dsimp only [t201964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208332_ok,t208333_ok,t208334_ok]
  decide +kernel
def t201963 : CertTree := (.branch false t208329 [(3,t208330),(6,t208331)])
theorem t201963_ok : checkTreeNode 12 85 15 [1,9,2,0,8,6,0,5,13,4,3] [] [] t201963 = true := by
  dsimp only [t201963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208329_ok,t208330_ok,t208331_ok]
  decide +kernel
def t201962 : CertTree := (.branch false t208326 [(3,t208327),(8,t208328)])
theorem t201962_ok : checkTreeNode 12 85 15 [1,9,2,0,8,6,13,5,0,4,3] [] [] t201962 = true := by
  dsimp only [t201962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208326_ok,t208327_ok,t208328_ok]
  decide +kernel
def t201961 : CertTree := (.conflictDup 5 7 8 10)
theorem t201961_ok : checkTreeNode 12 85 15 [1,8,2,0,13,6,12,5,14,4,3] [] [] t201961 = true := by
  decide +kernel
def t201960 : CertTree := (.branch false t208324 [(8,t208325)])
theorem t201960_ok : checkTreeNode 12 85 15 [1,8,2,14,13,6,12,5,0,4,3] [] [] t201960 = true := by
  dsimp only [t201960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208324_ok,t208325_ok]
  decide +kernel
def t201959 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201959_ok : checkTreeNode 12 85 15 [1,8,2,0,13,6,12,5,0,4,3] [14] [] t201959 = true := by
  decide +kernel
def t201958 : CertTree := (.dual 8 [(1,p 0x44831458a41852082902),(2,p 0x318c)] [])
theorem t201958_ok : checkTreeNode 12 85 15 [1,9,2,0,6,0,8,5,14,4,3] [] [] t201958 = true := by
  decide +kernel
def t201957 : CertTree := (.branch false t208321 [(3,t208322),(8,t208323)])
theorem t201957_ok : checkTreeNode 12 85 15 [1,9,2,0,6,14,8,5,0,4,3] [] [] t201957 = true := by
  dsimp only [t201957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208321_ok,t208322_ok,t208323_ok]
  decide +kernel
def t201956 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t201956_ok : checkTreeNode 12 85 15 [1,9,2,14,6,0,8,5,0,4,3] [] [] t201956 = true := by
  decide +kernel
def t201955 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t201955_ok : checkTreeNode 12 85 15 [1,9,2,0,6,0,8,5,0,4,3] [14] [] t201955 = true := by
  decide +kernel
def t201954 : CertTree := (.branch false t208318 [(3,t208319),(6,t208320)])
theorem t201954_ok : checkTreeNode 12 85 15 [1,9,2,0,6,8,0,5,13,4,3] [] [] t201954 = true := by
  dsimp only [t201954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208318_ok,t208319_ok,t208320_ok]
  decide +kernel
def t201953 : CertTree := (.branch false t208315 [(3,t208316),(8,t208317)])
theorem t201953_ok : checkTreeNode 12 85 15 [1,9,2,0,6,8,13,5,0,4,3] [] [] t201953 = true := by
  dsimp only [t201953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208315_ok,t208316_ok,t208317_ok]
  decide +kernel
def t201952 : CertTree := (.conflictDup 4 6 7 9)
theorem t201952_ok : checkTreeNode 12 85 15 [1,8,2,0,6,13,12,5,14,4,3] [] [] t201952 = true := by
  decide +kernel
def t201951 : CertTree := (.conflictDup 1 5 5 8)
theorem t201951_ok : checkTreeNode 12 85 15 [1,8,2,14,6,13,12,5,0,4,3] [] [] t201951 = true := by
  decide +kernel
def t201950 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201950_ok : checkTreeNode 12 85 15 [1,8,2,0,6,13,12,5,0,4,3] [14] [] t201950 = true := by
  decide +kernel
def t187489 : CertTree := (.advance 5 7 t201964)
theorem t187489_ok : checkTreeNode 12 85 14 [1,0,2,11,10,8,6,0,5,4,3] [] [] t187489 = true := by
  dsimp only [t187489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201964_ok]
  decide +kernel
def t187488 : CertTree := (.advance 4 6 t201963)
theorem t187488_ok : checkTreeNode 12 85 14 [1,9,2,0,8,6,0,5,13,4,3] [] [] t187488 = true := by
  dsimp only [t187488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201963_ok]
  decide +kernel
def t187487 : CertTree := (.advance 4 6 t201962)
theorem t187487_ok : checkTreeNode 12 85 14 [1,9,2,0,8,6,13,5,0,4,3] [] [] t187487 = true := by
  dsimp only [t187487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201962_ok]
  decide +kernel
def t187486 : CertTree := (.dual 10002 [(714,p 0x5cb4a0992730839439c8),(715,p 0x2e5a5044839839ca)] [])
theorem t187486_ok : checkTreeNode 12 85 14 [1,9,2,13,8,6,0,5,0,4,3] [] [] t187486 = true := by
  decide +kernel
def t187485 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t187485_ok : checkTreeNode 12 85 14 [1,9,2,0,8,6,0,5,0,4,3] [13] [] t187485 = true := by
  decide +kernel
def t187484 : CertTree := (.conflictDup 6 8 8 10)
theorem t187484_ok : checkTreeNode 12 85 14 [1,8,2,0,0,6,12,5,13,4,3] [] [] t187484 = true := by
  decide +kernel
def t187483 : CertTree := (.branch false t201959 [(3,t201960),(8,t201961)])
theorem t187483_ok : checkTreeNode 12 85 14 [1,8,2,0,13,6,12,5,0,4,3] [] [] t187483 = true := by
  dsimp only [t187483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201959_ok,t201960_ok,t201961_ok]
  decide +kernel
def t187482 : CertTree := (.conflictDup 1 4 5 8)
theorem t187482_ok : checkTreeNode 12 85 14 [1,8,2,13,0,6,12,5,0,4,3] [] [] t187482 = true := by
  decide +kernel
def t187481 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t187481_ok : checkTreeNode 12 85 14 [1,8,2,0,0,6,12,5,0,4,3] [13] [] t187481 = true := by
  decide +kernel
def t187480 : CertTree := (.conflictDup 4 6 7 9)
theorem t187480_ok : checkTreeNode 12 85 14 [1,8,2,0,12,6,0,5,13,4,3] [] [] t187480 = true := by
  decide +kernel
def t187479 : CertTree := (.conflictDup 4 6 6 8)
theorem t187479_ok : checkTreeNode 12 85 14 [1,8,2,0,12,6,13,5,0,4,3] [] [] t187479 = true := by
  decide +kernel
def t187478 : CertTree := (.dual 6 [(1,p 0x172d282241cc)] [])
theorem t187478_ok : checkTreeNode 12 85 14 [1,8,2,13,12,6,0,5,0,4,3] [] [] t187478 = true := by
  decide +kernel
def t187477 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t187477_ok : checkTreeNode 12 85 14 [1,8,2,0,12,6,0,5,0,4,3] [13] [] t187477 = true := by
  decide +kernel
def t187476 : CertTree := (.branch false t201955 [(3,t201956),(5,t201957),(8,t201958)])
theorem t187476_ok : checkTreeNode 12 85 14 [1,9,2,0,6,0,8,5,0,4,3] [] [] t187476 = true := by
  dsimp only [t187476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201955_ok,t201956_ok,t201957_ok,t201958_ok]
  decide +kernel
def t187475 : CertTree := (.advance 4 6 t201954)
theorem t187475_ok : checkTreeNode 12 85 14 [1,9,2,0,6,8,0,5,13,4,3] [] [] t187475 = true := by
  dsimp only [t187475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201954_ok]
  decide +kernel
def t187474 : CertTree := (.advance 4 6 t201953)
theorem t187474_ok : checkTreeNode 12 85 14 [1,9,2,0,6,8,13,5,0,4,3] [] [] t187474 = true := by
  dsimp only [t187474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201953_ok]
  decide +kernel
def t187473 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t187473_ok : checkTreeNode 12 85 14 [1,9,2,13,6,8,0,5,0,4,3] [] [] t187473 = true := by
  decide +kernel
def t187472 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t187472_ok : checkTreeNode 12 85 14 [1,9,2,0,6,8,0,5,0,4,3] [13] [] t187472 = true := by
  decide +kernel
def t187471 : CertTree := (.conflictDup 6 8 8 10)
theorem t187471_ok : checkTreeNode 12 85 14 [1,8,2,0,6,0,12,5,13,4,3] [] [] t187471 = true := by
  decide +kernel
def t187470 : CertTree := (.branch false t201950 [(3,t201951),(8,t201952)])
theorem t187470_ok : checkTreeNode 12 85 14 [1,8,2,0,6,13,12,5,0,4,3] [] [] t187470 = true := by
  dsimp only [t187470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201950_ok,t201951_ok,t201952_ok]
  decide +kernel
def t187469 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062863103186),(1,p 0x318c)] [])
theorem t187469_ok : checkTreeNode 12 85 14 [1,8,2,13,6,0,12,5,0,4,3] [] [] t187469 = true := by
  decide +kernel
def t187468 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t187468_ok : checkTreeNode 12 85 14 [1,8,2,0,6,0,12,5,0,4,3] [13] [] t187468 = true := by
  decide +kernel
def t187467 : CertTree := (.conflictDup 4 6 7 9)
theorem t187467_ok : checkTreeNode 12 85 14 [1,8,2,0,6,12,0,5,13,4,3] [] [] t187467 = true := by
  decide +kernel
def t187466 : CertTree := (.conflictDup 4 6 6 8)
theorem t187466_ok : checkTreeNode 12 85 14 [1,8,2,0,6,12,13,5,0,4,3] [] [] t187466 = true := by
  decide +kernel
def t187465 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t187465_ok : checkTreeNode 12 85 14 [1,8,2,13,6,12,0,5,0,4,3] [] [] t187465 = true := by
  decide +kernel
def t187464 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t187464_ok : checkTreeNode 12 85 14 [1,8,2,0,6,12,0,5,0,4,3] [13] [] t187464 = true := by
  decide +kernel
def t159884 : CertTree := (.advance 2 4 t187489)
theorem t159884_ok : checkTreeNode 12 85 13 [1,0,2,11,10,8,6,0,5,4,3] [] [] t159884 = true := by
  dsimp only [t159884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187489_ok]
  decide +kernel
def t159883 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t159883_ok : checkTreeNode 12 85 13 [1,0,2,8,0,9,6,5,12,4,3] [] [] t159883 = true := by
  decide +kernel
def t159882 : CertTree := (.conflictDup 3 5 5 8)
theorem t159882_ok : checkTreeNode 12 85 13 [1,0,2,8,12,9,6,5,0,4,3] [] [] t159882 = true := by
  decide +kernel
def t159881 : CertTree := (.conflictDup 0 3 5 7)
theorem t159881_ok : checkTreeNode 12 85 13 [1,12,2,8,0,9,6,5,0,4,3] [] [] t159881 = true := by
  decide +kernel
def t159880 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t159880_ok : checkTreeNode 12 85 13 [1,0,2,8,0,9,6,5,0,4,3] [12] [] t159880 = true := by
  decide +kernel
def t159879 : CertTree := (.branch false t187485 [(3,t187486),(6,t187487),(8,t187488)])
theorem t159879_ok : checkTreeNode 12 85 13 [1,9,2,0,8,6,0,5,0,4,3] [] [] t159879 = true := by
  dsimp only [t159879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187485_ok,t187486_ok,t187487_ok,t187488_ok]
  decide +kernel
def t159878 : CertTree := (.dual 10000 [(1667,p 0x111ce61a48841842082102),(1666,p 0x4473986922106)] [])
theorem t159878_ok : checkTreeNode 12 85 13 [1,8,2,0,0,6,0,5,12,4,3] [] [] t159878 = true := by
  decide +kernel
def t159877 : CertTree := (.branch false t187481 [(3,t187482),(4,t187483),(8,t187484)])
theorem t159877_ok : checkTreeNode 12 85 13 [1,8,2,0,0,6,12,5,0,4,3] [] [] t159877 = true := by
  dsimp only [t159877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187481_ok,t187482_ok,t187483_ok,t187484_ok]
  decide +kernel
def t159876 : CertTree := (.branch false t187477 [(3,t187478),(6,t187479),(8,t187480)])
theorem t159876_ok : checkTreeNode 12 85 13 [1,8,2,0,12,6,0,5,0,4,3] [] [] t159876 = true := by
  dsimp only [t159876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187477_ok,t187478_ok,t187479_ok,t187480_ok]
  decide +kernel
def t159875 : CertTree := (.dual 10002 [(1667,p 0xb96941120e61a2948),(3333,p 0x739c294a)] [])
theorem t159875_ok : checkTreeNode 12 85 13 [1,8,2,12,0,6,0,5,0,4,3] [] [] t159875 = true := by
  decide +kernel
def t159874 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t159874_ok : checkTreeNode 12 85 13 [1,8,2,0,0,6,0,5,0,4,3] [12] [] t159874 = true := by
  decide +kernel
def t159873 : CertTree := (.advance 6 8 t187476)
theorem t159873_ok : checkTreeNode 12 85 13 [1,9,2,0,6,0,8,5,0,4,3] [] [] t159873 = true := by
  dsimp only [t159873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187476_ok]
  decide +kernel
def t159872 : CertTree := (.branch false t187472 [(3,t187473),(6,t187474),(8,t187475)])
theorem t159872_ok : checkTreeNode 12 85 13 [1,9,2,0,6,8,0,5,0,4,3] [] [] t159872 = true := by
  dsimp only [t159872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187472_ok,t187473_ok,t187474_ok,t187475_ok]
  decide +kernel
def t159871 : CertTree := (.dual 4 [(1,p 0x44d18c5162906),(2,p 0x1e318c)] [])
theorem t159871_ok : checkTreeNode 12 85 13 [1,8,2,0,6,0,0,5,12,4,3] [] [] t159871 = true := by
  decide +kernel
def t159870 : CertTree := (.branch false t187468 [(3,t187469),(5,t187470),(8,t187471)])
theorem t159870_ok : checkTreeNode 12 85 13 [1,8,2,0,6,0,12,5,0,4,3] [] [] t159870 = true := by
  dsimp only [t159870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187468_ok,t187469_ok,t187470_ok,t187471_ok]
  decide +kernel
def t159869 : CertTree := (.branch false t187464 [(3,t187465),(6,t187466),(8,t187467)])
theorem t159869_ok : checkTreeNode 12 85 13 [1,8,2,0,6,12,0,5,0,4,3] [] [] t159869 = true := by
  dsimp only [t159869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187464_ok,t187465_ok,t187466_ok,t187467_ok]
  decide +kernel
def t159868 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t159868_ok : checkTreeNode 12 85 13 [1,8,2,12,6,0,0,5,0,4,3] [] [] t159868 = true := by
  decide +kernel
def t159867 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t159867_ok : checkTreeNode 12 85 13 [1,8,2,0,6,0,0,5,0,4,3] [12] [] t159867 = true := by
  decide +kernel
def t121211 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t121211_ok : checkTreeNode 12 85 12 [1,0,2,0,10,8,6,11,5,4,3] [] [] t121211 = true := by
  decide +kernel
def t121210 : CertTree := (.advance 8 11 t159884)
theorem t121210_ok : checkTreeNode 12 85 12 [1,0,2,11,10,8,6,0,5,4,3] [] [] t121210 = true := by
  dsimp only [t121210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159884_ok]
  decide +kernel
def t121209 : CertTree := (.conflictDup 0 2 8 11)
theorem t121209_ok : checkTreeNode 12 85 12 [1,11,2,0,10,8,6,0,5,4,3] [] [] t121209 = true := by
  decide +kernel
def t121208 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t121208_ok : checkTreeNode 12 85 12 [1,0,2,0,10,8,6,0,5,4,3] [11] [] t121208 = true := by
  decide +kernel
def t121207 : CertTree := (.conflictDup 5 7 7 9)
theorem t121207_ok : checkTreeNode 12 85 12 [1,0,2,0,8,10,6,11,5,4,3] [] [] t121207 = true := by
  decide +kernel
def t121206 : CertTree := (.dual 16 [(1,p 0x2e5a0e2506162882),(2,p 0x1321070e1882)] [])
theorem t121206_ok : checkTreeNode 12 85 12 [1,0,2,11,8,10,6,0,5,4,3] [] [] t121206 = true := by
  decide +kernel
def t121205 : CertTree := (.conflictDup 0 2 8 11)
theorem t121205_ok : checkTreeNode 12 85 12 [1,11,2,0,8,10,6,0,5,4,3] [] [] t121205 = true := by
  decide +kernel
def t121204 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t121204_ok : checkTreeNode 12 85 12 [1,0,2,0,8,10,6,0,5,4,3] [11] [] t121204 = true := by
  decide +kernel
def t121203 : CertTree := (.conflictDup 4 6 7 9)
theorem t121203_ok : checkTreeNode 12 85 12 [1,0,2,0,10,6,8,11,5,4,3] [] [] t121203 = true := by
  decide +kernel
def t121202 : CertTree := (.dual 5001 [(682,p 0x2e4a0e2106122082),(227,p 0x21080e1882)] [])
theorem t121202_ok : checkTreeNode 12 85 12 [1,0,2,11,10,6,8,0,5,4,3] [] [] t121202 = true := by
  decide +kernel
def t121201 : CertTree := (.conflictDup 0 2 8 11)
theorem t121201_ok : checkTreeNode 12 85 12 [1,11,2,0,10,6,8,0,5,4,3] [] [] t121201 = true := by
  decide +kernel
def t121200 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t121200_ok : checkTreeNode 12 85 12 [1,0,2,0,10,6,8,0,5,4,3] [11] [] t121200 = true := by
  decide +kernel
def t121199 : CertTree := (.conflictDup 5 7 7 9)
theorem t121199_ok : checkTreeNode 12 85 12 [1,0,2,0,8,6,10,11,5,4,3] [] [] t121199 = true := by
  decide +kernel
def t121198 : CertTree := (.dual 10001 [(60,p 0x2e4a0e2106162882),(1145,p 0x2e4a0e2106122082),(60,p 0x2a4a0e2106122082),(181,p 0x26420e2106122082),(120,p 0x112107122082),(121,p 0x1121070e1882)] [])
theorem t121198_ok : checkTreeNode 12 85 12 [1,0,2,11,8,6,10,0,5,4,3] [] [] t121198 = true := by
  decide +kernel
def t121197 : CertTree := (.conflictDup 0 2 8 11)
theorem t121197_ok : checkTreeNode 12 85 12 [1,11,2,0,8,6,10,0,5,4,3] [] [] t121197 = true := by
  decide +kernel
def t121196 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t121196_ok : checkTreeNode 12 85 12 [1,0,2,0,8,6,10,0,5,4,3] [11] [] t121196 = true := by
  decide +kernel
def t121195 : CertTree := (.branch false t159880 [(1,t159881),(4,t159882),(8,t159883)])
theorem t121195_ok : checkTreeNode 12 85 12 [1,0,2,8,0,9,6,5,0,4,3] [] [] t121195 = true := by
  dsimp only [t121195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159880_ok,t159881_ok,t159882_ok,t159883_ok]
  decide +kernel
def t121194 : CertTree := (.advance 0 3 t159879)
theorem t121194_ok : checkTreeNode 12 85 12 [1,9,2,0,8,6,0,5,0,4,3] [] [] t121194 = true := by
  dsimp only [t121194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159879_ok]
  decide +kernel
def t121193 : CertTree := (.conflictDup 5 7 8 10)
theorem t121193_ok : checkTreeNode 12 85 12 [1,0,2,8,0,6,9,5,11,4,3] [] [] t121193 = true := by
  decide +kernel
def t121192 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t121192_ok : checkTreeNode 12 85 12 [1,0,2,8,11,6,9,5,0,4,3] [] [] t121192 = true := by
  decide +kernel
def t121191 : CertTree := (.conflictDup 0 3 6 8)
theorem t121191_ok : checkTreeNode 12 85 12 [1,11,2,8,0,6,9,5,0,4,3] [] [] t121191 = true := by
  decide +kernel
def t121190 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t121190_ok : checkTreeNode 12 85 12 [1,0,2,8,0,6,9,5,0,4,3] [11] [] t121190 = true := by
  decide +kernel
def t121189 : CertTree := (.branch false t159874 [(3,t159875),(4,t159876),(6,t159877),(8,t159878)])
theorem t121189_ok : checkTreeNode 12 85 12 [1,8,2,0,0,6,0,5,0,4,3] [] [] t121189 = true := by
  dsimp only [t121189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159874_ok,t159875_ok,t159876_ok,t159877_ok,t159878_ok]
  decide +kernel
def t121188 : CertTree := (.advance 0 3 t159873)
theorem t121188_ok : checkTreeNode 12 85 12 [1,9,2,0,6,0,8,5,0,4,3] [] [] t121188 = true := by
  dsimp only [t121188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159873_ok]
  decide +kernel
def t121187 : CertTree := (.advance 0 3 t159872)
theorem t121187_ok : checkTreeNode 12 85 12 [1,9,2,0,6,8,0,5,0,4,3] [] [] t121187 = true := by
  dsimp only [t121187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159872_ok]
  decide +kernel
def t121186 : CertTree := (.branch false t159867 [(3,t159868),(5,t159869),(6,t159870),(8,t159871)])
theorem t121186_ok : checkTreeNode 12 85 12 [1,8,2,0,6,0,0,5,0,4,3] [] [] t121186 = true := by
  dsimp only [t121186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159867_ok,t159868_ok,t159869_ok,t159870_ok,t159871_ok]
  decide +kernel
def t84034 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t84034_ok : checkTreeNode 12 85 11 [1,0,2,0,0,8,6,10,5,4,3] [] [] t84034 = true := by
  decide +kernel
def t84033 : CertTree := (.branch false t121208 [(1,t121209),(3,t121210),(7,t121211)])
theorem t84033_ok : checkTreeNode 12 85 11 [1,0,2,0,10,8,6,0,5,4,3] [] [] t84033 = true := by
  dsimp only [t84033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121208_ok,t121209_ok,t121210_ok,t121211_ok]
  decide +kernel
def t84032 : CertTree := (.conflictDup 2 4 8 11)
theorem t84032_ok : checkTreeNode 12 85 11 [1,0,2,10,0,8,6,0,5,4,3] [] [] t84032 = true := by
  decide +kernel
def t84031 : CertTree := (.conflictDup 1 3 8 11)
theorem t84031_ok : checkTreeNode 12 85 11 [1,10,2,0,0,8,6,0,5,4,3] [] [] t84031 = true := by
  decide +kernel
def t84030 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t84030_ok : checkTreeNode 12 85 11 [1,0,2,0,0,8,6,0,5,4,3] [10] [] t84030 = true := by
  decide +kernel
def t84029 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t84029_ok : checkTreeNode 12 85 11 [1,0,2,0,8,0,6,10,5,4,3] [] [] t84029 = true := by
  decide +kernel
def t84028 : CertTree := (.branch false t121204 [(1,t121205),(3,t121206),(7,t121207)])
theorem t84028_ok : checkTreeNode 12 85 11 [1,0,2,0,8,10,6,0,5,4,3] [] [] t84028 = true := by
  dsimp only [t84028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121204_ok,t121205_ok,t121206_ok,t121207_ok]
  decide +kernel
def t84027 : CertTree := (.conflictDup 2 4 8 11)
theorem t84027_ok : checkTreeNode 12 85 11 [1,0,2,10,8,0,6,0,5,4,3] [] [] t84027 = true := by
  decide +kernel
def t84026 : CertTree := (.conflictDup 1 3 8 11)
theorem t84026_ok : checkTreeNode 12 85 11 [1,10,2,0,8,0,6,0,5,4,3] [] [] t84026 = true := by
  decide +kernel
def t84025 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t84025_ok : checkTreeNode 12 85 11 [1,0,2,0,8,0,6,0,5,4,3] [10] [] t84025 = true := by
  decide +kernel
def t84024 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t84024_ok : checkTreeNode 12 85 11 [1,0,2,0,0,6,8,10,5,4,3] [] [] t84024 = true := by
  decide +kernel
def t84023 : CertTree := (.branch false t121200 [(1,t121201),(3,t121202),(7,t121203)])
theorem t84023_ok : checkTreeNode 12 85 11 [1,0,2,0,10,6,8,0,5,4,3] [] [] t84023 = true := by
  dsimp only [t84023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121200_ok,t121201_ok,t121202_ok,t121203_ok]
  decide +kernel
def t84022 : CertTree := (.conflictDup 2 4 8 11)
theorem t84022_ok : checkTreeNode 12 85 11 [1,0,2,10,0,6,8,0,5,4,3] [] [] t84022 = true := by
  decide +kernel
def t84021 : CertTree := (.conflictDup 1 3 8 11)
theorem t84021_ok : checkTreeNode 12 85 11 [1,10,2,0,0,6,8,0,5,4,3] [] [] t84021 = true := by
  decide +kernel
def t84020 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t84020_ok : checkTreeNode 12 85 11 [1,0,2,0,0,6,8,0,5,4,3] [10] [] t84020 = true := by
  decide +kernel
def t84019 : CertTree := (.dual 9999 [(1111,p 0x1320e60e728d1483122082),(278,p 0x1320e60e728b14830e1882),(555,p 0x88e730910830e1882)] [])
theorem t84019_ok : checkTreeNode 12 85 11 [1,0,2,0,8,6,0,10,5,4,3] [] [] t84019 = true := by
  decide +kernel
def t84018 : CertTree := (.branch false t121196 [(1,t121197),(3,t121198),(7,t121199)])
theorem t84018_ok : checkTreeNode 12 85 11 [1,0,2,0,8,6,10,0,5,4,3] [] [] t84018 = true := by
  dsimp only [t84018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121196_ok,t121197_ok,t121198_ok,t121199_ok]
  decide +kernel
def t84017 : CertTree := (.conflictDup 2 4 8 11)
theorem t84017_ok : checkTreeNode 12 85 11 [1,0,2,10,8,6,0,0,5,4,3] [] [] t84017 = true := by
  decide +kernel
def t84016 : CertTree := (.conflictDup 1 3 8 11)
theorem t84016_ok : checkTreeNode 12 85 11 [1,10,2,0,8,6,0,0,5,4,3] [] [] t84016 = true := by
  decide +kernel
def t84015 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t84015_ok : checkTreeNode 12 85 11 [1,0,2,0,8,6,0,0,5,4,3] [10] [] t84015 = true := by
  decide +kernel
def t84014 : CertTree := (.conflictDup 4 6 8 11)
theorem t84014_ok : checkTreeNode 12 85 11 [1,0,2,0,9,8,6,5,10,4,3] [] [] t84014 = true := by
  decide +kernel
def t84013 : CertTree := (.conflictDup 3 5 5 8)
theorem t84013_ok : checkTreeNode 12 85 11 [1,0,2,10,9,8,6,5,0,4,3] [] [] t84013 = true := by
  decide +kernel
def t84012 : CertTree := (.conflictDup 0 2 6 8)
theorem t84012_ok : checkTreeNode 12 85 11 [1,10,2,0,9,8,6,5,0,4,3] [] [] t84012 = true := by
  decide +kernel
def t84011 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t84011_ok : checkTreeNode 12 85 11 [1,0,2,0,9,8,6,5,0,4,3] [10] [] t84011 = true := by
  decide +kernel
def t84010 : CertTree := (.conflictDup 4 6 8 11)
theorem t84010_ok : checkTreeNode 12 85 11 [1,0,2,0,8,9,6,5,10,4,3] [] [] t84010 = true := by
  decide +kernel
def t84009 : CertTree := (.conflictDup 2 5 5 8)
theorem t84009_ok : checkTreeNode 12 85 11 [1,0,2,10,8,9,6,5,0,4,3] [] [] t84009 = true := by
  decide +kernel
def t84008 : CertTree := (.conflictDup 0 2 6 8)
theorem t84008_ok : checkTreeNode 12 85 11 [1,10,2,0,8,9,6,5,0,4,3] [] [] t84008 = true := by
  decide +kernel
def t84007 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t84007_ok : checkTreeNode 12 85 11 [1,0,2,0,8,9,6,5,0,4,3] [10] [] t84007 = true := by
  decide +kernel
def t84006 : CertTree := (.advance 6 8 t121195)
theorem t84006_ok : checkTreeNode 12 85 11 [1,0,2,8,0,9,6,5,0,4,3] [] [] t84006 = true := by
  dsimp only [t84006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121195_ok]
  decide +kernel
def t84005 : CertTree := (.conflictDup 5 7 8 10)
theorem t84005_ok : checkTreeNode 12 85 11 [1,0,2,0,9,6,8,5,10,4,3] [] [] t84005 = true := by
  decide +kernel
def t84004 : CertTree := (.conflictDup 3 5 5 8)
theorem t84004_ok : checkTreeNode 12 85 11 [1,0,2,10,9,6,8,5,0,4,3] [] [] t84004 = true := by
  decide +kernel
def t84003 : CertTree := (.conflictDup 0 3 6 8)
theorem t84003_ok : checkTreeNode 12 85 11 [1,10,2,0,9,6,8,5,0,4,3] [] [] t84003 = true := by
  decide +kernel
def t84002 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t84002_ok : checkTreeNode 12 85 11 [1,0,2,0,9,6,8,5,0,4,3] [10] [] t84002 = true := by
  decide +kernel
def t84001 : CertTree := (.conflictDup 5 7 8 10)
theorem t84001_ok : checkTreeNode 12 85 11 [1,0,2,9,0,6,8,5,10,4,3] [] [] t84001 = true := by
  decide +kernel
def t84000 : CertTree := (.conflictDup 3 5 5 8)
theorem t84000_ok : checkTreeNode 12 85 11 [1,0,2,9,10,6,8,5,0,4,3] [] [] t84000 = true := by
  decide +kernel
def t83999 : CertTree := (.conflictDup 0 3 6 8)
theorem t83999_ok : checkTreeNode 12 85 11 [1,10,2,9,0,6,8,5,0,4,3] [] [] t83999 = true := by
  decide +kernel
def t83998 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t83998_ok : checkTreeNode 12 85 11 [1,0,2,9,0,6,8,5,0,4,3] [10] [] t83998 = true := by
  decide +kernel
def t83997 : CertTree := (.advance 1 3 t121194)
theorem t83997_ok : checkTreeNode 12 85 11 [1,9,2,0,8,6,0,5,0,4,3] [] [] t83997 = true := by
  dsimp only [t83997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121194_ok]
  decide +kernel
def t83996 : CertTree := (.branch false t121190 [(1,t121191),(4,t121192),(8,t121193)])
theorem t83996_ok : checkTreeNode 12 85 11 [1,0,2,8,0,6,9,5,0,4,3] [] [] t83996 = true := by
  dsimp only [t83996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121190_ok,t121191_ok,t121192_ok,t121193_ok]
  decide +kernel
def t83995 : CertTree := (.advance 0 3 t121189)
theorem t83995_ok : checkTreeNode 12 85 11 [1,8,2,0,0,6,0,5,0,4,3] [] [] t83995 = true := by
  dsimp only [t83995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121189_ok]
  decide +kernel
def t83994 : CertTree := (.conflictDup 5 7 8 11)
theorem t83994_ok : checkTreeNode 12 85 11 [1,0,2,0,6,9,8,5,10,4,3] [] [] t83994 = true := by
  decide +kernel
def t83993 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t83993_ok : checkTreeNode 12 85 11 [1,0,2,10,6,9,8,5,0,4,3] [] [] t83993 = true := by
  decide +kernel
def t83992 : CertTree := (.conflictDup 0 3 6 8)
theorem t83992_ok : checkTreeNode 12 85 11 [1,10,2,0,6,9,8,5,0,4,3] [] [] t83992 = true := by
  decide +kernel
def t83991 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83991_ok : checkTreeNode 12 85 11 [1,0,2,0,6,9,8,5,0,4,3] [10] [] t83991 = true := by
  decide +kernel
def t83990 : CertTree := (.advance 1 3 t121188)
theorem t83990_ok : checkTreeNode 12 85 11 [1,9,2,0,6,0,8,5,0,4,3] [] [] t83990 = true := by
  dsimp only [t83990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121188_ok]
  decide +kernel
def t83989 : CertTree := (.advance 1 3 t121187)
theorem t83989_ok : checkTreeNode 12 85 11 [1,9,2,0,6,8,0,5,0,4,3] [] [] t83989 = true := by
  dsimp only [t83989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121187_ok]
  decide +kernel
def t83988 : CertTree := (.advance 0 3 t121186)
theorem t83988_ok : checkTreeNode 12 85 11 [1,8,2,0,6,0,0,5,0,4,3] [] [] t83988 = true := by
  dsimp only [t83988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121186_ok]
  decide +kernel
def t48175 : CertTree := (.branch false t84030 [(1,t84031),(3,t84032),(4,t84033),(7,t84034)])
theorem t48175_ok : checkTreeNode 12 85 10 [1,0,2,0,0,8,6,0,5,4,3] [] [] t48175 = true := by
  dsimp only [t48175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84030_ok,t84031_ok,t84032_ok,t84033_ok,t84034_ok]
  decide +kernel
def t48174 : CertTree := (.branch false t84025 [(1,t84026),(3,t84027),(5,t84028),(7,t84029)])
theorem t48174_ok : checkTreeNode 12 85 10 [1,0,2,0,8,0,6,0,5,4,3] [] [] t48174 = true := by
  dsimp only [t48174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84025_ok,t84026_ok,t84027_ok,t84028_ok,t84029_ok]
  decide +kernel
def t48173 : CertTree := (.branch false t84020 [(1,t84021),(3,t84022),(4,t84023),(7,t84024)])
theorem t48173_ok : checkTreeNode 12 85 10 [1,0,2,0,0,6,8,0,5,4,3] [] [] t48173 = true := by
  dsimp only [t48173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84020_ok,t84021_ok,t84022_ok,t84023_ok,t84024_ok]
  decide +kernel
def t48172 : CertTree := (.branch false t84015 [(1,t84016),(3,t84017),(6,t84018),(7,t84019)])
theorem t48172_ok : checkTreeNode 12 85 10 [1,0,2,0,8,6,0,0,5,4,3] [] [] t48172 = true := by
  dsimp only [t48172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84015_ok,t84016_ok,t84017_ok,t84018_ok,t84019_ok]
  decide +kernel
def t48171 : CertTree := (.conflictDup 5 7 7 9)
theorem t48171_ok : checkTreeNode 12 85 10 [1,0,2,0,0,8,6,5,9,4,3] [] [] t48171 = true := by
  decide +kernel
def t48170 : CertTree := (.branch false t84011 [(1,t84012),(3,t84013),(8,t84014)])
theorem t48170_ok : checkTreeNode 12 85 10 [1,0,2,0,9,8,6,5,0,4,3] [] [] t48170 = true := by
  dsimp only [t48170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84011_ok,t84012_ok,t84013_ok,t84014_ok]
  decide +kernel
def t48169 : CertTree := (.conflictDup 2 4 6 8)
theorem t48169_ok : checkTreeNode 12 85 10 [1,0,2,9,0,8,6,5,0,4,3] [] [] t48169 = true := by
  decide +kernel
def t48168 : CertTree := (.conflictDup 1 3 6 8)
theorem t48168_ok : checkTreeNode 12 85 10 [1,9,2,0,0,8,6,5,0,4,3] [] [] t48168 = true := by
  decide +kernel
def t48167 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48167_ok : checkTreeNode 12 85 10 [1,0,2,0,0,8,6,5,0,4,3] [9] [] t48167 = true := by
  decide +kernel
def t48166 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t48166_ok : checkTreeNode 12 85 10 [1,0,2,0,8,0,6,5,9,4,3] [] [] t48166 = true := by
  decide +kernel
def t48165 : CertTree := (.branch false t84007 [(1,t84008),(3,t84009),(8,t84010)])
theorem t48165_ok : checkTreeNode 12 85 10 [1,0,2,0,8,9,6,5,0,4,3] [] [] t48165 = true := by
  dsimp only [t48165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84007_ok,t84008_ok,t84009_ok,t84010_ok]
  decide +kernel
def t48164 : CertTree := (.conflictDup 2 4 6 8)
theorem t48164_ok : checkTreeNode 12 85 10 [1,0,2,9,8,0,6,5,0,4,3] [] [] t48164 = true := by
  decide +kernel
def t48163 : CertTree := (.conflictDup 1 3 6 8)
theorem t48163_ok : checkTreeNode 12 85 10 [1,9,2,0,8,0,6,5,0,4,3] [] [] t48163 = true := by
  decide +kernel
def t48162 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t48162_ok : checkTreeNode 12 85 10 [1,0,2,0,8,0,6,5,0,4,3] [9] [] t48162 = true := by
  decide +kernel
def t48161 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t48161_ok : checkTreeNode 12 85 10 [1,0,2,8,0,0,6,5,9,4,3] [] [] t48161 = true := by
  decide +kernel
def t48160 : CertTree := (.advance 2 4 t84006)
theorem t48160_ok : checkTreeNode 12 85 10 [1,0,2,8,0,9,6,5,0,4,3] [] [] t48160 = true := by
  dsimp only [t48160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84006_ok]
  decide +kernel
def t48159 : CertTree := (.dual 20 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0xe1882)] [])
theorem t48159_ok : checkTreeNode 12 85 10 [1,0,2,8,9,0,6,5,0,4,3] [] [] t48159 = true := by
  decide +kernel
def t48158 : CertTree := (.conflictDup 1 3 6 8)
theorem t48158_ok : checkTreeNode 12 85 10 [1,9,2,8,0,0,6,5,0,4,3] [] [] t48158 = true := by
  decide +kernel
def t48157 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t48157_ok : checkTreeNode 12 85 10 [1,0,2,8,0,0,6,5,0,4,3] [9] [] t48157 = true := by
  decide +kernel
def t48156 : CertTree := (.conflictDup 6 8 8 10)
theorem t48156_ok : checkTreeNode 12 85 10 [1,0,2,0,0,6,8,5,9,4,3] [] [] t48156 = true := by
  decide +kernel
def t48155 : CertTree := (.branch false t84002 [(1,t84003),(3,t84004),(8,t84005)])
theorem t48155_ok : checkTreeNode 12 85 10 [1,0,2,0,9,6,8,5,0,4,3] [] [] t48155 = true := by
  dsimp only [t48155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84002_ok,t84003_ok,t84004_ok,t84005_ok]
  decide +kernel
def t48154 : CertTree := (.branch false t83998 [(1,t83999),(4,t84000),(8,t84001)])
theorem t48154_ok : checkTreeNode 12 85 10 [1,0,2,9,0,6,8,5,0,4,3] [] [] t48154 = true := by
  dsimp only [t48154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83998_ok,t83999_ok,t84000_ok,t84001_ok]
  decide +kernel
def t48153 : CertTree := (.dual 10 [(1,p 0x2e5a5025271e48841842082102),(1,p 0x1525281a2108),(5,p 0x162108)] [])
theorem t48153_ok : checkTreeNode 12 85 10 [1,9,2,0,0,6,8,5,0,4,3] [] [] t48153 = true := by
  decide +kernel
def t48152 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t48152_ok : checkTreeNode 12 85 10 [1,0,2,0,0,6,8,5,0,4,3] [9] [] t48152 = true := by
  decide +kernel
def t48151 : CertTree := (.conflictDup 4 6 7 9)
theorem t48151_ok : checkTreeNode 12 85 10 [1,0,2,0,8,6,0,5,9,4,3] [] [] t48151 = true := by
  decide +kernel
def t48150 : CertTree := (.conflictDup 4 6 6 8)
theorem t48150_ok : checkTreeNode 12 85 10 [1,0,2,0,8,6,9,5,0,4,3] [] [] t48150 = true := by
  decide +kernel
def t48149 : CertTree := (.dual 10000 [(60,p 0x5cb4a0990730739439c81ce3162882),(181,p 0x5cb4a0990730739439c81ce3122082),(964,p 0x172d282641cc1ce5122082),(60,p 0x1729282641cc1ce5122082),(181,p 0x1725282241cc1ce5122082),(120,p 0x1694911ce6122082),(121,p 0x1294911ce60e1882)] [])
theorem t48149_ok : checkTreeNode 12 85 10 [1,0,2,9,8,6,0,5,0,4,3] [] [] t48149 = true := by
  decide +kernel
def t48148 : CertTree := (.advance 0 2 t83997)
theorem t48148_ok : checkTreeNode 12 85 10 [1,9,2,0,8,6,0,5,0,4,3] [] [] t48148 = true := by
  dsimp only [t48148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83997_ok]
  decide +kernel
def t48147 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t48147_ok : checkTreeNode 12 85 10 [1,0,2,0,8,6,0,5,0,4,3] [9] [] t48147 = true := by
  decide +kernel
def t48146 : CertTree := (.dual 48 [(2,p 0x1724e622394818a3162882),(1,p 0x1320e61e314814a3122082),(2,p 0x890730f18a4122082),(3,p 0x88e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t48146_ok : checkTreeNode 12 85 10 [1,0,2,8,0,6,0,5,9,4,3] [] [] t48146 = true := by
  decide +kernel
def t48145 : CertTree := (.advance 2 4 t83996)
theorem t48145_ok : checkTreeNode 12 85 10 [1,0,2,8,0,6,9,5,0,4,3] [] [] t48145 = true := by
  dsimp only [t48145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83996_ok]
  decide +kernel
def t48144 : CertTree := (.dual 10000 [(60,p 0x5cb4a0990730739439c81ce3162882),(181,p 0x5cb4a0990730739439c81ce3122082),(964,p 0x172d282641cc1ce5122082),(60,p 0x1729282641cc1ce5122082),(181,p 0x1725282241cc1ce5122082),(120,p 0x1694911ce6122082),(121,p 0x1294911ce60e1882)] [])
theorem t48144_ok : checkTreeNode 12 85 10 [1,0,2,8,9,6,0,5,0,4,3] [] [] t48144 = true := by
  decide +kernel
def t48143 : CertTree := (.conflictDup 0 2 2 4)
theorem t48143_ok : checkTreeNode 12 85 10 [1,9,2,8,0,6,0,5,0,4,3] [] [] t48143 = true := by
  decide +kernel
def t48142 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t48142_ok : checkTreeNode 12 85 10 [1,0,2,8,0,6,0,5,0,4,3] [9] [] t48142 = true := by
  decide +kernel
def t48141 : CertTree := (.advance 1 3 t83995)
theorem t48141_ok : checkTreeNode 12 85 10 [1,8,2,0,0,6,0,5,0,4,3] [] [] t48141 = true := by
  dsimp only [t48141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83995_ok]
  decide +kernel
def t48140 : CertTree := (.conflictDup 6 8 8 10)
theorem t48140_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,8,5,9,4,3] [] [] t48140 = true := by
  decide +kernel
def t48139 : CertTree := (.branch false t83991 [(1,t83992),(3,t83993),(8,t83994)])
theorem t48139_ok : checkTreeNode 12 85 10 [1,0,2,0,6,9,8,5,0,4,3] [] [] t48139 = true := by
  dsimp only [t48139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83991_ok,t83992_ok,t83993_ok,t83994_ok]
  decide +kernel
def t48138 : CertTree := (.dual 20 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0xe1882)] [])
theorem t48138_ok : checkTreeNode 12 85 10 [1,0,2,9,6,0,8,5,0,4,3] [] [] t48138 = true := by
  decide +kernel
def t48137 : CertTree := (.advance 0 2 t83990)
theorem t48137_ok : checkTreeNode 12 85 10 [1,9,2,0,6,0,8,5,0,4,3] [] [] t48137 = true := by
  dsimp only [t48137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83990_ok]
  decide +kernel
def t48136 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t48136_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,8,5,0,4,3] [9] [] t48136 = true := by
  decide +kernel
def t48135 : CertTree := (.conflictDup 4 6 7 9)
theorem t48135_ok : checkTreeNode 12 85 10 [1,0,2,0,6,8,0,5,9,4,3] [] [] t48135 = true := by
  decide +kernel
def t48134 : CertTree := (.conflictDup 4 6 6 8)
theorem t48134_ok : checkTreeNode 12 85 10 [1,0,2,0,6,8,9,5,0,4,3] [] [] t48134 = true := by
  decide +kernel
def t48133 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t48133_ok : checkTreeNode 12 85 10 [1,0,2,9,6,8,0,5,0,4,3] [] [] t48133 = true := by
  decide +kernel
def t48132 : CertTree := (.advance 0 2 t83989)
theorem t48132_ok : checkTreeNode 12 85 10 [1,9,2,0,6,8,0,5,0,4,3] [] [] t48132 = true := by
  dsimp only [t48132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83989_ok]
  decide +kernel
def t48131 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t48131_ok : checkTreeNode 12 85 10 [1,0,2,0,6,8,0,5,0,4,3] [9] [] t48131 = true := by
  decide +kernel
def t48130 : CertTree := (.advance 1 3 t83988)
theorem t48130_ok : checkTreeNode 12 85 10 [1,8,2,0,6,0,0,5,0,4,3] [] [] t48130 = true := by
  dsimp only [t48130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83988_ok]
  decide +kernel
def t24666 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t24666_ok : checkTreeNode 12 85 9 [1,0,2,0,0,0,6,8,5,4,3] [] [] t24666 = true := by
  decide +kernel
def t24665 : CertTree := (.advance 8 10 t48175)
theorem t24665_ok : checkTreeNode 12 85 9 [1,0,2,0,0,8,6,0,5,4,3] [] [] t24665 = true := by
  dsimp only [t24665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48175_ok]
  decide +kernel
def t24664 : CertTree := (.advance 8 10 t48174)
theorem t24664_ok : checkTreeNode 12 85 9 [1,0,2,0,8,0,6,0,5,4,3] [] [] t24664 = true := by
  dsimp only [t24664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48174_ok]
  decide +kernel
def t24663 : CertTree := (.dual 10002 [(1667,p 0x5c941c79e294814a3122082),(1666,p 0x1a294a),(1667,p 0x318c)] [])
theorem t24663_ok : checkTreeNode 12 85 9 [1,0,2,8,0,0,6,0,5,4,3] [] [] t24663 = true := by
  decide +kernel
def t24662 : CertTree := (.conflictDup 0 2 8 10)
theorem t24662_ok : checkTreeNode 12 85 9 [1,8,2,0,0,0,6,0,5,4,3] [] [] t24662 = true := by
  decide +kernel
def t24661 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t24661_ok : checkTreeNode 12 85 9 [1,0,2,0,0,0,6,0,5,4,3] [8] [] t24661 = true := by
  decide +kernel
def t24660 : CertTree := (.dual 10001 [(143,p 0x2e59cc4cd1883122082),(857,p 0x2641cc3cd1883122082),(1000,p 0x2239cc34910830e1882)] [])
theorem t24660_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,0,8,5,4,3] [] [] t24660 = true := by
  decide +kernel
def t24659 : CertTree := (.advance 8 10 t48173)
theorem t24659_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,8,0,5,4,3] [] [] t24659 = true := by
  dsimp only [t24659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48173_ok]
  decide +kernel
def t24658 : CertTree := (.advance 8 10 t48172)
theorem t24658_ok : checkTreeNode 12 85 9 [1,0,2,0,8,6,0,0,5,4,3] [] [] t24658 = true := by
  dsimp only [t24658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48172_ok]
  decide +kernel
def t24657 : CertTree := (.dual 10002 [(1364,p 0x5d320e61e314818a3122082),(454,p 0x89e39cc14a50e1882),(909,p 0x39ce)] [])
theorem t24657_ok : checkTreeNode 12 85 9 [1,0,2,8,0,6,0,0,5,4,3] [] [] t24657 = true := by
  decide +kernel
def t24656 : CertTree := (.conflictDup 0 2 8 10)
theorem t24656_ok : checkTreeNode 12 85 9 [1,8,2,0,0,6,0,0,5,4,3] [] [] t24656 = true := by
  decide +kernel
def t24655 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t24655_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,0,0,5,4,3] [8] [] t24655 = true := by
  decide +kernel
def t24654 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t24654_ok : checkTreeNode 12 85 9 [1,0,2,0,0,0,6,5,8,4,3] [] [] t24654 = true := by
  decide +kernel
def t24653 : CertTree := (.branch false t48167 [(1,t48168),(3,t48169),(4,t48170),(8,t48171)])
theorem t24653_ok : checkTreeNode 12 85 9 [1,0,2,0,0,8,6,5,0,4,3] [] [] t24653 = true := by
  dsimp only [t24653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48167_ok,t48168_ok,t48169_ok,t48170_ok,t48171_ok]
  decide +kernel
def t24652 : CertTree := (.branch false t48162 [(1,t48163),(3,t48164),(5,t48165),(8,t48166)])
theorem t24652_ok : checkTreeNode 12 85 9 [1,0,2,0,8,0,6,5,0,4,3] [] [] t24652 = true := by
  dsimp only [t24652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48162_ok,t48163_ok,t48164_ok,t48165_ok,t48166_ok]
  decide +kernel
def t24651 : CertTree := (.branch false t48157 [(1,t48158),(4,t48159),(5,t48160),(8,t48161)])
theorem t24651_ok : checkTreeNode 12 85 9 [1,0,2,8,0,0,6,5,0,4,3] [] [] t24651 = true := by
  dsimp only [t24651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48157_ok,t48158_ok,t48159_ok,t48160_ok,t48161_ok]
  decide +kernel
def t24650 : CertTree := (.conflictDup 0 3 6 8)
theorem t24650_ok : checkTreeNode 12 85 9 [1,8,2,0,0,0,6,5,0,4,3] [] [] t24650 = true := by
  decide +kernel
def t24649 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t24649_ok : checkTreeNode 12 85 9 [1,0,2,0,0,0,6,5,0,4,3] [8] [] t24649 = true := by
  decide +kernel
def t24648 : CertTree := (.dual 10001 [(143,p 0x2e59cc4cd1883122082),(857,p 0x2641cc3cd1883122082),(1000,p 0x2239cc34910830e1882)] [])
theorem t24648_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,0,5,8,4,3] [] [] t24648 = true := by
  decide +kernel
def t24647 : CertTree := (.branch false t48152 [(1,t48153),(3,t48154),(4,t48155),(8,t48156)])
theorem t24647_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,8,5,0,4,3] [] [] t24647 = true := by
  dsimp only [t24647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48152_ok,t48153_ok,t48154_ok,t48155_ok,t48156_ok]
  decide +kernel
def t24646 : CertTree := (.branch false t48147 [(1,t48148),(3,t48149),(6,t48150),(8,t48151)])
theorem t24646_ok : checkTreeNode 12 85 9 [1,0,2,0,8,6,0,5,0,4,3] [] [] t24646 = true := by
  dsimp only [t24646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48147_ok,t48148_ok,t48149_ok,t48150_ok,t48151_ok]
  decide +kernel
def t24645 : CertTree := (.branch false t48142 [(1,t48143),(4,t48144),(6,t48145),(8,t48146)])
theorem t24645_ok : checkTreeNode 12 85 9 [1,0,2,8,0,6,0,5,0,4,3] [] [] t24645 = true := by
  dsimp only [t24645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48142_ok,t48143_ok,t48144_ok,t48145_ok,t48146_ok]
  decide +kernel
def t24644 : CertTree := (.advance 0 2 t48141)
theorem t24644_ok : checkTreeNode 12 85 9 [1,8,2,0,0,6,0,5,0,4,3] [] [] t24644 = true := by
  dsimp only [t24644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48141_ok]
  decide +kernel
def t24643 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t24643_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,0,5,0,4,3] [8] [] t24643 = true := by
  decide +kernel
def t24642 : CertTree := (.dual 10000 [(833,p 0x2688e628b14830e1882),(1667,p 0x2278c628b14830e1882)] [])
theorem t24642_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,0,5,8,4,3] [] [] t24642 = true := by
  decide +kernel
def t24641 : CertTree := (.branch false t48136 [(1,t48137),(3,t48138),(5,t48139),(8,t48140)])
theorem t24641_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,8,5,0,4,3] [] [] t24641 = true := by
  dsimp only [t24641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48136_ok,t48137_ok,t48138_ok,t48139_ok,t48140_ok]
  decide +kernel
def t24640 : CertTree := (.branch false t48131 [(1,t48132),(3,t48133),(6,t48134),(8,t48135)])
theorem t24640_ok : checkTreeNode 12 85 9 [1,0,2,0,6,8,0,5,0,4,3] [] [] t24640 = true := by
  dsimp only [t24640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48131_ok,t48132_ok,t48133_ok,t48134_ok,t48135_ok]
  decide +kernel
def t24639 : CertTree := (.dual 10001 [(417,p 0xb9694174c8314398818c3162882),(833,p 0xb969413447314318818c3162882)] [])
theorem t24639_ok : checkTreeNode 12 85 9 [1,0,2,8,6,0,0,5,0,4,3] [] [] t24639 = true := by
  decide +kernel
def t24638 : CertTree := (.advance 0 2 t48130)
theorem t24638_ok : checkTreeNode 12 85 9 [1,8,2,0,6,0,0,5,0,4,3] [] [] t24638 = true := by
  dsimp only [t24638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48130_ok]
  decide +kernel
def t24637 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t24637_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,0,5,0,4,3] [8] [] t24637 = true := by
  decide +kernel
def t11978 : CertTree := (.branch false t24661 [(1,t24662),(3,t24663),(4,t24664),(5,t24665),(7,t24666)])
theorem t11978_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,6,0,5,4,3] [] [] t11978 = true := by
  dsimp only [t11978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24661_ok,t24662_ok,t24663_ok,t24664_ok,t24665_ok,t24666_ok]
  decide +kernel
def t11977 : CertTree := (.branch false t24655 [(1,t24656),(3,t24657),(4,t24658),(6,t24659),(7,t24660)])
theorem t11977_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,0,0,5,4,3] [] [] t11977 = true := by
  dsimp only [t11977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24655_ok,t24656_ok,t24657_ok,t24658_ok,t24659_ok,t24660_ok]
  decide +kernel
def t11976 : CertTree := (.branch false t24649 [(1,t24650),(3,t24651),(4,t24652),(5,t24653),(8,t24654)])
theorem t11976_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,6,5,0,4,3] [] [] t11976 = true := by
  dsimp only [t11976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24649_ok,t24650_ok,t24651_ok,t24652_ok,t24653_ok,t24654_ok]
  decide +kernel
def t11975 : CertTree := (.branch false t24643 [(1,t24644),(3,t24645),(4,t24646),(6,t24647),(8,t24648)])
theorem t11975_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,0,5,0,4,3] [] [] t11975 = true := by
  dsimp only [t11975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24643_ok,t24644_ok,t24645_ok,t24646_ok,t24647_ok,t24648_ok]
  decide +kernel
def t11974 : CertTree := (.branch false t24637 [(1,t24638),(3,t24639),(5,t24640),(6,t24641),(8,t24642)])
theorem t11974_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,0,5,0,4,3] [] [] t11974 = true := by
  dsimp only [t11974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24637_ok,t24638_ok,t24639_ok,t24640_ok,t24641_ok,t24642_ok]
  decide +kernel
def t4967 : CertTree := (.dual 10002 [(909,p 0x55144d1883122082),(455,p 0x4513cb1483122082),(454,p 0x3cd14a50e1882)] [])
theorem t4967_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,6,5,4,3] [] [] t4967 = true := by
  decide +kernel
def t4966 : CertTree := (.advance 9 11 t11978)
theorem t4966_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,6,0,5,4,3] [] [] t4966 = true := by
  dsimp only [t4966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11978_ok]
  decide +kernel
def t4965 : CertTree := (.advance 9 11 t11977)
theorem t4965_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,0,0,5,4,3] [] [] t4965 = true := by
  dsimp only [t4965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11977_ok]
  decide +kernel
def t4964 : CertTree := (.dual 4 [(1,p 0xaa278e628b14830e1882)] [])
theorem t4964_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,0,0,5,4,3] [] [] t4964 = true := by
  decide +kernel
def t4963 : CertTree := (.dual 10002 [(476,p 0xba689e314818a3122082),(476,p 0xba689e314814a3122082),(477,p 0xba679e314814a3122082),(238,p 0x99e79a294814a3122082),(714,p 0x1e318c)] [])
theorem t4963_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,0,0,5,4,3] [] [] t4963 = true := by
  decide +kernel
def t4962 : CertTree := (.conflictDup 0 2 9 11)
theorem t4962_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,0,0,5,4,3] [] [] t4962 = true := by
  decide +kernel
def t4961 : CertTree := (.dual 48 [(2,p 0x175d344f1883162882),(1,p 0x174d13cd1483122082),(2,p 0x174513cd1083122082),(3,p 0x4513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t4961_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,0,5,4,3] [6] [] t4961 = true := by
  decide +kernel
def t4960 : CertTree := (.dual 10002 [(909,p 0x55144d1883122082),(455,p 0x4513cb1483122082),(454,p 0x3cd14a50e1882)] [])
theorem t4960_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,5,6,4,3] [] [] t4960 = true := by
  decide +kernel
def t4959 : CertTree := (.advance 9 11 t11976)
theorem t4959_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,6,5,0,4,3] [] [] t4959 = true := by
  dsimp only [t4959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11976_ok]
  decide +kernel
def t4958 : CertTree := (.advance 9 11 t11975)
theorem t4958_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,0,5,0,4,3] [] [] t4958 = true := by
  dsimp only [t4958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11975_ok]
  decide +kernel
def t4957 : CertTree := (.advance 9 11 t11974)
theorem t4957_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,0,5,0,4,3] [] [] t4957 = true := by
  dsimp only [t4957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11974_ok]
  decide +kernel
def t4956 : CertTree := (.dual 40 [(2,p 0x172d282689e314818a3162882),(3,p 0x172d282689e314814a3122082),(1,p 0x1729282289a294814a3122082),(4,p 0x1e318c),(2,p 0x39ce)] [])
theorem t4956_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,0,5,0,4,3] [] [] t4956 = true := by
  decide +kernel
def t4955 : CertTree := (.conflictDup 0 2 9 11)
theorem t4955_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,0,5,0,4,3] [] [] t4955 = true := by
  decide +kernel
def t4954 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f1883162882),(1,p 0x2e5a504d13cd1483122082),(2,p 0x2e5a504513cd1083122082),(3,p 0x1694913cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t4954_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,0,5,0,4,3] [6] [] t4954 = true := by
  decide +kernel
def t1740 : CertTree := (.dual 9 [(1,p 0x175cb524baa99e39482c518828c2),(1,p 0x5ca528318c),(1,p 0x2e5294)] [])
theorem t1740_ok : checkTreeNode 12 85 6 [1,3,0,2,0,0,0,0,5,0,0] [] [] t1740 = true := by
  decide +kernel
def t1739 : CertTree := (.dual 10003 [(1429,p 0x175d72d282689e39482c418820c2),(1428,p 0x2e5294)] [])
theorem t1739_ok : checkTreeNode 12 85 6 [1,3,0,2,0,0,0,5,0,0,0] [] [] t1739 = true := by
  decide +kernel
def t1738 : CertTree := (.dual 9999 [(667,p 0x175d75ca41c99e39482c518828c2),(666,p 0x175d754941c89e394824418820c2),(2000,p 0x2e5294)] [])
theorem t1738_ok : checkTreeNode 12 85 6 [1,3,0,2,0,0,5,0,0,0,0] [] [] t1738 = true := by
  decide +kernel
def t1737 : CertTree := (.dual 10003 [(1429,p 0x175d75d320e61e39482c418820c2),(1428,p 0x2e5294)] [])
theorem t1737_ok : checkTreeNode 12 85 6 [1,3,0,2,0,5,0,0,0,0,0] [] [] t1737 = true := by
  decide +kernel
def t1736 : CertTree := (.dual 9999 [(690,p 0x175d75d74c8314398834518828c2),(344,p 0x175d75d33c731439882c518828c2),(345,p 0x2eba689e318c),(345,p 0x175494a4318c),(345,p 0x5ca528318c)] [])
theorem t1736_ok : checkTreeNode 12 85 6 [1,3,0,2,5,0,0,0,0,0,0] [] [] t1736 = true := by
  decide +kernel
def t1735 : CertTree := (.dual 48 [(2,p 0x175d75d74d11ca40c51852882942),(1,p 0x5d75d74d13c62902946),(2,p 0x2ebaeba289e3148),(3,p 0x2ebae8a279a2948),(1,p 0x172d4a2279a294a),(15,p 0x5ad6)] [])
theorem t1735_ok : checkTreeNode 12 85 6 [1,3,5,2,0,0,0,0,0,0,0] [] [] t1735 = true := by
  decide +kernel
def t1734 : CertTree := (.dual 48 [(2,p 0x2ebaebae9a2394834518828c2),(1,p 0x2ebaeba689e31482c418820c2),(2,p 0x2ebaeba289e314824418820c2),(3,p 0x2ebae8a279a29481c318818c2),(1,p 0x172d4a2279a294a),(15,p 0x5ad6)] [])
theorem t1734_ok : checkTreeNode 12 85 6 [1,3,0,2,0,0,0,0,0,0,0] [5] [] t1734 = true := by
  decide +kernel
def t1733 : CertTree := (.branch false t4961 [(1,t4962),(3,t4963),(4,t4964),(5,t4965),(6,t4966),(7,t4967)])
theorem t1733_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,0,5,4,3] [] [] t1733 = true := by
  dsimp only [t1733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4961_ok,t4962_ok,t4963_ok,t4964_ok,t4965_ok,t4966_ok,t4967_ok]
  decide +kernel
def t1732 : CertTree := (.branch false t4954 [(1,t4955),(3,t4956),(4,t4957),(5,t4958),(6,t4959),(8,t4960)])
theorem t1732_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,0,5,0,4,3] [] [] t1732 = true := by
  dsimp only [t1732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4954_ok,t4955_ok,t4956_ok,t4957_ok,t4958_ok,t4959_ok,t4960_ok]
  decide +kernel
end Pure12L85
