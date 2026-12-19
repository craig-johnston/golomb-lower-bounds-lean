import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202088 : CertTree := (.conflictDup 5 7 7 10)
theorem t202088_ok : checkTreeNode 12 85 15 [1,5,11,0,2,7,14,3,10,8,4] [] [] t202088 = true := by
  decide +kernel
def t202087 : CertTree := (.conflictDup 2 4 7 11)
theorem t202087_ok : checkTreeNode 12 85 15 [1,5,11,14,2,7,0,3,10,8,4] [] [] t202087 = true := by
  decide +kernel
def t202086 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t202086_ok : checkTreeNode 12 85 15 [1,5,11,0,2,7,0,3,10,8,4] [14] [] t202086 = true := by
  decide +kernel
def t187882 : CertTree := (.conflictDup 4 7 8 11)
theorem t187882_ok : checkTreeNode 12 85 14 [1,6,10,0,2,12,8,3,13,5,4] [] [] t187882 = true := by
  decide +kernel
def t187881 : CertTree := (.conflictDup 2 4 5 8)
theorem t187881_ok : checkTreeNode 12 85 14 [1,6,10,13,2,12,8,3,0,5,4] [] [] t187881 = true := by
  decide +kernel
def t187880 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t187880_ok : checkTreeNode 12 85 14 [1,6,10,0,2,12,8,3,0,5,4] [13] [] t187880 = true := by
  decide +kernel
def t187879 : CertTree := (.conflictDup 4 7 8 11)
theorem t187879_ok : checkTreeNode 12 85 14 [1,6,11,0,2,8,12,3,13,5,4] [] [] t187879 = true := by
  decide +kernel
def t187878 : CertTree := (.conflictDup 3 5 6 8)
theorem t187878_ok : checkTreeNode 12 85 14 [1,6,11,13,2,8,12,3,0,5,4] [] [] t187878 = true := by
  decide +kernel
def t187877 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t187877_ok : checkTreeNode 12 85 14 [1,6,11,0,2,8,12,3,0,5,4] [13] [] t187877 = true := by
  decide +kernel
def t187876 : CertTree := (.conflictDup 6 8 8 10)
theorem t187876_ok : checkTreeNode 12 85 14 [1,5,0,0,2,8,13,3,9,7,4] [] [] t187876 = true := by
  decide +kernel
def t187875 : CertTree := (.conflictDup 3 6 7 11)
theorem t187875_ok : checkTreeNode 12 85 14 [1,5,0,13,2,8,0,3,9,7,4] [] [] t187875 = true := by
  decide +kernel
def t187874 : CertTree := (.conflictDup 0 3 7 10)
theorem t187874_ok : checkTreeNode 12 85 14 [1,5,13,0,2,8,0,3,9,7,4] [] [] t187874 = true := by
  decide +kernel
def t187873 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t187873_ok : checkTreeNode 12 85 14 [1,5,0,0,2,8,0,3,9,7,4] [13] [] t187873 = true := by
  decide +kernel
def t187872 : CertTree := (.branch false t202086 [(3,t202087),(6,t202088)])
theorem t187872_ok : checkTreeNode 12 85 14 [1,5,11,0,2,7,0,3,10,8,4] [] [] t187872 = true := by
  dsimp only [t187872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202086_ok,t202087_ok,t202088_ok]
  decide +kernel
def t187871 : CertTree := (.conflictDup 5 8 8 11)
theorem t187871_ok : checkTreeNode 12 85 14 [1,5,10,0,2,7,13,3,11,8,4] [] [] t187871 = true := by
  decide +kernel
def t187870 : CertTree := (.conflictDup 2 4 8 11)
theorem t187870_ok : checkTreeNode 12 85 14 [1,5,10,13,2,7,0,3,11,8,4] [] [] t187870 = true := by
  decide +kernel
def t187869 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t187869_ok : checkTreeNode 12 85 14 [1,5,10,0,2,7,0,3,11,8,4] [13] [] t187869 = true := by
  decide +kernel
def t160579 : CertTree := (.conflictDup 0 3 8 10)
theorem t160579_ok : checkTreeNode 12 85 13 [1,6,10,0,2,0,8,3,12,5,4] [] [] t160579 = true := by
  decide +kernel
def t160578 : CertTree := (.branch false t187880 [(3,t187881),(8,t187882)])
theorem t160578_ok : checkTreeNode 12 85 13 [1,6,10,0,2,12,8,3,0,5,4] [] [] t160578 = true := by
  dsimp only [t160578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187880_ok,t187881_ok,t187882_ok]
  decide +kernel
def t160577 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873103186)] [])
theorem t160577_ok : checkTreeNode 12 85 13 [1,6,10,12,2,0,8,3,0,5,4] [] [] t160577 = true := by
  decide +kernel
def t160576 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t160576_ok : checkTreeNode 12 85 13 [1,6,10,0,2,0,8,3,0,5,4] [12] [] t160576 = true := by
  decide +kernel
def t160575 : CertTree := (.conflictDup 5 7 8 11)
theorem t160575_ok : checkTreeNode 12 85 13 [1,6,0,0,2,8,12,3,11,5,4] [] [] t160575 = true := by
  decide +kernel
def t160574 : CertTree := (.conflictDup 3 5 7 9)
theorem t160574_ok : checkTreeNode 12 85 13 [1,6,0,12,2,8,0,3,11,5,4] [] [] t160574 = true := by
  decide +kernel
def t160573 : CertTree := (.conflictDup 0 3 7 10)
theorem t160573_ok : checkTreeNode 12 85 13 [1,6,12,0,2,8,0,3,11,5,4] [] [] t160573 = true := by
  decide +kernel
def t160572 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t160572_ok : checkTreeNode 12 85 13 [1,6,0,0,2,8,0,3,11,5,4] [12] [] t160572 = true := by
  decide +kernel
def t160571 : CertTree := (.conflictDup 4 7 8 11)
theorem t160571_ok : checkTreeNode 12 85 13 [1,6,0,0,2,8,11,3,12,5,4] [] [] t160571 = true := by
  decide +kernel
def t160570 : CertTree := (.conflictDup 3 5 6 8)
theorem t160570_ok : checkTreeNode 12 85 13 [1,6,0,12,2,8,11,3,0,5,4] [] [] t160570 = true := by
  decide +kernel
def t160569 : CertTree := (.conflictDup 0 3 5 7)
theorem t160569_ok : checkTreeNode 12 85 13 [1,6,12,0,2,8,11,3,0,5,4] [] [] t160569 = true := by
  decide +kernel
def t160568 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t160568_ok : checkTreeNode 12 85 13 [1,6,0,0,2,8,11,3,0,5,4] [12] [] t160568 = true := by
  decide +kernel
def t160567 : CertTree := (.conflictDup 3 6 8 11)
theorem t160567_ok : checkTreeNode 12 85 13 [1,6,0,11,2,8,0,3,12,5,4] [] [] t160567 = true := by
  decide +kernel
def t160566 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t160566_ok : checkTreeNode 12 85 13 [1,6,0,11,2,8,12,3,0,5,4] [] [] t160566 = true := by
  decide +kernel
def t160565 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t160565_ok : checkTreeNode 12 85 13 [1,6,12,11,2,8,0,3,0,5,4] [] [] t160565 = true := by
  decide +kernel
def t160564 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160564_ok : checkTreeNode 12 85 13 [1,6,0,11,2,8,0,3,0,5,4] [12] [] t160564 = true := by
  decide +kernel
def t160563 : CertTree := (.conflictDup 1 3 8 10)
theorem t160563_ok : checkTreeNode 12 85 13 [1,6,11,0,2,8,0,3,12,5,4] [] [] t160563 = true := by
  decide +kernel
def t160562 : CertTree := (.branch false t187877 [(3,t187878),(8,t187879)])
theorem t160562_ok : checkTreeNode 12 85 13 [1,6,11,0,2,8,12,3,0,5,4] [] [] t160562 = true := by
  dsimp only [t160562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187877_ok,t187878_ok,t187879_ok]
  decide +kernel
def t160561 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t160561_ok : checkTreeNode 12 85 13 [1,6,11,12,2,8,0,3,0,5,4] [] [] t160561 = true := by
  decide +kernel
def t160560 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t160560_ok : checkTreeNode 12 85 13 [1,6,11,0,2,8,0,3,0,5,4] [12] [] t160560 = true := by
  decide +kernel
def t160559 : CertTree := (.dual 9998 [(476,p 0x4c8314398834518828c2),(476,p 0x448314398834518828c2),(477,p 0x34631418c6)] [])
theorem t160559_ok : checkTreeNode 12 85 13 [1,6,0,8,2,0,12,3,11,5,4] [] [] t160559 = true := by
  decide +kernel
def t160558 : CertTree := (.conflictDup 4 6 7 9)
theorem t160558_ok : checkTreeNode 12 85 13 [1,6,0,8,2,12,0,3,11,5,4] [] [] t160558 = true := by
  decide +kernel
def t160557 : CertTree := (.conflictDup 2 4 8 11)
theorem t160557_ok : checkTreeNode 12 85 13 [1,6,12,8,2,0,0,3,11,5,4] [] [] t160557 = true := by
  decide +kernel
def t160556 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160556_ok : checkTreeNode 12 85 13 [1,6,0,8,2,0,0,3,11,5,4] [12] [] t160556 = true := by
  decide +kernel
def t160555 : CertTree := (.branch false t187873 [(2,t187874),(3,t187875),(6,t187876)])
theorem t160555_ok : checkTreeNode 12 85 13 [1,5,0,0,2,8,0,3,9,7,4] [] [] t160555 = true := by
  dsimp only [t160555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187873_ok,t187874_ok,t187875_ok,t187876_ok]
  decide +kernel
def t160554 : CertTree := (.conflictDup 0 3 7 9)
theorem t160554_ok : checkTreeNode 12 85 13 [1,5,9,0,2,8,0,3,12,7,4] [] [] t160554 = true := by
  decide +kernel
def t160553 : CertTree := (.conflictDup 0 3 6 8)
theorem t160553_ok : checkTreeNode 12 85 13 [1,5,9,0,2,8,12,3,0,7,4] [] [] t160553 = true := by
  decide +kernel
def t160552 : CertTree := (.conflictDup 1 3 3 5)
theorem t160552_ok : checkTreeNode 12 85 13 [1,5,9,12,2,8,0,3,0,7,4] [] [] t160552 = true := by
  decide +kernel
def t160551 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t160551_ok : checkTreeNode 12 85 13 [1,5,9,0,2,8,0,3,0,7,4] [12] [] t160551 = true := by
  decide +kernel
def t160550 : CertTree := (.advance 7 9 t187872)
theorem t160550_ok : checkTreeNode 12 85 13 [1,5,11,0,2,7,0,3,10,8,4] [] [] t160550 = true := by
  dsimp only [t160550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187872_ok]
  decide +kernel
def t160549 : CertTree := (.branch false t187869 [(3,t187870),(6,t187871)])
theorem t160549_ok : checkTreeNode 12 85 13 [1,5,10,0,2,7,0,3,11,8,4] [] [] t160549 = true := by
  dsimp only [t160549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187869_ok,t187870_ok,t187871_ok]
  decide +kernel
def t122260 : CertTree := (.conflictDup 0 3 7 9)
theorem t122260_ok : checkTreeNode 12 85 12 [1,7,6,0,2,10,0,3,11,5,4] [] [] t122260 = true := by
  decide +kernel
def t122259 : CertTree := (.conflictDup 0 3 6 8)
theorem t122259_ok : checkTreeNode 12 85 12 [1,7,6,0,2,10,11,3,0,5,4] [] [] t122259 = true := by
  decide +kernel
def t122258 : CertTree := (.conflictDup 1 3 3 5)
theorem t122258_ok : checkTreeNode 12 85 12 [1,7,6,11,2,10,0,3,0,5,4] [] [] t122258 = true := by
  decide +kernel
def t122257 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t122257_ok : checkTreeNode 12 85 12 [1,7,6,0,2,10,0,3,0,5,4] [11] [] t122257 = true := by
  decide +kernel
def t122256 : CertTree := (.branch false t160576 [(3,t160577),(5,t160578),(8,t160579)])
theorem t122256_ok : checkTreeNode 12 85 12 [1,6,10,0,2,0,8,3,0,5,4] [] [] t122256 = true := by
  dsimp only [t122256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160576_ok,t160577_ok,t160578_ok,t160579_ok]
  decide +kernel
def t122255 : CertTree := (.branch false t160572 [(2,t160573),(3,t160574),(6,t160575)])
theorem t122255_ok : checkTreeNode 12 85 12 [1,6,0,0,2,8,0,3,11,5,4] [] [] t122255 = true := by
  dsimp only [t122255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160572_ok,t160573_ok,t160574_ok,t160575_ok]
  decide +kernel
def t122254 : CertTree := (.branch false t160568 [(2,t160569),(3,t160570),(8,t160571)])
theorem t122254_ok : checkTreeNode 12 85 12 [1,6,0,0,2,8,11,3,0,5,4] [] [] t122254 = true := by
  dsimp only [t122254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160568_ok,t160569_ok,t160570_ok,t160571_ok]
  decide +kernel
def t122253 : CertTree := (.branch false t160564 [(2,t160565),(6,t160566),(8,t160567)])
theorem t122253_ok : checkTreeNode 12 85 12 [1,6,0,11,2,8,0,3,0,5,4] [] [] t122253 = true := by
  dsimp only [t122253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160564_ok,t160565_ok,t160566_ok,t160567_ok]
  decide +kernel
def t122252 : CertTree := (.branch false t160560 [(3,t160561),(6,t160562),(8,t160563)])
theorem t122252_ok : checkTreeNode 12 85 12 [1,6,11,0,2,8,0,3,0,5,4] [] [] t122252 = true := by
  dsimp only [t122252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160560_ok,t160561_ok,t160562_ok,t160563_ok]
  decide +kernel
def t122251 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122251_ok : checkTreeNode 12 85 12 [1,6,0,0,2,8,0,3,0,5,4] [11] [] t122251 = true := by
  decide +kernel
def t122250 : CertTree := (.branch false t160556 [(2,t160557),(5,t160558),(6,t160559)])
theorem t122250_ok : checkTreeNode 12 85 12 [1,6,0,8,2,0,0,3,11,5,4] [] [] t122250 = true := by
  dsimp only [t122250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160556_ok,t160557_ok,t160558_ok,t160559_ok]
  decide +kernel
def t122249 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2),(1,p 0x318c)] [])
theorem t122249_ok : checkTreeNode 12 85 12 [1,6,0,8,2,0,11,3,0,5,4] [] [] t122249 = true := by
  decide +kernel
def t122248 : CertTree := (.dual 20 [(1,p 0x5cb4a0b90730839441c834518828c2),(1,p 0x5cb4a0a90730839439c834518828c2)] [])
theorem t122248_ok : checkTreeNode 12 85 12 [1,6,0,8,2,11,0,3,0,5,4] [] [] t122248 = true := by
  decide +kernel
def t122247 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t122247_ok : checkTreeNode 12 85 12 [1,6,11,8,2,0,0,3,0,5,4] [] [] t122247 = true := by
  decide +kernel
def t122246 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t122246_ok : checkTreeNode 12 85 12 [1,6,0,8,2,0,0,3,0,5,4] [11] [] t122246 = true := by
  decide +kernel
def t122245 : CertTree := (.conflictDup 1 3 7 9)
theorem t122245_ok : checkTreeNode 12 85 12 [1,6,8,0,2,0,10,3,11,5,4] [] [] t122245 = true := by
  decide +kernel
def t122244 : CertTree := (.conflictDup 4 6 6 8)
theorem t122244_ok : checkTreeNode 12 85 12 [1,6,8,0,2,11,10,3,0,5,4] [] [] t122244 = true := by
  decide +kernel
def t122243 : CertTree := (.conflictDup 3 5 6 8)
theorem t122243_ok : checkTreeNode 12 85 12 [1,6,8,11,2,0,10,3,0,5,4] [] [] t122243 = true := by
  decide +kernel
def t122242 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t122242_ok : checkTreeNode 12 85 12 [1,6,8,0,2,0,10,3,0,5,4] [11] [] t122242 = true := by
  decide +kernel
def t122241 : CertTree := (.conflictDup 1 3 7 9)
theorem t122241_ok : checkTreeNode 12 85 12 [1,6,8,0,2,10,0,3,11,5,4] [] [] t122241 = true := by
  decide +kernel
def t122240 : CertTree := (.conflictDup 1 3 6 8)
theorem t122240_ok : checkTreeNode 12 85 12 [1,6,8,0,2,10,11,3,0,5,4] [] [] t122240 = true := by
  decide +kernel
def t122239 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t122239_ok : checkTreeNode 12 85 12 [1,6,8,11,2,10,0,3,0,5,4] [] [] t122239 = true := by
  decide +kernel
def t122238 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t122238_ok : checkTreeNode 12 85 12 [1,6,8,0,2,10,0,3,0,5,4] [11] [] t122238 = true := by
  decide +kernel
def t122237 : CertTree := (.advance 7 9 t160555)
theorem t122237_ok : checkTreeNode 12 85 12 [1,5,0,0,2,8,0,3,9,7,4] [] [] t122237 = true := by
  dsimp only [t122237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160555_ok]
  decide +kernel
def t122236 : CertTree := (.branch false t160551 [(3,t160552),(6,t160553),(8,t160554)])
theorem t122236_ok : checkTreeNode 12 85 12 [1,5,9,0,2,8,0,3,0,7,4] [] [] t122236 = true := by
  dsimp only [t122236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160551_ok,t160552_ok,t160553_ok,t160554_ok]
  decide +kernel
def t122235 : CertTree := (.conflictDup 5 7 8 10)
theorem t122235_ok : checkTreeNode 12 85 12 [1,5,0,0,2,7,11,3,10,8,4] [] [] t122235 = true := by
  decide +kernel
def t122234 : CertTree := (.conflictDup 3 5 7 9)
theorem t122234_ok : checkTreeNode 12 85 12 [1,5,0,11,2,7,0,3,10,8,4] [] [] t122234 = true := by
  decide +kernel
def t122233 : CertTree := (.advance 9 11 t160550)
theorem t122233_ok : checkTreeNode 12 85 12 [1,5,11,0,2,7,0,3,10,8,4] [] [] t122233 = true := by
  dsimp only [t122233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160550_ok]
  decide +kernel
def t122232 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122232_ok : checkTreeNode 12 85 12 [1,5,0,0,2,7,0,3,10,8,4] [11] [] t122232 = true := by
  decide +kernel
def t122231 : CertTree := (.advance 9 11 t160549)
theorem t122231_ok : checkTreeNode 12 85 12 [1,5,10,0,2,7,0,3,11,8,4] [] [] t122231 = true := by
  dsimp only [t122231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160549_ok]
  decide +kernel
def t122230 : CertTree := (.dual 10006 [(139,p 0x2e5a502d2716930b49488c41862083102),(417,p 0x2e5a502d2712930949488c41862083102),(1111,p 0x5494a02908)] [])
theorem t122230_ok : checkTreeNode 12 85 12 [1,5,10,0,2,7,11,3,0,8,4] [] [] t122230 = true := by
  decide +kernel
def t122229 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t122229_ok : checkTreeNode 12 85 12 [1,5,10,11,2,7,0,3,0,8,4] [] [] t122229 = true := by
  decide +kernel
def t122228 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t122228_ok : checkTreeNode 12 85 12 [1,5,10,0,2,7,0,3,0,8,4] [11] [] t122228 = true := by
  decide +kernel
def t85296 : CertTree := (.conflictDup 1 3 7 9)
theorem t85296_ok : checkTreeNode 12 85 11 [1,7,6,0,2,0,0,3,10,5,4] [] [] t85296 = true := by
  decide +kernel
def t85295 : CertTree := (.conflictDup 1 3 6 8)
theorem t85295_ok : checkTreeNode 12 85 11 [1,7,6,0,2,0,10,3,0,5,4] [] [] t85295 = true := by
  decide +kernel
def t85294 : CertTree := (.branch false t122257 [(3,t122258),(6,t122259),(8,t122260)])
theorem t85294_ok : checkTreeNode 12 85 11 [1,7,6,0,2,10,0,3,0,5,4] [] [] t85294 = true := by
  dsimp only [t85294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122257_ok,t122258_ok,t122259_ok,t122260_ok]
  decide +kernel
def t85293 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t85293_ok : checkTreeNode 12 85 11 [1,7,6,10,2,0,0,3,0,5,4] [] [] t85293 = true := by
  decide +kernel
def t85292 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85292_ok : checkTreeNode 12 85 11 [1,7,6,0,2,0,0,3,0,5,4] [10] [] t85292 = true := by
  decide +kernel
def t85291 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85291_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,8,3,10,5,4] [] [] t85291 = true := by
  decide +kernel
def t85290 : CertTree := (.dual 9997 [(833,p 0x5cb4a05a4e292612929134518828c2),(1667,p 0x18c6)] [])
theorem t85290_ok : checkTreeNode 12 85 11 [1,6,0,0,2,10,8,3,0,5,4] [] [] t85290 = true := by
  decide +kernel
def t85289 : CertTree := (.dual 10002 [(968,p 0x5cb4a05a4e448314398834518828c2),(322,p 0x2a4a5034631418c6),(323,p 0x25291a318a)] [])
theorem t85289_ok : checkTreeNode 12 85 11 [1,6,0,10,2,0,8,3,0,5,4] [] [] t85289 = true := by
  decide +kernel
def t85288 : CertTree := (.advance 6 8 t122256)
theorem t85288_ok : checkTreeNode 12 85 11 [1,6,10,0,2,0,8,3,0,5,4] [] [] t85288 = true := by
  dsimp only [t85288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122256_ok]
  decide +kernel
def t85287 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t85287_ok : checkTreeNode 12 85 11 [1,6,0,0,2,0,8,3,0,5,4] [10] [] t85287 = true := by
  decide +kernel
def t85286 : CertTree := (.branch false t122251 [(2,t122252),(3,t122253),(6,t122254),(8,t122255)])
theorem t85286_ok : checkTreeNode 12 85 11 [1,6,0,0,2,8,0,3,0,5,4] [] [] t85286 = true := by
  dsimp only [t85286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122251_ok,t122252_ok,t122253_ok,t122254_ok,t122255_ok]
  decide +kernel
def t85285 : CertTree := (.branch false t122246 [(2,t122247),(5,t122248),(6,t122249),(8,t122250)])
theorem t85285_ok : checkTreeNode 12 85 11 [1,6,0,8,2,0,0,3,0,5,4] [] [] t85285 = true := by
  dsimp only [t85285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122246_ok,t122247_ok,t122248_ok,t122249_ok,t122250_ok]
  decide +kernel
def t85284 : CertTree := (.conflictDup 0 3 8 10)
theorem t85284_ok : checkTreeNode 12 85 11 [1,6,8,0,2,0,0,3,10,5,4] [] [] t85284 = true := by
  decide +kernel
def t85283 : CertTree := (.branch false t122242 [(3,t122243),(5,t122244),(8,t122245)])
theorem t85283_ok : checkTreeNode 12 85 11 [1,6,8,0,2,0,10,3,0,5,4] [] [] t85283 = true := by
  dsimp only [t85283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122242_ok,t122243_ok,t122244_ok,t122245_ok]
  decide +kernel
def t85282 : CertTree := (.branch false t122238 [(3,t122239),(6,t122240),(8,t122241)])
theorem t85282_ok : checkTreeNode 12 85 11 [1,6,8,0,2,10,0,3,0,5,4] [] [] t85282 = true := by
  dsimp only [t85282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122238_ok,t122239_ok,t122240_ok,t122241_ok]
  decide +kernel
def t85281 : CertTree := (.dual 10002 [(968,p 0x172d282e89062873103186),(322,p 0x5494a079a318a),(323,p 0x25291a318a)] [])
theorem t85281_ok : checkTreeNode 12 85 11 [1,6,8,10,2,0,0,3,0,5,4] [] [] t85281 = true := by
  decide +kernel
def t85280 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85280_ok : checkTreeNode 12 85 11 [1,6,8,0,2,0,0,3,0,5,4] [10] [] t85280 = true := by
  decide +kernel
def t85279 : CertTree := (.advance 9 11 t122237)
theorem t85279_ok : checkTreeNode 12 85 11 [1,5,0,0,2,8,0,3,9,7,4] [] [] t85279 = true := by
  dsimp only [t85279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122237_ok]
  decide +kernel
def t85278 : CertTree := (.advance 9 11 t122236)
theorem t85278_ok : checkTreeNode 12 85 11 [1,5,9,0,2,8,0,3,0,7,4] [] [] t85278 = true := by
  dsimp only [t85278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122236_ok]
  decide +kernel
def t85277 : CertTree := (.branch false t122232 [(2,t122233),(3,t122234),(6,t122235)])
theorem t85277_ok : checkTreeNode 12 85 11 [1,5,0,0,2,7,0,3,10,8,4] [] [] t85277 = true := by
  dsimp only [t85277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122232_ok,t122233_ok,t122234_ok,t122235_ok]
  decide +kernel
def t85276 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292614929134618830c2),(277,p 0xb92940b1c318818c2),(834,p 0x14948b1c318818c2)] [])
theorem t85276_ok : checkTreeNode 12 85 11 [1,5,0,0,2,7,10,3,0,8,4] [] [] t85276 = true := by
  decide +kernel
def t85275 : CertTree := (.conflictDup 3 5 9 11)
theorem t85275_ok : checkTreeNode 12 85 11 [1,5,0,10,2,7,0,3,0,8,4] [] [] t85275 = true := by
  decide +kernel
def t85274 : CertTree := (.branch false t122228 [(3,t122229),(6,t122230),(8,t122231)])
theorem t85274_ok : checkTreeNode 12 85 11 [1,5,10,0,2,7,0,3,0,8,4] [] [] t85274 = true := by
  dsimp only [t85274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122228_ok,t122229_ok,t122230_ok,t122231_ok]
  decide +kernel
def t85273 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t85273_ok : checkTreeNode 12 85 11 [1,5,0,0,2,7,0,3,0,8,4] [10] [] t85273 = true := by
  decide +kernel
def t49367 : CertTree := (.branch false t85292 [(3,t85293),(5,t85294),(6,t85295),(8,t85296)])
theorem t49367_ok : checkTreeNode 12 85 10 [1,7,6,0,2,0,0,3,0,5,4] [] [] t49367 = true := by
  dsimp only [t49367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85292_ok,t85293_ok,t85294_ok,t85295_ok,t85296_ok]
  decide +kernel
def t49366 : CertTree := (.branch false t85287 [(2,t85288),(3,t85289),(5,t85290),(8,t85291)])
theorem t49366_ok : checkTreeNode 12 85 10 [1,6,0,0,2,0,8,3,0,5,4] [] [] t49366 = true := by
  dsimp only [t49366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85287_ok,t85288_ok,t85289_ok,t85290_ok,t85291_ok]
  decide +kernel
def t49365 : CertTree := (.advance 4 6 t85286)
theorem t49365_ok : checkTreeNode 12 85 10 [1,6,0,0,2,8,0,3,0,5,4] [] [] t49365 = true := by
  dsimp only [t49365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85286_ok]
  decide +kernel
def t49364 : CertTree := (.advance 3 5 t85285)
theorem t49364_ok : checkTreeNode 12 85 10 [1,6,0,8,2,0,0,3,0,5,4] [] [] t49364 = true := by
  dsimp only [t49364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85285_ok]
  decide +kernel
def t49363 : CertTree := (.branch false t85280 [(3,t85281),(5,t85282),(6,t85283),(8,t85284)])
theorem t49363_ok : checkTreeNode 12 85 10 [1,6,8,0,2,0,0,3,0,5,4] [] [] t49363 = true := by
  dsimp only [t49363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85280_ok,t85281_ok,t85282_ok,t85283_ok,t85284_ok]
  decide +kernel
def t49362 : CertTree := (.advance 4 6 t85279)
theorem t49362_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,0,3,9,7,4] [] [] t49362 = true := by
  dsimp only [t49362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85279_ok]
  decide +kernel
def t49361 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292614929134618830c2),(833,p 0xa92940b1c318818c2),(278,p 0x12948b1c318818c2)] [])
theorem t49361_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,9,3,0,7,4] [] [] t49361 = true := by
  decide +kernel
def t49360 : CertTree := (.conflictDup 3 5 9 11)
theorem t49360_ok : checkTreeNode 12 85 10 [1,5,0,9,2,8,0,3,0,7,4] [] [] t49360 = true := by
  decide +kernel
def t49359 : CertTree := (.advance 4 6 t85278)
theorem t49359_ok : checkTreeNode 12 85 10 [1,5,9,0,2,8,0,3,0,7,4] [] [] t49359 = true := by
  dsimp only [t49359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85278_ok]
  decide +kernel
def t49358 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t49358_ok : checkTreeNode 12 85 10 [1,5,0,0,2,8,0,3,0,7,4] [9] [] t49358 = true := by
  decide +kernel
def t49357 : CertTree := (.dual 20 [(1,p 0x153c731458a41852082902),(4,p 0x113c63142908),(2,p 0xf3463142908)] [])
theorem t49357_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,0,3,9,7,4] [] [] t49357 = true := by
  decide +kernel
def t49356 : CertTree := (.dual 9 [(1,p 0x5cb4a0524e44831468a41852082902),(1,p 0x25291a318a)] [])
theorem t49356_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,9,3,0,7,4] [] [] t49356 = true := by
  decide +kernel
def t49355 : CertTree := (.conflictDup 4 6 9 11)
theorem t49355_ok : checkTreeNode 12 85 10 [1,5,8,0,2,9,0,3,0,7,4] [] [] t49355 = true := by
  decide +kernel
def t49354 : CertTree := (.conflictDup 3 5 9 11)
theorem t49354_ok : checkTreeNode 12 85 10 [1,5,8,9,2,0,0,3,0,7,4] [] [] t49354 = true := by
  decide +kernel
def t49353 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t49353_ok : checkTreeNode 12 85 10 [1,5,8,0,2,0,0,3,0,7,4] [9] [] t49353 = true := by
  decide +kernel
def t49352 : CertTree := (.branch false t85273 [(2,t85274),(3,t85275),(6,t85276),(8,t85277)])
theorem t49352_ok : checkTreeNode 12 85 10 [1,5,0,0,2,7,0,3,0,8,4] [] [] t49352 = true := by
  dsimp only [t49352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85273_ok,t85274_ok,t85275_ok,t85276_ok,t85277_ok]
  decide +kernel
def t25486 : CertTree := (.advance 9 11 t49367)
theorem t25486_ok : checkTreeNode 12 85 9 [1,7,6,0,2,0,0,3,0,5,4] [] [] t25486 = true := by
  dsimp only [t25486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49367_ok]
  decide +kernel
def t25485 : CertTree := (.dual 10002 [(417,p 0x2e990628f2c518828c2),(416,p 0x2278c628b1c318818c2),(1667,p 0x2268c628b1c318818c2),(833,p 0xf3463142908)] [])
theorem t25485_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,0,3,8,5,4] [] [] t25485 = true := by
  decide +kernel
def t25484 : CertTree := (.advance 9 11 t49366)
theorem t25484_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,8,3,0,5,4] [] [] t25484 = true := by
  dsimp only [t25484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49366_ok]
  decide +kernel
def t25483 : CertTree := (.advance 9 11 t49365)
theorem t25483_ok : checkTreeNode 12 85 9 [1,6,0,0,2,8,0,3,0,5,4] [] [] t25483 = true := by
  dsimp only [t25483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49365_ok]
  decide +kernel
def t25482 : CertTree := (.advance 9 11 t49364)
theorem t25482_ok : checkTreeNode 12 85 9 [1,6,0,8,2,0,0,3,0,5,4] [] [] t25482 = true := by
  dsimp only [t25482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49364_ok]
  decide +kernel
def t25481 : CertTree := (.advance 9 11 t49363)
theorem t25481_ok : checkTreeNode 12 85 9 [1,6,8,0,2,0,0,3,0,5,4] [] [] t25481 = true := by
  dsimp only [t25481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49363_ok]
  decide +kernel
def t25480 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t25480_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,0,3,0,5,4] [8] [] t25480 = true := by
  decide +kernel
def t25479 : CertTree := (.conflictDup 7 9 9 11)
theorem t25479_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,3,8,7,4] [] [] t25479 = true := by
  decide +kernel
def t25478 : CertTree := (.conflictDup 6 8 9 11)
theorem t25478_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,8,3,0,7,4] [] [] t25478 = true := by
  decide +kernel
def t25477 : CertTree := (.branch false t49358 [(2,t49359),(3,t49360),(6,t49361),(8,t49362)])
theorem t25477_ok : checkTreeNode 12 85 9 [1,5,0,0,2,8,0,3,0,7,4] [] [] t25477 = true := by
  dsimp only [t25477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49358_ok,t49359_ok,t49360_ok,t49361_ok,t49362_ok]
  decide +kernel
def t25476 : CertTree := (.dual 9999 [(169,p 0xb9694174c9314418834618830c2),(339,p 0xb9694174c8314398834518828c2),(509,p 0xb96941544831431882c518828c2),(339,p 0x1325281a318a)] [])
theorem t25476_ok : checkTreeNode 12 85 9 [1,5,0,8,2,0,0,3,0,7,4] [] [] t25476 = true := by
  decide +kernel
def t25475 : CertTree := (.branch false t49353 [(3,t49354),(5,t49355),(6,t49356),(8,t49357)])
theorem t25475_ok : checkTreeNode 12 85 9 [1,5,8,0,2,0,0,3,0,7,4] [] [] t25475 = true := by
  dsimp only [t25475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49353_ok,t49354_ok,t49355_ok,t49356_ok,t49357_ok]
  decide +kernel
def t25474 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t25474_ok : checkTreeNode 12 85 9 [1,5,0,0,2,0,0,3,0,7,4] [8] [] t25474 = true := by
  decide +kernel
def t25473 : CertTree := (.advance 4 6 t49352)
theorem t25473_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,0,3,0,8,4] [] [] t25473 = true := by
  dsimp only [t25473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49352_ok]
  decide +kernel
def t25472 : CertTree := (.dual 10003 [(370,p 0x172d4916a4172ce614729134618830c2),(371,p 0x172d4916a41524e612728f34618830c2),(1111,p 0xa52818c6),(2222,p 0x5294)] [])
theorem t25472_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,0,3,8,0,4] [] [] t25472 = true := by
  decide +kernel
def t25471 : CertTree := (.dual 16 [(1,p 0x175cb4a05a4e292612929134518828c2),(2,p 0x2e992940b1c318818c2)] [])
theorem t25471_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,8,3,0,0,4] [] [] t25471 = true := by
  decide +kernel
def t25470 : CertTree := (.dual 9998 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t25470_ok : checkTreeNode 12 85 9 [1,5,0,8,2,7,0,3,0,0,4] [] [] t25470 = true := by
  decide +kernel
def t25469 : CertTree := (.dual 10 [(1,p 0x175cb4a0a92730939468c41852082902)] [])
theorem t25469_ok : checkTreeNode 12 85 9 [1,5,8,0,2,7,0,3,0,0,4] [] [] t25469 = true := by
  decide +kernel
def t25468 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t25468_ok : checkTreeNode 12 85 9 [1,5,0,0,2,7,0,3,0,0,4] [8] [] t25468 = true := by
  decide +kernel
def t12496 : CertTree := (.dual 9999 [(1111,p 0x2688e628d1483122082),(278,p 0x2688e628b14830e1882),(555,p 0x89e318a14840e1882)] [])
theorem t12496_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,0,3,7,5,4] [] [] t12496 = true := by
  decide +kernel
def t12495 : CertTree := (.dual 9998 [(833,p 0xb96940b49c990628f1883162882),(278,p 0xb94940949c890628b10830e1882),(1111,p 0xa1082)] [])
theorem t12495_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,7,3,0,5,4] [] [] t12495 = true := by
  decide +kernel
def t12494 : CertTree := (.conflictDup 4 6 9 11)
theorem t12494_ok : checkTreeNode 12 85 8 [1,0,6,0,2,7,0,3,0,5,4] [] [] t12494 = true := by
  decide +kernel
def t12493 : CertTree := (.conflictDup 3 5 9 11)
theorem t12493_ok : checkTreeNode 12 85 8 [1,0,6,7,2,0,0,3,0,5,4] [] [] t12493 = true := by
  decide +kernel
def t12492 : CertTree := (.advance 0 2 t25486)
theorem t12492_ok : checkTreeNode 12 85 8 [1,7,6,0,2,0,0,3,0,5,4] [] [] t12492 = true := by
  dsimp only [t12492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25486_ok]
  decide +kernel
def t12491 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t12491_ok : checkTreeNode 12 85 8 [1,0,6,0,2,0,0,3,0,5,4] [7] [] t12491 = true := by
  decide +kernel
def t12490 : CertTree := (.branch false t25480 [(2,t25481),(3,t25482),(5,t25483),(6,t25484),(8,t25485)])
theorem t12490_ok : checkTreeNode 12 85 8 [1,6,0,0,2,0,0,3,0,5,4] [] [] t12490 = true := by
  dsimp only [t12490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25480_ok,t25481_ok,t25482_ok,t25483_ok,t25484_ok,t25485_ok]
  decide +kernel
def t12489 : CertTree := (.conflictDup 7 9 9 11)
theorem t12489_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,0,3,7,6,4] [] [] t12489 = true := by
  decide +kernel
def t12488 : CertTree := (.conflictDup 6 8 9 11)
theorem t12488_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,7,3,0,6,4] [] [] t12488 = true := by
  decide +kernel
def t12487 : CertTree := (.dual 10003 [(571,p 0xb96941320e610728d1883162882),(858,p 0xb96941320e610728d14830e1882)] [])
theorem t12487_ok : checkTreeNode 12 85 8 [1,0,5,0,2,7,0,3,0,6,4] [] [] t12487 = true := by
  decide +kernel
def t12486 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t12486_ok : checkTreeNode 12 85 8 [1,0,5,7,2,0,0,3,0,6,4] [] [] t12486 = true := by
  decide +kernel
def t12485 : CertTree := (.dual 10 [(1,p 0xb96941544831468c41852082902),(1,p 0x4c94a089a318a)] [])
theorem t12485_ok : checkTreeNode 12 85 8 [1,7,5,0,2,0,0,3,0,6,4] [] [] t12485 = true := by
  decide +kernel
def t12484 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t12484_ok : checkTreeNode 12 85 8 [1,0,5,0,2,0,0,3,0,6,4] [7] [] t12484 = true := by
  decide +kernel
def t12483 : CertTree := (.branch false t25474 [(2,t25475),(3,t25476),(5,t25477),(6,t25478),(8,t25479)])
theorem t12483_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,0,3,0,7,4] [] [] t12483 = true := by
  dsimp only [t12483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25474_ok,t25475_ok,t25476_ok,t25477_ok,t25478_ok,t25479_ok]
  decide +kernel
def t12482 : CertTree := (.dual 10004 [(765,p 0x2e5a922d482e992628d34518828c2),(59,p 0x2e5a922d4826890628d34518828c2),(588,p 0x2e5a922d482268c628d1c318818c2)] [])
theorem t12482_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,0,3,7,0,4] [] [] t12482 = true := by
  decide +kernel
def t12481 : CertTree := (.dual 10003 [(455,p 0x2eb96940b49c992628f34518828c2),(454,p 0x2eb96940a49c890628d2c518828c2),(455,p 0x175494a078e628b1c318818c2)] [])
theorem t12481_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,7,3,0,0,4] [] [] t12481 = true := by
  decide +kernel
def t12480 : CertTree := (.branch false t25468 [(2,t25469),(3,t25470),(6,t25471),(8,t25472),(9,t25473)])
theorem t12480_ok : checkTreeNode 12 85 8 [1,5,0,0,2,7,0,3,0,0,4] [] [] t12480 = true := by
  dsimp only [t12480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25468_ok,t25469_ok,t25470_ok,t25471_ok,t25472_ok,t25473_ok]
  decide +kernel
def t12479 : CertTree := (.dual 10000 [(615,p 0x2eb9694174c8314418834518828c2),(308,p 0x2eb96941344731431882c518828c2),(154,p 0x2eb96941344631431882c418820c2),(615,p 0x5c94a4318c)] [])
theorem t12479_ok : checkTreeNode 12 85 8 [1,5,0,7,2,0,0,3,0,0,4] [] [] t12479 = true := by
  decide +kernel
def t12478 : CertTree := (.dual 9 [(1,p 0x2eb96941344831468a41852082902),(1,p 0x174c94a089a318a)] [])
theorem t12478_ok : checkTreeNode 12 85 8 [1,5,7,0,2,0,0,3,0,0,4] [] [] t12478 = true := by
  decide +kernel
def t12477 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t12477_ok : checkTreeNode 12 85 8 [1,5,0,0,2,0,0,3,0,0,4] [7] [] t12477 = true := by
  decide +kernel
def t5335 : CertTree := (.conflictDup 7 9 9 11)
theorem t5335_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,3,6,5,4] [] [] t5335 = true := by
  decide +kernel
def t5334 : CertTree := (.conflictDup 6 8 9 11)
theorem t5334_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,6,3,0,5,4] [] [] t5334 = true := by
  decide +kernel
def t5333 : CertTree := (.dual 50 [(2,p 0x172d282641cc20e51a6962882),(6,p 0x172d282241cc20e51a58e1882),(5,p 0xa1082)] [])
theorem t5333_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,0,3,0,5,4] [] [] t5333 = true := by
  decide +kernel
def t5332 : CertTree := (.dual 10 [(1,p 0x172d282e89062873106962882),(1,p 0x4a5218c60a1082)] [])
theorem t5332_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,0,3,0,5,4] [] [] t5332 = true := by
  decide +kernel
def t5331 : CertTree := (.branch false t12491 [(1,t12492),(3,t12493),(5,t12494),(6,t12495),(8,t12496)])
theorem t5331_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,0,3,0,5,4] [] [] t5331 = true := by
  dsimp only [t5331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12491_ok,t12492_ok,t12493_ok,t12494_ok,t12495_ok,t12496_ok]
  decide +kernel
def t5330 : CertTree := (.advance 0 2 t12490)
theorem t5330_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,0,3,0,5,4] [] [] t5330 = true := by
  dsimp only [t5330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12490_ok]
  decide +kernel
def t5329 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t5329_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,3,0,5,4] [6] [] t5329 = true := by
  decide +kernel
def t5328 : CertTree := (.branch false t12484 [(1,t12485),(3,t12486),(5,t12487),(6,t12488),(8,t12489)])
theorem t5328_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,3,0,6,4] [] [] t5328 = true := by
  dsimp only [t5328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12484_ok,t12485_ok,t12486_ok,t12487_ok,t12488_ok,t12489_ok]
  decide +kernel
def t5327 : CertTree := (.dual 10002 [(106,p 0x2e5a922d482a992628d1883162882),(1064,p 0x2e5a922d482688e628d1483122082),(373,p 0x2e5a922d482688e628b14830e1882),(319,p 0x5a943cd18c50e1882)] [])
theorem t5327_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,3,6,0,4] [] [] t5327 = true := by
  decide +kernel
def t5326 : CertTree := (.dual 10000 [(217,p 0x2eb96940b49c990628f1883162882),(761,p 0x2eb96940b49c990628d1883162882),(218,p 0xb92948f18c50e1882),(326,p 0x5a9418c60e1882)] [])
theorem t5326_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,6,3,0,0,4] [] [] t5326 = true := by
  decide +kernel
def t5325 : CertTree := (.dual 10000 [(833,p 0x2eb96941324e610728d1883162882),(417,p 0x2eb96941320e610728b14830e1882),(417,p 0x2e4a521ce70e1882)] [])
theorem t5325_ok : checkTreeNode 12 85 7 [1,0,5,0,2,6,0,3,0,0,4] [] [] t5325 = true := by
  decide +kernel
def t5324 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t5324_ok : checkTreeNode 12 85 7 [1,0,5,6,2,0,0,3,0,0,4] [] [] t5324 = true := by
  decide +kernel
def t5323 : CertTree := (.dual 10003 [(526,p 0x2eb96941544831468c41852082902),(527,p 0x2eb96941344831468a41852082902),(1052,p 0x174c94a089a318a),(1053,p 0x5294)] [])
theorem t5323_ok : checkTreeNode 12 85 7 [1,6,5,0,2,0,0,3,0,0,4] [] [] t5323 = true := by
  decide +kernel
def t5322 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t5322_ok : checkTreeNode 12 85 7 [1,0,5,0,2,0,0,3,0,0,4] [6] [] t5322 = true := by
  decide +kernel
def t5321 : CertTree := (.branch false t12477 [(2,t12478),(3,t12479),(5,t12480),(6,t12481),(8,t12482),(9,t12483)])
theorem t5321_ok : checkTreeNode 12 85 7 [1,5,0,0,2,0,0,3,0,0,4] [] [] t5321 = true := by
  dsimp only [t5321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12477_ok,t12478_ok,t12479_ok,t12480_ok,t12481_ok,t12482_ok,t12483_ok]
  decide +kernel
def t1905 : CertTree := (.branch false t5329 [(1,t5330),(2,t5331),(3,t5332),(5,t5333),(6,t5334),(8,t5335)])
theorem t1905_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,3,0,5,4] [] [] t1905 = true := by
  dsimp only [t1905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5329_ok,t5330_ok,t5331_ok,t5332_ok,t5333_ok,t5334_ok,t5335_ok]
  decide +kernel
def t1904 : CertTree := (.dual 10001 [(164,p 0x5cb5245a9055324c51a6962882),(984,p 0x5cb5245a904d11cc51a5922082),(491,p 0x5cb5245a904cf1cc51a38e1882)] [])
theorem t1904_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,3,5,0,4] [] [] t1904 = true := by
  decide +kernel
def t1903 : CertTree := (.dual 10002 [(57,p 0x5d72d281693972cc5228a24082),(227,p 0x5d72d2816939324c51e6962882),(398,p 0x5d72d2816939324c51e5962882),(227,p 0x5d72d2816939320c51e5962882),(114,p 0x5a9418c61238a1082),(966,p 0xb52838a1082),(113,p 0x2d4a0a1082)] [])
theorem t1903_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,5,3,0,0,4] [] [] t1903 = true := by
  decide +kernel
def t1902 : CertTree := (.dual 10001 [(326,p 0x5d72d282e51cc24e52269a3082),(217,p 0x5d72d282641cc20e51a6962882),(653,p 0x5d72d282241cc20e51a58e1882),(326,p 0x174c94a038a1082),(326,p 0xb52838a1082),(543,p 0x294a0a1082)] [])
theorem t1902_ok : checkTreeNode 12 85 6 [1,0,0,0,2,5,0,3,0,0,4] [] [] t1902 = true := by
  decide +kernel
def t1901 : CertTree := (.dual 10002 [(741,p 0x5d72d282e99062883106962882),(370,p 0x5d72d282278c62863105922082),(370,p 0x2e4a5218c60a1082)] [])
theorem t1901_ok : checkTreeNode 12 85 6 [1,0,0,5,2,0,0,3,0,0,4] [] [] t1901 = true := by
  decide +kernel
def t1900 : CertTree := (.branch false t5322 [(1,t5323),(3,t5324),(5,t5325),(6,t5326),(8,t5327),(9,t5328)])
theorem t1900_ok : checkTreeNode 12 85 6 [1,0,5,0,2,0,0,3,0,0,4] [] [] t1900 = true := by
  dsimp only [t1900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5322_ok,t5323_ok,t5324_ok,t5325_ok,t5326_ok,t5327_ok,t5328_ok]
  decide +kernel
def t1899 : CertTree := (.advance 0 2 t5321)
theorem t1899_ok : checkTreeNode 12 85 6 [1,5,0,0,2,0,0,3,0,0,4] [] [] t1899 = true := by
  dsimp only [t1899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5321_ok]
  decide +kernel
def t1898 : CertTree := (.dual 48 [(2,p 0xbae5a505d320c51e6962882),(1,p 0xbae5a504d11cc51a5922082),(2,p 0xbae5a504511cc51a4922082),(3,p 0x2e5a5244f18c51638e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t1898_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,3,0,0,4] [5] [] t1898 = true := by
  decide +kernel
def t536 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d320c51e6962882),(1,p 0x2e5ad45d74d11cc51a5922082),(2,p 0x2e5ad45d74511cc51a4922082),(3,p 0x2e5ad45d144f18c51638e1882),(1,p 0x5cb5a889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t536_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,0,0,0,3,0] [4] [] t536 = true := by
  decide +kernel
def t526 : CertTree := (.branch false t1898 [(1,t1899),(2,t1900),(3,t1901),(5,t1902),(6,t1903),(8,t1904),(9,t1905)])
theorem t526_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,0,3,0,0,4] [] [] t526 = true := by
  dsimp only [t526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1898_ok,t1899_ok,t1900_ok,t1901_ok,t1902_ok,t1903_ok,t1904_ok,t1905_ok]
  decide +kernel
end Pure12L85
