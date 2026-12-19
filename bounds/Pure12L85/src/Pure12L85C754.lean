import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210229 : CertTree := (.conflictDup 3 5 7 9)
theorem t210229_ok : checkTreeNode 12 85 17 [1,2,10,16,6,11,7,8,14,5,4] [] [] t210229 = true := by
  decide +kernel
def t210228 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210228_ok : checkTreeNode 12 85 17 [1,2,10,0,6,11,7,8,14,5,4] [16] [] t210228 = true := by
  decide +kernel
def t210227 : CertTree := (.conflictDup 0 3 8 11)
theorem t210227_ok : checkTreeNode 12 85 17 [1,2,16,8,6,7,11,12,10,5,4] [] [] t210227 = true := by
  decide +kernel
def t210226 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210226_ok : checkTreeNode 12 85 17 [1,2,0,8,6,7,11,12,10,5,4] [16] [] t210226 = true := by
  decide +kernel
def t208213 : CertTree := (.branch false t210228 [(3,t210229)])
theorem t208213_ok : checkTreeNode 12 85 16 [1,2,10,0,6,11,7,8,14,5,4] [] [] t208213 = true := by
  dsimp only [t208213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210228_ok,t210229_ok]
  decide +kernel
def t208212 : CertTree := (.branch false t210226 [(2,t210227)])
theorem t208212_ok : checkTreeNode 12 85 16 [1,2,0,8,6,7,11,12,10,5,4] [] [] t208212 = true := by
  dsimp only [t208212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210226_ok,t210227_ok]
  decide +kernel
def t201840 : CertTree := (.conflictDup 5 7 8 10)
theorem t201840_ok : checkTreeNode 12 85 15 [1,2,10,0,6,11,8,7,14,5,4] [] [] t201840 = true := by
  decide +kernel
def t201839 : CertTree := (.conflictDup 1 4 5 8)
theorem t201839_ok : checkTreeNode 12 85 15 [1,2,10,14,6,11,8,7,0,5,4] [] [] t201839 = true := by
  decide +kernel
def t201838 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201838_ok : checkTreeNode 12 85 15 [1,2,10,0,6,11,8,7,0,5,4] [14] [] t201838 = true := by
  decide +kernel
def t201837 : CertTree := (.conflictDup 1 4 8 11)
theorem t201837_ok : checkTreeNode 12 85 15 [1,2,10,11,6,0,8,7,14,5,4] [] [] t201837 = true := by
  decide +kernel
def t201836 : CertTree := (.conflictDup 1 5 5 8)
theorem t201836_ok : checkTreeNode 12 85 15 [1,2,10,11,6,14,8,7,0,5,4] [] [] t201836 = true := by
  decide +kernel
def t201835 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t201835_ok : checkTreeNode 12 85 15 [1,2,10,11,6,0,8,7,0,5,4] [14] [] t201835 = true := by
  decide +kernel
def t201834 : CertTree := (.advance 6 8 t208213)
theorem t201834_ok : checkTreeNode 12 85 15 [1,2,10,0,6,11,7,8,14,5,4] [] [] t201834 = true := by
  dsimp only [t201834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208213_ok]
  decide +kernel
def t201833 : CertTree := (.conflictDup 1 4 5 8)
theorem t201833_ok : checkTreeNode 12 85 15 [1,2,10,14,6,11,7,8,0,5,4] [] [] t201833 = true := by
  decide +kernel
def t201832 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201832_ok : checkTreeNode 12 85 15 [1,2,10,0,6,11,7,8,0,5,4] [14] [] t201832 = true := by
  decide +kernel
def t201831 : CertTree := (.conflictDup 1 4 8 11)
theorem t201831_ok : checkTreeNode 12 85 15 [1,2,10,11,6,0,7,8,14,5,4] [] [] t201831 = true := by
  decide +kernel
def t201830 : CertTree := (.conflictDup 1 5 5 8)
theorem t201830_ok : checkTreeNode 12 85 15 [1,2,10,11,6,14,7,8,0,5,4] [] [] t201830 = true := by
  decide +kernel
def t201829 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t201829_ok : checkTreeNode 12 85 15 [1,2,10,11,6,0,7,8,0,5,4] [14] [] t201829 = true := by
  decide +kernel
def t201828 : CertTree := (.conflictDup 0 3 8 10)
theorem t201828_ok : checkTreeNode 12 85 15 [1,2,14,10,6,7,11,8,12,5,4] [] [] t201828 = true := by
  decide +kernel
def t201827 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t201827_ok : checkTreeNode 12 85 15 [1,2,0,10,6,7,11,8,12,5,4] [14] [] t201827 = true := by
  decide +kernel
def t201826 : CertTree := (.advance 8 10 t208212)
theorem t201826_ok : checkTreeNode 12 85 15 [1,2,0,8,6,7,11,12,10,5,4] [] [] t201826 = true := by
  dsimp only [t201826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208212_ok]
  decide +kernel
def t187266 : CertTree := (.branch false t201838 [(3,t201839),(8,t201840)])
theorem t187266_ok : checkTreeNode 12 85 14 [1,2,10,0,6,11,8,7,0,5,4] [] [] t187266 = true := by
  dsimp only [t187266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201838_ok,t201839_ok,t201840_ok]
  decide +kernel
def t187265 : CertTree := (.branch false t201835 [(5,t201836),(8,t201837)])
theorem t187265_ok : checkTreeNode 12 85 14 [1,2,10,11,6,0,8,7,0,5,4] [] [] t187265 = true := by
  dsimp only [t187265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201835_ok,t201836_ok,t201837_ok]
  decide +kernel
def t187264 : CertTree := (.branch false t201832 [(3,t201833),(8,t201834)])
theorem t187264_ok : checkTreeNode 12 85 14 [1,2,10,0,6,11,7,8,0,5,4] [] [] t187264 = true := by
  dsimp only [t187264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201832_ok,t201833_ok,t201834_ok]
  decide +kernel
def t187263 : CertTree := (.branch false t201829 [(5,t201830),(8,t201831)])
theorem t187263_ok : checkTreeNode 12 85 14 [1,2,10,11,6,0,7,8,0,5,4] [] [] t187263 = true := by
  dsimp only [t187263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201829_ok,t201830_ok,t201831_ok]
  decide +kernel
def t187262 : CertTree := (.branch false t201827 [(2,t201828)])
theorem t187262_ok : checkTreeNode 12 85 14 [1,2,0,10,6,7,11,8,12,5,4] [] [] t187262 = true := by
  dsimp only [t187262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201827_ok,t201828_ok]
  decide +kernel
def t187261 : CertTree := (.advance 3 5 t201826)
theorem t187261_ok : checkTreeNode 12 85 14 [1,2,0,8,6,7,11,12,10,5,4] [] [] t187261 = true := by
  dsimp only [t187261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201826_ok]
  decide +kernel
def t159513 : CertTree := (.conflictDup 4 6 6 8)
theorem t159513_ok : checkTreeNode 12 85 13 [1,2,0,10,6,12,11,7,8,5,4] [] [] t159513 = true := by
  decide +kernel
def t159512 : CertTree := (.conflictDup 1 4 7 11)
theorem t159512_ok : checkTreeNode 12 85 13 [1,2,12,10,6,0,11,7,8,5,4] [] [] t159512 = true := by
  decide +kernel
def t159511 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159511_ok : checkTreeNode 12 85 13 [1,2,0,10,6,0,11,7,8,5,4] [12] [] t159511 = true := by
  decide +kernel
def t159510 : CertTree := (.conflictDup 3 5 8 10)
theorem t159510_ok : checkTreeNode 12 85 13 [1,2,0,11,6,10,8,7,12,5,4] [] [] t159510 = true := by
  decide +kernel
def t159509 : CertTree := (.conflictDup 0 3 6 8)
theorem t159509_ok : checkTreeNode 12 85 13 [1,2,12,11,6,10,8,7,0,5,4] [] [] t159509 = true := by
  decide +kernel
def t159508 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159508_ok : checkTreeNode 12 85 13 [1,2,0,11,6,10,8,7,0,5,4] [12] [] t159508 = true := by
  decide +kernel
def t159507 : CertTree := (.conflictDup 4 7 7 10)
theorem t159507_ok : checkTreeNode 12 85 13 [1,2,11,0,6,10,8,7,12,5,4] [] [] t159507 = true := by
  decide +kernel
def t159506 : CertTree := (.conflictDup 1 4 5 8)
theorem t159506_ok : checkTreeNode 12 85 13 [1,2,11,12,6,10,8,7,0,5,4] [] [] t159506 = true := by
  decide +kernel
def t159505 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t159505_ok : checkTreeNode 12 85 13 [1,2,11,0,6,10,8,7,0,5,4] [12] [] t159505 = true := by
  decide +kernel
def t159504 : CertTree := (.conflictDup 4 6 8 10)
theorem t159504_ok : checkTreeNode 12 85 13 [1,2,0,10,6,11,8,7,12,5,4] [] [] t159504 = true := by
  decide +kernel
def t159503 : CertTree := (.conflictDup 0 3 6 8)
theorem t159503_ok : checkTreeNode 12 85 13 [1,2,12,10,6,11,8,7,0,5,4] [] [] t159503 = true := by
  decide +kernel
def t159502 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159502_ok : checkTreeNode 12 85 13 [1,2,0,10,6,11,8,7,0,5,4] [12] [] t159502 = true := by
  decide +kernel
def t159501 : CertTree := (.conflictDup 2 4 8 11)
theorem t159501_ok : checkTreeNode 12 85 13 [1,2,11,10,6,0,8,7,12,5,4] [] [] t159501 = true := by
  decide +kernel
def t159500 : CertTree := (.conflictDup 2 5 5 8)
theorem t159500_ok : checkTreeNode 12 85 13 [1,2,11,10,6,12,8,7,0,5,4] [] [] t159500 = true := by
  decide +kernel
def t159499 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t159499_ok : checkTreeNode 12 85 13 [1,2,11,10,6,0,8,7,0,5,4] [12] [] t159499 = true := by
  decide +kernel
def t159498 : CertTree := (.advance 0 3 t187266)
theorem t159498_ok : checkTreeNode 12 85 13 [1,2,10,0,6,11,8,7,0,5,4] [] [] t159498 = true := by
  dsimp only [t159498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187266_ok]
  decide +kernel
def t159497 : CertTree := (.advance 0 3 t187265)
theorem t159497_ok : checkTreeNode 12 85 13 [1,2,10,11,6,0,8,7,0,5,4] [] [] t159497 = true := by
  dsimp only [t159497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187265_ok]
  decide +kernel
def t159496 : CertTree := (.conflictDup 3 6 7 10)
theorem t159496_ok : checkTreeNode 12 85 13 [1,2,0,10,6,8,11,7,12,5,4] [] [] t159496 = true := by
  decide +kernel
def t159495 : CertTree := (.conflictDup 0 4 4 7)
theorem t159495_ok : checkTreeNode 12 85 13 [1,2,12,10,6,8,11,7,0,5,4] [] [] t159495 = true := by
  decide +kernel
def t159494 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159494_ok : checkTreeNode 12 85 13 [1,2,0,10,6,8,11,7,0,5,4] [12] [] t159494 = true := by
  decide +kernel
def t159493 : CertTree := (.conflictDup 3 6 7 11)
theorem t159493_ok : checkTreeNode 12 85 13 [1,2,0,8,6,12,11,7,10,5,4] [] [] t159493 = true := by
  decide +kernel
def t159492 : CertTree := (.conflictDup 0 3 8 10)
theorem t159492_ok : checkTreeNode 12 85 13 [1,2,12,8,6,0,11,7,10,5,4] [] [] t159492 = true := by
  decide +kernel
def t159491 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159491_ok : checkTreeNode 12 85 13 [1,2,0,8,6,0,11,7,10,5,4] [12] [] t159491 = true := by
  decide +kernel
def t159490 : CertTree := (.conflictDup 4 6 7 9)
theorem t159490_ok : checkTreeNode 12 85 13 [1,2,0,8,6,12,10,7,11,5,4] [] [] t159490 = true := by
  decide +kernel
def t159489 : CertTree := (.conflictDup 2 4 8 11)
theorem t159489_ok : checkTreeNode 12 85 13 [1,2,12,8,6,0,10,7,11,5,4] [] [] t159489 = true := by
  decide +kernel
def t159488 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159488_ok : checkTreeNode 12 85 13 [1,2,0,8,6,0,10,7,11,5,4] [12] [] t159488 = true := by
  decide +kernel
def t159487 : CertTree := (.conflictDup 5 7 8 11)
theorem t159487_ok : checkTreeNode 12 85 13 [1,2,0,8,6,10,11,7,12,5,4] [] [] t159487 = true := by
  decide +kernel
def t159486 : CertTree := (.conflictDup 1 5 5 8)
theorem t159486_ok : checkTreeNode 12 85 13 [1,2,12,8,6,10,11,7,0,5,4] [] [] t159486 = true := by
  decide +kernel
def t159485 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159485_ok : checkTreeNode 12 85 13 [1,2,0,8,6,10,11,7,0,5,4] [12] [] t159485 = true := by
  decide +kernel
def t159484 : CertTree := (.conflictDup 3 6 7 11)
theorem t159484_ok : checkTreeNode 12 85 13 [1,2,0,10,6,12,7,11,8,5,4] [] [] t159484 = true := by
  decide +kernel
def t159483 : CertTree := (.conflictDup 2 5 7 11)
theorem t159483_ok : checkTreeNode 12 85 13 [1,2,12,10,6,0,7,11,8,5,4] [] [] t159483 = true := by
  decide +kernel
def t159482 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159482_ok : checkTreeNode 12 85 13 [1,2,0,10,6,0,7,11,8,5,4] [12] [] t159482 = true := by
  decide +kernel
def t159481 : CertTree := (.conflictDup 5 7 8 10)
theorem t159481_ok : checkTreeNode 12 85 13 [1,2,11,0,6,10,7,8,12,5,4] [] [] t159481 = true := by
  decide +kernel
def t159480 : CertTree := (.conflictDup 1 4 5 8)
theorem t159480_ok : checkTreeNode 12 85 13 [1,2,11,12,6,10,7,8,0,5,4] [] [] t159480 = true := by
  decide +kernel
def t159479 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t159479_ok : checkTreeNode 12 85 13 [1,2,11,0,6,10,7,8,0,5,4] [12] [] t159479 = true := by
  decide +kernel
def t159478 : CertTree := (.conflictDup 4 6 8 10)
theorem t159478_ok : checkTreeNode 12 85 13 [1,2,0,10,6,11,7,8,12,5,4] [] [] t159478 = true := by
  decide +kernel
def t159477 : CertTree := (.conflictDup 0 3 6 8)
theorem t159477_ok : checkTreeNode 12 85 13 [1,2,12,10,6,11,7,8,0,5,4] [] [] t159477 = true := by
  decide +kernel
def t159476 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159476_ok : checkTreeNode 12 85 13 [1,2,0,10,6,11,7,8,0,5,4] [12] [] t159476 = true := by
  decide +kernel
def t159475 : CertTree := (.conflictDup 2 4 8 11)
theorem t159475_ok : checkTreeNode 12 85 13 [1,2,11,10,6,0,7,8,12,5,4] [] [] t159475 = true := by
  decide +kernel
def t159474 : CertTree := (.conflictDup 2 5 5 8)
theorem t159474_ok : checkTreeNode 12 85 13 [1,2,11,10,6,12,7,8,0,5,4] [] [] t159474 = true := by
  decide +kernel
def t159473 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t159473_ok : checkTreeNode 12 85 13 [1,2,11,10,6,0,7,8,0,5,4] [12] [] t159473 = true := by
  decide +kernel
def t159472 : CertTree := (.advance 0 3 t187264)
theorem t159472_ok : checkTreeNode 12 85 13 [1,2,10,0,6,11,7,8,0,5,4] [] [] t159472 = true := by
  dsimp only [t159472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187264_ok]
  decide +kernel
def t159471 : CertTree := (.advance 0 3 t187263)
theorem t159471_ok : checkTreeNode 12 85 13 [1,2,10,11,6,0,7,8,0,5,4] [] [] t159471 = true := by
  dsimp only [t159471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187263_ok]
  decide +kernel
def t159470 : CertTree := (.conflictDup 4 7 8 11)
theorem t159470_ok : checkTreeNode 12 85 13 [1,2,0,10,6,8,7,11,12,5,4] [] [] t159470 = true := by
  decide +kernel
def t159469 : CertTree := (.conflictDup 0 3 5 7)
theorem t159469_ok : checkTreeNode 12 85 13 [1,2,12,10,6,8,7,11,0,5,4] [] [] t159469 = true := by
  decide +kernel
def t159468 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159468_ok : checkTreeNode 12 85 13 [1,2,0,10,6,8,7,11,0,5,4] [12] [] t159468 = true := by
  decide +kernel
def t159467 : CertTree := (.conflictDup 5 7 8 11)
theorem t159467_ok : checkTreeNode 12 85 13 [1,2,0,8,6,12,7,11,10,5,4] [] [] t159467 = true := by
  decide +kernel
def t159466 : CertTree := (.conflictDup 0 3 8 10)
theorem t159466_ok : checkTreeNode 12 85 13 [1,2,12,8,6,0,7,11,10,5,4] [] [] t159466 = true := by
  decide +kernel
def t159465 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159465_ok : checkTreeNode 12 85 13 [1,2,0,8,6,0,7,11,10,5,4] [12] [] t159465 = true := by
  decide +kernel
def t159464 : CertTree := (.conflictDup 6 8 8 11)
theorem t159464_ok : checkTreeNode 12 85 13 [1,2,0,8,6,11,7,12,10,5,4] [] [] t159464 = true := by
  decide +kernel
def t159463 : CertTree := (.conflictDup 0 3 8 10)
theorem t159463_ok : checkTreeNode 12 85 13 [1,2,12,8,6,11,7,0,10,5,4] [] [] t159463 = true := by
  decide +kernel
def t159462 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159462_ok : checkTreeNode 12 85 13 [1,2,0,8,6,11,7,0,10,5,4] [12] [] t159462 = true := by
  decide +kernel
def t159461 : CertTree := (.conflictDup 3 6 7 10)
theorem t159461_ok : checkTreeNode 12 85 13 [1,2,0,8,6,12,7,10,11,5,4] [] [] t159461 = true := by
  decide +kernel
def t159460 : CertTree := (.conflictDup 2 4 8 11)
theorem t159460_ok : checkTreeNode 12 85 13 [1,2,12,8,6,0,7,10,11,5,4] [] [] t159460 = true := by
  decide +kernel
def t159459 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159459_ok : checkTreeNode 12 85 13 [1,2,0,8,6,0,7,10,11,5,4] [12] [] t159459 = true := by
  decide +kernel
def t159458 : CertTree := (.conflictDup 5 7 8 10)
theorem t159458_ok : checkTreeNode 12 85 13 [1,2,0,8,6,10,7,11,12,5,4] [] [] t159458 = true := by
  decide +kernel
def t159457 : CertTree := (.conflictDup 1 5 5 8)
theorem t159457_ok : checkTreeNode 12 85 13 [1,2,12,8,6,10,7,11,0,5,4] [] [] t159457 = true := by
  decide +kernel
def t159456 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159456_ok : checkTreeNode 12 85 13 [1,2,0,8,6,10,7,11,0,5,4] [12] [] t159456 = true := by
  decide +kernel
def t159455 : CertTree := (.conflictDup 5 7 8 11)
theorem t159455_ok : checkTreeNode 12 85 13 [1,2,0,11,6,7,12,8,10,5,4] [] [] t159455 = true := by
  decide +kernel
def t159454 : CertTree := (.conflictDup 0 3 8 10)
theorem t159454_ok : checkTreeNode 12 85 13 [1,2,12,11,6,7,0,8,10,5,4] [] [] t159454 = true := by
  decide +kernel
def t159453 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159453_ok : checkTreeNode 12 85 13 [1,2,0,11,6,7,0,8,10,5,4] [12] [] t159453 = true := by
  decide +kernel
def t159452 : CertTree := (.conflictDup 3 5 6 8)
theorem t159452_ok : checkTreeNode 12 85 13 [1,2,0,12,6,7,10,8,11,5,4] [] [] t159452 = true := by
  decide +kernel
def t159451 : CertTree := (.dual 5 [(1,p 0x3108),(2,p 0x2108)] [])
theorem t159451_ok : checkTreeNode 12 85 13 [1,2,12,0,6,7,10,8,11,5,4] [] [] t159451 = true := by
  decide +kernel
def t159450 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t159450_ok : checkTreeNode 12 85 13 [1,2,0,0,6,7,10,8,11,5,4] [12] [] t159450 = true := by
  decide +kernel
def t159449 : CertTree := (.advance 4 6 t187262)
theorem t159449_ok : checkTreeNode 12 85 13 [1,2,0,10,6,7,11,8,12,5,4] [] [] t159449 = true := by
  dsimp only [t159449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187262_ok]
  decide +kernel
def t159448 : CertTree := (.conflictDup 1 4 4 7)
theorem t159448_ok : checkTreeNode 12 85 13 [1,2,12,10,6,7,11,8,0,5,4] [] [] t159448 = true := by
  decide +kernel
def t159447 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159447_ok : checkTreeNode 12 85 13 [1,2,0,10,6,7,11,8,0,5,4] [12] [] t159447 = true := by
  decide +kernel
def t159446 : CertTree := (.conflictDup 4 7 8 11)
theorem t159446_ok : checkTreeNode 12 85 13 [1,2,0,11,6,7,8,10,12,5,4] [] [] t159446 = true := by
  decide +kernel
def t159445 : CertTree := (.conflictDup 1 4 5 8)
theorem t159445_ok : checkTreeNode 12 85 13 [1,2,12,11,6,7,8,10,0,5,4] [] [] t159445 = true := by
  decide +kernel
def t159444 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159444_ok : checkTreeNode 12 85 13 [1,2,0,11,6,7,8,10,0,5,4] [12] [] t159444 = true := by
  decide +kernel
def t159443 : CertTree := (.conflictDup 4 7 8 11)
theorem t159443_ok : checkTreeNode 12 85 13 [1,2,0,10,6,7,8,11,12,5,4] [] [] t159443 = true := by
  decide +kernel
def t159442 : CertTree := (.conflictDup 0 3 5 7)
theorem t159442_ok : checkTreeNode 12 85 13 [1,2,12,10,6,7,8,11,0,5,4] [] [] t159442 = true := by
  decide +kernel
def t159441 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159441_ok : checkTreeNode 12 85 13 [1,2,0,10,6,7,8,11,0,5,4] [12] [] t159441 = true := by
  decide +kernel
def t159440 : CertTree := (.advance 4 6 t187261)
theorem t159440_ok : checkTreeNode 12 85 13 [1,2,0,8,6,7,11,12,10,5,4] [] [] t159440 = true := by
  dsimp only [t159440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187261_ok]
  decide +kernel
def t159439 : CertTree := (.conflictDup 0 3 8 10)
theorem t159439_ok : checkTreeNode 12 85 13 [1,2,12,8,6,7,11,0,10,5,4] [] [] t159439 = true := by
  decide +kernel
def t159438 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159438_ok : checkTreeNode 12 85 13 [1,2,0,8,6,7,11,0,10,5,4] [12] [] t159438 = true := by
  decide +kernel
def t159437 : CertTree := (.conflictDup 4 7 7 9)
theorem t159437_ok : checkTreeNode 12 85 13 [1,2,0,8,6,7,10,12,11,5,4] [] [] t159437 = true := by
  decide +kernel
def t159436 : CertTree := (.conflictDup 2 4 8 11)
theorem t159436_ok : checkTreeNode 12 85 13 [1,2,12,8,6,7,10,0,11,5,4] [] [] t159436 = true := by
  decide +kernel
def t159435 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159435_ok : checkTreeNode 12 85 13 [1,2,0,8,6,7,10,0,11,5,4] [12] [] t159435 = true := by
  decide +kernel
def t120646 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t120646_ok : checkTreeNode 12 85 12 [1,2,0,0,6,10,11,7,8,5,4] [] [] t120646 = true := by
  decide +kernel
def t120645 : CertTree := (.conflictDup 3 5 8 11)
theorem t120645_ok : checkTreeNode 12 85 12 [1,2,0,11,6,10,0,7,8,5,4] [] [] t120645 = true := by
  decide +kernel
def t120644 : CertTree := (.conflictDup 1 3 8 10)
theorem t120644_ok : checkTreeNode 12 85 12 [1,2,11,0,6,10,0,7,8,5,4] [] [] t120644 = true := by
  decide +kernel
def t120643 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t120643_ok : checkTreeNode 12 85 12 [1,2,0,0,6,10,0,7,8,5,4] [11] [] t120643 = true := by
  decide +kernel
def t120642 : CertTree := (.branch false t159511 [(2,t159512),(5,t159513)])
theorem t120642_ok : checkTreeNode 12 85 12 [1,2,0,10,6,0,11,7,8,5,4] [] [] t120642 = true := by
  dsimp only [t120642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159511_ok,t159512_ok,t159513_ok]
  decide +kernel
def t120641 : CertTree := (.conflictDup 4 6 8 11)
theorem t120641_ok : checkTreeNode 12 85 12 [1,2,0,10,6,11,0,7,8,5,4] [] [] t120641 = true := by
  decide +kernel
def t120640 : CertTree := (.conflictDup 1 3 8 10)
theorem t120640_ok : checkTreeNode 12 85 12 [1,2,11,10,6,0,0,7,8,5,4] [] [] t120640 = true := by
  decide +kernel
def t120639 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t120639_ok : checkTreeNode 12 85 12 [1,2,0,10,6,0,0,7,8,5,4] [11] [] t120639 = true := by
  decide +kernel
def t120638 : CertTree := (.conflictDup 4 6 8 10)
theorem t120638_ok : checkTreeNode 12 85 12 [1,2,0,0,6,10,8,7,11,5,4] [] [] t120638 = true := by
  decide +kernel
def t120637 : CertTree := (.branch false t159508 [(2,t159509),(8,t159510)])
theorem t120637_ok : checkTreeNode 12 85 12 [1,2,0,11,6,10,8,7,0,5,4] [] [] t120637 = true := by
  dsimp only [t120637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159508_ok,t159509_ok,t159510_ok]
  decide +kernel
def t120636 : CertTree := (.branch false t159505 [(3,t159506),(8,t159507)])
theorem t120636_ok : checkTreeNode 12 85 12 [1,2,11,0,6,10,8,7,0,5,4] [] [] t120636 = true := by
  dsimp only [t120636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159505_ok,t159506_ok,t159507_ok]
  decide +kernel
def t120635 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120635_ok : checkTreeNode 12 85 12 [1,2,0,0,6,10,8,7,0,5,4] [11] [] t120635 = true := by
  decide +kernel
def t120634 : CertTree := (.conflictDup 3 5 8 10)
theorem t120634_ok : checkTreeNode 12 85 12 [1,2,0,10,6,0,8,7,11,5,4] [] [] t120634 = true := by
  decide +kernel
def t120633 : CertTree := (.branch false t159502 [(2,t159503),(8,t159504)])
theorem t120633_ok : checkTreeNode 12 85 12 [1,2,0,10,6,11,8,7,0,5,4] [] [] t120633 = true := by
  dsimp only [t120633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159502_ok,t159503_ok,t159504_ok]
  decide +kernel
def t120632 : CertTree := (.branch false t159499 [(5,t159500),(8,t159501)])
theorem t120632_ok : checkTreeNode 12 85 12 [1,2,11,10,6,0,8,7,0,5,4] [] [] t120632 = true := by
  dsimp only [t120632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159499_ok,t159500_ok,t159501_ok]
  decide +kernel
def t120631 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120631_ok : checkTreeNode 12 85 12 [1,2,0,10,6,0,8,7,0,5,4] [11] [] t120631 = true := by
  decide +kernel
def t120630 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t120630_ok : checkTreeNode 12 85 12 [1,2,10,0,6,0,8,7,11,5,4] [] [] t120630 = true := by
  decide +kernel
def t120629 : CertTree := (.advance 1 3 t159498)
theorem t120629_ok : checkTreeNode 12 85 12 [1,2,10,0,6,11,8,7,0,5,4] [] [] t120629 = true := by
  dsimp only [t120629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159498_ok]
  decide +kernel
def t120628 : CertTree := (.advance 1 3 t159497)
theorem t120628_ok : checkTreeNode 12 85 12 [1,2,10,11,6,0,8,7,0,5,4] [] [] t120628 = true := by
  dsimp only [t120628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159497_ok]
  decide +kernel
def t120627 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t120627_ok : checkTreeNode 12 85 12 [1,2,10,0,6,0,8,7,0,5,4] [11] [] t120627 = true := by
  decide +kernel
def t120626 : CertTree := (.conflictDup 5 7 8 11)
theorem t120626_ok : checkTreeNode 12 85 12 [1,2,0,0,6,8,11,7,10,5,4] [] [] t120626 = true := by
  decide +kernel
def t120625 : CertTree := (.conflictDup 3 5 7 9)
theorem t120625_ok : checkTreeNode 12 85 12 [1,2,0,11,6,8,0,7,10,5,4] [] [] t120625 = true := by
  decide +kernel
def t120624 : CertTree := (.conflictDup 0 3 4 6)
theorem t120624_ok : checkTreeNode 12 85 12 [1,2,11,0,6,8,0,7,10,5,4] [] [] t120624 = true := by
  decide +kernel
def t120623 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t120623_ok : checkTreeNode 12 85 12 [1,2,0,0,6,8,0,7,10,5,4] [11] [] t120623 = true := by
  decide +kernel
def t120622 : CertTree := (.conflictDup 5 7 7 9)
theorem t120622_ok : checkTreeNode 12 85 12 [1,2,0,0,6,8,10,7,11,5,4] [] [] t120622 = true := by
  decide +kernel
def t120621 : CertTree := (.conflictDup 3 5 6 8)
theorem t120621_ok : checkTreeNode 12 85 12 [1,2,0,11,6,8,10,7,0,5,4] [] [] t120621 = true := by
  decide +kernel
def t120620 : CertTree := (.conflictDup 0 3 4 6)
theorem t120620_ok : checkTreeNode 12 85 12 [1,2,11,0,6,8,10,7,0,5,4] [] [] t120620 = true := by
  decide +kernel
def t120619 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120619_ok : checkTreeNode 12 85 12 [1,2,0,0,6,8,10,7,0,5,4] [11] [] t120619 = true := by
  decide +kernel
def t120618 : CertTree := (.conflictDup 3 5 8 10)
theorem t120618_ok : checkTreeNode 12 85 12 [1,2,0,10,6,8,0,7,11,5,4] [] [] t120618 = true := by
  decide +kernel
def t120617 : CertTree := (.branch false t159494 [(2,t159495),(8,t159496)])
theorem t120617_ok : checkTreeNode 12 85 12 [1,2,0,10,6,8,11,7,0,5,4] [] [] t120617 = true := by
  dsimp only [t120617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159494_ok,t159495_ok,t159496_ok]
  decide +kernel
def t120616 : CertTree := (.conflictDup 0 3 4 6)
theorem t120616_ok : checkTreeNode 12 85 12 [1,2,11,10,6,8,0,7,0,5,4] [] [] t120616 = true := by
  decide +kernel
def t120615 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120615_ok : checkTreeNode 12 85 12 [1,2,0,10,6,8,0,7,0,5,4] [11] [] t120615 = true := by
  decide +kernel
def t120614 : CertTree := (.branch false t159491 [(2,t159492),(5,t159493)])
theorem t120614_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,11,7,10,5,4] [] [] t120614 = true := by
  dsimp only [t120614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159491_ok,t159492_ok,t159493_ok]
  decide +kernel
def t120613 : CertTree := (.conflictDup 4 6 7 9)
theorem t120613_ok : checkTreeNode 12 85 12 [1,2,0,8,6,11,0,7,10,5,4] [] [] t120613 = true := by
  decide +kernel
def t120612 : CertTree := (.conflictDup 2 4 8 11)
theorem t120612_ok : checkTreeNode 12 85 12 [1,2,11,8,6,0,0,7,10,5,4] [] [] t120612 = true := by
  decide +kernel
def t120611 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t120611_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,0,7,10,5,4] [11] [] t120611 = true := by
  decide +kernel
def t120610 : CertTree := (.branch false t159488 [(2,t159489),(5,t159490)])
theorem t120610_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,10,7,11,5,4] [] [] t120610 = true := by
  dsimp only [t120610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159488_ok,t159489_ok,t159490_ok]
  decide +kernel
def t120609 : CertTree := (.conflictDup 4 6 6 8)
theorem t120609_ok : checkTreeNode 12 85 12 [1,2,0,8,6,11,10,7,0,5,4] [] [] t120609 = true := by
  decide +kernel
def t120608 : CertTree := (.conflictDup 0 3 3 5)
theorem t120608_ok : checkTreeNode 12 85 12 [1,2,11,8,6,0,10,7,0,5,4] [] [] t120608 = true := by
  decide +kernel
def t120607 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120607_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,10,7,0,5,4] [11] [] t120607 = true := by
  decide +kernel
def t120606 : CertTree := (.conflictDup 4 6 8 10)
theorem t120606_ok : checkTreeNode 12 85 12 [1,2,0,8,6,10,0,7,11,5,4] [] [] t120606 = true := by
  decide +kernel
def t120605 : CertTree := (.branch false t159485 [(2,t159486),(8,t159487)])
theorem t120605_ok : checkTreeNode 12 85 12 [1,2,0,8,6,10,11,7,0,5,4] [] [] t120605 = true := by
  dsimp only [t120605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159485_ok,t159486_ok,t159487_ok]
  decide +kernel
def t120604 : CertTree := (.conflictDup 0 3 3 5)
theorem t120604_ok : checkTreeNode 12 85 12 [1,2,11,8,6,10,0,7,0,5,4] [] [] t120604 = true := by
  decide +kernel
def t120603 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120603_ok : checkTreeNode 12 85 12 [1,2,0,8,6,10,0,7,0,5,4] [11] [] t120603 = true := by
  decide +kernel
def t120602 : CertTree := (.branch false t159482 [(2,t159483),(5,t159484)])
theorem t120602_ok : checkTreeNode 12 85 12 [1,2,0,10,6,0,7,11,8,5,4] [] [] t120602 = true := by
  dsimp only [t120602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159482_ok,t159483_ok,t159484_ok]
  decide +kernel
def t120601 : CertTree := (.conflictDup 4 6 8 11)
theorem t120601_ok : checkTreeNode 12 85 12 [1,2,0,10,6,11,7,0,8,5,4] [] [] t120601 = true := by
  decide +kernel
def t120600 : CertTree := (.conflictDup 1 3 8 10)
theorem t120600_ok : checkTreeNode 12 85 12 [1,2,11,10,6,0,7,0,8,5,4] [] [] t120600 = true := by
  decide +kernel
def t120599 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t120599_ok : checkTreeNode 12 85 12 [1,2,0,10,6,0,7,0,8,5,4] [11] [] t120599 = true := by
  decide +kernel
def t120598 : CertTree := (.conflictDup 4 6 8 10)
theorem t120598_ok : checkTreeNode 12 85 12 [1,2,0,0,6,10,7,8,11,5,4] [] [] t120598 = true := by
  decide +kernel
def t120597 : CertTree := (.conflictDup 3 5 5 7)
theorem t120597_ok : checkTreeNode 12 85 12 [1,2,0,11,6,10,7,8,0,5,4] [] [] t120597 = true := by
  decide +kernel
def t120596 : CertTree := (.branch false t159479 [(3,t159480),(8,t159481)])
theorem t120596_ok : checkTreeNode 12 85 12 [1,2,11,0,6,10,7,8,0,5,4] [] [] t120596 = true := by
  dsimp only [t120596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159479_ok,t159480_ok,t159481_ok]
  decide +kernel
def t120595 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120595_ok : checkTreeNode 12 85 12 [1,2,0,0,6,10,7,8,0,5,4] [11] [] t120595 = true := by
  decide +kernel
def t120594 : CertTree := (.conflictDup 3 5 8 10)
theorem t120594_ok : checkTreeNode 12 85 12 [1,2,0,10,6,0,7,8,11,5,4] [] [] t120594 = true := by
  decide +kernel
def t120593 : CertTree := (.branch false t159476 [(2,t159477),(8,t159478)])
theorem t120593_ok : checkTreeNode 12 85 12 [1,2,0,10,6,11,7,8,0,5,4] [] [] t120593 = true := by
  dsimp only [t120593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159476_ok,t159477_ok,t159478_ok]
  decide +kernel
def t120592 : CertTree := (.branch false t159473 [(5,t159474),(8,t159475)])
theorem t120592_ok : checkTreeNode 12 85 12 [1,2,11,10,6,0,7,8,0,5,4] [] [] t120592 = true := by
  dsimp only [t120592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159473_ok,t159474_ok,t159475_ok]
  decide +kernel
def t120591 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120591_ok : checkTreeNode 12 85 12 [1,2,0,10,6,0,7,8,0,5,4] [11] [] t120591 = true := by
  decide +kernel
def t120590 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t120590_ok : checkTreeNode 12 85 12 [1,2,10,0,6,0,7,8,11,5,4] [] [] t120590 = true := by
  decide +kernel
def t120589 : CertTree := (.advance 1 3 t159472)
theorem t120589_ok : checkTreeNode 12 85 12 [1,2,10,0,6,11,7,8,0,5,4] [] [] t120589 = true := by
  dsimp only [t120589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159472_ok]
  decide +kernel
def t120588 : CertTree := (.advance 1 3 t159471)
theorem t120588_ok : checkTreeNode 12 85 12 [1,2,10,11,6,0,7,8,0,5,4] [] [] t120588 = true := by
  dsimp only [t120588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159471_ok]
  decide +kernel
def t120587 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t120587_ok : checkTreeNode 12 85 12 [1,2,10,0,6,0,7,8,0,5,4] [11] [] t120587 = true := by
  decide +kernel
def t120586 : CertTree := (.conflictDup 4 7 7 9)
theorem t120586_ok : checkTreeNode 12 85 12 [1,2,0,0,6,8,7,10,11,5,4] [] [] t120586 = true := by
  decide +kernel
def t120585 : CertTree := (.conflictDup 3 5 6 8)
theorem t120585_ok : checkTreeNode 12 85 12 [1,2,0,11,6,8,7,10,0,5,4] [] [] t120585 = true := by
  decide +kernel
def t120584 : CertTree := (.conflictDup 0 3 4 6)
theorem t120584_ok : checkTreeNode 12 85 12 [1,2,11,0,6,8,7,10,0,5,4] [] [] t120584 = true := by
  decide +kernel
def t120583 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120583_ok : checkTreeNode 12 85 12 [1,2,0,0,6,8,7,10,0,5,4] [11] [] t120583 = true := by
  decide +kernel
def t120582 : CertTree := (.conflictDup 3 5 8 10)
theorem t120582_ok : checkTreeNode 12 85 12 [1,2,0,10,6,8,7,0,11,5,4] [] [] t120582 = true := by
  decide +kernel
def t120581 : CertTree := (.branch false t159468 [(2,t159469),(8,t159470)])
theorem t120581_ok : checkTreeNode 12 85 12 [1,2,0,10,6,8,7,11,0,5,4] [] [] t120581 = true := by
  dsimp only [t120581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159468_ok,t159469_ok,t159470_ok]
  decide +kernel
def t120580 : CertTree := (.conflictDup 2 4 4 7)
theorem t120580_ok : checkTreeNode 12 85 12 [1,2,11,10,6,8,7,0,0,5,4] [] [] t120580 = true := by
  decide +kernel
def t120579 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120579_ok : checkTreeNode 12 85 12 [1,2,0,10,6,8,7,0,0,5,4] [11] [] t120579 = true := by
  decide +kernel
def t120578 : CertTree := (.branch false t159465 [(2,t159466),(5,t159467)])
theorem t120578_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,7,11,10,5,4] [] [] t120578 = true := by
  dsimp only [t120578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159465_ok,t159466_ok,t159467_ok]
  decide +kernel
def t120577 : CertTree := (.branch false t159462 [(2,t159463),(7,t159464)])
theorem t120577_ok : checkTreeNode 12 85 12 [1,2,0,8,6,11,7,0,10,5,4] [] [] t120577 = true := by
  dsimp only [t120577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159462_ok,t159463_ok,t159464_ok]
  decide +kernel
def t120576 : CertTree := (.conflictDup 2 4 8 11)
theorem t120576_ok : checkTreeNode 12 85 12 [1,2,11,8,6,0,7,0,10,5,4] [] [] t120576 = true := by
  decide +kernel
def t120575 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t120575_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,7,0,10,5,4] [11] [] t120575 = true := by
  decide +kernel
def t120574 : CertTree := (.branch false t159459 [(2,t159460),(5,t159461)])
theorem t120574_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,7,10,11,5,4] [] [] t120574 = true := by
  dsimp only [t120574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159459_ok,t159460_ok,t159461_ok]
  decide +kernel
def t120573 : CertTree := (.conflictDup 4 6 6 8)
theorem t120573_ok : checkTreeNode 12 85 12 [1,2,0,8,6,11,7,10,0,5,4] [] [] t120573 = true := by
  decide +kernel
def t120572 : CertTree := (.conflictDup 0 3 3 5)
theorem t120572_ok : checkTreeNode 12 85 12 [1,2,11,8,6,0,7,10,0,5,4] [] [] t120572 = true := by
  decide +kernel
def t120571 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120571_ok : checkTreeNode 12 85 12 [1,2,0,8,6,0,7,10,0,5,4] [11] [] t120571 = true := by
  decide +kernel
def t120570 : CertTree := (.conflictDup 4 6 8 10)
theorem t120570_ok : checkTreeNode 12 85 12 [1,2,0,8,6,10,7,0,11,5,4] [] [] t120570 = true := by
  decide +kernel
def t120569 : CertTree := (.branch false t159456 [(2,t159457),(8,t159458)])
theorem t120569_ok : checkTreeNode 12 85 12 [1,2,0,8,6,10,7,11,0,5,4] [] [] t120569 = true := by
  dsimp only [t120569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159456_ok,t159457_ok,t159458_ok]
  decide +kernel
def t120568 : CertTree := (.conflictDup 0 3 3 5)
theorem t120568_ok : checkTreeNode 12 85 12 [1,2,11,8,6,10,7,0,0,5,4] [] [] t120568 = true := by
  decide +kernel
def t120567 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120567_ok : checkTreeNode 12 85 12 [1,2,0,8,6,10,7,0,0,5,4] [11] [] t120567 = true := by
  decide +kernel
def t120566 : CertTree := (.conflictDup 6 8 8 11)
theorem t120566_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,11,8,10,5,4] [] [] t120566 = true := by
  decide +kernel
def t120565 : CertTree := (.branch false t159453 [(2,t159454),(6,t159455)])
theorem t120565_ok : checkTreeNode 12 85 12 [1,2,0,11,6,7,0,8,10,5,4] [] [] t120565 = true := by
  dsimp only [t120565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159453_ok,t159454_ok,t159455_ok]
  decide +kernel
def t120564 : CertTree := (.conflictDup 1 3 4 6)
theorem t120564_ok : checkTreeNode 12 85 12 [1,2,11,0,6,7,0,8,10,5,4] [] [] t120564 = true := by
  decide +kernel
def t120563 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t120563_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,0,8,10,5,4] [11] [] t120563 = true := by
  decide +kernel
def t120562 : CertTree := (.branch false t159450 [(2,t159451),(3,t159452)])
theorem t120562_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,10,8,11,5,4] [] [] t120562 = true := by
  dsimp only [t120562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159450_ok,t159451_ok,t159452_ok]
  decide +kernel
def t120561 : CertTree := (.conflictDup 3 5 5 7)
theorem t120561_ok : checkTreeNode 12 85 12 [1,2,0,11,6,7,10,8,0,5,4] [] [] t120561 = true := by
  decide +kernel
def t120560 : CertTree := (.conflictDup 1 3 4 6)
theorem t120560_ok : checkTreeNode 12 85 12 [1,2,11,0,6,7,10,8,0,5,4] [] [] t120560 = true := by
  decide +kernel
def t120559 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120559_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,10,8,0,5,4] [11] [] t120559 = true := by
  decide +kernel
def t120558 : CertTree := (.conflictDup 3 5 8 10)
theorem t120558_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,0,8,11,5,4] [] [] t120558 = true := by
  decide +kernel
def t120557 : CertTree := (.branch false t159447 [(2,t159448),(8,t159449)])
theorem t120557_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,11,8,0,5,4] [] [] t120557 = true := by
  dsimp only [t120557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159447_ok,t159448_ok,t159449_ok]
  decide +kernel
def t120556 : CertTree := (.conflictDup 1 3 4 6)
theorem t120556_ok : checkTreeNode 12 85 12 [1,2,11,10,6,7,0,8,0,5,4] [] [] t120556 = true := by
  decide +kernel
def t120555 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120555_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,0,8,0,5,4] [11] [] t120555 = true := by
  decide +kernel
def t120554 : CertTree := (.conflictDup 4 7 7 9)
theorem t120554_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,8,10,11,5,4] [] [] t120554 = true := by
  decide +kernel
def t120553 : CertTree := (.branch false t159444 [(2,t159445),(8,t159446)])
theorem t120553_ok : checkTreeNode 12 85 12 [1,2,0,11,6,7,8,10,0,5,4] [] [] t120553 = true := by
  dsimp only [t120553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159444_ok,t159445_ok,t159446_ok]
  decide +kernel
def t120552 : CertTree := (.conflictDup 1 3 4 6)
theorem t120552_ok : checkTreeNode 12 85 12 [1,2,11,0,6,7,8,10,0,5,4] [] [] t120552 = true := by
  decide +kernel
def t120551 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t120551_ok : checkTreeNode 12 85 12 [1,2,0,0,6,7,8,10,0,5,4] [11] [] t120551 = true := by
  decide +kernel
def t120550 : CertTree := (.conflictDup 3 5 8 10)
theorem t120550_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,8,0,11,5,4] [] [] t120550 = true := by
  decide +kernel
def t120549 : CertTree := (.branch false t159441 [(2,t159442),(8,t159443)])
theorem t120549_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,8,11,0,5,4] [] [] t120549 = true := by
  dsimp only [t120549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159441_ok,t159442_ok,t159443_ok]
  decide +kernel
def t120548 : CertTree := (.conflictDup 2 4 4 7)
theorem t120548_ok : checkTreeNode 12 85 12 [1,2,11,10,6,7,8,0,0,5,4] [] [] t120548 = true := by
  decide +kernel
def t120547 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120547_ok : checkTreeNode 12 85 12 [1,2,0,10,6,7,8,0,0,5,4] [11] [] t120547 = true := by
  decide +kernel
def t120546 : CertTree := (.conflictDup 3 6 7 9)
theorem t120546_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,0,11,10,5,4] [] [] t120546 = true := by
  decide +kernel
def t120545 : CertTree := (.branch false t159438 [(2,t159439),(7,t159440)])
theorem t120545_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,11,0,10,5,4] [] [] t120545 = true := by
  dsimp only [t120545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159438_ok,t159439_ok,t159440_ok]
  decide +kernel
def t120544 : CertTree := (.conflictDup 2 4 8 11)
theorem t120544_ok : checkTreeNode 12 85 12 [1,2,11,8,6,7,0,0,10,5,4] [] [] t120544 = true := by
  decide +kernel
def t120543 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t120543_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,0,0,10,5,4] [11] [] t120543 = true := by
  decide +kernel
def t120542 : CertTree := (.conflictDup 3 6 7 9)
theorem t120542_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,0,10,11,5,4] [] [] t120542 = true := by
  decide +kernel
def t120541 : CertTree := (.conflictDup 3 6 6 8)
theorem t120541_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,11,10,0,5,4] [] [] t120541 = true := by
  decide +kernel
def t120540 : CertTree := (.conflictDup 1 3 4 6)
theorem t120540_ok : checkTreeNode 12 85 12 [1,2,11,8,6,7,0,10,0,5,4] [] [] t120540 = true := by
  decide +kernel
def t120539 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120539_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,0,10,0,5,4] [11] [] t120539 = true := by
  decide +kernel
def t120538 : CertTree := (.branch false t159435 [(2,t159436),(7,t159437)])
theorem t120538_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,10,0,11,5,4] [] [] t120538 = true := by
  dsimp only [t120538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159435_ok,t159436_ok,t159437_ok]
  decide +kernel
def t120537 : CertTree := (.conflictDup 3 6 6 8)
theorem t120537_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,10,11,0,5,4] [] [] t120537 = true := by
  decide +kernel
def t120536 : CertTree := (.conflictDup 1 3 4 6)
theorem t120536_ok : checkTreeNode 12 85 12 [1,2,11,8,6,7,10,0,0,5,4] [] [] t120536 = true := by
  decide +kernel
def t120535 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120535_ok : checkTreeNode 12 85 12 [1,2,0,8,6,7,10,0,0,5,4] [11] [] t120535 = true := by
  decide +kernel
def t83520 : CertTree := (.conflictDup 6 8 8 11)
theorem t83520_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,10,7,8,5,4] [] [] t83520 = true := by
  decide +kernel
def t83519 : CertTree := (.branch false t120643 [(2,t120644),(3,t120645),(6,t120646)])
theorem t83519_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,0,7,8,5,4] [] [] t83519 = true := by
  dsimp only [t83519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120643_ok,t120644_ok,t120645_ok,t120646_ok]
  decide +kernel
def t83518 : CertTree := (.branch false t120639 [(2,t120640),(5,t120641),(6,t120642)])
theorem t83518_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,0,7,8,5,4] [] [] t83518 = true := by
  dsimp only [t83518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120639_ok,t120640_ok,t120641_ok,t120642_ok]
  decide +kernel
def t83517 : CertTree := (.conflictDup 0 3 8 10)
theorem t83517_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,0,7,8,5,4] [] [] t83517 = true := by
  decide +kernel
def t83516 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t83516_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,0,7,8,5,4] [10] [] t83516 = true := by
  decide +kernel
def t83515 : CertTree := (.conflictDup 6 8 8 10)
theorem t83515_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,8,7,10,5,4] [] [] t83515 = true := by
  decide +kernel
def t83514 : CertTree := (.branch false t120635 [(2,t120636),(3,t120637),(8,t120638)])
theorem t83514_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,8,7,0,5,4] [] [] t83514 = true := by
  dsimp only [t83514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120635_ok,t120636_ok,t120637_ok,t120638_ok]
  decide +kernel
def t83513 : CertTree := (.branch false t120631 [(2,t120632),(5,t120633),(8,t120634)])
theorem t83513_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,8,7,0,5,4] [] [] t83513 = true := by
  dsimp only [t83513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120631_ok,t120632_ok,t120633_ok,t120634_ok]
  decide +kernel
def t83512 : CertTree := (.branch false t120627 [(3,t120628),(5,t120629),(8,t120630)])
theorem t83512_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,8,7,0,5,4] [] [] t83512 = true := by
  dsimp only [t83512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120627_ok,t120628_ok,t120629_ok,t120630_ok]
  decide +kernel
def t83511 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t83511_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,8,7,0,5,4] [10] [] t83511 = true := by
  decide +kernel
def t83510 : CertTree := (.branch false t120623 [(2,t120624),(3,t120625),(6,t120626)])
theorem t83510_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,0,7,10,5,4] [] [] t83510 = true := by
  dsimp only [t83510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120623_ok,t120624_ok,t120625_ok,t120626_ok]
  decide +kernel
def t83509 : CertTree := (.branch false t120619 [(2,t120620),(3,t120621),(8,t120622)])
theorem t83509_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,10,7,0,5,4] [] [] t83509 = true := by
  dsimp only [t83509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120619_ok,t120620_ok,t120621_ok,t120622_ok]
  decide +kernel
def t83508 : CertTree := (.branch false t120615 [(2,t120616),(6,t120617),(8,t120618)])
theorem t83508_ok : checkTreeNode 12 85 11 [1,2,0,10,6,8,0,7,0,5,4] [] [] t83508 = true := by
  dsimp only [t83508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120615_ok,t120616_ok,t120617_ok,t120618_ok]
  decide +kernel
def t83507 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t83507_ok : checkTreeNode 12 85 11 [1,2,10,0,6,8,0,7,0,5,4] [] [] t83507 = true := by
  decide +kernel
def t83506 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t83506_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,0,7,0,5,4] [10] [] t83506 = true := by
  decide +kernel
def t83505 : CertTree := (.branch false t120611 [(2,t120612),(5,t120613),(6,t120614)])
theorem t83505_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,0,7,10,5,4] [] [] t83505 = true := by
  dsimp only [t83505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120611_ok,t120612_ok,t120613_ok,t120614_ok]
  decide +kernel
def t83504 : CertTree := (.branch false t120607 [(2,t120608),(5,t120609),(8,t120610)])
theorem t83504_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,10,7,0,5,4] [] [] t83504 = true := by
  dsimp only [t83504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120607_ok,t120608_ok,t120609_ok,t120610_ok]
  decide +kernel
def t83503 : CertTree := (.branch false t120603 [(2,t120604),(6,t120605),(8,t120606)])
theorem t83503_ok : checkTreeNode 12 85 11 [1,2,0,8,6,10,0,7,0,5,4] [] [] t83503 = true := by
  dsimp only [t83503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120603_ok,t120604_ok,t120605_ok,t120606_ok]
  decide +kernel
def t83502 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t83502_ok : checkTreeNode 12 85 11 [1,2,10,8,6,0,0,7,0,5,4] [] [] t83502 = true := by
  decide +kernel
def t83501 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t83501_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,0,7,0,5,4] [10] [] t83501 = true := by
  decide +kernel
def t83500 : CertTree := (.conflictDup 6 8 8 11)
theorem t83500_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,7,10,8,5,4] [] [] t83500 = true := by
  decide +kernel
def t83499 : CertTree := (.conflictDup 5 7 8 11)
theorem t83499_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,7,0,8,5,4] [] [] t83499 = true := by
  decide +kernel
def t83498 : CertTree := (.branch false t120599 [(2,t120600),(5,t120601),(7,t120602)])
theorem t83498_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,7,0,8,5,4] [] [] t83498 = true := by
  dsimp only [t83498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120599_ok,t120600_ok,t120601_ok,t120602_ok]
  decide +kernel
def t83497 : CertTree := (.conflictDup 0 3 8 10)
theorem t83497_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,7,0,8,5,4] [] [] t83497 = true := by
  decide +kernel
def t83496 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t83496_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,7,0,8,5,4] [10] [] t83496 = true := by
  decide +kernel
def t83495 : CertTree := (.conflictDup 6 8 8 10)
theorem t83495_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,7,8,10,5,4] [] [] t83495 = true := by
  decide +kernel
def t83494 : CertTree := (.branch false t120595 [(2,t120596),(3,t120597),(8,t120598)])
theorem t83494_ok : checkTreeNode 12 85 11 [1,2,0,0,6,10,7,8,0,5,4] [] [] t83494 = true := by
  dsimp only [t83494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120595_ok,t120596_ok,t120597_ok,t120598_ok]
  decide +kernel
def t83493 : CertTree := (.branch false t120591 [(2,t120592),(5,t120593),(8,t120594)])
theorem t83493_ok : checkTreeNode 12 85 11 [1,2,0,10,6,0,7,8,0,5,4] [] [] t83493 = true := by
  dsimp only [t83493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120591_ok,t120592_ok,t120593_ok,t120594_ok]
  decide +kernel
def t83492 : CertTree := (.branch false t120587 [(3,t120588),(5,t120589),(8,t120590)])
theorem t83492_ok : checkTreeNode 12 85 11 [1,2,10,0,6,0,7,8,0,5,4] [] [] t83492 = true := by
  dsimp only [t83492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120587_ok,t120588_ok,t120589_ok,t120590_ok]
  decide +kernel
def t83491 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t83491_ok : checkTreeNode 12 85 11 [1,2,0,0,6,0,7,8,0,5,4] [10] [] t83491 = true := by
  decide +kernel
def t83490 : CertTree := (.conflictDup 5 7 8 10)
theorem t83490_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,7,0,10,5,4] [] [] t83490 = true := by
  decide +kernel
def t83489 : CertTree := (.branch false t120583 [(2,t120584),(3,t120585),(8,t120586)])
theorem t83489_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,7,10,0,5,4] [] [] t83489 = true := by
  dsimp only [t83489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120583_ok,t120584_ok,t120585_ok,t120586_ok]
  decide +kernel
def t83488 : CertTree := (.branch false t120579 [(2,t120580),(7,t120581),(8,t120582)])
theorem t83488_ok : checkTreeNode 12 85 11 [1,2,0,10,6,8,7,0,0,5,4] [] [] t83488 = true := by
  dsimp only [t83488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120579_ok,t120580_ok,t120581_ok,t120582_ok]
  decide +kernel
def t83487 : CertTree := (.dual 10000 [(3333,p 0x5484202108),(3334,p 0x4c84202108),(3333,p 0x84202108)] [])
theorem t83487_ok : checkTreeNode 12 85 11 [1,2,10,0,6,8,7,0,0,5,4] [] [] t83487 = true := by
  decide +kernel
def t83486 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t83486_ok : checkTreeNode 12 85 11 [1,2,0,0,6,8,7,0,0,5,4] [10] [] t83486 = true := by
  decide +kernel
def t83485 : CertTree := (.branch false t120575 [(2,t120576),(5,t120577),(7,t120578)])
theorem t83485_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,7,0,10,5,4] [] [] t83485 = true := by
  dsimp only [t83485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120575_ok,t120576_ok,t120577_ok,t120578_ok]
  decide +kernel
def t83484 : CertTree := (.branch false t120571 [(2,t120572),(5,t120573),(8,t120574)])
theorem t83484_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,7,10,0,5,4] [] [] t83484 = true := by
  dsimp only [t83484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120571_ok,t120572_ok,t120573_ok,t120574_ok]
  decide +kernel
def t83483 : CertTree := (.branch false t120567 [(2,t120568),(7,t120569),(8,t120570)])
theorem t83483_ok : checkTreeNode 12 85 11 [1,2,0,8,6,10,7,0,0,5,4] [] [] t83483 = true := by
  dsimp only [t83483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120567_ok,t120568_ok,t120569_ok,t120570_ok]
  decide +kernel
def t83482 : CertTree := (.dual 10001 [(241,p 0x175c941c88e62873103986),(964,p 0xbae4a0e4473143188),(60,p 0xbaa4a0e4473143188),(181,p 0xba6420e4473143188),(120,p 0x5d121071e318a),(121,p 0x1344841c398c)] [])
theorem t83482_ok : checkTreeNode 12 85 11 [1,2,10,8,6,0,7,0,0,5,4] [] [] t83482 = true := by
  decide +kernel
def t83481 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83481_ok : checkTreeNode 12 85 11 [1,2,0,8,6,0,7,0,0,5,4] [10] [] t83481 = true := by
  decide +kernel
def t83480 : CertTree := (.branch false t120563 [(2,t120564),(3,t120565),(6,t120566)])
theorem t83480_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,0,8,10,5,4] [] [] t83480 = true := by
  dsimp only [t83480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120563_ok,t120564_ok,t120565_ok,t120566_ok]
  decide +kernel
def t83479 : CertTree := (.branch false t120559 [(2,t120560),(3,t120561),(8,t120562)])
theorem t83479_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,10,8,0,5,4] [] [] t83479 = true := by
  dsimp only [t83479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120559_ok,t120560_ok,t120561_ok,t120562_ok]
  decide +kernel
def t83478 : CertTree := (.branch false t120555 [(2,t120556),(6,t120557),(8,t120558)])
theorem t83478_ok : checkTreeNode 12 85 11 [1,2,0,10,6,7,0,8,0,5,4] [] [] t83478 = true := by
  dsimp only [t83478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120555_ok,t120556_ok,t120557_ok,t120558_ok]
  decide +kernel
def t83477 : CertTree := (.conflictDup 0 3 4 6)
theorem t83477_ok : checkTreeNode 12 85 11 [1,2,10,0,6,7,0,8,0,5,4] [] [] t83477 = true := by
  decide +kernel
def t83476 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t83476_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,0,8,0,5,4] [10] [] t83476 = true := by
  decide +kernel
def t83475 : CertTree := (.conflictDup 5 7 8 10)
theorem t83475_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,8,0,10,5,4] [] [] t83475 = true := by
  decide +kernel
def t83474 : CertTree := (.branch false t120551 [(2,t120552),(3,t120553),(8,t120554)])
theorem t83474_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,8,10,0,5,4] [] [] t83474 = true := by
  dsimp only [t83474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120551_ok,t120552_ok,t120553_ok,t120554_ok]
  decide +kernel
def t83473 : CertTree := (.branch false t120547 [(2,t120548),(7,t120549),(8,t120550)])
theorem t83473_ok : checkTreeNode 12 85 11 [1,2,0,10,6,7,8,0,0,5,4] [] [] t83473 = true := by
  dsimp only [t83473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120547_ok,t120548_ok,t120549_ok,t120550_ok]
  decide +kernel
def t83472 : CertTree := (.conflictDup 0 3 4 6)
theorem t83472_ok : checkTreeNode 12 85 11 [1,2,10,0,6,7,8,0,0,5,4] [] [] t83472 = true := by
  decide +kernel
def t83471 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t83471_ok : checkTreeNode 12 85 11 [1,2,0,0,6,7,8,0,0,5,4] [10] [] t83471 = true := by
  decide +kernel
def t83470 : CertTree := (.branch false t120543 [(2,t120544),(6,t120545),(7,t120546)])
theorem t83470_ok : checkTreeNode 12 85 11 [1,2,0,8,6,7,0,0,10,5,4] [] [] t83470 = true := by
  dsimp only [t83470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120543_ok,t120544_ok,t120545_ok,t120546_ok]
  decide +kernel
def t83469 : CertTree := (.branch false t120539 [(2,t120540),(6,t120541),(8,t120542)])
theorem t83469_ok : checkTreeNode 12 85 11 [1,2,0,8,6,7,0,10,0,5,4] [] [] t83469 = true := by
  dsimp only [t83469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120539_ok,t120540_ok,t120541_ok,t120542_ok]
  decide +kernel
def t83468 : CertTree := (.branch false t120535 [(2,t120536),(7,t120537),(8,t120538)])
theorem t83468_ok : checkTreeNode 12 85 11 [1,2,0,8,6,7,10,0,0,5,4] [] [] t83468 = true := by
  dsimp only [t83468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120535_ok,t120536_ok,t120537_ok,t120538_ok]
  decide +kernel
def t83467 : CertTree := (.conflictDup 0 3 4 6)
theorem t83467_ok : checkTreeNode 12 85 11 [1,2,10,8,6,7,0,0,0,5,4] [] [] t83467 = true := by
  decide +kernel
def t83466 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t83466_ok : checkTreeNode 12 85 11 [1,2,0,8,6,7,0,0,0,5,4] [10] [] t83466 = true := by
  decide +kernel
def t47685 : CertTree := (.branch false t83516 [(2,t83517),(3,t83518),(5,t83519),(6,t83520)])
theorem t47685_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,0,7,8,5,4] [] [] t47685 = true := by
  dsimp only [t47685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83516_ok,t83517_ok,t83518_ok,t83519_ok,t83520_ok]
  decide +kernel
def t47684 : CertTree := (.branch false t83511 [(2,t83512),(3,t83513),(5,t83514),(8,t83515)])
theorem t47684_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,8,7,0,5,4] [] [] t47684 = true := by
  dsimp only [t47684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83511_ok,t83512_ok,t83513_ok,t83514_ok,t83515_ok]
  decide +kernel
def t47683 : CertTree := (.branch false t83506 [(2,t83507),(3,t83508),(6,t83509),(8,t83510)])
theorem t47683_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,0,7,0,5,4] [] [] t47683 = true := by
  dsimp only [t47683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83506_ok,t83507_ok,t83508_ok,t83509_ok,t83510_ok]
  decide +kernel
def t47682 : CertTree := (.branch false t83501 [(2,t83502),(5,t83503),(6,t83504),(8,t83505)])
theorem t47682_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,0,7,0,5,4] [] [] t47682 = true := by
  dsimp only [t47682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83501_ok,t83502_ok,t83503_ok,t83504_ok,t83505_ok]
  decide +kernel
def t47681 : CertTree := (.branch false t83496 [(2,t83497),(3,t83498),(5,t83499),(7,t83500)])
theorem t47681_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,7,0,8,5,4] [] [] t47681 = true := by
  dsimp only [t47681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83496_ok,t83497_ok,t83498_ok,t83499_ok,t83500_ok]
  decide +kernel
def t47680 : CertTree := (.branch false t83491 [(2,t83492),(3,t83493),(5,t83494),(8,t83495)])
theorem t47680_ok : checkTreeNode 12 85 10 [1,2,0,0,6,0,7,8,0,5,4] [] [] t47680 = true := by
  dsimp only [t47680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83491_ok,t83492_ok,t83493_ok,t83494_ok,t83495_ok]
  decide +kernel
def t47679 : CertTree := (.branch false t83486 [(2,t83487),(3,t83488),(7,t83489),(8,t83490)])
theorem t47679_ok : checkTreeNode 12 85 10 [1,2,0,0,6,8,7,0,0,5,4] [] [] t47679 = true := by
  dsimp only [t47679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83486_ok,t83487_ok,t83488_ok,t83489_ok,t83490_ok]
  decide +kernel
def t47678 : CertTree := (.branch false t83481 [(2,t83482),(5,t83483),(7,t83484),(8,t83485)])
theorem t47678_ok : checkTreeNode 12 85 10 [1,2,0,8,6,0,7,0,0,5,4] [] [] t47678 = true := by
  dsimp only [t47678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83481_ok,t83482_ok,t83483_ok,t83484_ok,t83485_ok]
  decide +kernel
def t47677 : CertTree := (.branch false t83476 [(2,t83477),(3,t83478),(6,t83479),(8,t83480)])
theorem t47677_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,0,8,0,5,4] [] [] t47677 = true := by
  dsimp only [t47677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83476_ok,t83477_ok,t83478_ok,t83479_ok,t83480_ok]
  decide +kernel
def t47676 : CertTree := (.branch false t83471 [(2,t83472),(3,t83473),(7,t83474),(8,t83475)])
theorem t47676_ok : checkTreeNode 12 85 10 [1,2,0,0,6,7,8,0,0,5,4] [] [] t47676 = true := by
  dsimp only [t47676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83471_ok,t83472_ok,t83473_ok,t83474_ok,t83475_ok]
  decide +kernel
def t47675 : CertTree := (.branch false t83466 [(2,t83467),(6,t83468),(7,t83469),(8,t83470)])
theorem t47675_ok : checkTreeNode 12 85 10 [1,2,0,8,6,7,0,0,0,5,4] [] [] t47675 = true := by
  dsimp only [t47675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83466_ok,t83467_ok,t83468_ok,t83469_ok,t83470_ok]
  decide +kernel
def t24230 : CertTree := (.advance 9 11 t47685)
theorem t24230_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,7,8,5,4] [] [] t24230 = true := by
  dsimp only [t24230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47685_ok]
  decide +kernel
def t24229 : CertTree := (.advance 9 11 t47684)
theorem t24229_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,8,7,0,5,4] [] [] t24229 = true := by
  dsimp only [t24229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47684_ok]
  decide +kernel
def t24228 : CertTree := (.advance 9 11 t47683)
theorem t24228_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,0,7,0,5,4] [] [] t24228 = true := by
  dsimp only [t24228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47683_ok]
  decide +kernel
def t24227 : CertTree := (.advance 9 11 t47682)
theorem t24227_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,0,7,0,5,4] [] [] t24227 = true := by
  dsimp only [t24227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47682_ok]
  decide +kernel
def t24226 : CertTree := (.dual 10000 [(1111,p 0xb94941134631458a41842082102),(3333,p 0x4a523c63182108),(1112,p 0x25291e318c),(3333,p 0x1e318c)] [])
theorem t24226_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,0,7,0,5,4] [] [] t24226 = true := by
  decide +kernel
def t24225 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t24225_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,0,7,0,5,4] [8] [] t24225 = true := by
  decide +kernel
def t24224 : CertTree := (.advance 9 11 t47681)
theorem t24224_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,0,8,5,4] [] [] t24224 = true := by
  dsimp only [t24224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47681_ok]
  decide +kernel
def t24223 : CertTree := (.advance 9 11 t47680)
theorem t24223_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,8,0,5,4] [] [] t24223 = true := by
  dsimp only [t24223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47680_ok]
  decide +kernel
def t24222 : CertTree := (.advance 9 11 t47679)
theorem t24222_ok : checkTreeNode 12 85 9 [1,2,0,0,6,8,7,0,0,5,4] [] [] t24222 = true := by
  dsimp only [t24222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47679_ok]
  decide +kernel
def t24221 : CertTree := (.advance 9 11 t47678)
theorem t24221_ok : checkTreeNode 12 85 9 [1,2,0,8,6,0,7,0,0,5,4] [] [] t24221 = true := by
  dsimp only [t24221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47678_ok]
  decide +kernel
def t24220 : CertTree := (.dual 1 [(1,p 0x99084063182108)] [])
theorem t24220_ok : checkTreeNode 12 85 9 [1,2,8,0,6,0,7,0,0,5,4] [] [] t24220 = true := by
  decide +kernel
def t24219 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t24219_ok : checkTreeNode 12 85 9 [1,2,0,0,6,0,7,0,0,5,4] [8] [] t24219 = true := by
  decide +kernel
def t24218 : CertTree := (.conflictDup 4 6 8 10)
theorem t24218_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,0,8,5,4] [] [] t24218 = true := by
  decide +kernel
def t24217 : CertTree := (.advance 9 11 t47677)
theorem t24217_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,8,0,5,4] [] [] t24217 = true := by
  dsimp only [t24217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47677_ok]
  decide +kernel
def t24216 : CertTree := (.advance 9 11 t47676)
theorem t24216_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,8,0,0,5,4] [] [] t24216 = true := by
  dsimp only [t24216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47676_ok]
  decide +kernel
def t24215 : CertTree := (.advance 9 11 t47675)
theorem t24215_ok : checkTreeNode 12 85 9 [1,2,0,8,6,7,0,0,0,5,4] [] [] t24215 = true := by
  dsimp only [t24215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47675_ok]
  decide +kernel
def t24214 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t24214_ok : checkTreeNode 12 85 9 [1,2,8,0,6,7,0,0,0,5,4] [] [] t24214 = true := by
  decide +kernel
def t24213 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t24213_ok : checkTreeNode 12 85 9 [1,2,0,0,6,7,0,0,0,5,4] [8] [] t24213 = true := by
  decide +kernel
def t11475 : CertTree := (.branch false t24225 [(2,t24226),(3,t24227),(5,t24228),(6,t24229),(8,t24230)])
theorem t11475_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,7,0,5,4] [] [] t11475 = true := by
  dsimp only [t11475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24225_ok,t24226_ok,t24227_ok,t24228_ok,t24229_ok,t24230_ok]
  decide +kernel
def t11474 : CertTree := (.branch false t24219 [(2,t24220),(3,t24221),(5,t24222),(7,t24223),(8,t24224)])
theorem t11474_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,7,0,0,5,4] [] [] t11474 = true := by
  dsimp only [t11474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24219_ok,t24220_ok,t24221_ok,t24222_ok,t24223_ok,t24224_ok]
  decide +kernel
def t11473 : CertTree := (.branch false t24213 [(2,t24214),(3,t24215),(6,t24216),(7,t24217),(8,t24218)])
theorem t11473_ok : checkTreeNode 12 85 8 [1,2,0,0,6,7,0,0,0,5,4] [] [] t11473 = true := by
  dsimp only [t11473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24213_ok,t24214_ok,t24215_ok,t24216_ok,t24217_ok,t24218_ok]
  decide +kernel
end Pure12L85
