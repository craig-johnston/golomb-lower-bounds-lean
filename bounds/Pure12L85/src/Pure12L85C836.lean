import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211178 : CertTree := (.conflictDup 1 3 8 11)
theorem t211178_ok : checkTreeNode 12 85 19 [1,4,18,10,6,8,3,12,13,7,2] [] [] t211178 = true := by
  decide +kernel
def t211177 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211177_ok : checkTreeNode 12 85 19 [1,4,0,10,6,8,3,12,13,7,2] [18] [] t211177 = true := by
  decide +kernel
def t211045 : CertTree := (.branch false t211177 [(2,t211178)])
theorem t211045_ok : checkTreeNode 12 85 18 [1,4,0,10,6,8,3,12,13,7,2] [] [] t211045 = true := by
  dsimp only [t211045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211177_ok,t211178_ok]
  decide +kernel
def t211044 : CertTree := (.conflictDup 0 4 7 10)
theorem t211044_ok : checkTreeNode 12 85 18 [1,4,17,8,6,10,3,12,11,7,2] [] [] t211044 = true := by
  decide +kernel
def t211043 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211043_ok : checkTreeNode 12 85 18 [1,4,0,8,6,10,3,12,11,7,2] [17] [] t211043 = true := by
  decide +kernel
def t210637 : CertTree := (.conflictDup 2 5 7 11)
theorem t210637_ok : checkTreeNode 12 85 17 [1,4,16,12,6,8,3,10,15,7,2] [] [] t210637 = true := by
  decide +kernel
def t210636 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210636_ok : checkTreeNode 12 85 17 [1,4,0,12,6,8,3,10,15,7,2] [16] [] t210636 = true := by
  decide +kernel
def t210635 : CertTree := (.advance 4 7 t211045)
theorem t210635_ok : checkTreeNode 12 85 17 [1,4,0,10,6,8,3,12,13,7,2] [] [] t210635 = true := by
  dsimp only [t210635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211045_ok]
  decide +kernel
def t210634 : CertTree := (.branch false t211043 [(2,t211044)])
theorem t210634_ok : checkTreeNode 12 85 17 [1,4,0,8,6,10,3,12,11,7,2] [] [] t210634 = true := by
  dsimp only [t210634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211043_ok,t211044_ok]
  decide +kernel
def t209486 : CertTree := (.branch false t210636 [(2,t210637)])
theorem t209486_ok : checkTreeNode 12 85 16 [1,4,0,12,6,8,3,10,15,7,2] [] [] t209486 = true := by
  dsimp only [t209486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210636_ok,t210637_ok]
  decide +kernel
def t209485 : CertTree := (.conflictDup 2 4 4 8)
theorem t209485_ok : checkTreeNode 12 85 16 [1,4,15,12,6,8,3,10,0,7,2] [] [] t209485 = true := by
  decide +kernel
def t209484 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209484_ok : checkTreeNode 12 85 16 [1,4,0,12,6,8,3,10,0,7,2] [15] [] t209484 = true := by
  decide +kernel
def t209483 : CertTree := (.advance 3 5 t210635)
theorem t209483_ok : checkTreeNode 12 85 16 [1,4,0,10,6,8,3,12,13,7,2] [] [] t209483 = true := by
  dsimp only [t209483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210635_ok]
  decide +kernel
def t209482 : CertTree := (.advance 4 6 t210634)
theorem t209482_ok : checkTreeNode 12 85 16 [1,4,0,8,6,10,3,12,11,7,2] [] [] t209482 = true := by
  dsimp only [t209482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210634_ok]
  decide +kernel
def t209481 : CertTree := (.conflictDup 4 6 7 9)
theorem t209481_ok : checkTreeNode 12 85 16 [1,4,8,0,6,15,3,11,10,7,2] [] [] t209481 = true := by
  decide +kernel
def t209480 : CertTree := (.conflictDup 0 4 7 10)
theorem t209480_ok : checkTreeNode 12 85 16 [1,4,8,15,6,0,3,11,10,7,2] [] [] t209480 = true := by
  decide +kernel
def t209479 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t209479_ok : checkTreeNode 12 85 16 [1,4,8,0,6,0,3,11,10,7,2] [15] [] t209479 = true := by
  decide +kernel
def t209478 : CertTree := (.conflictDup 2 5 8 11)
theorem t209478_ok : checkTreeNode 12 85 16 [1,4,8,10,6,0,3,11,15,7,2] [] [] t209478 = true := by
  decide +kernel
def t209477 : CertTree := (.conflictDup 0 5 5 8)
theorem t209477_ok : checkTreeNode 12 85 16 [1,4,8,10,6,15,3,11,0,7,2] [] [] t209477 = true := by
  decide +kernel
def t209476 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t209476_ok : checkTreeNode 12 85 16 [1,4,8,10,6,0,3,11,0,7,2] [15] [] t209476 = true := by
  decide +kernel
def t205645 : CertTree := (.conflictDup 5 8 8 10)
theorem t205645_ok : checkTreeNode 12 85 15 [1,4,0,12,6,10,3,8,14,7,2] [] [] t205645 = true := by
  decide +kernel
def t205644 : CertTree := (.conflictDup 0 3 4 7)
theorem t205644_ok : checkTreeNode 12 85 15 [1,4,14,12,6,10,3,8,0,7,2] [] [] t205644 = true := by
  decide +kernel
def t205643 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205643_ok : checkTreeNode 12 85 15 [1,4,0,12,6,10,3,8,0,7,2] [14] [] t205643 = true := by
  decide +kernel
def t205642 : CertTree := (.branch false t209484 [(2,t209485),(8,t209486)])
theorem t205642_ok : checkTreeNode 12 85 15 [1,4,0,12,6,8,3,10,0,7,2] [] [] t205642 = true := by
  dsimp only [t205642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209484_ok,t209485_ok,t209486_ok]
  decide +kernel
def t205641 : CertTree := (.advance 6 8 t209483)
theorem t205641_ok : checkTreeNode 12 85 15 [1,4,0,10,6,8,3,12,13,7,2] [] [] t205641 = true := by
  dsimp only [t205641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209483_ok]
  decide +kernel
def t205640 : CertTree := (.advance 6 8 t209482)
theorem t205640_ok : checkTreeNode 12 85 15 [1,4,0,8,6,10,3,12,11,7,2] [] [] t205640 = true := by
  dsimp only [t205640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209482_ok]
  decide +kernel
def t205639 : CertTree := (.branch false t209479 [(3,t209480),(5,t209481)])
theorem t205639_ok : checkTreeNode 12 85 15 [1,4,8,0,6,0,3,11,10,7,2] [] [] t205639 = true := by
  dsimp only [t205639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209479_ok,t209480_ok,t209481_ok]
  decide +kernel
def t205638 : CertTree := (.branch false t209476 [(5,t209477),(8,t209478)])
theorem t205638_ok : checkTreeNode 12 85 15 [1,4,8,10,6,0,3,11,0,7,2] [] [] t205638 = true := by
  dsimp only [t205638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209476_ok,t209477_ok,t209478_ok]
  decide +kernel
def t195505 : CertTree := (.branch false t205643 [(2,t205644),(8,t205645)])
theorem t195505_ok : checkTreeNode 12 85 14 [1,4,0,12,6,10,3,8,0,7,2] [] [] t195505 = true := by
  dsimp only [t195505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205643_ok,t205644_ok,t205645_ok]
  decide +kernel
def t195504 : CertTree := (.conflictDup 4 6 8 10)
theorem t195504_ok : checkTreeNode 12 85 14 [1,4,0,10,6,13,3,8,12,7,2] [] [] t195504 = true := by
  decide +kernel
def t195503 : CertTree := (.conflictDup 2 5 7 11)
theorem t195503_ok : checkTreeNode 12 85 14 [1,4,13,10,6,0,3,8,12,7,2] [] [] t195503 = true := by
  decide +kernel
def t195502 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t195502_ok : checkTreeNode 12 85 14 [1,4,0,10,6,0,3,8,12,7,2] [13] [] t195502 = true := by
  decide +kernel
def t195501 : CertTree := (.conflictDup 3 6 7 10)
theorem t195501_ok : checkTreeNode 12 85 14 [1,4,0,10,6,12,3,8,13,7,2] [] [] t195501 = true := by
  decide +kernel
def t195500 : CertTree := (.conflictDup 2 4 5 8)
theorem t195500_ok : checkTreeNode 12 85 14 [1,4,13,10,6,12,3,8,0,7,2] [] [] t195500 = true := by
  decide +kernel
def t195499 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195499_ok : checkTreeNode 12 85 14 [1,4,0,10,6,12,3,8,0,7,2] [13] [] t195499 = true := by
  decide +kernel
def t195498 : CertTree := (.conflictDup 4 6 8 10)
theorem t195498_ok : checkTreeNode 12 85 14 [1,4,10,0,6,13,3,8,12,7,2] [] [] t195498 = true := by
  decide +kernel
def t195497 : CertTree := (.conflictDup 3 5 8 10)
theorem t195497_ok : checkTreeNode 12 85 14 [1,4,10,13,6,0,3,8,12,7,2] [] [] t195497 = true := by
  decide +kernel
def t195496 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t195496_ok : checkTreeNode 12 85 14 [1,4,10,0,6,0,3,8,12,7,2] [13] [] t195496 = true := by
  decide +kernel
def t195495 : CertTree := (.conflictDup 2 4 8 11)
theorem t195495_ok : checkTreeNode 12 85 14 [1,4,10,12,6,0,3,8,13,7,2] [] [] t195495 = true := by
  decide +kernel
def t195494 : CertTree := (.conflictDup 2 4 4 7)
theorem t195494_ok : checkTreeNode 12 85 14 [1,4,10,12,6,13,3,8,0,7,2] [] [] t195494 = true := by
  decide +kernel
def t195493 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195493_ok : checkTreeNode 12 85 14 [1,4,10,12,6,0,3,8,0,7,2] [13] [] t195493 = true := by
  decide +kernel
def t195492 : CertTree := (.advance 4 6 t205642)
theorem t195492_ok : checkTreeNode 12 85 14 [1,4,0,12,6,8,3,10,0,7,2] [] [] t195492 = true := by
  dsimp only [t195492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205642_ok]
  decide +kernel
def t195491 : CertTree := (.conflictDup 3 5 6 8)
theorem t195491_ok : checkTreeNode 12 85 14 [1,4,0,10,6,8,3,13,12,7,2] [] [] t195491 = true := by
  decide +kernel
def t195490 : CertTree := (.conflictDup 1 3 4 7)
theorem t195490_ok : checkTreeNode 12 85 14 [1,4,13,10,6,8,3,0,12,7,2] [] [] t195490 = true := by
  decide +kernel
def t195489 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195489_ok : checkTreeNode 12 85 14 [1,4,0,10,6,8,3,0,12,7,2] [13] [] t195489 = true := by
  decide +kernel
def t195488 : CertTree := (.advance 4 6 t205641)
theorem t195488_ok : checkTreeNode 12 85 14 [1,4,0,10,6,8,3,12,13,7,2] [] [] t195488 = true := by
  dsimp only [t195488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205641_ok]
  decide +kernel
def t195487 : CertTree := (.conflictDup 2 4 5 8)
theorem t195487_ok : checkTreeNode 12 85 14 [1,4,13,10,6,8,3,12,0,7,2] [] [] t195487 = true := by
  decide +kernel
def t195486 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195486_ok : checkTreeNode 12 85 14 [1,4,0,10,6,8,3,12,0,7,2] [13] [] t195486 = true := by
  decide +kernel
def t195485 : CertTree := (.advance 3 5 t205640)
theorem t195485_ok : checkTreeNode 12 85 14 [1,4,0,8,6,10,3,12,11,7,2] [] [] t195485 = true := by
  dsimp only [t195485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205640_ok]
  decide +kernel
def t195484 : CertTree := (.advance 6 8 t205639)
theorem t195484_ok : checkTreeNode 12 85 14 [1,4,8,0,6,0,3,11,10,7,2] [] [] t195484 = true := by
  dsimp only [t195484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205639_ok]
  decide +kernel
def t195483 : CertTree := (.advance 6 8 t205638)
theorem t195483_ok : checkTreeNode 12 85 14 [1,4,8,10,6,0,3,11,0,7,2] [] [] t195483 = true := by
  dsimp only [t195483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205638_ok]
  decide +kernel
def t174796 : CertTree := (.conflictDup 5 7 8 10)
theorem t174796_ok : checkTreeNode 12 85 13 [1,4,0,10,6,12,3,11,8,7,2] [] [] t174796 = true := by
  decide +kernel
def t174795 : CertTree := (.conflictDup 0 3 8 11)
theorem t174795_ok : checkTreeNode 12 85 13 [1,4,12,10,6,0,3,11,8,7,2] [] [] t174795 = true := by
  decide +kernel
def t174794 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174794_ok : checkTreeNode 12 85 13 [1,4,0,10,6,0,3,11,8,7,2] [12] [] t174794 = true := by
  decide +kernel
def t174793 : CertTree := (.conflictDup 4 6 7 9)
theorem t174793_ok : checkTreeNode 12 85 13 [1,4,0,0,6,12,3,8,10,7,2] [] [] t174793 = true := by
  decide +kernel
def t174792 : CertTree := (.conflictDup 3 5 7 9)
theorem t174792_ok : checkTreeNode 12 85 13 [1,4,0,12,6,0,3,8,10,7,2] [] [] t174792 = true := by
  decide +kernel
def t174791 : CertTree := (.conflictDup 0 3 8 10)
theorem t174791_ok : checkTreeNode 12 85 13 [1,4,12,0,6,0,3,8,10,7,2] [] [] t174791 = true := by
  decide +kernel
def t174790 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t174790_ok : checkTreeNode 12 85 13 [1,4,0,0,6,0,3,8,10,7,2] [12] [] t174790 = true := by
  decide +kernel
def t174789 : CertTree := (.conflictDup 5 8 8 11)
theorem t174789_ok : checkTreeNode 12 85 13 [1,4,0,0,6,10,3,8,12,7,2] [] [] t174789 = true := by
  decide +kernel
def t174788 : CertTree := (.advance 5 7 t195505)
theorem t174788_ok : checkTreeNode 12 85 13 [1,4,0,12,6,10,3,8,0,7,2] [] [] t174788 = true := by
  dsimp only [t174788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195505_ok]
  decide +kernel
def t174787 : CertTree := (.conflictDup 1 3 4 6)
theorem t174787_ok : checkTreeNode 12 85 13 [1,4,12,0,6,10,3,8,0,7,2] [] [] t174787 = true := by
  decide +kernel
def t174786 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t174786_ok : checkTreeNode 12 85 13 [1,4,0,0,6,10,3,8,0,7,2] [12] [] t174786 = true := by
  decide +kernel
def t174785 : CertTree := (.branch false t195502 [(2,t195503),(5,t195504)])
theorem t174785_ok : checkTreeNode 12 85 13 [1,4,0,10,6,0,3,8,12,7,2] [] [] t174785 = true := by
  dsimp only [t174785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195502_ok,t195503_ok,t195504_ok]
  decide +kernel
def t174784 : CertTree := (.branch false t195499 [(2,t195500),(8,t195501)])
theorem t174784_ok : checkTreeNode 12 85 13 [1,4,0,10,6,12,3,8,0,7,2] [] [] t174784 = true := by
  dsimp only [t174784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195499_ok,t195500_ok,t195501_ok]
  decide +kernel
def t174783 : CertTree := (.conflictDup 1 3 3 5)
theorem t174783_ok : checkTreeNode 12 85 13 [1,4,12,10,6,0,3,8,0,7,2] [] [] t174783 = true := by
  decide +kernel
def t174782 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t174782_ok : checkTreeNode 12 85 13 [1,4,0,10,6,0,3,8,0,7,2] [12] [] t174782 = true := by
  decide +kernel
def t174781 : CertTree := (.branch false t195496 [(3,t195497),(5,t195498)])
theorem t174781_ok : checkTreeNode 12 85 13 [1,4,10,0,6,0,3,8,12,7,2] [] [] t174781 = true := by
  dsimp only [t174781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195496_ok,t195497_ok,t195498_ok]
  decide +kernel
def t174780 : CertTree := (.conflictDup 0 3 5 7)
theorem t174780_ok : checkTreeNode 12 85 13 [1,4,10,0,6,12,3,8,0,7,2] [] [] t174780 = true := by
  decide +kernel
def t174779 : CertTree := (.branch false t195493 [(5,t195494),(8,t195495)])
theorem t174779_ok : checkTreeNode 12 85 13 [1,4,10,12,6,0,3,8,0,7,2] [] [] t174779 = true := by
  dsimp only [t174779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195493_ok,t195494_ok,t195495_ok]
  decide +kernel
def t174778 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t174778_ok : checkTreeNode 12 85 13 [1,4,10,0,6,0,3,8,0,7,2] [12] [] t174778 = true := by
  decide +kernel
def t174777 : CertTree := (.conflictDup 5 8 8 11)
theorem t174777_ok : checkTreeNode 12 85 13 [1,4,0,0,6,8,3,10,12,7,2] [] [] t174777 = true := by
  decide +kernel
def t174776 : CertTree := (.advance 6 8 t195492)
theorem t174776_ok : checkTreeNode 12 85 13 [1,4,0,12,6,8,3,10,0,7,2] [] [] t174776 = true := by
  dsimp only [t174776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195492_ok]
  decide +kernel
def t174775 : CertTree := (.conflictDup 0 3 4 7)
theorem t174775_ok : checkTreeNode 12 85 13 [1,4,12,0,6,8,3,10,0,7,2] [] [] t174775 = true := by
  decide +kernel
def t174774 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t174774_ok : checkTreeNode 12 85 13 [1,4,0,0,6,8,3,10,0,7,2] [12] [] t174774 = true := by
  decide +kernel
def t174773 : CertTree := (.branch false t195489 [(2,t195490),(7,t195491)])
theorem t174773_ok : checkTreeNode 12 85 13 [1,4,0,10,6,8,3,0,12,7,2] [] [] t174773 = true := by
  dsimp only [t174773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195489_ok,t195490_ok,t195491_ok]
  decide +kernel
def t174772 : CertTree := (.branch false t195486 [(2,t195487),(8,t195488)])
theorem t174772_ok : checkTreeNode 12 85 13 [1,4,0,10,6,8,3,12,0,7,2] [] [] t174772 = true := by
  dsimp only [t174772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195486_ok,t195487_ok,t195488_ok]
  decide +kernel
def t174771 : CertTree := (.conflictDup 0 3 4 7)
theorem t174771_ok : checkTreeNode 12 85 13 [1,4,12,10,6,8,3,0,0,7,2] [] [] t174771 = true := by
  decide +kernel
def t174770 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t174770_ok : checkTreeNode 12 85 13 [1,4,0,10,6,8,3,0,0,7,2] [12] [] t174770 = true := by
  decide +kernel
def t174769 : CertTree := (.conflictDup 4 6 8 10)
theorem t174769_ok : checkTreeNode 12 85 13 [1,4,0,8,6,12,3,10,11,7,2] [] [] t174769 = true := by
  decide +kernel
def t174768 : CertTree := (.conflictDup 2 4 8 11)
theorem t174768_ok : checkTreeNode 12 85 13 [1,4,12,8,6,0,3,10,11,7,2] [] [] t174768 = true := by
  decide +kernel
def t174767 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174767_ok : checkTreeNode 12 85 13 [1,4,0,8,6,0,3,10,11,7,2] [12] [] t174767 = true := by
  decide +kernel
def t174766 : CertTree := (.conflictDup 2 4 8 10)
theorem t174766_ok : checkTreeNode 12 85 13 [1,4,11,8,6,0,3,10,12,7,2] [] [] t174766 = true := by
  decide +kernel
def t174765 : CertTree := (.conflictDup 2 5 5 8)
theorem t174765_ok : checkTreeNode 12 85 13 [1,4,11,8,6,12,3,10,0,7,2] [] [] t174765 = true := by
  decide +kernel
def t174764 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t174764_ok : checkTreeNode 12 85 13 [1,4,11,8,6,0,3,10,0,7,2] [12] [] t174764 = true := by
  decide +kernel
def t174763 : CertTree := (.advance 5 7 t195485)
theorem t174763_ok : checkTreeNode 12 85 13 [1,4,0,8,6,10,3,12,11,7,2] [] [] t174763 = true := by
  dsimp only [t174763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195485_ok]
  decide +kernel
def t174762 : CertTree := (.conflictDup 2 4 8 11)
theorem t174762_ok : checkTreeNode 12 85 13 [1,4,12,8,6,10,3,0,11,7,2] [] [] t174762 = true := by
  decide +kernel
def t174761 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t174761_ok : checkTreeNode 12 85 13 [1,4,0,8,6,10,3,0,11,7,2] [12] [] t174761 = true := by
  decide +kernel
def t174760 : CertTree := (.advance 0 3 t195484)
theorem t174760_ok : checkTreeNode 12 85 13 [1,4,8,0,6,0,3,11,10,7,2] [] [] t174760 = true := by
  dsimp only [t174760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195484_ok]
  decide +kernel
def t174759 : CertTree := (.advance 0 3 t195483)
theorem t174759_ok : checkTreeNode 12 85 13 [1,4,8,10,6,0,3,11,0,7,2] [] [] t174759 = true := by
  dsimp only [t174759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195483_ok]
  decide +kernel
def t141049 : CertTree := (.conflictDup 4 6 8 11)
theorem t141049_ok : checkTreeNode 12 85 12 [1,4,0,0,6,11,3,10,8,7,2] [] [] t141049 = true := by
  decide +kernel
def t141048 : CertTree := (.conflictDup 3 5 8 11)
theorem t141048_ok : checkTreeNode 12 85 12 [1,4,0,11,6,0,3,10,8,7,2] [] [] t141048 = true := by
  decide +kernel
def t141047 : CertTree := (.conflictDup 1 3 8 10)
theorem t141047_ok : checkTreeNode 12 85 12 [1,4,11,0,6,0,3,10,8,7,2] [] [] t141047 = true := by
  decide +kernel
def t141046 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141046_ok : checkTreeNode 12 85 12 [1,4,0,0,6,0,3,10,8,7,2] [11] [] t141046 = true := by
  decide +kernel
def t141045 : CertTree := (.conflictDup 4 7 7 9)
theorem t141045_ok : checkTreeNode 12 85 12 [1,4,0,0,6,10,3,11,8,7,2] [] [] t141045 = true := by
  decide +kernel
def t141044 : CertTree := (.conflictDup 3 5 8 11)
theorem t141044_ok : checkTreeNode 12 85 12 [1,4,0,11,6,10,3,0,8,7,2] [] [] t141044 = true := by
  decide +kernel
def t141043 : CertTree := (.conflictDup 1 3 8 10)
theorem t141043_ok : checkTreeNode 12 85 12 [1,4,11,0,6,10,3,0,8,7,2] [] [] t141043 = true := by
  decide +kernel
def t141042 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t141042_ok : checkTreeNode 12 85 12 [1,4,0,0,6,10,3,0,8,7,2] [11] [] t141042 = true := by
  decide +kernel
def t141041 : CertTree := (.branch false t174794 [(2,t174795),(5,t174796)])
theorem t141041_ok : checkTreeNode 12 85 12 [1,4,0,10,6,0,3,11,8,7,2] [] [] t141041 = true := by
  dsimp only [t141041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174794_ok,t174795_ok,t174796_ok]
  decide +kernel
def t141040 : CertTree := (.conflictDup 4 6 8 11)
theorem t141040_ok : checkTreeNode 12 85 12 [1,4,0,10,6,11,3,0,8,7,2] [] [] t141040 = true := by
  decide +kernel
def t141039 : CertTree := (.conflictDup 1 3 8 10)
theorem t141039_ok : checkTreeNode 12 85 12 [1,4,11,10,6,0,3,0,8,7,2] [] [] t141039 = true := by
  decide +kernel
def t141038 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141038_ok : checkTreeNode 12 85 12 [1,4,0,10,6,0,3,0,8,7,2] [11] [] t141038 = true := by
  decide +kernel
def t141037 : CertTree := (.branch false t174790 [(2,t174791),(3,t174792),(5,t174793)])
theorem t141037_ok : checkTreeNode 12 85 12 [1,4,0,0,6,0,3,8,10,7,2] [] [] t141037 = true := by
  dsimp only [t141037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174790_ok,t174791_ok,t174792_ok,t174793_ok]
  decide +kernel
def t141036 : CertTree := (.branch false t174786 [(2,t174787),(3,t174788),(8,t174789)])
theorem t141036_ok : checkTreeNode 12 85 12 [1,4,0,0,6,10,3,8,0,7,2] [] [] t141036 = true := by
  dsimp only [t141036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174786_ok,t174787_ok,t174788_ok,t174789_ok]
  decide +kernel
def t141035 : CertTree := (.branch false t174782 [(2,t174783),(5,t174784),(8,t174785)])
theorem t141035_ok : checkTreeNode 12 85 12 [1,4,0,10,6,0,3,8,0,7,2] [] [] t141035 = true := by
  dsimp only [t141035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174782_ok,t174783_ok,t174784_ok,t174785_ok]
  decide +kernel
def t141034 : CertTree := (.branch false t174778 [(3,t174779),(5,t174780),(8,t174781)])
theorem t141034_ok : checkTreeNode 12 85 12 [1,4,10,0,6,0,3,8,0,7,2] [] [] t141034 = true := by
  dsimp only [t141034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174778_ok,t174779_ok,t174780_ok,t174781_ok]
  decide +kernel
def t141033 : CertTree := (.branch false t174774 [(2,t174775),(3,t174776),(8,t174777)])
theorem t141033_ok : checkTreeNode 12 85 12 [1,4,0,0,6,8,3,10,0,7,2] [] [] t141033 = true := by
  dsimp only [t141033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174774_ok,t174775_ok,t174776_ok,t174777_ok]
  decide +kernel
def t141032 : CertTree := (.branch false t174770 [(2,t174771),(7,t174772),(8,t174773)])
theorem t141032_ok : checkTreeNode 12 85 12 [1,4,0,10,6,8,3,0,0,7,2] [] [] t141032 = true := by
  dsimp only [t141032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174770_ok,t174771_ok,t174772_ok,t174773_ok]
  decide +kernel
def t141031 : CertTree := (.conflictDup 3 5 6 8)
theorem t141031_ok : checkTreeNode 12 85 12 [1,4,0,8,6,0,3,11,10,7,2] [] [] t141031 = true := by
  decide +kernel
def t141030 : CertTree := (.conflictDup 4 6 8 10)
theorem t141030_ok : checkTreeNode 12 85 12 [1,4,0,8,6,11,3,0,10,7,2] [] [] t141030 = true := by
  decide +kernel
def t141029 : CertTree := (.conflictDup 2 4 8 11)
theorem t141029_ok : checkTreeNode 12 85 12 [1,4,11,8,6,0,3,0,10,7,2] [] [] t141029 = true := by
  decide +kernel
def t141028 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141028_ok : checkTreeNode 12 85 12 [1,4,0,8,6,0,3,0,10,7,2] [11] [] t141028 = true := by
  decide +kernel
def t141027 : CertTree := (.branch false t174767 [(2,t174768),(5,t174769)])
theorem t141027_ok : checkTreeNode 12 85 12 [1,4,0,8,6,0,3,10,11,7,2] [] [] t141027 = true := by
  dsimp only [t141027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174767_ok,t174768_ok,t174769_ok]
  decide +kernel
def t141026 : CertTree := (.conflictDup 3 5 5 7)
theorem t141026_ok : checkTreeNode 12 85 12 [1,4,0,8,6,11,3,10,0,7,2] [] [] t141026 = true := by
  decide +kernel
def t141025 : CertTree := (.branch false t174764 [(5,t174765),(8,t174766)])
theorem t141025_ok : checkTreeNode 12 85 12 [1,4,11,8,6,0,3,10,0,7,2] [] [] t141025 = true := by
  dsimp only [t141025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174764_ok,t174765_ok,t174766_ok]
  decide +kernel
def t141024 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t141024_ok : checkTreeNode 12 85 12 [1,4,0,8,6,0,3,10,0,7,2] [11] [] t141024 = true := by
  decide +kernel
def t141023 : CertTree := (.branch false t174761 [(2,t174762),(7,t174763)])
theorem t141023_ok : checkTreeNode 12 85 12 [1,4,0,8,6,10,3,0,11,7,2] [] [] t141023 = true := by
  dsimp only [t141023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174761_ok,t174762_ok,t174763_ok]
  decide +kernel
def t141022 : CertTree := (.conflictDup 3 5 6 8)
theorem t141022_ok : checkTreeNode 12 85 12 [1,4,0,8,6,10,3,11,0,7,2] [] [] t141022 = true := by
  decide +kernel
def t141021 : CertTree := (.conflictDup 2 4 4 7)
theorem t141021_ok : checkTreeNode 12 85 12 [1,4,11,8,6,10,3,0,0,7,2] [] [] t141021 = true := by
  decide +kernel
def t141020 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t141020_ok : checkTreeNode 12 85 12 [1,4,0,8,6,10,3,0,0,7,2] [11] [] t141020 = true := by
  decide +kernel
def t141019 : CertTree := (.advance 1 3 t174760)
theorem t141019_ok : checkTreeNode 12 85 12 [1,4,8,0,6,0,3,11,10,7,2] [] [] t141019 = true := by
  dsimp only [t141019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174760_ok]
  decide +kernel
def t141018 : CertTree := (.conflictDup 4 6 8 10)
theorem t141018_ok : checkTreeNode 12 85 12 [1,4,8,0,6,11,3,0,10,7,2] [] [] t141018 = true := by
  decide +kernel
def t141017 : CertTree := (.conflictDup 2 4 8 11)
theorem t141017_ok : checkTreeNode 12 85 12 [1,4,8,11,6,0,3,0,10,7,2] [] [] t141017 = true := by
  decide +kernel
def t141016 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t141016_ok : checkTreeNode 12 85 12 [1,4,8,0,6,0,3,0,10,7,2] [11] [] t141016 = true := by
  decide +kernel
def t141015 : CertTree := (.conflictDup 2 4 8 10)
theorem t141015_ok : checkTreeNode 12 85 12 [1,4,8,10,6,0,3,0,11,7,2] [] [] t141015 = true := by
  decide +kernel
def t141014 : CertTree := (.advance 1 3 t174759)
theorem t141014_ok : checkTreeNode 12 85 12 [1,4,8,10,6,0,3,11,0,7,2] [] [] t141014 = true := by
  dsimp only [t141014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174759_ok]
  decide +kernel
def t141013 : CertTree := (.dual 10001 [(1667,p 0x174c841c420c),(3333,p 0x264210)] [])
theorem t141013_ok : checkTreeNode 12 85 12 [1,4,8,10,6,11,3,0,0,7,2] [] [] t141013 = true := by
  decide +kernel
def t141012 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t141012_ok : checkTreeNode 12 85 12 [1,4,8,10,6,0,3,0,0,7,2] [11] [] t141012 = true := by
  decide +kernel
def t141011 : CertTree := (.conflictDup 4 6 8 11)
theorem t141011_ok : checkTreeNode 12 85 12 [1,4,0,0,6,11,3,9,7,8,2] [] [] t141011 = true := by
  decide +kernel
def t141010 : CertTree := (.conflictDup 3 5 8 11)
theorem t141010_ok : checkTreeNode 12 85 12 [1,4,0,11,6,0,3,9,7,8,2] [] [] t141010 = true := by
  decide +kernel
def t141009 : CertTree := (.conflictDup 1 3 8 10)
theorem t141009_ok : checkTreeNode 12 85 12 [1,4,11,0,6,0,3,9,7,8,2] [] [] t141009 = true := by
  decide +kernel
def t141008 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141008_ok : checkTreeNode 12 85 12 [1,4,0,0,6,0,3,9,7,8,2] [11] [] t141008 = true := by
  decide +kernel
def t141007 : CertTree := (.conflictDup 0 3 6 8)
theorem t141007_ok : checkTreeNode 12 85 12 [1,4,9,0,6,0,3,11,7,8,2] [] [] t141007 = true := by
  decide +kernel
def t141006 : CertTree := (.conflictDup 4 6 8 11)
theorem t141006_ok : checkTreeNode 12 85 12 [1,4,9,0,6,11,3,0,7,8,2] [] [] t141006 = true := by
  decide +kernel
def t141005 : CertTree := (.conflictDup 3 5 8 11)
theorem t141005_ok : checkTreeNode 12 85 12 [1,4,9,11,6,0,3,0,7,8,2] [] [] t141005 = true := by
  decide +kernel
def t141004 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t141004_ok : checkTreeNode 12 85 12 [1,4,9,0,6,0,3,0,7,8,2] [11] [] t141004 = true := by
  decide +kernel
def t102226 : CertTree := (.dual 4 [(1,p 0x22420e1cc6162106),(1,p 0x89083873182108)] [])
theorem t102226_ok : checkTreeNode 12 85 11 [1,4,7,0,9,0,3,0,10,6,2] [] [] t102226 = true := by
  decide +kernel
def t102225 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t102225_ok : checkTreeNode 12 85 11 [1,4,7,0,9,0,3,10,0,6,2] [] [] t102225 = true := by
  decide +kernel
def t102224 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t102224_ok : checkTreeNode 12 85 11 [1,4,7,0,9,10,3,0,0,6,2] [] [] t102224 = true := by
  decide +kernel
def t102223 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t102223_ok : checkTreeNode 12 85 11 [1,4,7,10,9,0,3,0,0,6,2] [] [] t102223 = true := by
  decide +kernel
def t102222 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102222_ok : checkTreeNode 12 85 11 [1,4,7,0,9,0,3,0,0,6,2] [10] [] t102222 = true := by
  decide +kernel
def t102129 : CertTree := (.branch false t141046 [(2,t141047),(3,t141048),(5,t141049)])
theorem t102129_ok : checkTreeNode 12 85 11 [1,4,0,0,6,0,3,10,8,7,2] [] [] t102129 = true := by
  dsimp only [t102129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141046_ok,t141047_ok,t141048_ok,t141049_ok]
  decide +kernel
def t102128 : CertTree := (.branch false t141042 [(2,t141043),(3,t141044),(7,t141045)])
theorem t102128_ok : checkTreeNode 12 85 11 [1,4,0,0,6,10,3,0,8,7,2] [] [] t102128 = true := by
  dsimp only [t102128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141042_ok,t141043_ok,t141044_ok,t141045_ok]
  decide +kernel
def t102127 : CertTree := (.branch false t141038 [(2,t141039),(5,t141040),(7,t141041)])
theorem t102127_ok : checkTreeNode 12 85 11 [1,4,0,10,6,0,3,0,8,7,2] [] [] t102127 = true := by
  dsimp only [t102127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141038_ok,t141039_ok,t141040_ok,t141041_ok]
  decide +kernel
def t102126 : CertTree := (.conflictDup 0 3 8 10)
theorem t102126_ok : checkTreeNode 12 85 11 [1,4,10,0,6,0,3,0,8,7,2] [] [] t102126 = true := by
  decide +kernel
def t102125 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t102125_ok : checkTreeNode 12 85 11 [1,4,0,0,6,0,3,0,8,7,2] [10] [] t102125 = true := by
  decide +kernel
def t102124 : CertTree := (.advance 6 8 t141037)
theorem t102124_ok : checkTreeNode 12 85 11 [1,4,0,0,6,0,3,8,10,7,2] [] [] t102124 = true := by
  dsimp only [t102124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141037_ok]
  decide +kernel
def t102123 : CertTree := (.advance 6 8 t141036)
theorem t102123_ok : checkTreeNode 12 85 11 [1,4,0,0,6,10,3,8,0,7,2] [] [] t102123 = true := by
  dsimp only [t102123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141036_ok]
  decide +kernel
def t102122 : CertTree := (.advance 6 8 t141035)
theorem t102122_ok : checkTreeNode 12 85 11 [1,4,0,10,6,0,3,8,0,7,2] [] [] t102122 = true := by
  dsimp only [t102122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141035_ok]
  decide +kernel
def t102121 : CertTree := (.advance 6 8 t141034)
theorem t102121_ok : checkTreeNode 12 85 11 [1,4,10,0,6,0,3,8,0,7,2] [] [] t102121 = true := by
  dsimp only [t102121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141034_ok]
  decide +kernel
def t102120 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t102120_ok : checkTreeNode 12 85 11 [1,4,0,0,6,0,3,8,0,7,2] [10] [] t102120 = true := by
  decide +kernel
def t102119 : CertTree := (.conflictDup 4 7 8 10)
theorem t102119_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,3,0,10,7,2] [] [] t102119 = true := by
  decide +kernel
def t102118 : CertTree := (.advance 5 7 t141033)
theorem t102118_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,3,10,0,7,2] [] [] t102118 = true := by
  dsimp only [t102118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141033_ok]
  decide +kernel
def t102117 : CertTree := (.advance 5 7 t141032)
theorem t102117_ok : checkTreeNode 12 85 11 [1,4,0,10,6,8,3,0,0,7,2] [] [] t102117 = true := by
  dsimp only [t102117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141032_ok]
  decide +kernel
def t102116 : CertTree := (.conflictDup 1 3 4 6)
theorem t102116_ok : checkTreeNode 12 85 11 [1,4,10,0,6,8,3,0,0,7,2] [] [] t102116 = true := by
  decide +kernel
def t102115 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t102115_ok : checkTreeNode 12 85 11 [1,4,0,0,6,8,3,0,0,7,2] [10] [] t102115 = true := by
  decide +kernel
def t102114 : CertTree := (.branch false t141028 [(2,t141029),(5,t141030),(7,t141031)])
theorem t102114_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,3,0,10,7,2] [] [] t102114 = true := by
  dsimp only [t102114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141028_ok,t141029_ok,t141030_ok,t141031_ok]
  decide +kernel
def t102113 : CertTree := (.branch false t141024 [(2,t141025),(5,t141026),(8,t141027)])
theorem t102113_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,3,10,0,7,2] [] [] t102113 = true := by
  dsimp only [t102113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141024_ok,t141025_ok,t141026_ok,t141027_ok]
  decide +kernel
def t102112 : CertTree := (.branch false t141020 [(2,t141021),(7,t141022),(8,t141023)])
theorem t102112_ok : checkTreeNode 12 85 11 [1,4,0,8,6,10,3,0,0,7,2] [] [] t102112 = true := by
  dsimp only [t102112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141020_ok,t141021_ok,t141022_ok,t141023_ok]
  decide +kernel
def t102111 : CertTree := (.conflictDup 1 3 3 5)
theorem t102111_ok : checkTreeNode 12 85 11 [1,4,10,8,6,0,3,0,0,7,2] [] [] t102111 = true := by
  decide +kernel
def t102110 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102110_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,3,0,0,7,2] [10] [] t102110 = true := by
  decide +kernel
def t102109 : CertTree := (.branch false t141016 [(3,t141017),(5,t141018),(7,t141019)])
theorem t102109_ok : checkTreeNode 12 85 11 [1,4,8,0,6,0,3,0,10,7,2] [] [] t102109 = true := by
  dsimp only [t102109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141016_ok,t141017_ok,t141018_ok,t141019_ok]
  decide +kernel
def t102108 : CertTree := (.conflictDup 0 3 6 8)
theorem t102108_ok : checkTreeNode 12 85 11 [1,4,8,0,6,0,3,10,0,7,2] [] [] t102108 = true := by
  decide +kernel
def t102107 : CertTree := (.conflictDup 0 3 5 7)
theorem t102107_ok : checkTreeNode 12 85 11 [1,4,8,0,6,10,3,0,0,7,2] [] [] t102107 = true := by
  decide +kernel
def t102106 : CertTree := (.branch false t141012 [(5,t141013),(7,t141014),(8,t141015)])
theorem t102106_ok : checkTreeNode 12 85 11 [1,4,8,10,6,0,3,0,0,7,2] [] [] t102106 = true := by
  dsimp only [t102106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141012_ok,t141013_ok,t141014_ok,t141015_ok]
  decide +kernel
def t102105 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102105_ok : checkTreeNode 12 85 11 [1,4,8,0,6,0,3,0,0,7,2] [10] [] t102105 = true := by
  decide +kernel
def t102104 : CertTree := (.branch false t141008 [(2,t141009),(3,t141010),(5,t141011)])
theorem t102104_ok : checkTreeNode 12 85 11 [1,4,0,0,6,0,3,9,7,8,2] [] [] t102104 = true := by
  dsimp only [t102104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141008_ok,t141009_ok,t141010_ok,t141011_ok]
  decide +kernel
def t102103 : CertTree := (.branch false t141004 [(3,t141005),(5,t141006),(7,t141007)])
theorem t102103_ok : checkTreeNode 12 85 11 [1,4,9,0,6,0,3,0,7,8,2] [] [] t102103 = true := by
  dsimp only [t102103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141004_ok,t141005_ok,t141006_ok,t141007_ok]
  decide +kernel
def t102102 : CertTree := (.conflictDup 4 7 8 10)
theorem t102102_ok : checkTreeNode 12 85 11 [1,4,0,9,6,8,3,0,7,10,2] [] [] t102102 = true := by
  decide +kernel
def t102101 : CertTree := (.conflictDup 4 7 7 9)
theorem t102101_ok : checkTreeNode 12 85 11 [1,4,0,9,6,8,3,10,7,0,2] [] [] t102101 = true := by
  decide +kernel
def t102100 : CertTree := (.conflictDup 1 3 4 6)
theorem t102100_ok : checkTreeNode 12 85 11 [1,4,10,9,6,8,3,0,7,0,2] [] [] t102100 = true := by
  decide +kernel
def t102099 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102099_ok : checkTreeNode 12 85 11 [1,4,0,9,6,8,3,0,7,0,2] [10] [] t102099 = true := by
  decide +kernel
def t102098 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t102098_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,3,10,7,9,2] [] [] t102098 = true := by
  decide +kernel
def t102097 : CertTree := (.conflictDup 4 6 8 10)
theorem t102097_ok : checkTreeNode 12 85 11 [1,4,0,8,6,10,3,0,7,9,2] [] [] t102097 = true := by
  decide +kernel
def t102096 : CertTree := (.conflictDup 2 4 8 11)
theorem t102096_ok : checkTreeNode 12 85 11 [1,4,10,8,6,0,3,0,7,9,2] [] [] t102096 = true := by
  decide +kernel
def t102095 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102095_ok : checkTreeNode 12 85 11 [1,4,0,8,6,0,3,0,7,9,2] [10] [] t102095 = true := by
  decide +kernel
def t102094 : CertTree := (.conflictDup 5 7 9 11)
theorem t102094_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,3,0,7,10,2] [] [] t102094 = true := by
  decide +kernel
def t102093 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t102093_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,3,10,7,0,2] [] [] t102093 = true := by
  decide +kernel
def t102092 : CertTree := (.conflictDup 2 4 4 7)
theorem t102092_ok : checkTreeNode 12 85 11 [1,4,10,8,6,9,3,0,7,0,2] [] [] t102092 = true := by
  decide +kernel
def t102091 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102091_ok : checkTreeNode 12 85 11 [1,4,0,8,6,9,3,0,7,0,2] [10] [] t102091 = true := by
  decide +kernel
def t102090 : CertTree := (.conflictDup 0 3 6 8)
theorem t102090_ok : checkTreeNode 12 85 11 [1,4,8,0,6,0,3,10,7,9,2] [] [] t102090 = true := by
  decide +kernel
def t102089 : CertTree := (.conflictDup 4 6 8 10)
theorem t102089_ok : checkTreeNode 12 85 11 [1,4,8,0,6,10,3,0,7,9,2] [] [] t102089 = true := by
  decide +kernel
def t102088 : CertTree := (.conflictDup 2 4 8 11)
theorem t102088_ok : checkTreeNode 12 85 11 [1,4,8,10,6,0,3,0,7,9,2] [] [] t102088 = true := by
  decide +kernel
def t102087 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102087_ok : checkTreeNode 12 85 11 [1,4,8,0,6,0,3,0,7,9,2] [10] [] t102087 = true := by
  decide +kernel
def t64218 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t64218_ok : checkTreeNode 12 85 10 [1,4,7,0,0,0,3,0,9,6,2] [] [] t64218 = true := by
  decide +kernel
def t64217 : CertTree := (.conflictDup 0 3 6 8)
theorem t64217_ok : checkTreeNode 12 85 10 [1,4,7,0,0,0,3,9,0,6,2] [] [] t64217 = true := by
  decide +kernel
def t64216 : CertTree := (.conflictDup 0 3 5 7)
theorem t64216_ok : checkTreeNode 12 85 10 [1,4,7,0,0,9,3,0,0,6,2] [] [] t64216 = true := by
  decide +kernel
def t64215 : CertTree := (.branch false t102222 [(3,t102223),(5,t102224),(7,t102225),(8,t102226)])
theorem t64215_ok : checkTreeNode 12 85 10 [1,4,7,0,9,0,3,0,0,6,2] [] [] t64215 = true := by
  dsimp only [t64215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102222_ok,t102223_ok,t102224_ok,t102225_ok,t102226_ok]
  decide +kernel
def t64214 : CertTree := (.dual 10000 [(3333,p 0x1744841c7962948),(3334,p 0x21081a294a)] [])
theorem t64214_ok : checkTreeNode 12 85 10 [1,4,7,9,0,0,3,0,0,6,2] [] [] t64214 = true := by
  decide +kernel
def t64213 : CertTree := (.dual 48 [(2,p 0x175cb41c9a278c41852082902),(1,p 0x175c941c89e68a41842082102),(2,p 0x175c841c89e68841842082102),(3,p 0x1744841c79a2908),(1,p 0x84206962108)] [])
theorem t64213_ok : checkTreeNode 12 85 10 [1,4,7,0,0,0,3,0,0,6,2] [9] [] t64213 = true := by
  decide +kernel
def t64139 : CertTree := (.branch false t102125 [(2,t102126),(3,t102127),(5,t102128),(7,t102129)])
theorem t64139_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,3,0,8,7,2] [] [] t64139 = true := by
  dsimp only [t64139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102125_ok,t102126_ok,t102127_ok,t102128_ok,t102129_ok]
  decide +kernel
def t64138 : CertTree := (.branch false t102120 [(2,t102121),(3,t102122),(5,t102123),(8,t102124)])
theorem t64138_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,3,8,0,7,2] [] [] t64138 = true := by
  dsimp only [t64138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102120_ok,t102121_ok,t102122_ok,t102123_ok,t102124_ok]
  decide +kernel
def t64137 : CertTree := (.branch false t102115 [(2,t102116),(3,t102117),(7,t102118),(8,t102119)])
theorem t64137_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,3,0,0,7,2] [] [] t64137 = true := by
  dsimp only [t64137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102115_ok,t102116_ok,t102117_ok,t102118_ok,t102119_ok]
  decide +kernel
def t64136 : CertTree := (.branch false t102110 [(2,t102111),(5,t102112),(7,t102113),(8,t102114)])
theorem t64136_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,3,0,0,7,2] [] [] t64136 = true := by
  dsimp only [t64136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102110_ok,t102111_ok,t102112_ok,t102113_ok,t102114_ok]
  decide +kernel
def t64135 : CertTree := (.branch false t102105 [(3,t102106),(5,t102107),(7,t102108),(8,t102109)])
theorem t64135_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,3,0,0,7,2] [] [] t64135 = true := by
  dsimp only [t64135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102105_ok,t102106_ok,t102107_ok,t102108_ok,t102109_ok]
  decide +kernel
def t64134 : CertTree := (.advance 9 11 t102104)
theorem t64134_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,3,9,7,8,2] [] [] t64134 = true := by
  dsimp only [t64134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102104_ok]
  decide +kernel
def t64133 : CertTree := (.conflictDup 4 6 8 10)
theorem t64133_ok : checkTreeNode 12 85 10 [1,4,0,0,6,9,3,0,7,8,2] [] [] t64133 = true := by
  decide +kernel
def t64132 : CertTree := (.conflictDup 3 5 8 10)
theorem t64132_ok : checkTreeNode 12 85 10 [1,4,0,9,6,0,3,0,7,8,2] [] [] t64132 = true := by
  decide +kernel
def t64131 : CertTree := (.advance 9 11 t102103)
theorem t64131_ok : checkTreeNode 12 85 10 [1,4,9,0,6,0,3,0,7,8,2] [] [] t64131 = true := by
  dsimp only [t64131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102103_ok]
  decide +kernel
def t64130 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t64130_ok : checkTreeNode 12 85 10 [1,4,0,0,6,0,3,0,7,8,2] [9] [] t64130 = true := by
  decide +kernel
def t64129 : CertTree := (.conflictDup 5 7 9 11)
theorem t64129_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,3,0,7,9,2] [] [] t64129 = true := by
  decide +kernel
def t64128 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t64128_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,3,9,7,0,2] [] [] t64128 = true := by
  decide +kernel
def t64127 : CertTree := (.branch false t102099 [(2,t102100),(7,t102101),(9,t102102)])
theorem t64127_ok : checkTreeNode 12 85 10 [1,4,0,9,6,8,3,0,7,0,2] [] [] t64127 = true := by
  dsimp only [t64127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102099_ok,t102100_ok,t102101_ok,t102102_ok]
  decide +kernel
def t64126 : CertTree := (.conflictDup 0 3 4 6)
theorem t64126_ok : checkTreeNode 12 85 10 [1,4,9,0,6,8,3,0,7,0,2] [] [] t64126 = true := by
  decide +kernel
def t64125 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t64125_ok : checkTreeNode 12 85 10 [1,4,0,0,6,8,3,0,7,0,2] [9] [] t64125 = true := by
  decide +kernel
def t64124 : CertTree := (.branch false t102095 [(2,t102096),(5,t102097),(7,t102098)])
theorem t64124_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,3,0,7,9,2] [] [] t64124 = true := by
  dsimp only [t64124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102095_ok,t102096_ok,t102097_ok,t102098_ok]
  decide +kernel
def t64123 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t64123_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,3,9,7,0,2] [] [] t64123 = true := by
  decide +kernel
def t64122 : CertTree := (.branch false t102091 [(2,t102092),(7,t102093),(9,t102094)])
theorem t64122_ok : checkTreeNode 12 85 10 [1,4,0,8,6,9,3,0,7,0,2] [] [] t64122 = true := by
  dsimp only [t64122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102091_ok,t102092_ok,t102093_ok,t102094_ok]
  decide +kernel
def t64121 : CertTree := (.conflictDup 0 3 3 5)
theorem t64121_ok : checkTreeNode 12 85 10 [1,4,9,8,6,0,3,0,7,0,2] [] [] t64121 = true := by
  decide +kernel
def t64120 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64120_ok : checkTreeNode 12 85 10 [1,4,0,8,6,0,3,0,7,0,2] [9] [] t64120 = true := by
  decide +kernel
def t64119 : CertTree := (.branch false t102087 [(3,t102088),(5,t102089),(7,t102090)])
theorem t64119_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,3,0,7,9,2] [] [] t64119 = true := by
  dsimp only [t64119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102087_ok,t102088_ok,t102089_ok,t102090_ok]
  decide +kernel
def t64118 : CertTree := (.conflictDup 1 3 6 8)
theorem t64118_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,3,9,7,0,2] [] [] t64118 = true := by
  decide +kernel
def t64117 : CertTree := (.conflictDup 1 3 5 7)
theorem t64117_ok : checkTreeNode 12 85 10 [1,4,8,0,6,9,3,0,7,0,2] [] [] t64117 = true := by
  decide +kernel
def t64116 : CertTree := (.dual 9998 [(161,p 0x2e5a925c941c88e62873103186),(968,p 0x172d492e4a0e4473143188),(161,p 0x172d49264a0e4473143188),(645,p 0xb96a49121071e318a)] [])
theorem t64116_ok : checkTreeNode 12 85 10 [1,4,8,9,6,0,3,0,7,0,2] [] [] t64116 = true := by
  decide +kernel
def t64115 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64115_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,3,0,7,0,2] [9] [] t64115 = true := by
  decide +kernel
def t64114 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t64114_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,3,7,0,9,2] [] [] t64114 = true := by
  decide +kernel
def t64113 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c831468a41852082902),(1,p 0x16a5073182108)] [])
theorem t64113_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,3,7,9,0,2] [] [] t64113 = true := by
  decide +kernel
def t64112 : CertTree := (.conflictDup 1 3 5 7)
theorem t64112_ok : checkTreeNode 12 85 10 [1,4,8,0,6,9,3,7,0,0,2] [] [] t64112 = true := by
  decide +kernel
def t64111 : CertTree := (.dual 10001 [(417,p 0x2eb96940b49c99062873103186),(833,p 0x175cb4a04a4e4473143188),(833,p 0xb528318c)] [])
theorem t64111_ok : checkTreeNode 12 85 10 [1,4,8,9,6,0,3,7,0,0,2] [] [] t64111 = true := by
  decide +kernel
def t64110 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t64110_ok : checkTreeNode 12 85 10 [1,4,8,0,6,0,3,7,0,0,2] [9] [] t64110 = true := by
  decide +kernel
def t34321 : CertTree := (.branch false t64213 [(3,t64214),(4,t64215),(5,t64216),(7,t64217),(8,t64218)])
theorem t34321_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,3,0,0,6,2] [] [] t34321 = true := by
  dsimp only [t34321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64213_ok,t64214_ok,t64215_ok,t64216_ok,t64217_ok,t64218_ok]
  decide +kernel
def t34248 : CertTree := (.advance 9 11 t64139)
theorem t34248_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,3,0,8,7,2] [] [] t34248 = true := by
  dsimp only [t34248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64139_ok]
  decide +kernel
def t34247 : CertTree := (.advance 9 11 t64138)
theorem t34247_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,3,8,0,7,2] [] [] t34247 = true := by
  dsimp only [t34247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64138_ok]
  decide +kernel
def t34246 : CertTree := (.advance 9 11 t64137)
theorem t34246_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,3,0,0,7,2] [] [] t34246 = true := by
  dsimp only [t34246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64137_ok]
  decide +kernel
def t34245 : CertTree := (.advance 9 11 t64136)
theorem t34245_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,3,0,0,7,2] [] [] t34245 = true := by
  dsimp only [t34245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64136_ok]
  decide +kernel
def t34244 : CertTree := (.advance 9 11 t64135)
theorem t34244_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,3,0,0,7,2] [] [] t34244 = true := by
  dsimp only [t34244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64135_ok]
  decide +kernel
def t34243 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t34243_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,3,0,0,7,2] [8] [] t34243 = true := by
  decide +kernel
def t34242 : CertTree := (.branch false t64130 [(2,t64131),(3,t64132),(5,t64133),(7,t64134)])
theorem t34242_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,3,0,7,8,2] [] [] t34242 = true := by
  dsimp only [t34242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64130_ok,t64131_ok,t64132_ok,t64133_ok,t64134_ok]
  decide +kernel
def t34241 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c990628d2c518828c2),(1,p 0x172d4916a40b51c990628d2c418820c2)] [])
theorem t34241_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,3,8,7,0,2] [] [] t34241 = true := by
  decide +kernel
def t34240 : CertTree := (.branch false t64125 [(2,t64126),(3,t64127),(7,t64128),(9,t64129)])
theorem t34240_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,3,0,7,0,2] [] [] t34240 = true := by
  dsimp only [t34240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64125_ok,t64126_ok,t64127_ok,t64128_ok,t64129_ok]
  decide +kernel
def t34239 : CertTree := (.branch false t64120 [(2,t64121),(5,t64122),(7,t64123),(9,t64124)])
theorem t34239_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,3,0,7,0,2] [] [] t34239 = true := by
  dsimp only [t34239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64120_ok,t64121_ok,t64122_ok,t64123_ok,t64124_ok]
  decide +kernel
def t34238 : CertTree := (.branch false t64115 [(3,t64116),(5,t64117),(7,t64118),(9,t64119)])
theorem t34238_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,3,0,7,0,2] [] [] t34238 = true := by
  dsimp only [t34238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64115_ok,t64116_ok,t64117_ok,t64118_ok,t64119_ok]
  decide +kernel
def t34237 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t34237_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,3,0,7,0,2] [8] [] t34237 = true := by
  decide +kernel
def t34236 : CertTree := (.conflictDup 6 8 9 11)
theorem t34236_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,3,7,0,8,2] [] [] t34236 = true := by
  decide +kernel
def t34235 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t34235_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,3,7,8,0,2] [] [] t34235 = true := by
  decide +kernel
def t34234 : CertTree := (.dual 9998 [(89,p 0x175cb4a05a4e2d2616929344718838c2),(268,p 0x175cb4a05a4e2d2612929134518828c2),(1964,p 0x2e992940b1c318818c2),(1161,p 0x5c94a42108)] [])
theorem t34234_ok : checkTreeNode 12 85 9 [1,4,0,0,6,8,3,7,0,0,2] [] [] t34234 = true := by
  decide +kernel
def t34233 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t34233_ok : checkTreeNode 12 85 9 [1,4,0,8,6,0,3,7,0,0,2] [] [] t34233 = true := by
  decide +kernel
def t34232 : CertTree := (.branch false t64110 [(3,t64111),(5,t64112),(8,t64113),(9,t64114)])
theorem t34232_ok : checkTreeNode 12 85 9 [1,4,8,0,6,0,3,7,0,0,2] [] [] t34232 = true := by
  dsimp only [t34232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64110_ok,t64111_ok,t64112_ok,t64113_ok,t64114_ok]
  decide +kernel
def t34231 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t34231_ok : checkTreeNode 12 85 9 [1,4,0,0,6,0,3,7,0,0,2] [8] [] t34231 = true := by
  decide +kernel
def t17285 : CertTree := (.advance 9 11 t34321)
theorem t17285_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,3,0,0,6,2] [] [] t17285 = true := by
  dsimp only [t17285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34321_ok]
  decide +kernel
def t17284 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t17284_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,3,0,0,6,2] [7] [] t17284 = true := by
  decide +kernel
def t17262 : CertTree := (.branch false t34243 [(2,t34244),(3,t34245),(5,t34246),(7,t34247),(8,t34248)])
theorem t17262_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,3,0,0,7,2] [] [] t17262 = true := by
  dsimp only [t17262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34243_ok,t34244_ok,t34245_ok,t34246_ok,t34247_ok,t34248_ok]
  decide +kernel
def t17261 : CertTree := (.branch false t34237 [(2,t34238),(3,t34239),(5,t34240),(7,t34241),(9,t34242)])
theorem t17261_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,3,0,7,0,2] [] [] t17261 = true := by
  dsimp only [t17261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34237_ok,t34238_ok,t34239_ok,t34240_ok,t34241_ok,t34242_ok]
  decide +kernel
def t17260 : CertTree := (.branch false t34231 [(2,t34232),(3,t34233),(5,t34234),(8,t34235),(9,t34236)])
theorem t17260_ok : checkTreeNode 12 85 8 [1,4,0,0,6,0,3,7,0,0,2] [] [] t17260 = true := by
  dsimp only [t17260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34231_ok,t34232_ok,t34233_ok,t34234_ok,t34235_ok,t34236_ok]
  decide +kernel
end Pure12L85
