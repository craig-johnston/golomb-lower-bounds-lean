import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211199 : CertTree := (.conflictDup 2 4 7 9)
theorem t211199_ok : checkTreeNode 12 85 19 [1,8,18,7,4,10,6,13,12,3,2] [] [] t211199 = true := by
  decide +kernel
def t211198 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211198_ok : checkTreeNode 12 85 19 [1,8,0,7,4,10,6,13,12,3,2] [18] [] t211198 = true := by
  decide +kernel
def t211081 : CertTree := (.branch false t211198 [(2,t211199)])
theorem t211081_ok : checkTreeNode 12 85 18 [1,8,0,7,4,10,6,13,12,3,2] [] [] t211081 = true := by
  dsimp only [t211081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211198_ok,t211199_ok]
  decide +kernel
def t210769 : CertTree := (.advance 8 11 t211081)
theorem t210769_ok : checkTreeNode 12 85 17 [1,8,0,7,4,10,6,13,12,3,2] [] [] t210769 = true := by
  dsimp only [t210769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211081_ok]
  decide +kernel
def t209846 : CertTree := (.conflictDup 1 3 8 11)
theorem t209846_ok : checkTreeNode 12 85 16 [1,8,12,14,4,7,6,10,15,3,2] [] [] t209846 = true := by
  decide +kernel
def t209845 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209845_ok : checkTreeNode 12 85 16 [1,8,12,14,4,7,6,10,0,3,2] [15] [] t209845 = true := by
  decide +kernel
def t209844 : CertTree := (.conflictDup 6 8 8 10)
theorem t209844_ok : checkTreeNode 12 85 16 [1,8,0,10,4,7,6,12,15,3,2] [] [] t209844 = true := by
  decide +kernel
def t209843 : CertTree := (.conflictDup 2 4 5 8)
theorem t209843_ok : checkTreeNode 12 85 16 [1,8,15,10,4,7,6,12,0,3,2] [] [] t209843 = true := by
  decide +kernel
def t209842 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209842_ok : checkTreeNode 12 85 16 [1,8,0,10,4,7,6,12,0,3,2] [15] [] t209842 = true := by
  decide +kernel
def t209841 : CertTree := (.advance 5 7 t210769)
theorem t209841_ok : checkTreeNode 12 85 16 [1,8,0,7,4,10,6,13,12,3,2] [] [] t209841 = true := by
  dsimp only [t209841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210769_ok]
  decide +kernel
def t206658 : CertTree := (.conflictDup 4 7 8 10)
theorem t206658_ok : checkTreeNode 12 85 15 [1,8,12,0,4,7,6,10,14,3,2] [] [] t206658 = true := by
  decide +kernel
def t206657 : CertTree := (.branch false t209845 [(8,t209846)])
theorem t206657_ok : checkTreeNode 12 85 15 [1,8,12,14,4,7,6,10,0,3,2] [] [] t206657 = true := by
  dsimp only [t206657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209845_ok,t209846_ok]
  decide +kernel
def t206656 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206656_ok : checkTreeNode 12 85 15 [1,8,12,0,4,7,6,10,0,3,2] [14] [] t206656 = true := by
  decide +kernel
def t206655 : CertTree := (.branch false t209842 [(2,t209843),(8,t209844)])
theorem t206655_ok : checkTreeNode 12 85 15 [1,8,0,10,4,7,6,12,0,3,2] [] [] t206655 = true := by
  dsimp only [t206655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209842_ok,t209843_ok,t209844_ok]
  decide +kernel
def t206654 : CertTree := (.conflictDup 3 6 7 10)
theorem t206654_ok : checkTreeNode 12 85 15 [1,8,0,7,4,14,6,12,10,3,2] [] [] t206654 = true := by
  decide +kernel
def t206653 : CertTree := (.conflictDup 2 5 7 10)
theorem t206653_ok : checkTreeNode 12 85 15 [1,8,14,7,4,0,6,12,10,3,2] [] [] t206653 = true := by
  decide +kernel
def t206652 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206652_ok : checkTreeNode 12 85 15 [1,8,0,7,4,0,6,12,10,3,2] [14] [] t206652 = true := by
  decide +kernel
def t206651 : CertTree := (.conflictDup 3 7 7 11)
theorem t206651_ok : checkTreeNode 12 85 15 [1,8,0,7,4,12,6,14,10,3,2] [] [] t206651 = true := by
  decide +kernel
def t206650 : CertTree := (.conflictDup 1 3 4 7)
theorem t206650_ok : checkTreeNode 12 85 15 [1,8,14,7,4,12,6,0,10,3,2] [] [] t206650 = true := by
  decide +kernel
def t206649 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206649_ok : checkTreeNode 12 85 15 [1,8,0,7,4,12,6,0,10,3,2] [14] [] t206649 = true := by
  decide +kernel
def t206648 : CertTree := (.conflictDup 1 4 7 10)
theorem t206648_ok : checkTreeNode 12 85 15 [1,8,12,7,4,0,6,14,10,3,2] [] [] t206648 = true := by
  decide +kernel
def t206647 : CertTree := (.conflictDup 1 3 5 7)
theorem t206647_ok : checkTreeNode 12 85 15 [1,8,12,7,4,14,6,0,10,3,2] [] [] t206647 = true := by
  decide +kernel
def t206646 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206646_ok : checkTreeNode 12 85 15 [1,8,12,7,4,0,6,0,10,3,2] [14] [] t206646 = true := by
  decide +kernel
def t206645 : CertTree := (.advance 8 10 t209841)
theorem t206645_ok : checkTreeNode 12 85 15 [1,8,0,7,4,10,6,13,12,3,2] [] [] t206645 = true := by
  dsimp only [t206645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209841_ok]
  decide +kernel
def t206644 : CertTree := (.conflictDup 5 7 7 9)
theorem t206644_ok : checkTreeNode 12 85 15 [1,9,7,0,4,14,6,12,8,3,2] [] [] t206644 = true := by
  decide +kernel
def t206643 : CertTree := (.conflictDup 2 5 7 11)
theorem t206643_ok : checkTreeNode 12 85 15 [1,9,7,14,4,0,6,12,8,3,2] [] [] t206643 = true := by
  decide +kernel
def t206642 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206642_ok : checkTreeNode 12 85 15 [1,9,7,0,4,0,6,12,8,3,2] [14] [] t206642 = true := by
  decide +kernel
def t197552 : CertTree := (.branch false t206656 [(3,t206657),(8,t206658)])
theorem t197552_ok : checkTreeNode 12 85 14 [1,8,12,0,4,7,6,10,0,3,2] [] [] t197552 = true := by
  dsimp only [t197552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206656_ok,t206657_ok,t206658_ok]
  decide +kernel
def t197551 : CertTree := (.advance 3 5 t206655)
theorem t197551_ok : checkTreeNode 12 85 14 [1,8,0,10,4,7,6,12,0,3,2] [] [] t197551 = true := by
  dsimp only [t197551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206655_ok]
  decide +kernel
def t197550 : CertTree := (.conflictDup 4 6 8 11)
theorem t197550_ok : checkTreeNode 12 85 14 [1,9,0,7,4,13,6,8,12,3,2] [] [] t197550 = true := by
  decide +kernel
def t197549 : CertTree := (.conflictDup 0 3 7 10)
theorem t197549_ok : checkTreeNode 12 85 14 [1,9,13,7,4,0,6,8,12,3,2] [] [] t197549 = true := by
  decide +kernel
def t197548 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197548_ok : checkTreeNode 12 85 14 [1,9,0,7,4,0,6,8,12,3,2] [13] [] t197548 = true := by
  decide +kernel
def t197547 : CertTree := (.conflictDup 5 7 8 11)
theorem t197547_ok : checkTreeNode 12 85 14 [1,9,0,7,4,12,6,8,13,3,2] [] [] t197547 = true := by
  decide +kernel
def t197546 : CertTree := (.conflictDup 0 4 4 8)
theorem t197546_ok : checkTreeNode 12 85 14 [1,9,13,7,4,12,6,8,0,3,2] [] [] t197546 = true := by
  decide +kernel
def t197545 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197545_ok : checkTreeNode 12 85 14 [1,9,0,7,4,12,6,8,0,3,2] [13] [] t197545 = true := by
  decide +kernel
def t197544 : CertTree := (.conflictDup 1 3 7 9)
theorem t197544_ok : checkTreeNode 12 85 14 [1,9,12,7,4,0,6,8,13,3,2] [] [] t197544 = true := by
  decide +kernel
def t197543 : CertTree := (.conflictDup 2 4 5 7)
theorem t197543_ok : checkTreeNode 12 85 14 [1,9,12,7,4,13,6,8,0,3,2] [] [] t197543 = true := by
  decide +kernel
def t197542 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197542_ok : checkTreeNode 12 85 14 [1,9,12,7,4,0,6,8,0,3,2] [13] [] t197542 = true := by
  decide +kernel
def t197541 : CertTree := (.conflictDup 4 7 8 11)
theorem t197541_ok : checkTreeNode 12 85 14 [1,9,0,7,4,8,6,0,13,3,2] [] [] t197541 = true := by
  decide +kernel
def t197540 : CertTree := (.conflictDup 3 6 6 8)
theorem t197540_ok : checkTreeNode 12 85 14 [1,9,0,7,4,8,6,13,0,3,2] [] [] t197540 = true := by
  decide +kernel
def t197539 : CertTree := (.dual 10000 [(3333,p 0xba2420e),(3334,p 0x4210)] [])
theorem t197539_ok : checkTreeNode 12 85 14 [1,9,13,7,4,8,6,0,0,3,2] [] [] t197539 = true := by
  decide +kernel
def t197538 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t197538_ok : checkTreeNode 12 85 14 [1,9,0,7,4,8,6,0,0,3,2] [13] [] t197538 = true := by
  decide +kernel
def t197537 : CertTree := (.branch false t206652 [(2,t206653),(5,t206654)])
theorem t197537_ok : checkTreeNode 12 85 14 [1,8,0,7,4,0,6,12,10,3,2] [] [] t197537 = true := by
  dsimp only [t197537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206652_ok,t206653_ok,t206654_ok]
  decide +kernel
def t197536 : CertTree := (.branch false t206649 [(2,t206650),(7,t206651)])
theorem t197536_ok : checkTreeNode 12 85 14 [1,8,0,7,4,12,6,0,10,3,2] [] [] t197536 = true := by
  dsimp only [t197536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206649_ok,t206650_ok,t206651_ok]
  decide +kernel
def t197535 : CertTree := (.branch false t206646 [(5,t206647),(7,t206648)])
theorem t197535_ok : checkTreeNode 12 85 14 [1,8,12,7,4,0,6,0,10,3,2] [] [] t197535 = true := by
  dsimp only [t197535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206646_ok,t206647_ok,t206648_ok]
  decide +kernel
def t197534 : CertTree := (.conflictDup 4 6 8 11)
theorem t197534_ok : checkTreeNode 12 85 14 [1,8,0,7,4,13,6,10,12,3,2] [] [] t197534 = true := by
  decide +kernel
def t197533 : CertTree := (.conflictDup 0 3 7 9)
theorem t197533_ok : checkTreeNode 12 85 14 [1,8,13,7,4,0,6,10,12,3,2] [] [] t197533 = true := by
  decide +kernel
def t197532 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197532_ok : checkTreeNode 12 85 14 [1,8,0,7,4,0,6,10,12,3,2] [13] [] t197532 = true := by
  decide +kernel
def t197531 : CertTree := (.conflictDup 6 8 8 10)
theorem t197531_ok : checkTreeNode 12 85 14 [1,8,12,7,4,0,6,10,13,3,2] [] [] t197531 = true := by
  decide +kernel
def t197530 : CertTree := (.conflictDup 2 4 5 7)
theorem t197530_ok : checkTreeNode 12 85 14 [1,8,12,7,4,13,6,10,0,3,2] [] [] t197530 = true := by
  decide +kernel
def t197529 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197529_ok : checkTreeNode 12 85 14 [1,8,12,7,4,0,6,10,0,3,2] [13] [] t197529 = true := by
  decide +kernel
def t197528 : CertTree := (.advance 4 6 t206645)
theorem t197528_ok : checkTreeNode 12 85 14 [1,8,0,7,4,10,6,13,12,3,2] [] [] t197528 = true := by
  dsimp only [t197528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206645_ok]
  decide +kernel
def t197527 : CertTree := (.conflictDup 2 4 4 7)
theorem t197527_ok : checkTreeNode 12 85 14 [1,8,13,7,4,10,6,0,12,3,2] [] [] t197527 = true := by
  decide +kernel
def t197526 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t197526_ok : checkTreeNode 12 85 14 [1,8,0,7,4,10,6,0,12,3,2] [13] [] t197526 = true := by
  decide +kernel
def t197525 : CertTree := (.conflictDup 6 8 8 11)
theorem t197525_ok : checkTreeNode 12 85 14 [1,8,0,7,4,10,6,12,13,3,2] [] [] t197525 = true := by
  decide +kernel
def t197524 : CertTree := (.conflictDup 1 4 5 8)
theorem t197524_ok : checkTreeNode 12 85 14 [1,8,13,7,4,10,6,12,0,3,2] [] [] t197524 = true := by
  decide +kernel
def t197523 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197523_ok : checkTreeNode 12 85 14 [1,8,0,7,4,10,6,12,0,3,2] [13] [] t197523 = true := by
  decide +kernel
def t197522 : CertTree := (.branch false t206642 [(3,t206643),(5,t206644)])
theorem t197522_ok : checkTreeNode 12 85 14 [1,9,7,0,4,0,6,12,8,3,2] [] [] t197522 = true := by
  dsimp only [t197522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206642_ok,t206643_ok,t206644_ok]
  decide +kernel
def t197521 : CertTree := (.conflictDup 5 7 7 9)
theorem t197521_ok : checkTreeNode 12 85 14 [1,7,0,11,4,13,6,10,9,3,2] [] [] t197521 = true := by
  decide +kernel
def t197520 : CertTree := (.conflictDup 2 4 7 11)
theorem t197520_ok : checkTreeNode 12 85 14 [1,7,13,11,4,0,6,10,9,3,2] [] [] t197520 = true := by
  decide +kernel
def t197519 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197519_ok : checkTreeNode 12 85 14 [1,7,0,11,4,0,6,10,9,3,2] [13] [] t197519 = true := by
  decide +kernel
def t197518 : CertTree := (.conflictDup 2 5 7 10)
theorem t197518_ok : checkTreeNode 12 85 14 [1,7,10,11,4,0,6,13,9,3,2] [] [] t197518 = true := by
  decide +kernel
def t197517 : CertTree := (.conflictDup 1 3 4 6)
theorem t197517_ok : checkTreeNode 12 85 14 [1,7,10,11,4,13,6,0,9,3,2] [] [] t197517 = true := by
  decide +kernel
def t197516 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t197516_ok : checkTreeNode 12 85 14 [1,7,10,11,4,0,6,0,9,3,2] [13] [] t197516 = true := by
  decide +kernel
def t177902 : CertTree := (.conflictDup 4 7 8 11)
theorem t177902_ok : checkTreeNode 12 85 13 [1,9,0,0,4,7,6,8,12,3,2] [] [] t177902 = true := by
  decide +kernel
def t177901 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t177901_ok : checkTreeNode 12 85 13 [1,9,0,12,4,7,6,8,0,3,2] [] [] t177901 = true := by
  decide +kernel
def t177900 : CertTree := (.conflictDup 1 3 5 8)
theorem t177900_ok : checkTreeNode 12 85 13 [1,9,12,0,4,7,6,8,0,3,2] [] [] t177900 = true := by
  decide +kernel
def t177899 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t177899_ok : checkTreeNode 12 85 13 [1,9,0,0,4,7,6,8,0,3,2] [12] [] t177899 = true := by
  decide +kernel
def t177898 : CertTree := (.conflictDup 4 7 8 11)
theorem t177898_ok : checkTreeNode 12 85 13 [1,8,0,0,4,7,6,10,12,3,2] [] [] t177898 = true := by
  decide +kernel
def t177897 : CertTree := (.conflictDup 3 5 6 8)
theorem t177897_ok : checkTreeNode 12 85 13 [1,8,0,12,4,7,6,10,0,3,2] [] [] t177897 = true := by
  decide +kernel
def t177896 : CertTree := (.advance 5 7 t197552)
theorem t177896_ok : checkTreeNode 12 85 13 [1,8,12,0,4,7,6,10,0,3,2] [] [] t177896 = true := by
  dsimp only [t177896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197552_ok]
  decide +kernel
def t177895 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t177895_ok : checkTreeNode 12 85 13 [1,8,0,0,4,7,6,10,0,3,2] [12] [] t177895 = true := by
  decide +kernel
def t177894 : CertTree := (.conflictDup 4 7 8 11)
theorem t177894_ok : checkTreeNode 12 85 13 [1,8,0,10,4,7,6,0,12,3,2] [] [] t177894 = true := by
  decide +kernel
def t177893 : CertTree := (.advance 5 7 t197551)
theorem t177893_ok : checkTreeNode 12 85 13 [1,8,0,10,4,7,6,12,0,3,2] [] [] t177893 = true := by
  dsimp only [t177893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197551_ok]
  decide +kernel
def t177892 : CertTree := (.conflictDup 0 3 3 6)
theorem t177892_ok : checkTreeNode 12 85 13 [1,8,12,10,4,7,6,0,0,3,2] [] [] t177892 = true := by
  decide +kernel
def t177891 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177891_ok : checkTreeNode 12 85 13 [1,8,0,10,4,7,6,0,0,3,2] [12] [] t177891 = true := by
  decide +kernel
def t177890 : CertTree := (.conflictDup 4 7 8 11)
theorem t177890_ok : checkTreeNode 12 85 13 [1,8,10,0,4,7,6,0,12,3,2] [] [] t177890 = true := by
  decide +kernel
def t177889 : CertTree := (.conflictDup 1 3 6 8)
theorem t177889_ok : checkTreeNode 12 85 13 [1,8,10,0,4,7,6,12,0,3,2] [] [] t177889 = true := by
  decide +kernel
def t177888 : CertTree := (.dual 10000 [(3333,p 0xba2420e),(3334,p 0x4210)] [])
theorem t177888_ok : checkTreeNode 12 85 13 [1,8,10,12,4,7,6,0,0,3,2] [] [] t177888 = true := by
  decide +kernel
def t177887 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t177887_ok : checkTreeNode 12 85 13 [1,8,10,0,4,7,6,0,0,3,2] [12] [] t177887 = true := by
  decide +kernel
def t177886 : CertTree := (.branch false t197548 [(2,t197549),(5,t197550)])
theorem t177886_ok : checkTreeNode 12 85 13 [1,9,0,7,4,0,6,8,12,3,2] [] [] t177886 = true := by
  dsimp only [t177886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197548_ok,t197549_ok,t197550_ok]
  decide +kernel
def t177885 : CertTree := (.branch false t197545 [(2,t197546),(8,t197547)])
theorem t177885_ok : checkTreeNode 12 85 13 [1,9,0,7,4,12,6,8,0,3,2] [] [] t177885 = true := by
  dsimp only [t177885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197545_ok,t197546_ok,t197547_ok]
  decide +kernel
def t177884 : CertTree := (.branch false t197542 [(5,t197543),(8,t197544)])
theorem t177884_ok : checkTreeNode 12 85 13 [1,9,12,7,4,0,6,8,0,3,2] [] [] t177884 = true := by
  dsimp only [t177884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197542_ok,t197543_ok,t197544_ok]
  decide +kernel
def t177883 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177883_ok : checkTreeNode 12 85 13 [1,9,0,7,4,0,6,8,0,3,2] [12] [] t177883 = true := by
  decide +kernel
def t177882 : CertTree := (.branch false t197538 [(2,t197539),(7,t197540),(8,t197541)])
theorem t177882_ok : checkTreeNode 12 85 13 [1,9,0,7,4,8,6,0,0,3,2] [] [] t177882 = true := by
  dsimp only [t177882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197538_ok,t197539_ok,t197540_ok,t197541_ok]
  decide +kernel
def t177881 : CertTree := (.conflictDup 1 3 8 11)
theorem t177881_ok : checkTreeNode 12 85 13 [1,9,8,7,4,0,6,0,12,3,2] [] [] t177881 = true := by
  decide +kernel
def t177880 : CertTree := (.conflictDup 0 3 6 8)
theorem t177880_ok : checkTreeNode 12 85 13 [1,9,8,7,4,0,6,12,0,3,2] [] [] t177880 = true := by
  decide +kernel
def t177879 : CertTree := (.conflictDup 0 3 5 7)
theorem t177879_ok : checkTreeNode 12 85 13 [1,9,8,7,4,12,6,0,0,3,2] [] [] t177879 = true := by
  decide +kernel
def t177878 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t177878_ok : checkTreeNode 12 85 13 [1,9,8,7,4,0,6,0,0,3,2] [12] [] t177878 = true := by
  decide +kernel
def t177877 : CertTree := (.advance 8 10 t197537)
theorem t177877_ok : checkTreeNode 12 85 13 [1,8,0,7,4,0,6,12,10,3,2] [] [] t177877 = true := by
  dsimp only [t177877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197537_ok]
  decide +kernel
def t177876 : CertTree := (.advance 8 10 t197536)
theorem t177876_ok : checkTreeNode 12 85 13 [1,8,0,7,4,12,6,0,10,3,2] [] [] t177876 = true := by
  dsimp only [t177876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197536_ok]
  decide +kernel
def t177875 : CertTree := (.advance 8 10 t197535)
theorem t177875_ok : checkTreeNode 12 85 13 [1,8,12,7,4,0,6,0,10,3,2] [] [] t177875 = true := by
  dsimp only [t177875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197535_ok]
  decide +kernel
def t177874 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t177874_ok : checkTreeNode 12 85 13 [1,8,0,7,4,0,6,0,10,3,2] [12] [] t177874 = true := by
  decide +kernel
def t177873 : CertTree := (.branch false t197532 [(2,t197533),(5,t197534)])
theorem t177873_ok : checkTreeNode 12 85 13 [1,8,0,7,4,0,6,10,12,3,2] [] [] t177873 = true := by
  dsimp only [t177873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197532_ok,t197533_ok,t197534_ok]
  decide +kernel
def t177872 : CertTree := (.conflictDup 4 6 6 8)
theorem t177872_ok : checkTreeNode 12 85 13 [1,8,0,7,4,12,6,10,0,3,2] [] [] t177872 = true := by
  decide +kernel
def t177871 : CertTree := (.branch false t197529 [(5,t197530),(8,t197531)])
theorem t177871_ok : checkTreeNode 12 85 13 [1,8,12,7,4,0,6,10,0,3,2] [] [] t177871 = true := by
  dsimp only [t177871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197529_ok,t197530_ok,t197531_ok]
  decide +kernel
def t177870 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t177870_ok : checkTreeNode 12 85 13 [1,8,0,7,4,0,6,10,0,3,2] [12] [] t177870 = true := by
  decide +kernel
def t177869 : CertTree := (.branch false t197526 [(2,t197527),(7,t197528)])
theorem t177869_ok : checkTreeNode 12 85 13 [1,8,0,7,4,10,6,0,12,3,2] [] [] t177869 = true := by
  dsimp only [t177869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197526_ok,t197527_ok,t197528_ok]
  decide +kernel
def t177868 : CertTree := (.branch false t197523 [(2,t197524),(8,t197525)])
theorem t177868_ok : checkTreeNode 12 85 13 [1,8,0,7,4,10,6,12,0,3,2] [] [] t177868 = true := by
  dsimp only [t177868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197523_ok,t197524_ok,t197525_ok]
  decide +kernel
def t177867 : CertTree := (.conflictDup 1 3 4 7)
theorem t177867_ok : checkTreeNode 12 85 13 [1,8,12,7,4,10,6,0,0,3,2] [] [] t177867 = true := by
  decide +kernel
def t177866 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t177866_ok : checkTreeNode 12 85 13 [1,8,0,7,4,10,6,0,0,3,2] [12] [] t177866 = true := by
  decide +kernel
def t177865 : CertTree := (.conflictDup 2 4 8 11)
theorem t177865_ok : checkTreeNode 12 85 13 [1,8,10,7,4,0,6,0,12,3,2] [] [] t177865 = true := by
  decide +kernel
def t177864 : CertTree := (.conflictDup 1 3 6 8)
theorem t177864_ok : checkTreeNode 12 85 13 [1,8,10,7,4,0,6,12,0,3,2] [] [] t177864 = true := by
  decide +kernel
def t177863 : CertTree := (.conflictDup 1 3 5 7)
theorem t177863_ok : checkTreeNode 12 85 13 [1,8,10,7,4,12,6,0,0,3,2] [] [] t177863 = true := by
  decide +kernel
def t177862 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t177862_ok : checkTreeNode 12 85 13 [1,8,10,7,4,0,6,0,0,3,2] [12] [] t177862 = true := by
  decide +kernel
def t177861 : CertTree := (.advance 8 11 t197522)
theorem t177861_ok : checkTreeNode 12 85 13 [1,9,7,0,4,0,6,12,8,3,2] [] [] t177861 = true := by
  dsimp only [t177861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197522_ok]
  decide +kernel
def t177860 : CertTree := (.conflictDup 1 3 4 6)
theorem t177860_ok : checkTreeNode 12 85 13 [1,9,7,0,4,12,6,0,8,3,2] [] [] t177860 = true := by
  decide +kernel
def t177859 : CertTree := (.conflictDup 1 3 3 5)
theorem t177859_ok : checkTreeNode 12 85 13 [1,9,7,12,4,0,6,0,8,3,2] [] [] t177859 = true := by
  decide +kernel
def t177858 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t177858_ok : checkTreeNode 12 85 13 [1,9,7,0,4,0,6,0,8,3,2] [12] [] t177858 = true := by
  decide +kernel
def t177857 : CertTree := (.conflictDup 1 3 8 11)
theorem t177857_ok : checkTreeNode 12 85 13 [1,10,7,0,4,9,6,8,12,3,2] [] [] t177857 = true := by
  decide +kernel
def t177856 : CertTree := (.conflictDup 2 5 5 8)
theorem t177856_ok : checkTreeNode 12 85 13 [1,10,7,12,4,9,6,8,0,3,2] [] [] t177856 = true := by
  decide +kernel
def t177855 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177855_ok : checkTreeNode 12 85 13 [1,10,7,0,4,9,6,8,0,3,2] [12] [] t177855 = true := by
  decide +kernel
def t177854 : CertTree := (.conflictDup 0 3 8 11)
theorem t177854_ok : checkTreeNode 12 85 13 [1,9,7,11,4,0,6,8,12,3,2] [] [] t177854 = true := by
  decide +kernel
def t177853 : CertTree := (.conflictDup 2 4 5 7)
theorem t177853_ok : checkTreeNode 12 85 13 [1,9,7,11,4,12,6,8,0,3,2] [] [] t177853 = true := by
  decide +kernel
def t177852 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177852_ok : checkTreeNode 12 85 13 [1,9,7,11,4,0,6,8,0,3,2] [12] [] t177852 = true := by
  decide +kernel
def t177851 : CertTree := (.branch false t197519 [(2,t197520),(5,t197521)])
theorem t177851_ok : checkTreeNode 12 85 13 [1,7,0,11,4,0,6,10,9,3,2] [] [] t177851 = true := by
  dsimp only [t177851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197519_ok,t197520_ok,t197521_ok]
  decide +kernel
def t177850 : CertTree := (.branch false t197516 [(5,t197517),(7,t197518)])
theorem t177850_ok : checkTreeNode 12 85 13 [1,7,10,11,4,0,6,0,9,3,2] [] [] t177850 = true := by
  dsimp only [t177850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197516_ok,t197517_ok,t197518_ok]
  decide +kernel
def t177849 : CertTree := (.conflictDup 6 8 8 10)
theorem t177849_ok : checkTreeNode 12 85 13 [1,7,11,0,4,10,6,9,12,3,2] [] [] t177849 = true := by
  decide +kernel
def t177848 : CertTree := (.conflictDup 3 5 5 7)
theorem t177848_ok : checkTreeNode 12 85 13 [1,7,11,12,4,10,6,9,0,3,2] [] [] t177848 = true := by
  decide +kernel
def t177847 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177847_ok : checkTreeNode 12 85 13 [1,7,11,0,4,10,6,9,0,3,2] [12] [] t177847 = true := by
  decide +kernel
def t177846 : CertTree := (.conflictDup 6 8 8 10)
theorem t177846_ok : checkTreeNode 12 85 13 [1,7,11,10,4,0,6,9,12,3,2] [] [] t177846 = true := by
  decide +kernel
def t177845 : CertTree := (.conflictDup 1 3 5 7)
theorem t177845_ok : checkTreeNode 12 85 13 [1,7,11,10,4,12,6,9,0,3,2] [] [] t177845 = true := by
  decide +kernel
def t177844 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177844_ok : checkTreeNode 12 85 13 [1,7,11,10,4,0,6,9,0,3,2] [12] [] t177844 = true := by
  decide +kernel
def t177843 : CertTree := (.conflictDup 4 6 8 11)
theorem t177843_ok : checkTreeNode 12 85 13 [1,7,10,0,4,12,6,9,11,3,2] [] [] t177843 = true := by
  decide +kernel
def t177842 : CertTree := (.conflictDup 3 5 8 11)
theorem t177842_ok : checkTreeNode 12 85 13 [1,7,10,12,4,0,6,9,11,3,2] [] [] t177842 = true := by
  decide +kernel
def t177841 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t177841_ok : checkTreeNode 12 85 13 [1,7,10,0,4,0,6,9,11,3,2] [12] [] t177841 = true := by
  decide +kernel
def t177840 : CertTree := (.conflictDup 6 8 8 11)
theorem t177840_ok : checkTreeNode 12 85 13 [1,7,0,10,4,9,6,11,12,3,2] [] [] t177840 = true := by
  decide +kernel
def t177839 : CertTree := (.conflictDup 2 5 5 8)
theorem t177839_ok : checkTreeNode 12 85 13 [1,7,12,10,4,9,6,11,0,3,2] [] [] t177839 = true := by
  decide +kernel
def t177838 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177838_ok : checkTreeNode 12 85 13 [1,7,0,10,4,9,6,11,0,3,2] [12] [] t177838 = true := by
  decide +kernel
def t177837 : CertTree := (.conflictDup 5 7 8 11)
theorem t177837_ok : checkTreeNode 12 85 13 [1,7,0,9,4,11,6,10,12,3,2] [] [] t177837 = true := by
  decide +kernel
def t177836 : CertTree := (.conflictDup 2 4 4 7)
theorem t177836_ok : checkTreeNode 12 85 13 [1,7,12,9,4,11,6,10,0,3,2] [] [] t177836 = true := by
  decide +kernel
def t177835 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177835_ok : checkTreeNode 12 85 13 [1,7,0,9,4,11,6,10,0,3,2] [12] [] t177835 = true := by
  decide +kernel
def t177834 : CertTree := (.conflictDup 1 4 7 11)
theorem t177834_ok : checkTreeNode 12 85 13 [1,7,11,9,4,0,6,10,12,3,2] [] [] t177834 = true := by
  decide +kernel
def t177833 : CertTree := (.conflictDup 4 6 6 8)
theorem t177833_ok : checkTreeNode 12 85 13 [1,7,11,9,4,12,6,10,0,3,2] [] [] t177833 = true := by
  decide +kernel
def t177832 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t177832_ok : checkTreeNode 12 85 13 [1,7,11,9,4,0,6,10,0,3,2] [12] [] t177832 = true := by
  decide +kernel
def t177831 : CertTree := (.conflictDup 6 8 8 11)
theorem t177831_ok : checkTreeNode 12 85 13 [1,7,0,9,4,10,6,11,12,3,2] [] [] t177831 = true := by
  decide +kernel
def t177830 : CertTree := (.conflictDup 0 3 4 7)
theorem t177830_ok : checkTreeNode 12 85 13 [1,7,12,9,4,10,6,11,0,3,2] [] [] t177830 = true := by
  decide +kernel
def t177829 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177829_ok : checkTreeNode 12 85 13 [1,7,0,9,4,10,6,11,0,3,2] [12] [] t177829 = true := by
  decide +kernel
def t177828 : CertTree := (.conflictDup 1 4 7 10)
theorem t177828_ok : checkTreeNode 12 85 13 [1,7,10,9,4,0,6,12,11,3,2] [] [] t177828 = true := by
  decide +kernel
def t177827 : CertTree := (.conflictDup 4 6 8 11)
theorem t177827_ok : checkTreeNode 12 85 13 [1,7,10,9,4,12,6,0,11,3,2] [] [] t177827 = true := by
  decide +kernel
def t177826 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t177826_ok : checkTreeNode 12 85 13 [1,7,10,9,4,0,6,0,11,3,2] [12] [] t177826 = true := by
  decide +kernel
def t145024 : CertTree := (.branch false t177899 [(2,t177900),(3,t177901),(8,t177902)])
theorem t145024_ok : checkTreeNode 12 85 12 [1,9,0,0,4,7,6,8,0,3,2] [] [] t145024 = true := by
  dsimp only [t145024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177899_ok,t177900_ok,t177901_ok,t177902_ok]
  decide +kernel
def t145023 : CertTree := (.branch false t177895 [(2,t177896),(3,t177897),(8,t177898)])
theorem t145023_ok : checkTreeNode 12 85 12 [1,8,0,0,4,7,6,10,0,3,2] [] [] t145023 = true := by
  dsimp only [t145023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177895_ok,t177896_ok,t177897_ok,t177898_ok]
  decide +kernel
def t145022 : CertTree := (.branch false t177891 [(2,t177892),(7,t177893),(8,t177894)])
theorem t145022_ok : checkTreeNode 12 85 12 [1,8,0,10,4,7,6,0,0,3,2] [] [] t145022 = true := by
  dsimp only [t145022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177891_ok,t177892_ok,t177893_ok,t177894_ok]
  decide +kernel
def t145021 : CertTree := (.branch false t177887 [(3,t177888),(7,t177889),(8,t177890)])
theorem t145021_ok : checkTreeNode 12 85 12 [1,8,10,0,4,7,6,0,0,3,2] [] [] t145021 = true := by
  dsimp only [t145021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177887_ok,t177888_ok,t177889_ok,t177890_ok]
  decide +kernel
def t145020 : CertTree := (.branch false t177883 [(2,t177884),(5,t177885),(8,t177886)])
theorem t145020_ok : checkTreeNode 12 85 12 [1,9,0,7,4,0,6,8,0,3,2] [] [] t145020 = true := by
  dsimp only [t145020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177883_ok,t177884_ok,t177885_ok,t177886_ok]
  decide +kernel
def t145019 : CertTree := (.advance 4 6 t177882)
theorem t145019_ok : checkTreeNode 12 85 12 [1,9,0,7,4,8,6,0,0,3,2] [] [] t145019 = true := by
  dsimp only [t145019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177882_ok]
  decide +kernel
def t145018 : CertTree := (.branch false t177878 [(5,t177879),(7,t177880),(8,t177881)])
theorem t145018_ok : checkTreeNode 12 85 12 [1,9,8,7,4,0,6,0,0,3,2] [] [] t145018 = true := by
  dsimp only [t145018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177878_ok,t177879_ok,t177880_ok,t177881_ok]
  decide +kernel
def t145017 : CertTree := (.branch false t177874 [(2,t177875),(5,t177876),(7,t177877)])
theorem t145017_ok : checkTreeNode 12 85 12 [1,8,0,7,4,0,6,0,10,3,2] [] [] t145017 = true := by
  dsimp only [t145017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177874_ok,t177875_ok,t177876_ok,t177877_ok]
  decide +kernel
def t145016 : CertTree := (.branch false t177870 [(2,t177871),(5,t177872),(8,t177873)])
theorem t145016_ok : checkTreeNode 12 85 12 [1,8,0,7,4,0,6,10,0,3,2] [] [] t145016 = true := by
  dsimp only [t145016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177870_ok,t177871_ok,t177872_ok,t177873_ok]
  decide +kernel
def t145015 : CertTree := (.branch false t177866 [(2,t177867),(7,t177868),(8,t177869)])
theorem t145015_ok : checkTreeNode 12 85 12 [1,8,0,7,4,10,6,0,0,3,2] [] [] t145015 = true := by
  dsimp only [t145015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177866_ok,t177867_ok,t177868_ok,t177869_ok]
  decide +kernel
def t145014 : CertTree := (.branch false t177862 [(5,t177863),(7,t177864),(8,t177865)])
theorem t145014_ok : checkTreeNode 12 85 12 [1,8,10,7,4,0,6,0,0,3,2] [] [] t145014 = true := by
  dsimp only [t145014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177862_ok,t177863_ok,t177864_ok,t177865_ok]
  decide +kernel
def t145013 : CertTree := (.branch false t177858 [(3,t177859),(5,t177860),(7,t177861)])
theorem t145013_ok : checkTreeNode 12 85 12 [1,9,7,0,4,0,6,0,8,3,2] [] [] t145013 = true := by
  dsimp only [t145013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177858_ok,t177859_ok,t177860_ok,t177861_ok]
  decide +kernel
def t145012 : CertTree := (.branch false t177855 [(3,t177856),(8,t177857)])
theorem t145012_ok : checkTreeNode 12 85 12 [1,10,7,0,4,9,6,8,0,3,2] [] [] t145012 = true := by
  dsimp only [t145012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177855_ok,t177856_ok,t177857_ok]
  decide +kernel
def t145011 : CertTree := (.conflictDup 1 3 8 11)
theorem t145011_ok : checkTreeNode 12 85 12 [1,9,7,0,4,0,6,8,11,3,2] [] [] t145011 = true := by
  decide +kernel
def t145010 : CertTree := (.conflictDup 0 3 5 7)
theorem t145010_ok : checkTreeNode 12 85 12 [1,9,7,0,4,11,6,8,0,3,2] [] [] t145010 = true := by
  decide +kernel
def t145009 : CertTree := (.branch false t177852 [(5,t177853),(8,t177854)])
theorem t145009_ok : checkTreeNode 12 85 12 [1,9,7,11,4,0,6,8,0,3,2] [] [] t145009 = true := by
  dsimp only [t145009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177852_ok,t177853_ok,t177854_ok]
  decide +kernel
def t145008 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t145008_ok : checkTreeNode 12 85 12 [1,9,7,0,4,0,6,8,0,3,2] [11] [] t145008 = true := by
  decide +kernel
def t145007 : CertTree := (.conflictDup 1 3 8 11)
theorem t145007_ok : checkTreeNode 12 85 12 [1,9,7,0,4,8,6,0,11,3,2] [] [] t145007 = true := by
  decide +kernel
def t145006 : CertTree := (.conflictDup 0 3 6 8)
theorem t145006_ok : checkTreeNode 12 85 12 [1,9,7,0,4,8,6,11,0,3,2] [] [] t145006 = true := by
  decide +kernel
def t145005 : CertTree := (.conflictDup 2 4 4 7)
theorem t145005_ok : checkTreeNode 12 85 12 [1,9,7,11,4,8,6,0,0,3,2] [] [] t145005 = true := by
  decide +kernel
def t145004 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t145004_ok : checkTreeNode 12 85 12 [1,9,7,0,4,8,6,0,0,3,2] [11] [] t145004 = true := by
  decide +kernel
def t145003 : CertTree := (.conflictDup 1 3 8 11)
theorem t145003_ok : checkTreeNode 12 85 12 [1,9,7,8,4,0,6,0,11,3,2] [] [] t145003 = true := by
  decide +kernel
def t145002 : CertTree := (.conflictDup 0 3 6 8)
theorem t145002_ok : checkTreeNode 12 85 12 [1,9,7,8,4,0,6,11,0,3,2] [] [] t145002 = true := by
  decide +kernel
def t145001 : CertTree := (.conflictDup 0 3 5 7)
theorem t145001_ok : checkTreeNode 12 85 12 [1,9,7,8,4,11,6,0,0,3,2] [] [] t145001 = true := by
  decide +kernel
def t145000 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t145000_ok : checkTreeNode 12 85 12 [1,9,7,8,4,0,6,0,0,3,2] [11] [] t145000 = true := by
  decide +kernel
def t144999 : CertTree := (.conflictDup 0 3 8 11)
theorem t144999_ok : checkTreeNode 12 85 12 [1,8,7,10,4,0,6,0,11,3,2] [] [] t144999 = true := by
  decide +kernel
def t144998 : CertTree := (.conflictDup 2 4 6 8)
theorem t144998_ok : checkTreeNode 12 85 12 [1,8,7,10,4,0,6,11,0,3,2] [] [] t144998 = true := by
  decide +kernel
def t144997 : CertTree := (.conflictDup 2 4 5 7)
theorem t144997_ok : checkTreeNode 12 85 12 [1,8,7,10,4,11,6,0,0,3,2] [] [] t144997 = true := by
  decide +kernel
def t144996 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t144996_ok : checkTreeNode 12 85 12 [1,8,7,10,4,0,6,0,0,3,2] [11] [] t144996 = true := by
  decide +kernel
def t144995 : CertTree := (.dual 10001 [(1429,p 0xf24318818c2),(1428,p 0xb1c318818c2)] [])
theorem t144995_ok : checkTreeNode 12 85 12 [1,7,0,0,4,11,6,10,9,3,2] [] [] t144995 = true := by
  decide +kernel
def t144994 : CertTree := (.advance 8 10 t177851)
theorem t144994_ok : checkTreeNode 12 85 12 [1,7,0,11,4,0,6,10,9,3,2] [] [] t144994 = true := by
  dsimp only [t144994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177851_ok]
  decide +kernel
def t144993 : CertTree := (.conflictDup 0 3 7 9)
theorem t144993_ok : checkTreeNode 12 85 12 [1,7,11,0,4,0,6,10,9,3,2] [] [] t144993 = true := by
  decide +kernel
def t144992 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t144992_ok : checkTreeNode 12 85 12 [1,7,0,0,4,0,6,10,9,3,2] [11] [] t144992 = true := by
  decide +kernel
def t144991 : CertTree := (.conflictDup 1 3 6 8)
theorem t144991_ok : checkTreeNode 12 85 12 [1,7,10,0,4,0,6,11,9,3,2] [] [] t144991 = true := by
  decide +kernel
def t144990 : CertTree := (.conflictDup 1 3 5 7)
theorem t144990_ok : checkTreeNode 12 85 12 [1,7,10,0,4,11,6,0,9,3,2] [] [] t144990 = true := by
  decide +kernel
def t144989 : CertTree := (.advance 8 10 t177850)
theorem t144989_ok : checkTreeNode 12 85 12 [1,7,10,11,4,0,6,0,9,3,2] [] [] t144989 = true := by
  dsimp only [t144989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177850_ok]
  decide +kernel
def t144988 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t144988_ok : checkTreeNode 12 85 12 [1,7,10,0,4,0,6,0,9,3,2] [11] [] t144988 = true := by
  decide +kernel
def t144987 : CertTree := (.conflictDup 5 7 8 11)
theorem t144987_ok : checkTreeNode 12 85 12 [1,7,0,0,4,10,6,9,11,3,2] [] [] t144987 = true := by
  decide +kernel
def t144986 : CertTree := (.conflictDup 3 5 6 8)
theorem t144986_ok : checkTreeNode 12 85 12 [1,7,0,11,4,10,6,9,0,3,2] [] [] t144986 = true := by
  decide +kernel
def t144985 : CertTree := (.branch false t177847 [(3,t177848),(8,t177849)])
theorem t144985_ok : checkTreeNode 12 85 12 [1,7,11,0,4,10,6,9,0,3,2] [] [] t144985 = true := by
  dsimp only [t144985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177847_ok,t177848_ok,t177849_ok]
  decide +kernel
def t144984 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t144984_ok : checkTreeNode 12 85 12 [1,7,0,0,4,10,6,9,0,3,2] [11] [] t144984 = true := by
  decide +kernel
def t144983 : CertTree := (.conflictDup 3 5 8 10)
theorem t144983_ok : checkTreeNode 12 85 12 [1,7,0,10,4,0,6,9,11,3,2] [] [] t144983 = true := by
  decide +kernel
def t144982 : CertTree := (.conflictDup 4 6 6 8)
theorem t144982_ok : checkTreeNode 12 85 12 [1,7,0,10,4,11,6,9,0,3,2] [] [] t144982 = true := by
  decide +kernel
def t144981 : CertTree := (.branch false t177844 [(5,t177845),(8,t177846)])
theorem t144981_ok : checkTreeNode 12 85 12 [1,7,11,10,4,0,6,9,0,3,2] [] [] t144981 = true := by
  dsimp only [t144981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177844_ok,t177845_ok,t177846_ok]
  decide +kernel
def t144980 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144980_ok : checkTreeNode 12 85 12 [1,7,0,10,4,0,6,9,0,3,2] [11] [] t144980 = true := by
  decide +kernel
def t144979 : CertTree := (.branch false t177841 [(3,t177842),(5,t177843)])
theorem t144979_ok : checkTreeNode 12 85 12 [1,7,10,0,4,0,6,9,11,3,2] [] [] t144979 = true := by
  dsimp only [t144979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177841_ok,t177842_ok,t177843_ok]
  decide +kernel
def t144978 : CertTree := (.conflictDup 4 6 6 8)
theorem t144978_ok : checkTreeNode 12 85 12 [1,7,10,0,4,11,6,9,0,3,2] [] [] t144978 = true := by
  decide +kernel
def t144977 : CertTree := (.conflictDup 3 5 6 8)
theorem t144977_ok : checkTreeNode 12 85 12 [1,7,10,11,4,0,6,9,0,3,2] [] [] t144977 = true := by
  decide +kernel
def t144976 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t144976_ok : checkTreeNode 12 85 12 [1,7,10,0,4,0,6,9,0,3,2] [11] [] t144976 = true := by
  decide +kernel
def t144975 : CertTree := (.conflictDup 6 8 8 11)
theorem t144975_ok : checkTreeNode 12 85 12 [1,7,0,0,4,9,6,10,11,3,2] [] [] t144975 = true := by
  decide +kernel
def t144974 : CertTree := (.conflictDup 3 5 5 7)
theorem t144974_ok : checkTreeNode 12 85 12 [1,7,0,11,4,9,6,10,0,3,2] [] [] t144974 = true := by
  decide +kernel
def t144973 : CertTree := (.conflictDup 0 3 4 7)
theorem t144973_ok : checkTreeNode 12 85 12 [1,7,11,0,4,9,6,10,0,3,2] [] [] t144973 = true := by
  decide +kernel
def t144972 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t144972_ok : checkTreeNode 12 85 12 [1,7,0,0,4,9,6,10,0,3,2] [11] [] t144972 = true := by
  decide +kernel
def t144971 : CertTree := (.conflictDup 3 5 8 10)
theorem t144971_ok : checkTreeNode 12 85 12 [1,7,0,10,4,9,6,0,11,3,2] [] [] t144971 = true := by
  decide +kernel
def t144970 : CertTree := (.branch false t177838 [(2,t177839),(8,t177840)])
theorem t144970_ok : checkTreeNode 12 85 12 [1,7,0,10,4,9,6,11,0,3,2] [] [] t144970 = true := by
  dsimp only [t144970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177838_ok,t177839_ok,t177840_ok]
  decide +kernel
def t144969 : CertTree := (.conflictDup 0 3 4 7)
theorem t144969_ok : checkTreeNode 12 85 12 [1,7,11,10,4,9,6,0,0,3,2] [] [] t144969 = true := by
  decide +kernel
def t144968 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144968_ok : checkTreeNode 12 85 12 [1,7,0,10,4,9,6,0,0,3,2] [11] [] t144968 = true := by
  decide +kernel
def t144967 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t144967_ok : checkTreeNode 12 85 12 [1,7,10,0,4,9,6,0,11,3,2] [] [] t144967 = true := by
  decide +kernel
def t144966 : CertTree := (.conflictDup 1 3 6 8)
theorem t144966_ok : checkTreeNode 12 85 12 [1,7,10,0,4,9,6,11,0,3,2] [] [] t144966 = true := by
  decide +kernel
def t144965 : CertTree := (.conflictDup 3 5 5 7)
theorem t144965_ok : checkTreeNode 12 85 12 [1,7,10,11,4,9,6,0,0,3,2] [] [] t144965 = true := by
  decide +kernel
def t144964 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t144964_ok : checkTreeNode 12 85 12 [1,7,10,0,4,9,6,0,0,3,2] [11] [] t144964 = true := by
  decide +kernel
def t144963 : CertTree := (.conflictDup 6 8 8 11)
theorem t144963_ok : checkTreeNode 12 85 12 [1,7,0,9,4,0,6,10,11,3,2] [] [] t144963 = true := by
  decide +kernel
def t144962 : CertTree := (.branch false t177835 [(2,t177836),(8,t177837)])
theorem t144962_ok : checkTreeNode 12 85 12 [1,7,0,9,4,11,6,10,0,3,2] [] [] t144962 = true := by
  dsimp only [t144962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177835_ok,t177836_ok,t177837_ok]
  decide +kernel
def t144961 : CertTree := (.branch false t177832 [(5,t177833),(8,t177834)])
theorem t144961_ok : checkTreeNode 12 85 12 [1,7,11,9,4,0,6,10,0,3,2] [] [] t144961 = true := by
  dsimp only [t144961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177832_ok,t177833_ok,t177834_ok]
  decide +kernel
def t144960 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144960_ok : checkTreeNode 12 85 12 [1,7,0,9,4,0,6,10,0,3,2] [11] [] t144960 = true := by
  decide +kernel
def t144959 : CertTree := (.conflictDup 5 7 8 11)
theorem t144959_ok : checkTreeNode 12 85 12 [1,7,0,9,4,10,6,0,11,3,2] [] [] t144959 = true := by
  decide +kernel
def t144958 : CertTree := (.branch false t177829 [(2,t177830),(8,t177831)])
theorem t144958_ok : checkTreeNode 12 85 12 [1,7,0,9,4,10,6,11,0,3,2] [] [] t144958 = true := by
  dsimp only [t144958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177829_ok,t177830_ok,t177831_ok]
  decide +kernel
def t144957 : CertTree := (.conflictDup 2 4 4 7)
theorem t144957_ok : checkTreeNode 12 85 12 [1,7,11,9,4,10,6,0,0,3,2] [] [] t144957 = true := by
  decide +kernel
def t144956 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t144956_ok : checkTreeNode 12 85 12 [1,7,0,9,4,10,6,0,0,3,2] [11] [] t144956 = true := by
  decide +kernel
def t144955 : CertTree := (.branch false t177826 [(5,t177827),(7,t177828)])
theorem t144955_ok : checkTreeNode 12 85 12 [1,7,10,9,4,0,6,0,11,3,2] [] [] t144955 = true := by
  dsimp only [t144955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177826_ok,t177827_ok,t177828_ok]
  decide +kernel
def t144954 : CertTree := (.conflictDup 1 3 6 8)
theorem t144954_ok : checkTreeNode 12 85 12 [1,7,10,9,4,0,6,11,0,3,2] [] [] t144954 = true := by
  decide +kernel
def t144953 : CertTree := (.conflictDup 1 3 5 7)
theorem t144953_ok : checkTreeNode 12 85 12 [1,7,10,9,4,11,6,0,0,3,2] [] [] t144953 = true := by
  decide +kernel
def t144952 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t144952_ok : checkTreeNode 12 85 12 [1,7,10,9,4,0,6,0,0,3,2] [11] [] t144952 = true := by
  decide +kernel
def t144951 : CertTree := (.conflictDup 0 3 6 8)
theorem t144951_ok : checkTreeNode 12 85 12 [1,7,9,0,4,0,6,11,10,3,2] [] [] t144951 = true := by
  decide +kernel
def t144950 : CertTree := (.conflictDup 4 6 8 11)
theorem t144950_ok : checkTreeNode 12 85 12 [1,7,9,0,4,11,6,0,10,3,2] [] [] t144950 = true := by
  decide +kernel
def t144949 : CertTree := (.conflictDup 3 5 8 11)
theorem t144949_ok : checkTreeNode 12 85 12 [1,7,9,11,4,0,6,0,10,3,2] [] [] t144949 = true := by
  decide +kernel
def t144948 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t144948_ok : checkTreeNode 12 85 12 [1,7,9,0,4,0,6,0,10,3,2] [11] [] t144948 = true := by
  decide +kernel
def t144947 : CertTree := (.conflictDup 1 3 8 11)
theorem t144947_ok : checkTreeNode 12 85 12 [1,7,9,10,4,0,6,0,11,3,2] [] [] t144947 = true := by
  decide +kernel
def t144946 : CertTree := (.conflictDup 0 3 6 8)
theorem t144946_ok : checkTreeNode 12 85 12 [1,7,9,10,4,0,6,11,0,3,2] [] [] t144946 = true := by
  decide +kernel
def t144945 : CertTree := (.conflictDup 0 3 5 7)
theorem t144945_ok : checkTreeNode 12 85 12 [1,7,9,10,4,11,6,0,0,3,2] [] [] t144945 = true := by
  decide +kernel
def t144944 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t144944_ok : checkTreeNode 12 85 12 [1,7,9,10,4,0,6,0,0,3,2] [11] [] t144944 = true := by
  decide +kernel
def t105736 : CertTree := (.conflictDup 5 7 8 10)
theorem t105736_ok : checkTreeNode 12 85 11 [1,0,9,0,4,7,6,8,10,3,2] [] [] t105736 = true := by
  decide +kernel
def t105735 : CertTree := (.conflictDup 3 5 6 8)
theorem t105735_ok : checkTreeNode 12 85 11 [1,0,9,10,4,7,6,8,0,3,2] [] [] t105735 = true := by
  decide +kernel
def t105734 : CertTree := (.conflictDup 0 2 4 6)
theorem t105734_ok : checkTreeNode 12 85 11 [1,10,9,0,4,7,6,8,0,3,2] [] [] t105734 = true := by
  decide +kernel
def t105733 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105733_ok : checkTreeNode 12 85 11 [1,0,9,0,4,7,6,8,0,3,2] [10] [] t105733 = true := by
  decide +kernel
def t105732 : CertTree := (.advance 4 6 t145024)
theorem t105732_ok : checkTreeNode 12 85 11 [1,9,0,0,4,7,6,8,0,3,2] [] [] t105732 = true := by
  dsimp only [t105732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145024_ok]
  decide +kernel
def t105731 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t105731_ok : checkTreeNode 12 85 11 [1,0,8,0,4,7,6,10,9,3,2] [] [] t105731 = true := by
  decide +kernel
def t105730 : CertTree := (.conflictDup 3 5 8 11)
theorem t105730_ok : checkTreeNode 12 85 11 [1,0,8,10,4,7,6,0,9,3,2] [] [] t105730 = true := by
  decide +kernel
def t105729 : CertTree := (.conflictDup 0 2 4 6)
theorem t105729_ok : checkTreeNode 12 85 11 [1,10,8,0,4,7,6,0,9,3,2] [] [] t105729 = true := by
  decide +kernel
def t105728 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t105728_ok : checkTreeNode 12 85 11 [1,0,8,0,4,7,6,0,9,3,2] [10] [] t105728 = true := by
  decide +kernel
def t105727 : CertTree := (.conflictDup 6 8 8 11)
theorem t105727_ok : checkTreeNode 12 85 11 [1,0,8,0,4,7,6,9,10,3,2] [] [] t105727 = true := by
  decide +kernel
def t105726 : CertTree := (.conflictDup 2 5 5 8)
theorem t105726_ok : checkTreeNode 12 85 11 [1,0,8,10,4,7,6,9,0,3,2] [] [] t105726 = true := by
  decide +kernel
def t105725 : CertTree := (.conflictDup 0 2 4 6)
theorem t105725_ok : checkTreeNode 12 85 11 [1,10,8,0,4,7,6,9,0,3,2] [] [] t105725 = true := by
  decide +kernel
def t105724 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105724_ok : checkTreeNode 12 85 11 [1,0,8,0,4,7,6,9,0,3,2] [10] [] t105724 = true := by
  decide +kernel
def t105723 : CertTree := (.conflictDup 5 7 8 10)
theorem t105723_ok : checkTreeNode 12 85 11 [1,8,0,0,4,7,6,0,10,3,2] [] [] t105723 = true := by
  decide +kernel
def t105722 : CertTree := (.advance 4 6 t145023)
theorem t105722_ok : checkTreeNode 12 85 11 [1,8,0,0,4,7,6,10,0,3,2] [] [] t105722 = true := by
  dsimp only [t105722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145023_ok]
  decide +kernel
def t105721 : CertTree := (.advance 4 6 t145022)
theorem t105721_ok : checkTreeNode 12 85 11 [1,8,0,10,4,7,6,0,0,3,2] [] [] t105721 = true := by
  dsimp only [t105721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145022_ok]
  decide +kernel
def t105720 : CertTree := (.advance 4 6 t145021)
theorem t105720_ok : checkTreeNode 12 85 11 [1,8,10,0,4,7,6,0,0,3,2] [] [] t105720 = true := by
  dsimp only [t105720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145021_ok]
  decide +kernel
def t105719 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t105719_ok : checkTreeNode 12 85 11 [1,8,0,0,4,7,6,0,0,3,2] [10] [] t105719 = true := by
  decide +kernel
def t105718 : CertTree := (.advance 3 5 t145020)
theorem t105718_ok : checkTreeNode 12 85 11 [1,9,0,7,4,0,6,8,0,3,2] [] [] t105718 = true := by
  dsimp only [t105718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145020_ok]
  decide +kernel
def t105717 : CertTree := (.advance 3 5 t145019)
theorem t105717_ok : checkTreeNode 12 85 11 [1,9,0,7,4,8,6,0,0,3,2] [] [] t105717 = true := by
  dsimp only [t105717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145019_ok]
  decide +kernel
def t105716 : CertTree := (.advance 3 5 t145018)
theorem t105716_ok : checkTreeNode 12 85 11 [1,9,8,7,4,0,6,0,0,3,2] [] [] t105716 = true := by
  dsimp only [t105716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145018_ok]
  decide +kernel
def t105715 : CertTree := (.advance 3 5 t145017)
theorem t105715_ok : checkTreeNode 12 85 11 [1,8,0,7,4,0,6,0,10,3,2] [] [] t105715 = true := by
  dsimp only [t105715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145017_ok]
  decide +kernel
def t105714 : CertTree := (.advance 3 5 t145016)
theorem t105714_ok : checkTreeNode 12 85 11 [1,8,0,7,4,0,6,10,0,3,2] [] [] t105714 = true := by
  dsimp only [t105714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145016_ok]
  decide +kernel
def t105713 : CertTree := (.advance 3 5 t145015)
theorem t105713_ok : checkTreeNode 12 85 11 [1,8,0,7,4,10,6,0,0,3,2] [] [] t105713 = true := by
  dsimp only [t105713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145015_ok]
  decide +kernel
def t105712 : CertTree := (.advance 3 5 t145014)
theorem t105712_ok : checkTreeNode 12 85 11 [1,8,10,7,4,0,6,0,0,3,2] [] [] t105712 = true := by
  dsimp only [t105712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145014_ok]
  decide +kernel
def t105711 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t105711_ok : checkTreeNode 12 85 11 [1,8,0,7,4,0,6,0,0,3,2] [10] [] t105711 = true := by
  decide +kernel
def t105710 : CertTree := (.advance 8 10 t145013)
theorem t105710_ok : checkTreeNode 12 85 11 [1,9,7,0,4,0,6,0,8,3,2] [] [] t105710 = true := by
  dsimp only [t105710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145013_ok]
  decide +kernel
def t105709 : CertTree := (.conflictDup 5 7 8 11)
theorem t105709_ok : checkTreeNode 12 85 11 [1,0,7,0,4,9,6,8,10,3,2] [] [] t105709 = true := by
  decide +kernel
def t105708 : CertTree := (.conflictDup 3 5 6 8)
theorem t105708_ok : checkTreeNode 12 85 11 [1,0,7,10,4,9,6,8,0,3,2] [] [] t105708 = true := by
  decide +kernel
def t105707 : CertTree := (.advance 0 2 t145012)
theorem t105707_ok : checkTreeNode 12 85 11 [1,10,7,0,4,9,6,8,0,3,2] [] [] t105707 = true := by
  dsimp only [t105707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145012_ok]
  decide +kernel
def t105706 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105706_ok : checkTreeNode 12 85 11 [1,0,7,0,4,9,6,8,0,3,2] [10] [] t105706 = true := by
  decide +kernel
def t105705 : CertTree := (.branch false t145008 [(3,t145009),(5,t145010),(8,t145011)])
theorem t105705_ok : checkTreeNode 12 85 11 [1,9,7,0,4,0,6,8,0,3,2] [] [] t105705 = true := by
  dsimp only [t105705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145008_ok,t145009_ok,t145010_ok,t145011_ok]
  decide +kernel
def t105704 : CertTree := (.conflictDup 6 8 8 11)
theorem t105704_ok : checkTreeNode 12 85 11 [1,0,7,0,4,8,6,9,10,3,2] [] [] t105704 = true := by
  decide +kernel
def t105703 : CertTree := (.conflictDup 3 5 5 7)
theorem t105703_ok : checkTreeNode 12 85 11 [1,0,7,10,4,8,6,9,0,3,2] [] [] t105703 = true := by
  decide +kernel
def t105702 : CertTree := (.conflictDup 0 3 4 7)
theorem t105702_ok : checkTreeNode 12 85 11 [1,10,7,0,4,8,6,9,0,3,2] [] [] t105702 = true := by
  decide +kernel
def t105701 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105701_ok : checkTreeNode 12 85 11 [1,0,7,0,4,8,6,9,0,3,2] [10] [] t105701 = true := by
  decide +kernel
def t105700 : CertTree := (.branch false t145004 [(3,t145005),(7,t145006),(8,t145007)])
theorem t105700_ok : checkTreeNode 12 85 11 [1,9,7,0,4,8,6,0,0,3,2] [] [] t105700 = true := by
  dsimp only [t105700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145004_ok,t145005_ok,t145006_ok,t145007_ok]
  decide +kernel
def t105699 : CertTree := (.branch false t145000 [(5,t145001),(7,t145002),(8,t145003)])
theorem t105699_ok : checkTreeNode 12 85 11 [1,9,7,8,4,0,6,0,0,3,2] [] [] t105699 = true := by
  dsimp only [t105699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145000_ok,t145001_ok,t145002_ok,t145003_ok]
  decide +kernel
def t105698 : CertTree := (.conflictDup 1 3 8 11)
theorem t105698_ok : checkTreeNode 12 85 11 [1,8,7,0,4,0,6,0,10,3,2] [] [] t105698 = true := by
  decide +kernel
def t105697 : CertTree := (.conflictDup 0 3 6 8)
theorem t105697_ok : checkTreeNode 12 85 11 [1,8,7,0,4,0,6,10,0,3,2] [] [] t105697 = true := by
  decide +kernel
def t105696 : CertTree := (.conflictDup 0 3 5 7)
theorem t105696_ok : checkTreeNode 12 85 11 [1,8,7,0,4,10,6,0,0,3,2] [] [] t105696 = true := by
  decide +kernel
def t105695 : CertTree := (.branch false t144996 [(5,t144997),(7,t144998),(8,t144999)])
theorem t105695_ok : checkTreeNode 12 85 11 [1,8,7,10,4,0,6,0,0,3,2] [] [] t105695 = true := by
  dsimp only [t105695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144996_ok,t144997_ok,t144998_ok,t144999_ok]
  decide +kernel
def t105694 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t105694_ok : checkTreeNode 12 85 11 [1,8,7,0,4,0,6,0,0,3,2] [10] [] t105694 = true := by
  decide +kernel
def t105693 : CertTree := (.branch false t144992 [(2,t144993),(3,t144994),(5,t144995)])
theorem t105693_ok : checkTreeNode 12 85 11 [1,7,0,0,4,0,6,10,9,3,2] [] [] t105693 = true := by
  dsimp only [t105693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144992_ok,t144993_ok,t144994_ok,t144995_ok]
  decide +kernel
def t105692 : CertTree := (.conflictDup 4 6 8 11)
theorem t105692_ok : checkTreeNode 12 85 11 [1,7,0,0,4,10,6,0,9,3,2] [] [] t105692 = true := by
  decide +kernel
def t105691 : CertTree := (.conflictDup 3 5 8 11)
theorem t105691_ok : checkTreeNode 12 85 11 [1,7,0,10,4,0,6,0,9,3,2] [] [] t105691 = true := by
  decide +kernel
def t105690 : CertTree := (.branch false t144988 [(3,t144989),(5,t144990),(7,t144991)])
theorem t105690_ok : checkTreeNode 12 85 11 [1,7,10,0,4,0,6,0,9,3,2] [] [] t105690 = true := by
  dsimp only [t105690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144988_ok,t144989_ok,t144990_ok,t144991_ok]
  decide +kernel
def t105689 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t105689_ok : checkTreeNode 12 85 11 [1,7,0,0,4,0,6,0,9,3,2] [10] [] t105689 = true := by
  decide +kernel
def t105688 : CertTree := (.conflictDup 6 8 8 11)
theorem t105688_ok : checkTreeNode 12 85 11 [1,7,0,0,4,0,6,9,10,3,2] [] [] t105688 = true := by
  decide +kernel
def t105687 : CertTree := (.branch false t144984 [(2,t144985),(3,t144986),(8,t144987)])
theorem t105687_ok : checkTreeNode 12 85 11 [1,7,0,0,4,10,6,9,0,3,2] [] [] t105687 = true := by
  dsimp only [t105687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144984_ok,t144985_ok,t144986_ok,t144987_ok]
  decide +kernel
def t105686 : CertTree := (.branch false t144980 [(2,t144981),(5,t144982),(8,t144983)])
theorem t105686_ok : checkTreeNode 12 85 11 [1,7,0,10,4,0,6,9,0,3,2] [] [] t105686 = true := by
  dsimp only [t105686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144980_ok,t144981_ok,t144982_ok,t144983_ok]
  decide +kernel
def t105685 : CertTree := (.branch false t144976 [(3,t144977),(5,t144978),(8,t144979)])
theorem t105685_ok : checkTreeNode 12 85 11 [1,7,10,0,4,0,6,9,0,3,2] [] [] t105685 = true := by
  dsimp only [t105685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144976_ok,t144977_ok,t144978_ok,t144979_ok]
  decide +kernel
def t105684 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t105684_ok : checkTreeNode 12 85 11 [1,7,0,0,4,0,6,9,0,3,2] [10] [] t105684 = true := by
  decide +kernel
def t105683 : CertTree := (.conflictDup 5 7 8 11)
theorem t105683_ok : checkTreeNode 12 85 11 [1,7,0,0,4,9,6,0,10,3,2] [] [] t105683 = true := by
  decide +kernel
def t105682 : CertTree := (.branch false t144972 [(2,t144973),(3,t144974),(8,t144975)])
theorem t105682_ok : checkTreeNode 12 85 11 [1,7,0,0,4,9,6,10,0,3,2] [] [] t105682 = true := by
  dsimp only [t105682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144972_ok,t144973_ok,t144974_ok,t144975_ok]
  decide +kernel
def t105681 : CertTree := (.branch false t144968 [(2,t144969),(7,t144970),(8,t144971)])
theorem t105681_ok : checkTreeNode 12 85 11 [1,7,0,10,4,9,6,0,0,3,2] [] [] t105681 = true := by
  dsimp only [t105681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144968_ok,t144969_ok,t144970_ok,t144971_ok]
  decide +kernel
def t105680 : CertTree := (.branch false t144964 [(3,t144965),(7,t144966),(8,t144967)])
theorem t105680_ok : checkTreeNode 12 85 11 [1,7,10,0,4,9,6,0,0,3,2] [] [] t105680 = true := by
  dsimp only [t105680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144964_ok,t144965_ok,t144966_ok,t144967_ok]
  decide +kernel
def t105679 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t105679_ok : checkTreeNode 12 85 11 [1,7,0,0,4,9,6,0,0,3,2] [10] [] t105679 = true := by
  decide +kernel
def t105678 : CertTree := (.conflictDup 3 5 8 10)
theorem t105678_ok : checkTreeNode 12 85 11 [1,7,0,9,4,0,6,0,10,3,2] [] [] t105678 = true := by
  decide +kernel
def t105677 : CertTree := (.branch false t144960 [(2,t144961),(5,t144962),(8,t144963)])
theorem t105677_ok : checkTreeNode 12 85 11 [1,7,0,9,4,0,6,10,0,3,2] [] [] t105677 = true := by
  dsimp only [t105677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144960_ok,t144961_ok,t144962_ok,t144963_ok]
  decide +kernel
def t105676 : CertTree := (.branch false t144956 [(2,t144957),(7,t144958),(8,t144959)])
theorem t105676_ok : checkTreeNode 12 85 11 [1,7,0,9,4,10,6,0,0,3,2] [] [] t105676 = true := by
  dsimp only [t105676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144956_ok,t144957_ok,t144958_ok,t144959_ok]
  decide +kernel
def t105675 : CertTree := (.branch false t144952 [(5,t144953),(7,t144954),(8,t144955)])
theorem t105675_ok : checkTreeNode 12 85 11 [1,7,10,9,4,0,6,0,0,3,2] [] [] t105675 = true := by
  dsimp only [t105675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144952_ok,t144953_ok,t144954_ok,t144955_ok]
  decide +kernel
def t105674 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t105674_ok : checkTreeNode 12 85 11 [1,7,0,9,4,0,6,0,0,3,2] [10] [] t105674 = true := by
  decide +kernel
def t105673 : CertTree := (.branch false t144948 [(3,t144949),(5,t144950),(7,t144951)])
theorem t105673_ok : checkTreeNode 12 85 11 [1,7,9,0,4,0,6,0,10,3,2] [] [] t105673 = true := by
  dsimp only [t105673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144948_ok,t144949_ok,t144950_ok,t144951_ok]
  decide +kernel
def t105672 : CertTree := (.conflictDup 1 3 6 8)
theorem t105672_ok : checkTreeNode 12 85 11 [1,7,9,0,4,0,6,10,0,3,2] [] [] t105672 = true := by
  decide +kernel
def t105671 : CertTree := (.conflictDup 1 3 5 7)
theorem t105671_ok : checkTreeNode 12 85 11 [1,7,9,0,4,10,6,0,0,3,2] [] [] t105671 = true := by
  decide +kernel
def t105670 : CertTree := (.branch false t144944 [(5,t144945),(7,t144946),(8,t144947)])
theorem t105670_ok : checkTreeNode 12 85 11 [1,7,9,10,4,0,6,0,0,3,2] [] [] t105670 = true := by
  dsimp only [t105670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144944_ok,t144945_ok,t144946_ok,t144947_ok]
  decide +kernel
def t105669 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t105669_ok : checkTreeNode 12 85 11 [1,7,9,0,4,0,6,0,0,3,2] [10] [] t105669 = true := by
  decide +kernel
def t67894 : CertTree := (.conflictDup 6 8 8 11)
theorem t67894_ok : checkTreeNode 12 85 10 [1,0,0,0,4,7,6,8,9,3,2] [] [] t67894 = true := by
  decide +kernel
def t67893 : CertTree := (.conflictDup 3 5 5 7)
theorem t67893_ok : checkTreeNode 12 85 10 [1,0,0,9,4,7,6,8,0,3,2] [] [] t67893 = true := by
  decide +kernel
def t67892 : CertTree := (.branch false t105733 [(1,t105734),(3,t105735),(8,t105736)])
theorem t67892_ok : checkTreeNode 12 85 10 [1,0,9,0,4,7,6,8,0,3,2] [] [] t67892 = true := by
  dsimp only [t67892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105733_ok,t105734_ok,t105735_ok,t105736_ok]
  decide +kernel
def t67891 : CertTree := (.advance 0 2 t105732)
theorem t67891_ok : checkTreeNode 12 85 10 [1,9,0,0,4,7,6,8,0,3,2] [] [] t67891 = true := by
  dsimp only [t67891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105732_ok]
  decide +kernel
def t67890 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t67890_ok : checkTreeNode 12 85 10 [1,0,0,0,4,7,6,8,0,3,2] [9] [] t67890 = true := by
  decide +kernel
def t67889 : CertTree := (.conflictDup 3 5 8 10)
theorem t67889_ok : checkTreeNode 12 85 10 [1,0,0,8,4,7,6,0,9,3,2] [] [] t67889 = true := by
  decide +kernel
def t67888 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t67888_ok : checkTreeNode 12 85 10 [1,0,0,8,4,7,6,9,0,3,2] [] [] t67888 = true := by
  decide +kernel
def t67887 : CertTree := (.conflictDup 2 4 4 7)
theorem t67887_ok : checkTreeNode 12 85 10 [1,0,9,8,4,7,6,0,0,3,2] [] [] t67887 = true := by
  decide +kernel
def t67886 : CertTree := (.dual 10000 [(833,p 0xba2420e2c318818c2),(2500,p 0x1744841c18c6),(3334,p 0x842018c6)] [])
theorem t67886_ok : checkTreeNode 12 85 10 [1,9,0,8,4,7,6,0,0,3,2] [] [] t67886 = true := by
  decide +kernel
def t67885 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t67885_ok : checkTreeNode 12 85 10 [1,0,0,8,4,7,6,0,0,3,2] [9] [] t67885 = true := by
  decide +kernel
def t67884 : CertTree := (.branch false t105728 [(1,t105729),(3,t105730),(7,t105731)])
theorem t67884_ok : checkTreeNode 12 85 10 [1,0,8,0,4,7,6,0,9,3,2] [] [] t67884 = true := by
  dsimp only [t67884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105728_ok,t105729_ok,t105730_ok,t105731_ok]
  decide +kernel
def t67883 : CertTree := (.branch false t105724 [(1,t105725),(3,t105726),(8,t105727)])
theorem t67883_ok : checkTreeNode 12 85 10 [1,0,8,0,4,7,6,9,0,3,2] [] [] t67883 = true := by
  dsimp only [t67883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105724_ok,t105725_ok,t105726_ok,t105727_ok]
  decide +kernel
def t67882 : CertTree := (.conflictDup 3 5 5 7)
theorem t67882_ok : checkTreeNode 12 85 10 [1,0,8,9,4,7,6,0,0,3,2] [] [] t67882 = true := by
  decide +kernel
def t67881 : CertTree := (.conflictDup 1 3 4 7)
theorem t67881_ok : checkTreeNode 12 85 10 [1,9,8,0,4,7,6,0,0,3,2] [] [] t67881 = true := by
  decide +kernel
def t67880 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t67880_ok : checkTreeNode 12 85 10 [1,0,8,0,4,7,6,0,0,3,2] [9] [] t67880 = true := by
  decide +kernel
def t67879 : CertTree := (.branch false t105719 [(2,t105720),(3,t105721),(7,t105722),(8,t105723)])
theorem t67879_ok : checkTreeNode 12 85 10 [1,8,0,0,4,7,6,0,0,3,2] [] [] t67879 = true := by
  dsimp only [t67879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105719_ok,t105720_ok,t105721_ok,t105722_ok,t105723_ok]
  decide +kernel
def t67878 : CertTree := (.conflictDup 6 8 8 11)
theorem t67878_ok : checkTreeNode 12 85 10 [1,0,0,7,4,0,6,8,9,3,2] [] [] t67878 = true := by
  decide +kernel
def t67877 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882),(1,p 0xa1082)] [])
theorem t67877_ok : checkTreeNode 12 85 10 [1,0,0,7,4,9,6,8,0,3,2] [] [] t67877 = true := by
  decide +kernel
def t67876 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t67876_ok : checkTreeNode 12 85 10 [1,0,9,7,4,0,6,8,0,3,2] [] [] t67876 = true := by
  decide +kernel
def t67875 : CertTree := (.advance 0 2 t105718)
theorem t67875_ok : checkTreeNode 12 85 10 [1,9,0,7,4,0,6,8,0,3,2] [] [] t67875 = true := by
  dsimp only [t67875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105718_ok]
  decide +kernel
def t67874 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873106962882),(1,p 0xb96940949c88e62863105922082),(2,p 0x5cb4a088e62863104922082),(3,p 0x5a523c631438e1882),(1,p 0x18c60a1082)] [])
theorem t67874_ok : checkTreeNode 12 85 10 [1,0,0,7,4,0,6,8,0,3,2] [9] [] t67874 = true := by
  decide +kernel
def t67873 : CertTree := (.conflictDup 5 7 8 11)
theorem t67873_ok : checkTreeNode 12 85 10 [1,0,0,7,4,8,6,0,9,3,2] [] [] t67873 = true := by
  decide +kernel
def t67872 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t67872_ok : checkTreeNode 12 85 10 [1,0,0,7,4,8,6,9,0,3,2] [] [] t67872 = true := by
  decide +kernel
def t67871 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t67871_ok : checkTreeNode 12 85 10 [1,0,9,7,4,8,6,0,0,3,2] [] [] t67871 = true := by
  decide +kernel
def t67870 : CertTree := (.advance 0 2 t105717)
theorem t67870_ok : checkTreeNode 12 85 10 [1,9,0,7,4,8,6,0,0,3,2] [] [] t67870 = true := by
  dsimp only [t67870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105717_ok]
  decide +kernel
def t67869 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t67869_ok : checkTreeNode 12 85 10 [1,0,0,7,4,8,6,0,0,3,2] [9] [] t67869 = true := by
  decide +kernel
def t67868 : CertTree := (.dual 10000 [(417,p 0x2e5a0e44731439881cc3162882),(416,p 0x2e5a0e447314398818c3162882),(417,p 0x2e4a0e3c7314398818c3162882)] [])
theorem t67868_ok : checkTreeNode 12 85 10 [1,0,8,7,4,0,6,0,9,3,2] [] [] t67868 = true := by
  decide +kernel
def t67867 : CertTree := (.conflictDup 2 4 6 8)
theorem t67867_ok : checkTreeNode 12 85 10 [1,0,8,7,4,0,6,9,0,3,2] [] [] t67867 = true := by
  decide +kernel
def t67866 : CertTree := (.conflictDup 2 4 5 7)
theorem t67866_ok : checkTreeNode 12 85 10 [1,0,8,7,4,9,6,0,0,3,2] [] [] t67866 = true := by
  decide +kernel
def t67865 : CertTree := (.advance 0 2 t105716)
theorem t67865_ok : checkTreeNode 12 85 10 [1,9,8,7,4,0,6,0,0,3,2] [] [] t67865 = true := by
  dsimp only [t67865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105716_ok]
  decide +kernel
def t67864 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t67864_ok : checkTreeNode 12 85 10 [1,0,8,7,4,0,6,0,0,3,2] [9] [] t67864 = true := by
  decide +kernel
def t67863 : CertTree := (.branch false t105711 [(2,t105712),(5,t105713),(7,t105714),(8,t105715)])
theorem t67863_ok : checkTreeNode 12 85 10 [1,8,0,7,4,0,6,0,0,3,2] [] [] t67863 = true := by
  dsimp only [t67863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105711_ok,t105712_ok,t105713_ok,t105714_ok,t105715_ok]
  decide +kernel
def t67862 : CertTree := (.dual 10002 [(217,p 0x890628d1483122082),(870,p 0x88e628d1483122082),(217,p 0x88e628d14830e1882),(653,p 0x1e318a14840e1882)] [])
theorem t67862_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,6,9,8,3,2] [] [] t67862 = true := by
  decide +kernel
def t67861 : CertTree := (.conflictDup 4 6 8 11)
theorem t67861_ok : checkTreeNode 12 85 10 [1,0,7,0,4,9,6,0,8,3,2] [] [] t67861 = true := by
  decide +kernel
def t67860 : CertTree := (.conflictDup 3 5 8 11)
theorem t67860_ok : checkTreeNode 12 85 10 [1,0,7,9,4,0,6,0,8,3,2] [] [] t67860 = true := by
  decide +kernel
def t67859 : CertTree := (.advance 0 2 t105710)
theorem t67859_ok : checkTreeNode 12 85 10 [1,9,7,0,4,0,6,0,8,3,2] [] [] t67859 = true := by
  dsimp only [t67859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105710_ok]
  decide +kernel
def t67858 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t67858_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,6,0,8,3,2] [9] [] t67858 = true := by
  decide +kernel
def t67857 : CertTree := (.conflictDup 6 8 8 11)
theorem t67857_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,6,8,9,3,2] [] [] t67857 = true := by
  decide +kernel
def t67856 : CertTree := (.branch false t105706 [(1,t105707),(3,t105708),(8,t105709)])
theorem t67856_ok : checkTreeNode 12 85 10 [1,0,7,0,4,9,6,8,0,3,2] [] [] t67856 = true := by
  dsimp only [t67856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105706_ok,t105707_ok,t105708_ok,t105709_ok]
  decide +kernel
def t67855 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e448314398818c3162882)] [])
theorem t67855_ok : checkTreeNode 12 85 10 [1,0,7,9,4,0,6,8,0,3,2] [] [] t67855 = true := by
  decide +kernel
def t67854 : CertTree := (.advance 0 2 t105705)
theorem t67854_ok : checkTreeNode 12 85 10 [1,9,7,0,4,0,6,8,0,3,2] [] [] t67854 = true := by
  dsimp only [t67854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105705_ok]
  decide +kernel
def t67853 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67853_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,6,8,0,3,2] [9] [] t67853 = true := by
  decide +kernel
def t67852 : CertTree := (.conflictDup 5 7 8 11)
theorem t67852_ok : checkTreeNode 12 85 10 [1,0,7,0,4,8,6,0,9,3,2] [] [] t67852 = true := by
  decide +kernel
def t67851 : CertTree := (.branch false t105701 [(1,t105702),(3,t105703),(8,t105704)])
theorem t67851_ok : checkTreeNode 12 85 10 [1,0,7,0,4,8,6,9,0,3,2] [] [] t67851 = true := by
  dsimp only [t67851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105701_ok,t105702_ok,t105703_ok,t105704_ok]
  decide +kernel
def t67850 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t67850_ok : checkTreeNode 12 85 10 [1,0,7,9,4,8,6,0,0,3,2] [] [] t67850 = true := by
  decide +kernel
def t67849 : CertTree := (.advance 0 2 t105700)
theorem t67849_ok : checkTreeNode 12 85 10 [1,9,7,0,4,8,6,0,0,3,2] [] [] t67849 = true := by
  dsimp only [t67849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105700_ok]
  decide +kernel
def t67848 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t67848_ok : checkTreeNode 12 85 10 [1,0,7,0,4,8,6,0,0,3,2] [9] [] t67848 = true := by
  decide +kernel
def t67847 : CertTree := (.conflictDup 3 5 8 10)
theorem t67847_ok : checkTreeNode 12 85 10 [1,0,7,8,4,0,6,0,9,3,2] [] [] t67847 = true := by
  decide +kernel
def t67846 : CertTree := (.conflictDup 2 4 6 8)
theorem t67846_ok : checkTreeNode 12 85 10 [1,0,7,8,4,0,6,9,0,3,2] [] [] t67846 = true := by
  decide +kernel
def t67845 : CertTree := (.conflictDup 2 4 5 7)
theorem t67845_ok : checkTreeNode 12 85 10 [1,0,7,8,4,9,6,0,0,3,2] [] [] t67845 = true := by
  decide +kernel
def t67844 : CertTree := (.advance 0 2 t105699)
theorem t67844_ok : checkTreeNode 12 85 10 [1,9,7,8,4,0,6,0,0,3,2] [] [] t67844 = true := by
  dsimp only [t67844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105699_ok]
  decide +kernel
def t67843 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t67843_ok : checkTreeNode 12 85 10 [1,0,7,8,4,0,6,0,0,3,2] [9] [] t67843 = true := by
  decide +kernel
def t67842 : CertTree := (.branch false t105694 [(3,t105695),(5,t105696),(7,t105697),(8,t105698)])
theorem t67842_ok : checkTreeNode 12 85 10 [1,8,7,0,4,0,6,0,0,3,2] [] [] t67842 = true := by
  dsimp only [t67842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105694_ok,t105695_ok,t105696_ok,t105697_ok,t105698_ok]
  decide +kernel
def t67841 : CertTree := (.branch false t105689 [(2,t105690),(3,t105691),(5,t105692),(7,t105693)])
theorem t67841_ok : checkTreeNode 12 85 10 [1,7,0,0,4,0,6,0,9,3,2] [] [] t67841 = true := by
  dsimp only [t67841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105689_ok,t105690_ok,t105691_ok,t105692_ok,t105693_ok]
  decide +kernel
def t67840 : CertTree := (.branch false t105684 [(2,t105685),(3,t105686),(5,t105687),(8,t105688)])
theorem t67840_ok : checkTreeNode 12 85 10 [1,7,0,0,4,0,6,9,0,3,2] [] [] t67840 = true := by
  dsimp only [t67840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105684_ok,t105685_ok,t105686_ok,t105687_ok,t105688_ok]
  decide +kernel
def t67839 : CertTree := (.branch false t105679 [(2,t105680),(3,t105681),(7,t105682),(8,t105683)])
theorem t67839_ok : checkTreeNode 12 85 10 [1,7,0,0,4,9,6,0,0,3,2] [] [] t67839 = true := by
  dsimp only [t67839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105679_ok,t105680_ok,t105681_ok,t105682_ok,t105683_ok]
  decide +kernel
def t67838 : CertTree := (.branch false t105674 [(2,t105675),(5,t105676),(7,t105677),(8,t105678)])
theorem t67838_ok : checkTreeNode 12 85 10 [1,7,0,9,4,0,6,0,0,3,2] [] [] t67838 = true := by
  dsimp only [t67838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105674_ok,t105675_ok,t105676_ok,t105677_ok,t105678_ok]
  decide +kernel
def t67837 : CertTree := (.branch false t105669 [(3,t105670),(5,t105671),(7,t105672),(8,t105673)])
theorem t67837_ok : checkTreeNode 12 85 10 [1,7,9,0,4,0,6,0,0,3,2] [] [] t67837 = true := by
  dsimp only [t67837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105669_ok,t105670_ok,t105671_ok,t105672_ok,t105673_ok]
  decide +kernel
def t67836 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t67836_ok : checkTreeNode 12 85 10 [1,7,0,0,4,0,6,0,0,3,2] [9] [] t67836 = true := by
  decide +kernel
def t36482 : CertTree := (.conflictDup 5 7 8 11)
theorem t36482_ok : checkTreeNode 12 85 9 [1,0,0,0,4,7,6,0,8,3,2] [] [] t36482 = true := by
  decide +kernel
def t36481 : CertTree := (.branch false t67890 [(1,t67891),(2,t67892),(3,t67893),(8,t67894)])
theorem t36481_ok : checkTreeNode 12 85 9 [1,0,0,0,4,7,6,8,0,3,2] [] [] t36481 = true := by
  dsimp only [t36481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67890_ok,t67891_ok,t67892_ok,t67893_ok,t67894_ok]
  decide +kernel
def t36480 : CertTree := (.branch false t67885 [(1,t67886),(2,t67887),(7,t67888),(8,t67889)])
theorem t36480_ok : checkTreeNode 12 85 9 [1,0,0,8,4,7,6,0,0,3,2] [] [] t36480 = true := by
  dsimp only [t36480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67885_ok,t67886_ok,t67887_ok,t67888_ok,t67889_ok]
  decide +kernel
def t36479 : CertTree := (.branch false t67880 [(1,t67881),(3,t67882),(7,t67883),(8,t67884)])
theorem t36479_ok : checkTreeNode 12 85 9 [1,0,8,0,4,7,6,0,0,3,2] [] [] t36479 = true := by
  dsimp only [t36479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67880_ok,t67881_ok,t67882_ok,t67883_ok,t67884_ok]
  decide +kernel
def t36478 : CertTree := (.advance 0 2 t67879)
theorem t36478_ok : checkTreeNode 12 85 9 [1,8,0,0,4,7,6,0,0,3,2] [] [] t36478 = true := by
  dsimp only [t36478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67879_ok]
  decide +kernel
def t36477 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t36477_ok : checkTreeNode 12 85 9 [1,0,0,0,4,7,6,0,0,3,2] [8] [] t36477 = true := by
  decide +kernel
def t36476 : CertTree := (.conflictDup 3 5 8 10)
theorem t36476_ok : checkTreeNode 12 85 9 [1,0,0,7,4,0,6,0,8,3,2] [] [] t36476 = true := by
  decide +kernel
def t36475 : CertTree := (.branch false t67874 [(1,t67875),(2,t67876),(5,t67877),(8,t67878)])
theorem t36475_ok : checkTreeNode 12 85 9 [1,0,0,7,4,0,6,8,0,3,2] [] [] t36475 = true := by
  dsimp only [t36475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67874_ok,t67875_ok,t67876_ok,t67877_ok,t67878_ok]
  decide +kernel
def t36474 : CertTree := (.branch false t67869 [(1,t67870),(2,t67871),(7,t67872),(8,t67873)])
theorem t36474_ok : checkTreeNode 12 85 9 [1,0,0,7,4,8,6,0,0,3,2] [] [] t36474 = true := by
  dsimp only [t36474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67869_ok,t67870_ok,t67871_ok,t67872_ok,t67873_ok]
  decide +kernel
def t36473 : CertTree := (.branch false t67864 [(1,t67865),(5,t67866),(7,t67867),(8,t67868)])
theorem t36473_ok : checkTreeNode 12 85 9 [1,0,8,7,4,0,6,0,0,3,2] [] [] t36473 = true := by
  dsimp only [t36473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67864_ok,t67865_ok,t67866_ok,t67867_ok,t67868_ok]
  decide +kernel
def t36472 : CertTree := (.advance 0 2 t67863)
theorem t36472_ok : checkTreeNode 12 85 9 [1,8,0,7,4,0,6,0,0,3,2] [] [] t36472 = true := by
  dsimp only [t36472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67863_ok]
  decide +kernel
def t36471 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t36471_ok : checkTreeNode 12 85 9 [1,0,0,7,4,0,6,0,0,3,2] [8] [] t36471 = true := by
  decide +kernel
def t36470 : CertTree := (.branch false t67858 [(1,t67859),(3,t67860),(5,t67861),(7,t67862)])
theorem t36470_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,6,0,8,3,2] [] [] t36470 = true := by
  dsimp only [t36470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67858_ok,t67859_ok,t67860_ok,t67861_ok,t67862_ok]
  decide +kernel
def t36469 : CertTree := (.branch false t67853 [(1,t67854),(3,t67855),(5,t67856),(8,t67857)])
theorem t36469_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,6,8,0,3,2] [] [] t36469 = true := by
  dsimp only [t36469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67853_ok,t67854_ok,t67855_ok,t67856_ok,t67857_ok]
  decide +kernel
def t36468 : CertTree := (.branch false t67848 [(1,t67849),(3,t67850),(7,t67851),(8,t67852)])
theorem t36468_ok : checkTreeNode 12 85 9 [1,0,7,0,4,8,6,0,0,3,2] [] [] t36468 = true := by
  dsimp only [t36468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67848_ok,t67849_ok,t67850_ok,t67851_ok,t67852_ok]
  decide +kernel
def t36467 : CertTree := (.branch false t67843 [(1,t67844),(5,t67845),(7,t67846),(8,t67847)])
theorem t36467_ok : checkTreeNode 12 85 9 [1,0,7,8,4,0,6,0,0,3,2] [] [] t36467 = true := by
  dsimp only [t36467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67843_ok,t67844_ok,t67845_ok,t67846_ok,t67847_ok]
  decide +kernel
def t36466 : CertTree := (.advance 0 2 t67842)
theorem t36466_ok : checkTreeNode 12 85 9 [1,8,7,0,4,0,6,0,0,3,2] [] [] t36466 = true := by
  dsimp only [t36466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67842_ok]
  decide +kernel
def t36465 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t36465_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,6,0,0,3,2] [8] [] t36465 = true := by
  decide +kernel
def t36464 : CertTree := (.branch false t67836 [(2,t67837),(3,t67838),(5,t67839),(7,t67840),(8,t67841)])
theorem t36464_ok : checkTreeNode 12 85 9 [1,7,0,0,4,0,6,0,0,3,2] [] [] t36464 = true := by
  dsimp only [t36464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67836_ok,t67837_ok,t67838_ok,t67839_ok,t67840_ok,t67841_ok]
  decide +kernel
def t18477 : CertTree := (.branch false t36477 [(1,t36478),(2,t36479),(3,t36480),(7,t36481),(8,t36482)])
theorem t18477_ok : checkTreeNode 12 85 8 [1,0,0,0,4,7,6,0,0,3,2] [] [] t18477 = true := by
  dsimp only [t18477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36477_ok,t36478_ok,t36479_ok,t36480_ok,t36481_ok,t36482_ok]
  decide +kernel
def t18476 : CertTree := (.branch false t36471 [(1,t36472),(2,t36473),(5,t36474),(7,t36475),(8,t36476)])
theorem t18476_ok : checkTreeNode 12 85 8 [1,0,0,7,4,0,6,0,0,3,2] [] [] t18476 = true := by
  dsimp only [t18476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36471_ok,t36472_ok,t36473_ok,t36474_ok,t36475_ok,t36476_ok]
  decide +kernel
def t18475 : CertTree := (.branch false t36465 [(1,t36466),(3,t36467),(5,t36468),(7,t36469),(8,t36470)])
theorem t18475_ok : checkTreeNode 12 85 8 [1,0,7,0,4,0,6,0,0,3,2] [] [] t18475 = true := by
  dsimp only [t18475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36465_ok,t36466_ok,t36467_ok,t36468_ok,t36469_ok,t36470_ok]
  decide +kernel
def t18474 : CertTree := (.advance 0 2 t36464)
theorem t18474_ok : checkTreeNode 12 85 8 [1,7,0,0,4,0,6,0,0,3,2] [] [] t18474 = true := by
  dsimp only [t18474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36464_ok]
  decide +kernel
end Pure12L85
