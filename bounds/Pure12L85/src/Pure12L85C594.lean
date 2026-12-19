import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205657 : CertTree := (.conflictDup 4 7 8 10)
theorem t205657_ok : checkTreeNode 12 85 15 [1,4,0,7,13,8,3,6,14,10,2] [] [] t205657 = true := by
  decide +kernel
def t205656 : CertTree := (.conflictDup 2 4 4 6)
theorem t205656_ok : checkTreeNode 12 85 15 [1,4,14,7,13,8,3,6,0,10,2] [] [] t205656 = true := by
  decide +kernel
def t205655 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205655_ok : checkTreeNode 12 85 15 [1,4,0,7,13,8,3,6,0,10,2] [14] [] t205655 = true := by
  decide +kernel
def t195559 : CertTree := (.conflictDup 4 7 8 10)
theorem t195559_ok : checkTreeNode 12 85 14 [1,4,0,12,7,11,3,6,13,8,2] [] [] t195559 = true := by
  decide +kernel
def t195558 : CertTree := (.conflictDup 0 3 4 6)
theorem t195558_ok : checkTreeNode 12 85 14 [1,4,13,12,7,11,3,6,0,8,2] [] [] t195558 = true := by
  decide +kernel
def t195557 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195557_ok : checkTreeNode 12 85 14 [1,4,0,12,7,11,3,6,0,8,2] [13] [] t195557 = true := by
  decide +kernel
def t195556 : CertTree := (.conflictDup 4 7 8 10)
theorem t195556_ok : checkTreeNode 12 85 14 [1,4,12,0,7,11,3,6,13,8,2] [] [] t195556 = true := by
  decide +kernel
def t195555 : CertTree := (.conflictDup 3 5 5 8)
theorem t195555_ok : checkTreeNode 12 85 14 [1,4,12,13,7,11,3,6,0,8,2] [] [] t195555 = true := by
  decide +kernel
def t195554 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t195554_ok : checkTreeNode 12 85 14 [1,4,12,0,7,11,3,6,0,8,2] [13] [] t195554 = true := by
  decide +kernel
def t195553 : CertTree := (.conflictDup 5 8 8 10)
theorem t195553_ok : checkTreeNode 12 85 14 [1,4,0,11,7,12,3,6,13,8,2] [] [] t195553 = true := by
  decide +kernel
def t195552 : CertTree := (.conflictDup 1 4 4 8)
theorem t195552_ok : checkTreeNode 12 85 14 [1,4,13,11,7,12,3,6,0,8,2] [] [] t195552 = true := by
  decide +kernel
def t195551 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195551_ok : checkTreeNode 12 85 14 [1,4,0,11,7,12,3,6,0,8,2] [13] [] t195551 = true := by
  decide +kernel
def t195550 : CertTree := (.conflictDup 2 4 8 11)
theorem t195550_ok : checkTreeNode 12 85 14 [1,4,12,11,7,0,3,6,13,8,2] [] [] t195550 = true := by
  decide +kernel
def t195549 : CertTree := (.conflictDup 1 3 5 7)
theorem t195549_ok : checkTreeNode 12 85 14 [1,4,12,11,7,13,3,6,0,8,2] [] [] t195549 = true := by
  decide +kernel
def t195548 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195548_ok : checkTreeNode 12 85 14 [1,4,12,11,7,0,3,6,0,8,2] [13] [] t195548 = true := by
  decide +kernel
def t195547 : CertTree := (.conflictDup 5 8 8 11)
theorem t195547_ok : checkTreeNode 12 85 14 [1,4,11,0,7,13,3,6,12,8,2] [] [] t195547 = true := by
  decide +kernel
def t195546 : CertTree := (.conflictDup 3 5 8 10)
theorem t195546_ok : checkTreeNode 12 85 14 [1,4,11,13,7,0,3,6,12,8,2] [] [] t195546 = true := by
  decide +kernel
def t195545 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t195545_ok : checkTreeNode 12 85 14 [1,4,11,0,7,0,3,6,12,8,2] [13] [] t195545 = true := by
  decide +kernel
def t195544 : CertTree := (.conflictDup 2 4 8 11)
theorem t195544_ok : checkTreeNode 12 85 14 [1,4,11,12,7,0,3,6,13,8,2] [] [] t195544 = true := by
  decide +kernel
def t195543 : CertTree := (.conflictDup 0 3 5 7)
theorem t195543_ok : checkTreeNode 12 85 14 [1,4,11,12,7,13,3,6,0,8,2] [] [] t195543 = true := by
  decide +kernel
def t195542 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195542_ok : checkTreeNode 12 85 14 [1,4,11,12,7,0,3,6,0,8,2] [13] [] t195542 = true := by
  decide +kernel
def t195541 : CertTree := (.conflictDup 4 6 8 11)
theorem t195541_ok : checkTreeNode 12 85 14 [1,4,0,7,12,11,3,6,13,8,2] [] [] t195541 = true := by
  decide +kernel
def t195540 : CertTree := (.conflictDup 2 4 5 8)
theorem t195540_ok : checkTreeNode 12 85 14 [1,4,13,7,12,11,3,6,0,8,2] [] [] t195540 = true := by
  decide +kernel
def t195539 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195539_ok : checkTreeNode 12 85 14 [1,4,0,7,12,11,3,6,0,8,2] [13] [] t195539 = true := by
  decide +kernel
def t195538 : CertTree := (.conflictDup 1 4 8 11)
theorem t195538_ok : checkTreeNode 12 85 14 [1,4,12,7,0,11,3,6,13,8,2] [] [] t195538 = true := by
  decide +kernel
def t195537 : CertTree := (.conflictDup 3 5 5 8)
theorem t195537_ok : checkTreeNode 12 85 14 [1,4,12,7,13,11,3,6,0,8,2] [] [] t195537 = true := by
  decide +kernel
def t195536 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195536_ok : checkTreeNode 12 85 14 [1,4,12,7,0,11,3,6,0,8,2] [13] [] t195536 = true := by
  decide +kernel
def t195535 : CertTree := (.conflictDup 4 6 8 11)
theorem t195535_ok : checkTreeNode 12 85 14 [1,4,0,7,11,12,3,6,13,8,2] [] [] t195535 = true := by
  decide +kernel
def t195534 : CertTree := (.conflictDup 0 3 3 5)
theorem t195534_ok : checkTreeNode 12 85 14 [1,4,13,7,11,12,3,6,0,8,2] [] [] t195534 = true := by
  decide +kernel
def t195533 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195533_ok : checkTreeNode 12 85 14 [1,4,0,7,11,12,3,6,0,8,2] [13] [] t195533 = true := by
  decide +kernel
def t195532 : CertTree := (.conflictDup 1 4 8 11)
theorem t195532_ok : checkTreeNode 12 85 14 [1,4,12,7,11,0,3,6,13,8,2] [] [] t195532 = true := by
  decide +kernel
def t195531 : CertTree := (.conflictDup 1 3 5 7)
theorem t195531_ok : checkTreeNode 12 85 14 [1,4,12,7,11,13,3,6,0,8,2] [] [] t195531 = true := by
  decide +kernel
def t195530 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195530_ok : checkTreeNode 12 85 14 [1,4,12,7,11,0,3,6,0,8,2] [13] [] t195530 = true := by
  decide +kernel
def t195529 : CertTree := (.conflictDup 0 4 8 11)
theorem t195529_ok : checkTreeNode 12 85 14 [1,4,11,7,12,0,3,6,13,8,2] [] [] t195529 = true := by
  decide +kernel
def t195528 : CertTree := (.conflictDup 1 4 5 8)
theorem t195528_ok : checkTreeNode 12 85 14 [1,4,11,7,12,13,3,6,0,8,2] [] [] t195528 = true := by
  decide +kernel
def t195527 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195527_ok : checkTreeNode 12 85 14 [1,4,11,7,12,0,3,6,0,8,2] [13] [] t195527 = true := by
  decide +kernel
def t195526 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t195526_ok : checkTreeNode 12 85 14 [1,4,0,7,0,8,3,6,13,10,2] [] [] t195526 = true := by
  decide +kernel
def t195525 : CertTree := (.branch false t205655 [(2,t205656),(8,t205657)])
theorem t195525_ok : checkTreeNode 12 85 14 [1,4,0,7,13,8,3,6,0,10,2] [] [] t195525 = true := by
  dsimp only [t195525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205655_ok,t205656_ok,t205657_ok]
  decide +kernel
def t195524 : CertTree := (.conflictDup 1 3 5 8)
theorem t195524_ok : checkTreeNode 12 85 14 [1,4,13,7,0,8,3,6,0,10,2] [] [] t195524 = true := by
  decide +kernel
def t195523 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t195523_ok : checkTreeNode 12 85 14 [1,4,0,7,0,8,3,6,0,10,2] [13] [] t195523 = true := by
  decide +kernel
def t174862 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t174862_ok : checkTreeNode 12 85 13 [1,4,0,8,0,7,3,6,12,11,2] [] [] t174862 = true := by
  decide +kernel
def t174861 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t174861_ok : checkTreeNode 12 85 13 [1,4,0,8,12,7,3,6,0,11,2] [] [] t174861 = true := by
  decide +kernel
def t174860 : CertTree := (.conflictDup 1 3 5 8)
theorem t174860_ok : checkTreeNode 12 85 13 [1,4,12,8,0,7,3,6,0,11,2] [] [] t174860 = true := by
  decide +kernel
def t174859 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174859_ok : checkTreeNode 12 85 13 [1,4,0,8,0,7,3,6,0,11,2] [12] [] t174859 = true := by
  decide +kernel
def t174858 : CertTree := (.conflictDup 5 8 8 11)
theorem t174858_ok : checkTreeNode 12 85 13 [1,4,0,0,7,12,3,6,11,8,2] [] [] t174858 = true := by
  decide +kernel
def t174857 : CertTree := (.conflictDup 3 5 8 10)
theorem t174857_ok : checkTreeNode 12 85 13 [1,4,0,12,7,0,3,6,11,8,2] [] [] t174857 = true := by
  decide +kernel
def t174856 : CertTree := (.conflictDup 0 3 7 9)
theorem t174856_ok : checkTreeNode 12 85 13 [1,4,12,0,7,0,3,6,11,8,2] [] [] t174856 = true := by
  decide +kernel
def t174855 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t174855_ok : checkTreeNode 12 85 13 [1,4,0,0,7,0,3,6,11,8,2] [12] [] t174855 = true := by
  decide +kernel
def t174854 : CertTree := (.conflictDup 5 8 8 10)
theorem t174854_ok : checkTreeNode 12 85 13 [1,4,0,0,7,11,3,6,12,8,2] [] [] t174854 = true := by
  decide +kernel
def t174853 : CertTree := (.branch false t195557 [(2,t195558),(8,t195559)])
theorem t174853_ok : checkTreeNode 12 85 13 [1,4,0,12,7,11,3,6,0,8,2] [] [] t174853 = true := by
  dsimp only [t174853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195557_ok,t195558_ok,t195559_ok]
  decide +kernel
def t174852 : CertTree := (.branch false t195554 [(3,t195555),(8,t195556)])
theorem t174852_ok : checkTreeNode 12 85 13 [1,4,12,0,7,11,3,6,0,8,2] [] [] t174852 = true := by
  dsimp only [t174852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195554_ok,t195555_ok,t195556_ok]
  decide +kernel
def t174851 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t174851_ok : checkTreeNode 12 85 13 [1,4,0,0,7,11,3,6,0,8,2] [12] [] t174851 = true := by
  decide +kernel
def t174850 : CertTree := (.conflictDup 3 5 7 9)
theorem t174850_ok : checkTreeNode 12 85 13 [1,4,0,11,7,0,3,6,12,8,2] [] [] t174850 = true := by
  decide +kernel
def t174849 : CertTree := (.branch false t195551 [(2,t195552),(8,t195553)])
theorem t174849_ok : checkTreeNode 12 85 13 [1,4,0,11,7,12,3,6,0,8,2] [] [] t174849 = true := by
  dsimp only [t174849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195551_ok,t195552_ok,t195553_ok]
  decide +kernel
def t174848 : CertTree := (.branch false t195548 [(5,t195549),(8,t195550)])
theorem t174848_ok : checkTreeNode 12 85 13 [1,4,12,11,7,0,3,6,0,8,2] [] [] t174848 = true := by
  dsimp only [t174848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195548_ok,t195549_ok,t195550_ok]
  decide +kernel
def t174847 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t174847_ok : checkTreeNode 12 85 13 [1,4,0,11,7,0,3,6,0,8,2] [12] [] t174847 = true := by
  decide +kernel
def t174846 : CertTree := (.branch false t195545 [(3,t195546),(5,t195547)])
theorem t174846_ok : checkTreeNode 12 85 13 [1,4,11,0,7,0,3,6,12,8,2] [] [] t174846 = true := by
  dsimp only [t174846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195545_ok,t195546_ok,t195547_ok]
  decide +kernel
def t174845 : CertTree := (.conflictDup 1 3 5 7)
theorem t174845_ok : checkTreeNode 12 85 13 [1,4,11,0,7,12,3,6,0,8,2] [] [] t174845 = true := by
  decide +kernel
def t174844 : CertTree := (.branch false t195542 [(5,t195543),(8,t195544)])
theorem t174844_ok : checkTreeNode 12 85 13 [1,4,11,12,7,0,3,6,0,8,2] [] [] t174844 = true := by
  dsimp only [t174844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195542_ok,t195543_ok,t195544_ok]
  decide +kernel
def t174843 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t174843_ok : checkTreeNode 12 85 13 [1,4,11,0,7,0,3,6,0,8,2] [12] [] t174843 = true := by
  decide +kernel
def t174842 : CertTree := (.conflictDup 5 8 8 10)
theorem t174842_ok : checkTreeNode 12 85 13 [1,4,0,7,0,11,3,6,12,8,2] [] [] t174842 = true := by
  decide +kernel
def t174841 : CertTree := (.branch false t195539 [(2,t195540),(8,t195541)])
theorem t174841_ok : checkTreeNode 12 85 13 [1,4,0,7,12,11,3,6,0,8,2] [] [] t174841 = true := by
  dsimp only [t174841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195539_ok,t195540_ok,t195541_ok]
  decide +kernel
def t174840 : CertTree := (.branch false t195536 [(4,t195537),(8,t195538)])
theorem t174840_ok : checkTreeNode 12 85 13 [1,4,12,7,0,11,3,6,0,8,2] [] [] t174840 = true := by
  dsimp only [t174840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195536_ok,t195537_ok,t195538_ok]
  decide +kernel
def t174839 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t174839_ok : checkTreeNode 12 85 13 [1,4,0,7,0,11,3,6,0,8,2] [12] [] t174839 = true := by
  decide +kernel
def t174838 : CertTree := (.conflictDup 3 5 7 9)
theorem t174838_ok : checkTreeNode 12 85 13 [1,4,0,7,11,0,3,6,12,8,2] [] [] t174838 = true := by
  decide +kernel
def t174837 : CertTree := (.branch false t195533 [(2,t195534),(8,t195535)])
theorem t174837_ok : checkTreeNode 12 85 13 [1,4,0,7,11,12,3,6,0,8,2] [] [] t174837 = true := by
  dsimp only [t174837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195533_ok,t195534_ok,t195535_ok]
  decide +kernel
def t174836 : CertTree := (.branch false t195530 [(5,t195531),(8,t195532)])
theorem t174836_ok : checkTreeNode 12 85 13 [1,4,12,7,11,0,3,6,0,8,2] [] [] t174836 = true := by
  dsimp only [t174836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195530_ok,t195531_ok,t195532_ok]
  decide +kernel
def t174835 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t174835_ok : checkTreeNode 12 85 13 [1,4,0,7,11,0,3,6,0,8,2] [12] [] t174835 = true := by
  decide +kernel
def t174834 : CertTree := (.conflictDup 1 4 8 11)
theorem t174834_ok : checkTreeNode 12 85 13 [1,4,11,7,0,0,3,6,12,8,2] [] [] t174834 = true := by
  decide +kernel
def t174833 : CertTree := (.conflictDup 1 3 5 7)
theorem t174833_ok : checkTreeNode 12 85 13 [1,4,11,7,0,12,3,6,0,8,2] [] [] t174833 = true := by
  decide +kernel
def t174832 : CertTree := (.branch false t195527 [(5,t195528),(8,t195529)])
theorem t174832_ok : checkTreeNode 12 85 13 [1,4,11,7,12,0,3,6,0,8,2] [] [] t174832 = true := by
  dsimp only [t174832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195527_ok,t195528_ok,t195529_ok]
  decide +kernel
def t174831 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t174831_ok : checkTreeNode 12 85 13 [1,4,11,7,0,0,3,6,0,8,2] [12] [] t174831 = true := by
  decide +kernel
def t174830 : CertTree := (.branch false t195523 [(2,t195524),(4,t195525),(8,t195526)])
theorem t174830_ok : checkTreeNode 12 85 13 [1,4,0,7,0,8,3,6,0,10,2] [] [] t174830 = true := by
  dsimp only [t174830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195523_ok,t195524_ok,t195525_ok,t195526_ok]
  decide +kernel
def t141122 : CertTree := (.branch false t174859 [(2,t174860),(4,t174861),(8,t174862)])
theorem t141122_ok : checkTreeNode 12 85 12 [1,4,0,8,0,7,3,6,0,11,2] [] [] t141122 = true := by
  dsimp only [t141122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174859_ok,t174860_ok,t174861_ok,t174862_ok]
  decide +kernel
def t141121 : CertTree := (.dual 10002 [(714,p 0x5cb5245a902d472241482c418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t141121_ok : checkTreeNode 12 85 12 [1,4,0,8,0,7,3,6,11,0,2] [] [] t141121 = true := by
  decide +kernel
def t141120 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t141120_ok : checkTreeNode 12 85 12 [1,4,0,8,11,7,3,6,0,0,2] [] [] t141120 = true := by
  decide +kernel
def t141119 : CertTree := (.conflictDup 0 3 5 8)
theorem t141119_ok : checkTreeNode 12 85 12 [1,4,11,8,0,7,3,6,0,0,2] [] [] t141119 = true := by
  decide +kernel
def t141118 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t141118_ok : checkTreeNode 12 85 12 [1,4,0,8,0,7,3,6,0,0,2] [11] [] t141118 = true := by
  decide +kernel
def t141117 : CertTree := (.branch false t174855 [(2,t174856),(3,t174857),(5,t174858)])
theorem t141117_ok : checkTreeNode 12 85 12 [1,4,0,0,7,0,3,6,11,8,2] [] [] t141117 = true := by
  dsimp only [t141117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174855_ok,t174856_ok,t174857_ok,t174858_ok]
  decide +kernel
def t141116 : CertTree := (.branch false t174851 [(2,t174852),(3,t174853),(8,t174854)])
theorem t141116_ok : checkTreeNode 12 85 12 [1,4,0,0,7,11,3,6,0,8,2] [] [] t141116 = true := by
  dsimp only [t141116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174851_ok,t174852_ok,t174853_ok,t174854_ok]
  decide +kernel
def t141115 : CertTree := (.branch false t174847 [(2,t174848),(5,t174849),(8,t174850)])
theorem t141115_ok : checkTreeNode 12 85 12 [1,4,0,11,7,0,3,6,0,8,2] [] [] t141115 = true := by
  dsimp only [t141115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174847_ok,t174848_ok,t174849_ok,t174850_ok]
  decide +kernel
def t141114 : CertTree := (.branch false t174843 [(3,t174844),(5,t174845),(8,t174846)])
theorem t141114_ok : checkTreeNode 12 85 12 [1,4,11,0,7,0,3,6,0,8,2] [] [] t141114 = true := by
  dsimp only [t141114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174843_ok,t174844_ok,t174845_ok,t174846_ok]
  decide +kernel
def t141113 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t141113_ok : checkTreeNode 12 85 12 [1,4,0,0,7,0,3,6,0,8,2] [11] [] t141113 = true := by
  decide +kernel
def t141112 : CertTree := (.dual 10000 [(526,p 0x9a239482c418820c2),(1053,p 0x89e294824418820c2)] [])
theorem t141112_ok : checkTreeNode 12 85 12 [1,4,0,7,0,0,3,6,11,8,2] [] [] t141112 = true := by
  decide +kernel
def t141111 : CertTree := (.branch false t174839 [(2,t174840),(4,t174841),(8,t174842)])
theorem t141111_ok : checkTreeNode 12 85 12 [1,4,0,7,0,11,3,6,0,8,2] [] [] t141111 = true := by
  dsimp only [t141111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174839_ok,t174840_ok,t174841_ok,t174842_ok]
  decide +kernel
def t141110 : CertTree := (.branch false t174835 [(2,t174836),(5,t174837),(8,t174838)])
theorem t141110_ok : checkTreeNode 12 85 12 [1,4,0,7,11,0,3,6,0,8,2] [] [] t141110 = true := by
  dsimp only [t141110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174835_ok,t174836_ok,t174837_ok,t174838_ok]
  decide +kernel
def t141109 : CertTree := (.branch false t174831 [(4,t174832),(5,t174833),(8,t174834)])
theorem t141109_ok : checkTreeNode 12 85 12 [1,4,11,7,0,0,3,6,0,8,2] [] [] t141109 = true := by
  dsimp only [t141109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174831_ok,t174832_ok,t174833_ok,t174834_ok]
  decide +kernel
def t141108 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t141108_ok : checkTreeNode 12 85 12 [1,4,0,7,0,0,3,6,0,8,2] [11] [] t141108 = true := by
  decide +kernel
def t141107 : CertTree := (.advance 9 11 t174830)
theorem t141107_ok : checkTreeNode 12 85 12 [1,4,0,7,0,8,3,6,0,10,2] [] [] t141107 = true := by
  dsimp only [t141107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174830_ok]
  decide +kernel
def t102176 : CertTree := (.branch false t141118 [(2,t141119),(4,t141120),(8,t141121),(9,t141122)])
theorem t102176_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,3,6,0,0,2] [] [] t102176 = true := by
  dsimp only [t102176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141118_ok,t141119_ok,t141120_ok,t141121_ok,t141122_ok]
  decide +kernel
def t102175 : CertTree := (.branch false t141113 [(2,t141114),(3,t141115),(5,t141116),(8,t141117)])
theorem t102175_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,3,6,0,8,2] [] [] t102175 = true := by
  dsimp only [t102175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141113_ok,t141114_ok,t141115_ok,t141116_ok,t141117_ok]
  decide +kernel
def t102174 : CertTree := (.conflictDup 1 3 9 11)
theorem t102174_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,3,6,0,10,2] [] [] t102174 = true := by
  decide +kernel
def t102173 : CertTree := (.dual 10000 [(1111,p 0xb96a48b5205a8e4c831468a41852082902),(556,p 0xb528398c)] [])
theorem t102173_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,3,6,10,0,2] [] [] t102173 = true := by
  decide +kernel
def t102172 : CertTree := (.conflictDup 0 3 5 7)
theorem t102172_ok : checkTreeNode 12 85 11 [1,4,8,0,7,10,3,6,0,0,2] [] [] t102172 = true := by
  decide +kernel
def t102171 : CertTree := (.dual 9998 [(357,p 0x2eb96940b49c99062873103186),(714,p 0x175cb4a05a4e4483143988),(715,p 0xb528318c)] [])
theorem t102171_ok : checkTreeNode 12 85 11 [1,4,8,10,7,0,3,6,0,0,2] [] [] t102171 = true := by
  decide +kernel
def t102170 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t102170_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,3,6,0,0,2] [10] [] t102170 = true := by
  decide +kernel
def t102169 : CertTree := (.branch false t141108 [(2,t141109),(4,t141110),(5,t141111),(8,t141112)])
theorem t102169_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,3,6,0,8,2] [] [] t102169 = true := by
  dsimp only [t102169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141108_ok,t141109_ok,t141110_ok,t141111_ok,t141112_ok]
  decide +kernel
def t102168 : CertTree := (.advance 5 7 t141107)
theorem t102168_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,3,6,0,10,2] [] [] t102168 = true := by
  dsimp only [t102168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141107_ok]
  decide +kernel
def t102167 : CertTree := (.dual 10002 [(556,p 0x5cb5245a902d4722394824418820c2),(555,p 0x2e5a922d481e394824418820c2),(556,p 0x172d491e314824418820c2)] [])
theorem t102167_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,3,6,10,0,2] [] [] t102167 = true := by
  decide +kernel
def t102166 : CertTree := (.conflictDup 3 5 5 8)
theorem t102166_ok : checkTreeNode 12 85 11 [1,4,0,7,10,8,3,6,0,0,2] [] [] t102166 = true := by
  decide +kernel
def t102165 : CertTree := (.conflictDup 2 4 5 8)
theorem t102165_ok : checkTreeNode 12 85 11 [1,4,10,7,0,8,3,6,0,0,2] [] [] t102165 = true := by
  decide +kernel
def t102164 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t102164_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,3,6,0,0,2] [10] [] t102164 = true := by
  decide +kernel
def t64154 : CertTree := (.advance 5 7 t102176)
theorem t64154_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,3,6,0,0,2] [] [] t64154 = true := by
  dsimp only [t64154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102176_ok]
  decide +kernel
def t64153 : CertTree := (.advance 9 11 t102175)
theorem t64153_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,3,6,0,8,2] [] [] t64153 = true := by
  dsimp only [t64153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102175_ok]
  decide +kernel
def t64152 : CertTree := (.branch false t102170 [(3,t102171),(5,t102172),(8,t102173),(9,t102174)])
theorem t64152_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,3,6,0,0,2] [] [] t64152 = true := by
  dsimp only [t64152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102170_ok,t102171_ok,t102172_ok,t102173_ok,t102174_ok]
  decide +kernel
def t64151 : CertTree := (.advance 9 11 t102169)
theorem t64151_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,3,6,0,8,2] [] [] t64151 = true := by
  dsimp only [t64151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102169_ok]
  decide +kernel
def t64150 : CertTree := (.branch false t102164 [(2,t102165),(4,t102166),(8,t102167),(9,t102168)])
theorem t64150_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,3,6,0,0,2] [] [] t64150 = true := by
  dsimp only [t64150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102164_ok,t102165_ok,t102166_ok,t102167_ok,t102168_ok]
  decide +kernel
def t34290 : CertTree := (.conflictDup 5 7 9 11)
theorem t34290_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,3,6,0,8,2] [] [] t34290 = true := by
  decide +kernel
def t34289 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t34289_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,3,6,8,0,2] [] [] t34289 = true := by
  decide +kernel
def t34288 : CertTree := (.dual 9998 [(89,p 0x175cb4a05a4e2d2616929344718838c2),(268,p 0x175cb4a05a4e2d2612929134518828c2),(1964,p 0x2e992940b1c318818c2),(1161,p 0x5c94a42108)] [])
theorem t34288_ok : checkTreeNode 12 85 9 [1,4,0,0,8,7,3,6,0,0,2] [] [] t34288 = true := by
  decide +kernel
def t34287 : CertTree := (.advance 6 8 t64154)
theorem t34287_ok : checkTreeNode 12 85 9 [1,4,0,8,0,7,3,6,0,0,2] [] [] t34287 = true := by
  dsimp only [t34287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64154_ok]
  decide +kernel
def t34286 : CertTree := (.dual 2 [(1,p 0x174c94a06922106)] [])
theorem t34286_ok : checkTreeNode 12 85 9 [1,4,8,0,0,7,3,6,0,0,2] [] [] t34286 = true := by
  decide +kernel
def t34285 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t34285_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,3,6,0,0,2] [8] [] t34285 = true := by
  decide +kernel
def t34284 : CertTree := (.advance 6 8 t64153)
theorem t34284_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,3,6,0,8,2] [] [] t34284 = true := by
  dsimp only [t34284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64153_ok]
  decide +kernel
def t34283 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t34283_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,3,6,8,0,2] [] [] t34283 = true := by
  decide +kernel
def t34282 : CertTree := (.dual 9998 [(89,p 0x175cb4a05a4e2d2616929344718838c2),(268,p 0x175cb4a05a4e2d2612929134518828c2),(1964,p 0x2e992940b1c318818c2),(1161,p 0x5c94a42108)] [])
theorem t34282_ok : checkTreeNode 12 85 9 [1,4,0,0,7,8,3,6,0,0,2] [] [] t34282 = true := by
  decide +kernel
def t34281 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t34281_ok : checkTreeNode 12 85 9 [1,4,0,8,7,0,3,6,0,0,2] [] [] t34281 = true := by
  decide +kernel
def t34280 : CertTree := (.advance 6 8 t64152)
theorem t34280_ok : checkTreeNode 12 85 9 [1,4,8,0,7,0,3,6,0,0,2] [] [] t34280 = true := by
  dsimp only [t34280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64152_ok]
  decide +kernel
def t34279 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t34279_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,3,6,0,0,2] [8] [] t34279 = true := by
  decide +kernel
def t34278 : CertTree := (.advance 6 8 t64151)
theorem t34278_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,3,6,0,8,2] [] [] t34278 = true := by
  dsimp only [t34278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64151_ok]
  decide +kernel
def t34277 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t34277_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,3,6,8,0,2] [] [] t34277 = true := by
  decide +kernel
def t34276 : CertTree := (.advance 6 8 t64150)
theorem t34276_ok : checkTreeNode 12 85 9 [1,4,0,7,0,8,3,6,0,0,2] [] [] t34276 = true := by
  dsimp only [t34276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64150_ok]
  decide +kernel
def t34275 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t34275_ok : checkTreeNode 12 85 9 [1,4,0,7,8,0,3,6,0,0,2] [] [] t34275 = true := by
  decide +kernel
def t34274 : CertTree := (.dual 2 [(1,p 0x174c94a07962948)] [])
theorem t34274_ok : checkTreeNode 12 85 9 [1,4,8,7,0,0,3,6,0,0,2] [] [] t34274 = true := by
  decide +kernel
def t34273 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t34273_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,3,6,0,0,2] [8] [] t34273 = true := by
  decide +kernel
def t17276 : CertTree := (.conflictDup 6 8 9 11)
theorem t17276_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,3,6,0,7,2] [] [] t17276 = true := by
  decide +kernel
def t17275 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a39344d2c518828c2),(417,p 0x2e5a922d4816a39344d24418820c2)] [])
theorem t17275_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,3,6,7,0,2] [] [] t17275 = true := by
  decide +kernel
def t17274 : CertTree := (.branch false t34285 [(2,t34286),(3,t34287),(4,t34288),(8,t34289),(9,t34290)])
theorem t17274_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,3,6,0,0,2] [] [] t17274 = true := by
  dsimp only [t17274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34285_ok,t34286_ok,t34287_ok,t34288_ok,t34289_ok,t34290_ok]
  decide +kernel
def t17273 : CertTree := (.branch false t34279 [(2,t34280),(3,t34281),(5,t34282),(8,t34283),(9,t34284)])
theorem t17273_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,3,6,0,0,2] [] [] t17273 = true := by
  dsimp only [t17273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34279_ok,t34280_ok,t34281_ok,t34282_ok,t34283_ok,t34284_ok]
  decide +kernel
def t17272 : CertTree := (.branch false t34273 [(2,t34274),(4,t34275),(5,t34276),(8,t34277),(9,t34278)])
theorem t17272_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,3,6,0,0,2] [] [] t17272 = true := by
  dsimp only [t17272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34273_ok,t34274_ok,t34275_ok,t34276_ok,t34277_ok,t34278_ok]
  decide +kernel
def t17271 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c9a278a41852082902),(834,p 0x5c94a47962108),(833,p 0x5c94a46962108)] [])
theorem t17271_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,3,6,0,0,2] [] [] t17271 = true := by
  decide +kernel
def t17270 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t17270_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,3,6,0,0,2] [7] [] t17270 = true := by
  decide +kernel
def t8040 : CertTree := (.branch false t17270 [(2,t17271),(3,t17272),(4,t17273),(5,t17274),(8,t17275),(9,t17276)])
theorem t8040_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,3,6,0,0,2] [] [] t8040 = true := by
  dsimp only [t8040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17270_ok,t17271_ok,t17272_ok,t17273_ok,t17274_ok,t17275_ok,t17276_ok]
  decide +kernel
end Pure12L85
