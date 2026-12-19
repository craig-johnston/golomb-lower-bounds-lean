import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225851 : CertTree := (.conflictDup 0 4 7 9)
theorem t225851_ok : checkTreeNode 11 72 16 [1,2,9,7,14,8,5,15,4,6] [] [] t225851 = true := by
  decide +kernel
def t225850 : CertTree := (.dual 1 [] [])
theorem t225850_ok : checkTreeNode 11 72 16 [1,2,9,7,14,8,5,0,4,6] [15] [] t225850 = true := by
  decide +kernel
def t220405 : CertTree := (.conflictDup 0 3 7 10)
theorem t220405_ok : checkTreeNode 11 72 15 [1,2,14,6,7,11,10,5,4,8] [] [] t220405 = true := by
  decide +kernel
def t220404 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220404_ok : checkTreeNode 11 72 15 [1,2,0,6,7,11,10,5,4,8] [14] [] t220404 = true := by
  decide +kernel
def t220403 : CertTree := (.conflictDup 1 4 7 9)
theorem t220403_ok : checkTreeNode 11 72 15 [1,2,9,7,0,8,5,14,4,6] [] [] t220403 = true := by
  decide +kernel
def t220402 : CertTree := (.branch false t225850 [(7,t225851)])
theorem t220402_ok : checkTreeNode 11 72 15 [1,2,9,7,14,8,5,0,4,6] [] [] t220402 = true := by
  dsimp only [t220402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225850_ok,t225851_ok]
  decide +kernel
def t220401 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t220401_ok : checkTreeNode 11 72 15 [1,2,9,7,0,8,5,0,4,6] [14] [] t220401 = true := by
  decide +kernel
def t207858 : CertTree := (.conflictDup 0 3 7 10)
theorem t207858_ok : checkTreeNode 11 72 14 [1,2,13,6,8,10,12,5,4,7] [] [] t207858 = true := by
  decide +kernel
def t207857 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207857_ok : checkTreeNode 11 72 14 [1,2,0,6,8,10,12,5,4,7] [13] [] t207857 = true := by
  decide +kernel
def t207856 : CertTree := (.branch false t220404 [(2,t220405)])
theorem t207856_ok : checkTreeNode 11 72 14 [1,2,0,6,7,11,10,5,4,8] [] [] t207856 = true := by
  dsimp only [t207856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220404_ok,t220405_ok]
  decide +kernel
def t207855 : CertTree := (.conflictDup 4 6 6 10)
theorem t207855_ok : checkTreeNode 11 72 14 [1,2,0,8,13,9,5,7,4,6] [] [] t207855 = true := by
  decide +kernel
def t207854 : CertTree := (.conflictDup 0 3 6 9)
theorem t207854_ok : checkTreeNode 11 72 14 [1,2,13,8,0,9,5,7,4,6] [] [] t207854 = true := by
  decide +kernel
def t207853 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t207853_ok : checkTreeNode 11 72 14 [1,2,0,8,0,9,5,7,4,6] [13] [] t207853 = true := by
  decide +kernel
def t207852 : CertTree := (.conflictDup 2 4 7 9)
theorem t207852_ok : checkTreeNode 11 72 14 [1,2,9,8,7,0,5,13,4,6] [] [] t207852 = true := by
  decide +kernel
def t207851 : CertTree := (.conflictDup 0 4 4 6)
theorem t207851_ok : checkTreeNode 11 72 14 [1,2,9,8,7,13,5,0,4,6] [] [] t207851 = true := by
  decide +kernel
def t207850 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207850_ok : checkTreeNode 11 72 14 [1,2,9,8,7,0,5,0,4,6] [13] [] t207850 = true := by
  decide +kernel
def t207849 : CertTree := (.branch false t220401 [(4,t220402),(7,t220403)])
theorem t207849_ok : checkTreeNode 11 72 14 [1,2,9,7,0,8,5,0,4,6] [] [] t207849 = true := by
  dsimp only [t207849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220401_ok,t220402_ok,t220403_ok]
  decide +kernel
def t207848 : CertTree := (.conflictDup 1 4 6 8)
theorem t207848_ok : checkTreeNode 11 72 14 [1,2,9,7,8,0,5,13,4,6] [] [] t207848 = true := by
  decide +kernel
def t207847 : CertTree := (.conflictDup 1 4 5 7)
theorem t207847_ok : checkTreeNode 11 72 14 [1,2,9,7,8,13,5,0,4,6] [] [] t207847 = true := by
  decide +kernel
def t207846 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t207846_ok : checkTreeNode 11 72 14 [1,2,9,7,8,0,5,0,4,6] [13] [] t207846 = true := by
  decide +kernel
def t207845 : CertTree := (.conflictDup 5 7 7 10)
theorem t207845_ok : checkTreeNode 11 72 14 [1,2,0,9,7,13,5,6,4,8] [] [] t207845 = true := by
  decide +kernel
def t207844 : CertTree := (.conflictDup 1 3 6 9)
theorem t207844_ok : checkTreeNode 11 72 14 [1,2,13,9,7,0,5,6,4,8] [] [] t207844 = true := by
  decide +kernel
def t207843 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207843_ok : checkTreeNode 11 72 14 [1,2,0,9,7,0,5,6,4,8] [13] [] t207843 = true := by
  decide +kernel
def t207842 : CertTree := (.conflictDup 5 7 7 10)
theorem t207842_ok : checkTreeNode 11 72 14 [1,2,0,7,9,13,5,6,4,8] [] [] t207842 = true := by
  decide +kernel
def t207841 : CertTree := (.conflictDup 0 4 6 10)
theorem t207841_ok : checkTreeNode 11 72 14 [1,2,13,7,9,0,5,6,4,8] [] [] t207841 = true := by
  decide +kernel
def t207840 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207840_ok : checkTreeNode 11 72 14 [1,2,0,7,9,0,5,6,4,8] [13] [] t207840 = true := by
  decide +kernel
def t183815 : CertTree := (.conflictDup 3 5 5 7)
theorem t183815_ok : checkTreeNode 11 72 13 [1,2,0,6,12,10,8,5,4,7] [] [] t183815 = true := by
  decide +kernel
def t183814 : CertTree := (.conflictDup 2 4 5 7)
theorem t183814_ok : checkTreeNode 11 72 13 [1,2,12,6,0,10,8,5,4,7] [] [] t183814 = true := by
  decide +kernel
def t183813 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183813_ok : checkTreeNode 11 72 13 [1,2,0,6,0,10,8,5,4,7] [12] [] t183813 = true := by
  decide +kernel
def t183812 : CertTree := (.conflictDup 3 6 6 10)
theorem t183812_ok : checkTreeNode 11 72 13 [1,2,0,6,12,8,10,5,4,7] [] [] t183812 = true := by
  decide +kernel
def t183811 : CertTree := (.conflictDup 0 3 6 8)
theorem t183811_ok : checkTreeNode 11 72 13 [1,2,12,6,0,8,10,5,4,7] [] [] t183811 = true := by
  decide +kernel
def t183810 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183810_ok : checkTreeNode 11 72 13 [1,2,0,6,0,8,10,5,4,7] [12] [] t183810 = true := by
  decide +kernel
def t183809 : CertTree := (.conflictDup 3 6 6 10)
theorem t183809_ok : checkTreeNode 11 72 13 [1,2,0,6,8,12,10,5,4,7] [] [] t183809 = true := by
  decide +kernel
def t183808 : CertTree := (.conflictDup 2 5 6 10)
theorem t183808_ok : checkTreeNode 11 72 13 [1,2,12,6,8,0,10,5,4,7] [] [] t183808 = true := by
  decide +kernel
def t183807 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183807_ok : checkTreeNode 11 72 13 [1,2,0,6,8,0,10,5,4,7] [12] [] t183807 = true := by
  decide +kernel
def t183806 : CertTree := (.branch false t207857 [(2,t207858)])
theorem t183806_ok : checkTreeNode 11 72 13 [1,2,0,6,8,10,12,5,4,7] [] [] t183806 = true := by
  dsimp only [t183806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207857_ok,t207858_ok]
  decide +kernel
def t183805 : CertTree := (.conflictDup 2 4 4 6)
theorem t183805_ok : checkTreeNode 11 72 13 [1,2,12,6,8,10,0,5,4,7] [] [] t183805 = true := by
  decide +kernel
def t183804 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t183804_ok : checkTreeNode 11 72 13 [1,2,0,6,8,10,0,5,4,7] [12] [] t183804 = true := by
  decide +kernel
def t183803 : CertTree := (.advance 3 5 t207856)
theorem t183803_ok : checkTreeNode 11 72 13 [1,2,0,6,7,11,10,5,4,8] [] [] t183803 = true := by
  dsimp only [t183803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207856_ok]
  decide +kernel
def t183802 : CertTree := (.branch false t207853 [(2,t207854),(4,t207855)])
theorem t183802_ok : checkTreeNode 11 72 13 [1,2,0,8,0,9,5,7,4,6] [] [] t183802 = true := by
  dsimp only [t183802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207853_ok,t207854_ok,t207855_ok]
  decide +kernel
def t183801 : CertTree := (.branch false t207850 [(5,t207851),(7,t207852)])
theorem t183801_ok : checkTreeNode 11 72 13 [1,2,9,8,7,0,5,0,4,6] [] [] t183801 = true := by
  dsimp only [t183801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207850_ok,t207851_ok,t207852_ok]
  decide +kernel
def t183800 : CertTree := (.advance 5 7 t207849)
theorem t183800_ok : checkTreeNode 11 72 13 [1,2,9,7,0,8,5,0,4,6] [] [] t183800 = true := by
  dsimp only [t183800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207849_ok]
  decide +kernel
def t183799 : CertTree := (.branch false t207846 [(5,t207847),(7,t207848)])
theorem t183799_ok : checkTreeNode 11 72 13 [1,2,9,7,8,0,5,0,4,6] [] [] t183799 = true := by
  dsimp only [t183799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207846_ok,t207847_ok,t207848_ok]
  decide +kernel
def t183798 : CertTree := (.branch false t207843 [(2,t207844),(5,t207845)])
theorem t183798_ok : checkTreeNode 11 72 13 [1,2,0,9,7,0,5,6,4,8] [] [] t183798 = true := by
  dsimp only [t183798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207843_ok,t207844_ok,t207845_ok]
  decide +kernel
def t183797 : CertTree := (.branch false t207840 [(2,t207841),(5,t207842)])
theorem t183797_ok : checkTreeNode 11 72 13 [1,2,0,7,9,0,5,6,4,8] [] [] t183797 = true := by
  dsimp only [t183797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207840_ok,t207841_ok,t207842_ok]
  decide +kernel
def t151651 : CertTree := (.branch false t183813 [(2,t183814),(4,t183815)])
theorem t151651_ok : checkTreeNode 11 72 12 [1,2,0,6,0,10,8,5,4,7] [] [] t151651 = true := by
  dsimp only [t151651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183813_ok,t183814_ok,t183815_ok]
  decide +kernel
def t151650 : CertTree := (.branch false t183810 [(2,t183811),(4,t183812)])
theorem t151650_ok : checkTreeNode 11 72 12 [1,2,0,6,0,8,10,5,4,7] [] [] t151650 = true := by
  dsimp only [t151650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183810_ok,t183811_ok,t183812_ok]
  decide +kernel
def t151649 : CertTree := (.branch false t183807 [(2,t183808),(5,t183809)])
theorem t151649_ok : checkTreeNode 11 72 12 [1,2,0,6,8,0,10,5,4,7] [] [] t151649 = true := by
  dsimp only [t151649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183807_ok,t183808_ok,t183809_ok]
  decide +kernel
def t151648 : CertTree := (.branch false t183804 [(2,t183805),(6,t183806)])
theorem t151648_ok : checkTreeNode 11 72 12 [1,2,0,6,8,10,0,5,4,7] [] [] t151648 = true := by
  dsimp only [t151648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183804_ok,t183805_ok,t183806_ok]
  decide +kernel
def t151647 : CertTree := (.advance 8 10 t183803)
theorem t151647_ok : checkTreeNode 11 72 12 [1,2,0,6,7,11,10,5,4,8] [] [] t151647 = true := by
  dsimp only [t151647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183803_ok]
  decide +kernel
def t151646 : CertTree := (.conflictDup 2 4 7 10)
theorem t151646_ok : checkTreeNode 11 72 12 [1,2,11,6,7,0,10,5,4,8] [] [] t151646 = true := by
  decide +kernel
def t151645 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151645_ok : checkTreeNode 11 72 12 [1,2,0,6,7,0,10,5,4,8] [11] [] t151645 = true := by
  decide +kernel
def t151644 : CertTree := (.conflictDup 5 7 7 10)
theorem t151644_ok : checkTreeNode 11 72 12 [1,2,0,6,7,8,11,5,4,10] [] [] t151644 = true := by
  decide +kernel
def t151643 : CertTree := (.conflictDup 0 3 8 10)
theorem t151643_ok : checkTreeNode 11 72 12 [1,2,11,6,7,8,0,5,4,10] [] [] t151643 = true := by
  decide +kernel
def t151642 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t151642_ok : checkTreeNode 11 72 12 [1,2,0,6,7,8,0,5,4,10] [11] [] t151642 = true := by
  decide +kernel
def t151641 : CertTree := (.advance 6 8 t183802)
theorem t151641_ok : checkTreeNode 11 72 12 [1,2,0,8,0,9,5,7,4,6] [] [] t151641 = true := by
  dsimp only [t151641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183802_ok]
  decide +kernel
def t151640 : CertTree := (.conflictDup 3 5 7 10)
theorem t151640_ok : checkTreeNode 11 72 12 [1,2,0,11,8,7,5,9,4,6] [] [] t151640 = true := by
  decide +kernel
def t151639 : CertTree := (.conflictDup 1 3 7 9)
theorem t151639_ok : checkTreeNode 11 72 12 [1,2,11,0,8,7,5,9,4,6] [] [] t151639 = true := by
  decide +kernel
def t151638 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t151638_ok : checkTreeNode 11 72 12 [1,2,0,0,8,7,5,9,4,6] [11] [] t151638 = true := by
  decide +kernel
def t151637 : CertTree := (.conflictDup 4 6 7 9)
theorem t151637_ok : checkTreeNode 11 72 12 [1,2,0,9,8,7,5,11,4,6] [] [] t151637 = true := by
  decide +kernel
def t151636 : CertTree := (.conflictDup 2 4 4 7)
theorem t151636_ok : checkTreeNode 11 72 12 [1,2,11,9,8,7,5,0,4,6] [] [] t151636 = true := by
  decide +kernel
def t151635 : CertTree := (.dual 6 [(1,p 0x54941c420c24418820c2)] [])
theorem t151635_ok : checkTreeNode 11 72 12 [1,2,0,9,8,7,5,0,4,6] [11] [] t151635 = true := by
  decide +kernel
def t151634 : CertTree := (.conflictDup 3 5 7 10)
theorem t151634_ok : checkTreeNode 11 72 12 [1,2,0,8,11,7,5,9,4,6] [] [] t151634 = true := by
  decide +kernel
def t151633 : CertTree := (.conflictDup 2 4 7 10)
theorem t151633_ok : checkTreeNode 11 72 12 [1,2,11,8,0,7,5,9,4,6] [] [] t151633 = true := by
  decide +kernel
def t151632 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151632_ok : checkTreeNode 11 72 12 [1,2,0,8,0,7,5,9,4,6] [11] [] t151632 = true := by
  decide +kernel
def t151631 : CertTree := (.conflictDup 4 7 7 10)
theorem t151631_ok : checkTreeNode 11 72 12 [1,2,0,8,9,7,5,11,4,6] [] [] t151631 = true := by
  decide +kernel
def t151630 : CertTree := (.conflictDup 1 4 4 7)
theorem t151630_ok : checkTreeNode 11 72 12 [1,2,11,8,9,7,5,0,4,6] [] [] t151630 = true := by
  decide +kernel
def t151629 : CertTree := (.dual 6 [(1,p 0x54941c420c24418820c2)] [])
theorem t151629_ok : checkTreeNode 11 72 12 [1,2,0,8,9,7,5,0,4,6] [11] [] t151629 = true := by
  decide +kernel
def t151628 : CertTree := (.conflictDup 4 6 7 10)
theorem t151628_ok : checkTreeNode 11 72 12 [1,2,0,9,7,11,5,8,4,6] [] [] t151628 = true := by
  decide +kernel
def t151627 : CertTree := (.conflictDup 0 4 6 10)
theorem t151627_ok : checkTreeNode 11 72 12 [1,2,11,9,7,0,5,8,4,6] [] [] t151627 = true := by
  decide +kernel
def t151626 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151626_ok : checkTreeNode 11 72 12 [1,2,0,9,7,0,5,8,4,6] [11] [] t151626 = true := by
  decide +kernel
def t151625 : CertTree := (.conflictDup 4 6 7 9)
theorem t151625_ok : checkTreeNode 11 72 12 [1,2,0,9,7,8,5,11,4,6] [] [] t151625 = true := by
  decide +kernel
def t151624 : CertTree := (.conflictDup 1 3 5 7)
theorem t151624_ok : checkTreeNode 11 72 12 [1,2,11,9,7,8,5,0,4,6] [] [] t151624 = true := by
  decide +kernel
def t151623 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t151623_ok : checkTreeNode 11 72 12 [1,2,0,9,7,8,5,0,4,6] [11] [] t151623 = true := by
  decide +kernel
def t151622 : CertTree := (.conflictDup 4 6 6 9)
theorem t151622_ok : checkTreeNode 11 72 12 [1,2,0,8,7,11,5,9,4,6] [] [] t151622 = true := by
  decide +kernel
def t151621 : CertTree := (.conflictDup 2 4 7 10)
theorem t151621_ok : checkTreeNode 11 72 12 [1,2,11,8,7,0,5,9,4,6] [] [] t151621 = true := by
  decide +kernel
def t151620 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151620_ok : checkTreeNode 11 72 12 [1,2,0,8,7,0,5,9,4,6] [11] [] t151620 = true := by
  decide +kernel
def t151619 : CertTree := (.conflictDup 4 7 7 10)
theorem t151619_ok : checkTreeNode 11 72 12 [1,2,0,8,7,9,5,11,4,6] [] [] t151619 = true := by
  decide +kernel
def t151618 : CertTree := (.conflictDup 0 3 5 7)
theorem t151618_ok : checkTreeNode 11 72 12 [1,2,11,8,7,9,5,0,4,6] [] [] t151618 = true := by
  decide +kernel
def t151617 : CertTree := (.dual 9998 [(667,p 0x54a41c4a0c2c518820c2),(666,p 0x54a41c420c2c418820c2)] [])
theorem t151617_ok : checkTreeNode 11 72 12 [1,2,0,8,7,9,5,0,4,6] [11] [] t151617 = true := by
  decide +kernel
def t151616 : CertTree := (.advance 0 3 t183801)
theorem t151616_ok : checkTreeNode 11 72 12 [1,2,9,8,7,0,5,0,4,6] [] [] t151616 = true := by
  dsimp only [t151616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183801_ok]
  decide +kernel
def t151615 : CertTree := (.conflictDup 3 5 7 10)
theorem t151615_ok : checkTreeNode 11 72 12 [1,2,0,7,11,9,5,8,4,6] [] [] t151615 = true := by
  decide +kernel
def t151614 : CertTree := (.conflictDup 2 4 7 10)
theorem t151614_ok : checkTreeNode 11 72 12 [1,2,11,7,0,9,5,8,4,6] [] [] t151614 = true := by
  decide +kernel
def t151613 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151613_ok : checkTreeNode 11 72 12 [1,2,0,7,0,9,5,8,4,6] [11] [] t151613 = true := by
  decide +kernel
def t151612 : CertTree := (.conflictDup 3 5 5 7)
theorem t151612_ok : checkTreeNode 11 72 12 [1,2,0,7,9,11,5,8,4,6] [] [] t151612 = true := by
  decide +kernel
def t151611 : CertTree := (.conflictDup 2 4 7 10)
theorem t151611_ok : checkTreeNode 11 72 12 [1,2,11,7,9,0,5,8,4,6] [] [] t151611 = true := by
  decide +kernel
def t151610 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151610_ok : checkTreeNode 11 72 12 [1,2,0,7,9,0,5,8,4,6] [11] [] t151610 = true := by
  decide +kernel
def t151609 : CertTree := (.conflictDup 3 5 6 8)
theorem t151609_ok : checkTreeNode 11 72 12 [1,2,0,7,9,8,5,11,4,6] [] [] t151609 = true := by
  decide +kernel
def t151608 : CertTree := (.conflictDup 1 3 5 7)
theorem t151608_ok : checkTreeNode 11 72 12 [1,2,11,7,9,8,5,0,4,6] [] [] t151608 = true := by
  decide +kernel
def t151607 : CertTree := (.dual 6 [(1,p 0x54941c420c24418820c2)] [])
theorem t151607_ok : checkTreeNode 11 72 12 [1,2,0,7,9,8,5,0,4,6] [11] [] t151607 = true := by
  decide +kernel
def t151606 : CertTree := (.advance 0 3 t183800)
theorem t151606_ok : checkTreeNode 11 72 12 [1,2,9,7,0,8,5,0,4,6] [] [] t151606 = true := by
  dsimp only [t151606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183800_ok]
  decide +kernel
def t151605 : CertTree := (.conflictDup 4 6 7 10)
theorem t151605_ok : checkTreeNode 11 72 12 [1,2,0,7,8,11,5,9,4,6] [] [] t151605 = true := by
  decide +kernel
def t151604 : CertTree := (.conflictDup 1 3 7 9)
theorem t151604_ok : checkTreeNode 11 72 12 [1,2,11,7,8,0,5,9,4,6] [] [] t151604 = true := by
  decide +kernel
def t151603 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t151603_ok : checkTreeNode 11 72 12 [1,2,0,7,8,0,5,9,4,6] [11] [] t151603 = true := by
  decide +kernel
def t151602 : CertTree := (.conflictDup 3 5 7 9)
theorem t151602_ok : checkTreeNode 11 72 12 [1,2,0,7,8,9,5,11,4,6] [] [] t151602 = true := by
  decide +kernel
def t151601 : CertTree := (.conflictDup 0 3 5 7)
theorem t151601_ok : checkTreeNode 11 72 12 [1,2,11,7,8,9,5,0,4,6] [] [] t151601 = true := by
  decide +kernel
def t151600 : CertTree := (.dual 6 [(1,p 0x54941c420c24418820c2)] [])
theorem t151600_ok : checkTreeNode 11 72 12 [1,2,0,7,8,9,5,0,4,6] [11] [] t151600 = true := by
  decide +kernel
def t151599 : CertTree := (.advance 0 3 t183799)
theorem t151599_ok : checkTreeNode 11 72 12 [1,2,9,7,8,0,5,0,4,6] [] [] t151599 = true := by
  dsimp only [t151599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183799_ok]
  decide +kernel
def t151598 : CertTree := (.advance 8 10 t183798)
theorem t151598_ok : checkTreeNode 11 72 12 [1,2,0,9,7,0,5,6,4,8] [] [] t151598 = true := by
  dsimp only [t151598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183798_ok]
  decide +kernel
def t151597 : CertTree := (.advance 8 10 t183797)
theorem t151597_ok : checkTreeNode 11 72 12 [1,2,0,7,9,0,5,6,4,8] [] [] t151597 = true := by
  dsimp only [t151597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183797_ok]
  decide +kernel
def t113369 : CertTree := (.advance 8 10 t151651)
theorem t113369_ok : checkTreeNode 11 72 11 [1,2,0,6,0,10,8,5,4,7] [] [] t113369 = true := by
  dsimp only [t113369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151651_ok]
  decide +kernel
def t113368 : CertTree := (.conflictDup 3 5 7 10)
theorem t113368_ok : checkTreeNode 11 72 11 [1,2,0,6,10,0,8,5,4,7] [] [] t113368 = true := by
  decide +kernel
def t113367 : CertTree := (.conflictDup 2 4 7 10)
theorem t113367_ok : checkTreeNode 11 72 11 [1,2,10,6,0,0,8,5,4,7] [] [] t113367 = true := by
  decide +kernel
def t113366 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113366_ok : checkTreeNode 11 72 11 [1,2,0,6,0,0,8,5,4,7] [10] [] t113366 = true := by
  decide +kernel
def t113365 : CertTree := (.advance 8 10 t151650)
theorem t113365_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,10,5,4,7] [] [] t113365 = true := by
  dsimp only [t113365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151650_ok]
  decide +kernel
def t113364 : CertTree := (.conflictDup 3 5 7 10)
theorem t113364_ok : checkTreeNode 11 72 11 [1,2,0,6,10,8,0,5,4,7] [] [] t113364 = true := by
  decide +kernel
def t113363 : CertTree := (.conflictDup 2 4 7 10)
theorem t113363_ok : checkTreeNode 11 72 11 [1,2,10,6,0,8,0,5,4,7] [] [] t113363 = true := by
  decide +kernel
def t113362 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113362_ok : checkTreeNode 11 72 11 [1,2,0,6,0,8,0,5,4,7] [10] [] t113362 = true := by
  decide +kernel
def t113361 : CertTree := (.advance 8 10 t151649)
theorem t113361_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,10,5,4,7] [] [] t113361 = true := by
  dsimp only [t113361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151649_ok]
  decide +kernel
def t113360 : CertTree := (.advance 8 10 t151648)
theorem t113360_ok : checkTreeNode 11 72 11 [1,2,0,6,8,10,0,5,4,7] [] [] t113360 = true := by
  dsimp only [t113360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151648_ok]
  decide +kernel
def t113359 : CertTree := (.conflictDup 2 4 7 10)
theorem t113359_ok : checkTreeNode 11 72 11 [1,2,10,6,8,0,0,5,4,7] [] [] t113359 = true := by
  decide +kernel
def t113358 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113358_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,0,5,4,7] [10] [] t113358 = true := by
  decide +kernel
def t113357 : CertTree := (.conflictDup 3 5 8 10)
theorem t113357_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,7,5,4,10] [] [] t113357 = true := by
  decide +kernel
def t113356 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c34518828c2),(2,p 0xa94a48a520528e2c418820c2),(2,p 0x54a52452901c318818c2),(1,p 0x2a5292),(9,p 0x5294)] [])
theorem t113356_ok : checkTreeNode 11 72 11 [1,2,0,6,8,10,7,5,4,0] [] [] t113356 = true := by
  decide +kernel
def t113355 : CertTree := (.conflictDup 2 4 6 9)
theorem t113355_ok : checkTreeNode 11 72 11 [1,2,10,6,8,0,7,5,4,0] [] [] t113355 = true := by
  decide +kernel
def t113354 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t113354_ok : checkTreeNode 11 72 11 [1,2,0,6,8,0,7,5,4,0] [10] [] t113354 = true := by
  decide +kernel
def t113353 : CertTree := (.conflictDup 5 7 7 10)
theorem t113353_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,10,5,4,8] [] [] t113353 = true := by
  decide +kernel
def t113352 : CertTree := (.conflictDup 4 6 7 10)
theorem t113352_ok : checkTreeNode 11 72 11 [1,2,0,6,10,7,0,5,4,8] [] [] t113352 = true := by
  decide +kernel
def t113351 : CertTree := (.conflictDup 1 3 8 10)
theorem t113351_ok : checkTreeNode 11 72 11 [1,2,10,6,0,7,0,5,4,8] [] [] t113351 = true := by
  decide +kernel
def t113350 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113350_ok : checkTreeNode 11 72 11 [1,2,0,6,0,7,0,5,4,8] [10] [] t113350 = true := by
  decide +kernel
def t113349 : CertTree := (.conflictDup 3 5 8 10)
theorem t113349_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,0,5,4,10] [] [] t113349 = true := by
  decide +kernel
def t113348 : CertTree := (.conflictDup 4 6 6 8)
theorem t113348_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,10,5,4,0] [] [] t113348 = true := by
  decide +kernel
def t113347 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c8),(2,p 0x54a524529054839839ca),(2,p 0x2a529229481e39cc),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t113347_ok : checkTreeNode 11 72 11 [1,2,10,6,8,7,0,5,4,0] [] [] t113347 = true := by
  decide +kernel
def t113346 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t113346_ok : checkTreeNode 11 72 11 [1,2,0,6,8,7,0,5,4,0] [10] [] t113346 = true := by
  decide +kernel
def t113345 : CertTree := (.branch false t151645 [(2,t151646),(5,t151647)])
theorem t113345_ok : checkTreeNode 11 72 11 [1,2,0,6,7,0,10,5,4,8] [] [] t113345 = true := by
  dsimp only [t113345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151645_ok,t151646_ok,t151647_ok]
  decide +kernel
def t113344 : CertTree := (.conflictDup 4 6 7 10)
theorem t113344_ok : checkTreeNode 11 72 11 [1,2,0,6,7,10,0,5,4,8] [] [] t113344 = true := by
  decide +kernel
def t113343 : CertTree := (.conflictDup 1 3 8 10)
theorem t113343_ok : checkTreeNode 11 72 11 [1,2,10,6,7,0,0,5,4,8] [] [] t113343 = true := by
  decide +kernel
def t113342 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t113342_ok : checkTreeNode 11 72 11 [1,2,0,6,7,0,0,5,4,8] [10] [] t113342 = true := by
  decide +kernel
def t113341 : CertTree := (.branch false t151642 [(2,t151643),(6,t151644)])
theorem t113341_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,0,5,4,10] [] [] t113341 = true := by
  dsimp only [t113341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151642_ok,t151643_ok,t151644_ok]
  decide +kernel
def t113340 : CertTree := (.conflictDup 4 6 6 8)
theorem t113340_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,10,5,4,0] [] [] t113340 = true := by
  decide +kernel
def t113339 : CertTree := (.conflictDup 0 3 3 5)
theorem t113339_ok : checkTreeNode 11 72 11 [1,2,10,6,7,8,0,5,4,0] [] [] t113339 = true := by
  decide +kernel
def t113338 : CertTree := (.dual 30 [(1,p 0xa94a48a520a94730839439c834518828c2),(2,p 0x54a524529054839839ca2c418820c2),(2,p 0x2a529229481e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t113338_ok : checkTreeNode 11 72 11 [1,2,0,6,7,8,0,5,4,0] [10] [] t113338 = true := by
  decide +kernel
def t113337 : CertTree := (.advance 7 9 t151641)
theorem t113337_ok : checkTreeNode 11 72 11 [1,2,0,8,0,9,5,7,4,6] [] [] t113337 = true := by
  dsimp only [t113337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151641_ok]
  decide +kernel
def t113336 : CertTree := (.branch false t151638 [(2,t151639),(3,t151640)])
theorem t113336_ok : checkTreeNode 11 72 11 [1,2,0,0,8,7,5,9,4,6] [] [] t113336 = true := by
  dsimp only [t113336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151638_ok,t151639_ok,t151640_ok]
  decide +kernel
def t113335 : CertTree := (.branch false t151635 [(2,t151636),(7,t151637)])
theorem t113335_ok : checkTreeNode 11 72 11 [1,2,0,9,8,7,5,0,4,6] [] [] t113335 = true := by
  dsimp only [t113335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151635_ok,t151636_ok,t151637_ok]
  decide +kernel
def t113334 : CertTree := (.branch false t151632 [(2,t151633),(4,t151634)])
theorem t113334_ok : checkTreeNode 11 72 11 [1,2,0,8,0,7,5,9,4,6] [] [] t113334 = true := by
  dsimp only [t113334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151632_ok,t151633_ok,t151634_ok]
  decide +kernel
def t113333 : CertTree := (.branch false t151629 [(2,t151630),(7,t151631)])
theorem t113333_ok : checkTreeNode 11 72 11 [1,2,0,8,9,7,5,0,4,6] [] [] t113333 = true := by
  dsimp only [t113333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151629_ok,t151630_ok,t151631_ok]
  decide +kernel
def t113332 : CertTree := (.branch false t151626 [(2,t151627),(5,t151628)])
theorem t113332_ok : checkTreeNode 11 72 11 [1,2,0,9,7,0,5,8,4,6] [] [] t113332 = true := by
  dsimp only [t113332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151626_ok,t151627_ok,t151628_ok]
  decide +kernel
def t113331 : CertTree := (.branch false t151623 [(2,t151624),(7,t151625)])
theorem t113331_ok : checkTreeNode 11 72 11 [1,2,0,9,7,8,5,0,4,6] [] [] t113331 = true := by
  dsimp only [t113331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151623_ok,t151624_ok,t151625_ok]
  decide +kernel
def t113330 : CertTree := (.branch false t151620 [(2,t151621),(5,t151622)])
theorem t113330_ok : checkTreeNode 11 72 11 [1,2,0,8,7,0,5,9,4,6] [] [] t113330 = true := by
  dsimp only [t113330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151620_ok,t151621_ok,t151622_ok]
  decide +kernel
def t113329 : CertTree := (.branch false t151617 [(2,t151618),(7,t151619)])
theorem t113329_ok : checkTreeNode 11 72 11 [1,2,0,8,7,9,5,0,4,6] [] [] t113329 = true := by
  dsimp only [t113329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151617_ok,t151618_ok,t151619_ok]
  decide +kernel
def t113328 : CertTree := (.advance 1 3 t151616)
theorem t113328_ok : checkTreeNode 11 72 11 [1,2,9,8,7,0,5,0,4,6] [] [] t113328 = true := by
  dsimp only [t113328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151616_ok]
  decide +kernel
def t113327 : CertTree := (.branch false t151613 [(2,t151614),(4,t151615)])
theorem t113327_ok : checkTreeNode 11 72 11 [1,2,0,7,0,9,5,8,4,6] [] [] t113327 = true := by
  dsimp only [t113327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151613_ok,t151614_ok,t151615_ok]
  decide +kernel
def t113326 : CertTree := (.branch false t151610 [(2,t151611),(5,t151612)])
theorem t113326_ok : checkTreeNode 11 72 11 [1,2,0,7,9,0,5,8,4,6] [] [] t113326 = true := by
  dsimp only [t113326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151610_ok,t151611_ok,t151612_ok]
  decide +kernel
def t113325 : CertTree := (.branch false t151607 [(2,t151608),(7,t151609)])
theorem t113325_ok : checkTreeNode 11 72 11 [1,2,0,7,9,8,5,0,4,6] [] [] t113325 = true := by
  dsimp only [t113325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151607_ok,t151608_ok,t151609_ok]
  decide +kernel
def t113324 : CertTree := (.advance 1 3 t151606)
theorem t113324_ok : checkTreeNode 11 72 11 [1,2,9,7,0,8,5,0,4,6] [] [] t113324 = true := by
  dsimp only [t113324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151606_ok]
  decide +kernel
def t113323 : CertTree := (.branch false t151603 [(2,t151604),(5,t151605)])
theorem t113323_ok : checkTreeNode 11 72 11 [1,2,0,7,8,0,5,9,4,6] [] [] t113323 = true := by
  dsimp only [t113323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151603_ok,t151604_ok,t151605_ok]
  decide +kernel
def t113322 : CertTree := (.branch false t151600 [(2,t151601),(7,t151602)])
theorem t113322_ok : checkTreeNode 11 72 11 [1,2,0,7,8,9,5,0,4,6] [] [] t113322 = true := by
  dsimp only [t113322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151600_ok,t151601_ok,t151602_ok]
  decide +kernel
def t113321 : CertTree := (.advance 1 3 t151599)
theorem t113321_ok : checkTreeNode 11 72 11 [1,2,9,7,8,0,5,0,4,6] [] [] t113321 = true := by
  dsimp only [t113321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151599_ok]
  decide +kernel
def t113320 : CertTree := (.advance 6 8 t151598)
theorem t113320_ok : checkTreeNode 11 72 11 [1,2,0,9,7,0,5,6,4,8] [] [] t113320 = true := by
  dsimp only [t113320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151598_ok]
  decide +kernel
def t113319 : CertTree := (.advance 6 8 t151597)
theorem t113319_ok : checkTreeNode 11 72 11 [1,2,0,7,9,0,5,6,4,8] [] [] t113319 = true := by
  dsimp only [t113319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151597_ok]
  decide +kernel
def t74532 : CertTree := (.branch false t113366 [(2,t113367),(4,t113368),(5,t113369)])
theorem t74532_ok : checkTreeNode 11 72 10 [1,2,0,6,0,0,8,5,4,7] [] [] t74532 = true := by
  dsimp only [t74532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113366_ok,t113367_ok,t113368_ok,t113369_ok]
  decide +kernel
def t74531 : CertTree := (.branch false t113362 [(2,t113363),(4,t113364),(6,t113365)])
theorem t74531_ok : checkTreeNode 11 72 10 [1,2,0,6,0,8,0,5,4,7] [] [] t74531 = true := by
  dsimp only [t74531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113362_ok,t113363_ok,t113364_ok,t113365_ok]
  decide +kernel
def t74530 : CertTree := (.branch false t113358 [(2,t113359),(5,t113360),(6,t113361)])
theorem t74530_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,0,5,4,7] [] [] t74530 = true := by
  dsimp only [t74530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113358_ok,t113359_ok,t113360_ok,t113361_ok]
  decide +kernel
def t74529 : CertTree := (.branch false t113354 [(2,t113355),(5,t113356),(9,t113357)])
theorem t74529_ok : checkTreeNode 11 72 10 [1,2,0,6,8,0,7,5,4,0] [] [] t74529 = true := by
  dsimp only [t74529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113354_ok,t113355_ok,t113356_ok,t113357_ok]
  decide +kernel
def t74528 : CertTree := (.branch false t113350 [(2,t113351),(4,t113352),(6,t113353)])
theorem t74528_ok : checkTreeNode 11 72 10 [1,2,0,6,0,7,0,5,4,8] [] [] t74528 = true := by
  dsimp only [t74528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113350_ok,t113351_ok,t113352_ok,t113353_ok]
  decide +kernel
def t74527 : CertTree := (.branch false t113346 [(2,t113347),(6,t113348),(9,t113349)])
theorem t74527_ok : checkTreeNode 11 72 10 [1,2,0,6,8,7,0,5,4,0] [] [] t74527 = true := by
  dsimp only [t74527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113346_ok,t113347_ok,t113348_ok,t113349_ok]
  decide +kernel
def t74526 : CertTree := (.branch false t113342 [(2,t113343),(5,t113344),(6,t113345)])
theorem t74526_ok : checkTreeNode 11 72 10 [1,2,0,6,7,0,0,5,4,8] [] [] t74526 = true := by
  dsimp only [t74526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113342_ok,t113343_ok,t113344_ok,t113345_ok]
  decide +kernel
def t74525 : CertTree := (.branch false t113338 [(2,t113339),(6,t113340),(9,t113341)])
theorem t74525_ok : checkTreeNode 11 72 10 [1,2,0,6,7,8,0,5,4,0] [] [] t74525 = true := by
  dsimp only [t74525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113338_ok,t113339_ok,t113340_ok,t113341_ok]
  decide +kernel
def t74524 : CertTree := (.conflictDup 4 6 7 10)
theorem t74524_ok : checkTreeNode 11 72 10 [1,2,0,0,8,9,5,7,4,6] [] [] t74524 = true := by
  decide +kernel
def t74523 : CertTree := (.conflictDup 3 5 7 10)
theorem t74523_ok : checkTreeNode 11 72 10 [1,2,0,9,8,0,5,7,4,6] [] [] t74523 = true := by
  decide +kernel
def t74522 : CertTree := (.conflictDup 1 3 7 9)
theorem t74522_ok : checkTreeNode 11 72 10 [1,2,9,0,8,0,5,7,4,6] [] [] t74522 = true := by
  decide +kernel
def t74521 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74521_ok : checkTreeNode 11 72 10 [1,2,0,0,8,0,5,7,4,6] [9] [] t74521 = true := by
  decide +kernel
def t74520 : CertTree := (.advance 8 10 t113337)
theorem t74520_ok : checkTreeNode 11 72 10 [1,2,0,8,0,9,5,7,4,6] [] [] t74520 = true := by
  dsimp only [t74520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113337_ok]
  decide +kernel
def t74519 : CertTree := (.conflictDup 3 5 7 10)
theorem t74519_ok : checkTreeNode 11 72 10 [1,2,0,8,9,0,5,7,4,6] [] [] t74519 = true := by
  decide +kernel
def t74518 : CertTree := (.conflictDup 2 4 7 10)
theorem t74518_ok : checkTreeNode 11 72 10 [1,2,9,8,0,0,5,7,4,6] [] [] t74518 = true := by
  decide +kernel
def t74517 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74517_ok : checkTreeNode 11 72 10 [1,2,0,8,0,0,5,7,4,6] [9] [] t74517 = true := by
  decide +kernel
def t74516 : CertTree := (.advance 8 10 t113336)
theorem t74516_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,5,9,4,6] [] [] t74516 = true := by
  dsimp only [t74516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113336_ok]
  decide +kernel
def t74515 : CertTree := (.advance 8 10 t113335)
theorem t74515_ok : checkTreeNode 11 72 10 [1,2,0,9,8,7,5,0,4,6] [] [] t74515 = true := by
  dsimp only [t74515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113335_ok]
  decide +kernel
def t74514 : CertTree := (.conflictDup 0 3 5 7)
theorem t74514_ok : checkTreeNode 11 72 10 [1,2,9,0,8,7,5,0,4,6] [] [] t74514 = true := by
  decide +kernel
def t74513 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t74513_ok : checkTreeNode 11 72 10 [1,2,0,0,8,7,5,0,4,6] [9] [] t74513 = true := by
  decide +kernel
def t74512 : CertTree := (.advance 8 10 t113334)
theorem t74512_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,5,9,4,6] [] [] t74512 = true := by
  dsimp only [t74512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113334_ok]
  decide +kernel
def t74511 : CertTree := (.advance 8 10 t113333)
theorem t74511_ok : checkTreeNode 11 72 10 [1,2,0,8,9,7,5,0,4,6] [] [] t74511 = true := by
  dsimp only [t74511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113333_ok]
  decide +kernel
def t74510 : CertTree := (.conflictDup 0 3 5 7)
theorem t74510_ok : checkTreeNode 11 72 10 [1,2,9,8,0,7,5,0,4,6] [] [] t74510 = true := by
  decide +kernel
def t74509 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t74509_ok : checkTreeNode 11 72 10 [1,2,0,8,0,7,5,0,4,6] [9] [] t74509 = true := by
  decide +kernel
def t74508 : CertTree := (.dual 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] [])
theorem t74508_ok : checkTreeNode 11 72 10 [1,2,0,0,7,9,5,8,4,6] [] [] t74508 = true := by
  decide +kernel
def t74507 : CertTree := (.advance 8 10 t113332)
theorem t74507_ok : checkTreeNode 11 72 10 [1,2,0,9,7,0,5,8,4,6] [] [] t74507 = true := by
  dsimp only [t74507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113332_ok]
  decide +kernel
def t74506 : CertTree := (.conflictDup 0 3 7 9)
theorem t74506_ok : checkTreeNode 11 72 10 [1,2,9,0,7,0,5,8,4,6] [] [] t74506 = true := by
  decide +kernel
def t74505 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74505_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,5,8,4,6] [9] [] t74505 = true := by
  decide +kernel
def t74504 : CertTree := (.conflictDup 5 7 7 9)
theorem t74504_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,5,9,4,6] [] [] t74504 = true := by
  decide +kernel
def t74503 : CertTree := (.advance 8 10 t113331)
theorem t74503_ok : checkTreeNode 11 72 10 [1,2,0,9,7,8,5,0,4,6] [] [] t74503 = true := by
  dsimp only [t74503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113331_ok]
  decide +kernel
def t74502 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t74502_ok : checkTreeNode 11 72 10 [1,2,9,0,7,8,5,0,4,6] [] [] t74502 = true := by
  decide +kernel
def t74501 : CertTree := (.dual 10000 [(833,p 0x2a520e210610828f2c518828c2),(834,p 0xa90838b1c318818c2)] [])
theorem t74501_ok : checkTreeNode 11 72 10 [1,2,0,0,7,8,5,0,4,6] [9] [] t74501 = true := by
  decide +kernel
def t74500 : CertTree := (.advance 8 10 t113330)
theorem t74500_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,5,9,4,6] [] [] t74500 = true := by
  dsimp only [t74500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113330_ok]
  decide +kernel
def t74499 : CertTree := (.advance 8 10 t113329)
theorem t74499_ok : checkTreeNode 11 72 10 [1,2,0,8,7,9,5,0,4,6] [] [] t74499 = true := by
  dsimp only [t74499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113329_ok]
  decide +kernel
def t74498 : CertTree := (.advance 8 10 t113328)
theorem t74498_ok : checkTreeNode 11 72 10 [1,2,9,8,7,0,5,0,4,6] [] [] t74498 = true := by
  dsimp only [t74498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113328_ok]
  decide +kernel
def t74497 : CertTree := (.dual 10000 [(833,p 0x2a520e44831439882c518828c2),(834,p 0x1521071e398a1c318818c2)] [])
theorem t74497_ok : checkTreeNode 11 72 10 [1,2,0,8,7,0,5,0,4,6] [9] [] t74497 = true := by
  decide +kernel
def t74496 : CertTree := (.advance 8 10 t113327)
theorem t74496_ok : checkTreeNode 11 72 10 [1,2,0,7,0,9,5,8,4,6] [] [] t74496 = true := by
  dsimp only [t74496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113327_ok]
  decide +kernel
def t74495 : CertTree := (.advance 8 10 t113326)
theorem t74495_ok : checkTreeNode 11 72 10 [1,2,0,7,9,0,5,8,4,6] [] [] t74495 = true := by
  dsimp only [t74495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113326_ok]
  decide +kernel
def t74494 : CertTree := (.conflictDup 1 4 7 10)
theorem t74494_ok : checkTreeNode 11 72 10 [1,2,9,7,0,0,5,8,4,6] [] [] t74494 = true := by
  decide +kernel
def t74493 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74493_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,5,8,4,6] [9] [] t74493 = true := by
  decide +kernel
def t74492 : CertTree := (.conflictDup 5 7 7 9)
theorem t74492_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,5,9,4,6] [] [] t74492 = true := by
  decide +kernel
def t74491 : CertTree := (.advance 8 10 t113325)
theorem t74491_ok : checkTreeNode 11 72 10 [1,2,0,7,9,8,5,0,4,6] [] [] t74491 = true := by
  dsimp only [t74491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113325_ok]
  decide +kernel
def t74490 : CertTree := (.advance 8 10 t113324)
theorem t74490_ok : checkTreeNode 11 72 10 [1,2,9,7,0,8,5,0,4,6] [] [] t74490 = true := by
  dsimp only [t74490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113324_ok]
  decide +kernel
def t74489 : CertTree := (.dual 10003 [(476,p 0x2a4a0e25061e394834518820c2),(953,p 0x2a4a0e25061e394824418820c2)] [])
theorem t74489_ok : checkTreeNode 11 72 10 [1,2,0,7,0,8,5,0,4,6] [9] [] t74489 = true := by
  decide +kernel
def t74488 : CertTree := (.advance 8 10 t113323)
theorem t74488_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,5,9,4,6] [] [] t74488 = true := by
  dsimp only [t74488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113323_ok]
  decide +kernel
def t74487 : CertTree := (.advance 8 10 t113322)
theorem t74487_ok : checkTreeNode 11 72 10 [1,2,0,7,8,9,5,0,4,6] [] [] t74487 = true := by
  dsimp only [t74487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113322_ok]
  decide +kernel
def t74486 : CertTree := (.advance 8 10 t113321)
theorem t74486_ok : checkTreeNode 11 72 10 [1,2,9,7,8,0,5,0,4,6] [] [] t74486 = true := by
  dsimp only [t74486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113321_ok]
  decide +kernel
def t74485 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t74485_ok : checkTreeNode 11 72 10 [1,2,0,7,8,0,5,0,4,6] [9] [] t74485 = true := by
  decide +kernel
def t74484 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t74484_ok : checkTreeNode 11 72 10 [1,2,0,0,7,9,5,6,4,8] [] [] t74484 = true := by
  decide +kernel
def t74483 : CertTree := (.advance 7 9 t113320)
theorem t74483_ok : checkTreeNode 11 72 10 [1,2,0,9,7,0,5,6,4,8] [] [] t74483 = true := by
  dsimp only [t74483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113320_ok]
  decide +kernel
def t74482 : CertTree := (.conflictDup 0 3 8 10)
theorem t74482_ok : checkTreeNode 11 72 10 [1,2,9,0,7,0,5,6,4,8] [] [] t74482 = true := by
  decide +kernel
def t74481 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74481_ok : checkTreeNode 11 72 10 [1,2,0,0,7,0,5,6,4,8] [9] [] t74481 = true := by
  decide +kernel
def t74480 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t74480_ok : checkTreeNode 11 72 10 [1,2,0,7,0,9,5,6,4,8] [] [] t74480 = true := by
  decide +kernel
def t74479 : CertTree := (.advance 7 9 t113319)
theorem t74479_ok : checkTreeNode 11 72 10 [1,2,0,7,9,0,5,6,4,8] [] [] t74479 = true := by
  dsimp only [t74479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113319_ok]
  decide +kernel
def t74478 : CertTree := (.conflictDup 0 3 8 10)
theorem t74478_ok : checkTreeNode 11 72 10 [1,2,9,7,0,0,5,6,4,8] [] [] t74478 = true := by
  decide +kernel
def t74477 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74477_ok : checkTreeNode 11 72 10 [1,2,0,7,0,0,5,6,4,8] [9] [] t74477 = true := by
  decide +kernel
def t41843 : CertTree := (.advance 7 9 t74532)
theorem t41843_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,8,5,4,7] [] [] t41843 = true := by
  dsimp only [t41843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74532_ok]
  decide +kernel
def t41842 : CertTree := (.advance 7 9 t74531)
theorem t41842_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,0,5,4,7] [] [] t41842 = true := by
  dsimp only [t41842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74531_ok]
  decide +kernel
def t41841 : CertTree := (.advance 7 9 t74530)
theorem t41841_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,0,5,4,7] [] [] t41841 = true := by
  dsimp only [t41841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74530_ok]
  decide +kernel
def t41840 : CertTree := (.conflictDup 0 3 8 10)
theorem t41840_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,0,5,4,7] [] [] t41840 = true := by
  decide +kernel
def t41839 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t41839_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,0,5,4,7] [8] [] t41839 = true := by
  decide +kernel
def t41838 : CertTree := (.conflictDup 6 8 8 10)
theorem t41838_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,7,5,4,8] [] [] t41838 = true := by
  decide +kernel
def t41837 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t41837_ok : checkTreeNode 11 72 9 [1,2,0,6,0,8,7,5,4,0] [] [] t41837 = true := by
  decide +kernel
def t41836 : CertTree := (.advance 7 9 t74529)
theorem t41836_ok : checkTreeNode 11 72 9 [1,2,0,6,8,0,7,5,4,0] [] [] t41836 = true := by
  dsimp only [t41836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74529_ok]
  decide +kernel
def t41835 : CertTree := (.conflictDup 1 4 6 9)
theorem t41835_ok : checkTreeNode 11 72 9 [1,2,8,6,0,0,7,5,4,0] [] [] t41835 = true := by
  decide +kernel
def t41834 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t41834_ok : checkTreeNode 11 72 9 [1,2,0,6,0,0,7,5,4,0] [8] [] t41834 = true := by
  decide +kernel
def t41833 : CertTree := (.advance 7 9 t74528)
theorem t41833_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,0,5,4,8] [] [] t41833 = true := by
  dsimp only [t41833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74528_ok]
  decide +kernel
def t41832 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t41832_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,8,5,4,0] [] [] t41832 = true := by
  decide +kernel
def t41831 : CertTree := (.advance 7 9 t74527)
theorem t41831_ok : checkTreeNode 11 72 9 [1,2,0,6,8,7,0,5,4,0] [] [] t41831 = true := by
  dsimp only [t41831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74527_ok]
  decide +kernel
def t41830 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41830_ok : checkTreeNode 11 72 9 [1,2,8,6,0,7,0,5,4,0] [] [] t41830 = true := by
  decide +kernel
def t41829 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t41829_ok : checkTreeNode 11 72 9 [1,2,0,6,0,7,0,5,4,0] [8] [] t41829 = true := by
  decide +kernel
def t41828 : CertTree := (.advance 7 9 t74526)
theorem t41828_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,0,5,4,8] [] [] t41828 = true := by
  dsimp only [t41828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74526_ok]
  decide +kernel
def t41827 : CertTree := (.conflictDup 3 5 6 8)
theorem t41827_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,8,5,4,0] [] [] t41827 = true := by
  decide +kernel
def t41826 : CertTree := (.advance 7 9 t74525)
theorem t41826_ok : checkTreeNode 11 72 9 [1,2,0,6,7,8,0,5,4,0] [] [] t41826 = true := by
  dsimp only [t41826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74525_ok]
  decide +kernel
def t41825 : CertTree := (.dual 30 [(1,p 0x2a529229482aa9062873103186),(2,p 0x15294914a4154473143188),(2,p 0xa94a48a52079e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t41825_ok : checkTreeNode 11 72 9 [1,2,8,6,7,0,0,5,4,0] [] [] t41825 = true := by
  decide +kernel
def t41824 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t41824_ok : checkTreeNode 11 72 9 [1,2,0,6,7,0,0,5,4,0] [8] [] t41824 = true := by
  decide +kernel
def t41823 : CertTree := (.dual 3 [(1,p 0x34b1c318818c2)] [])
theorem t41823_ok : checkTreeNode 11 72 9 [1,2,0,0,0,8,5,7,4,6] [] [] t41823 = true := by
  decide +kernel
def t41822 : CertTree := (.branch false t74521 [(2,t74522),(3,t74523),(5,t74524)])
theorem t41822_ok : checkTreeNode 11 72 9 [1,2,0,0,8,0,5,7,4,6] [] [] t41822 = true := by
  dsimp only [t41822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74521_ok,t74522_ok,t74523_ok,t74524_ok]
  decide +kernel
def t41821 : CertTree := (.branch false t74517 [(2,t74518),(4,t74519),(5,t74520)])
theorem t41821_ok : checkTreeNode 11 72 9 [1,2,0,8,0,0,5,7,4,6] [] [] t41821 = true := by
  dsimp only [t41821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74517_ok,t74518_ok,t74519_ok,t74520_ok]
  decide +kernel
def t41820 : CertTree := (.conflictDup 1 3 8 10)
theorem t41820_ok : checkTreeNode 11 72 9 [1,2,8,0,0,0,5,7,4,6] [] [] t41820 = true := by
  decide +kernel
def t41819 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t41819_ok : checkTreeNode 11 72 9 [1,2,0,0,0,0,5,7,4,6] [8] [] t41819 = true := by
  decide +kernel
def t41818 : CertTree := (.conflictDup 5 7 7 9)
theorem t41818_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,5,8,4,6] [] [] t41818 = true := by
  decide +kernel
def t41817 : CertTree := (.branch false t74513 [(2,t74514),(3,t74515),(7,t74516)])
theorem t41817_ok : checkTreeNode 11 72 9 [1,2,0,0,8,7,5,0,4,6] [] [] t41817 = true := by
  dsimp only [t41817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74513_ok,t74514_ok,t74515_ok,t74516_ok]
  decide +kernel
def t41816 : CertTree := (.branch false t74509 [(2,t74510),(4,t74511),(7,t74512)])
theorem t41816_ok : checkTreeNode 11 72 9 [1,2,0,8,0,7,5,0,4,6] [] [] t41816 = true := by
  dsimp only [t41816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74509_ok,t74510_ok,t74511_ok,t74512_ok]
  decide +kernel
def t41815 : CertTree := (.conflictDup 1 3 8 10)
theorem t41815_ok : checkTreeNode 11 72 9 [1,2,8,0,0,7,5,0,4,6] [] [] t41815 = true := by
  decide +kernel
def t41814 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t41814_ok : checkTreeNode 11 72 9 [1,2,0,0,0,7,5,0,4,6] [8] [] t41814 = true := by
  decide +kernel
def t41813 : CertTree := (.branch false t74505 [(2,t74506),(3,t74507),(5,t74508)])
theorem t41813_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,5,8,4,6] [] [] t41813 = true := by
  dsimp only [t41813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74505_ok,t74506_ok,t74507_ok,t74508_ok]
  decide +kernel
def t41812 : CertTree := (.branch false t74501 [(2,t74502),(3,t74503),(7,t74504)])
theorem t41812_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,5,0,4,6] [] [] t41812 = true := by
  dsimp only [t41812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74501_ok,t74502_ok,t74503_ok,t74504_ok]
  decide +kernel
def t41811 : CertTree := (.branch false t74497 [(2,t74498),(5,t74499),(7,t74500)])
theorem t41811_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,5,0,4,6] [] [] t41811 = true := by
  dsimp only [t41811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74497_ok,t74498_ok,t74499_ok,t74500_ok]
  decide +kernel
def t41810 : CertTree := (.conflictDup 1 3 8 10)
theorem t41810_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,5,0,4,6] [] [] t41810 = true := by
  decide +kernel
def t41809 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t41809_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,5,0,4,6] [8] [] t41809 = true := by
  decide +kernel
def t41808 : CertTree := (.branch false t74493 [(2,t74494),(4,t74495),(5,t74496)])
theorem t41808_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,5,8,4,6] [] [] t41808 = true := by
  dsimp only [t41808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74493_ok,t74494_ok,t74495_ok,t74496_ok]
  decide +kernel
def t41807 : CertTree := (.branch false t74489 [(2,t74490),(4,t74491),(7,t74492)])
theorem t41807_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,5,0,4,6] [] [] t41807 = true := by
  dsimp only [t41807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74489_ok,t74490_ok,t74491_ok,t74492_ok]
  decide +kernel
def t41806 : CertTree := (.branch false t74485 [(2,t74486),(5,t74487),(7,t74488)])
theorem t41806_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,5,0,4,6] [] [] t41806 = true := by
  dsimp only [t41806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74485_ok,t74486_ok,t74487_ok,t74488_ok]
  decide +kernel
def t41805 : CertTree := (.conflictDup 1 3 8 10)
theorem t41805_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,5,0,4,6] [] [] t41805 = true := by
  decide +kernel
def t41804 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t41804_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,5,0,4,6] [8] [] t41804 = true := by
  decide +kernel
def t41803 : CertTree := (.branch false t74481 [(2,t74482),(3,t74483),(5,t74484)])
theorem t41803_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,5,6,4,8] [] [] t41803 = true := by
  dsimp only [t41803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74481_ok,t74482_ok,t74483_ok,t74484_ok]
  decide +kernel
def t41802 : CertTree := (.conflictDup 4 6 6 9)
theorem t41802_ok : checkTreeNode 11 72 9 [1,2,0,0,7,8,5,6,4,0] [] [] t41802 = true := by
  decide +kernel
def t41801 : CertTree := (.conflictDup 3 5 6 9)
theorem t41801_ok : checkTreeNode 11 72 9 [1,2,0,8,7,0,5,6,4,0] [] [] t41801 = true := by
  decide +kernel
def t41800 : CertTree := (.conflictDup 1 3 7 9)
theorem t41800_ok : checkTreeNode 11 72 9 [1,2,8,0,7,0,5,6,4,0] [] [] t41800 = true := by
  decide +kernel
def t41799 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t41799_ok : checkTreeNode 11 72 9 [1,2,0,0,7,0,5,6,4,0] [8] [] t41799 = true := by
  decide +kernel
def t41798 : CertTree := (.branch false t74477 [(2,t74478),(4,t74479),(5,t74480)])
theorem t41798_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,5,6,4,8] [] [] t41798 = true := by
  dsimp only [t41798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74477_ok,t74478_ok,t74479_ok,t74480_ok]
  decide +kernel
def t41797 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t41797_ok : checkTreeNode 11 72 9 [1,2,0,7,0,8,5,6,4,0] [] [] t41797 = true := by
  decide +kernel
def t41796 : CertTree := (.conflictDup 3 5 6 9)
theorem t41796_ok : checkTreeNode 11 72 9 [1,2,0,7,8,0,5,6,4,0] [] [] t41796 = true := by
  decide +kernel
def t41795 : CertTree := (.conflictDup 1 3 7 9)
theorem t41795_ok : checkTreeNode 11 72 9 [1,2,8,7,0,0,5,6,4,0] [] [] t41795 = true := by
  decide +kernel
def t41794 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t41794_ok : checkTreeNode 11 72 9 [1,2,0,7,0,0,5,6,4,0] [8] [] t41794 = true := by
  decide +kernel
def t19991 : CertTree := (.branch false t41839 [(2,t41840),(4,t41841),(5,t41842),(6,t41843)])
theorem t19991_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,0,5,4,7] [] [] t19991 = true := by
  dsimp only [t19991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41839_ok,t41840_ok,t41841_ok,t41842_ok,t41843_ok]
  decide +kernel
def t19990 : CertTree := (.branch false t41834 [(2,t41835),(4,t41836),(5,t41837),(9,t41838)])
theorem t19990_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,7,5,4,0] [] [] t19990 = true := by
  dsimp only [t19990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41834_ok,t41835_ok,t41836_ok,t41837_ok,t41838_ok]
  decide +kernel
def t19989 : CertTree := (.branch false t41829 [(2,t41830),(4,t41831),(6,t41832),(9,t41833)])
theorem t19989_ok : checkTreeNode 11 72 8 [1,2,0,6,0,7,0,5,4,0] [] [] t19989 = true := by
  dsimp only [t19989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41829_ok,t41830_ok,t41831_ok,t41832_ok,t41833_ok]
  decide +kernel
def t19988 : CertTree := (.branch false t41824 [(2,t41825),(5,t41826),(6,t41827),(9,t41828)])
theorem t19988_ok : checkTreeNode 11 72 8 [1,2,0,6,7,0,0,5,4,0] [] [] t19988 = true := by
  dsimp only [t19988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41824_ok,t41825_ok,t41826_ok,t41827_ok,t41828_ok]
  decide +kernel
def t19987 : CertTree := (.conflictDup 1 3 7 9)
theorem t19987_ok : checkTreeNode 11 72 8 [1,2,7,6,0,0,0,5,4,0] [] [] t19987 = true := by
  decide +kernel
def t19986 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t19986_ok : checkTreeNode 11 72 8 [1,2,0,6,0,0,0,5,4,0] [7] [] t19986 = true := by
  decide +kernel
def t19985 : CertTree := (.branch false t41819 [(2,t41820),(3,t41821),(4,t41822),(5,t41823)])
theorem t19985_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,5,7,4,6] [] [] t19985 = true := by
  dsimp only [t19985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41819_ok,t41820_ok,t41821_ok,t41822_ok,t41823_ok]
  decide +kernel
def t19984 : CertTree := (.branch false t41814 [(2,t41815),(3,t41816),(4,t41817),(7,t41818)])
theorem t19984_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,5,0,4,6] [] [] t19984 = true := by
  dsimp only [t19984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41814_ok,t41815_ok,t41816_ok,t41817_ok,t41818_ok]
  decide +kernel
def t19983 : CertTree := (.branch false t41809 [(2,t41810),(3,t41811),(5,t41812),(7,t41813)])
theorem t19983_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,5,0,4,6] [] [] t19983 = true := by
  dsimp only [t19983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41809_ok,t41810_ok,t41811_ok,t41812_ok,t41813_ok]
  decide +kernel
def t19982 : CertTree := (.branch false t41804 [(2,t41805),(4,t41806),(5,t41807),(7,t41808)])
theorem t19982_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,5,0,4,6] [] [] t19982 = true := by
  dsimp only [t19982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41804_ok,t41805_ok,t41806_ok,t41807_ok,t41808_ok]
  decide +kernel
def t19981 : CertTree := (.conflictDup 0 3 8 10)
theorem t19981_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,5,0,4,6] [] [] t19981 = true := by
  decide +kernel
def t19980 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t19980_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,5,0,4,6] [7] [] t19980 = true := by
  decide +kernel
def t19979 : CertTree := (.conflictDup 6 8 8 10)
theorem t19979_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,5,6,4,7] [] [] t19979 = true := by
  decide +kernel
def t19978 : CertTree := (.dual 6 [(1,p 0x15294914a40a51c528c44d24418820c2)] [])
theorem t19978_ok : checkTreeNode 11 72 8 [1,2,0,0,0,7,5,6,4,0] [] [] t19978 = true := by
  decide +kernel
def t19977 : CertTree := (.branch false t41799 [(2,t41800),(3,t41801),(5,t41802),(9,t41803)])
theorem t19977_ok : checkTreeNode 11 72 8 [1,2,0,0,7,0,5,6,4,0] [] [] t19977 = true := by
  dsimp only [t19977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41799_ok,t41800_ok,t41801_ok,t41802_ok,t41803_ok]
  decide +kernel
def t19976 : CertTree := (.branch false t41794 [(2,t41795),(4,t41796),(5,t41797),(9,t41798)])
theorem t19976_ok : checkTreeNode 11 72 8 [1,2,0,7,0,0,5,6,4,0] [] [] t19976 = true := by
  dsimp only [t19976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41794_ok,t41795_ok,t41796_ok,t41797_ok,t41798_ok]
  decide +kernel
def t19975 : CertTree := (.conflictDup 0 3 7 9)
theorem t19975_ok : checkTreeNode 11 72 8 [1,2,7,0,0,0,5,6,4,0] [] [] t19975 = true := by
  decide +kernel
def t19974 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39544f34518828c2),(2,p 0x2a5292294814a3913cd2c418820c2),(2,p 0x15294914a40f34b1c318818c2),(1,p 0x54a5246962108),(9,p 0x5294)] [])
theorem t19974_ok : checkTreeNode 11 72 8 [1,2,0,0,0,0,5,6,4,0] [7] [] t19974 = true := by
  decide +kernel
def t7159 : CertTree := (.branch false t19986 [(2,t19987),(4,t19988),(5,t19989),(6,t19990),(9,t19991)])
theorem t7159_ok : checkTreeNode 11 72 7 [1,2,0,6,0,0,0,5,4,0] [] [] t7159 = true := by
  dsimp only [t7159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19986_ok,t19987_ok,t19988_ok,t19989_ok,t19990_ok,t19991_ok]
  decide +kernel
def t7158 : CertTree := (.conflictDup 0 3 7 9)
theorem t7158_ok : checkTreeNode 11 72 7 [1,2,6,0,0,0,0,5,4,0] [] [] t7158 = true := by
  decide +kernel
def t7157 : CertTree := (.dual 30 [(1,p 0x54a524529055544f34518828c2),(2,p 0x54a52452905513cd2c418820c2),(2,p 0x54a52452903cf34b1c318818c2),(1,p 0x1529491e6962108),(9,p 0x5294)] [])
theorem t7157_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,0,5,4,0] [6] [] t7157 = true := by
  decide +kernel
def t7156 : CertTree := (.branch false t19980 [(2,t19981),(3,t19982),(4,t19983),(5,t19984),(7,t19985)])
theorem t7156_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,5,0,4,6] [] [] t7156 = true := by
  dsimp only [t7156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19980_ok,t19981_ok,t19982_ok,t19983_ok,t19984_ok,t19985_ok]
  decide +kernel
def t7155 : CertTree := (.branch false t19974 [(2,t19975),(3,t19976),(4,t19977),(5,t19978),(9,t19979)])
theorem t7155_ok : checkTreeNode 11 72 7 [1,2,0,0,0,0,5,6,4,0] [] [] t7155 = true := by
  dsimp only [t7155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19974_ok,t19975_ok,t19976_ok,t19977_ok,t19978_ok,t19979_ok]
  decide +kernel
end Pure11L72
