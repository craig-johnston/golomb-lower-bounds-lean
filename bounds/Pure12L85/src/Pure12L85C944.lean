import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204595 : CertTree := (.conflictDup 0 4 7 11)
theorem t204595_ok : checkTreeNode 12 85 15 [1,3,14,6,12,11,10,9,8,5,2] [] [] t204595 = true := by
  decide +kernel
def t204594 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204594_ok : checkTreeNode 12 85 15 [1,3,0,6,12,11,10,9,8,5,2] [14] [] t204594 = true := by
  decide +kernel
def t204593 : CertTree := (.conflictDup 1 4 7 10)
theorem t204593_ok : checkTreeNode 12 85 15 [1,3,14,6,11,9,12,10,8,5,2] [] [] t204593 = true := by
  decide +kernel
def t204592 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204592_ok : checkTreeNode 12 85 15 [1,3,0,6,11,9,12,10,8,5,2] [14] [] t204592 = true := by
  decide +kernel
def t193540 : CertTree := (.conflictDup 0 3 8 10)
theorem t193540_ok : checkTreeNode 12 85 14 [1,3,13,8,6,9,11,10,12,5,2] [] [] t193540 = true := by
  decide +kernel
def t193539 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t193539_ok : checkTreeNode 12 85 14 [1,3,0,8,6,9,11,10,12,5,2] [13] [] t193539 = true := by
  decide +kernel
def t193538 : CertTree := (.branch false t204594 [(2,t204595)])
theorem t193538_ok : checkTreeNode 12 85 14 [1,3,0,6,12,11,10,9,8,5,2] [] [] t193538 = true := by
  dsimp only [t193538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204594_ok,t204595_ok]
  decide +kernel
def t193537 : CertTree := (.branch false t204592 [(2,t204593)])
theorem t193537_ok : checkTreeNode 12 85 14 [1,3,0,6,11,9,12,10,8,5,2] [] [] t193537 = true := by
  dsimp only [t193537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204592_ok,t204593_ok]
  decide +kernel
def t170864 : CertTree := (.conflictDup 3 6 7 11)
theorem t170864_ok : checkTreeNode 12 85 13 [1,3,0,8,6,12,11,9,10,5,2] [] [] t170864 = true := by
  decide +kernel
def t170863 : CertTree := (.conflictDup 1 3 8 10)
theorem t170863_ok : checkTreeNode 12 85 13 [1,3,12,8,6,0,11,9,10,5,2] [] [] t170863 = true := by
  decide +kernel
def t170862 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170862_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,11,9,10,5,2] [12] [] t170862 = true := by
  decide +kernel
def t170861 : CertTree := (.conflictDup 4 6 8 11)
theorem t170861_ok : checkTreeNode 12 85 13 [1,3,0,8,6,12,10,9,11,5,2] [] [] t170861 = true := by
  decide +kernel
def t170860 : CertTree := (.conflictDup 0 3 8 10)
theorem t170860_ok : checkTreeNode 12 85 13 [1,3,12,8,6,0,10,9,11,5,2] [] [] t170860 = true := by
  decide +kernel
def t170859 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170859_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,10,9,11,5,2] [12] [] t170859 = true := by
  decide +kernel
def t170858 : CertTree := (.conflictDup 6 8 8 11)
theorem t170858_ok : checkTreeNode 12 85 13 [1,3,0,8,6,11,10,9,12,5,2] [] [] t170858 = true := by
  decide +kernel
def t170857 : CertTree := (.conflictDup 0 5 5 8)
theorem t170857_ok : checkTreeNode 12 85 13 [1,3,12,8,6,11,10,9,0,5,2] [] [] t170857 = true := by
  decide +kernel
def t170856 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170856_ok : checkTreeNode 12 85 13 [1,3,0,8,6,11,10,9,0,5,2] [12] [] t170856 = true := by
  decide +kernel
def t170855 : CertTree := (.conflictDup 5 7 7 9)
theorem t170855_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,11,9,12,5,2] [] [] t170855 = true := by
  decide +kernel
def t170854 : CertTree := (.conflictDup 2 4 6 8)
theorem t170854_ok : checkTreeNode 12 85 13 [1,3,12,8,6,10,11,9,0,5,2] [] [] t170854 = true := by
  decide +kernel
def t170853 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170853_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,11,9,0,5,2] [12] [] t170853 = true := by
  decide +kernel
def t170852 : CertTree := (.conflictDup 3 6 7 10)
theorem t170852_ok : checkTreeNode 12 85 13 [1,3,0,8,6,12,9,11,10,5,2] [] [] t170852 = true := by
  decide +kernel
def t170851 : CertTree := (.conflictDup 1 3 8 10)
theorem t170851_ok : checkTreeNode 12 85 13 [1,3,12,8,6,0,9,11,10,5,2] [] [] t170851 = true := by
  decide +kernel
def t170850 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170850_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,9,11,10,5,2] [12] [] t170850 = true := by
  decide +kernel
def t170849 : CertTree := (.conflictDup 4 6 8 11)
theorem t170849_ok : checkTreeNode 12 85 13 [1,3,0,8,6,12,9,10,11,5,2] [] [] t170849 = true := by
  decide +kernel
def t170848 : CertTree := (.conflictDup 0 3 8 10)
theorem t170848_ok : checkTreeNode 12 85 13 [1,3,12,8,6,0,9,10,11,5,2] [] [] t170848 = true := by
  decide +kernel
def t170847 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170847_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,9,10,11,5,2] [12] [] t170847 = true := by
  decide +kernel
def t170846 : CertTree := (.conflictDup 6 8 8 11)
theorem t170846_ok : checkTreeNode 12 85 13 [1,3,0,8,6,11,9,10,12,5,2] [] [] t170846 = true := by
  decide +kernel
def t170845 : CertTree := (.conflictDup 0 5 5 8)
theorem t170845_ok : checkTreeNode 12 85 13 [1,3,12,8,6,11,9,10,0,5,2] [] [] t170845 = true := by
  decide +kernel
def t170844 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170844_ok : checkTreeNode 12 85 13 [1,3,0,8,6,11,9,10,0,5,2] [12] [] t170844 = true := by
  decide +kernel
def t170843 : CertTree := (.conflictDup 5 7 8 11)
theorem t170843_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,9,11,12,5,2] [] [] t170843 = true := by
  decide +kernel
def t170842 : CertTree := (.conflictDup 2 4 6 8)
theorem t170842_ok : checkTreeNode 12 85 13 [1,3,12,8,6,10,9,11,0,5,2] [] [] t170842 = true := by
  decide +kernel
def t170841 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170841_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,9,11,0,5,2] [12] [] t170841 = true := by
  decide +kernel
def t170840 : CertTree := (.conflictDup 5 7 7 9)
theorem t170840_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,12,10,11,5,2] [] [] t170840 = true := by
  decide +kernel
def t170839 : CertTree := (.conflictDup 0 3 8 10)
theorem t170839_ok : checkTreeNode 12 85 13 [1,3,12,8,6,9,0,10,11,5,2] [] [] t170839 = true := by
  decide +kernel
def t170838 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t170838_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,0,10,11,5,2] [12] [] t170838 = true := by
  decide +kernel
def t170837 : CertTree := (.branch false t193539 [(2,t193540)])
theorem t170837_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,11,10,12,5,2] [] [] t170837 = true := by
  dsimp only [t170837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193539_ok,t193540_ok]
  decide +kernel
def t170836 : CertTree := (.conflictDup 0 5 5 8)
theorem t170836_ok : checkTreeNode 12 85 13 [1,3,12,8,6,9,11,10,0,5,2] [] [] t170836 = true := by
  decide +kernel
def t170835 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170835_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,11,10,0,5,2] [12] [] t170835 = true := by
  decide +kernel
def t170834 : CertTree := (.conflictDup 3 6 7 9)
theorem t170834_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,10,12,11,5,2] [] [] t170834 = true := by
  decide +kernel
def t170833 : CertTree := (.conflictDup 0 3 8 10)
theorem t170833_ok : checkTreeNode 12 85 13 [1,3,12,8,6,9,10,0,11,5,2] [] [] t170833 = true := by
  decide +kernel
def t170832 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170832_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,10,0,11,5,2] [12] [] t170832 = true := by
  decide +kernel
def t170831 : CertTree := (.conflictDup 5 7 8 11)
theorem t170831_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,10,11,12,5,2] [] [] t170831 = true := by
  decide +kernel
def t170830 : CertTree := (.conflictDup 0 5 5 8)
theorem t170830_ok : checkTreeNode 12 85 13 [1,3,12,8,6,9,10,11,0,5,2] [] [] t170830 = true := by
  decide +kernel
def t170829 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170829_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,10,11,0,5,2] [12] [] t170829 = true := by
  decide +kernel
def t170828 : CertTree := (.advance 8 10 t193538)
theorem t170828_ok : checkTreeNode 12 85 13 [1,3,0,6,12,11,10,9,8,5,2] [] [] t170828 = true := by
  dsimp only [t170828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193538_ok]
  decide +kernel
def t170827 : CertTree := (.conflictDup 1 3 8 11)
theorem t170827_ok : checkTreeNode 12 85 13 [1,3,12,6,0,11,10,9,8,5,2] [] [] t170827 = true := by
  decide +kernel
def t170826 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170826_ok : checkTreeNode 12 85 13 [1,3,0,6,0,11,10,9,8,5,2] [12] [] t170826 = true := by
  decide +kernel
def t170825 : CertTree := (.conflictDup 4 6 7 10)
theorem t170825_ok : checkTreeNode 12 85 13 [1,3,0,6,12,10,11,9,8,5,2] [] [] t170825 = true := by
  decide +kernel
def t170824 : CertTree := (.conflictDup 1 3 8 11)
theorem t170824_ok : checkTreeNode 12 85 13 [1,3,12,6,0,10,11,9,8,5,2] [] [] t170824 = true := by
  decide +kernel
def t170823 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170823_ok : checkTreeNode 12 85 13 [1,3,0,6,0,10,11,9,8,5,2] [12] [] t170823 = true := by
  decide +kernel
def t170822 : CertTree := (.conflictDup 4 6 7 10)
theorem t170822_ok : checkTreeNode 12 85 13 [1,3,0,6,10,12,11,9,8,5,2] [] [] t170822 = true := by
  decide +kernel
def t170821 : CertTree := (.conflictDup 1 3 8 11)
theorem t170821_ok : checkTreeNode 12 85 13 [1,3,12,6,10,0,11,9,8,5,2] [] [] t170821 = true := by
  decide +kernel
def t170820 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170820_ok : checkTreeNode 12 85 13 [1,3,0,6,10,0,11,9,8,5,2] [12] [] t170820 = true := by
  decide +kernel
def t170819 : CertTree := (.conflictDup 4 6 6 8)
theorem t170819_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,12,9,8,5,2] [] [] t170819 = true := by
  decide +kernel
def t170818 : CertTree := (.conflictDup 1 3 8 11)
theorem t170818_ok : checkTreeNode 12 85 13 [1,3,12,6,10,11,0,9,8,5,2] [] [] t170818 = true := by
  decide +kernel
def t170817 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t170817_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,0,9,8,5,2] [12] [] t170817 = true := by
  decide +kernel
def t170816 : CertTree := (.conflictDup 4 6 7 10)
theorem t170816_ok : checkTreeNode 12 85 13 [1,3,0,6,12,11,9,10,8,5,2] [] [] t170816 = true := by
  decide +kernel
def t170815 : CertTree := (.conflictDup 1 3 8 11)
theorem t170815_ok : checkTreeNode 12 85 13 [1,3,12,6,0,11,9,10,8,5,2] [] [] t170815 = true := by
  decide +kernel
def t170814 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170814_ok : checkTreeNode 12 85 13 [1,3,0,6,0,11,9,10,8,5,2] [12] [] t170814 = true := by
  decide +kernel
def t170813 : CertTree := (.conflictDup 4 6 7 10)
theorem t170813_ok : checkTreeNode 12 85 13 [1,3,0,6,11,12,9,10,8,5,2] [] [] t170813 = true := by
  decide +kernel
def t170812 : CertTree := (.conflictDup 1 3 8 11)
theorem t170812_ok : checkTreeNode 12 85 13 [1,3,12,6,11,0,9,10,8,5,2] [] [] t170812 = true := by
  decide +kernel
def t170811 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170811_ok : checkTreeNode 12 85 13 [1,3,0,6,11,0,9,10,8,5,2] [12] [] t170811 = true := by
  decide +kernel
def t170810 : CertTree := (.conflictDup 3 6 7 11)
theorem t170810_ok : checkTreeNode 12 85 13 [1,3,0,6,11,10,9,12,8,5,2] [] [] t170810 = true := by
  decide +kernel
def t170809 : CertTree := (.conflictDup 1 3 8 11)
theorem t170809_ok : checkTreeNode 12 85 13 [1,3,12,6,11,10,9,0,8,5,2] [] [] t170809 = true := by
  decide +kernel
def t170808 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170808_ok : checkTreeNode 12 85 13 [1,3,0,6,11,10,9,0,8,5,2] [12] [] t170808 = true := by
  decide +kernel
def t170807 : CertTree := (.conflictDup 3 6 6 9)
theorem t170807_ok : checkTreeNode 12 85 13 [1,3,0,6,10,12,9,11,8,5,2] [] [] t170807 = true := by
  decide +kernel
def t170806 : CertTree := (.conflictDup 1 3 8 11)
theorem t170806_ok : checkTreeNode 12 85 13 [1,3,12,6,10,0,9,11,8,5,2] [] [] t170806 = true := by
  decide +kernel
def t170805 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170805_ok : checkTreeNode 12 85 13 [1,3,0,6,10,0,9,11,8,5,2] [12] [] t170805 = true := by
  decide +kernel
def t170804 : CertTree := (.conflictDup 3 6 7 11)
theorem t170804_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,9,12,8,5,2] [] [] t170804 = true := by
  decide +kernel
def t170803 : CertTree := (.conflictDup 1 3 8 11)
theorem t170803_ok : checkTreeNode 12 85 13 [1,3,12,6,10,11,9,0,8,5,2] [] [] t170803 = true := by
  decide +kernel
def t170802 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170802_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,9,0,8,5,2] [12] [] t170802 = true := by
  decide +kernel
def t170801 : CertTree := (.conflictDup 3 5 7 9)
theorem t170801_ok : checkTreeNode 12 85 13 [1,3,0,6,12,9,11,10,8,5,2] [] [] t170801 = true := by
  decide +kernel
def t170800 : CertTree := (.conflictDup 1 3 8 11)
theorem t170800_ok : checkTreeNode 12 85 13 [1,3,12,6,0,9,11,10,8,5,2] [] [] t170800 = true := by
  decide +kernel
def t170799 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170799_ok : checkTreeNode 12 85 13 [1,3,0,6,0,9,11,10,8,5,2] [12] [] t170799 = true := by
  decide +kernel
def t170798 : CertTree := (.advance 8 10 t193537)
theorem t170798_ok : checkTreeNode 12 85 13 [1,3,0,6,11,9,12,10,8,5,2] [] [] t170798 = true := by
  dsimp only [t170798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193537_ok]
  decide +kernel
def t170797 : CertTree := (.conflictDup 1 3 8 11)
theorem t170797_ok : checkTreeNode 12 85 13 [1,3,12,6,11,9,0,10,8,5,2] [] [] t170797 = true := by
  decide +kernel
def t170796 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t170796_ok : checkTreeNode 12 85 13 [1,3,0,6,11,9,0,10,8,5,2] [12] [] t170796 = true := by
  decide +kernel
def t170795 : CertTree := (.conflictDup 4 6 7 9)
theorem t170795_ok : checkTreeNode 12 85 13 [1,3,0,6,11,9,10,12,8,5,2] [] [] t170795 = true := by
  decide +kernel
def t170794 : CertTree := (.conflictDup 1 3 8 11)
theorem t170794_ok : checkTreeNode 12 85 13 [1,3,12,6,11,9,10,0,8,5,2] [] [] t170794 = true := by
  decide +kernel
def t170793 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170793_ok : checkTreeNode 12 85 13 [1,3,0,6,11,9,10,0,8,5,2] [12] [] t170793 = true := by
  decide +kernel
def t170792 : CertTree := (.conflictDup 3 6 7 10)
theorem t170792_ok : checkTreeNode 12 85 13 [1,3,0,6,10,9,11,12,8,5,2] [] [] t170792 = true := by
  decide +kernel
def t170791 : CertTree := (.conflictDup 1 3 8 11)
theorem t170791_ok : checkTreeNode 12 85 13 [1,3,12,6,10,9,11,0,8,5,2] [] [] t170791 = true := by
  decide +kernel
def t170790 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170790_ok : checkTreeNode 12 85 13 [1,3,0,6,10,9,11,0,8,5,2] [12] [] t170790 = true := by
  decide +kernel
def t170789 : CertTree := (.conflictDup 3 5 6 8)
theorem t170789_ok : checkTreeNode 12 85 13 [1,3,0,6,12,11,10,8,9,5,2] [] [] t170789 = true := by
  decide +kernel
def t170788 : CertTree := (.conflictDup 0 3 8 11)
theorem t170788_ok : checkTreeNode 12 85 13 [1,3,12,6,0,11,10,8,9,5,2] [] [] t170788 = true := by
  decide +kernel
def t170787 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170787_ok : checkTreeNode 12 85 13 [1,3,0,6,0,11,10,8,9,5,2] [12] [] t170787 = true := by
  decide +kernel
def t170786 : CertTree := (.conflictDup 4 6 7 10)
theorem t170786_ok : checkTreeNode 12 85 13 [1,3,0,6,12,10,11,8,9,5,2] [] [] t170786 = true := by
  decide +kernel
def t170785 : CertTree := (.conflictDup 0 3 8 11)
theorem t170785_ok : checkTreeNode 12 85 13 [1,3,12,6,0,10,11,8,9,5,2] [] [] t170785 = true := by
  decide +kernel
def t170784 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170784_ok : checkTreeNode 12 85 13 [1,3,0,6,0,10,11,8,9,5,2] [12] [] t170784 = true := by
  decide +kernel
def t170783 : CertTree := (.conflictDup 6 8 8 10)
theorem t170783_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,9,8,12,5,2] [] [] t170783 = true := by
  decide +kernel
def t170782 : CertTree := (.conflictDup 2 5 5 8)
theorem t170782_ok : checkTreeNode 12 85 13 [1,3,12,6,10,11,9,8,0,5,2] [] [] t170782 = true := by
  decide +kernel
def t170781 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170781_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,9,8,0,5,2] [12] [] t170781 = true := by
  decide +kernel
def t170780 : CertTree := (.conflictDup 3 5 7 9)
theorem t170780_ok : checkTreeNode 12 85 13 [1,3,0,6,12,9,11,8,10,5,2] [] [] t170780 = true := by
  decide +kernel
def t170779 : CertTree := (.conflictDup 1 3 8 10)
theorem t170779_ok : checkTreeNode 12 85 13 [1,3,12,6,0,9,11,8,10,5,2] [] [] t170779 = true := by
  decide +kernel
def t170778 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170778_ok : checkTreeNode 12 85 13 [1,3,0,6,0,9,11,8,10,5,2] [12] [] t170778 = true := by
  decide +kernel
def t170777 : CertTree := (.conflictDup 5 7 8 11)
theorem t170777_ok : checkTreeNode 12 85 13 [1,3,0,6,11,9,10,8,12,5,2] [] [] t170777 = true := by
  decide +kernel
def t170776 : CertTree := (.conflictDup 2 4 6 8)
theorem t170776_ok : checkTreeNode 12 85 13 [1,3,12,6,11,9,10,8,0,5,2] [] [] t170776 = true := by
  decide +kernel
def t170775 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170775_ok : checkTreeNode 12 85 13 [1,3,0,6,11,9,10,8,0,5,2] [12] [] t170775 = true := by
  decide +kernel
def t170774 : CertTree := (.conflictDup 5 7 8 11)
theorem t170774_ok : checkTreeNode 12 85 13 [1,3,11,6,0,9,10,8,12,5,2] [] [] t170774 = true := by
  decide +kernel
def t170773 : CertTree := (.conflictDup 3 5 6 8)
theorem t170773_ok : checkTreeNode 12 85 13 [1,3,11,6,12,9,10,8,0,5,2] [] [] t170773 = true := by
  decide +kernel
def t170772 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t170772_ok : checkTreeNode 12 85 13 [1,3,11,6,0,9,10,8,0,5,2] [12] [] t170772 = true := by
  decide +kernel
def t170771 : CertTree := (.conflictDup 4 6 8 11)
theorem t170771_ok : checkTreeNode 12 85 13 [1,3,11,6,10,9,0,8,12,5,2] [] [] t170771 = true := by
  decide +kernel
def t170770 : CertTree := (.conflictDup 1 4 6 8)
theorem t170770_ok : checkTreeNode 12 85 13 [1,3,11,6,10,9,12,8,0,5,2] [] [] t170770 = true := by
  decide +kernel
def t170769 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170769_ok : checkTreeNode 12 85 13 [1,3,11,6,10,9,0,8,0,5,2] [12] [] t170769 = true := by
  decide +kernel
def t170768 : CertTree := (.conflictDup 4 6 7 9)
theorem t170768_ok : checkTreeNode 12 85 13 [1,3,0,6,9,11,10,8,12,5,2] [] [] t170768 = true := by
  decide +kernel
def t170767 : CertTree := (.conflictDup 2 4 6 8)
theorem t170767_ok : checkTreeNode 12 85 13 [1,3,12,6,9,11,10,8,0,5,2] [] [] t170767 = true := by
  decide +kernel
def t170766 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170766_ok : checkTreeNode 12 85 13 [1,3,0,6,9,11,10,8,0,5,2] [12] [] t170766 = true := by
  decide +kernel
def t135820 : CertTree := (.branch false t170862 [(2,t170863),(5,t170864)])
theorem t135820_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,11,9,10,5,2] [] [] t135820 = true := by
  dsimp only [t135820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170862_ok,t170863_ok,t170864_ok]
  decide +kernel
def t135819 : CertTree := (.conflictDup 4 6 8 11)
theorem t135819_ok : checkTreeNode 12 85 12 [1,3,0,8,6,11,0,9,10,5,2] [] [] t135819 = true := by
  decide +kernel
def t135818 : CertTree := (.conflictDup 0 3 8 10)
theorem t135818_ok : checkTreeNode 12 85 12 [1,3,11,8,6,0,0,9,10,5,2] [] [] t135818 = true := by
  decide +kernel
def t135817 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135817_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,0,9,10,5,2] [11] [] t135817 = true := by
  decide +kernel
def t135816 : CertTree := (.branch false t170859 [(2,t170860),(5,t170861)])
theorem t135816_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,10,9,11,5,2] [] [] t135816 = true := by
  dsimp only [t135816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170859_ok,t170860_ok,t170861_ok]
  decide +kernel
def t135815 : CertTree := (.branch false t170856 [(2,t170857),(8,t170858)])
theorem t135815_ok : checkTreeNode 12 85 12 [1,3,0,8,6,11,10,9,0,5,2] [] [] t135815 = true := by
  dsimp only [t135815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170856_ok,t170857_ok,t170858_ok]
  decide +kernel
def t135814 : CertTree := (.conflictDup 2 4 6 8)
theorem t135814_ok : checkTreeNode 12 85 12 [1,3,11,8,6,0,10,9,0,5,2] [] [] t135814 = true := by
  decide +kernel
def t135813 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135813_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,10,9,0,5,2] [11] [] t135813 = true := by
  decide +kernel
def t135812 : CertTree := (.conflictDup 4 6 8 10)
theorem t135812_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,0,9,11,5,2] [] [] t135812 = true := by
  decide +kernel
def t135811 : CertTree := (.branch false t170853 [(2,t170854),(8,t170855)])
theorem t135811_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,11,9,0,5,2] [] [] t135811 = true := by
  dsimp only [t135811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170853_ok,t170854_ok,t170855_ok]
  decide +kernel
def t135810 : CertTree := (.conflictDup 1 3 3 5)
theorem t135810_ok : checkTreeNode 12 85 12 [1,3,11,8,6,10,0,9,0,5,2] [] [] t135810 = true := by
  decide +kernel
def t135809 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135809_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,0,9,0,5,2] [11] [] t135809 = true := by
  decide +kernel
def t135808 : CertTree := (.branch false t170850 [(2,t170851),(5,t170852)])
theorem t135808_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,9,11,10,5,2] [] [] t135808 = true := by
  dsimp only [t135808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170850_ok,t170851_ok,t170852_ok]
  decide +kernel
def t135807 : CertTree := (.conflictDup 4 6 8 11)
theorem t135807_ok : checkTreeNode 12 85 12 [1,3,0,8,6,11,9,0,10,5,2] [] [] t135807 = true := by
  decide +kernel
def t135806 : CertTree := (.conflictDup 0 3 8 10)
theorem t135806_ok : checkTreeNode 12 85 12 [1,3,11,8,6,0,9,0,10,5,2] [] [] t135806 = true := by
  decide +kernel
def t135805 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t135805_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,9,0,10,5,2] [11] [] t135805 = true := by
  decide +kernel
def t135804 : CertTree := (.branch false t170847 [(2,t170848),(5,t170849)])
theorem t135804_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,9,10,11,5,2] [] [] t135804 = true := by
  dsimp only [t135804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170847_ok,t170848_ok,t170849_ok]
  decide +kernel
def t135803 : CertTree := (.branch false t170844 [(2,t170845),(8,t170846)])
theorem t135803_ok : checkTreeNode 12 85 12 [1,3,0,8,6,11,9,10,0,5,2] [] [] t135803 = true := by
  dsimp only [t135803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170844_ok,t170845_ok,t170846_ok]
  decide +kernel
def t135802 : CertTree := (.conflictDup 2 4 6 8)
theorem t135802_ok : checkTreeNode 12 85 12 [1,3,11,8,6,0,9,10,0,5,2] [] [] t135802 = true := by
  decide +kernel
def t135801 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135801_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,9,10,0,5,2] [11] [] t135801 = true := by
  decide +kernel
def t135800 : CertTree := (.conflictDup 4 6 8 10)
theorem t135800_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,9,0,11,5,2] [] [] t135800 = true := by
  decide +kernel
def t135799 : CertTree := (.branch false t170841 [(2,t170842),(8,t170843)])
theorem t135799_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,9,11,0,5,2] [] [] t135799 = true := by
  dsimp only [t135799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170841_ok,t170842_ok,t170843_ok]
  decide +kernel
def t135798 : CertTree := (.conflictDup 2 4 5 7)
theorem t135798_ok : checkTreeNode 12 85 12 [1,3,11,8,6,10,9,0,0,5,2] [] [] t135798 = true := by
  decide +kernel
def t135797 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t135797_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,9,0,0,5,2] [11] [] t135797 = true := by
  decide +kernel
def t135796 : CertTree := (.branch false t170838 [(2,t170839),(6,t170840)])
theorem t135796_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,0,10,11,5,2] [] [] t135796 = true := by
  dsimp only [t135796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170838_ok,t170839_ok,t170840_ok]
  decide +kernel
def t135795 : CertTree := (.branch false t170835 [(2,t170836),(8,t170837)])
theorem t135795_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,11,10,0,5,2] [] [] t135795 = true := by
  dsimp only [t135795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170835_ok,t170836_ok,t170837_ok]
  decide +kernel
def t135794 : CertTree := (.conflictDup 0 3 4 6)
theorem t135794_ok : checkTreeNode 12 85 12 [1,3,11,8,6,9,0,10,0,5,2] [] [] t135794 = true := by
  decide +kernel
def t135793 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135793_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,0,10,0,5,2] [11] [] t135793 = true := by
  decide +kernel
def t135792 : CertTree := (.branch false t170832 [(2,t170833),(7,t170834)])
theorem t135792_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,10,0,11,5,2] [] [] t135792 = true := by
  dsimp only [t135792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170832_ok,t170833_ok,t170834_ok]
  decide +kernel
def t135791 : CertTree := (.branch false t170829 [(2,t170830),(8,t170831)])
theorem t135791_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,10,11,0,5,2] [] [] t135791 = true := by
  dsimp only [t135791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170829_ok,t170830_ok,t170831_ok]
  decide +kernel
def t135790 : CertTree := (.conflictDup 2 4 5 7)
theorem t135790_ok : checkTreeNode 12 85 12 [1,3,11,8,6,9,10,0,0,5,2] [] [] t135790 = true := by
  decide +kernel
def t135789 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t135789_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,10,0,0,5,2] [11] [] t135789 = true := by
  decide +kernel
def t135788 : CertTree := (.branch false t170826 [(2,t170827),(4,t170828)])
theorem t135788_ok : checkTreeNode 12 85 12 [1,3,0,6,0,11,10,9,8,5,2] [] [] t135788 = true := by
  dsimp only [t135788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170826_ok,t170827_ok,t170828_ok]
  decide +kernel
def t135787 : CertTree := (.conflictDup 3 5 7 9)
theorem t135787_ok : checkTreeNode 12 85 12 [1,3,0,6,11,0,10,9,8,5,2] [] [] t135787 = true := by
  decide +kernel
def t135786 : CertTree := (.conflictDup 0 3 8 11)
theorem t135786_ok : checkTreeNode 12 85 12 [1,3,11,6,0,0,10,9,8,5,2] [] [] t135786 = true := by
  decide +kernel
def t135785 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t135785_ok : checkTreeNode 12 85 12 [1,3,0,6,0,0,10,9,8,5,2] [11] [] t135785 = true := by
  decide +kernel
def t135784 : CertTree := (.branch false t170823 [(2,t170824),(4,t170825)])
theorem t135784_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,11,9,8,5,2] [] [] t135784 = true := by
  dsimp only [t135784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170823_ok,t170824_ok,t170825_ok]
  decide +kernel
def t135783 : CertTree := (.conflictDup 3 5 7 9)
theorem t135783_ok : checkTreeNode 12 85 12 [1,3,0,6,11,10,0,9,8,5,2] [] [] t135783 = true := by
  decide +kernel
def t135782 : CertTree := (.conflictDup 0 3 8 11)
theorem t135782_ok : checkTreeNode 12 85 12 [1,3,11,6,0,10,0,9,8,5,2] [] [] t135782 = true := by
  decide +kernel
def t135781 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135781_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,0,9,8,5,2] [11] [] t135781 = true := by
  decide +kernel
def t135780 : CertTree := (.branch false t170820 [(2,t170821),(5,t170822)])
theorem t135780_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,11,9,8,5,2] [] [] t135780 = true := by
  dsimp only [t135780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170820_ok,t170821_ok,t170822_ok]
  decide +kernel
def t135779 : CertTree := (.branch false t170817 [(2,t170818),(6,t170819)])
theorem t135779_ok : checkTreeNode 12 85 12 [1,3,0,6,10,11,0,9,8,5,2] [] [] t135779 = true := by
  dsimp only [t135779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170817_ok,t170818_ok,t170819_ok]
  decide +kernel
def t135778 : CertTree := (.conflictDup 0 3 8 11)
theorem t135778_ok : checkTreeNode 12 85 12 [1,3,11,6,10,0,0,9,8,5,2] [] [] t135778 = true := by
  decide +kernel
def t135777 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135777_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,0,9,8,5,2] [11] [] t135777 = true := by
  decide +kernel
def t135776 : CertTree := (.branch false t170814 [(2,t170815),(4,t170816)])
theorem t135776_ok : checkTreeNode 12 85 12 [1,3,0,6,0,11,9,10,8,5,2] [] [] t135776 = true := by
  dsimp only [t135776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170814_ok,t170815_ok,t170816_ok]
  decide +kernel
def t135775 : CertTree := (.branch false t170811 [(2,t170812),(5,t170813)])
theorem t135775_ok : checkTreeNode 12 85 12 [1,3,0,6,11,0,9,10,8,5,2] [] [] t135775 = true := by
  dsimp only [t135775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170811_ok,t170812_ok,t170813_ok]
  decide +kernel
def t135774 : CertTree := (.conflictDup 0 3 8 11)
theorem t135774_ok : checkTreeNode 12 85 12 [1,3,11,6,0,0,9,10,8,5,2] [] [] t135774 = true := by
  decide +kernel
def t135773 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t135773_ok : checkTreeNode 12 85 12 [1,3,0,6,0,0,9,10,8,5,2] [11] [] t135773 = true := by
  decide +kernel
def t135772 : CertTree := (.conflictDup 5 7 7 9)
theorem t135772_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,9,11,8,5,2] [] [] t135772 = true := by
  decide +kernel
def t135771 : CertTree := (.branch false t170808 [(2,t170809),(7,t170810)])
theorem t135771_ok : checkTreeNode 12 85 12 [1,3,0,6,11,10,9,0,8,5,2] [] [] t135771 = true := by
  dsimp only [t135771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170808_ok,t170809_ok,t170810_ok]
  decide +kernel
def t135770 : CertTree := (.conflictDup 0 3 8 11)
theorem t135770_ok : checkTreeNode 12 85 12 [1,3,11,6,0,10,9,0,8,5,2] [] [] t135770 = true := by
  decide +kernel
def t135769 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t135769_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,9,0,8,5,2] [11] [] t135769 = true := by
  decide +kernel
def t135768 : CertTree := (.branch false t170805 [(2,t170806),(5,t170807)])
theorem t135768_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,9,11,8,5,2] [] [] t135768 = true := by
  dsimp only [t135768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170805_ok,t170806_ok,t170807_ok]
  decide +kernel
def t135767 : CertTree := (.branch false t170802 [(2,t170803),(7,t170804)])
theorem t135767_ok : checkTreeNode 12 85 12 [1,3,0,6,10,11,9,0,8,5,2] [] [] t135767 = true := by
  dsimp only [t135767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170802_ok,t170803_ok,t170804_ok]
  decide +kernel
def t135766 : CertTree := (.conflictDup 0 3 8 11)
theorem t135766_ok : checkTreeNode 12 85 12 [1,3,11,6,10,0,9,0,8,5,2] [] [] t135766 = true := by
  decide +kernel
def t135765 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t135765_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,9,0,8,5,2] [11] [] t135765 = true := by
  decide +kernel
def t135764 : CertTree := (.branch false t170799 [(2,t170800),(4,t170801)])
theorem t135764_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,11,10,8,5,2] [] [] t135764 = true := by
  dsimp only [t135764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170799_ok,t170800_ok,t170801_ok]
  decide +kernel
def t135763 : CertTree := (.branch false t170796 [(2,t170797),(6,t170798)])
theorem t135763_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,0,10,8,5,2] [] [] t135763 = true := by
  dsimp only [t135763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170796_ok,t170797_ok,t170798_ok]
  decide +kernel
def t135762 : CertTree := (.conflictDup 0 3 8 11)
theorem t135762_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,0,10,8,5,2] [] [] t135762 = true := by
  decide +kernel
def t135761 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135761_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,0,10,8,5,2] [11] [] t135761 = true := by
  decide +kernel
def t135760 : CertTree := (.conflictDup 5 7 7 9)
theorem t135760_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,10,11,8,5,2] [] [] t135760 = true := by
  decide +kernel
def t135759 : CertTree := (.branch false t170793 [(2,t170794),(7,t170795)])
theorem t135759_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,10,0,8,5,2] [] [] t135759 = true := by
  dsimp only [t135759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170793_ok,t170794_ok,t170795_ok]
  decide +kernel
def t135758 : CertTree := (.conflictDup 0 3 8 11)
theorem t135758_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,10,0,8,5,2] [] [] t135758 = true := by
  decide +kernel
def t135757 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t135757_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,10,0,8,5,2] [11] [] t135757 = true := by
  decide +kernel
def t135756 : CertTree := (.conflictDup 4 6 7 9)
theorem t135756_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,0,11,8,5,2] [] [] t135756 = true := by
  decide +kernel
def t135755 : CertTree := (.branch false t170790 [(2,t170791),(7,t170792)])
theorem t135755_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,11,0,8,5,2] [] [] t135755 = true := by
  dsimp only [t135755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170790_ok,t170791_ok,t170792_ok]
  decide +kernel
def t135754 : CertTree := (.conflictDup 0 3 8 11)
theorem t135754_ok : checkTreeNode 12 85 12 [1,3,11,6,10,9,0,0,8,5,2] [] [] t135754 = true := by
  decide +kernel
def t135753 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t135753_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,0,0,8,5,2] [11] [] t135753 = true := by
  decide +kernel
def t135752 : CertTree := (.branch false t170787 [(2,t170788),(4,t170789)])
theorem t135752_ok : checkTreeNode 12 85 12 [1,3,0,6,0,11,10,8,9,5,2] [] [] t135752 = true := by
  dsimp only [t135752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170787_ok,t170788_ok,t170789_ok]
  decide +kernel
def t135751 : CertTree := (.conflictDup 3 5 7 9)
theorem t135751_ok : checkTreeNode 12 85 12 [1,3,0,6,11,0,10,8,9,5,2] [] [] t135751 = true := by
  decide +kernel
def t135750 : CertTree := (.conflictDup 1 3 8 10)
theorem t135750_ok : checkTreeNode 12 85 12 [1,3,11,6,0,0,10,8,9,5,2] [] [] t135750 = true := by
  decide +kernel
def t135749 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t135749_ok : checkTreeNode 12 85 12 [1,3,0,6,0,0,10,8,9,5,2] [11] [] t135749 = true := by
  decide +kernel
def t135748 : CertTree := (.branch false t170784 [(2,t170785),(4,t170786)])
theorem t135748_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,11,8,9,5,2] [] [] t135748 = true := by
  dsimp only [t135748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170784_ok,t170785_ok,t170786_ok]
  decide +kernel
def t135747 : CertTree := (.conflictDup 3 5 7 9)
theorem t135747_ok : checkTreeNode 12 85 12 [1,3,0,6,11,10,0,8,9,5,2] [] [] t135747 = true := by
  decide +kernel
def t135746 : CertTree := (.conflictDup 1 3 8 10)
theorem t135746_ok : checkTreeNode 12 85 12 [1,3,11,6,0,10,0,8,9,5,2] [] [] t135746 = true := by
  decide +kernel
def t135745 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135745_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,0,8,9,5,2] [11] [] t135745 = true := by
  decide +kernel
def t135744 : CertTree := (.conflictDup 5 7 7 9)
theorem t135744_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,9,8,11,5,2] [] [] t135744 = true := by
  decide +kernel
def t135743 : CertTree := (.conflictDup 3 5 6 8)
theorem t135743_ok : checkTreeNode 12 85 12 [1,3,0,6,11,10,9,8,0,5,2] [] [] t135743 = true := by
  decide +kernel
def t135742 : CertTree := (.conflictDup 2 4 6 8)
theorem t135742_ok : checkTreeNode 12 85 12 [1,3,11,6,0,10,9,8,0,5,2] [] [] t135742 = true := by
  decide +kernel
def t135741 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135741_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,9,8,0,5,2] [11] [] t135741 = true := by
  decide +kernel
def t135740 : CertTree := (.conflictDup 3 5 8 10)
theorem t135740_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,9,8,11,5,2] [] [] t135740 = true := by
  decide +kernel
def t135739 : CertTree := (.branch false t170781 [(2,t170782),(8,t170783)])
theorem t135739_ok : checkTreeNode 12 85 12 [1,3,0,6,10,11,9,8,0,5,2] [] [] t135739 = true := by
  dsimp only [t135739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170781_ok,t170782_ok,t170783_ok]
  decide +kernel
def t135738 : CertTree := (.conflictDup 2 4 6 8)
theorem t135738_ok : checkTreeNode 12 85 12 [1,3,11,6,10,0,9,8,0,5,2] [] [] t135738 = true := by
  decide +kernel
def t135737 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135737_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,9,8,0,5,2] [11] [] t135737 = true := by
  decide +kernel
def t135736 : CertTree := (.conflictDup 2 4 8 10)
theorem t135736_ok : checkTreeNode 12 85 12 [1,3,10,6,0,0,9,8,11,5,2] [] [] t135736 = true := by
  decide +kernel
def t135735 : CertTree := (.conflictDup 0 4 5 7)
theorem t135735_ok : checkTreeNode 12 85 12 [1,3,10,6,0,11,9,8,0,5,2] [] [] t135735 = true := by
  decide +kernel
def t135734 : CertTree := (.conflictDup 3 5 6 8)
theorem t135734_ok : checkTreeNode 12 85 12 [1,3,10,6,11,0,9,8,0,5,2] [] [] t135734 = true := by
  decide +kernel
def t135733 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t135733_ok : checkTreeNode 12 85 12 [1,3,10,6,0,0,9,8,0,5,2] [11] [] t135733 = true := by
  decide +kernel
def t135732 : CertTree := (.branch false t170778 [(2,t170779),(4,t170780)])
theorem t135732_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,11,8,10,5,2] [] [] t135732 = true := by
  dsimp only [t135732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170778_ok,t170779_ok,t170780_ok]
  decide +kernel
def t135731 : CertTree := (.conflictDup 3 5 8 11)
theorem t135731_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,0,8,10,5,2] [] [] t135731 = true := by
  decide +kernel
def t135730 : CertTree := (.conflictDup 2 4 8 11)
theorem t135730_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,0,8,10,5,2] [] [] t135730 = true := by
  decide +kernel
def t135729 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135729_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,0,8,10,5,2] [11] [] t135729 = true := by
  decide +kernel
def t135728 : CertTree := (.conflictDup 6 8 8 11)
theorem t135728_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,10,8,11,5,2] [] [] t135728 = true := by
  decide +kernel
def t135727 : CertTree := (.branch false t170775 [(2,t170776),(8,t170777)])
theorem t135727_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,10,8,0,5,2] [] [] t135727 = true := by
  dsimp only [t135727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170775_ok,t170776_ok,t170777_ok]
  decide +kernel
def t135726 : CertTree := (.branch false t170772 [(4,t170773),(8,t170774)])
theorem t135726_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,10,8,0,5,2] [] [] t135726 = true := by
  dsimp only [t135726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170772_ok,t170773_ok,t170774_ok]
  decide +kernel
def t135725 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t135725_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,10,8,0,5,2] [11] [] t135725 = true := by
  decide +kernel
def t135724 : CertTree := (.conflictDup 3 5 8 10)
theorem t135724_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,0,8,11,5,2] [] [] t135724 = true := by
  decide +kernel
def t135723 : CertTree := (.conflictDup 4 6 6 8)
theorem t135723_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,11,8,0,5,2] [] [] t135723 = true := by
  decide +kernel
def t135722 : CertTree := (.branch false t170769 [(6,t170770),(8,t170771)])
theorem t135722_ok : checkTreeNode 12 85 12 [1,3,11,6,10,9,0,8,0,5,2] [] [] t135722 = true := by
  dsimp only [t135722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170769_ok,t170770_ok,t170771_ok]
  decide +kernel
def t135721 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135721_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,0,8,0,5,2] [11] [] t135721 = true := by
  decide +kernel
def t135720 : CertTree := (.conflictDup 2 4 8 10)
theorem t135720_ok : checkTreeNode 12 85 12 [1,3,10,6,0,9,0,8,11,5,2] [] [] t135720 = true := by
  decide +kernel
def t135719 : CertTree := (.conflictDup 1 4 6 8)
theorem t135719_ok : checkTreeNode 12 85 12 [1,3,10,6,0,9,11,8,0,5,2] [] [] t135719 = true := by
  decide +kernel
def t135718 : CertTree := (.conflictDup 0 4 4 6)
theorem t135718_ok : checkTreeNode 12 85 12 [1,3,10,6,11,9,0,8,0,5,2] [] [] t135718 = true := by
  decide +kernel
def t135717 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t135717_ok : checkTreeNode 12 85 12 [1,3,10,6,0,9,0,8,0,5,2] [11] [] t135717 = true := by
  decide +kernel
def t135716 : CertTree := (.conflictDup 6 8 8 11)
theorem t135716_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,10,8,11,5,2] [] [] t135716 = true := by
  decide +kernel
def t135715 : CertTree := (.branch false t170766 [(2,t170767),(8,t170768)])
theorem t135715_ok : checkTreeNode 12 85 12 [1,3,0,6,9,11,10,8,0,5,2] [] [] t135715 = true := by
  dsimp only [t135715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170766_ok,t170767_ok,t170768_ok]
  decide +kernel
def t135714 : CertTree := (.conflictDup 0 3 3 5)
theorem t135714_ok : checkTreeNode 12 85 12 [1,3,11,6,9,0,10,8,0,5,2] [] [] t135714 = true := by
  decide +kernel
def t135713 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t135713_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,10,8,0,5,2] [11] [] t135713 = true := by
  decide +kernel
def t135712 : CertTree := (.conflictDup 4 6 7 9)
theorem t135712_ok : checkTreeNode 12 85 12 [1,3,0,6,9,10,0,8,11,5,2] [] [] t135712 = true := by
  decide +kernel
def t135711 : CertTree := (.conflictDup 4 6 6 8)
theorem t135711_ok : checkTreeNode 12 85 12 [1,3,0,6,9,10,11,8,0,5,2] [] [] t135711 = true := by
  decide +kernel
def t135710 : CertTree := (.conflictDup 0 3 3 5)
theorem t135710_ok : checkTreeNode 12 85 12 [1,3,11,6,9,10,0,8,0,5,2] [] [] t135710 = true := by
  decide +kernel
def t135709 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135709_ok : checkTreeNode 12 85 12 [1,3,0,6,9,10,0,8,0,5,2] [11] [] t135709 = true := by
  decide +kernel
def t97618 : CertTree := (.branch false t135817 [(2,t135818),(5,t135819),(6,t135820)])
theorem t97618_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,0,9,10,5,2] [] [] t97618 = true := by
  dsimp only [t97618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135817_ok,t135818_ok,t135819_ok,t135820_ok]
  decide +kernel
def t97617 : CertTree := (.branch false t135813 [(2,t135814),(5,t135815),(8,t135816)])
theorem t97617_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,10,9,0,5,2] [] [] t97617 = true := by
  dsimp only [t97617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135813_ok,t135814_ok,t135815_ok,t135816_ok]
  decide +kernel
def t97616 : CertTree := (.branch false t135809 [(2,t135810),(6,t135811),(8,t135812)])
theorem t97616_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,0,9,0,5,2] [] [] t97616 = true := by
  dsimp only [t97616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135809_ok,t135810_ok,t135811_ok,t135812_ok]
  decide +kernel
def t97615 : CertTree := (.conflictDup 0 3 3 5)
theorem t97615_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,0,9,0,5,2] [] [] t97615 = true := by
  decide +kernel
def t97614 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97614_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,0,9,0,5,2] [10] [] t97614 = true := by
  decide +kernel
def t97613 : CertTree := (.branch false t135805 [(2,t135806),(5,t135807),(7,t135808)])
theorem t97613_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,9,0,10,5,2] [] [] t97613 = true := by
  dsimp only [t97613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135805_ok,t135806_ok,t135807_ok,t135808_ok]
  decide +kernel
def t97612 : CertTree := (.branch false t135801 [(2,t135802),(5,t135803),(8,t135804)])
theorem t97612_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,9,10,0,5,2] [] [] t97612 = true := by
  dsimp only [t97612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135801_ok,t135802_ok,t135803_ok,t135804_ok]
  decide +kernel
def t97611 : CertTree := (.branch false t135797 [(2,t135798),(7,t135799),(8,t135800)])
theorem t97611_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,9,0,0,5,2] [] [] t97611 = true := by
  dsimp only [t97611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135797_ok,t135798_ok,t135799_ok,t135800_ok]
  decide +kernel
def t97610 : CertTree := (.conflictDup 0 3 3 5)
theorem t97610_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,9,0,0,5,2] [] [] t97610 = true := by
  decide +kernel
def t97609 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t97609_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,9,0,0,5,2] [10] [] t97609 = true := by
  decide +kernel
def t97608 : CertTree := (.conflictDup 4 6 8 10)
theorem t97608_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,0,0,10,5,2] [] [] t97608 = true := by
  decide +kernel
def t97607 : CertTree := (.branch false t135793 [(2,t135794),(6,t135795),(8,t135796)])
theorem t97607_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,0,10,0,5,2] [] [] t97607 = true := by
  dsimp only [t97607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135793_ok,t135794_ok,t135795_ok,t135796_ok]
  decide +kernel
def t97606 : CertTree := (.branch false t135789 [(2,t135790),(7,t135791),(8,t135792)])
theorem t97606_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,10,0,0,5,2] [] [] t97606 = true := by
  dsimp only [t97606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135789_ok,t135790_ok,t135791_ok,t135792_ok]
  decide +kernel
def t97605 : CertTree := (.conflictDup 0 3 3 5)
theorem t97605_ok : checkTreeNode 12 85 11 [1,3,10,8,6,9,0,0,0,5,2] [] [] t97605 = true := by
  decide +kernel
def t97604 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t97604_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,0,0,0,5,2] [10] [] t97604 = true := by
  decide +kernel
def t97603 : CertTree := (.branch false t135785 [(2,t135786),(4,t135787),(5,t135788)])
theorem t97603_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,10,9,8,5,2] [] [] t97603 = true := by
  dsimp only [t97603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135785_ok,t135786_ok,t135787_ok,t135788_ok]
  decide +kernel
def t97602 : CertTree := (.branch false t135781 [(2,t135782),(4,t135783),(6,t135784)])
theorem t97602_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,0,9,8,5,2] [] [] t97602 = true := by
  dsimp only [t97602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135781_ok,t135782_ok,t135783_ok,t135784_ok]
  decide +kernel
def t97601 : CertTree := (.branch false t135777 [(2,t135778),(5,t135779),(6,t135780)])
theorem t97601_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,0,9,8,5,2] [] [] t97601 = true := by
  dsimp only [t97601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135777_ok,t135778_ok,t135779_ok,t135780_ok]
  decide +kernel
def t97600 : CertTree := (.conflictDup 1 3 8 10)
theorem t97600_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,0,9,8,5,2] [] [] t97600 = true := by
  decide +kernel
def t97599 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t97599_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,0,9,8,5,2] [10] [] t97599 = true := by
  decide +kernel
def t97598 : CertTree := (.branch false t135773 [(2,t135774),(4,t135775),(5,t135776)])
theorem t97598_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,9,10,8,5,2] [] [] t97598 = true := by
  dsimp only [t97598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135773_ok,t135774_ok,t135775_ok,t135776_ok]
  decide +kernel
def t97597 : CertTree := (.branch false t135769 [(2,t135770),(4,t135771),(7,t135772)])
theorem t97597_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,9,0,8,5,2] [] [] t97597 = true := by
  dsimp only [t97597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135769_ok,t135770_ok,t135771_ok,t135772_ok]
  decide +kernel
def t97596 : CertTree := (.branch false t135765 [(2,t135766),(5,t135767),(7,t135768)])
theorem t97596_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,9,0,8,5,2] [] [] t97596 = true := by
  dsimp only [t97596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135765_ok,t135766_ok,t135767_ok,t135768_ok]
  decide +kernel
def t97595 : CertTree := (.conflictDup 1 3 8 10)
theorem t97595_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,9,0,8,5,2] [] [] t97595 = true := by
  decide +kernel
def t97594 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t97594_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,9,0,8,5,2] [10] [] t97594 = true := by
  decide +kernel
def t97593 : CertTree := (.branch false t135761 [(2,t135762),(4,t135763),(6,t135764)])
theorem t97593_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,0,10,8,5,2] [] [] t97593 = true := by
  dsimp only [t97593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135761_ok,t135762_ok,t135763_ok,t135764_ok]
  decide +kernel
def t97592 : CertTree := (.branch false t135757 [(2,t135758),(4,t135759),(7,t135760)])
theorem t97592_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,10,0,8,5,2] [] [] t97592 = true := by
  dsimp only [t97592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135757_ok,t135758_ok,t135759_ok,t135760_ok]
  decide +kernel
def t97591 : CertTree := (.branch false t135753 [(2,t135754),(6,t135755),(7,t135756)])
theorem t97591_ok : checkTreeNode 12 85 11 [1,3,0,6,10,9,0,0,8,5,2] [] [] t97591 = true := by
  dsimp only [t97591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135753_ok,t135754_ok,t135755_ok,t135756_ok]
  decide +kernel
def t97590 : CertTree := (.conflictDup 1 3 8 10)
theorem t97590_ok : checkTreeNode 12 85 11 [1,3,10,6,0,9,0,0,8,5,2] [] [] t97590 = true := by
  decide +kernel
def t97589 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t97589_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,0,0,8,5,2] [10] [] t97589 = true := by
  decide +kernel
def t97588 : CertTree := (.branch false t135749 [(2,t135750),(4,t135751),(5,t135752)])
theorem t97588_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,10,8,9,5,2] [] [] t97588 = true := by
  dsimp only [t97588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135749_ok,t135750_ok,t135751_ok,t135752_ok]
  decide +kernel
def t97587 : CertTree := (.branch false t135745 [(2,t135746),(4,t135747),(6,t135748)])
theorem t97587_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,0,8,9,5,2] [] [] t97587 = true := by
  dsimp only [t97587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135745_ok,t135746_ok,t135747_ok,t135748_ok]
  decide +kernel
def t97586 : CertTree := (.conflictDup 3 5 8 11)
theorem t97586_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,0,8,9,5,2] [] [] t97586 = true := by
  decide +kernel
def t97585 : CertTree := (.conflictDup 2 4 8 11)
theorem t97585_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,0,8,9,5,2] [] [] t97585 = true := by
  decide +kernel
def t97584 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t97584_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,0,8,9,5,2] [10] [] t97584 = true := by
  decide +kernel
def t97583 : CertTree := (.conflictDup 6 8 8 11)
theorem t97583_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,9,8,10,5,2] [] [] t97583 = true := by
  decide +kernel
def t97582 : CertTree := (.branch false t135741 [(2,t135742),(4,t135743),(8,t135744)])
theorem t97582_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,9,8,0,5,2] [] [] t97582 = true := by
  dsimp only [t97582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135741_ok,t135742_ok,t135743_ok,t135744_ok]
  decide +kernel
def t97581 : CertTree := (.branch false t135737 [(2,t135738),(5,t135739),(8,t135740)])
theorem t97581_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,9,8,0,5,2] [] [] t97581 = true := by
  dsimp only [t97581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135737_ok,t135738_ok,t135739_ok,t135740_ok]
  decide +kernel
def t97580 : CertTree := (.branch false t135733 [(4,t135734),(5,t135735),(8,t135736)])
theorem t97580_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,9,8,0,5,2] [] [] t97580 = true := by
  dsimp only [t97580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135733_ok,t135734_ok,t135735_ok,t135736_ok]
  decide +kernel
def t97579 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97579_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,9,8,0,5,2] [10] [] t97579 = true := by
  decide +kernel
def t97578 : CertTree := (.branch false t135729 [(2,t135730),(4,t135731),(6,t135732)])
theorem t97578_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,0,8,10,5,2] [] [] t97578 = true := by
  dsimp only [t97578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135729_ok,t135730_ok,t135731_ok,t135732_ok]
  decide +kernel
def t97577 : CertTree := (.branch false t135725 [(2,t135726),(4,t135727),(8,t135728)])
theorem t97577_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,10,8,0,5,2] [] [] t97577 = true := by
  dsimp only [t97577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135725_ok,t135726_ok,t135727_ok,t135728_ok]
  decide +kernel
def t97576 : CertTree := (.branch false t135721 [(2,t135722),(6,t135723),(8,t135724)])
theorem t97576_ok : checkTreeNode 12 85 11 [1,3,0,6,10,9,0,8,0,5,2] [] [] t97576 = true := by
  dsimp only [t97576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135721_ok,t135722_ok,t135723_ok,t135724_ok]
  decide +kernel
def t97575 : CertTree := (.branch false t135717 [(4,t135718),(6,t135719),(8,t135720)])
theorem t97575_ok : checkTreeNode 12 85 11 [1,3,10,6,0,9,0,8,0,5,2] [] [] t97575 = true := by
  dsimp only [t97575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135717_ok,t135718_ok,t135719_ok,t135720_ok]
  decide +kernel
def t97574 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97574_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,0,8,0,5,2] [10] [] t97574 = true := by
  decide +kernel
def t97573 : CertTree := (.conflictDup 3 5 8 10)
theorem t97573_ok : checkTreeNode 12 85 11 [1,3,0,6,9,0,0,8,10,5,2] [] [] t97573 = true := by
  decide +kernel
def t97572 : CertTree := (.branch false t135713 [(2,t135714),(5,t135715),(8,t135716)])
theorem t97572_ok : checkTreeNode 12 85 11 [1,3,0,6,9,0,10,8,0,5,2] [] [] t97572 = true := by
  dsimp only [t97572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135713_ok,t135714_ok,t135715_ok,t135716_ok]
  decide +kernel
def t97571 : CertTree := (.branch false t135709 [(2,t135710),(6,t135711),(8,t135712)])
theorem t97571_ok : checkTreeNode 12 85 11 [1,3,0,6,9,10,0,8,0,5,2] [] [] t97571 = true := by
  dsimp only [t97571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135709_ok,t135710_ok,t135711_ok,t135712_ok]
  decide +kernel
def t97570 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t97570_ok : checkTreeNode 12 85 11 [1,3,10,6,9,0,0,8,0,5,2] [] [] t97570 = true := by
  decide +kernel
def t97569 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97569_ok : checkTreeNode 12 85 11 [1,3,0,6,9,0,0,8,0,5,2] [10] [] t97569 = true := by
  decide +kernel
def t59923 : CertTree := (.conflictDup 3 5 8 10)
theorem t59923_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,0,0,9,5,2] [] [] t59923 = true := by
  decide +kernel
def t59922 : CertTree := (.branch false t97614 [(2,t97615),(5,t97616),(6,t97617),(8,t97618)])
theorem t59922_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,0,9,0,5,2] [] [] t59922 = true := by
  dsimp only [t59922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97614_ok,t97615_ok,t97616_ok,t97617_ok,t97618_ok]
  decide +kernel
def t59921 : CertTree := (.branch false t97609 [(2,t97610),(5,t97611),(7,t97612),(8,t97613)])
theorem t59921_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,9,0,0,5,2] [] [] t59921 = true := by
  dsimp only [t59921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97609_ok,t97610_ok,t97611_ok,t97612_ok,t97613_ok]
  decide +kernel
def t59920 : CertTree := (.branch false t97604 [(2,t97605),(6,t97606),(7,t97607),(8,t97608)])
theorem t59920_ok : checkTreeNode 12 85 10 [1,3,0,8,6,9,0,0,0,5,2] [] [] t59920 = true := by
  dsimp only [t59920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97604_ok,t97605_ok,t97606_ok,t97607_ok,t97608_ok]
  decide +kernel
def t59919 : CertTree := (.dual 6 [(1,p 0x175d14473143188)] [])
theorem t59919_ok : checkTreeNode 12 85 10 [1,3,9,8,6,0,0,0,0,5,2] [] [] t59919 = true := by
  decide +kernel
def t59918 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t59918_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,0,0,0,5,2] [9] [] t59918 = true := by
  decide +kernel
def t59917 : CertTree := (.branch false t97599 [(2,t97600),(4,t97601),(5,t97602),(6,t97603)])
theorem t59917_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,0,9,8,5,2] [] [] t59917 = true := by
  dsimp only [t59917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97599_ok,t97600_ok,t97601_ok,t97602_ok,t97603_ok]
  decide +kernel
def t59916 : CertTree := (.branch false t97594 [(2,t97595),(4,t97596),(5,t97597),(7,t97598)])
theorem t59916_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,9,0,8,5,2] [] [] t59916 = true := by
  dsimp only [t59916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97594_ok,t97595_ok,t97596_ok,t97597_ok,t97598_ok]
  decide +kernel
def t59915 : CertTree := (.branch false t97589 [(2,t97590),(4,t97591),(6,t97592),(7,t97593)])
theorem t59915_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,0,0,8,5,2] [] [] t59915 = true := by
  dsimp only [t59915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97589_ok,t97590_ok,t97591_ok,t97592_ok,t97593_ok]
  decide +kernel
def t59914 : CertTree := (.conflictDup 3 5 8 11)
theorem t59914_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,0,0,8,5,2] [] [] t59914 = true := by
  decide +kernel
def t59913 : CertTree := (.conflictDup 2 4 8 11)
theorem t59913_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,0,0,8,5,2] [] [] t59913 = true := by
  decide +kernel
def t59912 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t59912_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,0,0,8,5,2] [9] [] t59912 = true := by
  decide +kernel
def t59911 : CertTree := (.branch false t97584 [(2,t97585),(4,t97586),(5,t97587),(6,t97588)])
theorem t59911_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,0,8,9,5,2] [] [] t59911 = true := by
  dsimp only [t59911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97584_ok,t97585_ok,t97586_ok,t97587_ok,t97588_ok]
  decide +kernel
def t59910 : CertTree := (.branch false t97579 [(2,t97580),(4,t97581),(5,t97582),(8,t97583)])
theorem t59910_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,9,8,0,5,2] [] [] t59910 = true := by
  dsimp only [t59910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97579_ok,t97580_ok,t97581_ok,t97582_ok,t97583_ok]
  decide +kernel
def t59909 : CertTree := (.branch false t97574 [(2,t97575),(4,t97576),(6,t97577),(8,t97578)])
theorem t59909_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,0,8,0,5,2] [] [] t59909 = true := by
  dsimp only [t59909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97574_ok,t97575_ok,t97576_ok,t97577_ok,t97578_ok]
  decide +kernel
def t59908 : CertTree := (.branch false t97569 [(2,t97570),(5,t97571),(6,t97572),(8,t97573)])
theorem t59908_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,0,8,0,5,2] [] [] t59908 = true := by
  dsimp only [t59908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97569_ok,t97570_ok,t97571_ok,t97572_ok,t97573_ok]
  decide +kernel
def t59907 : CertTree := (.dual 5 [(1,p 0x1729282279a2948),(2,p 0x79a294a)] [])
theorem t59907_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,0,8,0,5,2] [] [] t59907 = true := by
  decide +kernel
def t59906 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59906_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,0,8,0,5,2] [9] [] t59906 = true := by
  decide +kernel
def t31680 : CertTree := (.branch false t59918 [(2,t59919),(5,t59920),(6,t59921),(7,t59922),(8,t59923)])
theorem t31680_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,0,0,0,5,2] [] [] t31680 = true := by
  dsimp only [t31680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59918_ok,t59919_ok,t59920_ok,t59921_ok,t59922_ok,t59923_ok]
  decide +kernel
def t31679 : CertTree := (.dual 1 [(1,p 0x4d13c63182108)] [])
theorem t31679_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,0,0,0,5,2] [] [] t31679 = true := by
  decide +kernel
def t31678 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t31678_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,0,0,5,2] [8] [] t31678 = true := by
  decide +kernel
def t31677 : CertTree := (.branch false t59912 [(2,t59913),(4,t59914),(5,t59915),(6,t59916),(7,t59917)])
theorem t31677_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,0,8,5,2] [] [] t31677 = true := by
  dsimp only [t31677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59912_ok,t59913_ok,t59914_ok,t59915_ok,t59916_ok,t59917_ok]
  decide +kernel
def t31676 : CertTree := (.branch false t59906 [(2,t59907),(4,t59908),(5,t59909),(6,t59910),(8,t59911)])
theorem t31676_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,8,0,5,2] [] [] t31676 = true := by
  dsimp only [t31676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59906_ok,t59907_ok,t59908_ok,t59909_ok,t59910_ok,t59911_ok]
  decide +kernel
end Pure12L85
