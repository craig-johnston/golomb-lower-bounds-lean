import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207052 : CertTree := (.conflictDup 3 6 6 8)
theorem t207052_ok : checkTreeNode 12 85 15 [2,1,0,6,7,11,10,14,8,4,5] [] [] t207052 = true := by
  decide +kernel
def t207051 : CertTree := (.conflictDup 0 3 8 11)
theorem t207051_ok : checkTreeNode 12 85 15 [2,1,14,6,7,11,10,0,8,4,5] [] [] t207051 = true := by
  decide +kernel
def t207050 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207050_ok : checkTreeNode 12 85 15 [2,1,0,6,7,11,10,0,8,4,5] [14] [] t207050 = true := by
  decide +kernel
def t198665 : CertTree := (.conflictDup 4 6 7 10)
theorem t198665_ok : checkTreeNode 12 85 14 [2,1,0,6,10,13,7,11,8,4,5] [] [] t198665 = true := by
  decide +kernel
def t198664 : CertTree := (.conflictDup 2 4 7 9)
theorem t198664_ok : checkTreeNode 12 85 14 [2,1,13,6,10,0,7,11,8,4,5] [] [] t198664 = true := by
  decide +kernel
def t198663 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198663_ok : checkTreeNode 12 85 14 [2,1,0,6,10,0,7,11,8,4,5] [13] [] t198663 = true := by
  decide +kernel
def t198662 : CertTree := (.conflictDup 4 6 7 9)
theorem t198662_ok : checkTreeNode 12 85 14 [2,1,0,6,10,11,7,13,8,4,5] [] [] t198662 = true := by
  decide +kernel
def t198661 : CertTree := (.conflictDup 0 3 3 5)
theorem t198661_ok : checkTreeNode 12 85 14 [2,1,13,6,10,11,7,0,8,4,5] [] [] t198661 = true := by
  decide +kernel
def t198660 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198660_ok : checkTreeNode 12 85 14 [2,1,0,6,10,11,7,0,8,4,5] [13] [] t198660 = true := by
  decide +kernel
def t198659 : CertTree := (.conflictDup 1 4 8 11)
theorem t198659_ok : checkTreeNode 12 85 14 [2,1,13,6,8,10,7,12,11,4,5] [] [] t198659 = true := by
  decide +kernel
def t198658 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t198658_ok : checkTreeNode 12 85 14 [2,1,0,6,8,10,7,12,11,4,5] [13] [] t198658 = true := by
  decide +kernel
def t198657 : CertTree := (.branch false t207050 [(2,t207051),(7,t207052)])
theorem t198657_ok : checkTreeNode 12 85 14 [2,1,0,6,7,11,10,0,8,4,5] [] [] t198657 = true := by
  dsimp only [t198657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207050_ok,t207051_ok,t207052_ok]
  decide +kernel
def t179809 : CertTree := (.conflictDup 4 6 8 11)
theorem t179809_ok : checkTreeNode 12 85 13 [2,1,0,6,11,10,8,7,12,4,5] [] [] t179809 = true := by
  decide +kernel
def t179808 : CertTree := (.conflictDup 0 3 6 8)
theorem t179808_ok : checkTreeNode 12 85 13 [2,1,12,6,11,10,8,7,0,4,5] [] [] t179808 = true := by
  decide +kernel
def t179807 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179807_ok : checkTreeNode 12 85 13 [2,1,0,6,11,10,8,7,0,4,5] [12] [] t179807 = true := by
  decide +kernel
def t179806 : CertTree := (.conflictDup 4 6 8 11)
theorem t179806_ok : checkTreeNode 12 85 13 [2,1,0,6,10,11,8,7,12,4,5] [] [] t179806 = true := by
  decide +kernel
def t179805 : CertTree := (.conflictDup 0 3 6 8)
theorem t179805_ok : checkTreeNode 12 85 13 [2,1,12,6,10,11,8,7,0,4,5] [] [] t179805 = true := by
  decide +kernel
def t179804 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179804_ok : checkTreeNode 12 85 13 [2,1,0,6,10,11,8,7,0,4,5] [12] [] t179804 = true := by
  decide +kernel
def t179803 : CertTree := (.conflictDup 4 6 8 11)
theorem t179803_ok : checkTreeNode 12 85 13 [2,1,0,6,8,12,10,7,11,4,5] [] [] t179803 = true := by
  decide +kernel
def t179802 : CertTree := (.conflictDup 0 3 8 10)
theorem t179802_ok : checkTreeNode 12 85 13 [2,1,12,6,8,0,10,7,11,4,5] [] [] t179802 = true := by
  decide +kernel
def t179801 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179801_ok : checkTreeNode 12 85 13 [2,1,0,6,8,0,10,7,11,4,5] [12] [] t179801 = true := by
  decide +kernel
def t179800 : CertTree := (.conflictDup 5 7 8 11)
theorem t179800_ok : checkTreeNode 12 85 13 [2,1,0,6,8,11,10,7,12,4,5] [] [] t179800 = true := by
  decide +kernel
def t179799 : CertTree := (.conflictDup 0 4 5 7)
theorem t179799_ok : checkTreeNode 12 85 13 [2,1,12,6,8,11,10,7,0,4,5] [] [] t179799 = true := by
  decide +kernel
def t179798 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179798_ok : checkTreeNode 12 85 13 [2,1,0,6,8,11,10,7,0,4,5] [12] [] t179798 = true := by
  decide +kernel
def t179797 : CertTree := (.branch false t198663 [(2,t198664),(5,t198665)])
theorem t179797_ok : checkTreeNode 12 85 13 [2,1,0,6,10,0,7,11,8,4,5] [] [] t179797 = true := by
  dsimp only [t179797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198663_ok,t198664_ok,t198665_ok]
  decide +kernel
def t179796 : CertTree := (.branch false t198660 [(2,t198661),(7,t198662)])
theorem t179796_ok : checkTreeNode 12 85 13 [2,1,0,6,10,11,7,0,8,4,5] [] [] t179796 = true := by
  dsimp only [t179796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198660_ok,t198661_ok,t198662_ok]
  decide +kernel
def t179795 : CertTree := (.conflictDup 4 6 8 11)
theorem t179795_ok : checkTreeNode 12 85 13 [2,1,0,6,10,11,7,8,12,4,5] [] [] t179795 = true := by
  decide +kernel
def t179794 : CertTree := (.conflictDup 0 3 6 8)
theorem t179794_ok : checkTreeNode 12 85 13 [2,1,12,6,10,11,7,8,0,4,5] [] [] t179794 = true := by
  decide +kernel
def t179793 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179793_ok : checkTreeNode 12 85 13 [2,1,0,6,10,11,7,8,0,4,5] [12] [] t179793 = true := by
  decide +kernel
def t179792 : CertTree := (.conflictDup 3 5 6 8)
theorem t179792_ok : checkTreeNode 12 85 13 [2,1,0,6,12,8,7,11,10,4,5] [] [] t179792 = true := by
  decide +kernel
def t179791 : CertTree := (.conflictDup 1 4 8 11)
theorem t179791_ok : checkTreeNode 12 85 13 [2,1,12,6,0,8,7,11,10,4,5] [] [] t179791 = true := by
  decide +kernel
def t179790 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179790_ok : checkTreeNode 12 85 13 [2,1,0,6,0,8,7,11,10,4,5] [12] [] t179790 = true := by
  decide +kernel
def t179789 : CertTree := (.conflictDup 4 6 8 11)
theorem t179789_ok : checkTreeNode 12 85 13 [2,1,0,6,8,12,7,10,11,4,5] [] [] t179789 = true := by
  decide +kernel
def t179788 : CertTree := (.conflictDup 0 3 8 10)
theorem t179788_ok : checkTreeNode 12 85 13 [2,1,12,6,8,0,7,10,11,4,5] [] [] t179788 = true := by
  decide +kernel
def t179787 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179787_ok : checkTreeNode 12 85 13 [2,1,0,6,8,0,7,10,11,4,5] [12] [] t179787 = true := by
  decide +kernel
def t179786 : CertTree := (.conflictDup 4 7 7 10)
theorem t179786_ok : checkTreeNode 12 85 13 [2,1,0,6,8,11,7,10,12,4,5] [] [] t179786 = true := by
  decide +kernel
def t179785 : CertTree := (.conflictDup 2 4 5 7)
theorem t179785_ok : checkTreeNode 12 85 13 [2,1,12,6,8,11,7,10,0,4,5] [] [] t179785 = true := by
  decide +kernel
def t179784 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179784_ok : checkTreeNode 12 85 13 [2,1,0,6,8,11,7,10,0,4,5] [12] [] t179784 = true := by
  decide +kernel
def t179783 : CertTree := (.branch false t198658 [(2,t198659)])
theorem t179783_ok : checkTreeNode 12 85 13 [2,1,0,6,8,10,7,12,11,4,5] [] [] t179783 = true := by
  dsimp only [t179783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198658_ok,t198659_ok]
  decide +kernel
def t179782 : CertTree := (.conflictDup 0 3 8 10)
theorem t179782_ok : checkTreeNode 12 85 13 [2,1,12,6,8,10,7,0,11,4,5] [] [] t179782 = true := by
  decide +kernel
def t179781 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179781_ok : checkTreeNode 12 85 13 [2,1,0,6,8,10,7,0,11,4,5] [12] [] t179781 = true := by
  decide +kernel
def t179780 : CertTree := (.conflictDup 4 6 7 9)
theorem t179780_ok : checkTreeNode 12 85 13 [2,1,0,6,12,7,10,8,11,4,5] [] [] t179780 = true := by
  decide +kernel
def t179779 : CertTree := (.conflictDup 0 3 8 10)
theorem t179779_ok : checkTreeNode 12 85 13 [2,1,12,6,0,7,10,8,11,4,5] [] [] t179779 = true := by
  decide +kernel
def t179778 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179778_ok : checkTreeNode 12 85 13 [2,1,0,6,0,7,10,8,11,4,5] [12] [] t179778 = true := by
  decide +kernel
def t179777 : CertTree := (.conflictDup 3 5 8 10)
theorem t179777_ok : checkTreeNode 12 85 13 [2,1,0,6,10,7,11,8,12,4,5] [] [] t179777 = true := by
  decide +kernel
def t179776 : CertTree := (.conflictDup 1 4 6 8)
theorem t179776_ok : checkTreeNode 12 85 13 [2,1,12,6,10,7,11,8,0,4,5] [] [] t179776 = true := by
  decide +kernel
def t179775 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179775_ok : checkTreeNode 12 85 13 [2,1,0,6,10,7,11,8,0,4,5] [12] [] t179775 = true := by
  decide +kernel
def t179774 : CertTree := (.conflictDup 4 7 7 10)
theorem t179774_ok : checkTreeNode 12 85 13 [2,1,0,6,11,7,8,12,10,4,5] [] [] t179774 = true := by
  decide +kernel
def t179773 : CertTree := (.conflictDup 1 4 8 11)
theorem t179773_ok : checkTreeNode 12 85 13 [2,1,12,6,11,7,8,0,10,4,5] [] [] t179773 = true := by
  decide +kernel
def t179772 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179772_ok : checkTreeNode 12 85 13 [2,1,0,6,11,7,8,0,10,4,5] [12] [] t179772 = true := by
  decide +kernel
def t179771 : CertTree := (.conflictDup 3 5 8 10)
theorem t179771_ok : checkTreeNode 12 85 13 [2,1,0,6,10,7,8,11,12,4,5] [] [] t179771 = true := by
  decide +kernel
def t179770 : CertTree := (.conflictDup 1 4 6 8)
theorem t179770_ok : checkTreeNode 12 85 13 [2,1,12,6,10,7,8,11,0,4,5] [] [] t179770 = true := by
  decide +kernel
def t179769 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179769_ok : checkTreeNode 12 85 13 [2,1,0,6,10,7,8,11,0,4,5] [12] [] t179769 = true := by
  decide +kernel
def t179768 : CertTree := (.advance 3 5 t198657)
theorem t179768_ok : checkTreeNode 12 85 13 [2,1,0,6,7,11,10,0,8,4,5] [] [] t179768 = true := by
  dsimp only [t179768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198657_ok]
  decide +kernel
def t179767 : CertTree := (.conflictDup 4 6 7 9)
theorem t179767_ok : checkTreeNode 12 85 13 [2,1,0,6,7,12,10,8,11,4,5] [] [] t179767 = true := by
  decide +kernel
def t179766 : CertTree := (.conflictDup 0 3 8 10)
theorem t179766_ok : checkTreeNode 12 85 13 [2,1,12,6,7,0,10,8,11,4,5] [] [] t179766 = true := by
  decide +kernel
def t179765 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179765_ok : checkTreeNode 12 85 13 [2,1,0,6,7,0,10,8,11,4,5] [12] [] t179765 = true := by
  decide +kernel
def t179764 : CertTree := (.conflictDup 5 7 8 11)
theorem t179764_ok : checkTreeNode 12 85 13 [2,1,0,6,7,10,11,8,12,4,5] [] [] t179764 = true := by
  decide +kernel
def t179763 : CertTree := (.conflictDup 1 4 6 8)
theorem t179763_ok : checkTreeNode 12 85 13 [2,1,12,6,7,10,11,8,0,4,5] [] [] t179763 = true := by
  decide +kernel
def t179762 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179762_ok : checkTreeNode 12 85 13 [2,1,0,6,7,10,11,8,0,4,5] [12] [] t179762 = true := by
  decide +kernel
def t179761 : CertTree := (.conflictDup 5 7 8 11)
theorem t179761_ok : checkTreeNode 12 85 13 [2,1,0,6,7,12,8,10,11,4,5] [] [] t179761 = true := by
  decide +kernel
def t179760 : CertTree := (.conflictDup 0 3 8 10)
theorem t179760_ok : checkTreeNode 12 85 13 [2,1,12,6,7,0,8,10,11,4,5] [] [] t179760 = true := by
  decide +kernel
def t179759 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179759_ok : checkTreeNode 12 85 13 [2,1,0,6,7,0,8,10,11,4,5] [12] [] t179759 = true := by
  decide +kernel
def t179758 : CertTree := (.conflictDup 6 8 8 11)
theorem t179758_ok : checkTreeNode 12 85 13 [2,1,0,6,7,10,8,12,11,4,5] [] [] t179758 = true := by
  decide +kernel
def t179757 : CertTree := (.conflictDup 0 3 8 10)
theorem t179757_ok : checkTreeNode 12 85 13 [2,1,12,6,7,10,8,0,11,4,5] [] [] t179757 = true := by
  decide +kernel
def t179756 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179756_ok : checkTreeNode 12 85 13 [2,1,0,6,7,10,8,0,11,4,5] [12] [] t179756 = true := by
  decide +kernel
def t179755 : CertTree := (.conflictDup 3 6 7 9)
theorem t179755_ok : checkTreeNode 12 85 13 [2,1,0,6,7,10,8,11,12,4,5] [] [] t179755 = true := by
  decide +kernel
def t179754 : CertTree := (.conflictDup 1 4 6 8)
theorem t179754_ok : checkTreeNode 12 85 13 [2,1,12,6,7,10,8,11,0,4,5] [] [] t179754 = true := by
  decide +kernel
def t179753 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179753_ok : checkTreeNode 12 85 13 [2,1,0,6,7,10,8,11,0,4,5] [12] [] t179753 = true := by
  decide +kernel
def t147820 : CertTree := (.conflictDup 6 8 8 10)
theorem t147820_ok : checkTreeNode 12 85 12 [2,1,0,6,0,10,8,7,11,4,5] [] [] t147820 = true := by
  decide +kernel
def t147819 : CertTree := (.branch false t179807 [(2,t179808),(8,t179809)])
theorem t147819_ok : checkTreeNode 12 85 12 [2,1,0,6,11,10,8,7,0,4,5] [] [] t147819 = true := by
  dsimp only [t147819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179807_ok,t179808_ok,t179809_ok]
  decide +kernel
def t147818 : CertTree := (.conflictDup 1 4 5 7)
theorem t147818_ok : checkTreeNode 12 85 12 [2,1,11,6,0,10,8,7,0,4,5] [] [] t147818 = true := by
  decide +kernel
def t147817 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147817_ok : checkTreeNode 12 85 12 [2,1,0,6,0,10,8,7,0,4,5] [11] [] t147817 = true := by
  decide +kernel
def t147816 : CertTree := (.conflictDup 6 8 8 10)
theorem t147816_ok : checkTreeNode 12 85 12 [2,1,0,6,10,0,8,7,11,4,5] [] [] t147816 = true := by
  decide +kernel
def t147815 : CertTree := (.branch false t179804 [(2,t179805),(8,t179806)])
theorem t147815_ok : checkTreeNode 12 85 12 [2,1,0,6,10,11,8,7,0,4,5] [] [] t147815 = true := by
  dsimp only [t147815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179804_ok,t179805_ok,t179806_ok]
  decide +kernel
def t147814 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t147814_ok : checkTreeNode 12 85 12 [2,1,11,6,10,0,8,7,0,4,5] [] [] t147814 = true := by
  decide +kernel
def t147813 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t147813_ok : checkTreeNode 12 85 12 [2,1,0,6,10,0,8,7,0,4,5] [11] [] t147813 = true := by
  decide +kernel
def t147812 : CertTree := (.conflictDup 5 7 8 11)
theorem t147812_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,11,7,10,4,5] [] [] t147812 = true := by
  decide +kernel
def t147811 : CertTree := (.conflictDup 4 6 8 11)
theorem t147811_ok : checkTreeNode 12 85 12 [2,1,0,6,11,8,0,7,10,4,5] [] [] t147811 = true := by
  decide +kernel
def t147810 : CertTree := (.conflictDup 0 3 8 10)
theorem t147810_ok : checkTreeNode 12 85 12 [2,1,11,6,0,8,0,7,10,4,5] [] [] t147810 = true := by
  decide +kernel
def t147809 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t147809_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,0,7,10,4,5] [11] [] t147809 = true := by
  decide +kernel
def t147808 : CertTree := (.conflictDup 5 7 7 9)
theorem t147808_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,10,7,11,4,5] [] [] t147808 = true := by
  decide +kernel
def t147807 : CertTree := (.conflictDup 3 5 6 8)
theorem t147807_ok : checkTreeNode 12 85 12 [2,1,0,6,11,8,10,7,0,4,5] [] [] t147807 = true := by
  decide +kernel
def t147806 : CertTree := (.conflictDup 2 4 6 8)
theorem t147806_ok : checkTreeNode 12 85 12 [2,1,11,6,0,8,10,7,0,4,5] [] [] t147806 = true := by
  decide +kernel
def t147805 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147805_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,10,7,0,4,5] [11] [] t147805 = true := by
  decide +kernel
def t147804 : CertTree := (.conflictDup 4 6 7 9)
theorem t147804_ok : checkTreeNode 12 85 12 [2,1,0,6,10,8,0,7,11,4,5] [] [] t147804 = true := by
  decide +kernel
def t147803 : CertTree := (.conflictDup 4 6 6 8)
theorem t147803_ok : checkTreeNode 12 85 12 [2,1,0,6,10,8,11,7,0,4,5] [] [] t147803 = true := by
  decide +kernel
def t147802 : CertTree := (.conflictDup 1 4 4 6)
theorem t147802_ok : checkTreeNode 12 85 12 [2,1,11,6,10,8,0,7,0,4,5] [] [] t147802 = true := by
  decide +kernel
def t147801 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147801_ok : checkTreeNode 12 85 12 [2,1,0,6,10,8,0,7,0,4,5] [11] [] t147801 = true := by
  decide +kernel
def t147800 : CertTree := (.branch false t179801 [(2,t179802),(5,t179803)])
theorem t147800_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,10,7,11,4,5] [] [] t147800 = true := by
  dsimp only [t147800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179801_ok,t179802_ok,t179803_ok]
  decide +kernel
def t147799 : CertTree := (.branch false t179798 [(2,t179799),(8,t179800)])
theorem t147799_ok : checkTreeNode 12 85 12 [2,1,0,6,8,11,10,7,0,4,5] [] [] t147799 = true := by
  dsimp only [t147799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179798_ok,t179799_ok,t179800_ok]
  decide +kernel
def t147798 : CertTree := (.conflictDup 2 4 6 8)
theorem t147798_ok : checkTreeNode 12 85 12 [2,1,11,6,8,0,10,7,0,4,5] [] [] t147798 = true := by
  decide +kernel
def t147797 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t147797_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,10,7,0,4,5] [11] [] t147797 = true := by
  decide +kernel
def t147796 : CertTree := (.conflictDup 4 6 7 9)
theorem t147796_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,0,7,11,4,5] [] [] t147796 = true := by
  decide +kernel
def t147795 : CertTree := (.conflictDup 4 6 6 8)
theorem t147795_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,11,7,0,4,5] [] [] t147795 = true := by
  decide +kernel
def t147794 : CertTree := (.conflictDup 1 4 4 6)
theorem t147794_ok : checkTreeNode 12 85 12 [2,1,11,6,8,10,0,7,0,4,5] [] [] t147794 = true := by
  decide +kernel
def t147793 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147793_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,0,7,0,4,5] [11] [] t147793 = true := by
  decide +kernel
def t147792 : CertTree := (.advance 8 10 t179797)
theorem t147792_ok : checkTreeNode 12 85 12 [2,1,0,6,10,0,7,11,8,4,5] [] [] t147792 = true := by
  dsimp only [t147792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179797_ok]
  decide +kernel
def t147791 : CertTree := (.advance 8 10 t179796)
theorem t147791_ok : checkTreeNode 12 85 12 [2,1,0,6,10,11,7,0,8,4,5] [] [] t147791 = true := by
  dsimp only [t147791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179796_ok]
  decide +kernel
def t147790 : CertTree := (.conflictDup 2 4 8 11)
theorem t147790_ok : checkTreeNode 12 85 12 [2,1,11,6,10,0,7,0,8,4,5] [] [] t147790 = true := by
  decide +kernel
def t147789 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t147789_ok : checkTreeNode 12 85 12 [2,1,0,6,10,0,7,0,8,4,5] [11] [] t147789 = true := by
  decide +kernel
def t147788 : CertTree := (.conflictDup 6 8 8 10)
theorem t147788_ok : checkTreeNode 12 85 12 [2,1,0,6,0,10,7,8,11,4,5] [] [] t147788 = true := by
  decide +kernel
def t147787 : CertTree := (.conflictDup 3 5 5 7)
theorem t147787_ok : checkTreeNode 12 85 12 [2,1,0,6,11,10,7,8,0,4,5] [] [] t147787 = true := by
  decide +kernel
def t147786 : CertTree := (.conflictDup 2 4 5 7)
theorem t147786_ok : checkTreeNode 12 85 12 [2,1,11,6,0,10,7,8,0,4,5] [] [] t147786 = true := by
  decide +kernel
def t147785 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147785_ok : checkTreeNode 12 85 12 [2,1,0,6,0,10,7,8,0,4,5] [11] [] t147785 = true := by
  decide +kernel
def t147784 : CertTree := (.conflictDup 6 8 8 10)
theorem t147784_ok : checkTreeNode 12 85 12 [2,1,0,6,10,0,7,8,11,4,5] [] [] t147784 = true := by
  decide +kernel
def t147783 : CertTree := (.branch false t179793 [(2,t179794),(8,t179795)])
theorem t147783_ok : checkTreeNode 12 85 12 [2,1,0,6,10,11,7,8,0,4,5] [] [] t147783 = true := by
  dsimp only [t147783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179793_ok,t179794_ok,t179795_ok]
  decide +kernel
def t147782 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t147782_ok : checkTreeNode 12 85 12 [2,1,11,6,10,0,7,8,0,4,5] [] [] t147782 = true := by
  decide +kernel
def t147781 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t147781_ok : checkTreeNode 12 85 12 [2,1,0,6,10,0,7,8,0,4,5] [11] [] t147781 = true := by
  decide +kernel
def t147780 : CertTree := (.branch false t179790 [(2,t179791),(4,t179792)])
theorem t147780_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,7,11,10,4,5] [] [] t147780 = true := by
  dsimp only [t147780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179790_ok,t179791_ok,t179792_ok]
  decide +kernel
def t147779 : CertTree := (.conflictDup 4 6 8 11)
theorem t147779_ok : checkTreeNode 12 85 12 [2,1,0,6,11,8,7,0,10,4,5] [] [] t147779 = true := by
  decide +kernel
def t147778 : CertTree := (.conflictDup 0 3 8 10)
theorem t147778_ok : checkTreeNode 12 85 12 [2,1,11,6,0,8,7,0,10,4,5] [] [] t147778 = true := by
  decide +kernel
def t147777 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147777_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,7,0,10,4,5] [11] [] t147777 = true := by
  decide +kernel
def t147776 : CertTree := (.conflictDup 5 7 8 10)
theorem t147776_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,7,10,11,4,5] [] [] t147776 = true := by
  decide +kernel
def t147775 : CertTree := (.conflictDup 3 5 6 8)
theorem t147775_ok : checkTreeNode 12 85 12 [2,1,0,6,11,8,7,10,0,4,5] [] [] t147775 = true := by
  decide +kernel
def t147774 : CertTree := (.conflictDup 2 4 6 8)
theorem t147774_ok : checkTreeNode 12 85 12 [2,1,11,6,0,8,7,10,0,4,5] [] [] t147774 = true := by
  decide +kernel
def t147773 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147773_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,7,10,0,4,5] [11] [] t147773 = true := by
  decide +kernel
def t147772 : CertTree := (.conflictDup 5 7 8 10)
theorem t147772_ok : checkTreeNode 12 85 12 [2,1,0,6,10,8,7,0,11,4,5] [] [] t147772 = true := by
  decide +kernel
def t147771 : CertTree := (.conflictDup 4 6 6 8)
theorem t147771_ok : checkTreeNode 12 85 12 [2,1,0,6,10,8,7,11,0,4,5] [] [] t147771 = true := by
  decide +kernel
def t147770 : CertTree := (.conflictDup 1 4 4 6)
theorem t147770_ok : checkTreeNode 12 85 12 [2,1,11,6,10,8,7,0,0,4,5] [] [] t147770 = true := by
  decide +kernel
def t147769 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147769_ok : checkTreeNode 12 85 12 [2,1,0,6,10,8,7,0,0,4,5] [11] [] t147769 = true := by
  decide +kernel
def t147768 : CertTree := (.branch false t179787 [(2,t179788),(5,t179789)])
theorem t147768_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,7,10,11,4,5] [] [] t147768 = true := by
  dsimp only [t147768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179787_ok,t179788_ok,t179789_ok]
  decide +kernel
def t147767 : CertTree := (.branch false t179784 [(2,t179785),(8,t179786)])
theorem t147767_ok : checkTreeNode 12 85 12 [2,1,0,6,8,11,7,10,0,4,5] [] [] t147767 = true := by
  dsimp only [t147767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179784_ok,t179785_ok,t179786_ok]
  decide +kernel
def t147766 : CertTree := (.conflictDup 2 4 6 8)
theorem t147766_ok : checkTreeNode 12 85 12 [2,1,11,6,8,0,7,10,0,4,5] [] [] t147766 = true := by
  decide +kernel
def t147765 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t147765_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,7,10,0,4,5] [11] [] t147765 = true := by
  decide +kernel
def t147764 : CertTree := (.branch false t179781 [(2,t179782),(7,t179783)])
theorem t147764_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,7,0,11,4,5] [] [] t147764 = true := by
  dsimp only [t147764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179781_ok,t179782_ok,t179783_ok]
  decide +kernel
def t147763 : CertTree := (.conflictDup 4 6 6 8)
theorem t147763_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,7,11,0,4,5] [] [] t147763 = true := by
  decide +kernel
def t147762 : CertTree := (.conflictDup 2 4 5 7)
theorem t147762_ok : checkTreeNode 12 85 12 [2,1,11,6,8,10,7,0,0,4,5] [] [] t147762 = true := by
  decide +kernel
def t147761 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147761_ok : checkTreeNode 12 85 12 [2,1,0,6,8,10,7,0,0,4,5] [11] [] t147761 = true := by
  decide +kernel
def t147760 : CertTree := (.conflictDup 5 7 7 9)
theorem t147760_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,11,10,8,4,5] [] [] t147760 = true := by
  decide +kernel
def t147759 : CertTree := (.conflictDup 3 5 8 11)
theorem t147759_ok : checkTreeNode 12 85 12 [2,1,0,6,11,7,0,10,8,4,5] [] [] t147759 = true := by
  decide +kernel
def t147758 : CertTree := (.conflictDup 2 4 8 11)
theorem t147758_ok : checkTreeNode 12 85 12 [2,1,11,6,0,7,0,10,8,4,5] [] [] t147758 = true := by
  decide +kernel
def t147757 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t147757_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,0,10,8,4,5] [11] [] t147757 = true := by
  decide +kernel
def t147756 : CertTree := (.conflictDup 6 8 8 11)
theorem t147756_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,11,8,10,4,5] [] [] t147756 = true := by
  decide +kernel
def t147755 : CertTree := (.conflictDup 4 6 7 9)
theorem t147755_ok : checkTreeNode 12 85 12 [2,1,0,6,11,7,0,8,10,4,5] [] [] t147755 = true := by
  decide +kernel
def t147754 : CertTree := (.conflictDup 0 3 8 10)
theorem t147754_ok : checkTreeNode 12 85 12 [2,1,11,6,0,7,0,8,10,4,5] [] [] t147754 = true := by
  decide +kernel
def t147753 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t147753_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,0,8,10,4,5] [11] [] t147753 = true := by
  decide +kernel
def t147752 : CertTree := (.branch false t179778 [(2,t179779),(4,t179780)])
theorem t147752_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,10,8,11,4,5] [] [] t147752 = true := by
  dsimp only [t147752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179778_ok,t179779_ok,t179780_ok]
  decide +kernel
def t147751 : CertTree := (.conflictDup 4 6 6 8)
theorem t147751_ok : checkTreeNode 12 85 12 [2,1,0,6,11,7,10,8,0,4,5] [] [] t147751 = true := by
  decide +kernel
def t147750 : CertTree := (.conflictDup 1 4 6 8)
theorem t147750_ok : checkTreeNode 12 85 12 [2,1,11,6,0,7,10,8,0,4,5] [] [] t147750 = true := by
  decide +kernel
def t147749 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147749_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,10,8,0,4,5] [11] [] t147749 = true := by
  decide +kernel
def t147748 : CertTree := (.conflictDup 3 6 7 10)
theorem t147748_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,0,8,11,4,5] [] [] t147748 = true := by
  decide +kernel
def t147747 : CertTree := (.branch false t179775 [(2,t179776),(8,t179777)])
theorem t147747_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,11,8,0,4,5] [] [] t147747 = true := by
  dsimp only [t147747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179775_ok,t179776_ok,t179777_ok]
  decide +kernel
def t147746 : CertTree := (.conflictDup 2 4 4 6)
theorem t147746_ok : checkTreeNode 12 85 12 [2,1,11,6,10,7,0,8,0,4,5] [] [] t147746 = true := by
  decide +kernel
def t147745 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147745_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,0,8,0,4,5] [11] [] t147745 = true := by
  decide +kernel
def t147744 : CertTree := (.conflictDup 6 8 8 11)
theorem t147744_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,8,11,10,4,5] [] [] t147744 = true := by
  decide +kernel
def t147743 : CertTree := (.branch false t179772 [(2,t179773),(7,t179774)])
theorem t147743_ok : checkTreeNode 12 85 12 [2,1,0,6,11,7,8,0,10,4,5] [] [] t147743 = true := by
  dsimp only [t147743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179772_ok,t179773_ok,t179774_ok]
  decide +kernel
def t147742 : CertTree := (.conflictDup 0 3 8 10)
theorem t147742_ok : checkTreeNode 12 85 12 [2,1,11,6,0,7,8,0,10,4,5] [] [] t147742 = true := by
  decide +kernel
def t147741 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147741_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,8,0,10,4,5] [11] [] t147741 = true := by
  decide +kernel
def t147740 : CertTree := (.conflictDup 5 7 8 10)
theorem t147740_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,8,10,11,4,5] [] [] t147740 = true := by
  decide +kernel
def t147739 : CertTree := (.conflictDup 4 6 6 8)
theorem t147739_ok : checkTreeNode 12 85 12 [2,1,0,6,11,7,8,10,0,4,5] [] [] t147739 = true := by
  decide +kernel
def t147738 : CertTree := (.conflictDup 1 4 6 8)
theorem t147738_ok : checkTreeNode 12 85 12 [2,1,11,6,0,7,8,10,0,4,5] [] [] t147738 = true := by
  decide +kernel
def t147737 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147737_ok : checkTreeNode 12 85 12 [2,1,0,6,0,7,8,10,0,4,5] [11] [] t147737 = true := by
  decide +kernel
def t147736 : CertTree := (.conflictDup 5 7 8 10)
theorem t147736_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,8,0,11,4,5] [] [] t147736 = true := by
  decide +kernel
def t147735 : CertTree := (.branch false t179769 [(2,t179770),(8,t179771)])
theorem t147735_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,8,11,0,4,5] [] [] t147735 = true := by
  dsimp only [t147735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179769_ok,t179770_ok,t179771_ok]
  decide +kernel
def t147734 : CertTree := (.conflictDup 2 4 4 6)
theorem t147734_ok : checkTreeNode 12 85 12 [2,1,11,6,10,7,8,0,0,4,5] [] [] t147734 = true := by
  decide +kernel
def t147733 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147733_ok : checkTreeNode 12 85 12 [2,1,0,6,10,7,8,0,0,4,5] [11] [] t147733 = true := by
  decide +kernel
def t147732 : CertTree := (.conflictDup 4 6 8 10)
theorem t147732_ok : checkTreeNode 12 85 12 [2,1,0,6,8,7,0,10,11,4,5] [] [] t147732 = true := by
  decide +kernel
def t147731 : CertTree := (.conflictDup 3 6 6 8)
theorem t147731_ok : checkTreeNode 12 85 12 [2,1,0,6,8,7,11,10,0,4,5] [] [] t147731 = true := by
  decide +kernel
def t147730 : CertTree := (.conflictDup 0 3 3 5)
theorem t147730_ok : checkTreeNode 12 85 12 [2,1,11,6,8,7,0,10,0,4,5] [] [] t147730 = true := by
  decide +kernel
def t147729 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147729_ok : checkTreeNode 12 85 12 [2,1,0,6,8,7,0,10,0,4,5] [11] [] t147729 = true := by
  decide +kernel
def t147728 : CertTree := (.conflictDup 4 6 8 10)
theorem t147728_ok : checkTreeNode 12 85 12 [2,1,0,6,8,7,10,0,11,4,5] [] [] t147728 = true := by
  decide +kernel
def t147727 : CertTree := (.conflictDup 3 6 6 8)
theorem t147727_ok : checkTreeNode 12 85 12 [2,1,0,6,8,7,10,11,0,4,5] [] [] t147727 = true := by
  decide +kernel
def t147726 : CertTree := (.conflictDup 2 4 5 7)
theorem t147726_ok : checkTreeNode 12 85 12 [2,1,11,6,8,7,10,0,0,4,5] [] [] t147726 = true := by
  decide +kernel
def t147725 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147725_ok : checkTreeNode 12 85 12 [2,1,0,6,8,7,10,0,0,4,5] [11] [] t147725 = true := by
  decide +kernel
def t147724 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2),(3,p 0x318c)] [])
theorem t147724_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,10,11,8,4,5] [] [] t147724 = true := by
  decide +kernel
def t147723 : CertTree := (.advance 8 10 t179768)
theorem t147723_ok : checkTreeNode 12 85 12 [2,1,0,6,7,11,10,0,8,4,5] [] [] t147723 = true := by
  dsimp only [t147723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179768_ok]
  decide +kernel
def t147722 : CertTree := (.conflictDup 2 4 8 11)
theorem t147722_ok : checkTreeNode 12 85 12 [2,1,11,6,7,0,10,0,8,4,5] [] [] t147722 = true := by
  decide +kernel
def t147721 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t147721_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,10,0,8,4,5] [11] [] t147721 = true := by
  decide +kernel
def t147720 : CertTree := (.conflictDup 6 8 8 11)
theorem t147720_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,11,8,10,4,5] [] [] t147720 = true := by
  decide +kernel
def t147719 : CertTree := (.conflictDup 4 6 7 9)
theorem t147719_ok : checkTreeNode 12 85 12 [2,1,0,6,7,11,0,8,10,4,5] [] [] t147719 = true := by
  decide +kernel
def t147718 : CertTree := (.conflictDup 0 3 8 10)
theorem t147718_ok : checkTreeNode 12 85 12 [2,1,11,6,7,0,0,8,10,4,5] [] [] t147718 = true := by
  decide +kernel
def t147717 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t147717_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,0,8,10,4,5] [11] [] t147717 = true := by
  decide +kernel
def t147716 : CertTree := (.branch false t179765 [(2,t179766),(5,t179767)])
theorem t147716_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,10,8,11,4,5] [] [] t147716 = true := by
  dsimp only [t147716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179765_ok,t179766_ok,t179767_ok]
  decide +kernel
def t147715 : CertTree := (.conflictDup 4 6 6 8)
theorem t147715_ok : checkTreeNode 12 85 12 [2,1,0,6,7,11,10,8,0,4,5] [] [] t147715 = true := by
  decide +kernel
def t147714 : CertTree := (.conflictDup 1 4 6 8)
theorem t147714_ok : checkTreeNode 12 85 12 [2,1,11,6,7,0,10,8,0,4,5] [] [] t147714 = true := by
  decide +kernel
def t147713 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t147713_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,10,8,0,4,5] [11] [] t147713 = true := by
  decide +kernel
def t147712 : CertTree := (.conflictDup 3 6 7 10)
theorem t147712_ok : checkTreeNode 12 85 12 [2,1,0,6,7,10,0,8,11,4,5] [] [] t147712 = true := by
  decide +kernel
def t147711 : CertTree := (.branch false t179762 [(2,t179763),(8,t179764)])
theorem t147711_ok : checkTreeNode 12 85 12 [2,1,0,6,7,10,11,8,0,4,5] [] [] t147711 = true := by
  dsimp only [t147711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179762_ok,t179763_ok,t179764_ok]
  decide +kernel
def t147710 : CertTree := (.conflictDup 2 4 4 6)
theorem t147710_ok : checkTreeNode 12 85 12 [2,1,11,6,7,10,0,8,0,4,5] [] [] t147710 = true := by
  decide +kernel
def t147709 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147709_ok : checkTreeNode 12 85 12 [2,1,0,6,7,10,0,8,0,4,5] [11] [] t147709 = true := by
  decide +kernel
def t147708 : CertTree := (.conflictDup 6 8 8 11)
theorem t147708_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,8,11,10,4,5] [] [] t147708 = true := by
  decide +kernel
def t147707 : CertTree := (.conflictDup 5 7 8 11)
theorem t147707_ok : checkTreeNode 12 85 12 [2,1,0,6,7,11,8,0,10,4,5] [] [] t147707 = true := by
  decide +kernel
def t147706 : CertTree := (.conflictDup 0 3 8 10)
theorem t147706_ok : checkTreeNode 12 85 12 [2,1,11,6,7,0,8,0,10,4,5] [] [] t147706 = true := by
  decide +kernel
def t147705 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t147705_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,8,0,10,4,5] [11] [] t147705 = true := by
  decide +kernel
def t147704 : CertTree := (.branch false t179759 [(2,t179760),(5,t179761)])
theorem t147704_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,8,10,11,4,5] [] [] t147704 = true := by
  dsimp only [t147704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179759_ok,t179760_ok,t179761_ok]
  decide +kernel
def t147703 : CertTree := (.conflictDup 4 6 6 8)
theorem t147703_ok : checkTreeNode 12 85 12 [2,1,0,6,7,11,8,10,0,4,5] [] [] t147703 = true := by
  decide +kernel
def t147702 : CertTree := (.conflictDup 1 4 6 8)
theorem t147702_ok : checkTreeNode 12 85 12 [2,1,11,6,7,0,8,10,0,4,5] [] [] t147702 = true := by
  decide +kernel
def t147701 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t147701_ok : checkTreeNode 12 85 12 [2,1,0,6,7,0,8,10,0,4,5] [11] [] t147701 = true := by
  decide +kernel
def t147700 : CertTree := (.branch false t179756 [(2,t179757),(7,t179758)])
theorem t147700_ok : checkTreeNode 12 85 12 [2,1,0,6,7,10,8,0,11,4,5] [] [] t147700 = true := by
  dsimp only [t147700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179756_ok,t179757_ok,t179758_ok]
  decide +kernel
def t147699 : CertTree := (.branch false t179753 [(2,t179754),(8,t179755)])
theorem t147699_ok : checkTreeNode 12 85 12 [2,1,0,6,7,10,8,11,0,4,5] [] [] t147699 = true := by
  dsimp only [t147699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179753_ok,t179754_ok,t179755_ok]
  decide +kernel
def t147698 : CertTree := (.conflictDup 1 4 5 7)
theorem t147698_ok : checkTreeNode 12 85 12 [2,1,11,6,7,10,8,0,0,4,5] [] [] t147698 = true := by
  decide +kernel
def t147697 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147697_ok : checkTreeNode 12 85 12 [2,1,0,6,7,10,8,0,0,4,5] [11] [] t147697 = true := by
  decide +kernel
def t147696 : CertTree := (.conflictDup 3 6 7 9)
theorem t147696_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,0,11,10,4,5] [] [] t147696 = true := by
  decide +kernel
def t147695 : CertTree := (.conflictDup 5 7 8 11)
theorem t147695_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,11,0,10,4,5] [] [] t147695 = true := by
  decide +kernel
def t147694 : CertTree := (.conflictDup 0 3 8 10)
theorem t147694_ok : checkTreeNode 12 85 12 [2,1,11,6,7,8,0,0,10,4,5] [] [] t147694 = true := by
  decide +kernel
def t147693 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t147693_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,0,0,10,4,5] [11] [] t147693 = true := by
  decide +kernel
def t147692 : CertTree := (.conflictDup 4 6 8 10)
theorem t147692_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,0,10,11,4,5] [] [] t147692 = true := by
  decide +kernel
def t147691 : CertTree := (.conflictDup 3 6 6 8)
theorem t147691_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,11,10,0,4,5] [] [] t147691 = true := by
  decide +kernel
def t147690 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t147690_ok : checkTreeNode 12 85 12 [2,1,11,6,7,8,0,10,0,4,5] [] [] t147690 = true := by
  decide +kernel
def t147689 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147689_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,0,10,0,4,5] [11] [] t147689 = true := by
  decide +kernel
def t147688 : CertTree := (.conflictDup 4 6 8 10)
theorem t147688_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,10,0,11,4,5] [] [] t147688 = true := by
  decide +kernel
def t147687 : CertTree := (.conflictDup 3 6 6 8)
theorem t147687_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,10,11,0,4,5] [] [] t147687 = true := by
  decide +kernel
def t147686 : CertTree := (.conflictDup 1 4 5 7)
theorem t147686_ok : checkTreeNode 12 85 12 [2,1,11,6,7,8,10,0,0,4,5] [] [] t147686 = true := by
  decide +kernel
def t147685 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147685_ok : checkTreeNode 12 85 12 [2,1,0,6,7,8,10,0,0,4,5] [11] [] t147685 = true := by
  decide +kernel
def t108259 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t108259_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,8,7,10,4,5] [] [] t108259 = true := by
  decide +kernel
def t108258 : CertTree := (.branch false t147817 [(2,t147818),(4,t147819),(8,t147820)])
theorem t108258_ok : checkTreeNode 12 85 11 [2,1,0,6,0,10,8,7,0,4,5] [] [] t108258 = true := by
  dsimp only [t108258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147817_ok,t147818_ok,t147819_ok,t147820_ok]
  decide +kernel
def t108257 : CertTree := (.branch false t147813 [(2,t147814),(5,t147815),(8,t147816)])
theorem t108257_ok : checkTreeNode 12 85 11 [2,1,0,6,10,0,8,7,0,4,5] [] [] t108257 = true := by
  dsimp only [t108257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147813_ok,t147814_ok,t147815_ok,t147816_ok]
  decide +kernel
def t108256 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t108256_ok : checkTreeNode 12 85 11 [2,1,10,6,0,0,8,7,0,4,5] [] [] t108256 = true := by
  decide +kernel
def t108255 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t108255_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,8,7,0,4,5] [10] [] t108255 = true := by
  decide +kernel
def t108254 : CertTree := (.branch false t147809 [(2,t147810),(4,t147811),(6,t147812)])
theorem t108254_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,0,7,10,4,5] [] [] t108254 = true := by
  dsimp only [t108254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147809_ok,t147810_ok,t147811_ok,t147812_ok]
  decide +kernel
def t108253 : CertTree := (.branch false t147805 [(2,t147806),(4,t147807),(8,t147808)])
theorem t108253_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,10,7,0,4,5] [] [] t108253 = true := by
  dsimp only [t108253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147805_ok,t147806_ok,t147807_ok,t147808_ok]
  decide +kernel
def t108252 : CertTree := (.branch false t147801 [(2,t147802),(6,t147803),(8,t147804)])
theorem t108252_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,0,7,0,4,5] [] [] t108252 = true := by
  dsimp only [t108252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147801_ok,t147802_ok,t147803_ok,t147804_ok]
  decide +kernel
def t108251 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t108251_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,0,7,0,4,5] [] [] t108251 = true := by
  decide +kernel
def t108250 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108250_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,0,7,0,4,5] [10] [] t108250 = true := by
  decide +kernel
def t108249 : CertTree := (.conflictDup 3 5 8 10)
theorem t108249_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,0,7,10,4,5] [] [] t108249 = true := by
  decide +kernel
def t108248 : CertTree := (.branch false t147797 [(2,t147798),(5,t147799),(8,t147800)])
theorem t108248_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,10,7,0,4,5] [] [] t108248 = true := by
  dsimp only [t108248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147797_ok,t147798_ok,t147799_ok,t147800_ok]
  decide +kernel
def t108247 : CertTree := (.branch false t147793 [(2,t147794),(6,t147795),(8,t147796)])
theorem t108247_ok : checkTreeNode 12 85 11 [2,1,0,6,8,10,0,7,0,4,5] [] [] t108247 = true := by
  dsimp only [t108247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147793_ok,t147794_ok,t147795_ok,t147796_ok]
  decide +kernel
def t108246 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t108246_ok : checkTreeNode 12 85 11 [2,1,10,6,8,0,0,7,0,4,5] [] [] t108246 = true := by
  decide +kernel
def t108245 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108245_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,0,7,0,4,5] [10] [] t108245 = true := by
  decide +kernel
def t108244 : CertTree := (.conflictDup 6 8 8 11)
theorem t108244_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,7,10,8,4,5] [] [] t108244 = true := by
  decide +kernel
def t108243 : CertTree := (.conflictDup 5 7 8 11)
theorem t108243_ok : checkTreeNode 12 85 11 [2,1,0,6,0,10,7,0,8,4,5] [] [] t108243 = true := by
  decide +kernel
def t108242 : CertTree := (.branch false t147789 [(2,t147790),(5,t147791),(7,t147792)])
theorem t108242_ok : checkTreeNode 12 85 11 [2,1,0,6,10,0,7,0,8,4,5] [] [] t108242 = true := by
  dsimp only [t108242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147789_ok,t147790_ok,t147791_ok,t147792_ok]
  decide +kernel
def t108241 : CertTree := (.conflictDup 1 4 8 11)
theorem t108241_ok : checkTreeNode 12 85 11 [2,1,10,6,0,0,7,0,8,4,5] [] [] t108241 = true := by
  decide +kernel
def t108240 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t108240_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,7,0,8,4,5] [10] [] t108240 = true := by
  decide +kernel
def t108239 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t108239_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,7,8,10,4,5] [] [] t108239 = true := by
  decide +kernel
def t108238 : CertTree := (.branch false t147785 [(2,t147786),(4,t147787),(8,t147788)])
theorem t108238_ok : checkTreeNode 12 85 11 [2,1,0,6,0,10,7,8,0,4,5] [] [] t108238 = true := by
  dsimp only [t108238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147785_ok,t147786_ok,t147787_ok,t147788_ok]
  decide +kernel
def t108237 : CertTree := (.branch false t147781 [(2,t147782),(5,t147783),(8,t147784)])
theorem t108237_ok : checkTreeNode 12 85 11 [2,1,0,6,10,0,7,8,0,4,5] [] [] t108237 = true := by
  dsimp only [t108237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147781_ok,t147782_ok,t147783_ok,t147784_ok]
  decide +kernel
def t108236 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t108236_ok : checkTreeNode 12 85 11 [2,1,10,6,0,0,7,8,0,4,5] [] [] t108236 = true := by
  decide +kernel
def t108235 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t108235_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,7,8,0,4,5] [10] [] t108235 = true := by
  decide +kernel
def t108234 : CertTree := (.branch false t147777 [(2,t147778),(4,t147779),(7,t147780)])
theorem t108234_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,7,0,10,4,5] [] [] t108234 = true := by
  dsimp only [t108234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147777_ok,t147778_ok,t147779_ok,t147780_ok]
  decide +kernel
def t108233 : CertTree := (.branch false t147773 [(2,t147774),(4,t147775),(8,t147776)])
theorem t108233_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,7,10,0,4,5] [] [] t108233 = true := by
  dsimp only [t108233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147773_ok,t147774_ok,t147775_ok,t147776_ok]
  decide +kernel
def t108232 : CertTree := (.branch false t147769 [(2,t147770),(7,t147771),(8,t147772)])
theorem t108232_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,7,0,0,4,5] [] [] t108232 = true := by
  dsimp only [t108232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147769_ok,t147770_ok,t147771_ok,t147772_ok]
  decide +kernel
def t108231 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t108231_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,7,0,0,4,5] [] [] t108231 = true := by
  decide +kernel
def t108230 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108230_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,7,0,0,4,5] [10] [] t108230 = true := by
  decide +kernel
def t108229 : CertTree := (.conflictDup 3 5 8 10)
theorem t108229_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,7,0,10,4,5] [] [] t108229 = true := by
  decide +kernel
def t108228 : CertTree := (.branch false t147765 [(2,t147766),(5,t147767),(8,t147768)])
theorem t108228_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,7,10,0,4,5] [] [] t108228 = true := by
  dsimp only [t108228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147765_ok,t147766_ok,t147767_ok,t147768_ok]
  decide +kernel
def t108227 : CertTree := (.branch false t147761 [(2,t147762),(7,t147763),(8,t147764)])
theorem t108227_ok : checkTreeNode 12 85 11 [2,1,0,6,8,10,7,0,0,4,5] [] [] t108227 = true := by
  dsimp only [t108227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147761_ok,t147762_ok,t147763_ok,t147764_ok]
  decide +kernel
def t108226 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t108226_ok : checkTreeNode 12 85 11 [2,1,10,6,8,0,7,0,0,4,5] [] [] t108226 = true := by
  decide +kernel
def t108225 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108225_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,7,0,0,4,5] [10] [] t108225 = true := by
  decide +kernel
def t108224 : CertTree := (.branch false t147757 [(2,t147758),(4,t147759),(6,t147760)])
theorem t108224_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,0,10,8,4,5] [] [] t108224 = true := by
  dsimp only [t108224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147757_ok,t147758_ok,t147759_ok,t147760_ok]
  decide +kernel
def t108223 : CertTree := (.conflictDup 5 7 8 11)
theorem t108223_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,10,0,8,4,5] [] [] t108223 = true := by
  decide +kernel
def t108222 : CertTree := (.conflictDup 4 6 8 11)
theorem t108222_ok : checkTreeNode 12 85 11 [2,1,0,6,10,7,0,0,8,4,5] [] [] t108222 = true := by
  decide +kernel
def t108221 : CertTree := (.conflictDup 1 4 8 11)
theorem t108221_ok : checkTreeNode 12 85 11 [2,1,10,6,0,7,0,0,8,4,5] [] [] t108221 = true := by
  decide +kernel
def t108220 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t108220_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,0,0,8,4,5] [10] [] t108220 = true := by
  decide +kernel
def t108219 : CertTree := (.branch false t147753 [(2,t147754),(4,t147755),(6,t147756)])
theorem t108219_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,0,8,10,4,5] [] [] t108219 = true := by
  dsimp only [t108219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147753_ok,t147754_ok,t147755_ok,t147756_ok]
  decide +kernel
def t108218 : CertTree := (.branch false t147749 [(2,t147750),(4,t147751),(8,t147752)])
theorem t108218_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,10,8,0,4,5] [] [] t108218 = true := by
  dsimp only [t108218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147749_ok,t147750_ok,t147751_ok,t147752_ok]
  decide +kernel
def t108217 : CertTree := (.branch false t147745 [(2,t147746),(6,t147747),(8,t147748)])
theorem t108217_ok : checkTreeNode 12 85 11 [2,1,0,6,10,7,0,8,0,4,5] [] [] t108217 = true := by
  dsimp only [t108217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147745_ok,t147746_ok,t147747_ok,t147748_ok]
  decide +kernel
def t108216 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t108216_ok : checkTreeNode 12 85 11 [2,1,10,6,0,7,0,8,0,4,5] [] [] t108216 = true := by
  decide +kernel
def t108215 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108215_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,0,8,0,4,5] [10] [] t108215 = true := by
  decide +kernel
def t108214 : CertTree := (.branch false t147741 [(2,t147742),(4,t147743),(7,t147744)])
theorem t108214_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,8,0,10,4,5] [] [] t108214 = true := by
  dsimp only [t108214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147741_ok,t147742_ok,t147743_ok,t147744_ok]
  decide +kernel
def t108213 : CertTree := (.branch false t147737 [(2,t147738),(4,t147739),(8,t147740)])
theorem t108213_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,8,10,0,4,5] [] [] t108213 = true := by
  dsimp only [t108213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147737_ok,t147738_ok,t147739_ok,t147740_ok]
  decide +kernel
def t108212 : CertTree := (.branch false t147733 [(2,t147734),(7,t147735),(8,t147736)])
theorem t108212_ok : checkTreeNode 12 85 11 [2,1,0,6,10,7,8,0,0,4,5] [] [] t108212 = true := by
  dsimp only [t108212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147733_ok,t147734_ok,t147735_ok,t147736_ok]
  decide +kernel
def t108211 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t108211_ok : checkTreeNode 12 85 11 [2,1,10,6,0,7,8,0,0,4,5] [] [] t108211 = true := by
  decide +kernel
def t108210 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108210_ok : checkTreeNode 12 85 11 [2,1,0,6,0,7,8,0,0,4,5] [10] [] t108210 = true := by
  decide +kernel
def t108209 : CertTree := (.conflictDup 3 5 8 10)
theorem t108209_ok : checkTreeNode 12 85 11 [2,1,0,6,8,7,0,0,10,4,5] [] [] t108209 = true := by
  decide +kernel
def t108208 : CertTree := (.branch false t147729 [(2,t147730),(6,t147731),(8,t147732)])
theorem t108208_ok : checkTreeNode 12 85 11 [2,1,0,6,8,7,0,10,0,4,5] [] [] t108208 = true := by
  dsimp only [t108208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147729_ok,t147730_ok,t147731_ok,t147732_ok]
  decide +kernel
def t108207 : CertTree := (.branch false t147725 [(2,t147726),(7,t147727),(8,t147728)])
theorem t108207_ok : checkTreeNode 12 85 11 [2,1,0,6,8,7,10,0,0,4,5] [] [] t108207 = true := by
  dsimp only [t108207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147725_ok,t147726_ok,t147727_ok,t147728_ok]
  decide +kernel
def t108206 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t108206_ok : checkTreeNode 12 85 11 [2,1,10,6,8,7,0,0,0,4,5] [] [] t108206 = true := by
  decide +kernel
def t108205 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t108205_ok : checkTreeNode 12 85 11 [2,1,0,6,8,7,0,0,0,4,5] [10] [] t108205 = true := by
  decide +kernel
def t108204 : CertTree := (.dual 9 [(1,p 0x1544731431882c518828c2),(2,p 0x1e318c)] [])
theorem t108204_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,0,10,8,4,5] [] [] t108204 = true := by
  decide +kernel
def t108203 : CertTree := (.branch false t147721 [(2,t147722),(5,t147723),(7,t147724)])
theorem t108203_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,10,0,8,4,5] [] [] t108203 = true := by
  dsimp only [t108203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147721_ok,t147722_ok,t147723_ok,t147724_ok]
  decide +kernel
def t108202 : CertTree := (.conflictDup 4 6 8 11)
theorem t108202_ok : checkTreeNode 12 85 11 [2,1,0,6,7,10,0,0,8,4,5] [] [] t108202 = true := by
  decide +kernel
def t108201 : CertTree := (.conflictDup 1 4 8 11)
theorem t108201_ok : checkTreeNode 12 85 11 [2,1,10,6,7,0,0,0,8,4,5] [] [] t108201 = true := by
  decide +kernel
def t108200 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t108200_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,0,0,8,4,5] [10] [] t108200 = true := by
  decide +kernel
def t108199 : CertTree := (.branch false t147717 [(2,t147718),(5,t147719),(6,t147720)])
theorem t108199_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,0,8,10,4,5] [] [] t108199 = true := by
  dsimp only [t108199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147717_ok,t147718_ok,t147719_ok,t147720_ok]
  decide +kernel
def t108198 : CertTree := (.branch false t147713 [(2,t147714),(5,t147715),(8,t147716)])
theorem t108198_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,10,8,0,4,5] [] [] t108198 = true := by
  dsimp only [t108198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147713_ok,t147714_ok,t147715_ok,t147716_ok]
  decide +kernel
def t108197 : CertTree := (.branch false t147709 [(2,t147710),(6,t147711),(8,t147712)])
theorem t108197_ok : checkTreeNode 12 85 11 [2,1,0,6,7,10,0,8,0,4,5] [] [] t108197 = true := by
  dsimp only [t108197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147709_ok,t147710_ok,t147711_ok,t147712_ok]
  decide +kernel
def t108196 : CertTree := (.conflictDup 0 3 3 5)
theorem t108196_ok : checkTreeNode 12 85 11 [2,1,10,6,7,0,0,8,0,4,5] [] [] t108196 = true := by
  decide +kernel
def t108195 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108195_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,0,8,0,4,5] [10] [] t108195 = true := by
  decide +kernel
def t108194 : CertTree := (.branch false t147705 [(2,t147706),(5,t147707),(7,t147708)])
theorem t108194_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,8,0,10,4,5] [] [] t108194 = true := by
  dsimp only [t108194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147705_ok,t147706_ok,t147707_ok,t147708_ok]
  decide +kernel
def t108193 : CertTree := (.branch false t147701 [(2,t147702),(5,t147703),(8,t147704)])
theorem t108193_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,8,10,0,4,5] [] [] t108193 = true := by
  dsimp only [t108193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147701_ok,t147702_ok,t147703_ok,t147704_ok]
  decide +kernel
def t108192 : CertTree := (.branch false t147697 [(2,t147698),(7,t147699),(8,t147700)])
theorem t108192_ok : checkTreeNode 12 85 11 [2,1,0,6,7,10,8,0,0,4,5] [] [] t108192 = true := by
  dsimp only [t108192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147697_ok,t147698_ok,t147699_ok,t147700_ok]
  decide +kernel
def t108191 : CertTree := (.conflictDup 0 3 3 5)
theorem t108191_ok : checkTreeNode 12 85 11 [2,1,10,6,7,0,8,0,0,4,5] [] [] t108191 = true := by
  decide +kernel
def t108190 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108190_ok : checkTreeNode 12 85 11 [2,1,0,6,7,0,8,0,0,4,5] [10] [] t108190 = true := by
  decide +kernel
def t108189 : CertTree := (.branch false t147693 [(2,t147694),(6,t147695),(7,t147696)])
theorem t108189_ok : checkTreeNode 12 85 11 [2,1,0,6,7,8,0,0,10,4,5] [] [] t108189 = true := by
  dsimp only [t108189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147693_ok,t147694_ok,t147695_ok,t147696_ok]
  decide +kernel
def t108188 : CertTree := (.branch false t147689 [(2,t147690),(6,t147691),(8,t147692)])
theorem t108188_ok : checkTreeNode 12 85 11 [2,1,0,6,7,8,0,10,0,4,5] [] [] t108188 = true := by
  dsimp only [t108188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147689_ok,t147690_ok,t147691_ok,t147692_ok]
  decide +kernel
def t108187 : CertTree := (.branch false t147685 [(2,t147686),(7,t147687),(8,t147688)])
theorem t108187_ok : checkTreeNode 12 85 11 [2,1,0,6,7,8,10,0,0,4,5] [] [] t108187 = true := by
  dsimp only [t108187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147685_ok,t147686_ok,t147687_ok,t147688_ok]
  decide +kernel
def t108186 : CertTree := (.conflictDup 0 3 3 5)
theorem t108186_ok : checkTreeNode 12 85 11 [2,1,10,6,7,8,0,0,0,4,5] [] [] t108186 = true := by
  decide +kernel
def t108185 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t108185_ok : checkTreeNode 12 85 11 [2,1,0,6,7,8,0,0,0,4,5] [10] [] t108185 = true := by
  decide +kernel
def t70455 : CertTree := (.branch false t108255 [(2,t108256),(4,t108257),(5,t108258),(8,t108259)])
theorem t70455_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,8,7,0,4,5] [] [] t70455 = true := by
  dsimp only [t70455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108255_ok,t108256_ok,t108257_ok,t108258_ok,t108259_ok]
  decide +kernel
def t70454 : CertTree := (.branch false t108250 [(2,t108251),(4,t108252),(6,t108253),(8,t108254)])
theorem t70454_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,0,7,0,4,5] [] [] t70454 = true := by
  dsimp only [t70454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108250_ok,t108251_ok,t108252_ok,t108253_ok,t108254_ok]
  decide +kernel
def t70453 : CertTree := (.branch false t108245 [(2,t108246),(5,t108247),(6,t108248),(8,t108249)])
theorem t70453_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,0,7,0,4,5] [] [] t70453 = true := by
  dsimp only [t70453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108245_ok,t108246_ok,t108247_ok,t108248_ok,t108249_ok]
  decide +kernel
def t70452 : CertTree := (.branch false t108240 [(2,t108241),(4,t108242),(5,t108243),(7,t108244)])
theorem t70452_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,7,0,8,4,5] [] [] t70452 = true := by
  dsimp only [t70452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108240_ok,t108241_ok,t108242_ok,t108243_ok,t108244_ok]
  decide +kernel
def t70451 : CertTree := (.branch false t108235 [(2,t108236),(4,t108237),(5,t108238),(8,t108239)])
theorem t70451_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,7,8,0,4,5] [] [] t70451 = true := by
  dsimp only [t70451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108235_ok,t108236_ok,t108237_ok,t108238_ok,t108239_ok]
  decide +kernel
def t70450 : CertTree := (.branch false t108230 [(2,t108231),(4,t108232),(7,t108233),(8,t108234)])
theorem t70450_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,7,0,0,4,5] [] [] t70450 = true := by
  dsimp only [t70450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108230_ok,t108231_ok,t108232_ok,t108233_ok,t108234_ok]
  decide +kernel
def t70449 : CertTree := (.branch false t108225 [(2,t108226),(5,t108227),(7,t108228),(8,t108229)])
theorem t70449_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,7,0,0,4,5] [] [] t70449 = true := by
  dsimp only [t70449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108225_ok,t108226_ok,t108227_ok,t108228_ok,t108229_ok]
  decide +kernel
def t70448 : CertTree := (.branch false t108220 [(2,t108221),(4,t108222),(6,t108223),(7,t108224)])
theorem t70448_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,0,0,8,4,5] [] [] t70448 = true := by
  dsimp only [t70448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108220_ok,t108221_ok,t108222_ok,t108223_ok,t108224_ok]
  decide +kernel
def t70447 : CertTree := (.branch false t108215 [(2,t108216),(4,t108217),(6,t108218),(8,t108219)])
theorem t70447_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,0,8,0,4,5] [] [] t70447 = true := by
  dsimp only [t70447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108215_ok,t108216_ok,t108217_ok,t108218_ok,t108219_ok]
  decide +kernel
def t70446 : CertTree := (.branch false t108210 [(2,t108211),(4,t108212),(7,t108213),(8,t108214)])
theorem t70446_ok : checkTreeNode 12 85 10 [2,1,0,6,0,7,8,0,0,4,5] [] [] t70446 = true := by
  dsimp only [t70446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108210_ok,t108211_ok,t108212_ok,t108213_ok,t108214_ok]
  decide +kernel
def t70445 : CertTree := (.branch false t108205 [(2,t108206),(6,t108207),(7,t108208),(8,t108209)])
theorem t70445_ok : checkTreeNode 12 85 10 [2,1,0,6,8,7,0,0,0,4,5] [] [] t70445 = true := by
  dsimp only [t70445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108205_ok,t108206_ok,t108207_ok,t108208_ok,t108209_ok]
  decide +kernel
def t70444 : CertTree := (.branch false t108200 [(2,t108201),(5,t108202),(6,t108203),(7,t108204)])
theorem t70444_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,0,0,8,4,5] [] [] t70444 = true := by
  dsimp only [t70444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108200_ok,t108201_ok,t108202_ok,t108203_ok,t108204_ok]
  decide +kernel
def t70443 : CertTree := (.branch false t108195 [(2,t108196),(5,t108197),(6,t108198),(8,t108199)])
theorem t70443_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,0,8,0,4,5] [] [] t70443 = true := by
  dsimp only [t70443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108195_ok,t108196_ok,t108197_ok,t108198_ok,t108199_ok]
  decide +kernel
def t70442 : CertTree := (.branch false t108190 [(2,t108191),(5,t108192),(7,t108193),(8,t108194)])
theorem t70442_ok : checkTreeNode 12 85 10 [2,1,0,6,7,0,8,0,0,4,5] [] [] t70442 = true := by
  dsimp only [t70442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108190_ok,t108191_ok,t108192_ok,t108193_ok,t108194_ok]
  decide +kernel
def t70441 : CertTree := (.branch false t108185 [(2,t108186),(6,t108187),(7,t108188),(8,t108189)])
theorem t70441_ok : checkTreeNode 12 85 10 [2,1,0,6,7,8,0,0,0,4,5] [] [] t70441 = true := by
  dsimp only [t70441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108185_ok,t108186_ok,t108187_ok,t108188_ok,t108189_ok]
  decide +kernel
def t37785 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t37785_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,7,8,4,5] [] [] t37785 = true := by
  decide +kernel
def t37784 : CertTree := (.advance 9 11 t70455)
theorem t37784_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,8,7,0,4,5] [] [] t37784 = true := by
  dsimp only [t37784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70455_ok]
  decide +kernel
def t37783 : CertTree := (.advance 9 11 t70454)
theorem t37783_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,0,7,0,4,5] [] [] t37783 = true := by
  dsimp only [t37783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70454_ok]
  decide +kernel
def t37782 : CertTree := (.advance 9 11 t70453)
theorem t37782_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,0,7,0,4,5] [] [] t37782 = true := by
  dsimp only [t37782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70453_ok]
  decide +kernel
def t37781 : CertTree := (.conflictDup 1 3 9 11)
theorem t37781_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,0,7,0,4,5] [] [] t37781 = true := by
  decide +kernel
def t37780 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t37780_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,7,0,4,5] [8] [] t37780 = true := by
  decide +kernel
def t37779 : CertTree := (.advance 9 11 t70452)
theorem t37779_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,0,8,4,5] [] [] t37779 = true := by
  dsimp only [t37779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70452_ok]
  decide +kernel
def t37778 : CertTree := (.advance 9 11 t70451)
theorem t37778_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,8,0,4,5] [] [] t37778 = true := by
  dsimp only [t37778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70451_ok]
  decide +kernel
def t37777 : CertTree := (.advance 9 11 t70450)
theorem t37777_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,7,0,0,4,5] [] [] t37777 = true := by
  dsimp only [t37777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70450_ok]
  decide +kernel
def t37776 : CertTree := (.advance 9 11 t70449)
theorem t37776_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,7,0,0,4,5] [] [] t37776 = true := by
  dsimp only [t37776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70449_ok]
  decide +kernel
def t37775 : CertTree := (.conflictDup 1 3 9 11)
theorem t37775_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,7,0,0,4,5] [] [] t37775 = true := by
  decide +kernel
def t37774 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t37774_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,7,0,0,4,5] [8] [] t37774 = true := by
  decide +kernel
def t37773 : CertTree := (.advance 9 11 t70448)
theorem t37773_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,0,8,4,5] [] [] t37773 = true := by
  dsimp only [t37773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70448_ok]
  decide +kernel
def t37772 : CertTree := (.advance 9 11 t70447)
theorem t37772_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,8,0,4,5] [] [] t37772 = true := by
  dsimp only [t37772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70447_ok]
  decide +kernel
def t37771 : CertTree := (.advance 9 11 t70446)
theorem t37771_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,8,0,0,4,5] [] [] t37771 = true := by
  dsimp only [t37771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70446_ok]
  decide +kernel
def t37770 : CertTree := (.advance 9 11 t70445)
theorem t37770_ok : checkTreeNode 12 85 9 [2,1,0,6,8,7,0,0,0,4,5] [] [] t37770 = true := by
  dsimp only [t37770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70445_ok]
  decide +kernel
def t37769 : CertTree := (.conflictDup 1 3 9 11)
theorem t37769_ok : checkTreeNode 12 85 9 [2,1,8,6,0,7,0,0,0,4,5] [] [] t37769 = true := by
  decide +kernel
def t37768 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t37768_ok : checkTreeNode 12 85 9 [2,1,0,6,0,7,0,0,0,4,5] [8] [] t37768 = true := by
  decide +kernel
def t37767 : CertTree := (.advance 9 11 t70444)
theorem t37767_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,0,8,4,5] [] [] t37767 = true := by
  dsimp only [t37767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70444_ok]
  decide +kernel
def t37766 : CertTree := (.advance 9 11 t70443)
theorem t37766_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,8,0,4,5] [] [] t37766 = true := by
  dsimp only [t37766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70443_ok]
  decide +kernel
def t37765 : CertTree := (.advance 9 11 t70442)
theorem t37765_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,8,0,0,4,5] [] [] t37765 = true := by
  dsimp only [t37765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70442_ok]
  decide +kernel
def t37764 : CertTree := (.advance 9 11 t70441)
theorem t37764_ok : checkTreeNode 12 85 9 [2,1,0,6,7,8,0,0,0,4,5] [] [] t37764 = true := by
  dsimp only [t37764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70441_ok]
  decide +kernel
def t37763 : CertTree := (.conflictDup 1 3 9 11)
theorem t37763_ok : checkTreeNode 12 85 9 [2,1,8,6,7,0,0,0,0,4,5] [] [] t37763 = true := by
  decide +kernel
def t37762 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t37762_ok : checkTreeNode 12 85 9 [2,1,0,6,7,0,0,0,0,4,5] [8] [] t37762 = true := by
  decide +kernel
def t19006 : CertTree := (.branch false t37780 [(2,t37781),(4,t37782),(5,t37783),(6,t37784),(8,t37785)])
theorem t19006_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,7,0,4,5] [] [] t19006 = true := by
  dsimp only [t19006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37780_ok,t37781_ok,t37782_ok,t37783_ok,t37784_ok,t37785_ok]
  decide +kernel
def t19005 : CertTree := (.branch false t37774 [(2,t37775),(4,t37776),(5,t37777),(7,t37778),(8,t37779)])
theorem t19005_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,7,0,0,4,5] [] [] t19005 = true := by
  dsimp only [t19005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37774_ok,t37775_ok,t37776_ok,t37777_ok,t37778_ok,t37779_ok]
  decide +kernel
def t19004 : CertTree := (.branch false t37768 [(2,t37769),(4,t37770),(6,t37771),(7,t37772),(8,t37773)])
theorem t19004_ok : checkTreeNode 12 85 8 [2,1,0,6,0,7,0,0,0,4,5] [] [] t19004 = true := by
  dsimp only [t19004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37768_ok,t37769_ok,t37770_ok,t37771_ok,t37772_ok,t37773_ok]
  decide +kernel
def t19003 : CertTree := (.branch false t37762 [(2,t37763),(5,t37764),(6,t37765),(7,t37766),(8,t37767)])
theorem t19003_ok : checkTreeNode 12 85 8 [2,1,0,6,7,0,0,0,0,4,5] [] [] t19003 = true := by
  dsimp only [t19003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37762_ok,t37763_ok,t37764_ok,t37765_ok,t37766_ok,t37767_ok]
  decide +kernel
end Pure12L85
