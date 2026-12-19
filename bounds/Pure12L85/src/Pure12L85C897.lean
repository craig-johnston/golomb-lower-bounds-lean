import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210835 : CertTree := (.conflictDup 0 5 7 11)
theorem t210835_ok : checkTreeNode 12 85 17 [3,1,16,7,6,9,5,12,11,8,2] [] [] t210835 = true := by
  decide +kernel
def t210834 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210834_ok : checkTreeNode 12 85 17 [3,1,0,7,6,9,5,12,11,8,2] [16] [] t210834 = true := by
  decide +kernel
def t210023 : CertTree := (.branch false t210834 [(2,t210835)])
theorem t210023_ok : checkTreeNode 12 85 16 [3,1,0,7,6,9,5,12,11,8,2] [] [] t210023 = true := by
  dsimp only [t210023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210834_ok,t210835_ok]
  decide +kernel
def t207336 : CertTree := (.advance 4 6 t210023)
theorem t207336_ok : checkTreeNode 12 85 15 [3,1,0,7,6,9,5,12,11,8,2] [] [] t207336 = true := by
  dsimp only [t207336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210023_ok]
  decide +kernel
def t199943 : CertTree := (.advance 5 7 t207336)
theorem t199943_ok : checkTreeNode 12 85 14 [3,1,0,7,6,9,5,12,11,8,2] [] [] t199943 = true := by
  dsimp only [t199943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207336_ok]
  decide +kernel
def t199942 : CertTree := (.conflictDup 4 6 7 9)
theorem t199942_ok : checkTreeNode 12 85 14 [3,1,7,0,6,13,5,10,9,12,2] [] [] t199942 = true := by
  decide +kernel
def t199941 : CertTree := (.conflictDup 1 4 8 10)
theorem t199941_ok : checkTreeNode 12 85 14 [3,1,7,13,6,0,5,10,9,12,2] [] [] t199941 = true := by
  decide +kernel
def t199940 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199940_ok : checkTreeNode 12 85 14 [3,1,7,0,6,0,5,10,9,12,2] [13] [] t199940 = true := by
  decide +kernel
def t199939 : CertTree := (.conflictDup 6 8 9 11)
theorem t199939_ok : checkTreeNode 12 85 14 [3,1,7,0,6,12,5,10,9,13,2] [] [] t199939 = true := by
  decide +kernel
def t199938 : CertTree := (.conflictDup 3 5 7 9)
theorem t199938_ok : checkTreeNode 12 85 14 [3,1,7,13,6,12,5,10,9,0,2] [] [] t199938 = true := by
  decide +kernel
def t199937 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t199937_ok : checkTreeNode 12 85 14 [3,1,7,0,6,12,5,10,9,0,2] [13] [] t199937 = true := by
  decide +kernel
def t199936 : CertTree := (.conflictDup 4 7 8 10)
theorem t199936_ok : checkTreeNode 12 85 14 [3,1,7,0,6,12,5,9,10,13,2] [] [] t199936 = true := by
  decide +kernel
def t199935 : CertTree := (.conflictDup 3 5 7 9)
theorem t199935_ok : checkTreeNode 12 85 14 [3,1,7,13,6,12,5,9,10,0,2] [] [] t199935 = true := by
  decide +kernel
def t199934 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t199934_ok : checkTreeNode 12 85 14 [3,1,7,0,6,12,5,9,10,0,2] [13] [] t199934 = true := by
  decide +kernel
def t199933 : CertTree := (.conflictDup 5 8 8 10)
theorem t199933_ok : checkTreeNode 12 85 14 [3,1,0,6,11,9,5,7,13,8,2] [] [] t199933 = true := by
  decide +kernel
def t199932 : CertTree := (.conflictDup 1 3 5 7)
theorem t199932_ok : checkTreeNode 12 85 14 [3,1,13,6,11,9,5,7,0,8,2] [] [] t199932 = true := by
  decide +kernel
def t199931 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199931_ok : checkTreeNode 12 85 14 [3,1,0,6,11,9,5,7,0,8,2] [13] [] t199931 = true := by
  decide +kernel
def t199930 : CertTree := (.conflictDup 5 8 8 11)
theorem t199930_ok : checkTreeNode 12 85 14 [3,1,0,6,9,11,5,7,13,8,2] [] [] t199930 = true := by
  decide +kernel
def t199929 : CertTree := (.conflictDup 0 4 5 8)
theorem t199929_ok : checkTreeNode 12 85 14 [3,1,13,6,9,11,5,7,0,8,2] [] [] t199929 = true := by
  decide +kernel
def t199928 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199928_ok : checkTreeNode 12 85 14 [3,1,0,6,9,11,5,7,0,8,2] [13] [] t199928 = true := by
  decide +kernel
def t182829 : CertTree := (.conflictDup 5 7 8 10)
theorem t182829_ok : checkTreeNode 12 85 13 [3,1,0,7,6,12,5,11,9,8,2] [] [] t182829 = true := by
  decide +kernel
def t182828 : CertTree := (.conflictDup 2 4 8 11)
theorem t182828_ok : checkTreeNode 12 85 13 [3,1,12,7,6,0,5,11,9,8,2] [] [] t182828 = true := by
  decide +kernel
def t182827 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182827_ok : checkTreeNode 12 85 13 [3,1,0,7,6,0,5,11,9,8,2] [12] [] t182827 = true := by
  decide +kernel
def t182826 : CertTree := (.conflictDup 4 7 8 11)
theorem t182826_ok : checkTreeNode 12 85 13 [3,1,0,7,6,11,5,9,12,8,2] [] [] t182826 = true := by
  decide +kernel
def t182825 : CertTree := (.conflictDup 2 5 5 8)
theorem t182825_ok : checkTreeNode 12 85 13 [3,1,12,7,6,11,5,9,0,8,2] [] [] t182825 = true := by
  decide +kernel
def t182824 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182824_ok : checkTreeNode 12 85 13 [3,1,0,7,6,11,5,9,0,8,2] [12] [] t182824 = true := by
  decide +kernel
def t182823 : CertTree := (.advance 3 5 t199943)
theorem t182823_ok : checkTreeNode 12 85 13 [3,1,0,7,6,9,5,12,11,8,2] [] [] t182823 = true := by
  dsimp only [t182823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199943_ok]
  decide +kernel
def t182822 : CertTree := (.conflictDup 2 4 8 10)
theorem t182822_ok : checkTreeNode 12 85 13 [3,1,12,7,6,9,5,0,11,8,2] [] [] t182822 = true := by
  decide +kernel
def t182821 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182821_ok : checkTreeNode 12 85 13 [3,1,0,7,6,9,5,0,11,8,2] [12] [] t182821 = true := by
  decide +kernel
def t182820 : CertTree := (.conflictDup 3 6 8 11)
theorem t182820_ok : checkTreeNode 12 85 13 [3,1,0,7,6,9,5,11,12,8,2] [] [] t182820 = true := by
  decide +kernel
def t182819 : CertTree := (.conflictDup 0 3 6 8)
theorem t182819_ok : checkTreeNode 12 85 13 [3,1,12,7,6,9,5,11,0,8,2] [] [] t182819 = true := by
  decide +kernel
def t182818 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182818_ok : checkTreeNode 12 85 13 [3,1,0,7,6,9,5,11,0,8,2] [12] [] t182818 = true := by
  decide +kernel
def t182817 : CertTree := (.conflictDup 6 8 8 10)
theorem t182817_ok : checkTreeNode 12 85 13 [3,1,0,7,6,10,5,12,8,9,2] [] [] t182817 = true := by
  decide +kernel
def t182816 : CertTree := (.conflictDup 2 4 8 11)
theorem t182816_ok : checkTreeNode 12 85 13 [3,1,12,7,6,10,5,0,8,9,2] [] [] t182816 = true := by
  decide +kernel
def t182815 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182815_ok : checkTreeNode 12 85 13 [3,1,0,7,6,10,5,0,8,9,2] [12] [] t182815 = true := by
  decide +kernel
def t182814 : CertTree := (.branch false t199940 [(3,t199941),(5,t199942)])
theorem t182814_ok : checkTreeNode 12 85 13 [3,1,7,0,6,0,5,10,9,12,2] [] [] t182814 = true := by
  dsimp only [t182814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199940_ok,t199941_ok,t199942_ok]
  decide +kernel
def t182813 : CertTree := (.branch false t199937 [(3,t199938),(9,t199939)])
theorem t182813_ok : checkTreeNode 12 85 13 [3,1,7,0,6,12,5,10,9,0,2] [] [] t182813 = true := by
  dsimp only [t182813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199937_ok,t199938_ok,t199939_ok]
  decide +kernel
def t182812 : CertTree := (.conflictDup 2 4 7 9)
theorem t182812_ok : checkTreeNode 12 85 13 [3,1,7,12,6,0,5,10,9,0,2] [] [] t182812 = true := by
  decide +kernel
def t182811 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t182811_ok : checkTreeNode 12 85 13 [3,1,7,0,6,0,5,10,9,0,2] [12] [] t182811 = true := by
  decide +kernel
def t182810 : CertTree := (.conflictDup 6 8 9 11)
theorem t182810_ok : checkTreeNode 12 85 13 [3,1,7,0,6,0,5,9,10,12,2] [] [] t182810 = true := by
  decide +kernel
def t182809 : CertTree := (.branch false t199934 [(3,t199935),(9,t199936)])
theorem t182809_ok : checkTreeNode 12 85 13 [3,1,7,0,6,12,5,9,10,0,2] [] [] t182809 = true := by
  dsimp only [t182809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199934_ok,t199935_ok,t199936_ok]
  decide +kernel
def t182808 : CertTree := (.conflictDup 2 4 7 9)
theorem t182808_ok : checkTreeNode 12 85 13 [3,1,7,12,6,0,5,9,10,0,2] [] [] t182808 = true := by
  decide +kernel
def t182807 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t182807_ok : checkTreeNode 12 85 13 [3,1,7,0,6,0,5,9,10,0,2] [12] [] t182807 = true := by
  decide +kernel
def t182806 : CertTree := (.conflictDup 3 5 7 9)
theorem t182806_ok : checkTreeNode 12 85 13 [3,1,0,6,12,11,5,8,10,7,2] [] [] t182806 = true := by
  decide +kernel
def t182805 : CertTree := (.conflictDup 1 4 8 11)
theorem t182805_ok : checkTreeNode 12 85 13 [3,1,12,6,0,11,5,8,10,7,2] [] [] t182805 = true := by
  decide +kernel
def t182804 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182804_ok : checkTreeNode 12 85 13 [3,1,0,6,0,11,5,8,10,7,2] [12] [] t182804 = true := by
  decide +kernel
def t182803 : CertTree := (.conflictDup 3 5 8 10)
theorem t182803_ok : checkTreeNode 12 85 13 [3,1,0,6,12,10,5,8,11,7,2] [] [] t182803 = true := by
  decide +kernel
def t182802 : CertTree := (.conflictDup 2 4 8 10)
theorem t182802_ok : checkTreeNode 12 85 13 [3,1,12,6,0,10,5,8,11,7,2] [] [] t182802 = true := by
  decide +kernel
def t182801 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182801_ok : checkTreeNode 12 85 13 [3,1,0,6,0,10,5,8,11,7,2] [12] [] t182801 = true := by
  decide +kernel
def t182800 : CertTree := (.conflictDup 4 6 8 11)
theorem t182800_ok : checkTreeNode 12 85 13 [3,1,0,6,11,10,5,8,12,7,2] [] [] t182800 = true := by
  decide +kernel
def t182799 : CertTree := (.conflictDup 1 3 6 8)
theorem t182799_ok : checkTreeNode 12 85 13 [3,1,12,6,11,10,5,8,0,7,2] [] [] t182799 = true := by
  decide +kernel
def t182798 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182798_ok : checkTreeNode 12 85 13 [3,1,0,6,11,10,5,8,0,7,2] [12] [] t182798 = true := by
  decide +kernel
def t182797 : CertTree := (.conflictDup 3 6 7 11)
theorem t182797_ok : checkTreeNode 12 85 13 [3,1,0,6,10,12,5,8,11,7,2] [] [] t182797 = true := by
  decide +kernel
def t182796 : CertTree := (.conflictDup 2 4 8 10)
theorem t182796_ok : checkTreeNode 12 85 13 [3,1,12,6,10,0,5,8,11,7,2] [] [] t182796 = true := by
  decide +kernel
def t182795 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182795_ok : checkTreeNode 12 85 13 [3,1,0,6,10,0,5,8,11,7,2] [12] [] t182795 = true := by
  decide +kernel
def t182794 : CertTree := (.conflictDup 3 6 6 9)
theorem t182794_ok : checkTreeNode 12 85 13 [3,1,0,6,12,8,5,11,10,7,2] [] [] t182794 = true := by
  decide +kernel
def t182793 : CertTree := (.conflictDup 1 4 8 11)
theorem t182793_ok : checkTreeNode 12 85 13 [3,1,12,6,0,8,5,11,10,7,2] [] [] t182793 = true := by
  decide +kernel
def t182792 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182792_ok : checkTreeNode 12 85 13 [3,1,0,6,0,8,5,11,10,7,2] [12] [] t182792 = true := by
  decide +kernel
def t182791 : CertTree := (.conflictDup 4 6 8 11)
theorem t182791_ok : checkTreeNode 12 85 13 [3,1,0,6,12,8,5,10,11,7,2] [] [] t182791 = true := by
  decide +kernel
def t182790 : CertTree := (.conflictDup 2 4 8 10)
theorem t182790_ok : checkTreeNode 12 85 13 [3,1,12,6,0,8,5,10,11,7,2] [] [] t182790 = true := by
  decide +kernel
def t182789 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182789_ok : checkTreeNode 12 85 13 [3,1,0,6,0,8,5,10,11,7,2] [12] [] t182789 = true := by
  decide +kernel
def t182788 : CertTree := (.conflictDup 4 6 8 10)
theorem t182788_ok : checkTreeNode 12 85 13 [3,1,0,6,11,8,5,10,12,7,2] [] [] t182788 = true := by
  decide +kernel
def t182787 : CertTree := (.conflictDup 1 3 5 7)
theorem t182787_ok : checkTreeNode 12 85 13 [3,1,12,6,11,8,5,10,0,7,2] [] [] t182787 = true := by
  decide +kernel
def t182786 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182786_ok : checkTreeNode 12 85 13 [3,1,0,6,11,8,5,10,0,7,2] [12] [] t182786 = true := by
  decide +kernel
def t182785 : CertTree := (.conflictDup 5 7 8 10)
theorem t182785_ok : checkTreeNode 12 85 13 [3,1,0,6,8,12,5,11,10,7,2] [] [] t182785 = true := by
  decide +kernel
def t182784 : CertTree := (.conflictDup 1 4 8 11)
theorem t182784_ok : checkTreeNode 12 85 13 [3,1,12,6,8,0,5,11,10,7,2] [] [] t182784 = true := by
  decide +kernel
def t182783 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182783_ok : checkTreeNode 12 85 13 [3,1,0,6,8,0,5,11,10,7,2] [12] [] t182783 = true := by
  decide +kernel
def t182782 : CertTree := (.conflictDup 4 6 8 11)
theorem t182782_ok : checkTreeNode 12 85 13 [3,1,0,6,8,12,5,10,11,7,2] [] [] t182782 = true := by
  decide +kernel
def t182781 : CertTree := (.conflictDup 2 4 8 10)
theorem t182781_ok : checkTreeNode 12 85 13 [3,1,12,6,8,0,5,10,11,7,2] [] [] t182781 = true := by
  decide +kernel
def t182780 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182780_ok : checkTreeNode 12 85 13 [3,1,0,6,8,0,5,10,11,7,2] [12] [] t182780 = true := by
  decide +kernel
def t182779 : CertTree := (.conflictDup 4 6 8 10)
theorem t182779_ok : checkTreeNode 12 85 13 [3,1,0,6,8,11,5,10,12,7,2] [] [] t182779 = true := by
  decide +kernel
def t182778 : CertTree := (.conflictDup 2 5 5 8)
theorem t182778_ok : checkTreeNode 12 85 13 [3,1,12,6,8,11,5,10,0,7,2] [] [] t182778 = true := by
  decide +kernel
def t182777 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182777_ok : checkTreeNode 12 85 13 [3,1,0,6,8,11,5,10,0,7,2] [12] [] t182777 = true := by
  decide +kernel
def t182776 : CertTree := (.conflictDup 4 7 7 9)
theorem t182776_ok : checkTreeNode 12 85 13 [3,1,0,6,8,10,5,11,12,7,2] [] [] t182776 = true := by
  decide +kernel
def t182775 : CertTree := (.conflictDup 0 3 6 8)
theorem t182775_ok : checkTreeNode 12 85 13 [3,1,12,6,8,10,5,11,0,7,2] [] [] t182775 = true := by
  decide +kernel
def t182774 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182774_ok : checkTreeNode 12 85 13 [3,1,0,6,8,10,5,11,0,7,2] [12] [] t182774 = true := by
  decide +kernel
def t182773 : CertTree := (.branch false t199931 [(2,t199932),(8,t199933)])
theorem t182773_ok : checkTreeNode 12 85 13 [3,1,0,6,11,9,5,7,0,8,2] [] [] t182773 = true := by
  dsimp only [t182773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199931_ok,t199932_ok,t199933_ok]
  decide +kernel
def t182772 : CertTree := (.branch false t199928 [(2,t199929),(8,t199930)])
theorem t182772_ok : checkTreeNode 12 85 13 [3,1,0,6,9,11,5,7,0,8,2] [] [] t182772 = true := by
  dsimp only [t182772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199928_ok,t199929_ok,t199930_ok]
  decide +kernel
def t152703 : CertTree := (.branch false t182827 [(2,t182828),(5,t182829)])
theorem t152703_ok : checkTreeNode 12 85 12 [3,1,0,7,6,0,5,11,9,8,2] [] [] t152703 = true := by
  dsimp only [t152703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182827_ok,t182828_ok,t182829_ok]
  decide +kernel
def t152702 : CertTree := (.conflictDup 4 6 8 10)
theorem t152702_ok : checkTreeNode 12 85 12 [3,1,0,7,6,11,5,0,9,8,2] [] [] t152702 = true := by
  decide +kernel
def t152701 : CertTree := (.conflictDup 1 4 8 11)
theorem t152701_ok : checkTreeNode 12 85 12 [3,1,11,7,6,0,5,0,9,8,2] [] [] t152701 = true := by
  decide +kernel
def t152700 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t152700_ok : checkTreeNode 12 85 12 [3,1,0,7,6,0,5,0,9,8,2] [11] [] t152700 = true := by
  decide +kernel
def t152699 : CertTree := (.dual 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t152699_ok : checkTreeNode 12 85 12 [3,1,0,7,6,0,5,9,11,8,2] [] [] t152699 = true := by
  decide +kernel
def t152698 : CertTree := (.branch false t182824 [(2,t182825),(8,t182826)])
theorem t152698_ok : checkTreeNode 12 85 12 [3,1,0,7,6,11,5,9,0,8,2] [] [] t152698 = true := by
  dsimp only [t152698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182824_ok,t182825_ok,t182826_ok]
  decide +kernel
def t152697 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t152697_ok : checkTreeNode 12 85 12 [3,1,11,7,6,0,5,9,0,8,2] [] [] t152697 = true := by
  decide +kernel
def t152696 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152696_ok : checkTreeNode 12 85 12 [3,1,0,7,6,0,5,9,0,8,2] [11] [] t152696 = true := by
  decide +kernel
def t152695 : CertTree := (.branch false t182821 [(2,t182822),(7,t182823)])
theorem t152695_ok : checkTreeNode 12 85 12 [3,1,0,7,6,9,5,0,11,8,2] [] [] t152695 = true := by
  dsimp only [t152695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182821_ok,t182822_ok,t182823_ok]
  decide +kernel
def t152694 : CertTree := (.branch false t182818 [(2,t182819),(8,t182820)])
theorem t152694_ok : checkTreeNode 12 85 12 [3,1,0,7,6,9,5,11,0,8,2] [] [] t152694 = true := by
  dsimp only [t152694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182818_ok,t182819_ok,t182820_ok]
  decide +kernel
def t152693 : CertTree := (.conflictDup 0 3 4 6)
theorem t152693_ok : checkTreeNode 12 85 12 [3,1,11,7,6,9,5,0,0,8,2] [] [] t152693 = true := by
  decide +kernel
def t152692 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152692_ok : checkTreeNode 12 85 12 [3,1,0,7,6,9,5,0,0,8,2] [11] [] t152692 = true := by
  decide +kernel
def t152691 : CertTree := (.branch false t182815 [(2,t182816),(7,t182817)])
theorem t152691_ok : checkTreeNode 12 85 12 [3,1,0,7,6,10,5,0,8,9,2] [] [] t152691 = true := by
  dsimp only [t152691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182815_ok,t182816_ok,t182817_ok]
  decide +kernel
def t152690 : CertTree := (.branch false t182811 [(3,t182812),(5,t182813),(9,t182814)])
theorem t152690_ok : checkTreeNode 12 85 12 [3,1,7,0,6,0,5,10,9,0,2] [] [] t152690 = true := by
  dsimp only [t152690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182811_ok,t182812_ok,t182813_ok,t182814_ok]
  decide +kernel
def t152689 : CertTree := (.branch false t182807 [(3,t182808),(5,t182809),(9,t182810)])
theorem t152689_ok : checkTreeNode 12 85 12 [3,1,7,0,6,0,5,9,10,0,2] [] [] t152689 = true := by
  dsimp only [t152689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182807_ok,t182808_ok,t182809_ok,t182810_ok]
  decide +kernel
def t152688 : CertTree := (.conflictDup 3 5 6 8)
theorem t152688_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,5,11,8,7,2] [] [] t152688 = true := by
  decide +kernel
def t152687 : CertTree := (.conflictDup 3 5 5 7)
theorem t152687_ok : checkTreeNode 12 85 12 [3,1,0,6,10,11,5,0,8,7,2] [] [] t152687 = true := by
  decide +kernel
def t152686 : CertTree := (.conflictDup 2 4 8 11)
theorem t152686_ok : checkTreeNode 12 85 12 [3,1,11,6,10,0,5,0,8,7,2] [] [] t152686 = true := by
  decide +kernel
def t152685 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t152685_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,5,0,8,7,2] [11] [] t152685 = true := by
  decide +kernel
def t152684 : CertTree := (.branch false t182804 [(2,t182805),(4,t182806)])
theorem t152684_ok : checkTreeNode 12 85 12 [3,1,0,6,0,11,5,8,10,7,2] [] [] t152684 = true := by
  dsimp only [t152684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182804_ok,t182805_ok,t182806_ok]
  decide +kernel
def t152683 : CertTree := (.conflictDup 3 5 8 10)
theorem t152683_ok : checkTreeNode 12 85 12 [3,1,0,6,11,0,5,8,10,7,2] [] [] t152683 = true := by
  decide +kernel
def t152682 : CertTree := (.conflictDup 2 4 8 10)
theorem t152682_ok : checkTreeNode 12 85 12 [3,1,11,6,0,0,5,8,10,7,2] [] [] t152682 = true := by
  decide +kernel
def t152681 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t152681_ok : checkTreeNode 12 85 12 [3,1,0,6,0,0,5,8,10,7,2] [11] [] t152681 = true := by
  decide +kernel
def t152680 : CertTree := (.branch false t182801 [(2,t182802),(4,t182803)])
theorem t152680_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,5,8,11,7,2] [] [] t152680 = true := by
  dsimp only [t152680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182801_ok,t182802_ok,t182803_ok]
  decide +kernel
def t152679 : CertTree := (.branch false t182798 [(2,t182799),(8,t182800)])
theorem t152679_ok : checkTreeNode 12 85 12 [3,1,0,6,11,10,5,8,0,7,2] [] [] t152679 = true := by
  dsimp only [t152679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182798_ok,t182799_ok,t182800_ok]
  decide +kernel
def t152678 : CertTree := (.conflictDup 0 3 5 7)
theorem t152678_ok : checkTreeNode 12 85 12 [3,1,11,6,0,10,5,8,0,7,2] [] [] t152678 = true := by
  decide +kernel
def t152677 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152677_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,5,8,0,7,2] [11] [] t152677 = true := by
  decide +kernel
def t152676 : CertTree := (.branch false t182795 [(2,t182796),(5,t182797)])
theorem t152676_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,5,8,11,7,2] [] [] t152676 = true := by
  dsimp only [t152676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182795_ok,t182796_ok,t182797_ok]
  decide +kernel
def t152675 : CertTree := (.conflictDup 3 5 5 7)
theorem t152675_ok : checkTreeNode 12 85 12 [3,1,0,6,10,11,5,8,0,7,2] [] [] t152675 = true := by
  decide +kernel
def t152674 : CertTree := (.dual 1 [(1,p 0x94a4318c)] [])
theorem t152674_ok : checkTreeNode 12 85 12 [3,1,11,6,10,0,5,8,0,7,2] [] [] t152674 = true := by
  decide +kernel
def t152673 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152673_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,5,8,0,7,2] [11] [] t152673 = true := by
  decide +kernel
def t152672 : CertTree := (.branch false t182792 [(2,t182793),(4,t182794)])
theorem t152672_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,5,11,10,7,2] [] [] t152672 = true := by
  dsimp only [t152672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182792_ok,t182793_ok,t182794_ok]
  decide +kernel
def t152671 : CertTree := (.conflictDup 4 6 8 11)
theorem t152671_ok : checkTreeNode 12 85 12 [3,1,0,6,11,8,5,0,10,7,2] [] [] t152671 = true := by
  decide +kernel
def t152670 : CertTree := (.conflictDup 2 4 8 10)
theorem t152670_ok : checkTreeNode 12 85 12 [3,1,11,6,0,8,5,0,10,7,2] [] [] t152670 = true := by
  decide +kernel
def t152669 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152669_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,5,0,10,7,2] [11] [] t152669 = true := by
  decide +kernel
def t152668 : CertTree := (.branch false t182789 [(2,t182790),(4,t182791)])
theorem t152668_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,5,10,11,7,2] [] [] t152668 = true := by
  dsimp only [t152668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182789_ok,t182790_ok,t182791_ok]
  decide +kernel
def t152667 : CertTree := (.branch false t182786 [(2,t182787),(8,t182788)])
theorem t152667_ok : checkTreeNode 12 85 12 [3,1,0,6,11,8,5,10,0,7,2] [] [] t152667 = true := by
  dsimp only [t152667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182786_ok,t182787_ok,t182788_ok]
  decide +kernel
def t152666 : CertTree := (.conflictDup 0 3 6 8)
theorem t152666_ok : checkTreeNode 12 85 12 [3,1,11,6,0,8,5,10,0,7,2] [] [] t152666 = true := by
  decide +kernel
def t152665 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152665_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,5,10,0,7,2] [11] [] t152665 = true := by
  decide +kernel
def t152664 : CertTree := (.conflictDup 4 6 8 10)
theorem t152664_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,5,0,11,7,2] [] [] t152664 = true := by
  decide +kernel
def t152663 : CertTree := (.conflictDup 3 5 6 8)
theorem t152663_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,5,11,0,7,2] [] [] t152663 = true := by
  decide +kernel
def t152662 : CertTree := (.conflictDup 1 4 4 6)
theorem t152662_ok : checkTreeNode 12 85 12 [3,1,11,6,10,8,5,0,0,7,2] [] [] t152662 = true := by
  decide +kernel
def t152661 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152661_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,5,0,0,7,2] [11] [] t152661 = true := by
  decide +kernel
def t152660 : CertTree := (.branch false t182783 [(2,t182784),(5,t182785)])
theorem t152660_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,5,11,10,7,2] [] [] t152660 = true := by
  dsimp only [t152660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182783_ok,t182784_ok,t182785_ok]
  decide +kernel
def t152659 : CertTree := (.conflictDup 4 6 8 11)
theorem t152659_ok : checkTreeNode 12 85 12 [3,1,0,6,8,11,5,0,10,7,2] [] [] t152659 = true := by
  decide +kernel
def t152658 : CertTree := (.conflictDup 2 4 8 10)
theorem t152658_ok : checkTreeNode 12 85 12 [3,1,11,6,8,0,5,0,10,7,2] [] [] t152658 = true := by
  decide +kernel
def t152657 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t152657_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,5,0,10,7,2] [11] [] t152657 = true := by
  decide +kernel
def t152656 : CertTree := (.branch false t182780 [(2,t182781),(5,t182782)])
theorem t152656_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,5,10,11,7,2] [] [] t152656 = true := by
  dsimp only [t152656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182780_ok,t182781_ok,t182782_ok]
  decide +kernel
def t152655 : CertTree := (.branch false t182777 [(2,t182778),(8,t182779)])
theorem t152655_ok : checkTreeNode 12 85 12 [3,1,0,6,8,11,5,10,0,7,2] [] [] t152655 = true := by
  dsimp only [t152655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182777_ok,t182778_ok,t182779_ok]
  decide +kernel
def t152654 : CertTree := (.conflictDup 0 3 6 8)
theorem t152654_ok : checkTreeNode 12 85 12 [3,1,11,6,8,0,5,10,0,7,2] [] [] t152654 = true := by
  decide +kernel
def t152653 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152653_ok : checkTreeNode 12 85 12 [3,1,0,6,8,0,5,10,0,7,2] [11] [] t152653 = true := by
  decide +kernel
def t152652 : CertTree := (.conflictDup 4 6 8 10)
theorem t152652_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,5,0,11,7,2] [] [] t152652 = true := by
  decide +kernel
def t152651 : CertTree := (.branch false t182774 [(2,t182775),(8,t182776)])
theorem t152651_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,5,11,0,7,2] [] [] t152651 = true := by
  dsimp only [t152651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182774_ok,t182775_ok,t182776_ok]
  decide +kernel
def t152650 : CertTree := (.conflictDup 0 3 5 7)
theorem t152650_ok : checkTreeNode 12 85 12 [3,1,11,6,8,10,5,0,0,7,2] [] [] t152650 = true := by
  decide +kernel
def t152649 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152649_ok : checkTreeNode 12 85 12 [3,1,0,6,8,10,5,0,0,7,2] [11] [] t152649 = true := by
  decide +kernel
def t152648 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t152648_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,5,11,7,8,2] [] [] t152648 = true := by
  decide +kernel
def t152647 : CertTree := (.conflictDup 3 5 8 11)
theorem t152647_ok : checkTreeNode 12 85 12 [3,1,0,6,11,9,5,0,7,8,2] [] [] t152647 = true := by
  decide +kernel
def t152646 : CertTree := (.conflictDup 2 4 8 11)
theorem t152646_ok : checkTreeNode 12 85 12 [3,1,11,6,0,9,5,0,7,8,2] [] [] t152646 = true := by
  decide +kernel
def t152645 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152645_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,5,0,7,8,2] [11] [] t152645 = true := by
  decide +kernel
def t152644 : CertTree := (.conflictDup 5 8 8 11)
theorem t152644_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,5,7,11,8,2] [] [] t152644 = true := by
  decide +kernel
def t152643 : CertTree := (.advance 6 8 t182773)
theorem t152643_ok : checkTreeNode 12 85 12 [3,1,0,6,11,9,5,7,0,8,2] [] [] t152643 = true := by
  dsimp only [t152643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182773_ok]
  decide +kernel
def t152642 : CertTree := (.conflictDup 1 3 6 8)
theorem t152642_ok : checkTreeNode 12 85 12 [3,1,11,6,0,9,5,7,0,8,2] [] [] t152642 = true := by
  decide +kernel
def t152641 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152641_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,5,7,0,8,2] [11] [] t152641 = true := by
  decide +kernel
def t152640 : CertTree := (.dual 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t152640_ok : checkTreeNode 12 85 12 [3,1,0,6,9,0,5,7,11,8,2] [] [] t152640 = true := by
  decide +kernel
def t152639 : CertTree := (.advance 6 8 t182772)
theorem t152639_ok : checkTreeNode 12 85 12 [3,1,0,6,9,11,5,7,0,8,2] [] [] t152639 = true := by
  dsimp only [t152639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182772_ok]
  decide +kernel
def t152638 : CertTree := (.conflictDup 1 3 6 8)
theorem t152638_ok : checkTreeNode 12 85 12 [3,1,11,6,9,0,5,7,0,8,2] [] [] t152638 = true := by
  decide +kernel
def t152637 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152637_ok : checkTreeNode 12 85 12 [3,1,0,6,9,0,5,7,0,8,2] [11] [] t152637 = true := by
  decide +kernel
def t113034 : CertTree := (.branch false t152700 [(2,t152701),(5,t152702),(7,t152703)])
theorem t113034_ok : checkTreeNode 12 85 11 [3,1,0,7,6,0,5,0,9,8,2] [] [] t113034 = true := by
  dsimp only [t113034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152700_ok,t152701_ok,t152702_ok,t152703_ok]
  decide +kernel
def t113033 : CertTree := (.branch false t152696 [(2,t152697),(5,t152698),(8,t152699)])
theorem t113033_ok : checkTreeNode 12 85 11 [3,1,0,7,6,0,5,9,0,8,2] [] [] t113033 = true := by
  dsimp only [t113033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152696_ok,t152697_ok,t152698_ok,t152699_ok]
  decide +kernel
def t113032 : CertTree := (.branch false t152692 [(2,t152693),(7,t152694),(8,t152695)])
theorem t113032_ok : checkTreeNode 12 85 11 [3,1,0,7,6,9,5,0,0,8,2] [] [] t113032 = true := by
  dsimp only [t113032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152692_ok,t152693_ok,t152694_ok,t152695_ok]
  decide +kernel
def t113031 : CertTree := (.dual 9999 [(556,p 0x4c831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t113031_ok : checkTreeNode 12 85 11 [3,1,0,7,6,0,5,10,8,9,2] [] [] t113031 = true := by
  decide +kernel
def t113030 : CertTree := (.advance 9 11 t152691)
theorem t113030_ok : checkTreeNode 12 85 11 [3,1,0,7,6,10,5,0,8,9,2] [] [] t113030 = true := by
  dsimp only [t113030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152691_ok]
  decide +kernel
def t113029 : CertTree := (.conflictDup 1 3 9 11)
theorem t113029_ok : checkTreeNode 12 85 11 [3,1,10,7,6,0,5,0,8,9,2] [] [] t113029 = true := by
  decide +kernel
def t113028 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t113028_ok : checkTreeNode 12 85 11 [3,1,0,7,6,0,5,0,8,9,2] [10] [] t113028 = true := by
  decide +kernel
def t113027 : CertTree := (.conflictDup 4 7 8 11)
theorem t113027_ok : checkTreeNode 12 85 11 [3,1,0,7,6,9,5,0,8,10,2] [] [] t113027 = true := by
  decide +kernel
def t113026 : CertTree := (.conflictDup 4 6 6 8)
theorem t113026_ok : checkTreeNode 12 85 11 [3,1,0,7,6,9,5,10,8,0,2] [] [] t113026 = true := by
  decide +kernel
def t113025 : CertTree := (.conflictDup 0 3 5 7)
theorem t113025_ok : checkTreeNode 12 85 11 [3,1,10,7,6,9,5,0,8,0,2] [] [] t113025 = true := by
  decide +kernel
def t113024 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113024_ok : checkTreeNode 12 85 11 [3,1,0,7,6,9,5,0,8,0,2] [10] [] t113024 = true := by
  decide +kernel
def t113023 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t113023_ok : checkTreeNode 12 85 11 [3,1,7,0,6,0,5,0,9,10,2] [] [] t113023 = true := by
  decide +kernel
def t113022 : CertTree := (.advance 0 3 t152690)
theorem t113022_ok : checkTreeNode 12 85 11 [3,1,7,0,6,0,5,10,9,0,2] [] [] t113022 = true := by
  dsimp only [t113022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152690_ok]
  decide +kernel
def t113021 : CertTree := (.dual 10 [(1,p 0x5cb524992838841858a41852082102),(2,p 0x5a9444841c2108),(1,p 0x16a5084202108)] [])
theorem t113021_ok : checkTreeNode 12 85 11 [3,1,7,0,6,10,5,0,9,0,2] [] [] t113021 = true := by
  decide +kernel
def t113020 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t113020_ok : checkTreeNode 12 85 11 [3,1,7,10,6,0,5,0,9,0,2] [] [] t113020 = true := by
  decide +kernel
def t113019 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t113019_ok : checkTreeNode 12 85 11 [3,1,7,0,6,0,5,0,9,0,2] [10] [] t113019 = true := by
  decide +kernel
def t113018 : CertTree := (.dual 9 [(1,p 0x5cb4a04a4e44831468a41852082902),(2,p 0x94a4318c)] [])
theorem t113018_ok : checkTreeNode 12 85 11 [3,1,7,0,6,0,5,9,0,10,2] [] [] t113018 = true := by
  decide +kernel
def t113017 : CertTree := (.advance 0 3 t152689)
theorem t113017_ok : checkTreeNode 12 85 11 [3,1,7,0,6,0,5,9,10,0,2] [] [] t113017 = true := by
  dsimp only [t113017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152689_ok]
  decide +kernel
def t113016 : CertTree := (.dual 3335 [(139,p 0xbae5a502d2712930949488e41872083102),(1111,p 0x5c94a42108)] [])
theorem t113016_ok : checkTreeNode 12 85 11 [3,1,7,0,6,10,5,9,0,0,2] [] [] t113016 = true := by
  decide +kernel
def t113015 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c99062873103186),(1,p 0x175cb4a04a4e4473143188),(2,p 0xbae5a504473143188),(3,p 0x172d291e318a),(1,p 0xb528318c)] [])
theorem t113015_ok : checkTreeNode 12 85 11 [3,1,7,10,6,0,5,9,0,0,2] [] [] t113015 = true := by
  decide +kernel
def t113014 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t113014_ok : checkTreeNode 12 85 11 [3,1,7,0,6,0,5,9,0,0,2] [10] [] t113014 = true := by
  decide +kernel
def t113013 : CertTree := (.conflictDup 6 8 8 10)
theorem t113013_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,5,10,8,7,2] [] [] t113013 = true := by
  decide +kernel
def t113012 : CertTree := (.conflictDup 5 7 8 10)
theorem t113012_ok : checkTreeNode 12 85 11 [3,1,0,6,0,10,5,0,8,7,2] [] [] t113012 = true := by
  decide +kernel
def t113011 : CertTree := (.branch false t152685 [(2,t152686),(5,t152687),(7,t152688)])
theorem t113011_ok : checkTreeNode 12 85 11 [3,1,0,6,10,0,5,0,8,7,2] [] [] t113011 = true := by
  dsimp only [t113011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152685_ok,t152686_ok,t152687_ok,t152688_ok]
  decide +kernel
def t113010 : CertTree := (.conflictDup 1 4 8 11)
theorem t113010_ok : checkTreeNode 12 85 11 [3,1,10,6,0,0,5,0,8,7,2] [] [] t113010 = true := by
  decide +kernel
def t113009 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t113009_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,5,0,8,7,2] [10] [] t113009 = true := by
  decide +kernel
def t113008 : CertTree := (.branch false t152681 [(2,t152682),(4,t152683),(5,t152684)])
theorem t113008_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,5,8,10,7,2] [] [] t113008 = true := by
  dsimp only [t113008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152681_ok,t152682_ok,t152683_ok,t152684_ok]
  decide +kernel
def t113007 : CertTree := (.branch false t152677 [(2,t152678),(4,t152679),(8,t152680)])
theorem t113007_ok : checkTreeNode 12 85 11 [3,1,0,6,0,10,5,8,0,7,2] [] [] t113007 = true := by
  dsimp only [t113007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152677_ok,t152678_ok,t152679_ok,t152680_ok]
  decide +kernel
def t113006 : CertTree := (.branch false t152673 [(2,t152674),(5,t152675),(8,t152676)])
theorem t113006_ok : checkTreeNode 12 85 11 [3,1,0,6,10,0,5,8,0,7,2] [] [] t113006 = true := by
  dsimp only [t113006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152673_ok,t152674_ok,t152675_ok,t152676_ok]
  decide +kernel
def t113005 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t113005_ok : checkTreeNode 12 85 11 [3,1,10,6,0,0,5,8,0,7,2] [] [] t113005 = true := by
  decide +kernel
def t113004 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113004_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,5,8,0,7,2] [10] [] t113004 = true := by
  decide +kernel
def t113003 : CertTree := (.branch false t152669 [(2,t152670),(4,t152671),(7,t152672)])
theorem t113003_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,5,0,10,7,2] [] [] t113003 = true := by
  dsimp only [t113003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152669_ok,t152670_ok,t152671_ok,t152672_ok]
  decide +kernel
def t113002 : CertTree := (.branch false t152665 [(2,t152666),(4,t152667),(8,t152668)])
theorem t113002_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,5,10,0,7,2] [] [] t113002 = true := by
  dsimp only [t113002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152665_ok,t152666_ok,t152667_ok,t152668_ok]
  decide +kernel
def t113001 : CertTree := (.branch false t152661 [(2,t152662),(7,t152663),(8,t152664)])
theorem t113001_ok : checkTreeNode 12 85 11 [3,1,0,6,10,8,5,0,0,7,2] [] [] t113001 = true := by
  dsimp only [t113001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152661_ok,t152662_ok,t152663_ok,t152664_ok]
  decide +kernel
def t113000 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t113000_ok : checkTreeNode 12 85 11 [3,1,10,6,0,8,5,0,0,7,2] [] [] t113000 = true := by
  decide +kernel
def t112999 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t112999_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,5,0,0,7,2] [10] [] t112999 = true := by
  decide +kernel
def t112998 : CertTree := (.branch false t152657 [(2,t152658),(5,t152659),(7,t152660)])
theorem t112998_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,5,0,10,7,2] [] [] t112998 = true := by
  dsimp only [t112998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152657_ok,t152658_ok,t152659_ok,t152660_ok]
  decide +kernel
def t112997 : CertTree := (.branch false t152653 [(2,t152654),(5,t152655),(8,t152656)])
theorem t112997_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,5,10,0,7,2] [] [] t112997 = true := by
  dsimp only [t112997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152653_ok,t152654_ok,t152655_ok,t152656_ok]
  decide +kernel
def t112996 : CertTree := (.branch false t152649 [(2,t152650),(7,t152651),(8,t152652)])
theorem t112996_ok : checkTreeNode 12 85 11 [3,1,0,6,8,10,5,0,0,7,2] [] [] t112996 = true := by
  dsimp only [t112996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152649_ok,t152650_ok,t152651_ok,t152652_ok]
  decide +kernel
def t112995 : CertTree := (.conflictDup 0 3 3 5)
theorem t112995_ok : checkTreeNode 12 85 11 [3,1,10,6,8,0,5,0,0,7,2] [] [] t112995 = true := by
  decide +kernel
def t112994 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t112994_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,5,0,0,7,2] [10] [] t112994 = true := by
  decide +kernel
def t112993 : CertTree := (.branch false t152645 [(2,t152646),(4,t152647),(7,t152648)])
theorem t112993_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,5,0,7,8,2] [] [] t112993 = true := by
  dsimp only [t112993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152645_ok,t152646_ok,t152647_ok,t152648_ok]
  decide +kernel
def t112992 : CertTree := (.dual 10000 [(667,p 0x22394824418820c2),(666,p 0x1e314824418820c2),(667,p 0x1a29481c318818c2)] [])
theorem t112992_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,5,10,7,9,2] [] [] t112992 = true := by
  decide +kernel
def t112991 : CertTree := (.conflictDup 4 6 8 11)
theorem t112991_ok : checkTreeNode 12 85 11 [3,1,0,6,10,8,5,0,7,9,2] [] [] t112991 = true := by
  decide +kernel
def t112990 : CertTree := (.conflictDup 1 3 9 11)
theorem t112990_ok : checkTreeNode 12 85 11 [3,1,10,6,0,8,5,0,7,9,2] [] [] t112990 = true := by
  decide +kernel
def t112989 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t112989_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,5,0,7,9,2] [10] [] t112989 = true := by
  decide +kernel
def t112988 : CertTree := (.conflictDup 4 6 8 10)
theorem t112988_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,5,0,7,10,2] [] [] t112988 = true := by
  decide +kernel
def t112987 : CertTree := (.conflictDup 4 6 7 9)
theorem t112987_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,5,10,7,0,2] [] [] t112987 = true := by
  decide +kernel
def t112986 : CertTree := (.conflictDup 1 4 4 6)
theorem t112986_ok : checkTreeNode 12 85 11 [3,1,10,6,9,8,5,0,7,0,2] [] [] t112986 = true := by
  decide +kernel
def t112985 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112985_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,5,0,7,0,2] [10] [] t112985 = true := by
  decide +kernel
def t112984 : CertTree := (.dual 9999 [(556,p 0x4c831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t112984_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,5,10,7,9,2] [] [] t112984 = true := by
  decide +kernel
def t112983 : CertTree := (.conflictDup 4 6 8 11)
theorem t112983_ok : checkTreeNode 12 85 11 [3,1,0,6,8,10,5,0,7,9,2] [] [] t112983 = true := by
  decide +kernel
def t112982 : CertTree := (.conflictDup 1 3 9 11)
theorem t112982_ok : checkTreeNode 12 85 11 [3,1,10,6,8,0,5,0,7,9,2] [] [] t112982 = true := by
  decide +kernel
def t112981 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t112981_ok : checkTreeNode 12 85 11 [3,1,0,6,8,0,5,0,7,9,2] [10] [] t112981 = true := by
  decide +kernel
def t112980 : CertTree := (.branch false t152641 [(2,t152642),(4,t152643),(8,t152644)])
theorem t112980_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,5,7,0,8,2] [] [] t112980 = true := by
  dsimp only [t112980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152641_ok,t152642_ok,t152643_ok,t152644_ok]
  decide +kernel
def t112979 : CertTree := (.branch false t152637 [(2,t152638),(5,t152639),(8,t152640)])
theorem t112979_ok : checkTreeNode 12 85 11 [3,1,0,6,9,0,5,7,0,8,2] [] [] t112979 = true := by
  dsimp only [t112979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152637_ok,t152638_ok,t152639_ok,t152640_ok]
  decide +kernel
def t112978 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t112978_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,5,7,10,9,2] [] [] t112978 = true := by
  decide +kernel
def t112977 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t112977_ok : checkTreeNode 12 85 11 [3,1,0,6,10,8,5,7,0,9,2] [] [] t112977 = true := by
  decide +kernel
def t112976 : CertTree := (.conflictDup 1 3 9 11)
theorem t112976_ok : checkTreeNode 12 85 11 [3,1,10,6,0,8,5,7,0,9,2] [] [] t112976 = true := by
  decide +kernel
def t112975 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t112975_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,5,7,0,9,2] [10] [] t112975 = true := by
  decide +kernel
def t74298 : CertTree := (.advance 9 11 t113034)
theorem t74298_ok : checkTreeNode 12 85 10 [3,1,0,7,6,0,5,0,9,8,2] [] [] t74298 = true := by
  dsimp only [t74298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113034_ok]
  decide +kernel
def t74297 : CertTree := (.advance 9 11 t113033)
theorem t74297_ok : checkTreeNode 12 85 10 [3,1,0,7,6,0,5,9,0,8,2] [] [] t74297 = true := by
  dsimp only [t74297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113033_ok]
  decide +kernel
def t74296 : CertTree := (.advance 9 11 t113032)
theorem t74296_ok : checkTreeNode 12 85 10 [3,1,0,7,6,9,5,0,0,8,2] [] [] t74296 = true := by
  dsimp only [t74296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113032_ok]
  decide +kernel
def t74295 : CertTree := (.conflictDup 1 3 9 11)
theorem t74295_ok : checkTreeNode 12 85 10 [3,1,9,7,6,0,5,0,0,8,2] [] [] t74295 = true := by
  decide +kernel
def t74294 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t74294_ok : checkTreeNode 12 85 10 [3,1,0,7,6,0,5,0,0,8,2] [9] [] t74294 = true := by
  decide +kernel
def t74293 : CertTree := (.branch false t113028 [(2,t113029),(5,t113030),(7,t113031)])
theorem t74293_ok : checkTreeNode 12 85 10 [3,1,0,7,6,0,5,0,8,9,2] [] [] t74293 = true := by
  dsimp only [t74293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113028_ok,t113029_ok,t113030_ok,t113031_ok]
  decide +kernel
def t74292 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t74292_ok : checkTreeNode 12 85 10 [3,1,0,7,6,0,5,9,8,0,2] [] [] t74292 = true := by
  decide +kernel
def t74291 : CertTree := (.branch false t113024 [(2,t113025),(7,t113026),(9,t113027)])
theorem t74291_ok : checkTreeNode 12 85 10 [3,1,0,7,6,9,5,0,8,0,2] [] [] t74291 = true := by
  dsimp only [t74291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113024_ok,t113025_ok,t113026_ok,t113027_ok]
  decide +kernel
def t74290 : CertTree := (.conflictDup 0 3 3 5)
theorem t74290_ok : checkTreeNode 12 85 10 [3,1,9,7,6,0,5,0,8,0,2] [] [] t74290 = true := by
  decide +kernel
def t74289 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t74289_ok : checkTreeNode 12 85 10 [3,1,0,7,6,0,5,0,8,0,2] [9] [] t74289 = true := by
  decide +kernel
def t74288 : CertTree := (.conflictDup 0 3 9 11)
theorem t74288_ok : checkTreeNode 12 85 10 [3,1,7,0,6,0,5,0,0,9,2] [] [] t74288 = true := by
  decide +kernel
def t74287 : CertTree := (.branch false t113019 [(3,t113020),(5,t113021),(7,t113022),(9,t113023)])
theorem t74287_ok : checkTreeNode 12 85 10 [3,1,7,0,6,0,5,0,9,0,2] [] [] t74287 = true := by
  dsimp only [t74287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113019_ok,t113020_ok,t113021_ok,t113022_ok,t113023_ok]
  decide +kernel
def t74286 : CertTree := (.branch false t113014 [(3,t113015),(5,t113016),(8,t113017),(9,t113018)])
theorem t74286_ok : checkTreeNode 12 85 10 [3,1,7,0,6,0,5,9,0,0,2] [] [] t74286 = true := by
  dsimp only [t74286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113014_ok,t113015_ok,t113016_ok,t113017_ok,t113018_ok]
  decide +kernel
def t74285 : CertTree := (.dual 5000 [(357,p 0x175d3250710830841468a41852082902),(1786,p 0x174c84202108)] [])
theorem t74285_ok : checkTreeNode 12 85 10 [3,1,7,0,6,9,5,0,0,0,2] [] [] t74285 = true := by
  decide +kernel
def t74284 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t74284_ok : checkTreeNode 12 85 10 [3,1,7,9,6,0,5,0,0,0,2] [] [] t74284 = true := by
  decide +kernel
def t74283 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t74283_ok : checkTreeNode 12 85 10 [3,1,7,0,6,0,5,0,0,0,2] [9] [] t74283 = true := by
  decide +kernel
def t74282 : CertTree := (.branch false t113009 [(2,t113010),(4,t113011),(5,t113012),(7,t113013)])
theorem t74282_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,5,0,8,7,2] [] [] t74282 = true := by
  dsimp only [t74282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113009_ok,t113010_ok,t113011_ok,t113012_ok,t113013_ok]
  decide +kernel
def t74281 : CertTree := (.branch false t113004 [(2,t113005),(4,t113006),(5,t113007),(8,t113008)])
theorem t74281_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,5,8,0,7,2] [] [] t74281 = true := by
  dsimp only [t74281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113004_ok,t113005_ok,t113006_ok,t113007_ok,t113008_ok]
  decide +kernel
def t74280 : CertTree := (.branch false t112999 [(2,t113000),(4,t113001),(7,t113002),(8,t113003)])
theorem t74280_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,5,0,0,7,2] [] [] t74280 = true := by
  dsimp only [t74280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112999_ok,t113000_ok,t113001_ok,t113002_ok,t113003_ok]
  decide +kernel
def t74279 : CertTree := (.branch false t112994 [(2,t112995),(5,t112996),(7,t112997),(8,t112998)])
theorem t74279_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,5,0,0,7,2] [] [] t74279 = true := by
  dsimp only [t74279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112994_ok,t112995_ok,t112996_ok,t112997_ok,t112998_ok]
  decide +kernel
def t74278 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t74278_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,5,9,7,8,2] [] [] t74278 = true := by
  decide +kernel
def t74277 : CertTree := (.advance 9 11 t112993)
theorem t74277_ok : checkTreeNode 12 85 10 [3,1,0,6,0,9,5,0,7,8,2] [] [] t74277 = true := by
  dsimp only [t74277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112993_ok]
  decide +kernel
def t74276 : CertTree := (.conflictDup 3 5 8 10)
theorem t74276_ok : checkTreeNode 12 85 10 [3,1,0,6,9,0,5,0,7,8,2] [] [] t74276 = true := by
  decide +kernel
def t74275 : CertTree := (.conflictDup 1 3 9 11)
theorem t74275_ok : checkTreeNode 12 85 10 [3,1,9,6,0,0,5,0,7,8,2] [] [] t74275 = true := by
  decide +kernel
def t74274 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t74274_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,5,0,7,8,2] [9] [] t74274 = true := by
  decide +kernel
def t74273 : CertTree := (.branch false t112989 [(2,t112990),(4,t112991),(7,t112992)])
theorem t74273_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,5,0,7,9,2] [] [] t74273 = true := by
  dsimp only [t74273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112989_ok,t112990_ok,t112991_ok,t112992_ok]
  decide +kernel
def t74272 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74272_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,5,9,7,0,2] [] [] t74272 = true := by
  decide +kernel
def t74271 : CertTree := (.branch false t112985 [(2,t112986),(7,t112987),(9,t112988)])
theorem t74271_ok : checkTreeNode 12 85 10 [3,1,0,6,9,8,5,0,7,0,2] [] [] t74271 = true := by
  dsimp only [t74271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112985_ok,t112986_ok,t112987_ok,t112988_ok]
  decide +kernel
def t74270 : CertTree := (.conflictDup 0 3 5 7)
theorem t74270_ok : checkTreeNode 12 85 10 [3,1,9,6,0,8,5,0,7,0,2] [] [] t74270 = true := by
  decide +kernel
def t74269 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74269_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,5,0,7,0,2] [9] [] t74269 = true := by
  decide +kernel
def t74268 : CertTree := (.branch false t112981 [(2,t112982),(5,t112983),(7,t112984)])
theorem t74268_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,5,0,7,9,2] [] [] t74268 = true := by
  dsimp only [t74268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112981_ok,t112982_ok,t112983_ok,t112984_ok]
  decide +kernel
def t74267 : CertTree := (.conflictDup 3 5 6 8)
theorem t74267_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,5,9,7,0,2] [] [] t74267 = true := by
  decide +kernel
def t74266 : CertTree := (.conflictDup 3 5 5 7)
theorem t74266_ok : checkTreeNode 12 85 10 [3,1,0,6,8,9,5,0,7,0,2] [] [] t74266 = true := by
  decide +kernel
def t74265 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t74265_ok : checkTreeNode 12 85 10 [3,1,9,6,8,0,5,0,7,0,2] [] [] t74265 = true := by
  decide +kernel
def t74264 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t74264_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,5,0,7,0,2] [9] [] t74264 = true := by
  decide +kernel
def t74263 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t74263_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,5,7,9,8,2] [] [] t74263 = true := by
  decide +kernel
def t74262 : CertTree := (.advance 9 11 t112980)
theorem t74262_ok : checkTreeNode 12 85 10 [3,1,0,6,0,9,5,7,0,8,2] [] [] t74262 = true := by
  dsimp only [t74262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112980_ok]
  decide +kernel
def t74261 : CertTree := (.advance 9 11 t112979)
theorem t74261_ok : checkTreeNode 12 85 10 [3,1,0,6,9,0,5,7,0,8,2] [] [] t74261 = true := by
  dsimp only [t74261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112979_ok]
  decide +kernel
def t74260 : CertTree := (.conflictDup 1 3 9 11)
theorem t74260_ok : checkTreeNode 12 85 10 [3,1,9,6,0,0,5,7,0,8,2] [] [] t74260 = true := by
  decide +kernel
def t74259 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t74259_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,5,7,0,8,2] [9] [] t74259 = true := by
  decide +kernel
def t74258 : CertTree := (.branch false t112975 [(2,t112976),(4,t112977),(8,t112978)])
theorem t74258_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,5,7,0,9,2] [] [] t74258 = true := by
  dsimp only [t74258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112975_ok,t112976_ok,t112977_ok,t112978_ok]
  decide +kernel
def t74257 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74257_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,5,7,9,0,2] [] [] t74257 = true := by
  decide +kernel
def t74256 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74256_ok : checkTreeNode 12 85 10 [3,1,0,6,9,8,5,7,0,0,2] [] [] t74256 = true := by
  decide +kernel
def t74255 : CertTree := (.conflictDup 0 3 5 7)
theorem t74255_ok : checkTreeNode 12 85 10 [3,1,9,6,0,8,5,7,0,0,2] [] [] t74255 = true := by
  decide +kernel
def t74254 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74254_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,5,7,0,0,2] [9] [] t74254 = true := by
  decide +kernel
def t39994 : CertTree := (.branch false t74294 [(2,t74295),(5,t74296),(7,t74297),(8,t74298)])
theorem t39994_ok : checkTreeNode 12 85 9 [3,1,0,7,6,0,5,0,0,8,2] [] [] t39994 = true := by
  dsimp only [t39994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74294_ok,t74295_ok,t74296_ok,t74297_ok,t74298_ok]
  decide +kernel
def t39993 : CertTree := (.branch false t74289 [(2,t74290),(5,t74291),(7,t74292),(9,t74293)])
theorem t39993_ok : checkTreeNode 12 85 9 [3,1,0,7,6,0,5,0,8,0,2] [] [] t39993 = true := by
  dsimp only [t39993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74289_ok,t74290_ok,t74291_ok,t74292_ok,t74293_ok]
  decide +kernel
def t39992 : CertTree := (.conflictDup 3 5 6 8)
theorem t39992_ok : checkTreeNode 12 85 9 [3,1,0,7,6,0,5,8,0,0,2] [] [] t39992 = true := by
  decide +kernel
def t39991 : CertTree := (.conflictDup 3 5 5 7)
theorem t39991_ok : checkTreeNode 12 85 9 [3,1,0,7,6,8,5,0,0,0,2] [] [] t39991 = true := by
  decide +kernel
def t39990 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t39990_ok : checkTreeNode 12 85 9 [3,1,8,7,6,0,5,0,0,0,2] [] [] t39990 = true := by
  decide +kernel
def t39989 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t39989_ok : checkTreeNode 12 85 9 [3,1,0,7,6,0,5,0,0,0,2] [8] [] t39989 = true := by
  decide +kernel
def t39988 : CertTree := (.branch false t74283 [(3,t74284),(5,t74285),(7,t74286),(8,t74287),(9,t74288)])
theorem t39988_ok : checkTreeNode 12 85 9 [3,1,7,0,6,0,5,0,0,0,2] [] [] t39988 = true := by
  dsimp only [t39988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74283_ok,t74284_ok,t74285_ok,t74286_ok,t74287_ok,t74288_ok]
  decide +kernel
def t39987 : CertTree := (.advance 9 11 t74282)
theorem t39987_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,5,0,8,7,2] [] [] t39987 = true := by
  dsimp only [t39987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74282_ok]
  decide +kernel
def t39986 : CertTree := (.advance 9 11 t74281)
theorem t39986_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,5,8,0,7,2] [] [] t39986 = true := by
  dsimp only [t39986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74281_ok]
  decide +kernel
def t39985 : CertTree := (.advance 9 11 t74280)
theorem t39985_ok : checkTreeNode 12 85 9 [3,1,0,6,0,8,5,0,0,7,2] [] [] t39985 = true := by
  dsimp only [t39985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74280_ok]
  decide +kernel
def t39984 : CertTree := (.advance 9 11 t74279)
theorem t39984_ok : checkTreeNode 12 85 9 [3,1,0,6,8,0,5,0,0,7,2] [] [] t39984 = true := by
  dsimp only [t39984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74279_ok]
  decide +kernel
def t39983 : CertTree := (.conflictDup 1 3 9 11)
theorem t39983_ok : checkTreeNode 12 85 9 [3,1,8,6,0,0,5,0,0,7,2] [] [] t39983 = true := by
  decide +kernel
def t39982 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t39982_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,5,0,0,7,2] [8] [] t39982 = true := by
  decide +kernel
def t39981 : CertTree := (.branch false t74274 [(2,t74275),(4,t74276),(5,t74277),(7,t74278)])
theorem t39981_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,5,0,7,8,2] [] [] t39981 = true := by
  dsimp only [t39981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74274_ok,t74275_ok,t74276_ok,t74277_ok,t74278_ok]
  decide +kernel
def t39980 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t39980_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,5,8,7,0,2] [] [] t39980 = true := by
  decide +kernel
def t39979 : CertTree := (.branch false t74269 [(2,t74270),(4,t74271),(7,t74272),(9,t74273)])
theorem t39979_ok : checkTreeNode 12 85 9 [3,1,0,6,0,8,5,0,7,0,2] [] [] t39979 = true := by
  dsimp only [t39979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74269_ok,t74270_ok,t74271_ok,t74272_ok,t74273_ok]
  decide +kernel
def t39978 : CertTree := (.branch false t74264 [(2,t74265),(5,t74266),(7,t74267),(9,t74268)])
theorem t39978_ok : checkTreeNode 12 85 9 [3,1,0,6,8,0,5,0,7,0,2] [] [] t39978 = true := by
  dsimp only [t39978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74264_ok,t74265_ok,t74266_ok,t74267_ok,t74268_ok]
  decide +kernel
def t39977 : CertTree := (.dual 10002 [(55,p 0x172d492e5a0e4d11ca40c51862883142),(164,p 0x172d492e5a0e4d11ca40c51852882942),(54,p 0x172d492e4a0e45118a40c51852882942),(765,p 0x5cb524b9283913c62902946),(55,p 0x5cb524a9083913c62902946),(492,p 0x2e5a9244841c79a2948),(328,p 0x5a9421081e294a),(218,p 0x5a9421081a294a)] [])
theorem t39977_ok : checkTreeNode 12 85 9 [3,1,8,6,0,0,5,0,7,0,2] [] [] t39977 = true := by
  decide +kernel
def t39976 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t39976_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,5,0,7,0,2] [8] [] t39976 = true := by
  decide +kernel
def t39975 : CertTree := (.branch false t74259 [(2,t74260),(4,t74261),(5,t74262),(8,t74263)])
theorem t39975_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,5,7,0,8,2] [] [] t39975 = true := by
  dsimp only [t39975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74259_ok,t74260_ok,t74261_ok,t74262_ok,t74263_ok]
  decide +kernel
def t39974 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t39974_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,5,7,8,0,2] [] [] t39974 = true := by
  decide +kernel
def t39973 : CertTree := (.branch false t74254 [(2,t74255),(4,t74256),(8,t74257),(9,t74258)])
theorem t39973_ok : checkTreeNode 12 85 9 [3,1,0,6,0,8,5,7,0,0,2] [] [] t39973 = true := by
  dsimp only [t39973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74254_ok,t74255_ok,t74256_ok,t74257_ok,t74258_ok]
  decide +kernel
def t39972 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t39972_ok : checkTreeNode 12 85 9 [3,1,0,6,8,0,5,7,0,0,2] [] [] t39972 = true := by
  decide +kernel
def t39971 : CertTree := (.conflictDup 0 3 6 8)
theorem t39971_ok : checkTreeNode 12 85 9 [3,1,8,6,0,0,5,7,0,0,2] [] [] t39971 = true := by
  decide +kernel
def t39970 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t39970_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,5,7,0,0,2] [8] [] t39970 = true := by
  decide +kernel
def t19744 : CertTree := (.branch false t39989 [(2,t39990),(5,t39991),(7,t39992),(8,t39993),(9,t39994)])
theorem t19744_ok : checkTreeNode 12 85 8 [3,1,0,7,6,0,5,0,0,0,2] [] [] t19744 = true := by
  dsimp only [t19744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39989_ok,t39990_ok,t39991_ok,t39992_ok,t39993_ok,t39994_ok]
  decide +kernel
def t19743 : CertTree := (.advance 1 3 t39988)
theorem t19743_ok : checkTreeNode 12 85 8 [3,1,7,0,6,0,5,0,0,0,2] [] [] t19743 = true := by
  dsimp only [t19743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39988_ok]
  decide +kernel
def t19742 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t19742_ok : checkTreeNode 12 85 8 [3,1,0,0,6,0,5,0,0,0,2] [7] [] t19742 = true := by
  decide +kernel
def t19741 : CertTree := (.branch false t39982 [(2,t39983),(4,t39984),(5,t39985),(7,t39986),(8,t39987)])
theorem t19741_ok : checkTreeNode 12 85 8 [3,1,0,6,0,0,5,0,0,7,2] [] [] t19741 = true := by
  dsimp only [t19741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39982_ok,t39983_ok,t39984_ok,t39985_ok,t39986_ok,t39987_ok]
  decide +kernel
def t19740 : CertTree := (.branch false t39976 [(2,t39977),(4,t39978),(5,t39979),(7,t39980),(9,t39981)])
theorem t19740_ok : checkTreeNode 12 85 8 [3,1,0,6,0,0,5,0,7,0,2] [] [] t19740 = true := by
  dsimp only [t19740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39976_ok,t39977_ok,t39978_ok,t39979_ok,t39980_ok,t39981_ok]
  decide +kernel
def t19739 : CertTree := (.branch false t39970 [(2,t39971),(4,t39972),(5,t39973),(8,t39974),(9,t39975)])
theorem t19739_ok : checkTreeNode 12 85 8 [3,1,0,6,0,0,5,7,0,0,2] [] [] t19739 = true := by
  dsimp only [t19739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39970_ok,t39971_ok,t39972_ok,t39973_ok,t39974_ok,t39975_ok]
  decide +kernel
end Pure12L85
