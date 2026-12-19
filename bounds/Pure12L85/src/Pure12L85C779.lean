import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210423 : CertTree := (.conflictDup 2 5 7 11)
theorem t210423_ok : checkTreeNode 12 85 17 [1,7,11,6,14,9,4,16,10,2,3] [] [] t210423 = true := by
  decide +kernel
def t210422 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210422_ok : checkTreeNode 12 85 17 [1,7,11,6,14,9,4,0,10,2,3] [16] [] t210422 = true := by
  decide +kernel
def t208901 : CertTree := (.conflictDup 3 6 7 11)
theorem t208901_ok : checkTreeNode 12 85 16 [1,7,12,6,10,13,4,15,9,2,3] [] [] t208901 = true := by
  decide +kernel
def t208900 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t208900_ok : checkTreeNode 12 85 16 [1,7,12,6,10,13,4,0,9,2,3] [15] [] t208900 = true := by
  decide +kernel
def t208899 : CertTree := (.branch false t210422 [(7,t210423)])
theorem t208899_ok : checkTreeNode 12 85 16 [1,7,11,6,14,9,4,0,10,2,3] [] [] t208899 = true := by
  dsimp only [t208899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210422_ok,t210423_ok]
  decide +kernel
def t203918 : CertTree := (.conflictDup 4 7 7 10)
theorem t203918_ok : checkTreeNode 12 85 15 [1,8,0,6,14,7,4,13,10,2,3] [] [] t203918 = true := by
  decide +kernel
def t203917 : CertTree := (.conflictDup 1 4 7 11)
theorem t203917_ok : checkTreeNode 12 85 15 [1,8,14,6,0,7,4,13,10,2,3] [] [] t203917 = true := by
  decide +kernel
def t203916 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t203916_ok : checkTreeNode 12 85 15 [1,8,0,6,0,7,4,13,10,2,3] [14] [] t203916 = true := by
  decide +kernel
def t203915 : CertTree := (.conflictDup 3 6 7 10)
theorem t203915_ok : checkTreeNode 12 85 15 [1,8,0,6,13,7,4,14,10,2,3] [] [] t203915 = true := by
  decide +kernel
def t203914 : CertTree := (.conflictDup 2 4 4 6)
theorem t203914_ok : checkTreeNode 12 85 15 [1,8,14,6,13,7,4,0,10,2,3] [] [] t203914 = true := by
  decide +kernel
def t203913 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203913_ok : checkTreeNode 12 85 15 [1,8,0,6,13,7,4,0,10,2,3] [14] [] t203913 = true := by
  decide +kernel
def t203912 : CertTree := (.conflictDup 0 4 6 9)
theorem t203912_ok : checkTreeNode 12 85 15 [1,8,13,6,0,7,4,14,10,2,3] [] [] t203912 = true := by
  decide +kernel
def t203911 : CertTree := (.conflictDup 1 3 4 6)
theorem t203911_ok : checkTreeNode 12 85 15 [1,8,13,6,14,7,4,0,10,2,3] [] [] t203911 = true := by
  decide +kernel
def t203910 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203910_ok : checkTreeNode 12 85 15 [1,8,13,6,0,7,4,0,10,2,3] [14] [] t203910 = true := by
  decide +kernel
def t203909 : CertTree := (.conflictDup 0 4 7 10)
theorem t203909_ok : checkTreeNode 12 85 15 [1,8,11,6,7,0,4,14,10,2,3] [] [] t203909 = true := by
  decide +kernel
def t203908 : CertTree := (.conflictDup 1 4 4 7)
theorem t203908_ok : checkTreeNode 12 85 15 [1,8,11,6,7,14,4,0,10,2,3] [] [] t203908 = true := by
  decide +kernel
def t203907 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203907_ok : checkTreeNode 12 85 15 [1,8,11,6,7,0,4,0,10,2,3] [14] [] t203907 = true := by
  decide +kernel
def t203906 : CertTree := (.branch false t208900 [(7,t208901)])
theorem t203906_ok : checkTreeNode 12 85 15 [1,7,12,6,10,13,4,0,9,2,3] [] [] t203906 = true := by
  dsimp only [t203906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208900_ok,t208901_ok]
  decide +kernel
def t203905 : CertTree := (.conflictDup 3 6 7 10)
theorem t203905_ok : checkTreeNode 12 85 15 [1,7,0,6,11,9,4,14,10,2,3] [] [] t203905 = true := by
  decide +kernel
def t203904 : CertTree := (.conflictDup 2 4 4 6)
theorem t203904_ok : checkTreeNode 12 85 15 [1,7,14,6,11,9,4,0,10,2,3] [] [] t203904 = true := by
  decide +kernel
def t203903 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203903_ok : checkTreeNode 12 85 15 [1,7,0,6,11,9,4,0,10,2,3] [14] [] t203903 = true := by
  decide +kernel
def t203902 : CertTree := (.conflictDup 1 4 7 9)
theorem t203902_ok : checkTreeNode 12 85 15 [1,7,11,6,0,9,4,14,10,2,3] [] [] t203902 = true := by
  decide +kernel
def t203901 : CertTree := (.advance 8 11 t208899)
theorem t203901_ok : checkTreeNode 12 85 15 [1,7,11,6,14,9,4,0,10,2,3] [] [] t203901 = true := by
  dsimp only [t203901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208899_ok]
  decide +kernel
def t203900 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203900_ok : checkTreeNode 12 85 15 [1,7,11,6,0,9,4,0,10,2,3] [14] [] t203900 = true := by
  decide +kernel
def t191842 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t191842_ok : checkTreeNode 12 85 14 [1,9,0,6,0,7,4,8,13,2,3] [] [] t191842 = true := by
  decide +kernel
def t191841 : CertTree := (.conflictDup 3 5 5 8)
theorem t191841_ok : checkTreeNode 12 85 14 [1,9,0,6,13,7,4,8,0,2,3] [] [] t191841 = true := by
  decide +kernel
def t191840 : CertTree := (.conflictDup 2 4 5 8)
theorem t191840_ok : checkTreeNode 12 85 14 [1,9,13,6,0,7,4,8,0,2,3] [] [] t191840 = true := by
  decide +kernel
def t191839 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t191839_ok : checkTreeNode 12 85 14 [1,9,0,6,0,7,4,8,0,2,3] [13] [] t191839 = true := by
  decide +kernel
def t191838 : CertTree := (.conflictDup 4 6 8 10)
theorem t191838_ok : checkTreeNode 12 85 14 [1,9,0,6,8,7,4,12,13,2,3] [] [] t191838 = true := by
  decide +kernel
def t191837 : CertTree := (.conflictDup 0 3 5 8)
theorem t191837_ok : checkTreeNode 12 85 14 [1,9,13,6,8,7,4,12,0,2,3] [] [] t191837 = true := by
  decide +kernel
def t191836 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191836_ok : checkTreeNode 12 85 14 [1,9,0,6,8,7,4,12,0,2,3] [13] [] t191836 = true := by
  decide +kernel
def t191835 : CertTree := (.branch false t203916 [(2,t203917),(4,t203918)])
theorem t191835_ok : checkTreeNode 12 85 14 [1,8,0,6,0,7,4,13,10,2,3] [] [] t191835 = true := by
  dsimp only [t191835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203916_ok,t203917_ok,t203918_ok]
  decide +kernel
def t191834 : CertTree := (.branch false t203913 [(2,t203914),(7,t203915)])
theorem t191834_ok : checkTreeNode 12 85 14 [1,8,0,6,13,7,4,0,10,2,3] [] [] t191834 = true := by
  dsimp only [t191834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203913_ok,t203914_ok,t203915_ok]
  decide +kernel
def t191833 : CertTree := (.branch false t203910 [(4,t203911),(7,t203912)])
theorem t191833_ok : checkTreeNode 12 85 14 [1,8,13,6,0,7,4,0,10,2,3] [] [] t191833 = true := by
  dsimp only [t191833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203910_ok,t203911_ok,t203912_ok]
  decide +kernel
def t191832 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t191832_ok : checkTreeNode 12 85 14 [1,8,0,6,0,7,4,0,10,2,3] [13] [] t191832 = true := by
  decide +kernel
def t191831 : CertTree := (.conflictDup 3 5 8 11)
theorem t191831_ok : checkTreeNode 12 85 14 [1,8,0,6,12,7,4,10,13,2,3] [] [] t191831 = true := by
  decide +kernel
def t191830 : CertTree := (.conflictDup 1 3 5 8)
theorem t191830_ok : checkTreeNode 12 85 14 [1,8,13,6,12,7,4,10,0,2,3] [] [] t191830 = true := by
  decide +kernel
def t191829 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191829_ok : checkTreeNode 12 85 14 [1,8,0,6,12,7,4,10,0,2,3] [13] [] t191829 = true := by
  decide +kernel
def t191828 : CertTree := (.conflictDup 6 8 8 11)
theorem t191828_ok : checkTreeNode 12 85 14 [1,8,10,6,0,7,4,13,12,2,3] [] [] t191828 = true := by
  decide +kernel
def t191827 : CertTree := (.conflictDup 1 4 4 7)
theorem t191827_ok : checkTreeNode 12 85 14 [1,8,10,6,13,7,4,0,12,2,3] [] [] t191827 = true := by
  decide +kernel
def t191826 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t191826_ok : checkTreeNode 12 85 14 [1,8,10,6,0,7,4,0,12,2,3] [13] [] t191826 = true := by
  decide +kernel
def t191825 : CertTree := (.branch false t203907 [(5,t203908),(7,t203909)])
theorem t191825_ok : checkTreeNode 12 85 14 [1,8,11,6,7,0,4,0,10,2,3] [] [] t191825 = true := by
  dsimp only [t191825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203907_ok,t203908_ok,t203909_ok]
  decide +kernel
def t191824 : CertTree := (.conflictDup 2 5 6 10)
theorem t191824_ok : checkTreeNode 12 85 14 [1,7,12,6,10,0,4,13,9,2,3] [] [] t191824 = true := by
  decide +kernel
def t191823 : CertTree := (.advance 8 11 t203906)
theorem t191823_ok : checkTreeNode 12 85 14 [1,7,12,6,10,13,4,0,9,2,3] [] [] t191823 = true := by
  dsimp only [t191823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203906_ok]
  decide +kernel
def t191822 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t191822_ok : checkTreeNode 12 85 14 [1,7,12,6,10,0,4,0,9,2,3] [13] [] t191822 = true := by
  decide +kernel
def t191821 : CertTree := (.branch false t203903 [(2,t203904),(7,t203905)])
theorem t191821_ok : checkTreeNode 12 85 14 [1,7,0,6,11,9,4,0,10,2,3] [] [] t191821 = true := by
  dsimp only [t191821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203903_ok,t203904_ok,t203905_ok]
  decide +kernel
def t191820 : CertTree := (.branch false t203900 [(4,t203901),(7,t203902)])
theorem t191820_ok : checkTreeNode 12 85 14 [1,7,11,6,0,9,4,0,10,2,3] [] [] t191820 = true := by
  dsimp only [t191820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203900_ok,t203901_ok,t203902_ok]
  decide +kernel
def t167596 : CertTree := (.branch false t191839 [(2,t191840),(4,t191841),(8,t191842)])
theorem t167596_ok : checkTreeNode 12 85 13 [1,9,0,6,0,7,4,8,0,2,3] [] [] t167596 = true := by
  dsimp only [t167596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191839_ok,t191840_ok,t191841_ok,t191842_ok]
  decide +kernel
def t167595 : CertTree := (.conflictDup 3 5 8 10)
theorem t167595_ok : checkTreeNode 12 85 13 [1,9,0,6,8,7,4,0,12,2,3] [] [] t167595 = true := by
  decide +kernel
def t167594 : CertTree := (.branch false t191836 [(2,t191837),(8,t191838)])
theorem t167594_ok : checkTreeNode 12 85 13 [1,9,0,6,8,7,4,12,0,2,3] [] [] t167594 = true := by
  dsimp only [t167594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191836_ok,t191837_ok,t191838_ok]
  decide +kernel
def t167593 : CertTree := (.conflictDup 1 3 3 6)
theorem t167593_ok : checkTreeNode 12 85 13 [1,9,12,6,8,7,4,0,0,2,3] [] [] t167593 = true := by
  decide +kernel
def t167592 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167592_ok : checkTreeNode 12 85 13 [1,9,0,6,8,7,4,0,0,2,3] [12] [] t167592 = true := by
  decide +kernel
def t167591 : CertTree := (.conflictDup 1 3 8 11)
theorem t167591_ok : checkTreeNode 12 85 13 [1,9,8,6,0,7,4,0,12,2,3] [] [] t167591 = true := by
  decide +kernel
def t167590 : CertTree := (.conflictDup 1 4 5 8)
theorem t167590_ok : checkTreeNode 12 85 13 [1,9,8,6,0,7,4,12,0,2,3] [] [] t167590 = true := by
  decide +kernel
def t167589 : CertTree := (.conflictDup 1 4 4 7)
theorem t167589_ok : checkTreeNode 12 85 13 [1,9,8,6,12,7,4,0,0,2,3] [] [] t167589 = true := by
  decide +kernel
def t167588 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167588_ok : checkTreeNode 12 85 13 [1,9,8,6,0,7,4,0,0,2,3] [12] [] t167588 = true := by
  decide +kernel
def t167587 : CertTree := (.branch false t191832 [(2,t191833),(4,t191834),(7,t191835)])
theorem t167587_ok : checkTreeNode 12 85 13 [1,8,0,6,0,7,4,0,10,2,3] [] [] t167587 = true := by
  dsimp only [t167587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191832_ok,t191833_ok,t191834_ok,t191835_ok]
  decide +kernel
def t167586 : CertTree := (.conflictDup 6 8 8 10)
theorem t167586_ok : checkTreeNode 12 85 13 [1,8,0,6,0,7,4,10,12,2,3] [] [] t167586 = true := by
  decide +kernel
def t167585 : CertTree := (.branch false t191829 [(2,t191830),(8,t191831)])
theorem t167585_ok : checkTreeNode 12 85 13 [1,8,0,6,12,7,4,10,0,2,3] [] [] t167585 = true := by
  dsimp only [t167585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191829_ok,t191830_ok,t191831_ok]
  decide +kernel
def t167584 : CertTree := (.conflictDup 0 3 5 8)
theorem t167584_ok : checkTreeNode 12 85 13 [1,8,12,6,0,7,4,10,0,2,3] [] [] t167584 = true := by
  decide +kernel
def t167583 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t167583_ok : checkTreeNode 12 85 13 [1,8,0,6,0,7,4,10,0,2,3] [12] [] t167583 = true := by
  decide +kernel
def t167582 : CertTree := (.conflictDup 4 6 8 11)
theorem t167582_ok : checkTreeNode 12 85 13 [1,8,0,6,10,7,4,0,12,2,3] [] [] t167582 = true := by
  decide +kernel
def t167581 : CertTree := (.conflictDup 3 5 6 8)
theorem t167581_ok : checkTreeNode 12 85 13 [1,8,0,6,10,7,4,12,0,2,3] [] [] t167581 = true := by
  decide +kernel
def t167580 : CertTree := (.conflictDup 0 3 4 7)
theorem t167580_ok : checkTreeNode 12 85 13 [1,8,12,6,10,7,4,0,0,2,3] [] [] t167580 = true := by
  decide +kernel
def t167579 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167579_ok : checkTreeNode 12 85 13 [1,8,0,6,10,7,4,0,0,2,3] [12] [] t167579 = true := by
  decide +kernel
def t167578 : CertTree := (.branch false t191826 [(4,t191827),(7,t191828)])
theorem t167578_ok : checkTreeNode 12 85 13 [1,8,10,6,0,7,4,0,12,2,3] [] [] t167578 = true := by
  dsimp only [t167578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191826_ok,t191827_ok,t191828_ok]
  decide +kernel
def t167577 : CertTree := (.conflictDup 2 4 6 8)
theorem t167577_ok : checkTreeNode 12 85 13 [1,8,10,6,0,7,4,12,0,2,3] [] [] t167577 = true := by
  decide +kernel
def t167576 : CertTree := (.conflictDup 0 3 4 6)
theorem t167576_ok : checkTreeNode 12 85 13 [1,8,10,6,12,7,4,0,0,2,3] [] [] t167576 = true := by
  decide +kernel
def t167575 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t167575_ok : checkTreeNode 12 85 13 [1,8,10,6,0,7,4,0,0,2,3] [12] [] t167575 = true := by
  decide +kernel
def t167574 : CertTree := (.advance 3 5 t191825)
theorem t167574_ok : checkTreeNode 12 85 13 [1,8,11,6,7,0,4,0,10,2,3] [] [] t167574 = true := by
  dsimp only [t167574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191825_ok]
  decide +kernel
def t167573 : CertTree := (.conflictDup 6 8 8 10)
theorem t167573_ok : checkTreeNode 12 85 13 [1,8,0,6,7,11,4,10,12,2,3] [] [] t167573 = true := by
  decide +kernel
def t167572 : CertTree := (.conflictDup 2 5 5 8)
theorem t167572_ok : checkTreeNode 12 85 13 [1,8,12,6,7,11,4,10,0,2,3] [] [] t167572 = true := by
  decide +kernel
def t167571 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167571_ok : checkTreeNode 12 85 13 [1,8,0,6,7,11,4,10,0,2,3] [12] [] t167571 = true := by
  decide +kernel
def t167570 : CertTree := (.conflictDup 2 4 8 11)
theorem t167570_ok : checkTreeNode 12 85 13 [1,8,11,6,7,0,4,10,12,2,3] [] [] t167570 = true := by
  decide +kernel
def t167569 : CertTree := (.conflictDup 0 4 5 8)
theorem t167569_ok : checkTreeNode 12 85 13 [1,8,11,6,7,12,4,10,0,2,3] [] [] t167569 = true := by
  decide +kernel
def t167568 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167568_ok : checkTreeNode 12 85 13 [1,8,11,6,7,0,4,10,0,2,3] [12] [] t167568 = true := by
  decide +kernel
def t167567 : CertTree := (.conflictDup 4 6 8 11)
theorem t167567_ok : checkTreeNode 12 85 13 [1,8,0,6,7,10,4,11,12,2,3] [] [] t167567 = true := by
  decide +kernel
def t167566 : CertTree := (.conflictDup 2 5 5 8)
theorem t167566_ok : checkTreeNode 12 85 13 [1,8,12,6,7,10,4,11,0,2,3] [] [] t167566 = true := by
  decide +kernel
def t167565 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167565_ok : checkTreeNode 12 85 13 [1,8,0,6,7,10,4,11,0,2,3] [12] [] t167565 = true := by
  decide +kernel
def t167564 : CertTree := (.conflictDup 0 4 7 10)
theorem t167564_ok : checkTreeNode 12 85 13 [1,8,10,6,7,0,4,11,12,2,3] [] [] t167564 = true := by
  decide +kernel
def t167563 : CertTree := (.conflictDup 2 4 5 7)
theorem t167563_ok : checkTreeNode 12 85 13 [1,8,10,6,7,12,4,11,0,2,3] [] [] t167563 = true := by
  decide +kernel
def t167562 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167562_ok : checkTreeNode 12 85 13 [1,8,10,6,7,0,4,11,0,2,3] [12] [] t167562 = true := by
  decide +kernel
def t167561 : CertTree := (.conflictDup 3 5 8 11)
theorem t167561_ok : checkTreeNode 12 85 13 [1,8,7,6,11,0,4,10,12,2,3] [] [] t167561 = true := by
  decide +kernel
def t167560 : CertTree := (.conflictDup 0 3 5 7)
theorem t167560_ok : checkTreeNode 12 85 13 [1,8,7,6,11,12,4,10,0,2,3] [] [] t167560 = true := by
  decide +kernel
def t167559 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167559_ok : checkTreeNode 12 85 13 [1,8,7,6,11,0,4,10,0,2,3] [12] [] t167559 = true := by
  decide +kernel
def t167558 : CertTree := (.conflictDup 3 5 6 8)
theorem t167558_ok : checkTreeNode 12 85 13 [1,7,0,6,10,0,4,12,9,2,3] [] [] t167558 = true := by
  decide +kernel
def t167557 : CertTree := (.conflictDup 3 5 5 7)
theorem t167557_ok : checkTreeNode 12 85 13 [1,7,0,6,10,12,4,0,9,2,3] [] [] t167557 = true := by
  decide +kernel
def t167556 : CertTree := (.branch false t191822 [(5,t191823),(7,t191824)])
theorem t167556_ok : checkTreeNode 12 85 13 [1,7,12,6,10,0,4,0,9,2,3] [] [] t167556 = true := by
  dsimp only [t167556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191822_ok,t191823_ok,t191824_ok]
  decide +kernel
def t167555 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t167555_ok : checkTreeNode 12 85 13 [1,7,0,6,10,0,4,0,9,2,3] [12] [] t167555 = true := by
  decide +kernel
def t167554 : CertTree := (.conflictDup 3 5 8 11)
theorem t167554_ok : checkTreeNode 12 85 13 [1,7,0,6,11,10,4,9,12,2,3] [] [] t167554 = true := by
  decide +kernel
def t167553 : CertTree := (.conflictDup 1 4 4 7)
theorem t167553_ok : checkTreeNode 12 85 13 [1,7,12,6,11,10,4,9,0,2,3] [] [] t167553 = true := by
  decide +kernel
def t167552 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167552_ok : checkTreeNode 12 85 13 [1,7,0,6,11,10,4,9,0,2,3] [12] [] t167552 = true := by
  decide +kernel
def t167551 : CertTree := (.conflictDup 2 4 8 11)
theorem t167551_ok : checkTreeNode 12 85 13 [1,7,11,6,0,10,4,9,12,2,3] [] [] t167551 = true := by
  decide +kernel
def t167550 : CertTree := (.conflictDup 1 3 3 5)
theorem t167550_ok : checkTreeNode 12 85 13 [1,7,11,6,12,10,4,9,0,2,3] [] [] t167550 = true := by
  decide +kernel
def t167549 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t167549_ok : checkTreeNode 12 85 13 [1,7,11,6,0,10,4,9,0,2,3] [12] [] t167549 = true := by
  decide +kernel
def t167548 : CertTree := (.conflictDup 4 6 7 9)
theorem t167548_ok : checkTreeNode 12 85 13 [1,7,0,6,10,11,4,9,12,2,3] [] [] t167548 = true := by
  decide +kernel
def t167547 : CertTree := (.conflictDup 1 4 4 7)
theorem t167547_ok : checkTreeNode 12 85 13 [1,7,12,6,10,11,4,9,0,2,3] [] [] t167547 = true := by
  decide +kernel
def t167546 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167546_ok : checkTreeNode 12 85 13 [1,7,0,6,10,11,4,9,0,2,3] [12] [] t167546 = true := by
  decide +kernel
def t167545 : CertTree := (.conflictDup 2 4 8 11)
theorem t167545_ok : checkTreeNode 12 85 13 [1,7,11,6,10,0,4,9,12,2,3] [] [] t167545 = true := by
  decide +kernel
def t167544 : CertTree := (.conflictDup 0 4 5 8)
theorem t167544_ok : checkTreeNode 12 85 13 [1,7,11,6,10,12,4,9,0,2,3] [] [] t167544 = true := by
  decide +kernel
def t167543 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167543_ok : checkTreeNode 12 85 13 [1,7,11,6,10,0,4,9,0,2,3] [12] [] t167543 = true := by
  decide +kernel
def t167542 : CertTree := (.advance 5 7 t191821)
theorem t167542_ok : checkTreeNode 12 85 13 [1,7,0,6,11,9,4,0,10,2,3] [] [] t167542 = true := by
  dsimp only [t167542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191821_ok]
  decide +kernel
def t167541 : CertTree := (.advance 5 7 t191820)
theorem t167541_ok : checkTreeNode 12 85 13 [1,7,11,6,0,9,4,0,10,2,3] [] [] t167541 = true := by
  dsimp only [t167541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191820_ok]
  decide +kernel
def t167540 : CertTree := (.conflictDup 3 5 8 11)
theorem t167540_ok : checkTreeNode 12 85 13 [1,7,0,6,11,9,4,10,12,2,3] [] [] t167540 = true := by
  decide +kernel
def t167539 : CertTree := (.conflictDup 0 3 4 6)
theorem t167539_ok : checkTreeNode 12 85 13 [1,7,12,6,11,9,4,10,0,2,3] [] [] t167539 = true := by
  decide +kernel
def t167538 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167538_ok : checkTreeNode 12 85 13 [1,7,0,6,11,9,4,10,0,2,3] [12] [] t167538 = true := by
  decide +kernel
def t167537 : CertTree := (.conflictDup 2 4 8 11)
theorem t167537_ok : checkTreeNode 12 85 13 [1,7,11,6,0,9,4,10,12,2,3] [] [] t167537 = true := by
  decide +kernel
def t167536 : CertTree := (.conflictDup 0 4 4 7)
theorem t167536_ok : checkTreeNode 12 85 13 [1,7,11,6,12,9,4,10,0,2,3] [] [] t167536 = true := by
  decide +kernel
def t167535 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t167535_ok : checkTreeNode 12 85 13 [1,7,11,6,0,9,4,10,0,2,3] [12] [] t167535 = true := by
  decide +kernel
def t167534 : CertTree := (.conflictDup 3 6 7 10)
theorem t167534_ok : checkTreeNode 12 85 13 [1,7,0,6,10,9,4,11,12,2,3] [] [] t167534 = true := by
  decide +kernel
def t167533 : CertTree := (.conflictDup 1 3 4 6)
theorem t167533_ok : checkTreeNode 12 85 13 [1,7,12,6,10,9,4,11,0,2,3] [] [] t167533 = true := by
  decide +kernel
def t167532 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167532_ok : checkTreeNode 12 85 13 [1,7,0,6,10,9,4,11,0,2,3] [12] [] t167532 = true := by
  decide +kernel
def t167531 : CertTree := (.conflictDup 5 7 8 11)
theorem t167531_ok : checkTreeNode 12 85 13 [1,7,0,6,9,12,4,10,11,2,3] [] [] t167531 = true := by
  decide +kernel
def t167530 : CertTree := (.conflictDup 0 4 7 11)
theorem t167530_ok : checkTreeNode 12 85 13 [1,7,12,6,9,0,4,10,11,2,3] [] [] t167530 = true := by
  decide +kernel
def t167529 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t167529_ok : checkTreeNode 12 85 13 [1,7,0,6,9,0,4,10,11,2,3] [12] [] t167529 = true := by
  decide +kernel
def t167528 : CertTree := (.conflictDup 2 4 8 11)
theorem t167528_ok : checkTreeNode 12 85 13 [1,7,11,6,9,0,4,10,12,2,3] [] [] t167528 = true := by
  decide +kernel
def t167527 : CertTree := (.conflictDup 2 5 5 8)
theorem t167527_ok : checkTreeNode 12 85 13 [1,7,11,6,9,12,4,10,0,2,3] [] [] t167527 = true := by
  decide +kernel
def t167526 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167526_ok : checkTreeNode 12 85 13 [1,7,11,6,9,0,4,10,0,2,3] [12] [] t167526 = true := by
  decide +kernel
def t167525 : CertTree := (.conflictDup 6 8 8 11)
theorem t167525_ok : checkTreeNode 12 85 13 [1,7,0,6,9,10,4,12,11,2,3] [] [] t167525 = true := by
  decide +kernel
def t167524 : CertTree := (.conflictDup 1 3 4 6)
theorem t167524_ok : checkTreeNode 12 85 13 [1,7,12,6,9,10,4,0,11,2,3] [] [] t167524 = true := by
  decide +kernel
def t167523 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t167523_ok : checkTreeNode 12 85 13 [1,7,0,6,9,10,4,0,11,2,3] [12] [] t167523 = true := by
  decide +kernel
def t131977 : CertTree := (.advance 6 8 t167596)
theorem t131977_ok : checkTreeNode 12 85 12 [1,9,0,6,0,7,4,8,0,2,3] [] [] t131977 = true := by
  dsimp only [t131977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167596_ok]
  decide +kernel
def t131976 : CertTree := (.branch false t167592 [(2,t167593),(7,t167594),(8,t167595)])
theorem t131976_ok : checkTreeNode 12 85 12 [1,9,0,6,8,7,4,0,0,2,3] [] [] t131976 = true := by
  dsimp only [t131976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167592_ok,t167593_ok,t167594_ok,t167595_ok]
  decide +kernel
def t131975 : CertTree := (.branch false t167588 [(4,t167589),(7,t167590),(8,t167591)])
theorem t131975_ok : checkTreeNode 12 85 12 [1,9,8,6,0,7,4,0,0,2,3] [] [] t131975 = true := by
  dsimp only [t131975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167588_ok,t167589_ok,t167590_ok,t167591_ok]
  decide +kernel
def t131974 : CertTree := (.advance 8 10 t167587)
theorem t131974_ok : checkTreeNode 12 85 12 [1,8,0,6,0,7,4,0,10,2,3] [] [] t131974 = true := by
  dsimp only [t131974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167587_ok]
  decide +kernel
def t131973 : CertTree := (.branch false t167583 [(2,t167584),(4,t167585),(8,t167586)])
theorem t131973_ok : checkTreeNode 12 85 12 [1,8,0,6,0,7,4,10,0,2,3] [] [] t131973 = true := by
  dsimp only [t131973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167583_ok,t167584_ok,t167585_ok,t167586_ok]
  decide +kernel
def t131972 : CertTree := (.branch false t167579 [(2,t167580),(7,t167581),(8,t167582)])
theorem t131972_ok : checkTreeNode 12 85 12 [1,8,0,6,10,7,4,0,0,2,3] [] [] t131972 = true := by
  dsimp only [t131972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167579_ok,t167580_ok,t167581_ok,t167582_ok]
  decide +kernel
def t131971 : CertTree := (.branch false t167575 [(4,t167576),(7,t167577),(8,t167578)])
theorem t131971_ok : checkTreeNode 12 85 12 [1,8,10,6,0,7,4,0,0,2,3] [] [] t131971 = true := by
  dsimp only [t131971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167575_ok,t167576_ok,t167577_ok,t167578_ok]
  decide +kernel
def t131970 : CertTree := (.conflictDup 3 5 8 10)
theorem t131970_ok : checkTreeNode 12 85 12 [1,9,0,6,7,8,4,0,11,2,3] [] [] t131970 = true := by
  decide +kernel
def t131969 : CertTree := (.conflictDup 4 6 6 8)
theorem t131969_ok : checkTreeNode 12 85 12 [1,9,0,6,7,8,4,11,0,2,3] [] [] t131969 = true := by
  decide +kernel
def t131968 : CertTree := (.conflictDup 0 3 3 6)
theorem t131968_ok : checkTreeNode 12 85 12 [1,9,11,6,7,8,4,0,0,2,3] [] [] t131968 = true := by
  decide +kernel
def t131967 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131967_ok : checkTreeNode 12 85 12 [1,9,0,6,7,8,4,0,0,2,3] [11] [] t131967 = true := by
  decide +kernel
def t131966 : CertTree := (.conflictDup 3 5 8 10)
theorem t131966_ok : checkTreeNode 12 85 12 [1,9,8,6,7,0,4,0,11,2,3] [] [] t131966 = true := by
  decide +kernel
def t131965 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t131965_ok : checkTreeNode 12 85 12 [1,9,8,6,7,0,4,11,0,2,3] [] [] t131965 = true := by
  decide +kernel
def t131964 : CertTree := (.conflictDup 0 3 4 6)
theorem t131964_ok : checkTreeNode 12 85 12 [1,9,8,6,7,11,4,0,0,2,3] [] [] t131964 = true := by
  decide +kernel
def t131963 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t131963_ok : checkTreeNode 12 85 12 [1,9,8,6,7,0,4,0,0,2,3] [11] [] t131963 = true := by
  decide +kernel
def t131962 : CertTree := (.conflictDup 6 8 8 11)
theorem t131962_ok : checkTreeNode 12 85 12 [1,8,0,6,7,0,4,11,10,2,3] [] [] t131962 = true := by
  decide +kernel
def t131961 : CertTree := (.conflictDup 5 7 8 11)
theorem t131961_ok : checkTreeNode 12 85 12 [1,8,0,6,7,11,4,0,10,2,3] [] [] t131961 = true := by
  decide +kernel
def t131960 : CertTree := (.advance 8 10 t167574)
theorem t131960_ok : checkTreeNode 12 85 12 [1,8,11,6,7,0,4,0,10,2,3] [] [] t131960 = true := by
  dsimp only [t131960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167574_ok]
  decide +kernel
def t131959 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t131959_ok : checkTreeNode 12 85 12 [1,8,0,6,7,0,4,0,10,2,3] [11] [] t131959 = true := by
  decide +kernel
def t131958 : CertTree := (.conflictDup 3 5 8 10)
theorem t131958_ok : checkTreeNode 12 85 12 [1,8,0,6,7,0,4,10,11,2,3] [] [] t131958 = true := by
  decide +kernel
def t131957 : CertTree := (.branch false t167571 [(2,t167572),(8,t167573)])
theorem t131957_ok : checkTreeNode 12 85 12 [1,8,0,6,7,11,4,10,0,2,3] [] [] t131957 = true := by
  dsimp only [t131957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167571_ok,t167572_ok,t167573_ok]
  decide +kernel
def t131956 : CertTree := (.branch false t167568 [(5,t167569),(8,t167570)])
theorem t131956_ok : checkTreeNode 12 85 12 [1,8,11,6,7,0,4,10,0,2,3] [] [] t131956 = true := by
  dsimp only [t131956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167568_ok,t167569_ok,t167570_ok]
  decide +kernel
def t131955 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t131955_ok : checkTreeNode 12 85 12 [1,8,0,6,7,0,4,10,0,2,3] [11] [] t131955 = true := by
  decide +kernel
def t131954 : CertTree := (.conflictDup 3 5 8 10)
theorem t131954_ok : checkTreeNode 12 85 12 [1,8,0,6,7,10,4,0,11,2,3] [] [] t131954 = true := by
  decide +kernel
def t131953 : CertTree := (.branch false t167565 [(2,t167566),(8,t167567)])
theorem t131953_ok : checkTreeNode 12 85 12 [1,8,0,6,7,10,4,11,0,2,3] [] [] t131953 = true := by
  dsimp only [t131953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167565_ok,t167566_ok,t167567_ok]
  decide +kernel
def t131952 : CertTree := (.conflictDup 2 4 4 6)
theorem t131952_ok : checkTreeNode 12 85 12 [1,8,11,6,7,10,4,0,0,2,3] [] [] t131952 = true := by
  decide +kernel
def t131951 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131951_ok : checkTreeNode 12 85 12 [1,8,0,6,7,10,4,0,0,2,3] [11] [] t131951 = true := by
  decide +kernel
def t131950 : CertTree := (.conflictDup 2 4 8 11)
theorem t131950_ok : checkTreeNode 12 85 12 [1,8,10,6,7,0,4,0,11,2,3] [] [] t131950 = true := by
  decide +kernel
def t131949 : CertTree := (.branch false t167562 [(5,t167563),(8,t167564)])
theorem t131949_ok : checkTreeNode 12 85 12 [1,8,10,6,7,0,4,11,0,2,3] [] [] t131949 = true := by
  dsimp only [t131949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167562_ok,t167563_ok,t167564_ok]
  decide +kernel
def t131948 : CertTree := (.conflictDup 1 3 4 6)
theorem t131948_ok : checkTreeNode 12 85 12 [1,8,10,6,7,11,4,0,0,2,3] [] [] t131948 = true := by
  decide +kernel
def t131947 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t131947_ok : checkTreeNode 12 85 12 [1,8,10,6,7,0,4,0,0,2,3] [11] [] t131947 = true := by
  decide +kernel
def t131946 : CertTree := (.conflictDup 1 3 8 11)
theorem t131946_ok : checkTreeNode 12 85 12 [1,9,7,6,0,0,4,8,11,2,3] [] [] t131946 = true := by
  decide +kernel
def t131945 : CertTree := (.conflictDup 0 4 5 8)
theorem t131945_ok : checkTreeNode 12 85 12 [1,9,7,6,0,11,4,8,0,2,3] [] [] t131945 = true := by
  decide +kernel
def t131944 : CertTree := (.conflictDup 0 3 3 5)
theorem t131944_ok : checkTreeNode 12 85 12 [1,9,7,6,11,0,4,8,0,2,3] [] [] t131944 = true := by
  decide +kernel
def t131943 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t131943_ok : checkTreeNode 12 85 12 [1,9,7,6,0,0,4,8,0,2,3] [11] [] t131943 = true := by
  decide +kernel
def t131942 : CertTree := (.conflictDup 1 3 8 11)
theorem t131942_ok : checkTreeNode 12 85 12 [1,9,7,6,0,8,4,0,11,2,3] [] [] t131942 = true := by
  decide +kernel
def t131941 : CertTree := (.conflictDup 0 4 5 8)
theorem t131941_ok : checkTreeNode 12 85 12 [1,9,7,6,0,8,4,11,0,2,3] [] [] t131941 = true := by
  decide +kernel
def t131940 : CertTree := (.conflictDup 0 4 4 7)
theorem t131940_ok : checkTreeNode 12 85 12 [1,9,7,6,11,8,4,0,0,2,3] [] [] t131940 = true := by
  decide +kernel
def t131939 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131939_ok : checkTreeNode 12 85 12 [1,9,7,6,0,8,4,0,0,2,3] [11] [] t131939 = true := by
  decide +kernel
def t131938 : CertTree := (.conflictDup 0 3 8 11)
theorem t131938_ok : checkTreeNode 12 85 12 [1,8,7,6,0,0,4,10,11,2,3] [] [] t131938 = true := by
  decide +kernel
def t131937 : CertTree := (.conflictDup 1 3 5 7)
theorem t131937_ok : checkTreeNode 12 85 12 [1,8,7,6,0,11,4,10,0,2,3] [] [] t131937 = true := by
  decide +kernel
def t131936 : CertTree := (.branch false t167559 [(5,t167560),(8,t167561)])
theorem t131936_ok : checkTreeNode 12 85 12 [1,8,7,6,11,0,4,10,0,2,3] [] [] t131936 = true := by
  dsimp only [t131936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167559_ok,t167560_ok,t167561_ok]
  decide +kernel
def t131935 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t131935_ok : checkTreeNode 12 85 12 [1,8,7,6,0,0,4,10,0,2,3] [11] [] t131935 = true := by
  decide +kernel
def t131934 : CertTree := (.conflictDup 0 3 8 11)
theorem t131934_ok : checkTreeNode 12 85 12 [1,8,7,6,0,10,4,0,11,2,3] [] [] t131934 = true := by
  decide +kernel
def t131933 : CertTree := (.conflictDup 1 3 6 8)
theorem t131933_ok : checkTreeNode 12 85 12 [1,8,7,6,0,10,4,11,0,2,3] [] [] t131933 = true := by
  decide +kernel
def t131932 : CertTree := (.conflictDup 1 4 4 6)
theorem t131932_ok : checkTreeNode 12 85 12 [1,8,7,6,11,10,4,0,0,2,3] [] [] t131932 = true := by
  decide +kernel
def t131931 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131931_ok : checkTreeNode 12 85 12 [1,8,7,6,0,10,4,0,0,2,3] [11] [] t131931 = true := by
  decide +kernel
def t131930 : CertTree := (.branch false t167555 [(2,t167556),(5,t167557),(7,t167558)])
theorem t131930_ok : checkTreeNode 12 85 12 [1,7,0,6,10,0,4,0,9,2,3] [] [] t131930 = true := by
  dsimp only [t131930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167555_ok,t167556_ok,t167557_ok,t167558_ok]
  decide +kernel
def t131929 : CertTree := (.conflictDup 6 8 8 10)
theorem t131929_ok : checkTreeNode 12 85 12 [1,7,0,6,0,10,4,9,11,2,3] [] [] t131929 = true := by
  decide +kernel
def t131928 : CertTree := (.branch false t167552 [(2,t167553),(8,t167554)])
theorem t131928_ok : checkTreeNode 12 85 12 [1,7,0,6,11,10,4,9,0,2,3] [] [] t131928 = true := by
  dsimp only [t131928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167552_ok,t167553_ok,t167554_ok]
  decide +kernel
def t131927 : CertTree := (.branch false t167549 [(4,t167550),(8,t167551)])
theorem t131927_ok : checkTreeNode 12 85 12 [1,7,11,6,0,10,4,9,0,2,3] [] [] t131927 = true := by
  dsimp only [t131927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167549_ok,t167550_ok,t167551_ok]
  decide +kernel
def t131926 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131926_ok : checkTreeNode 12 85 12 [1,7,0,6,0,10,4,9,0,2,3] [11] [] t131926 = true := by
  decide +kernel
def t131925 : CertTree := (.conflictDup 3 5 8 11)
theorem t131925_ok : checkTreeNode 12 85 12 [1,7,0,6,10,0,4,9,11,2,3] [] [] t131925 = true := by
  decide +kernel
def t131924 : CertTree := (.branch false t167546 [(2,t167547),(8,t167548)])
theorem t131924_ok : checkTreeNode 12 85 12 [1,7,0,6,10,11,4,9,0,2,3] [] [] t131924 = true := by
  dsimp only [t131924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167546_ok,t167547_ok,t167548_ok]
  decide +kernel
def t131923 : CertTree := (.branch false t167543 [(5,t167544),(8,t167545)])
theorem t131923_ok : checkTreeNode 12 85 12 [1,7,11,6,10,0,4,9,0,2,3] [] [] t131923 = true := by
  dsimp only [t131923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167543_ok,t167544_ok,t167545_ok]
  decide +kernel
def t131922 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t131922_ok : checkTreeNode 12 85 12 [1,7,0,6,10,0,4,9,0,2,3] [11] [] t131922 = true := by
  decide +kernel
def t131921 : CertTree := (.conflictDup 2 4 8 11)
theorem t131921_ok : checkTreeNode 12 85 12 [1,7,10,6,0,0,4,9,11,2,3] [] [] t131921 = true := by
  decide +kernel
def t131920 : CertTree := (.conflictDup 0 4 5 8)
theorem t131920_ok : checkTreeNode 12 85 12 [1,7,10,6,0,11,4,9,0,2,3] [] [] t131920 = true := by
  decide +kernel
def t131919 : CertTree := (.conflictDup 1 3 3 5)
theorem t131919_ok : checkTreeNode 12 85 12 [1,7,10,6,11,0,4,9,0,2,3] [] [] t131919 = true := by
  decide +kernel
def t131918 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t131918_ok : checkTreeNode 12 85 12 [1,7,10,6,0,0,4,9,0,2,3] [11] [] t131918 = true := by
  decide +kernel
def t131917 : CertTree := (.conflictDup 6 8 8 11)
theorem t131917_ok : checkTreeNode 12 85 12 [1,7,0,6,0,9,4,11,10,2,3] [] [] t131917 = true := by
  decide +kernel
def t131916 : CertTree := (.advance 8 10 t167542)
theorem t131916_ok : checkTreeNode 12 85 12 [1,7,0,6,11,9,4,0,10,2,3] [] [] t131916 = true := by
  dsimp only [t131916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167542_ok]
  decide +kernel
def t131915 : CertTree := (.advance 8 10 t167541)
theorem t131915_ok : checkTreeNode 12 85 12 [1,7,11,6,0,9,4,0,10,2,3] [] [] t131915 = true := by
  dsimp only [t131915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167541_ok]
  decide +kernel
def t131914 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t131914_ok : checkTreeNode 12 85 12 [1,7,0,6,0,9,4,0,10,2,3] [11] [] t131914 = true := by
  decide +kernel
def t131913 : CertTree := (.conflictDup 5 7 8 10)
theorem t131913_ok : checkTreeNode 12 85 12 [1,7,0,6,0,9,4,10,11,2,3] [] [] t131913 = true := by
  decide +kernel
def t131912 : CertTree := (.branch false t167538 [(2,t167539),(8,t167540)])
theorem t131912_ok : checkTreeNode 12 85 12 [1,7,0,6,11,9,4,10,0,2,3] [] [] t131912 = true := by
  dsimp only [t131912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167538_ok,t167539_ok,t167540_ok]
  decide +kernel
def t131911 : CertTree := (.branch false t167535 [(4,t167536),(8,t167537)])
theorem t131911_ok : checkTreeNode 12 85 12 [1,7,11,6,0,9,4,10,0,2,3] [] [] t131911 = true := by
  dsimp only [t131911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167535_ok,t167536_ok,t167537_ok]
  decide +kernel
def t131910 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t131910_ok : checkTreeNode 12 85 12 [1,7,0,6,0,9,4,10,0,2,3] [11] [] t131910 = true := by
  decide +kernel
def t131909 : CertTree := (.conflictDup 3 5 8 11)
theorem t131909_ok : checkTreeNode 12 85 12 [1,7,0,6,10,9,4,0,11,2,3] [] [] t131909 = true := by
  decide +kernel
def t131908 : CertTree := (.branch false t167532 [(2,t167533),(8,t167534)])
theorem t131908_ok : checkTreeNode 12 85 12 [1,7,0,6,10,9,4,11,0,2,3] [] [] t131908 = true := by
  dsimp only [t131908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167532_ok,t167533_ok,t167534_ok]
  decide +kernel
def t131907 : CertTree := (.conflictDup 0 3 4 6)
theorem t131907_ok : checkTreeNode 12 85 12 [1,7,11,6,10,9,4,0,0,2,3] [] [] t131907 = true := by
  decide +kernel
def t131906 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131906_ok : checkTreeNode 12 85 12 [1,7,0,6,10,9,4,0,0,2,3] [11] [] t131906 = true := by
  decide +kernel
def t131905 : CertTree := (.conflictDup 2 4 8 11)
theorem t131905_ok : checkTreeNode 12 85 12 [1,7,10,6,0,9,4,0,11,2,3] [] [] t131905 = true := by
  decide +kernel
def t131904 : CertTree := (.conflictDup 0 4 5 8)
theorem t131904_ok : checkTreeNode 12 85 12 [1,7,10,6,0,9,4,11,0,2,3] [] [] t131904 = true := by
  decide +kernel
def t131903 : CertTree := (.conflictDup 0 4 4 7)
theorem t131903_ok : checkTreeNode 12 85 12 [1,7,10,6,11,9,4,0,0,2,3] [] [] t131903 = true := by
  decide +kernel
def t131902 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131902_ok : checkTreeNode 12 85 12 [1,7,10,6,0,9,4,0,0,2,3] [11] [] t131902 = true := by
  decide +kernel
def t131901 : CertTree := (.branch false t167529 [(2,t167530),(5,t167531)])
theorem t131901_ok : checkTreeNode 12 85 12 [1,7,0,6,9,0,4,10,11,2,3] [] [] t131901 = true := by
  dsimp only [t131901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167529_ok,t167530_ok,t167531_ok]
  decide +kernel
def t131900 : CertTree := (.conflictDup 3 5 5 7)
theorem t131900_ok : checkTreeNode 12 85 12 [1,7,0,6,9,11,4,10,0,2,3] [] [] t131900 = true := by
  decide +kernel
def t131899 : CertTree := (.branch false t167526 [(5,t167527),(8,t167528)])
theorem t131899_ok : checkTreeNode 12 85 12 [1,7,11,6,9,0,4,10,0,2,3] [] [] t131899 = true := by
  dsimp only [t131899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167526_ok,t167527_ok,t167528_ok]
  decide +kernel
def t131898 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t131898_ok : checkTreeNode 12 85 12 [1,7,0,6,9,0,4,10,0,2,3] [11] [] t131898 = true := by
  decide +kernel
def t131897 : CertTree := (.branch false t167523 [(2,t167524),(7,t167525)])
theorem t131897_ok : checkTreeNode 12 85 12 [1,7,0,6,9,10,4,0,11,2,3] [] [] t131897 = true := by
  dsimp only [t131897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167523_ok,t167524_ok,t167525_ok]
  decide +kernel
def t131896 : CertTree := (.conflictDup 3 5 6 8)
theorem t131896_ok : checkTreeNode 12 85 12 [1,7,0,6,9,10,4,11,0,2,3] [] [] t131896 = true := by
  decide +kernel
def t131895 : CertTree := (.conflictDup 0 3 4 6)
theorem t131895_ok : checkTreeNode 12 85 12 [1,7,11,6,9,10,4,0,0,2,3] [] [] t131895 = true := by
  decide +kernel
def t131894 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t131894_ok : checkTreeNode 12 85 12 [1,7,0,6,9,10,4,0,0,2,3] [11] [] t131894 = true := by
  decide +kernel
def t131893 : CertTree := (.conflictDup 2 4 8 11)
theorem t131893_ok : checkTreeNode 12 85 12 [1,7,10,6,9,0,4,0,11,2,3] [] [] t131893 = true := by
  decide +kernel
def t131892 : CertTree := (.conflictDup 3 5 6 8)
theorem t131892_ok : checkTreeNode 12 85 12 [1,7,10,6,9,0,4,11,0,2,3] [] [] t131892 = true := by
  decide +kernel
def t131891 : CertTree := (.conflictDup 3 5 5 7)
theorem t131891_ok : checkTreeNode 12 85 12 [1,7,10,6,9,11,4,0,0,2,3] [] [] t131891 = true := by
  decide +kernel
def t131890 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t131890_ok : checkTreeNode 12 85 12 [1,7,10,6,9,0,4,0,0,2,3] [11] [] t131890 = true := by
  decide +kernel
def t131889 : CertTree := (.conflictDup 1 3 8 11)
theorem t131889_ok : checkTreeNode 12 85 12 [1,7,9,6,0,0,4,10,11,2,3] [] [] t131889 = true := by
  decide +kernel
def t131888 : CertTree := (.conflictDup 2 4 5 7)
theorem t131888_ok : checkTreeNode 12 85 12 [1,7,9,6,0,11,4,10,0,2,3] [] [] t131888 = true := by
  decide +kernel
def t131887 : CertTree := (.conflictDup 0 3 3 5)
theorem t131887_ok : checkTreeNode 12 85 12 [1,7,9,6,11,0,4,10,0,2,3] [] [] t131887 = true := by
  decide +kernel
def t131886 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t131886_ok : checkTreeNode 12 85 12 [1,7,9,6,0,0,4,10,0,2,3] [11] [] t131886 = true := by
  decide +kernel
def t131885 : CertTree := (.conflictDup 1 3 8 11)
theorem t131885_ok : checkTreeNode 12 85 12 [1,7,9,6,0,10,4,0,11,2,3] [] [] t131885 = true := by
  decide +kernel
def t131884 : CertTree := (.conflictDup 2 4 6 8)
theorem t131884_ok : checkTreeNode 12 85 12 [1,7,9,6,0,10,4,11,0,2,3] [] [] t131884 = true := by
  decide +kernel
def t131883 : CertTree := (.conflictDup 0 3 3 5)
theorem t131883_ok : checkTreeNode 12 85 12 [1,7,9,6,11,10,4,0,0,2,3] [] [] t131883 = true := by
  decide +kernel
def t131882 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t131882_ok : checkTreeNode 12 85 12 [1,7,9,6,0,10,4,0,0,2,3] [11] [] t131882 = true := by
  decide +kernel
def t93738 : CertTree := (.conflictDup 2 4 8 11)
theorem t93738_ok : checkTreeNode 12 85 11 [1,0,9,6,0,7,4,8,10,2,3] [] [] t93738 = true := by
  decide +kernel
def t93737 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t93737_ok : checkTreeNode 12 85 11 [1,0,9,6,10,7,4,8,0,2,3] [] [] t93737 = true := by
  decide +kernel
def t93736 : CertTree := (.conflictDup 1 3 5 8)
theorem t93736_ok : checkTreeNode 12 85 11 [1,10,9,6,0,7,4,8,0,2,3] [] [] t93736 = true := by
  decide +kernel
def t93735 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93735_ok : checkTreeNode 12 85 11 [1,0,9,6,0,7,4,8,0,2,3] [10] [] t93735 = true := by
  decide +kernel
def t93734 : CertTree := (.advance 5 7 t131977)
theorem t93734_ok : checkTreeNode 12 85 11 [1,9,0,6,0,7,4,8,0,2,3] [] [] t93734 = true := by
  dsimp only [t93734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131977_ok]
  decide +kernel
def t93733 : CertTree := (.advance 5 7 t131976)
theorem t93733_ok : checkTreeNode 12 85 11 [1,9,0,6,8,7,4,0,0,2,3] [] [] t93733 = true := by
  dsimp only [t93733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131976_ok]
  decide +kernel
def t93732 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93732_ok : checkTreeNode 12 85 11 [1,0,8,6,0,7,4,9,10,2,3] [] [] t93732 = true := by
  decide +kernel
def t93731 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t93731_ok : checkTreeNode 12 85 11 [1,0,8,6,10,7,4,9,0,2,3] [] [] t93731 = true := by
  decide +kernel
def t93730 : CertTree := (.conflictDup 0 2 5 7)
theorem t93730_ok : checkTreeNode 12 85 11 [1,10,8,6,0,7,4,9,0,2,3] [] [] t93730 = true := by
  decide +kernel
def t93729 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t93729_ok : checkTreeNode 12 85 11 [1,0,8,6,0,7,4,9,0,2,3] [10] [] t93729 = true := by
  decide +kernel
def t93728 : CertTree := (.advance 5 7 t131975)
theorem t93728_ok : checkTreeNode 12 85 11 [1,9,8,6,0,7,4,0,0,2,3] [] [] t93728 = true := by
  dsimp only [t93728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131975_ok]
  decide +kernel
def t93727 : CertTree := (.advance 5 7 t131974)
theorem t93727_ok : checkTreeNode 12 85 11 [1,8,0,6,0,7,4,0,10,2,3] [] [] t93727 = true := by
  dsimp only [t93727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131974_ok]
  decide +kernel
def t93726 : CertTree := (.advance 5 7 t131973)
theorem t93726_ok : checkTreeNode 12 85 11 [1,8,0,6,0,7,4,10,0,2,3] [] [] t93726 = true := by
  dsimp only [t93726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131973_ok]
  decide +kernel
def t93725 : CertTree := (.advance 5 7 t131972)
theorem t93725_ok : checkTreeNode 12 85 11 [1,8,0,6,10,7,4,0,0,2,3] [] [] t93725 = true := by
  dsimp only [t93725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131972_ok]
  decide +kernel
def t93724 : CertTree := (.advance 5 7 t131971)
theorem t93724_ok : checkTreeNode 12 85 11 [1,8,10,6,0,7,4,0,0,2,3] [] [] t93724 = true := by
  dsimp only [t93724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131971_ok]
  decide +kernel
def t93723 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t93723_ok : checkTreeNode 12 85 11 [1,8,0,6,0,7,4,0,0,2,3] [10] [] t93723 = true := by
  decide +kernel
def t93722 : CertTree := (.branch false t131967 [(2,t131968),(7,t131969),(8,t131970)])
theorem t93722_ok : checkTreeNode 12 85 11 [1,9,0,6,7,8,4,0,0,2,3] [] [] t93722 = true := by
  dsimp only [t93722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131967_ok,t131968_ok,t131969_ok,t131970_ok]
  decide +kernel
def t93721 : CertTree := (.branch false t131963 [(5,t131964),(7,t131965),(8,t131966)])
theorem t93721_ok : checkTreeNode 12 85 11 [1,9,8,6,7,0,4,0,0,2,3] [] [] t93721 = true := by
  dsimp only [t93721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131963_ok,t131964_ok,t131965_ok,t131966_ok]
  decide +kernel
def t93720 : CertTree := (.branch false t131959 [(2,t131960),(5,t131961),(7,t131962)])
theorem t93720_ok : checkTreeNode 12 85 11 [1,8,0,6,7,0,4,0,10,2,3] [] [] t93720 = true := by
  dsimp only [t93720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131959_ok,t131960_ok,t131961_ok,t131962_ok]
  decide +kernel
def t93719 : CertTree := (.branch false t131955 [(2,t131956),(5,t131957),(8,t131958)])
theorem t93719_ok : checkTreeNode 12 85 11 [1,8,0,6,7,0,4,10,0,2,3] [] [] t93719 = true := by
  dsimp only [t93719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131955_ok,t131956_ok,t131957_ok,t131958_ok]
  decide +kernel
def t93718 : CertTree := (.branch false t131951 [(2,t131952),(7,t131953),(8,t131954)])
theorem t93718_ok : checkTreeNode 12 85 11 [1,8,0,6,7,10,4,0,0,2,3] [] [] t93718 = true := by
  dsimp only [t93718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131951_ok,t131952_ok,t131953_ok,t131954_ok]
  decide +kernel
def t93717 : CertTree := (.branch false t131947 [(5,t131948),(7,t131949),(8,t131950)])
theorem t93717_ok : checkTreeNode 12 85 11 [1,8,10,6,7,0,4,0,0,2,3] [] [] t93717 = true := by
  dsimp only [t93717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131947_ok,t131948_ok,t131949_ok,t131950_ok]
  decide +kernel
def t93716 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t93716_ok : checkTreeNode 12 85 11 [1,8,0,6,7,0,4,0,0,2,3] [10] [] t93716 = true := by
  decide +kernel
def t93715 : CertTree := (.branch false t131943 [(4,t131944),(5,t131945),(8,t131946)])
theorem t93715_ok : checkTreeNode 12 85 11 [1,9,7,6,0,0,4,8,0,2,3] [] [] t93715 = true := by
  dsimp only [t93715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131943_ok,t131944_ok,t131945_ok,t131946_ok]
  decide +kernel
def t93714 : CertTree := (.conflictDup 6 8 8 11)
theorem t93714_ok : checkTreeNode 12 85 11 [1,0,7,6,0,8,4,10,9,2,3] [] [] t93714 = true := by
  decide +kernel
def t93713 : CertTree := (.dual 9998 [(833,p 0x2e5a0e2106122082),(2500,p 0x21080a1082)] [])
theorem t93713_ok : checkTreeNode 12 85 11 [1,0,7,6,10,8,4,0,9,2,3] [] [] t93713 = true := by
  decide +kernel
def t93712 : CertTree := (.conflictDup 0 2 8 10)
theorem t93712_ok : checkTreeNode 12 85 11 [1,10,7,6,0,8,4,0,9,2,3] [] [] t93712 = true := by
  decide +kernel
def t93711 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t93711_ok : checkTreeNode 12 85 11 [1,0,7,6,0,8,4,0,9,2,3] [10] [] t93711 = true := by
  decide +kernel
def t93710 : CertTree := (.branch false t131939 [(4,t131940),(7,t131941),(8,t131942)])
theorem t93710_ok : checkTreeNode 12 85 11 [1,9,7,6,0,8,4,0,0,2,3] [] [] t93710 = true := by
  dsimp only [t93710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131939_ok,t131940_ok,t131941_ok,t131942_ok]
  decide +kernel
def t93709 : CertTree := (.conflictDup 1 3 8 11)
theorem t93709_ok : checkTreeNode 12 85 11 [1,8,7,6,0,0,4,0,10,2,3] [] [] t93709 = true := by
  decide +kernel
def t93708 : CertTree := (.branch false t131935 [(4,t131936),(5,t131937),(8,t131938)])
theorem t93708_ok : checkTreeNode 12 85 11 [1,8,7,6,0,0,4,10,0,2,3] [] [] t93708 = true := by
  dsimp only [t93708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131935_ok,t131936_ok,t131937_ok,t131938_ok]
  decide +kernel
def t93707 : CertTree := (.branch false t131931 [(4,t131932),(7,t131933),(8,t131934)])
theorem t93707_ok : checkTreeNode 12 85 11 [1,8,7,6,0,10,4,0,0,2,3] [] [] t93707 = true := by
  dsimp only [t93707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131931_ok,t131932_ok,t131933_ok,t131934_ok]
  decide +kernel
def t93706 : CertTree := (.conflictDup 0 3 3 5)
theorem t93706_ok : checkTreeNode 12 85 11 [1,8,7,6,10,0,4,0,0,2,3] [] [] t93706 = true := by
  decide +kernel
def t93705 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t93705_ok : checkTreeNode 12 85 11 [1,8,7,6,0,0,4,0,0,2,3] [10] [] t93705 = true := by
  decide +kernel
def t93704 : CertTree := (.conflictDup 6 8 8 11)
theorem t93704_ok : checkTreeNode 12 85 11 [1,7,0,6,0,0,4,10,9,2,3] [] [] t93704 = true := by
  decide +kernel
def t93703 : CertTree := (.conflictDup 5 7 8 11)
theorem t93703_ok : checkTreeNode 12 85 11 [1,7,0,6,0,10,4,0,9,2,3] [] [] t93703 = true := by
  decide +kernel
def t93702 : CertTree := (.advance 8 10 t131930)
theorem t93702_ok : checkTreeNode 12 85 11 [1,7,0,6,10,0,4,0,9,2,3] [] [] t93702 = true := by
  dsimp only [t93702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131930_ok]
  decide +kernel
def t93701 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t93701_ok : checkTreeNode 12 85 11 [1,7,10,6,0,0,4,0,9,2,3] [] [] t93701 = true := by
  decide +kernel
def t93700 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t93700_ok : checkTreeNode 12 85 11 [1,7,0,6,0,0,4,0,9,2,3] [10] [] t93700 = true := by
  decide +kernel
def t93699 : CertTree := (.dual 10003 [(1429,p 0x89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t93699_ok : checkTreeNode 12 85 11 [1,7,0,6,0,0,4,9,10,2,3] [] [] t93699 = true := by
  decide +kernel
def t93698 : CertTree := (.branch false t131926 [(2,t131927),(4,t131928),(8,t131929)])
theorem t93698_ok : checkTreeNode 12 85 11 [1,7,0,6,0,10,4,9,0,2,3] [] [] t93698 = true := by
  dsimp only [t93698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131926_ok,t131927_ok,t131928_ok,t131929_ok]
  decide +kernel
def t93697 : CertTree := (.branch false t131922 [(2,t131923),(5,t131924),(8,t131925)])
theorem t93697_ok : checkTreeNode 12 85 11 [1,7,0,6,10,0,4,9,0,2,3] [] [] t93697 = true := by
  dsimp only [t93697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131922_ok,t131923_ok,t131924_ok,t131925_ok]
  decide +kernel
def t93696 : CertTree := (.branch false t131918 [(4,t131919),(5,t131920),(8,t131921)])
theorem t93696_ok : checkTreeNode 12 85 11 [1,7,10,6,0,0,4,9,0,2,3] [] [] t93696 = true := by
  dsimp only [t93696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131918_ok,t131919_ok,t131920_ok,t131921_ok]
  decide +kernel
def t93695 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93695_ok : checkTreeNode 12 85 11 [1,7,0,6,0,0,4,9,0,2,3] [10] [] t93695 = true := by
  decide +kernel
def t93694 : CertTree := (.branch false t131914 [(2,t131915),(4,t131916),(7,t131917)])
theorem t93694_ok : checkTreeNode 12 85 11 [1,7,0,6,0,9,4,0,10,2,3] [] [] t93694 = true := by
  dsimp only [t93694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131914_ok,t131915_ok,t131916_ok,t131917_ok]
  decide +kernel
def t93693 : CertTree := (.branch false t131910 [(2,t131911),(4,t131912),(8,t131913)])
theorem t93693_ok : checkTreeNode 12 85 11 [1,7,0,6,0,9,4,10,0,2,3] [] [] t93693 = true := by
  dsimp only [t93693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131910_ok,t131911_ok,t131912_ok,t131913_ok]
  decide +kernel
def t93692 : CertTree := (.branch false t131906 [(2,t131907),(7,t131908),(8,t131909)])
theorem t93692_ok : checkTreeNode 12 85 11 [1,7,0,6,10,9,4,0,0,2,3] [] [] t93692 = true := by
  dsimp only [t93692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131906_ok,t131907_ok,t131908_ok,t131909_ok]
  decide +kernel
def t93691 : CertTree := (.branch false t131902 [(4,t131903),(7,t131904),(8,t131905)])
theorem t93691_ok : checkTreeNode 12 85 11 [1,7,10,6,0,9,4,0,0,2,3] [] [] t93691 = true := by
  dsimp only [t93691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131902_ok,t131903_ok,t131904_ok,t131905_ok]
  decide +kernel
def t93690 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t93690_ok : checkTreeNode 12 85 11 [1,7,0,6,0,9,4,0,0,2,3] [10] [] t93690 = true := by
  decide +kernel
def t93689 : CertTree := (.conflictDup 3 5 8 11)
theorem t93689_ok : checkTreeNode 12 85 11 [1,7,0,6,9,0,4,0,10,2,3] [] [] t93689 = true := by
  decide +kernel
def t93688 : CertTree := (.branch false t131898 [(2,t131899),(5,t131900),(8,t131901)])
theorem t93688_ok : checkTreeNode 12 85 11 [1,7,0,6,9,0,4,10,0,2,3] [] [] t93688 = true := by
  dsimp only [t93688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131898_ok,t131899_ok,t131900_ok,t131901_ok]
  decide +kernel
def t93687 : CertTree := (.branch false t131894 [(2,t131895),(7,t131896),(8,t131897)])
theorem t93687_ok : checkTreeNode 12 85 11 [1,7,0,6,9,10,4,0,0,2,3] [] [] t93687 = true := by
  dsimp only [t93687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131894_ok,t131895_ok,t131896_ok,t131897_ok]
  decide +kernel
def t93686 : CertTree := (.branch false t131890 [(5,t131891),(7,t131892),(8,t131893)])
theorem t93686_ok : checkTreeNode 12 85 11 [1,7,10,6,9,0,4,0,0,2,3] [] [] t93686 = true := by
  dsimp only [t93686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131890_ok,t131891_ok,t131892_ok,t131893_ok]
  decide +kernel
def t93685 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t93685_ok : checkTreeNode 12 85 11 [1,7,0,6,9,0,4,0,0,2,3] [10] [] t93685 = true := by
  decide +kernel
def t93684 : CertTree := (.conflictDup 2 4 8 11)
theorem t93684_ok : checkTreeNode 12 85 11 [1,7,9,6,0,0,4,0,10,2,3] [] [] t93684 = true := by
  decide +kernel
def t93683 : CertTree := (.branch false t131886 [(4,t131887),(5,t131888),(8,t131889)])
theorem t93683_ok : checkTreeNode 12 85 11 [1,7,9,6,0,0,4,10,0,2,3] [] [] t93683 = true := by
  dsimp only [t93683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131886_ok,t131887_ok,t131888_ok,t131889_ok]
  decide +kernel
def t93682 : CertTree := (.branch false t131882 [(4,t131883),(7,t131884),(8,t131885)])
theorem t93682_ok : checkTreeNode 12 85 11 [1,7,9,6,0,10,4,0,0,2,3] [] [] t93682 = true := by
  dsimp only [t93682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131882_ok,t131883_ok,t131884_ok,t131885_ok]
  decide +kernel
def t93681 : CertTree := (.conflictDup 1 3 3 5)
theorem t93681_ok : checkTreeNode 12 85 11 [1,7,9,6,10,0,4,0,0,2,3] [] [] t93681 = true := by
  decide +kernel
def t93680 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t93680_ok : checkTreeNode 12 85 11 [1,7,9,6,0,0,4,0,0,2,3] [10] [] t93680 = true := by
  decide +kernel
def t56983 : CertTree := (.conflictDup 6 8 8 11)
theorem t56983_ok : checkTreeNode 12 85 10 [1,0,0,6,0,7,4,9,8,2,3] [] [] t56983 = true := by
  decide +kernel
def t56982 : CertTree := (.dual 10005 [(556,p 0xb96838b4186922082),(1111,p 0x842048a1082),(2222,p 0x842038a1082)] [])
theorem t56982_ok : checkTreeNode 12 85 10 [1,0,0,6,9,7,4,0,8,2,3] [] [] t56982 = true := by
  decide +kernel
def t56981 : CertTree := (.dual 9998 [(833,p 0x2e5a0e29061e39481ca3122082),(834,p 0x421014a50a1082),(1666,p 0x14a50a1082)] [])
theorem t56981_ok : checkTreeNode 12 85 10 [1,0,9,6,0,7,4,0,8,2,3] [] [] t56981 = true := by
  decide +kernel
def t56980 : CertTree := (.conflictDup 0 2 8 10)
theorem t56980_ok : checkTreeNode 12 85 10 [1,9,0,6,0,7,4,0,8,2,3] [] [] t56980 = true := by
  decide +kernel
def t56979 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t56979_ok : checkTreeNode 12 85 10 [1,0,0,6,0,7,4,0,8,2,3] [9] [] t56979 = true := by
  decide +kernel
def t56978 : CertTree := (.conflictDup 5 7 8 10)
theorem t56978_ok : checkTreeNode 12 85 10 [1,0,0,6,0,7,4,8,9,2,3] [] [] t56978 = true := by
  decide +kernel
def t56977 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56977_ok : checkTreeNode 12 85 10 [1,0,0,6,9,7,4,8,0,2,3] [] [] t56977 = true := by
  decide +kernel
def t56976 : CertTree := (.branch false t93735 [(1,t93736),(4,t93737),(8,t93738)])
theorem t56976_ok : checkTreeNode 12 85 10 [1,0,9,6,0,7,4,8,0,2,3] [] [] t56976 = true := by
  dsimp only [t56976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93735_ok,t93736_ok,t93737_ok,t93738_ok]
  decide +kernel
def t56975 : CertTree := (.advance 0 2 t93734)
theorem t56975_ok : checkTreeNode 12 85 10 [1,9,0,6,0,7,4,8,0,2,3] [] [] t56975 = true := by
  dsimp only [t56975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93734_ok]
  decide +kernel
def t56974 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t56974_ok : checkTreeNode 12 85 10 [1,0,0,6,0,7,4,8,0,2,3] [9] [] t56974 = true := by
  decide +kernel
def t56973 : CertTree := (.conflictDup 3 5 8 11)
theorem t56973_ok : checkTreeNode 12 85 10 [1,0,0,6,8,7,4,0,9,2,3] [] [] t56973 = true := by
  decide +kernel
def t56972 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56972_ok : checkTreeNode 12 85 10 [1,0,0,6,8,7,4,9,0,2,3] [] [] t56972 = true := by
  decide +kernel
def t56971 : CertTree := (.conflictDup 2 4 4 6)
theorem t56971_ok : checkTreeNode 12 85 10 [1,0,9,6,8,7,4,0,0,2,3] [] [] t56971 = true := by
  decide +kernel
def t56970 : CertTree := (.advance 0 2 t93733)
theorem t56970_ok : checkTreeNode 12 85 10 [1,9,0,6,8,7,4,0,0,2,3] [] [] t56970 = true := by
  dsimp only [t56970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93733_ok]
  decide +kernel
def t56969 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t56969_ok : checkTreeNode 12 85 10 [1,0,0,6,8,7,4,0,0,2,3] [9] [] t56969 = true := by
  decide +kernel
def t56968 : CertTree := (.conflictDup 2 4 8 11)
theorem t56968_ok : checkTreeNode 12 85 10 [1,0,8,6,0,7,4,0,9,2,3] [] [] t56968 = true := by
  decide +kernel
def t56967 : CertTree := (.branch false t93729 [(1,t93730),(4,t93731),(8,t93732)])
theorem t56967_ok : checkTreeNode 12 85 10 [1,0,8,6,0,7,4,9,0,2,3] [] [] t56967 = true := by
  dsimp only [t56967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93729_ok,t93730_ok,t93731_ok,t93732_ok]
  decide +kernel
def t56966 : CertTree := (.dual 10000 [(714,p 0x175cb41c4a0c2105162882),(238,p 0xba2420e2106122082),(715,p 0x5d121070e1882)] [])
theorem t56966_ok : checkTreeNode 12 85 10 [1,0,8,6,9,7,4,0,0,2,3] [] [] t56966 = true := by
  decide +kernel
def t56965 : CertTree := (.advance 0 2 t93728)
theorem t56965_ok : checkTreeNode 12 85 10 [1,9,8,6,0,7,4,0,0,2,3] [] [] t56965 = true := by
  dsimp only [t56965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93728_ok]
  decide +kernel
def t56964 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56964_ok : checkTreeNode 12 85 10 [1,0,8,6,0,7,4,0,0,2,3] [9] [] t56964 = true := by
  decide +kernel
def t56963 : CertTree := (.branch false t93723 [(2,t93724),(4,t93725),(7,t93726),(8,t93727)])
theorem t56963_ok : checkTreeNode 12 85 10 [1,8,0,6,0,7,4,0,0,2,3] [] [] t56963 = true := by
  dsimp only [t56963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93723_ok,t93724_ok,t93725_ok,t93726_ok,t93727_ok]
  decide +kernel
def t56962 : CertTree := (.dual 40 [(2,p 0x2e5a0e2d061082884107962882),(9,p 0x842048a1082),(3,p 0x21080a1082)] [])
theorem t56962_ok : checkTreeNode 12 85 10 [1,0,0,6,7,8,4,0,9,2,3] [] [] t56962 = true := by
  decide +kernel
def t56961 : CertTree := (.conflictDup 3 5 6 8)
theorem t56961_ok : checkTreeNode 12 85 10 [1,0,0,6,7,8,4,9,0,2,3] [] [] t56961 = true := by
  decide +kernel
def t56960 : CertTree := (.conflictDup 2 4 4 6)
theorem t56960_ok : checkTreeNode 12 85 10 [1,0,9,6,7,8,4,0,0,2,3] [] [] t56960 = true := by
  decide +kernel
def t56959 : CertTree := (.advance 0 2 t93722)
theorem t56959_ok : checkTreeNode 12 85 10 [1,9,0,6,7,8,4,0,0,2,3] [] [] t56959 = true := by
  dsimp only [t56959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93722_ok]
  decide +kernel
def t56958 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t56958_ok : checkTreeNode 12 85 10 [1,0,0,6,7,8,4,0,0,2,3] [9] [] t56958 = true := by
  decide +kernel
def t56957 : CertTree := (.conflictDup 2 4 8 11)
theorem t56957_ok : checkTreeNode 12 85 10 [1,0,8,6,7,0,4,0,9,2,3] [] [] t56957 = true := by
  decide +kernel
def t56956 : CertTree := (.conflictDup 3 5 6 8)
theorem t56956_ok : checkTreeNode 12 85 10 [1,0,8,6,7,0,4,9,0,2,3] [] [] t56956 = true := by
  decide +kernel
def t56955 : CertTree := (.conflictDup 3 5 5 7)
theorem t56955_ok : checkTreeNode 12 85 10 [1,0,8,6,7,9,4,0,0,2,3] [] [] t56955 = true := by
  decide +kernel
def t56954 : CertTree := (.advance 0 2 t93721)
theorem t56954_ok : checkTreeNode 12 85 10 [1,9,8,6,7,0,4,0,0,2,3] [] [] t56954 = true := by
  dsimp only [t56954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93721_ok]
  decide +kernel
def t56953 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t56953_ok : checkTreeNode 12 85 10 [1,0,8,6,7,0,4,0,0,2,3] [9] [] t56953 = true := by
  decide +kernel
def t56952 : CertTree := (.branch false t93716 [(2,t93717),(5,t93718),(7,t93719),(8,t93720)])
theorem t56952_ok : checkTreeNode 12 85 10 [1,8,0,6,7,0,4,0,0,2,3] [] [] t56952 = true := by
  dsimp only [t56952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93716_ok,t93717_ok,t93718_ok,t93719_ok,t93720_ok]
  decide +kernel
def t56951 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56951_ok : checkTreeNode 12 85 10 [1,0,7,6,0,0,4,8,9,2,3] [] [] t56951 = true := by
  decide +kernel
def t56950 : CertTree := (.conflictDup 2 4 5 7)
theorem t56950_ok : checkTreeNode 12 85 10 [1,0,7,6,0,9,4,8,0,2,3] [] [] t56950 = true := by
  decide +kernel
def t56949 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t56949_ok : checkTreeNode 12 85 10 [1,0,7,6,9,0,4,8,0,2,3] [] [] t56949 = true := by
  decide +kernel
def t56948 : CertTree := (.advance 0 2 t93715)
theorem t56948_ok : checkTreeNode 12 85 10 [1,9,7,6,0,0,4,8,0,2,3] [] [] t56948 = true := by
  dsimp only [t56948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93715_ok]
  decide +kernel
def t56947 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t56947_ok : checkTreeNode 12 85 10 [1,0,7,6,0,0,4,8,0,2,3] [9] [] t56947 = true := by
  decide +kernel
def t56946 : CertTree := (.branch false t93711 [(1,t93712),(4,t93713),(7,t93714)])
theorem t56946_ok : checkTreeNode 12 85 10 [1,0,7,6,0,8,4,0,9,2,3] [] [] t56946 = true := by
  dsimp only [t56946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93711_ok,t93712_ok,t93713_ok,t93714_ok]
  decide +kernel
def t56945 : CertTree := (.conflictDup 2 4 6 8)
theorem t56945_ok : checkTreeNode 12 85 10 [1,0,7,6,0,8,4,9,0,2,3] [] [] t56945 = true := by
  decide +kernel
def t56944 : CertTree := (.dual 10000 [(714,p 0x175cb41c4a0c2105162882),(238,p 0xba2420e2106122082),(715,p 0x5d121070e1882)] [])
theorem t56944_ok : checkTreeNode 12 85 10 [1,0,7,6,9,8,4,0,0,2,3] [] [] t56944 = true := by
  decide +kernel
def t56943 : CertTree := (.advance 0 2 t93710)
theorem t56943_ok : checkTreeNode 12 85 10 [1,9,7,6,0,8,4,0,0,2,3] [] [] t56943 = true := by
  dsimp only [t56943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93710_ok]
  decide +kernel
def t56942 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t56942_ok : checkTreeNode 12 85 10 [1,0,7,6,0,8,4,0,0,2,3] [9] [] t56942 = true := by
  decide +kernel
def t56941 : CertTree := (.conflictDup 3 5 8 11)
theorem t56941_ok : checkTreeNode 12 85 10 [1,0,7,6,8,0,4,0,9,2,3] [] [] t56941 = true := by
  decide +kernel
def t56940 : CertTree := (.conflictDup 2 4 6 8)
theorem t56940_ok : checkTreeNode 12 85 10 [1,0,7,6,8,0,4,9,0,2,3] [] [] t56940 = true := by
  decide +kernel
def t56939 : CertTree := (.conflictDup 2 4 5 7)
theorem t56939_ok : checkTreeNode 12 85 10 [1,0,7,6,8,9,4,0,0,2,3] [] [] t56939 = true := by
  decide +kernel
def t56938 : CertTree := (.dual 9999 [(833,p 0x175cb41c89062873103186),(834,p 0x5d121071e318a)] [])
theorem t56938_ok : checkTreeNode 12 85 10 [1,9,7,6,8,0,4,0,0,2,3] [] [] t56938 = true := by
  decide +kernel
def t56937 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t56937_ok : checkTreeNode 12 85 10 [1,0,7,6,8,0,4,0,0,2,3] [9] [] t56937 = true := by
  decide +kernel
def t56936 : CertTree := (.branch false t93705 [(4,t93706),(5,t93707),(7,t93708),(8,t93709)])
theorem t56936_ok : checkTreeNode 12 85 10 [1,8,7,6,0,0,4,0,0,2,3] [] [] t56936 = true := by
  dsimp only [t56936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93705_ok,t93706_ok,t93707_ok,t93708_ok,t93709_ok]
  decide +kernel
def t56935 : CertTree := (.branch false t93700 [(2,t93701),(4,t93702),(5,t93703),(7,t93704)])
theorem t56935_ok : checkTreeNode 12 85 10 [1,7,0,6,0,0,4,0,9,2,3] [] [] t56935 = true := by
  dsimp only [t56935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93700_ok,t93701_ok,t93702_ok,t93703_ok,t93704_ok]
  decide +kernel
def t56934 : CertTree := (.branch false t93695 [(2,t93696),(4,t93697),(5,t93698),(8,t93699)])
theorem t56934_ok : checkTreeNode 12 85 10 [1,7,0,6,0,0,4,9,0,2,3] [] [] t56934 = true := by
  dsimp only [t56934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93695_ok,t93696_ok,t93697_ok,t93698_ok,t93699_ok]
  decide +kernel
def t56933 : CertTree := (.branch false t93690 [(2,t93691),(4,t93692),(7,t93693),(8,t93694)])
theorem t56933_ok : checkTreeNode 12 85 10 [1,7,0,6,0,9,4,0,0,2,3] [] [] t56933 = true := by
  dsimp only [t56933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93690_ok,t93691_ok,t93692_ok,t93693_ok,t93694_ok]
  decide +kernel
def t56932 : CertTree := (.branch false t93685 [(2,t93686),(5,t93687),(7,t93688),(8,t93689)])
theorem t56932_ok : checkTreeNode 12 85 10 [1,7,0,6,9,0,4,0,0,2,3] [] [] t56932 = true := by
  dsimp only [t56932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93685_ok,t93686_ok,t93687_ok,t93688_ok,t93689_ok]
  decide +kernel
def t56931 : CertTree := (.branch false t93680 [(4,t93681),(5,t93682),(7,t93683),(8,t93684)])
theorem t56931_ok : checkTreeNode 12 85 10 [1,7,9,6,0,0,4,0,0,2,3] [] [] t56931 = true := by
  dsimp only [t56931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93680_ok,t93681_ok,t93682_ok,t93683_ok,t93684_ok]
  decide +kernel
def t56930 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t56930_ok : checkTreeNode 12 85 10 [1,7,0,6,0,0,4,0,0,2,3] [9] [] t56930 = true := by
  decide +kernel
def t30428 : CertTree := (.branch false t56979 [(1,t56980),(2,t56981),(4,t56982),(7,t56983)])
theorem t30428_ok : checkTreeNode 12 85 9 [1,0,0,6,0,7,4,0,8,2,3] [] [] t30428 = true := by
  dsimp only [t30428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56979_ok,t56980_ok,t56981_ok,t56982_ok,t56983_ok]
  decide +kernel
def t30427 : CertTree := (.branch false t56974 [(1,t56975),(2,t56976),(4,t56977),(8,t56978)])
theorem t30427_ok : checkTreeNode 12 85 9 [1,0,0,6,0,7,4,8,0,2,3] [] [] t30427 = true := by
  dsimp only [t30427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56974_ok,t56975_ok,t56976_ok,t56977_ok,t56978_ok]
  decide +kernel
def t30426 : CertTree := (.branch false t56969 [(1,t56970),(2,t56971),(7,t56972),(8,t56973)])
theorem t30426_ok : checkTreeNode 12 85 9 [1,0,0,6,8,7,4,0,0,2,3] [] [] t30426 = true := by
  dsimp only [t30426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56969_ok,t56970_ok,t56971_ok,t56972_ok,t56973_ok]
  decide +kernel
def t30425 : CertTree := (.branch false t56964 [(1,t56965),(4,t56966),(7,t56967),(8,t56968)])
theorem t30425_ok : checkTreeNode 12 85 9 [1,0,8,6,0,7,4,0,0,2,3] [] [] t30425 = true := by
  dsimp only [t30425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56964_ok,t56965_ok,t56966_ok,t56967_ok,t56968_ok]
  decide +kernel
def t30424 : CertTree := (.advance 0 2 t56963)
theorem t30424_ok : checkTreeNode 12 85 9 [1,8,0,6,0,7,4,0,0,2,3] [] [] t30424 = true := by
  dsimp only [t30424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56963_ok]
  decide +kernel
def t30423 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t30423_ok : checkTreeNode 12 85 9 [1,0,0,6,0,7,4,0,0,2,3] [8] [] t30423 = true := by
  decide +kernel
def t30422 : CertTree := (.conflictDup 3 5 8 11)
theorem t30422_ok : checkTreeNode 12 85 9 [1,0,0,6,7,0,4,0,8,2,3] [] [] t30422 = true := by
  decide +kernel
def t30421 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30421_ok : checkTreeNode 12 85 9 [1,0,0,6,7,0,4,8,0,2,3] [] [] t30421 = true := by
  decide +kernel
def t30420 : CertTree := (.branch false t56958 [(1,t56959),(2,t56960),(7,t56961),(8,t56962)])
theorem t30420_ok : checkTreeNode 12 85 9 [1,0,0,6,7,8,4,0,0,2,3] [] [] t30420 = true := by
  dsimp only [t30420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56958_ok,t56959_ok,t56960_ok,t56961_ok,t56962_ok]
  decide +kernel
def t30419 : CertTree := (.branch false t56953 [(1,t56954),(5,t56955),(7,t56956),(8,t56957)])
theorem t30419_ok : checkTreeNode 12 85 9 [1,0,8,6,7,0,4,0,0,2,3] [] [] t30419 = true := by
  dsimp only [t30419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56953_ok,t56954_ok,t56955_ok,t56956_ok,t56957_ok]
  decide +kernel
def t30418 : CertTree := (.advance 0 2 t56952)
theorem t30418_ok : checkTreeNode 12 85 9 [1,8,0,6,7,0,4,0,0,2,3] [] [] t30418 = true := by
  dsimp only [t30418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56952_ok]
  decide +kernel
def t30417 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t30417_ok : checkTreeNode 12 85 9 [1,0,0,6,7,0,4,0,0,2,3] [8] [] t30417 = true := by
  decide +kernel
def t30416 : CertTree := (.conflictDup 2 4 8 11)
theorem t30416_ok : checkTreeNode 12 85 9 [1,0,7,6,0,0,4,0,8,2,3] [] [] t30416 = true := by
  decide +kernel
def t30415 : CertTree := (.branch false t56947 [(1,t56948),(4,t56949),(5,t56950),(8,t56951)])
theorem t30415_ok : checkTreeNode 12 85 9 [1,0,7,6,0,0,4,8,0,2,3] [] [] t30415 = true := by
  dsimp only [t30415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56947_ok,t56948_ok,t56949_ok,t56950_ok,t56951_ok]
  decide +kernel
def t30414 : CertTree := (.branch false t56942 [(1,t56943),(4,t56944),(7,t56945),(8,t56946)])
theorem t30414_ok : checkTreeNode 12 85 9 [1,0,7,6,0,8,4,0,0,2,3] [] [] t30414 = true := by
  dsimp only [t30414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56942_ok,t56943_ok,t56944_ok,t56945_ok,t56946_ok]
  decide +kernel
def t30413 : CertTree := (.branch false t56937 [(1,t56938),(5,t56939),(7,t56940),(8,t56941)])
theorem t30413_ok : checkTreeNode 12 85 9 [1,0,7,6,8,0,4,0,0,2,3] [] [] t30413 = true := by
  dsimp only [t30413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56937_ok,t56938_ok,t56939_ok,t56940_ok,t56941_ok]
  decide +kernel
def t30412 : CertTree := (.advance 0 2 t56936)
theorem t30412_ok : checkTreeNode 12 85 9 [1,8,7,6,0,0,4,0,0,2,3] [] [] t30412 = true := by
  dsimp only [t30412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56936_ok]
  decide +kernel
def t30411 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t30411_ok : checkTreeNode 12 85 9 [1,0,7,6,0,0,4,0,0,2,3] [8] [] t30411 = true := by
  decide +kernel
def t30410 : CertTree := (.branch false t56930 [(2,t56931),(4,t56932),(5,t56933),(7,t56934),(8,t56935)])
theorem t30410_ok : checkTreeNode 12 85 9 [1,7,0,6,0,0,4,0,0,2,3] [] [] t30410 = true := by
  dsimp only [t30410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56930_ok,t56931_ok,t56932_ok,t56933_ok,t56934_ok,t56935_ok]
  decide +kernel
def t15347 : CertTree := (.branch false t30423 [(1,t30424),(2,t30425),(4,t30426),(7,t30427),(8,t30428)])
theorem t15347_ok : checkTreeNode 12 85 8 [1,0,0,6,0,7,4,0,0,2,3] [] [] t15347 = true := by
  dsimp only [t15347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30423_ok,t30424_ok,t30425_ok,t30426_ok,t30427_ok,t30428_ok]
  decide +kernel
def t15346 : CertTree := (.branch false t30417 [(1,t30418),(2,t30419),(5,t30420),(7,t30421),(8,t30422)])
theorem t15346_ok : checkTreeNode 12 85 8 [1,0,0,6,7,0,4,0,0,2,3] [] [] t15346 = true := by
  dsimp only [t15346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30417_ok,t30418_ok,t30419_ok,t30420_ok,t30421_ok,t30422_ok]
  decide +kernel
def t15345 : CertTree := (.branch false t30411 [(1,t30412),(4,t30413),(5,t30414),(7,t30415),(8,t30416)])
theorem t15345_ok : checkTreeNode 12 85 8 [1,0,7,6,0,0,4,0,0,2,3] [] [] t15345 = true := by
  dsimp only [t15345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30411_ok,t30412_ok,t30413_ok,t30414_ok,t30415_ok,t30416_ok]
  decide +kernel
def t15344 : CertTree := (.advance 0 2 t30410)
theorem t15344_ok : checkTreeNode 12 85 8 [1,7,0,6,0,0,4,0,0,2,3] [] [] t15344 = true := by
  dsimp only [t15344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30410_ok]
  decide +kernel
end Pure12L85
