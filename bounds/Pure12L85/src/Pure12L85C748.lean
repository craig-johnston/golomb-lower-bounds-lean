import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208192 : CertTree := (.conflictDup 1 3 8 10)
theorem t208192_ok : checkTreeNode 12 85 16 [1,2,15,9,5,8,12,7,11,6,4] [] [] t208192 = true := by
  decide +kernel
def t208191 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208191_ok : checkTreeNode 12 85 16 [1,2,0,9,5,8,12,7,11,6,4] [15] [] t208191 = true := by
  decide +kernel
def t201775 : CertTree := (.branch false t208191 [(2,t208192)])
theorem t201775_ok : checkTreeNode 12 85 15 [1,2,0,9,5,8,12,7,11,6,4] [] [] t201775 = true := by
  dsimp only [t201775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208191_ok,t208192_ok]
  decide +kernel
def t201774 : CertTree := (.conflictDup 2 4 7 10)
theorem t201774_ok : checkTreeNode 12 85 15 [1,2,14,8,5,12,11,7,9,6,4] [] [] t201774 = true := by
  decide +kernel
def t201773 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t201773_ok : checkTreeNode 12 85 15 [1,2,0,8,5,12,11,7,9,6,4] [14] [] t201773 = true := by
  decide +kernel
def t187016 : CertTree := (.advance 3 5 t201775)
theorem t187016_ok : checkTreeNode 12 85 14 [1,2,0,9,5,8,12,7,11,6,4] [] [] t187016 = true := by
  dsimp only [t187016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201775_ok]
  decide +kernel
def t187015 : CertTree := (.branch false t201773 [(2,t201774)])
theorem t187015_ok : checkTreeNode 12 85 14 [1,2,0,8,5,12,11,7,9,6,4] [] [] t187015 = true := by
  dsimp only [t187015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201773_ok,t201774_ok]
  decide +kernel
def t158973 : CertTree := (.conflictDup 4 6 7 9)
theorem t158973_ok : checkTreeNode 12 85 13 [1,2,0,7,12,5,11,9,8,6,4] [] [] t158973 = true := by
  decide +kernel
def t158972 : CertTree := (.conflictDup 1 3 8 10)
theorem t158972_ok : checkTreeNode 12 85 13 [1,2,12,7,0,5,11,9,8,6,4] [] [] t158972 = true := by
  decide +kernel
def t158971 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158971_ok : checkTreeNode 12 85 13 [1,2,0,7,0,5,11,9,8,6,4] [12] [] t158971 = true := by
  decide +kernel
def t158970 : CertTree := (.conflictDup 5 8 8 11)
theorem t158970_ok : checkTreeNode 12 85 13 [1,2,0,7,11,5,9,8,12,6,4] [] [] t158970 = true := by
  decide +kernel
def t158969 : CertTree := (.conflictDup 0 4 5 8)
theorem t158969_ok : checkTreeNode 12 85 13 [1,2,12,7,11,5,9,8,0,6,4] [] [] t158969 = true := by
  decide +kernel
def t158968 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158968_ok : checkTreeNode 12 85 13 [1,2,0,7,11,5,9,8,0,6,4] [12] [] t158968 = true := by
  decide +kernel
def t158967 : CertTree := (.conflictDup 3 7 7 11)
theorem t158967_ok : checkTreeNode 12 85 13 [1,2,0,7,11,5,8,12,9,6,4] [] [] t158967 = true := by
  decide +kernel
def t158966 : CertTree := (.conflictDup 2 4 8 11)
theorem t158966_ok : checkTreeNode 12 85 13 [1,2,12,7,11,5,8,0,9,6,4] [] [] t158966 = true := by
  decide +kernel
def t158965 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158965_ok : checkTreeNode 12 85 13 [1,2,0,7,11,5,8,0,9,6,4] [12] [] t158965 = true := by
  decide +kernel
def t158964 : CertTree := (.conflictDup 5 8 8 11)
theorem t158964_ok : checkTreeNode 12 85 13 [1,2,0,7,11,5,8,9,12,6,4] [] [] t158964 = true := by
  decide +kernel
def t158963 : CertTree := (.conflictDup 0 4 5 8)
theorem t158963_ok : checkTreeNode 12 85 13 [1,2,12,7,11,5,8,9,0,6,4] [] [] t158963 = true := by
  decide +kernel
def t158962 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158962_ok : checkTreeNode 12 85 13 [1,2,0,7,11,5,8,9,0,6,4] [12] [] t158962 = true := by
  decide +kernel
def t158961 : CertTree := (.conflictDup 4 7 8 11)
theorem t158961_ok : checkTreeNode 12 85 13 [1,2,0,7,9,5,8,11,12,6,4] [] [] t158961 = true := by
  decide +kernel
def t158960 : CertTree := (.conflictDup 2 4 6 8)
theorem t158960_ok : checkTreeNode 12 85 13 [1,2,12,7,9,5,8,11,0,6,4] [] [] t158960 = true := by
  decide +kernel
def t158959 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158959_ok : checkTreeNode 12 85 13 [1,2,0,7,9,5,8,11,0,6,4] [12] [] t158959 = true := by
  decide +kernel
def t158958 : CertTree := (.conflictDup 6 8 8 11)
theorem t158958_ok : checkTreeNode 12 85 13 [1,2,0,7,8,5,9,12,11,6,4] [] [] t158958 = true := by
  decide +kernel
def t158957 : CertTree := (.conflictDup 1 4 8 11)
theorem t158957_ok : checkTreeNode 12 85 13 [1,2,12,7,8,5,9,0,11,6,4] [] [] t158957 = true := by
  decide +kernel
def t158956 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158956_ok : checkTreeNode 12 85 13 [1,2,0,7,8,5,9,0,11,6,4] [12] [] t158956 = true := by
  decide +kernel
def t158893 : CertTree := (.conflictDup 4 6 8 11)
theorem t158893_ok : checkTreeNode 12 85 13 [1,2,0,9,5,12,11,8,7,6,4] [] [] t158893 = true := by
  decide +kernel
def t158892 : CertTree := (.conflictDup 2 4 7 10)
theorem t158892_ok : checkTreeNode 12 85 13 [1,2,12,9,5,0,11,8,7,6,4] [] [] t158892 = true := by
  decide +kernel
def t158891 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158891_ok : checkTreeNode 12 85 13 [1,2,0,9,5,0,11,8,7,6,4] [12] [] t158891 = true := by
  decide +kernel
def t158890 : CertTree := (.conflictDup 4 6 8 11)
theorem t158890_ok : checkTreeNode 12 85 13 [1,2,0,9,5,12,8,11,7,6,4] [] [] t158890 = true := by
  decide +kernel
def t158889 : CertTree := (.conflictDup 1 5 7 11)
theorem t158889_ok : checkTreeNode 12 85 13 [1,2,12,9,5,0,8,11,7,6,4] [] [] t158889 = true := by
  decide +kernel
def t158888 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158888_ok : checkTreeNode 12 85 13 [1,2,0,9,5,0,8,11,7,6,4] [12] [] t158888 = true := by
  decide +kernel
def t158887 : CertTree := (.conflictDup 3 6 7 10)
theorem t158887_ok : checkTreeNode 12 85 13 [1,2,0,9,5,11,8,12,7,6,4] [] [] t158887 = true := by
  decide +kernel
def t158886 : CertTree := (.conflictDup 0 4 4 7)
theorem t158886_ok : checkTreeNode 12 85 13 [1,2,12,9,5,11,8,0,7,6,4] [] [] t158886 = true := by
  decide +kernel
def t158885 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158885_ok : checkTreeNode 12 85 13 [1,2,0,9,5,11,8,0,7,6,4] [12] [] t158885 = true := by
  decide +kernel
def t158884 : CertTree := (.conflictDup 4 7 8 11)
theorem t158884_ok : checkTreeNode 12 85 13 [1,2,0,11,5,9,8,7,12,6,4] [] [] t158884 = true := by
  decide +kernel
def t158883 : CertTree := (.conflictDup 0 3 6 8)
theorem t158883_ok : checkTreeNode 12 85 13 [1,2,12,11,5,9,8,7,0,6,4] [] [] t158883 = true := by
  decide +kernel
def t158882 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158882_ok : checkTreeNode 12 85 13 [1,2,0,11,5,9,8,7,0,6,4] [12] [] t158882 = true := by
  decide +kernel
def t158881 : CertTree := (.conflictDup 4 6 8 10)
theorem t158881_ok : checkTreeNode 12 85 13 [1,2,0,9,5,12,8,7,11,6,4] [] [] t158881 = true := by
  decide +kernel
def t158880 : CertTree := (.conflictDup 2 4 8 11)
theorem t158880_ok : checkTreeNode 12 85 13 [1,2,12,9,5,0,8,7,11,6,4] [] [] t158880 = true := by
  decide +kernel
def t158879 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158879_ok : checkTreeNode 12 85 13 [1,2,0,9,5,0,8,7,11,6,4] [12] [] t158879 = true := by
  decide +kernel
def t158878 : CertTree := (.conflictDup 3 6 7 10)
theorem t158878_ok : checkTreeNode 12 85 13 [1,2,0,9,5,11,8,7,12,6,4] [] [] t158878 = true := by
  decide +kernel
def t158877 : CertTree := (.conflictDup 0 3 6 8)
theorem t158877_ok : checkTreeNode 12 85 13 [1,2,12,9,5,11,8,7,0,6,4] [] [] t158877 = true := by
  decide +kernel
def t158876 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158876_ok : checkTreeNode 12 85 13 [1,2,0,9,5,11,8,7,0,6,4] [12] [] t158876 = true := by
  decide +kernel
def t158875 : CertTree := (.advance 4 6 t187016)
theorem t158875_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,12,7,11,6,4] [] [] t158875 = true := by
  dsimp only [t158875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187016_ok]
  decide +kernel
def t158874 : CertTree := (.conflictDup 2 4 8 11)
theorem t158874_ok : checkTreeNode 12 85 13 [1,2,12,9,5,8,0,7,11,6,4] [] [] t158874 = true := by
  decide +kernel
def t158873 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158873_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,0,7,11,6,4] [12] [] t158873 = true := by
  decide +kernel
def t158872 : CertTree := (.conflictDup 3 6 8 11)
theorem t158872_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,11,7,12,6,4] [] [] t158872 = true := by
  decide +kernel
def t158871 : CertTree := (.conflictDup 2 5 5 8)
theorem t158871_ok : checkTreeNode 12 85 13 [1,2,12,9,5,8,11,7,0,6,4] [] [] t158871 = true := by
  decide +kernel
def t158870 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158870_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,11,7,0,6,4] [12] [] t158870 = true := by
  decide +kernel
def t158869 : CertTree := (.advance 3 5 t187015)
theorem t158869_ok : checkTreeNode 12 85 13 [1,2,0,8,5,12,11,7,9,6,4] [] [] t158869 = true := by
  dsimp only [t158869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187015_ok]
  decide +kernel
def t158868 : CertTree := (.conflictDup 0 3 8 10)
theorem t158868_ok : checkTreeNode 12 85 13 [1,2,12,8,5,0,11,7,9,6,4] [] [] t158868 = true := by
  decide +kernel
def t158867 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158867_ok : checkTreeNode 12 85 13 [1,2,0,8,5,0,11,7,9,6,4] [12] [] t158867 = true := by
  decide +kernel
def t158866 : CertTree := (.conflictDup 5 7 8 11)
theorem t158866_ok : checkTreeNode 12 85 13 [1,2,0,8,5,12,9,7,11,6,4] [] [] t158866 = true := by
  decide +kernel
def t158865 : CertTree := (.conflictDup 0 5 7 11)
theorem t158865_ok : checkTreeNode 12 85 13 [1,2,12,8,5,0,9,7,11,6,4] [] [] t158865 = true := by
  decide +kernel
def t158864 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158864_ok : checkTreeNode 12 85 13 [1,2,0,8,5,0,9,7,11,6,4] [12] [] t158864 = true := by
  decide +kernel
def t158863 : CertTree := (.conflictDup 5 7 8 11)
theorem t158863_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,12,7,11,6,4] [] [] t158863 = true := by
  decide +kernel
def t158862 : CertTree := (.conflictDup 0 5 7 11)
theorem t158862_ok : checkTreeNode 12 85 13 [1,2,12,8,5,9,0,7,11,6,4] [] [] t158862 = true := by
  decide +kernel
def t158861 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158861_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,0,7,11,6,4] [12] [] t158861 = true := by
  decide +kernel
def t158860 : CertTree := (.conflictDup 3 6 8 11)
theorem t158860_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,11,7,12,6,4] [] [] t158860 = true := by
  decide +kernel
def t158859 : CertTree := (.conflictDup 1 5 5 8)
theorem t158859_ok : checkTreeNode 12 85 13 [1,2,12,8,5,9,11,7,0,6,4] [] [] t158859 = true := by
  decide +kernel
def t158858 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158858_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,11,7,0,6,4] [12] [] t158858 = true := by
  decide +kernel
def t158857 : CertTree := (.conflictDup 4 6 8 10)
theorem t158857_ok : checkTreeNode 12 85 13 [1,2,0,9,5,12,7,8,11,6,4] [] [] t158857 = true := by
  decide +kernel
def t158856 : CertTree := (.conflictDup 2 4 8 11)
theorem t158856_ok : checkTreeNode 12 85 13 [1,2,12,9,5,0,7,8,11,6,4] [] [] t158856 = true := by
  decide +kernel
def t158855 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158855_ok : checkTreeNode 12 85 13 [1,2,0,9,5,0,7,8,11,6,4] [12] [] t158855 = true := by
  decide +kernel
def t158854 : CertTree := (.conflictDup 5 7 8 10)
theorem t158854_ok : checkTreeNode 12 85 13 [1,2,0,9,5,11,7,8,12,6,4] [] [] t158854 = true := by
  decide +kernel
def t158853 : CertTree := (.conflictDup 0 3 6 8)
theorem t158853_ok : checkTreeNode 12 85 13 [1,2,12,9,5,11,7,8,0,6,4] [] [] t158853 = true := by
  decide +kernel
def t158852 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158852_ok : checkTreeNode 12 85 13 [1,2,0,9,5,11,7,8,0,6,4] [12] [] t158852 = true := by
  decide +kernel
def t158851 : CertTree := (.conflictDup 3 7 7 10)
theorem t158851_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,7,12,11,6,4] [] [] t158851 = true := by
  decide +kernel
def t158850 : CertTree := (.conflictDup 2 4 8 11)
theorem t158850_ok : checkTreeNode 12 85 13 [1,2,12,9,5,8,7,0,11,6,4] [] [] t158850 = true := by
  decide +kernel
def t158849 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158849_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,7,0,11,6,4] [12] [] t158849 = true := by
  decide +kernel
def t158848 : CertTree := (.conflictDup 3 6 8 11)
theorem t158848_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,7,11,12,6,4] [] [] t158848 = true := by
  decide +kernel
def t158847 : CertTree := (.conflictDup 2 5 5 8)
theorem t158847_ok : checkTreeNode 12 85 13 [1,2,12,9,5,8,7,11,0,6,4] [] [] t158847 = true := by
  decide +kernel
def t158846 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158846_ok : checkTreeNode 12 85 13 [1,2,0,9,5,8,7,11,0,6,4] [12] [] t158846 = true := by
  decide +kernel
def t158845 : CertTree := (.conflictDup 5 7 8 11)
theorem t158845_ok : checkTreeNode 12 85 13 [1,2,0,8,5,12,7,11,9,6,4] [] [] t158845 = true := by
  decide +kernel
def t158844 : CertTree := (.conflictDup 0 3 8 10)
theorem t158844_ok : checkTreeNode 12 85 13 [1,2,12,8,5,0,7,11,9,6,4] [] [] t158844 = true := by
  decide +kernel
def t158843 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158843_ok : checkTreeNode 12 85 13 [1,2,0,8,5,0,7,11,9,6,4] [12] [] t158843 = true := by
  decide +kernel
def t158842 : CertTree := (.conflictDup 6 8 8 11)
theorem t158842_ok : checkTreeNode 12 85 13 [1,2,0,8,5,11,7,12,9,6,4] [] [] t158842 = true := by
  decide +kernel
def t158841 : CertTree := (.conflictDup 0 3 8 10)
theorem t158841_ok : checkTreeNode 12 85 13 [1,2,12,8,5,11,7,0,9,6,4] [] [] t158841 = true := by
  decide +kernel
def t158840 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158840_ok : checkTreeNode 12 85 13 [1,2,0,8,5,11,7,0,9,6,4] [12] [] t158840 = true := by
  decide +kernel
def t158839 : CertTree := (.conflictDup 4 6 8 10)
theorem t158839_ok : checkTreeNode 12 85 13 [1,2,0,8,5,12,7,9,11,6,4] [] [] t158839 = true := by
  decide +kernel
def t158838 : CertTree := (.conflictDup 2 4 7 9)
theorem t158838_ok : checkTreeNode 12 85 13 [1,2,12,8,5,0,7,9,11,6,4] [] [] t158838 = true := by
  decide +kernel
def t158837 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158837_ok : checkTreeNode 12 85 13 [1,2,0,8,5,0,7,9,11,6,4] [12] [] t158837 = true := by
  decide +kernel
def t158836 : CertTree := (.conflictDup 3 6 8 11)
theorem t158836_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,7,11,12,6,4] [] [] t158836 = true := by
  decide +kernel
def t158835 : CertTree := (.conflictDup 1 5 5 8)
theorem t158835_ok : checkTreeNode 12 85 13 [1,2,12,8,5,9,7,11,0,6,4] [] [] t158835 = true := by
  decide +kernel
def t158834 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158834_ok : checkTreeNode 12 85 13 [1,2,0,8,5,9,7,11,0,6,4] [12] [] t158834 = true := by
  decide +kernel
def t119840 : CertTree := (.branch false t158971 [(2,t158972),(4,t158973)])
theorem t119840_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,11,9,8,6,4] [] [] t119840 = true := by
  dsimp only [t119840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158971_ok,t158972_ok,t158973_ok]
  decide +kernel
def t119839 : CertTree := (.conflictDup 3 5 8 11)
theorem t119839_ok : checkTreeNode 12 85 12 [1,2,0,7,11,5,0,9,8,6,4] [] [] t119839 = true := by
  decide +kernel
def t119838 : CertTree := (.conflictDup 2 4 8 11)
theorem t119838_ok : checkTreeNode 12 85 12 [1,2,11,7,0,5,0,9,8,6,4] [] [] t119838 = true := by
  decide +kernel
def t119837 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119837_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,0,9,8,6,4] [11] [] t119837 = true := by
  decide +kernel
def t119836 : CertTree := (.conflictDup 6 8 8 11)
theorem t119836_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,11,8,9,6,4] [] [] t119836 = true := by
  decide +kernel
def t119835 : CertTree := (.conflictDup 3 6 7 10)
theorem t119835_ok : checkTreeNode 12 85 12 [1,2,0,7,11,5,0,8,9,6,4] [] [] t119835 = true := by
  decide +kernel
def t119834 : CertTree := (.dual 2 [(1,p 0x3c7398314a)] [])
theorem t119834_ok : checkTreeNode 12 85 12 [1,2,11,7,0,5,0,8,9,6,4] [] [] t119834 = true := by
  decide +kernel
def t119833 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t119833_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,0,8,9,6,4] [11] [] t119833 = true := by
  decide +kernel
def t119832 : CertTree := (.conflictDup 6 8 8 10)
theorem t119832_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,9,8,11,6,4] [] [] t119832 = true := by
  decide +kernel
def t119831 : CertTree := (.branch false t158968 [(2,t158969),(8,t158970)])
theorem t119831_ok : checkTreeNode 12 85 12 [1,2,0,7,11,5,9,8,0,6,4] [] [] t119831 = true := by
  dsimp only [t119831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158968_ok,t158969_ok,t158970_ok]
  decide +kernel
def t119830 : CertTree := (.conflictDup 0 3 5 7)
theorem t119830_ok : checkTreeNode 12 85 12 [1,2,11,7,0,5,9,8,0,6,4] [] [] t119830 = true := by
  decide +kernel
def t119829 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119829_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,9,8,0,6,4] [11] [] t119829 = true := by
  decide +kernel
def t119828 : CertTree := (.conflictDup 3 6 8 11)
theorem t119828_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,0,8,11,6,4] [] [] t119828 = true := by
  decide +kernel
def t119827 : CertTree := (.conflictDup 3 5 5 7)
theorem t119827_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,11,8,0,6,4] [] [] t119827 = true := by
  decide +kernel
def t119826 : CertTree := (.conflictDup 0 3 4 6)
theorem t119826_ok : checkTreeNode 12 85 12 [1,2,11,7,9,5,0,8,0,6,4] [] [] t119826 = true := by
  decide +kernel
def t119825 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119825_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,0,8,0,6,4] [11] [] t119825 = true := by
  decide +kernel
def t119824 : CertTree := (.conflictDup 6 8 8 11)
theorem t119824_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,8,11,9,6,4] [] [] t119824 = true := by
  decide +kernel
def t119823 : CertTree := (.branch false t158965 [(2,t158966),(7,t158967)])
theorem t119823_ok : checkTreeNode 12 85 12 [1,2,0,7,11,5,8,0,9,6,4] [] [] t119823 = true := by
  dsimp only [t119823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158965_ok,t158966_ok,t158967_ok]
  decide +kernel
def t119822 : CertTree := (.conflictDup 1 3 5 7)
theorem t119822_ok : checkTreeNode 12 85 12 [1,2,11,7,0,5,8,0,9,6,4] [] [] t119822 = true := by
  decide +kernel
def t119821 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t119821_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,8,0,9,6,4] [11] [] t119821 = true := by
  decide +kernel
def t119820 : CertTree := (.conflictDup 6 8 8 10)
theorem t119820_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,8,9,11,6,4] [] [] t119820 = true := by
  decide +kernel
def t119819 : CertTree := (.branch false t158962 [(2,t158963),(8,t158964)])
theorem t119819_ok : checkTreeNode 12 85 12 [1,2,0,7,11,5,8,9,0,6,4] [] [] t119819 = true := by
  dsimp only [t119819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158962_ok,t158963_ok,t158964_ok]
  decide +kernel
def t119818 : CertTree := (.conflictDup 1 3 5 7)
theorem t119818_ok : checkTreeNode 12 85 12 [1,2,11,7,0,5,8,9,0,6,4] [] [] t119818 = true := by
  decide +kernel
def t119817 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t119817_ok : checkTreeNode 12 85 12 [1,2,0,7,0,5,8,9,0,6,4] [11] [] t119817 = true := by
  decide +kernel
def t119816 : CertTree := (.conflictDup 3 6 8 11)
theorem t119816_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,8,0,11,6,4] [] [] t119816 = true := by
  decide +kernel
def t119815 : CertTree := (.branch false t158959 [(2,t158960),(8,t158961)])
theorem t119815_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,8,11,0,6,4] [] [] t119815 = true := by
  dsimp only [t119815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158959_ok,t158960_ok,t158961_ok]
  decide +kernel
def t119814 : CertTree := (.conflictDup 1 3 5 7)
theorem t119814_ok : checkTreeNode 12 85 12 [1,2,11,7,9,5,8,0,0,6,4] [] [] t119814 = true := by
  decide +kernel
def t119813 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119813_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,8,0,0,6,4] [11] [] t119813 = true := by
  decide +kernel
def t119812 : CertTree := (.conflictDup 3 6 7 9)
theorem t119812_ok : checkTreeNode 12 85 12 [1,2,0,7,8,5,0,9,11,6,4] [] [] t119812 = true := by
  decide +kernel
def t119811 : CertTree := (.conflictDup 3 6 6 8)
theorem t119811_ok : checkTreeNode 12 85 12 [1,2,0,7,8,5,11,9,0,6,4] [] [] t119811 = true := by
  decide +kernel
def t119810 : CertTree := (.conflictDup 1 3 4 6)
theorem t119810_ok : checkTreeNode 12 85 12 [1,2,11,7,8,5,0,9,0,6,4] [] [] t119810 = true := by
  decide +kernel
def t119809 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119809_ok : checkTreeNode 12 85 12 [1,2,0,7,8,5,0,9,0,6,4] [11] [] t119809 = true := by
  decide +kernel
def t119808 : CertTree := (.branch false t158956 [(2,t158957),(7,t158958)])
theorem t119808_ok : checkTreeNode 12 85 12 [1,2,0,7,8,5,9,0,11,6,4] [] [] t119808 = true := by
  dsimp only [t119808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158956_ok,t158957_ok,t158958_ok]
  decide +kernel
def t119807 : CertTree := (.conflictDup 3 6 6 8)
theorem t119807_ok : checkTreeNode 12 85 12 [1,2,0,7,8,5,9,11,0,6,4] [] [] t119807 = true := by
  decide +kernel
def t119806 : CertTree := (.conflictDup 0 3 5 7)
theorem t119806_ok : checkTreeNode 12 85 12 [1,2,11,7,8,5,9,0,0,6,4] [] [] t119806 = true := by
  decide +kernel
def t119805 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119805_ok : checkTreeNode 12 85 12 [1,2,0,7,8,5,9,0,0,6,4] [11] [] t119805 = true := by
  decide +kernel
def t119757 : CertTree := (.conflictDup 4 7 7 11)
theorem t119757_ok : checkTreeNode 12 85 12 [1,2,0,0,5,9,11,8,7,6,4] [] [] t119757 = true := by
  decide +kernel
def t119756 : CertTree := (.conflictDup 3 6 7 11)
theorem t119756_ok : checkTreeNode 12 85 12 [1,2,0,11,5,9,0,8,7,6,4] [] [] t119756 = true := by
  decide +kernel
def t119755 : CertTree := (.conflictDup 1 3 8 10)
theorem t119755_ok : checkTreeNode 12 85 12 [1,2,11,0,5,9,0,8,7,6,4] [] [] t119755 = true := by
  decide +kernel
def t119754 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t119754_ok : checkTreeNode 12 85 12 [1,2,0,0,5,9,0,8,7,6,4] [11] [] t119754 = true := by
  decide +kernel
def t119753 : CertTree := (.branch false t158891 [(2,t158892),(5,t158893)])
theorem t119753_ok : checkTreeNode 12 85 12 [1,2,0,9,5,0,11,8,7,6,4] [] [] t119753 = true := by
  dsimp only [t119753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158891_ok,t158892_ok,t158893_ok]
  decide +kernel
def t119752 : CertTree := (.conflictDup 3 6 7 11)
theorem t119752_ok : checkTreeNode 12 85 12 [1,2,0,9,5,11,0,8,7,6,4] [] [] t119752 = true := by
  decide +kernel
def t119751 : CertTree := (.conflictDup 1 3 8 10)
theorem t119751_ok : checkTreeNode 12 85 12 [1,2,11,9,5,0,0,8,7,6,4] [] [] t119751 = true := by
  decide +kernel
def t119750 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t119750_ok : checkTreeNode 12 85 12 [1,2,0,9,5,0,0,8,7,6,4] [11] [] t119750 = true := by
  decide +kernel
def t119749 : CertTree := (.branch false t158888 [(2,t158889),(5,t158890)])
theorem t119749_ok : checkTreeNode 12 85 12 [1,2,0,9,5,0,8,11,7,6,4] [] [] t119749 = true := by
  dsimp only [t119749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158888_ok,t158889_ok,t158890_ok]
  decide +kernel
def t119748 : CertTree := (.branch false t158885 [(2,t158886),(7,t158887)])
theorem t119748_ok : checkTreeNode 12 85 12 [1,2,0,9,5,11,8,0,7,6,4] [] [] t119748 = true := by
  dsimp only [t119748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158885_ok,t158886_ok,t158887_ok]
  decide +kernel
def t119747 : CertTree := (.conflictDup 1 3 8 10)
theorem t119747_ok : checkTreeNode 12 85 12 [1,2,11,9,5,0,8,0,7,6,4] [] [] t119747 = true := by
  decide +kernel
def t119746 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t119746_ok : checkTreeNode 12 85 12 [1,2,0,9,5,0,8,0,7,6,4] [11] [] t119746 = true := by
  decide +kernel
def t119745 : CertTree := (.conflictDup 4 7 7 11)
theorem t119745_ok : checkTreeNode 12 85 12 [1,2,0,0,5,11,9,7,8,6,4] [] [] t119745 = true := by
  decide +kernel
def t119744 : CertTree := (.conflictDup 3 5 6 8)
theorem t119744_ok : checkTreeNode 12 85 12 [1,2,0,11,5,0,9,7,8,6,4] [] [] t119744 = true := by
  decide +kernel
def t119743 : CertTree := (.conflictDup 0 3 8 10)
theorem t119743_ok : checkTreeNode 12 85 12 [1,2,11,0,5,0,9,7,8,6,4] [] [] t119743 = true := by
  decide +kernel
def t119742 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t119742_ok : checkTreeNode 12 85 12 [1,2,0,0,5,0,9,7,8,6,4] [11] [] t119742 = true := by
  decide +kernel
def t119741 : CertTree := (.conflictDup 5 7 8 10)
theorem t119741_ok : checkTreeNode 12 85 12 [1,2,0,0,5,9,8,7,11,6,4] [] [] t119741 = true := by
  decide +kernel
def t119740 : CertTree := (.branch false t158882 [(2,t158883),(8,t158884)])
theorem t119740_ok : checkTreeNode 12 85 12 [1,2,0,11,5,9,8,7,0,6,4] [] [] t119740 = true := by
  dsimp only [t119740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158882_ok,t158883_ok,t158884_ok]
  decide +kernel
def t119739 : CertTree := (.conflictDup 0 3 4 6)
theorem t119739_ok : checkTreeNode 12 85 12 [1,2,11,0,5,9,8,7,0,6,4] [] [] t119739 = true := by
  decide +kernel
def t119738 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119738_ok : checkTreeNode 12 85 12 [1,2,0,0,5,9,8,7,0,6,4] [11] [] t119738 = true := by
  decide +kernel
def t119737 : CertTree := (.branch false t158879 [(2,t158880),(5,t158881)])
theorem t119737_ok : checkTreeNode 12 85 12 [1,2,0,9,5,0,8,7,11,6,4] [] [] t119737 = true := by
  dsimp only [t119737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158879_ok,t158880_ok,t158881_ok]
  decide +kernel
def t119736 : CertTree := (.branch false t158876 [(2,t158877),(8,t158878)])
theorem t119736_ok : checkTreeNode 12 85 12 [1,2,0,9,5,11,8,7,0,6,4] [] [] t119736 = true := by
  dsimp only [t119736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158876_ok,t158877_ok,t158878_ok]
  decide +kernel
def t119735 : CertTree := (.conflictDup 0 3 3 5)
theorem t119735_ok : checkTreeNode 12 85 12 [1,2,11,9,5,0,8,7,0,6,4] [] [] t119735 = true := by
  decide +kernel
def t119734 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119734_ok : checkTreeNode 12 85 12 [1,2,0,9,5,0,8,7,0,6,4] [11] [] t119734 = true := by
  decide +kernel
def t119733 : CertTree := (.conflictDup 5 7 8 11)
theorem t119733_ok : checkTreeNode 12 85 12 [1,2,0,0,5,8,11,7,9,6,4] [] [] t119733 = true := by
  decide +kernel
def t119732 : CertTree := (.conflictDup 3 5 7 9)
theorem t119732_ok : checkTreeNode 12 85 12 [1,2,0,11,5,8,0,7,9,6,4] [] [] t119732 = true := by
  decide +kernel
def t119731 : CertTree := (.conflictDup 1 3 4 6)
theorem t119731_ok : checkTreeNode 12 85 12 [1,2,11,0,5,8,0,7,9,6,4] [] [] t119731 = true := by
  decide +kernel
def t119730 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t119730_ok : checkTreeNode 12 85 12 [1,2,0,0,5,8,0,7,9,6,4] [11] [] t119730 = true := by
  decide +kernel
def t119729 : CertTree := (.conflictDup 5 7 8 10)
theorem t119729_ok : checkTreeNode 12 85 12 [1,2,0,0,5,8,9,7,11,6,4] [] [] t119729 = true := by
  decide +kernel
def t119728 : CertTree := (.conflictDup 3 5 6 8)
theorem t119728_ok : checkTreeNode 12 85 12 [1,2,0,11,5,8,9,7,0,6,4] [] [] t119728 = true := by
  decide +kernel
def t119727 : CertTree := (.conflictDup 1 3 4 6)
theorem t119727_ok : checkTreeNode 12 85 12 [1,2,11,0,5,8,9,7,0,6,4] [] [] t119727 = true := by
  decide +kernel
def t119726 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119726_ok : checkTreeNode 12 85 12 [1,2,0,0,5,8,9,7,0,6,4] [11] [] t119726 = true := by
  decide +kernel
def t119725 : CertTree := (.branch false t158873 [(2,t158874),(6,t158875)])
theorem t119725_ok : checkTreeNode 12 85 12 [1,2,0,9,5,8,0,7,11,6,4] [] [] t119725 = true := by
  dsimp only [t119725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158873_ok,t158874_ok,t158875_ok]
  decide +kernel
def t119724 : CertTree := (.branch false t158870 [(2,t158871),(8,t158872)])
theorem t119724_ok : checkTreeNode 12 85 12 [1,2,0,9,5,8,11,7,0,6,4] [] [] t119724 = true := by
  dsimp only [t119724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158870_ok,t158871_ok,t158872_ok]
  decide +kernel
def t119723 : CertTree := (.conflictDup 1 3 4 6)
theorem t119723_ok : checkTreeNode 12 85 12 [1,2,11,9,5,8,0,7,0,6,4] [] [] t119723 = true := by
  decide +kernel
def t119722 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119722_ok : checkTreeNode 12 85 12 [1,2,0,9,5,8,0,7,0,6,4] [11] [] t119722 = true := by
  decide +kernel
def t119721 : CertTree := (.branch false t158867 [(2,t158868),(5,t158869)])
theorem t119721_ok : checkTreeNode 12 85 12 [1,2,0,8,5,0,11,7,9,6,4] [] [] t119721 = true := by
  dsimp only [t119721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158867_ok,t158868_ok,t158869_ok]
  decide +kernel
def t119720 : CertTree := (.conflictDup 4 6 7 9)
theorem t119720_ok : checkTreeNode 12 85 12 [1,2,0,8,5,11,0,7,9,6,4] [] [] t119720 = true := by
  decide +kernel
def t119719 : CertTree := (.conflictDup 2 4 8 11)
theorem t119719_ok : checkTreeNode 12 85 12 [1,2,11,8,5,0,0,7,9,6,4] [] [] t119719 = true := by
  decide +kernel
def t119718 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t119718_ok : checkTreeNode 12 85 12 [1,2,0,8,5,0,0,7,9,6,4] [11] [] t119718 = true := by
  decide +kernel
def t119717 : CertTree := (.branch false t158864 [(2,t158865),(5,t158866)])
theorem t119717_ok : checkTreeNode 12 85 12 [1,2,0,8,5,0,9,7,11,6,4] [] [] t119717 = true := by
  dsimp only [t119717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158864_ok,t158865_ok,t158866_ok]
  decide +kernel
def t119716 : CertTree := (.conflictDup 4 6 6 8)
theorem t119716_ok : checkTreeNode 12 85 12 [1,2,0,8,5,11,9,7,0,6,4] [] [] t119716 = true := by
  decide +kernel
def t119715 : CertTree := (.conflictDup 1 3 3 5)
theorem t119715_ok : checkTreeNode 12 85 12 [1,2,11,8,5,0,9,7,0,6,4] [] [] t119715 = true := by
  decide +kernel
def t119714 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119714_ok : checkTreeNode 12 85 12 [1,2,0,8,5,0,9,7,0,6,4] [11] [] t119714 = true := by
  decide +kernel
def t119713 : CertTree := (.branch false t158861 [(2,t158862),(6,t158863)])
theorem t119713_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,0,7,11,6,4] [] [] t119713 = true := by
  dsimp only [t119713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158861_ok,t158862_ok,t158863_ok]
  decide +kernel
def t119712 : CertTree := (.branch false t158858 [(2,t158859),(8,t158860)])
theorem t119712_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,11,7,0,6,4] [] [] t119712 = true := by
  dsimp only [t119712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158858_ok,t158859_ok,t158860_ok]
  decide +kernel
def t119711 : CertTree := (.conflictDup 0 3 4 6)
theorem t119711_ok : checkTreeNode 12 85 12 [1,2,11,8,5,9,0,7,0,6,4] [] [] t119711 = true := by
  decide +kernel
def t119710 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119710_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,0,7,0,6,4] [11] [] t119710 = true := by
  decide +kernel
def t119709 : CertTree := (.conflictDup 5 7 8 11)
theorem t119709_ok : checkTreeNode 12 85 12 [1,2,0,0,5,11,7,9,8,6,4] [] [] t119709 = true := by
  decide +kernel
def t119708 : CertTree := (.conflictDup 3 5 6 8)
theorem t119708_ok : checkTreeNode 12 85 12 [1,2,0,11,5,0,7,9,8,6,4] [] [] t119708 = true := by
  decide +kernel
def t119707 : CertTree := (.conflictDup 0 3 8 10)
theorem t119707_ok : checkTreeNode 12 85 12 [1,2,11,0,5,0,7,9,8,6,4] [] [] t119707 = true := by
  decide +kernel
def t119706 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t119706_ok : checkTreeNode 12 85 12 [1,2,0,0,5,0,7,9,8,6,4] [11] [] t119706 = true := by
  decide +kernel
def t119705 : CertTree := (.conflictDup 4 7 8 11)
theorem t119705_ok : checkTreeNode 12 85 12 [1,2,0,0,5,9,7,8,11,6,4] [] [] t119705 = true := by
  decide +kernel
def t119704 : CertTree := (.conflictDup 3 5 5 7)
theorem t119704_ok : checkTreeNode 12 85 12 [1,2,0,11,5,9,7,8,0,6,4] [] [] t119704 = true := by
  decide +kernel
def t119703 : CertTree := (.conflictDup 0 3 4 6)
theorem t119703_ok : checkTreeNode 12 85 12 [1,2,11,0,5,9,7,8,0,6,4] [] [] t119703 = true := by
  decide +kernel
def t119702 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119702_ok : checkTreeNode 12 85 12 [1,2,0,0,5,9,7,8,0,6,4] [11] [] t119702 = true := by
  decide +kernel
def t119701 : CertTree := (.branch false t158855 [(2,t158856),(5,t158857)])
theorem t119701_ok : checkTreeNode 12 85 12 [1,2,0,9,5,0,7,8,11,6,4] [] [] t119701 = true := by
  dsimp only [t119701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158855_ok,t158856_ok,t158857_ok]
  decide +kernel
def t119700 : CertTree := (.branch false t158852 [(2,t158853),(8,t158854)])
theorem t119700_ok : checkTreeNode 12 85 12 [1,2,0,9,5,11,7,8,0,6,4] [] [] t119700 = true := by
  dsimp only [t119700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158852_ok,t158853_ok,t158854_ok]
  decide +kernel
def t119699 : CertTree := (.conflictDup 0 3 3 5)
theorem t119699_ok : checkTreeNode 12 85 12 [1,2,11,9,5,0,7,8,0,6,4] [] [] t119699 = true := by
  decide +kernel
def t119698 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119698_ok : checkTreeNode 12 85 12 [1,2,0,9,5,0,7,8,0,6,4] [11] [] t119698 = true := by
  decide +kernel
def t119697 : CertTree := (.conflictDup 4 7 7 9)
theorem t119697_ok : checkTreeNode 12 85 12 [1,2,0,0,5,8,7,9,11,6,4] [] [] t119697 = true := by
  decide +kernel
def t119696 : CertTree := (.conflictDup 3 5 6 8)
theorem t119696_ok : checkTreeNode 12 85 12 [1,2,0,11,5,8,7,9,0,6,4] [] [] t119696 = true := by
  decide +kernel
def t119695 : CertTree := (.conflictDup 1 3 4 6)
theorem t119695_ok : checkTreeNode 12 85 12 [1,2,11,0,5,8,7,9,0,6,4] [] [] t119695 = true := by
  decide +kernel
def t119694 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t119694_ok : checkTreeNode 12 85 12 [1,2,0,0,5,8,7,9,0,6,4] [11] [] t119694 = true := by
  decide +kernel
def t119693 : CertTree := (.branch false t158849 [(2,t158850),(7,t158851)])
theorem t119693_ok : checkTreeNode 12 85 12 [1,2,0,9,5,8,7,0,11,6,4] [] [] t119693 = true := by
  dsimp only [t119693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158849_ok,t158850_ok,t158851_ok]
  decide +kernel
def t119692 : CertTree := (.branch false t158846 [(2,t158847),(8,t158848)])
theorem t119692_ok : checkTreeNode 12 85 12 [1,2,0,9,5,8,7,11,0,6,4] [] [] t119692 = true := by
  dsimp only [t119692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158846_ok,t158847_ok,t158848_ok]
  decide +kernel
def t119691 : CertTree := (.conflictDup 2 4 4 7)
theorem t119691_ok : checkTreeNode 12 85 12 [1,2,11,9,5,8,7,0,0,6,4] [] [] t119691 = true := by
  decide +kernel
def t119690 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119690_ok : checkTreeNode 12 85 12 [1,2,0,9,5,8,7,0,0,6,4] [11] [] t119690 = true := by
  decide +kernel
def t119689 : CertTree := (.branch false t158843 [(2,t158844),(5,t158845)])
theorem t119689_ok : checkTreeNode 12 85 12 [1,2,0,8,5,0,7,11,9,6,4] [] [] t119689 = true := by
  dsimp only [t119689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158843_ok,t158844_ok,t158845_ok]
  decide +kernel
def t119688 : CertTree := (.branch false t158840 [(2,t158841),(7,t158842)])
theorem t119688_ok : checkTreeNode 12 85 12 [1,2,0,8,5,11,7,0,9,6,4] [] [] t119688 = true := by
  dsimp only [t119688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158840_ok,t158841_ok,t158842_ok]
  decide +kernel
def t119687 : CertTree := (.conflictDup 2 4 8 11)
theorem t119687_ok : checkTreeNode 12 85 12 [1,2,11,8,5,0,7,0,9,6,4] [] [] t119687 = true := by
  decide +kernel
def t119686 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t119686_ok : checkTreeNode 12 85 12 [1,2,0,8,5,0,7,0,9,6,4] [11] [] t119686 = true := by
  decide +kernel
def t119685 : CertTree := (.branch false t158837 [(2,t158838),(5,t158839)])
theorem t119685_ok : checkTreeNode 12 85 12 [1,2,0,8,5,0,7,9,11,6,4] [] [] t119685 = true := by
  dsimp only [t119685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158837_ok,t158838_ok,t158839_ok]
  decide +kernel
def t119684 : CertTree := (.conflictDup 4 6 6 8)
theorem t119684_ok : checkTreeNode 12 85 12 [1,2,0,8,5,11,7,9,0,6,4] [] [] t119684 = true := by
  decide +kernel
def t119683 : CertTree := (.conflictDup 1 3 3 5)
theorem t119683_ok : checkTreeNode 12 85 12 [1,2,11,8,5,0,7,9,0,6,4] [] [] t119683 = true := by
  decide +kernel
def t119682 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t119682_ok : checkTreeNode 12 85 12 [1,2,0,8,5,0,7,9,0,6,4] [11] [] t119682 = true := by
  decide +kernel
def t119681 : CertTree := (.conflictDup 4 7 8 11)
theorem t119681_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,7,0,11,6,4] [] [] t119681 = true := by
  decide +kernel
def t119680 : CertTree := (.branch false t158834 [(2,t158835),(8,t158836)])
theorem t119680_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,7,11,0,6,4] [] [] t119680 = true := by
  dsimp only [t119680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158834_ok,t158835_ok,t158836_ok]
  decide +kernel
def t119679 : CertTree := (.conflictDup 1 4 4 7)
theorem t119679_ok : checkTreeNode 12 85 12 [1,2,11,8,5,9,7,0,0,6,4] [] [] t119679 = true := by
  decide +kernel
def t119678 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t119678_ok : checkTreeNode 12 85 12 [1,2,0,8,5,9,7,0,0,6,4] [11] [] t119678 = true := by
  decide +kernel
def t82363 : CertTree := (.branch false t119837 [(2,t119838),(4,t119839),(6,t119840)])
theorem t82363_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,0,9,8,6,4] [] [] t82363 = true := by
  dsimp only [t82363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119837_ok,t119838_ok,t119839_ok,t119840_ok]
  decide +kernel
def t82362 : CertTree := (.branch false t119833 [(2,t119834),(4,t119835),(6,t119836)])
theorem t82362_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,0,8,9,6,4] [] [] t82362 = true := by
  dsimp only [t82362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119833_ok,t119834_ok,t119835_ok,t119836_ok]
  decide +kernel
def t82361 : CertTree := (.branch false t119829 [(2,t119830),(4,t119831),(8,t119832)])
theorem t82361_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,9,8,0,6,4] [] [] t82361 = true := by
  dsimp only [t82361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119829_ok,t119830_ok,t119831_ok,t119832_ok]
  decide +kernel
def t82360 : CertTree := (.branch false t119825 [(2,t119826),(6,t119827),(8,t119828)])
theorem t82360_ok : checkTreeNode 12 85 11 [1,2,0,7,9,5,0,8,0,6,4] [] [] t82360 = true := by
  dsimp only [t82360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119825_ok,t119826_ok,t119827_ok,t119828_ok]
  decide +kernel
def t82359 : CertTree := (.branch false t119821 [(2,t119822),(4,t119823),(7,t119824)])
theorem t82359_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,8,0,9,6,4] [] [] t82359 = true := by
  dsimp only [t82359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119821_ok,t119822_ok,t119823_ok,t119824_ok]
  decide +kernel
def t82358 : CertTree := (.branch false t119817 [(2,t119818),(4,t119819),(8,t119820)])
theorem t82358_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,8,9,0,6,4] [] [] t82358 = true := by
  dsimp only [t82358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119817_ok,t119818_ok,t119819_ok,t119820_ok]
  decide +kernel
def t82357 : CertTree := (.branch false t119813 [(2,t119814),(7,t119815),(8,t119816)])
theorem t82357_ok : checkTreeNode 12 85 11 [1,2,0,7,9,5,8,0,0,6,4] [] [] t82357 = true := by
  dsimp only [t82357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119813_ok,t119814_ok,t119815_ok,t119816_ok]
  decide +kernel
def t82356 : CertTree := (.branch false t119809 [(2,t119810),(6,t119811),(8,t119812)])
theorem t82356_ok : checkTreeNode 12 85 11 [1,2,0,7,8,5,0,9,0,6,4] [] [] t82356 = true := by
  dsimp only [t82356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119809_ok,t119810_ok,t119811_ok,t119812_ok]
  decide +kernel
def t82355 : CertTree := (.branch false t119805 [(2,t119806),(7,t119807),(8,t119808)])
theorem t82355_ok : checkTreeNode 12 85 11 [1,2,0,7,8,5,9,0,0,6,4] [] [] t82355 = true := by
  dsimp only [t82355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119805_ok,t119806_ok,t119807_ok,t119808_ok]
  decide +kernel
def t82028 : CertTree := (.branch false t119754 [(2,t119755),(3,t119756),(6,t119757)])
theorem t82028_ok : checkTreeNode 12 85 11 [1,2,0,0,5,9,0,8,7,6,4] [] [] t82028 = true := by
  dsimp only [t82028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119754_ok,t119755_ok,t119756_ok,t119757_ok]
  decide +kernel
def t82027 : CertTree := (.branch false t119750 [(2,t119751),(5,t119752),(6,t119753)])
theorem t82027_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,0,8,7,6,4] [] [] t82027 = true := by
  dsimp only [t82027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119750_ok,t119751_ok,t119752_ok,t119753_ok]
  decide +kernel
def t82026 : CertTree := (.branch false t119746 [(2,t119747),(5,t119748),(7,t119749)])
theorem t82026_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,8,0,7,6,4] [] [] t82026 = true := by
  dsimp only [t82026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119746_ok,t119747_ok,t119748_ok,t119749_ok]
  decide +kernel
def t82025 : CertTree := (.branch false t119742 [(2,t119743),(3,t119744),(5,t119745)])
theorem t82025_ok : checkTreeNode 12 85 11 [1,2,0,0,5,0,9,7,8,6,4] [] [] t82025 = true := by
  dsimp only [t82025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119742_ok,t119743_ok,t119744_ok,t119745_ok]
  decide +kernel
def t82024 : CertTree := (.branch false t119738 [(2,t119739),(3,t119740),(8,t119741)])
theorem t82024_ok : checkTreeNode 12 85 11 [1,2,0,0,5,9,8,7,0,6,4] [] [] t82024 = true := by
  dsimp only [t82024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119738_ok,t119739_ok,t119740_ok,t119741_ok]
  decide +kernel
def t82023 : CertTree := (.branch false t119734 [(2,t119735),(5,t119736),(8,t119737)])
theorem t82023_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,8,7,0,6,4] [] [] t82023 = true := by
  dsimp only [t82023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119734_ok,t119735_ok,t119736_ok,t119737_ok]
  decide +kernel
def t82022 : CertTree := (.branch false t119730 [(2,t119731),(3,t119732),(6,t119733)])
theorem t82022_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,0,7,9,6,4] [] [] t82022 = true := by
  dsimp only [t82022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119730_ok,t119731_ok,t119732_ok,t119733_ok]
  decide +kernel
def t82021 : CertTree := (.branch false t119726 [(2,t119727),(3,t119728),(8,t119729)])
theorem t82021_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,9,7,0,6,4] [] [] t82021 = true := by
  dsimp only [t82021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119726_ok,t119727_ok,t119728_ok,t119729_ok]
  decide +kernel
def t82020 : CertTree := (.branch false t119722 [(2,t119723),(6,t119724),(8,t119725)])
theorem t82020_ok : checkTreeNode 12 85 11 [1,2,0,9,5,8,0,7,0,6,4] [] [] t82020 = true := by
  dsimp only [t82020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119722_ok,t119723_ok,t119724_ok,t119725_ok]
  decide +kernel
def t82019 : CertTree := (.branch false t119718 [(2,t119719),(5,t119720),(6,t119721)])
theorem t82019_ok : checkTreeNode 12 85 11 [1,2,0,8,5,0,0,7,9,6,4] [] [] t82019 = true := by
  dsimp only [t82019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119718_ok,t119719_ok,t119720_ok,t119721_ok]
  decide +kernel
def t82018 : CertTree := (.branch false t119714 [(2,t119715),(5,t119716),(8,t119717)])
theorem t82018_ok : checkTreeNode 12 85 11 [1,2,0,8,5,0,9,7,0,6,4] [] [] t82018 = true := by
  dsimp only [t82018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119714_ok,t119715_ok,t119716_ok,t119717_ok]
  decide +kernel
def t82017 : CertTree := (.branch false t119710 [(2,t119711),(6,t119712),(8,t119713)])
theorem t82017_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,0,7,0,6,4] [] [] t82017 = true := by
  dsimp only [t82017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119710_ok,t119711_ok,t119712_ok,t119713_ok]
  decide +kernel
def t82016 : CertTree := (.branch false t119706 [(2,t119707),(3,t119708),(5,t119709)])
theorem t82016_ok : checkTreeNode 12 85 11 [1,2,0,0,5,0,7,9,8,6,4] [] [] t82016 = true := by
  dsimp only [t82016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119706_ok,t119707_ok,t119708_ok,t119709_ok]
  decide +kernel
def t82015 : CertTree := (.branch false t119702 [(2,t119703),(3,t119704),(8,t119705)])
theorem t82015_ok : checkTreeNode 12 85 11 [1,2,0,0,5,9,7,8,0,6,4] [] [] t82015 = true := by
  dsimp only [t82015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119702_ok,t119703_ok,t119704_ok,t119705_ok]
  decide +kernel
def t82014 : CertTree := (.branch false t119698 [(2,t119699),(5,t119700),(8,t119701)])
theorem t82014_ok : checkTreeNode 12 85 11 [1,2,0,9,5,0,7,8,0,6,4] [] [] t82014 = true := by
  dsimp only [t82014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119698_ok,t119699_ok,t119700_ok,t119701_ok]
  decide +kernel
def t82013 : CertTree := (.branch false t119694 [(2,t119695),(3,t119696),(8,t119697)])
theorem t82013_ok : checkTreeNode 12 85 11 [1,2,0,0,5,8,7,9,0,6,4] [] [] t82013 = true := by
  dsimp only [t82013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119694_ok,t119695_ok,t119696_ok,t119697_ok]
  decide +kernel
def t82012 : CertTree := (.branch false t119690 [(2,t119691),(7,t119692),(8,t119693)])
theorem t82012_ok : checkTreeNode 12 85 11 [1,2,0,9,5,8,7,0,0,6,4] [] [] t82012 = true := by
  dsimp only [t82012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119690_ok,t119691_ok,t119692_ok,t119693_ok]
  decide +kernel
def t82011 : CertTree := (.branch false t119686 [(2,t119687),(5,t119688),(7,t119689)])
theorem t82011_ok : checkTreeNode 12 85 11 [1,2,0,8,5,0,7,0,9,6,4] [] [] t82011 = true := by
  dsimp only [t82011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119686_ok,t119687_ok,t119688_ok,t119689_ok]
  decide +kernel
def t82010 : CertTree := (.branch false t119682 [(2,t119683),(5,t119684),(8,t119685)])
theorem t82010_ok : checkTreeNode 12 85 11 [1,2,0,8,5,0,7,9,0,6,4] [] [] t82010 = true := by
  dsimp only [t82010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119682_ok,t119683_ok,t119684_ok,t119685_ok]
  decide +kernel
def t82009 : CertTree := (.branch false t119678 [(2,t119679),(7,t119680),(8,t119681)])
theorem t82009_ok : checkTreeNode 12 85 11 [1,2,0,8,5,9,7,0,0,6,4] [] [] t82009 = true := by
  dsimp only [t82009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119678_ok,t119679_ok,t119680_ok,t119681_ok]
  decide +kernel
def t46575 : CertTree := (.advance 9 11 t82363)
theorem t46575_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,9,8,6,4] [] [] t46575 = true := by
  dsimp only [t46575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82363_ok]
  decide +kernel
def t46574 : CertTree := (.conflictDup 5 7 8 10)
theorem t46574_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,9,0,8,6,4] [] [] t46574 = true := by
  decide +kernel
def t46573 : CertTree := (.conflictDup 4 6 8 10)
theorem t46573_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,0,0,8,6,4] [] [] t46573 = true := by
  decide +kernel
def t46572 : CertTree := (.conflictDup 1 4 8 11)
theorem t46572_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,0,0,8,6,4] [] [] t46572 = true := by
  decide +kernel
def t46571 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t46571_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,0,8,6,4] [9] [] t46571 = true := by
  decide +kernel
def t46570 : CertTree := (.advance 9 11 t82362)
theorem t46570_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,8,9,6,4] [] [] t46570 = true := by
  dsimp only [t46570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82362_ok]
  decide +kernel
def t46569 : CertTree := (.advance 9 11 t82361)
theorem t46569_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,9,8,0,6,4] [] [] t46569 = true := by
  dsimp only [t46569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82361_ok]
  decide +kernel
def t46568 : CertTree := (.advance 9 11 t82360)
theorem t46568_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,0,8,0,6,4] [] [] t46568 = true := by
  dsimp only [t46568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82360_ok]
  decide +kernel
def t46567 : CertTree := (.dual 3 [(1,p 0x1694911ce61a2948)] [])
theorem t46567_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,0,8,0,6,4] [] [] t46567 = true := by
  decide +kernel
def t46566 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t46566_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,8,0,6,4] [9] [] t46566 = true := by
  decide +kernel
def t46565 : CertTree := (.advance 9 11 t82359)
theorem t46565_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,8,0,9,6,4] [] [] t46565 = true := by
  dsimp only [t46565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82359_ok]
  decide +kernel
def t46564 : CertTree := (.advance 9 11 t82358)
theorem t46564_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,8,9,0,6,4] [] [] t46564 = true := by
  dsimp only [t46564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82358_ok]
  decide +kernel
def t46563 : CertTree := (.advance 9 11 t82357)
theorem t46563_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,8,0,0,6,4] [] [] t46563 = true := by
  dsimp only [t46563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82357_ok]
  decide +kernel
def t46562 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t46562_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,8,0,0,6,4] [] [] t46562 = true := by
  decide +kernel
def t46561 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t46561_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,8,0,0,6,4] [9] [] t46561 = true := by
  decide +kernel
def t46560 : CertTree := (.conflictDup 3 5 8 10)
theorem t46560_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,0,0,9,6,4] [] [] t46560 = true := by
  decide +kernel
def t46559 : CertTree := (.advance 9 11 t82356)
theorem t46559_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,0,9,0,6,4] [] [] t46559 = true := by
  dsimp only [t46559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82356_ok]
  decide +kernel
def t46558 : CertTree := (.advance 9 11 t82355)
theorem t46558_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,9,0,0,6,4] [] [] t46558 = true := by
  dsimp only [t46558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82355_ok]
  decide +kernel
def t46557 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t46557_ok : checkTreeNode 12 85 10 [1,2,9,7,8,5,0,0,0,6,4] [] [] t46557 = true := by
  decide +kernel
def t46556 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t46556_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,0,0,0,6,4] [9] [] t46556 = true := by
  decide +kernel
def t46248 : CertTree := (.conflictDup 6 8 8 11)
theorem t46248_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,9,8,7,6,4] [] [] t46248 = true := by
  decide +kernel
def t46247 : CertTree := (.advance 9 11 t82028)
theorem t46247_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,0,8,7,6,4] [] [] t46247 = true := by
  dsimp only [t46247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82028_ok]
  decide +kernel
def t46246 : CertTree := (.advance 9 11 t82027)
theorem t46246_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,0,8,7,6,4] [] [] t46246 = true := by
  dsimp only [t46246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82027_ok]
  decide +kernel
def t46245 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t46245_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,0,8,7,6,4] [] [] t46245 = true := by
  decide +kernel
def t46244 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t46244_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,0,8,7,6,4] [9] [] t46244 = true := by
  decide +kernel
def t46243 : CertTree := (.conflictDup 6 8 8 11)
theorem t46243_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,9,7,6,4] [] [] t46243 = true := by
  decide +kernel
def t46242 : CertTree := (.conflictDup 5 7 8 11)
theorem t46242_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,8,0,7,6,4] [] [] t46242 = true := by
  decide +kernel
def t46241 : CertTree := (.advance 9 11 t82026)
theorem t46241_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,8,0,7,6,4] [] [] t46241 = true := by
  dsimp only [t46241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82026_ok]
  decide +kernel
def t46240 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t46240_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,8,0,7,6,4] [] [] t46240 = true := by
  decide +kernel
def t46239 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t46239_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,0,7,6,4] [9] [] t46239 = true := by
  decide +kernel
def t46238 : CertTree := (.advance 9 11 t82025)
theorem t46238_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,9,7,8,6,4] [] [] t46238 = true := by
  dsimp only [t46238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82025_ok]
  decide +kernel
def t46237 : CertTree := (.conflictDup 4 6 8 10)
theorem t46237_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,0,7,8,6,4] [] [] t46237 = true := by
  decide +kernel
def t46236 : CertTree := (.conflictDup 3 5 8 10)
theorem t46236_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,0,7,8,6,4] [] [] t46236 = true := by
  decide +kernel
def t46235 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t46235_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,0,7,8,6,4] [] [] t46235 = true := by
  decide +kernel
def t46234 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t46234_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,0,7,8,6,4] [9] [] t46234 = true := by
  decide +kernel
def t46233 : CertTree := (.conflictDup 6 8 8 10)
theorem t46233_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,7,9,6,4] [] [] t46233 = true := by
  decide +kernel
def t46232 : CertTree := (.advance 9 11 t82024)
theorem t46232_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,8,7,0,6,4] [] [] t46232 = true := by
  dsimp only [t46232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82024_ok]
  decide +kernel
def t46231 : CertTree := (.advance 9 11 t82023)
theorem t46231_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,8,7,0,6,4] [] [] t46231 = true := by
  dsimp only [t46231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82023_ok]
  decide +kernel
def t46230 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t46230_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,8,7,0,6,4] [] [] t46230 = true := by
  decide +kernel
def t46229 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t46229_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,8,7,0,6,4] [9] [] t46229 = true := by
  decide +kernel
def t46228 : CertTree := (.advance 9 11 t82022)
theorem t46228_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,0,7,9,6,4] [] [] t46228 = true := by
  dsimp only [t46228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82022_ok]
  decide +kernel
def t46227 : CertTree := (.advance 9 11 t82021)
theorem t46227_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,9,7,0,6,4] [] [] t46227 = true := by
  dsimp only [t46227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82021_ok]
  decide +kernel
def t46226 : CertTree := (.advance 9 11 t82020)
theorem t46226_ok : checkTreeNode 12 85 10 [1,2,0,9,5,8,0,7,0,6,4] [] [] t46226 = true := by
  dsimp only [t46226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82020_ok]
  decide +kernel
def t46225 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t46225_ok : checkTreeNode 12 85 10 [1,2,9,0,5,8,0,7,0,6,4] [] [] t46225 = true := by
  decide +kernel
def t46224 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t46224_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,0,7,0,6,4] [9] [] t46224 = true := by
  decide +kernel
def t46223 : CertTree := (.advance 9 11 t82019)
theorem t46223_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,0,7,9,6,4] [] [] t46223 = true := by
  dsimp only [t46223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82019_ok]
  decide +kernel
def t46222 : CertTree := (.advance 9 11 t82018)
theorem t46222_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,9,7,0,6,4] [] [] t46222 = true := by
  dsimp only [t46222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82018_ok]
  decide +kernel
def t46221 : CertTree := (.advance 9 11 t82017)
theorem t46221_ok : checkTreeNode 12 85 10 [1,2,0,8,5,9,0,7,0,6,4] [] [] t46221 = true := by
  dsimp only [t46221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82017_ok]
  decide +kernel
def t46220 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t46220_ok : checkTreeNode 12 85 10 [1,2,9,8,5,0,0,7,0,6,4] [] [] t46220 = true := by
  decide +kernel
def t46219 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t46219_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,0,7,0,6,4] [9] [] t46219 = true := by
  decide +kernel
def t46218 : CertTree := (.advance 9 11 t82016)
theorem t46218_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,7,9,8,6,4] [] [] t46218 = true := by
  dsimp only [t46218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82016_ok]
  decide +kernel
def t46217 : CertTree := (.conflictDup 4 6 8 10)
theorem t46217_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,7,0,8,6,4] [] [] t46217 = true := by
  decide +kernel
def t46216 : CertTree := (.conflictDup 3 5 8 10)
theorem t46216_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,7,0,8,6,4] [] [] t46216 = true := by
  decide +kernel
def t46215 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t46215_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,7,0,8,6,4] [] [] t46215 = true := by
  decide +kernel
def t46214 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t46214_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,7,0,8,6,4] [9] [] t46214 = true := by
  decide +kernel
def t46213 : CertTree := (.conflictDup 6 8 8 10)
theorem t46213_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,7,8,9,6,4] [] [] t46213 = true := by
  decide +kernel
def t46212 : CertTree := (.advance 9 11 t82015)
theorem t46212_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,7,8,0,6,4] [] [] t46212 = true := by
  dsimp only [t46212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82015_ok]
  decide +kernel
def t46211 : CertTree := (.advance 9 11 t82014)
theorem t46211_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,7,8,0,6,4] [] [] t46211 = true := by
  dsimp only [t46211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82014_ok]
  decide +kernel
def t46210 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t46210_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,7,8,0,6,4] [] [] t46210 = true := by
  decide +kernel
def t46209 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t46209_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,7,8,0,6,4] [9] [] t46209 = true := by
  decide +kernel
def t46208 : CertTree := (.conflictDup 5 7 8 10)
theorem t46208_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,7,0,9,6,4] [] [] t46208 = true := by
  decide +kernel
def t46207 : CertTree := (.advance 9 11 t82013)
theorem t46207_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,7,9,0,6,4] [] [] t46207 = true := by
  dsimp only [t46207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82013_ok]
  decide +kernel
def t46206 : CertTree := (.advance 9 11 t82012)
theorem t46206_ok : checkTreeNode 12 85 10 [1,2,0,9,5,8,7,0,0,6,4] [] [] t46206 = true := by
  dsimp only [t46206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82012_ok]
  decide +kernel
def t46205 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t46205_ok : checkTreeNode 12 85 10 [1,2,9,0,5,8,7,0,0,6,4] [] [] t46205 = true := by
  decide +kernel
def t46204 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t46204_ok : checkTreeNode 12 85 10 [1,2,0,0,5,8,7,0,0,6,4] [9] [] t46204 = true := by
  decide +kernel
def t46203 : CertTree := (.advance 9 11 t82011)
theorem t46203_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,7,0,9,6,4] [] [] t46203 = true := by
  dsimp only [t46203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82011_ok]
  decide +kernel
def t46202 : CertTree := (.advance 9 11 t82010)
theorem t46202_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,7,9,0,6,4] [] [] t46202 = true := by
  dsimp only [t46202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82010_ok]
  decide +kernel
def t46201 : CertTree := (.advance 9 11 t82009)
theorem t46201_ok : checkTreeNode 12 85 10 [1,2,0,8,5,9,7,0,0,6,4] [] [] t46201 = true := by
  dsimp only [t46201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82009_ok]
  decide +kernel
def t46200 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t46200_ok : checkTreeNode 12 85 10 [1,2,9,8,5,0,7,0,0,6,4] [] [] t46200 = true := by
  decide +kernel
def t46199 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t46199_ok : checkTreeNode 12 85 10 [1,2,0,8,5,0,7,0,0,6,4] [9] [] t46199 = true := by
  decide +kernel
def t23666 : CertTree := (.branch false t46571 [(2,t46572),(4,t46573),(6,t46574),(7,t46575)])
theorem t23666_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,0,8,6,4] [] [] t23666 = true := by
  dsimp only [t23666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46571_ok,t46572_ok,t46573_ok,t46574_ok,t46575_ok]
  decide +kernel
def t23665 : CertTree := (.branch false t46566 [(2,t46567),(4,t46568),(6,t46569),(8,t46570)])
theorem t23665_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,8,0,6,4] [] [] t23665 = true := by
  dsimp only [t23665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46566_ok,t46567_ok,t46568_ok,t46569_ok,t46570_ok]
  decide +kernel
def t23664 : CertTree := (.branch false t46561 [(2,t46562),(4,t46563),(7,t46564),(8,t46565)])
theorem t23664_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,8,0,0,6,4] [] [] t23664 = true := by
  dsimp only [t23664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46561_ok,t46562_ok,t46563_ok,t46564_ok,t46565_ok]
  decide +kernel
def t23663 : CertTree := (.branch false t46556 [(2,t46557),(6,t46558),(7,t46559),(8,t46560)])
theorem t23663_ok : checkTreeNode 12 85 9 [1,2,0,7,8,5,0,0,0,6,4] [] [] t23663 = true := by
  dsimp only [t23663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46556_ok,t46557_ok,t46558_ok,t46559_ok,t46560_ok]
  decide +kernel
def t23662 : CertTree := (.conflictDup 1 3 9 11)
theorem t23662_ok : checkTreeNode 12 85 9 [1,2,8,7,0,5,0,0,0,6,4] [] [] t23662 = true := by
  decide +kernel
def t23661 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t23661_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,0,0,6,4] [8] [] t23661 = true := by
  decide +kernel
def t23510 : CertTree := (.branch false t46244 [(2,t46245),(3,t46246),(5,t46247),(6,t46248)])
theorem t23510_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,8,7,6,4] [] [] t23510 = true := by
  dsimp only [t23510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46244_ok,t46245_ok,t46246_ok,t46247_ok,t46248_ok]
  decide +kernel
def t23509 : CertTree := (.branch false t46239 [(2,t46240),(3,t46241),(5,t46242),(7,t46243)])
theorem t23509_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,8,0,7,6,4] [] [] t23509 = true := by
  dsimp only [t23509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46239_ok,t46240_ok,t46241_ok,t46242_ok,t46243_ok]
  decide +kernel
def t23508 : CertTree := (.conflictDup 4 6 8 10)
theorem t23508_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,0,0,7,6,4] [] [] t23508 = true := by
  decide +kernel
def t23507 : CertTree := (.conflictDup 3 5 8 10)
theorem t23507_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,0,0,7,6,4] [] [] t23507 = true := by
  decide +kernel
def t23506 : CertTree := (.conflictDup 1 3 9 11)
theorem t23506_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,0,0,7,6,4] [] [] t23506 = true := by
  decide +kernel
def t23505 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t23505_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,0,7,6,4] [8] [] t23505 = true := by
  decide +kernel
def t23504 : CertTree := (.branch false t46234 [(2,t46235),(3,t46236),(5,t46237),(6,t46238)])
theorem t23504_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,7,8,6,4] [] [] t23504 = true := by
  dsimp only [t23504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46234_ok,t46235_ok,t46236_ok,t46237_ok,t46238_ok]
  decide +kernel
def t23503 : CertTree := (.branch false t46229 [(2,t46230),(3,t46231),(5,t46232),(8,t46233)])
theorem t23503_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,8,7,0,6,4] [] [] t23503 = true := by
  dsimp only [t23503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46229_ok,t46230_ok,t46231_ok,t46232_ok,t46233_ok]
  decide +kernel
def t23502 : CertTree := (.branch false t46224 [(2,t46225),(3,t46226),(6,t46227),(8,t46228)])
theorem t23502_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,0,7,0,6,4] [] [] t23502 = true := by
  dsimp only [t23502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46224_ok,t46225_ok,t46226_ok,t46227_ok,t46228_ok]
  decide +kernel
def t23501 : CertTree := (.branch false t46219 [(2,t46220),(5,t46221),(6,t46222),(8,t46223)])
theorem t23501_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,0,7,0,6,4] [] [] t23501 = true := by
  dsimp only [t23501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46219_ok,t46220_ok,t46221_ok,t46222_ok,t46223_ok]
  decide +kernel
def t23500 : CertTree := (.conflictDup 1 3 9 11)
theorem t23500_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,0,7,0,6,4] [] [] t23500 = true := by
  decide +kernel
def t23499 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t23499_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,0,7,0,6,4] [8] [] t23499 = true := by
  decide +kernel
def t23498 : CertTree := (.branch false t46214 [(2,t46215),(3,t46216),(5,t46217),(7,t46218)])
theorem t23498_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,0,8,6,4] [] [] t23498 = true := by
  dsimp only [t23498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46214_ok,t46215_ok,t46216_ok,t46217_ok,t46218_ok]
  decide +kernel
def t23497 : CertTree := (.branch false t46209 [(2,t46210),(3,t46211),(5,t46212),(8,t46213)])
theorem t23497_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,8,0,6,4] [] [] t23497 = true := by
  dsimp only [t23497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46209_ok,t46210_ok,t46211_ok,t46212_ok,t46213_ok]
  decide +kernel
def t23496 : CertTree := (.branch false t46204 [(2,t46205),(3,t46206),(7,t46207),(8,t46208)])
theorem t23496_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,7,0,0,6,4] [] [] t23496 = true := by
  dsimp only [t23496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46204_ok,t46205_ok,t46206_ok,t46207_ok,t46208_ok]
  decide +kernel
def t23495 : CertTree := (.branch false t46199 [(2,t46200),(5,t46201),(7,t46202),(8,t46203)])
theorem t23495_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,7,0,0,6,4] [] [] t23495 = true := by
  dsimp only [t23495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46199_ok,t46200_ok,t46201_ok,t46202_ok,t46203_ok]
  decide +kernel
def t23494 : CertTree := (.conflictDup 1 3 9 11)
theorem t23494_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,7,0,0,6,4] [] [] t23494 = true := by
  decide +kernel
def t23493 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t23493_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,7,0,0,6,4] [8] [] t23493 = true := by
  decide +kernel
def t11332 : CertTree := (.branch false t23661 [(2,t23662),(4,t23663),(6,t23664),(7,t23665),(8,t23666)])
theorem t11332_ok : checkTreeNode 12 85 8 [1,2,0,7,0,5,0,0,0,6,4] [] [] t11332 = true := by
  dsimp only [t11332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23661_ok,t23662_ok,t23663_ok,t23664_ok,t23665_ok,t23666_ok]
  decide +kernel
def t11331 : CertTree := (.conflictDup 0 3 9 11)
theorem t11331_ok : checkTreeNode 12 85 8 [1,2,7,0,0,5,0,0,0,6,4] [] [] t11331 = true := by
  decide +kernel
def t11330 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t11330_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,0,0,6,4] [7] [] t11330 = true := by
  decide +kernel
def t11294 : CertTree := (.branch false t23505 [(2,t23506),(3,t23507),(5,t23508),(6,t23509),(7,t23510)])
theorem t11294_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,0,7,6,4] [] [] t11294 = true := by
  dsimp only [t11294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23505_ok,t23506_ok,t23507_ok,t23508_ok,t23509_ok,t23510_ok]
  decide +kernel
def t11293 : CertTree := (.branch false t23499 [(2,t23500),(3,t23501),(5,t23502),(6,t23503),(8,t23504)])
theorem t11293_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,0,7,0,6,4] [] [] t11293 = true := by
  dsimp only [t11293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23499_ok,t23500_ok,t23501_ok,t23502_ok,t23503_ok,t23504_ok]
  decide +kernel
def t11292 : CertTree := (.branch false t23493 [(2,t23494),(3,t23495),(5,t23496),(7,t23497),(8,t23498)])
theorem t11292_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,7,0,0,6,4] [] [] t11292 = true := by
  dsimp only [t11292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23493_ok,t23494_ok,t23495_ok,t23496_ok,t23497_ok,t23498_ok]
  decide +kernel
end Pure12L85
