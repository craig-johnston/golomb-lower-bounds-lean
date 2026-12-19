import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210812 : CertTree := (.conflictDup 0 3 8 11)
theorem t210812_ok : checkTreeNode 12 85 17 [2,1,16,11,6,7,8,12,10,4,5] [] [] t210812 = true := by
  decide +kernel
def t210811 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210811_ok : checkTreeNode 12 85 17 [2,1,0,11,6,7,8,12,10,4,5] [16] [] t210811 = true := by
  decide +kernel
def t210810 : CertTree := (.conflictDup 0 5 7 11)
theorem t210810_ok : checkTreeNode 12 85 17 [2,1,16,7,6,8,10,12,11,4,5] [] [] t210810 = true := by
  decide +kernel
def t210809 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210809_ok : checkTreeNode 12 85 17 [2,1,0,7,6,8,10,12,11,4,5] [16] [] t210809 = true := by
  decide +kernel
def t209939 : CertTree := (.branch false t210811 [(2,t210812)])
theorem t209939_ok : checkTreeNode 12 85 16 [2,1,0,11,6,7,8,12,10,4,5] [] [] t209939 = true := by
  dsimp only [t209939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210811_ok,t210812_ok]
  decide +kernel
def t209938 : CertTree := (.conflictDup 0 5 7 11)
theorem t209938_ok : checkTreeNode 12 85 16 [2,1,15,7,6,10,11,14,8,4,5] [] [] t209938 = true := by
  decide +kernel
def t209937 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209937_ok : checkTreeNode 12 85 16 [2,1,0,7,6,10,11,14,8,4,5] [15] [] t209937 = true := by
  decide +kernel
def t209936 : CertTree := (.conflictDup 2 4 7 10)
theorem t209936_ok : checkTreeNode 12 85 16 [2,1,15,7,6,11,12,8,10,4,5] [] [] t209936 = true := by
  decide +kernel
def t209935 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209935_ok : checkTreeNode 12 85 16 [2,1,0,7,6,11,12,8,10,4,5] [15] [] t209935 = true := by
  decide +kernel
def t209934 : CertTree := (.branch false t210809 [(2,t210810)])
theorem t209934_ok : checkTreeNode 12 85 16 [2,1,0,7,6,8,10,12,11,4,5] [] [] t209934 = true := by
  dsimp only [t209934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210809_ok,t210810_ok]
  decide +kernel
def t207060 : CertTree := (.advance 5 7 t209939)
theorem t207060_ok : checkTreeNode 12 85 15 [2,1,0,11,6,7,8,12,10,4,5] [] [] t207060 = true := by
  dsimp only [t207060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209939_ok]
  decide +kernel
def t207059 : CertTree := (.branch false t209937 [(2,t209938)])
theorem t207059_ok : checkTreeNode 12 85 15 [2,1,0,7,6,10,11,14,8,4,5] [] [] t207059 = true := by
  dsimp only [t207059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209937_ok,t209938_ok]
  decide +kernel
def t207058 : CertTree := (.conflictDup 0 3 8 11)
theorem t207058_ok : checkTreeNode 12 85 15 [2,1,14,7,6,10,11,0,8,4,5] [] [] t207058 = true := by
  decide +kernel
def t207057 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207057_ok : checkTreeNode 12 85 15 [2,1,0,7,6,10,11,0,8,4,5] [14] [] t207057 = true := by
  decide +kernel
def t207056 : CertTree := (.branch false t209935 [(2,t209936)])
theorem t207056_ok : checkTreeNode 12 85 15 [2,1,0,7,6,11,12,8,10,4,5] [] [] t207056 = true := by
  dsimp only [t207056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209935_ok,t209936_ok]
  decide +kernel
def t207055 : CertTree := (.conflictDup 2 4 8 11)
theorem t207055_ok : checkTreeNode 12 85 15 [2,1,14,7,6,11,8,10,12,4,5] [] [] t207055 = true := by
  decide +kernel
def t207054 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207054_ok : checkTreeNode 12 85 15 [2,1,0,7,6,11,8,10,12,4,5] [14] [] t207054 = true := by
  decide +kernel
def t207053 : CertTree := (.advance 8 10 t209934)
theorem t207053_ok : checkTreeNode 12 85 15 [2,1,0,7,6,8,10,12,11,4,5] [] [] t207053 = true := by
  dsimp only [t207053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209934_ok]
  decide +kernel
def t198679 : CertTree := (.conflictDup 4 6 7 9)
theorem t198679_ok : checkTreeNode 12 85 14 [2,1,0,10,6,13,7,11,8,4,5] [] [] t198679 = true := by
  decide +kernel
def t198678 : CertTree := (.conflictDup 2 4 7 10)
theorem t198678_ok : checkTreeNode 12 85 14 [2,1,13,10,6,0,7,11,8,4,5] [] [] t198678 = true := by
  decide +kernel
def t198677 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198677_ok : checkTreeNode 12 85 14 [2,1,0,10,6,0,7,11,8,4,5] [13] [] t198677 = true := by
  decide +kernel
def t198676 : CertTree := (.advance 8 10 t207060)
theorem t198676_ok : checkTreeNode 12 85 14 [2,1,0,11,6,7,8,12,10,4,5] [] [] t198676 = true := by
  dsimp only [t198676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207060_ok]
  decide +kernel
def t198675 : CertTree := (.branch false t207057 [(2,t207058),(7,t207059)])
theorem t198675_ok : checkTreeNode 12 85 14 [2,1,0,7,6,10,11,0,8,4,5] [] [] t198675 = true := by
  dsimp only [t198675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207057_ok,t207058_ok,t207059_ok]
  decide +kernel
def t198674 : CertTree := (.advance 8 10 t207056)
theorem t198674_ok : checkTreeNode 12 85 14 [2,1,0,7,6,11,12,8,10,4,5] [] [] t198674 = true := by
  dsimp only [t198674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207056_ok]
  decide +kernel
def t198673 : CertTree := (.branch false t207054 [(2,t207055)])
theorem t198673_ok : checkTreeNode 12 85 14 [2,1,0,7,6,11,8,10,12,4,5] [] [] t198673 = true := by
  dsimp only [t198673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207054_ok,t207055_ok]
  decide +kernel
def t198672 : CertTree := (.advance 4 6 t207053)
theorem t198672_ok : checkTreeNode 12 85 14 [2,1,0,7,6,8,10,12,11,4,5] [] [] t198672 = true := by
  dsimp only [t198672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207053_ok]
  decide +kernel
def t198671 : CertTree := (.conflictDup 3 5 7 9)
theorem t198671_ok : checkTreeNode 12 85 14 [2,1,0,6,13,8,10,12,7,4,5] [] [] t198671 = true := by
  decide +kernel
def t198670 : CertTree := (.conflictDup 0 3 8 11)
theorem t198670_ok : checkTreeNode 12 85 14 [2,1,13,6,0,8,10,12,7,4,5] [] [] t198670 = true := by
  decide +kernel
def t198669 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198669_ok : checkTreeNode 12 85 14 [2,1,0,6,0,8,10,12,7,4,5] [13] [] t198669 = true := by
  decide +kernel
def t198668 : CertTree := (.conflictDup 4 6 7 9)
theorem t198668_ok : checkTreeNode 12 85 14 [2,1,0,6,8,12,10,13,7,4,5] [] [] t198668 = true := by
  decide +kernel
def t198667 : CertTree := (.conflictDup 0 3 8 11)
theorem t198667_ok : checkTreeNode 12 85 14 [2,1,13,6,8,12,10,0,7,4,5] [] [] t198667 = true := by
  decide +kernel
def t198666 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198666_ok : checkTreeNode 12 85 14 [2,1,0,6,8,12,10,0,7,4,5] [13] [] t198666 = true := by
  decide +kernel
def t179886 : CertTree := (.branch false t198677 [(2,t198678),(5,t198679)])
theorem t179886_ok : checkTreeNode 12 85 13 [2,1,0,10,6,0,7,11,8,4,5] [] [] t179886 = true := by
  dsimp only [t179886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198677_ok,t198678_ok,t198679_ok]
  decide +kernel
def t179885 : CertTree := (.conflictDup 5 7 8 11)
theorem t179885_ok : checkTreeNode 12 85 13 [2,1,0,11,6,12,7,8,10,4,5] [] [] t179885 = true := by
  decide +kernel
def t179884 : CertTree := (.conflictDup 2 5 6 10)
theorem t179884_ok : checkTreeNode 12 85 13 [2,1,12,11,6,0,7,8,10,4,5] [] [] t179884 = true := by
  decide +kernel
def t179883 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179883_ok : checkTreeNode 12 85 13 [2,1,0,11,6,0,7,8,10,4,5] [12] [] t179883 = true := by
  decide +kernel
def t179882 : CertTree := (.conflictDup 3 5 8 10)
theorem t179882_ok : checkTreeNode 12 85 13 [2,1,0,10,6,11,7,8,12,4,5] [] [] t179882 = true := by
  decide +kernel
def t179881 : CertTree := (.conflictDup 0 3 6 8)
theorem t179881_ok : checkTreeNode 12 85 13 [2,1,12,10,6,11,7,8,0,4,5] [] [] t179881 = true := by
  decide +kernel
def t179880 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179880_ok : checkTreeNode 12 85 13 [2,1,0,10,6,11,7,8,0,4,5] [12] [] t179880 = true := by
  decide +kernel
def t179879 : CertTree := (.conflictDup 4 7 8 11)
theorem t179879_ok : checkTreeNode 12 85 13 [2,1,0,10,6,8,7,11,12,4,5] [] [] t179879 = true := by
  decide +kernel
def t179878 : CertTree := (.conflictDup 0 3 5 7)
theorem t179878_ok : checkTreeNode 12 85 13 [2,1,12,10,6,8,7,11,0,4,5] [] [] t179878 = true := by
  decide +kernel
def t179877 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179877_ok : checkTreeNode 12 85 13 [2,1,0,10,6,8,7,11,0,4,5] [12] [] t179877 = true := by
  decide +kernel
def t179876 : CertTree := (.conflictDup 4 7 7 10)
theorem t179876_ok : checkTreeNode 12 85 13 [2,1,0,8,6,12,7,10,11,4,5] [] [] t179876 = true := by
  decide +kernel
def t179875 : CertTree := (.conflictDup 2 4 8 11)
theorem t179875_ok : checkTreeNode 12 85 13 [2,1,12,8,6,0,7,10,11,4,5] [] [] t179875 = true := by
  decide +kernel
def t179874 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179874_ok : checkTreeNode 12 85 13 [2,1,0,8,6,0,7,10,11,4,5] [12] [] t179874 = true := by
  decide +kernel
def t179873 : CertTree := (.conflictDup 4 7 7 9)
theorem t179873_ok : checkTreeNode 12 85 13 [2,1,0,8,6,10,7,12,11,4,5] [] [] t179873 = true := by
  decide +kernel
def t179872 : CertTree := (.conflictDup 2 4 8 11)
theorem t179872_ok : checkTreeNode 12 85 13 [2,1,12,8,6,10,7,0,11,4,5] [] [] t179872 = true := by
  decide +kernel
def t179871 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179871_ok : checkTreeNode 12 85 13 [2,1,0,8,6,10,7,0,11,4,5] [12] [] t179871 = true := by
  decide +kernel
def t179870 : CertTree := (.conflictDup 4 6 8 10)
theorem t179870_ok : checkTreeNode 12 85 13 [2,1,0,8,6,10,7,11,12,4,5] [] [] t179870 = true := by
  decide +kernel
def t179869 : CertTree := (.conflictDup 0 4 4 7)
theorem t179869_ok : checkTreeNode 12 85 13 [2,1,12,8,6,10,7,11,0,4,5] [] [] t179869 = true := by
  decide +kernel
def t179868 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179868_ok : checkTreeNode 12 85 13 [2,1,0,8,6,10,7,11,0,4,5] [12] [] t179868 = true := by
  decide +kernel
def t179867 : CertTree := (.conflictDup 5 7 8 11)
theorem t179867_ok : checkTreeNode 12 85 13 [2,1,0,11,6,7,12,8,10,4,5] [] [] t179867 = true := by
  decide +kernel
def t179866 : CertTree := (.conflictDup 1 3 4 6)
theorem t179866_ok : checkTreeNode 12 85 13 [2,1,12,11,6,7,0,8,10,4,5] [] [] t179866 = true := by
  decide +kernel
def t179865 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t179865_ok : checkTreeNode 12 85 13 [2,1,0,11,6,7,0,8,10,4,5] [12] [] t179865 = true := by
  decide +kernel
def t179864 : CertTree := (.conflictDup 3 5 8 10)
theorem t179864_ok : checkTreeNode 12 85 13 [2,1,0,10,6,7,11,8,12,4,5] [] [] t179864 = true := by
  decide +kernel
def t179863 : CertTree := (.conflictDup 1 3 4 6)
theorem t179863_ok : checkTreeNode 12 85 13 [2,1,12,10,6,7,11,8,0,4,5] [] [] t179863 = true := by
  decide +kernel
def t179862 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179862_ok : checkTreeNode 12 85 13 [2,1,0,10,6,7,11,8,0,4,5] [12] [] t179862 = true := by
  decide +kernel
def t179861 : CertTree := (.advance 4 6 t198676)
theorem t179861_ok : checkTreeNode 12 85 13 [2,1,0,11,6,7,8,12,10,4,5] [] [] t179861 = true := by
  dsimp only [t179861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198676_ok]
  decide +kernel
def t179860 : CertTree := (.conflictDup 0 3 5 7)
theorem t179860_ok : checkTreeNode 12 85 13 [2,1,12,11,6,7,8,0,10,4,5] [] [] t179860 = true := by
  decide +kernel
def t179859 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179859_ok : checkTreeNode 12 85 13 [2,1,0,11,6,7,8,0,10,4,5] [12] [] t179859 = true := by
  decide +kernel
def t179858 : CertTree := (.conflictDup 4 7 8 11)
theorem t179858_ok : checkTreeNode 12 85 13 [2,1,0,11,6,7,8,10,12,4,5] [] [] t179858 = true := by
  decide +kernel
def t179857 : CertTree := (.conflictDup 0 3 5 7)
theorem t179857_ok : checkTreeNode 12 85 13 [2,1,12,11,6,7,8,10,0,4,5] [] [] t179857 = true := by
  decide +kernel
def t179856 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179856_ok : checkTreeNode 12 85 13 [2,1,0,11,6,7,8,10,0,4,5] [12] [] t179856 = true := by
  decide +kernel
def t179855 : CertTree := (.conflictDup 4 7 8 11)
theorem t179855_ok : checkTreeNode 12 85 13 [2,1,0,10,6,7,8,11,12,4,5] [] [] t179855 = true := by
  decide +kernel
def t179854 : CertTree := (.conflictDup 0 3 5 7)
theorem t179854_ok : checkTreeNode 12 85 13 [2,1,12,10,6,7,8,11,0,4,5] [] [] t179854 = true := by
  decide +kernel
def t179853 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179853_ok : checkTreeNode 12 85 13 [2,1,0,10,6,7,8,11,0,4,5] [12] [] t179853 = true := by
  decide +kernel
def t179852 : CertTree := (.conflictDup 4 7 7 9)
theorem t179852_ok : checkTreeNode 12 85 13 [2,1,0,8,6,7,10,12,11,4,5] [] [] t179852 = true := by
  decide +kernel
def t179851 : CertTree := (.conflictDup 2 4 8 11)
theorem t179851_ok : checkTreeNode 12 85 13 [2,1,12,8,6,7,10,0,11,4,5] [] [] t179851 = true := by
  decide +kernel
def t179850 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179850_ok : checkTreeNode 12 85 13 [2,1,0,8,6,7,10,0,11,4,5] [12] [] t179850 = true := by
  decide +kernel
def t179849 : CertTree := (.advance 3 5 t198675)
theorem t179849_ok : checkTreeNode 12 85 13 [2,1,0,7,6,10,11,0,8,4,5] [] [] t179849 = true := by
  dsimp only [t179849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198675_ok]
  decide +kernel
def t179848 : CertTree := (.advance 3 5 t198674)
theorem t179848_ok : checkTreeNode 12 85 13 [2,1,0,7,6,11,12,8,10,4,5] [] [] t179848 = true := by
  dsimp only [t179848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198674_ok]
  decide +kernel
def t179847 : CertTree := (.conflictDup 2 4 8 11)
theorem t179847_ok : checkTreeNode 12 85 13 [2,1,12,7,6,11,0,8,10,4,5] [] [] t179847 = true := by
  decide +kernel
def t179846 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t179846_ok : checkTreeNode 12 85 13 [2,1,0,7,6,11,0,8,10,4,5] [12] [] t179846 = true := by
  decide +kernel
def t179845 : CertTree := (.conflictDup 4 7 7 11)
theorem t179845_ok : checkTreeNode 12 85 13 [2,1,0,7,6,12,10,8,11,4,5] [] [] t179845 = true := by
  decide +kernel
def t179844 : CertTree := (.conflictDup 1 4 8 11)
theorem t179844_ok : checkTreeNode 12 85 13 [2,1,12,7,6,0,10,8,11,4,5] [] [] t179844 = true := by
  decide +kernel
def t179843 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179843_ok : checkTreeNode 12 85 13 [2,1,0,7,6,0,10,8,11,4,5] [12] [] t179843 = true := by
  decide +kernel
def t179842 : CertTree := (.conflictDup 5 7 8 11)
theorem t179842_ok : checkTreeNode 12 85 13 [2,1,0,7,6,11,10,8,12,4,5] [] [] t179842 = true := by
  decide +kernel
def t179841 : CertTree := (.conflictDup 1 3 3 5)
theorem t179841_ok : checkTreeNode 12 85 13 [2,1,12,7,6,11,10,8,0,4,5] [] [] t179841 = true := by
  decide +kernel
def t179840 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179840_ok : checkTreeNode 12 85 13 [2,1,0,7,6,11,10,8,0,4,5] [12] [] t179840 = true := by
  decide +kernel
def t179839 : CertTree := (.conflictDup 5 7 8 11)
theorem t179839_ok : checkTreeNode 12 85 13 [2,1,0,7,6,10,11,8,12,4,5] [] [] t179839 = true := by
  decide +kernel
def t179838 : CertTree := (.conflictDup 2 4 6 8)
theorem t179838_ok : checkTreeNode 12 85 13 [2,1,12,7,6,10,11,8,0,4,5] [] [] t179838 = true := by
  decide +kernel
def t179837 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179837_ok : checkTreeNode 12 85 13 [2,1,0,7,6,10,11,8,0,4,5] [12] [] t179837 = true := by
  decide +kernel
def t179836 : CertTree := (.conflictDup 5 7 8 11)
theorem t179836_ok : checkTreeNode 12 85 13 [2,1,0,7,6,12,8,10,11,4,5] [] [] t179836 = true := by
  decide +kernel
def t179835 : CertTree := (.conflictDup 1 4 8 11)
theorem t179835_ok : checkTreeNode 12 85 13 [2,1,12,7,6,0,8,10,11,4,5] [] [] t179835 = true := by
  decide +kernel
def t179834 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179834_ok : checkTreeNode 12 85 13 [2,1,0,7,6,0,8,10,11,4,5] [12] [] t179834 = true := by
  decide +kernel
def t179833 : CertTree := (.advance 3 5 t198673)
theorem t179833_ok : checkTreeNode 12 85 13 [2,1,0,7,6,11,8,10,12,4,5] [] [] t179833 = true := by
  dsimp only [t179833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198673_ok]
  decide +kernel
def t179832 : CertTree := (.conflictDup 2 4 5 7)
theorem t179832_ok : checkTreeNode 12 85 13 [2,1,12,7,6,11,8,10,0,4,5] [] [] t179832 = true := by
  decide +kernel
def t179831 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179831_ok : checkTreeNode 12 85 13 [2,1,0,7,6,11,8,10,0,4,5] [12] [] t179831 = true := by
  decide +kernel
def t179830 : CertTree := (.conflictDup 6 8 8 11)
theorem t179830_ok : checkTreeNode 12 85 13 [2,1,0,7,6,10,8,12,11,4,5] [] [] t179830 = true := by
  decide +kernel
def t179829 : CertTree := (.conflictDup 1 4 8 11)
theorem t179829_ok : checkTreeNode 12 85 13 [2,1,12,7,6,10,8,0,11,4,5] [] [] t179829 = true := by
  decide +kernel
def t179828 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179828_ok : checkTreeNode 12 85 13 [2,1,0,7,6,10,8,0,11,4,5] [12] [] t179828 = true := by
  decide +kernel
def t179827 : CertTree := (.conflictDup 4 6 8 10)
theorem t179827_ok : checkTreeNode 12 85 13 [2,1,0,7,6,10,8,11,12,4,5] [] [] t179827 = true := by
  decide +kernel
def t179826 : CertTree := (.conflictDup 2 4 6 8)
theorem t179826_ok : checkTreeNode 12 85 13 [2,1,12,7,6,10,8,11,0,4,5] [] [] t179826 = true := by
  decide +kernel
def t179825 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179825_ok : checkTreeNode 12 85 13 [2,1,0,7,6,10,8,11,0,4,5] [12] [] t179825 = true := by
  decide +kernel
def t179824 : CertTree := (.advance 3 5 t198672)
theorem t179824_ok : checkTreeNode 12 85 13 [2,1,0,7,6,8,10,12,11,4,5] [] [] t179824 = true := by
  dsimp only [t179824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198672_ok]
  decide +kernel
def t179823 : CertTree := (.conflictDup 1 4 8 11)
theorem t179823_ok : checkTreeNode 12 85 13 [2,1,12,7,6,8,10,0,11,4,5] [] [] t179823 = true := by
  decide +kernel
def t179822 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179822_ok : checkTreeNode 12 85 13 [2,1,0,7,6,8,10,0,11,4,5] [12] [] t179822 = true := by
  decide +kernel
def t179821 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t179821_ok : checkTreeNode 12 85 13 [2,1,0,6,0,10,8,12,7,4,5] [] [] t179821 = true := by
  decide +kernel
def t179820 : CertTree := (.conflictDup 3 5 5 7)
theorem t179820_ok : checkTreeNode 12 85 13 [2,1,0,6,12,10,8,0,7,4,5] [] [] t179820 = true := by
  decide +kernel
def t179819 : CertTree := (.conflictDup 2 4 5 7)
theorem t179819_ok : checkTreeNode 12 85 13 [2,1,12,6,0,10,8,0,7,4,5] [] [] t179819 = true := by
  decide +kernel
def t179818 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t179818_ok : checkTreeNode 12 85 13 [2,1,0,6,0,10,8,0,7,4,5] [12] [] t179818 = true := by
  decide +kernel
def t179817 : CertTree := (.branch false t198669 [(2,t198670),(4,t198671)])
theorem t179817_ok : checkTreeNode 12 85 13 [2,1,0,6,0,8,10,12,7,4,5] [] [] t179817 = true := by
  dsimp only [t179817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198669_ok,t198670_ok,t198671_ok]
  decide +kernel
def t179816 : CertTree := (.conflictDup 3 5 5 7)
theorem t179816_ok : checkTreeNode 12 85 13 [2,1,0,6,12,8,10,0,7,4,5] [] [] t179816 = true := by
  decide +kernel
def t179815 : CertTree := (.conflictDup 2 4 5 7)
theorem t179815_ok : checkTreeNode 12 85 13 [2,1,12,6,0,8,10,0,7,4,5] [] [] t179815 = true := by
  decide +kernel
def t179814 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t179814_ok : checkTreeNode 12 85 13 [2,1,0,6,0,8,10,0,7,4,5] [12] [] t179814 = true := by
  decide +kernel
def t179813 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t179813_ok : checkTreeNode 12 85 13 [2,1,0,6,8,0,10,12,7,4,5] [] [] t179813 = true := by
  decide +kernel
def t179812 : CertTree := (.branch false t198666 [(2,t198667),(7,t198668)])
theorem t179812_ok : checkTreeNode 12 85 13 [2,1,0,6,8,12,10,0,7,4,5] [] [] t179812 = true := by
  dsimp only [t179812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198666_ok,t198667_ok,t198668_ok]
  decide +kernel
def t179811 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t179811_ok : checkTreeNode 12 85 13 [2,1,12,6,8,0,10,0,7,4,5] [] [] t179811 = true := by
  decide +kernel
def t179810 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t179810_ok : checkTreeNode 12 85 13 [2,1,0,6,8,0,10,0,7,4,5] [12] [] t179810 = true := by
  decide +kernel
def t147927 : CertTree := (.advance 8 10 t179886)
theorem t147927_ok : checkTreeNode 12 85 12 [2,1,0,10,6,0,7,11,8,4,5] [] [] t147927 = true := by
  dsimp only [t147927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179886_ok]
  decide +kernel
def t147926 : CertTree := (.conflictDup 4 6 8 11)
theorem t147926_ok : checkTreeNode 12 85 12 [2,1,0,10,6,11,7,0,8,4,5] [] [] t147926 = true := by
  decide +kernel
def t147925 : CertTree := (.conflictDup 1 3 8 10)
theorem t147925_ok : checkTreeNode 12 85 12 [2,1,11,10,6,0,7,0,8,4,5] [] [] t147925 = true := by
  decide +kernel
def t147924 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t147924_ok : checkTreeNode 12 85 12 [2,1,0,10,6,0,7,0,8,4,5] [11] [] t147924 = true := by
  decide +kernel
def t147923 : CertTree := (.conflictDup 5 7 7 9)
theorem t147923_ok : checkTreeNode 12 85 12 [2,1,0,0,6,11,7,8,10,4,5] [] [] t147923 = true := by
  decide +kernel
def t147922 : CertTree := (.branch false t179883 [(2,t179884),(5,t179885)])
theorem t147922_ok : checkTreeNode 12 85 12 [2,1,0,11,6,0,7,8,10,4,5] [] [] t147922 = true := by
  dsimp only [t147922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179883_ok,t179884_ok,t179885_ok]
  decide +kernel
def t147921 : CertTree := (.conflictDup 0 3 8 10)
theorem t147921_ok : checkTreeNode 12 85 12 [2,1,11,0,6,0,7,8,10,4,5] [] [] t147921 = true := by
  decide +kernel
def t147920 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t147920_ok : checkTreeNode 12 85 12 [2,1,0,0,6,0,7,8,10,4,5] [11] [] t147920 = true := by
  decide +kernel
def t147919 : CertTree := (.conflictDup 6 8 8 10)
theorem t147919_ok : checkTreeNode 12 85 12 [2,1,0,0,6,10,7,8,11,4,5] [] [] t147919 = true := by
  decide +kernel
def t147918 : CertTree := (.conflictDup 3 5 5 7)
theorem t147918_ok : checkTreeNode 12 85 12 [2,1,0,11,6,10,7,8,0,4,5] [] [] t147918 = true := by
  decide +kernel
def t147917 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t147917_ok : checkTreeNode 12 85 12 [2,1,11,0,6,10,7,8,0,4,5] [] [] t147917 = true := by
  decide +kernel
def t147916 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147916_ok : checkTreeNode 12 85 12 [2,1,0,0,6,10,7,8,0,4,5] [11] [] t147916 = true := by
  decide +kernel
def t147915 : CertTree := (.conflictDup 6 8 8 10)
theorem t147915_ok : checkTreeNode 12 85 12 [2,1,0,10,6,0,7,8,11,4,5] [] [] t147915 = true := by
  decide +kernel
def t147914 : CertTree := (.branch false t179880 [(2,t179881),(8,t179882)])
theorem t147914_ok : checkTreeNode 12 85 12 [2,1,0,10,6,11,7,8,0,4,5] [] [] t147914 = true := by
  dsimp only [t147914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179880_ok,t179881_ok,t179882_ok]
  decide +kernel
def t147913 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t147913_ok : checkTreeNode 12 85 12 [2,1,11,10,6,0,7,8,0,4,5] [] [] t147913 = true := by
  decide +kernel
def t147912 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t147912_ok : checkTreeNode 12 85 12 [2,1,0,10,6,0,7,8,0,4,5] [11] [] t147912 = true := by
  decide +kernel
def t147911 : CertTree := (.conflictDup 5 7 8 10)
theorem t147911_ok : checkTreeNode 12 85 12 [2,1,0,0,6,8,7,10,11,4,5] [] [] t147911 = true := by
  decide +kernel
def t147910 : CertTree := (.conflictDup 3 5 6 8)
theorem t147910_ok : checkTreeNode 12 85 12 [2,1,0,11,6,8,7,10,0,4,5] [] [] t147910 = true := by
  decide +kernel
def t147909 : CertTree := (.conflictDup 0 3 4 6)
theorem t147909_ok : checkTreeNode 12 85 12 [2,1,11,0,6,8,7,10,0,4,5] [] [] t147909 = true := by
  decide +kernel
def t147908 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147908_ok : checkTreeNode 12 85 12 [2,1,0,0,6,8,7,10,0,4,5] [11] [] t147908 = true := by
  decide +kernel
def t147907 : CertTree := (.conflictDup 5 7 8 10)
theorem t147907_ok : checkTreeNode 12 85 12 [2,1,0,10,6,8,7,0,11,4,5] [] [] t147907 = true := by
  decide +kernel
def t147906 : CertTree := (.branch false t179877 [(2,t179878),(8,t179879)])
theorem t147906_ok : checkTreeNode 12 85 12 [2,1,0,10,6,8,7,11,0,4,5] [] [] t147906 = true := by
  dsimp only [t147906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179877_ok,t179878_ok,t179879_ok]
  decide +kernel
def t147905 : CertTree := (.conflictDup 2 4 4 7)
theorem t147905_ok : checkTreeNode 12 85 12 [2,1,11,10,6,8,7,0,0,4,5] [] [] t147905 = true := by
  decide +kernel
def t147904 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147904_ok : checkTreeNode 12 85 12 [2,1,0,10,6,8,7,0,0,4,5] [11] [] t147904 = true := by
  decide +kernel
def t147903 : CertTree := (.branch false t179874 [(2,t179875),(5,t179876)])
theorem t147903_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,7,10,11,4,5] [] [] t147903 = true := by
  dsimp only [t147903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179874_ok,t179875_ok,t179876_ok]
  decide +kernel
def t147902 : CertTree := (.conflictDup 4 6 6 8)
theorem t147902_ok : checkTreeNode 12 85 12 [2,1,0,8,6,11,7,10,0,4,5] [] [] t147902 = true := by
  decide +kernel
def t147901 : CertTree := (.conflictDup 0 3 3 5)
theorem t147901_ok : checkTreeNode 12 85 12 [2,1,11,8,6,0,7,10,0,4,5] [] [] t147901 = true := by
  decide +kernel
def t147900 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t147900_ok : checkTreeNode 12 85 12 [2,1,0,8,6,0,7,10,0,4,5] [11] [] t147900 = true := by
  decide +kernel
def t147899 : CertTree := (.branch false t179871 [(2,t179872),(7,t179873)])
theorem t147899_ok : checkTreeNode 12 85 12 [2,1,0,8,6,10,7,0,11,4,5] [] [] t147899 = true := by
  dsimp only [t147899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179871_ok,t179872_ok,t179873_ok]
  decide +kernel
def t147898 : CertTree := (.branch false t179868 [(2,t179869),(8,t179870)])
theorem t147898_ok : checkTreeNode 12 85 12 [2,1,0,8,6,10,7,11,0,4,5] [] [] t147898 = true := by
  dsimp only [t147898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179868_ok,t179869_ok,t179870_ok]
  decide +kernel
def t147897 : CertTree := (.conflictDup 0 3 3 5)
theorem t147897_ok : checkTreeNode 12 85 12 [2,1,11,8,6,10,7,0,0,4,5] [] [] t147897 = true := by
  decide +kernel
def t147896 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147896_ok : checkTreeNode 12 85 12 [2,1,0,8,6,10,7,0,0,4,5] [11] [] t147896 = true := by
  decide +kernel
def t147895 : CertTree := (.conflictDup 6 8 8 11)
theorem t147895_ok : checkTreeNode 12 85 12 [2,1,0,0,6,7,11,8,10,4,5] [] [] t147895 = true := by
  decide +kernel
def t147894 : CertTree := (.branch false t179865 [(2,t179866),(6,t179867)])
theorem t147894_ok : checkTreeNode 12 85 12 [2,1,0,11,6,7,0,8,10,4,5] [] [] t147894 = true := by
  dsimp only [t147894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179865_ok,t179866_ok,t179867_ok]
  decide +kernel
def t147893 : CertTree := (.conflictDup 0 3 8 10)
theorem t147893_ok : checkTreeNode 12 85 12 [2,1,11,0,6,7,0,8,10,4,5] [] [] t147893 = true := by
  decide +kernel
def t147892 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147892_ok : checkTreeNode 12 85 12 [2,1,0,0,6,7,0,8,10,4,5] [11] [] t147892 = true := by
  decide +kernel
def t147891 : CertTree := (.conflictDup 4 7 7 10)
theorem t147891_ok : checkTreeNode 12 85 12 [2,1,0,0,6,7,10,8,11,4,5] [] [] t147891 = true := by
  decide +kernel
def t147890 : CertTree := (.conflictDup 3 5 5 7)
theorem t147890_ok : checkTreeNode 12 85 12 [2,1,0,11,6,7,10,8,0,4,5] [] [] t147890 = true := by
  decide +kernel
def t147889 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t147889_ok : checkTreeNode 12 85 12 [2,1,11,0,6,7,10,8,0,4,5] [] [] t147889 = true := by
  decide +kernel
def t147888 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147888_ok : checkTreeNode 12 85 12 [2,1,0,0,6,7,10,8,0,4,5] [11] [] t147888 = true := by
  decide +kernel
def t147887 : CertTree := (.conflictDup 3 6 7 10)
theorem t147887_ok : checkTreeNode 12 85 12 [2,1,0,10,6,7,0,8,11,4,5] [] [] t147887 = true := by
  decide +kernel
def t147886 : CertTree := (.branch false t179862 [(2,t179863),(8,t179864)])
theorem t147886_ok : checkTreeNode 12 85 12 [2,1,0,10,6,7,11,8,0,4,5] [] [] t147886 = true := by
  dsimp only [t147886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179862_ok,t179863_ok,t179864_ok]
  decide +kernel
def t147885 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t147885_ok : checkTreeNode 12 85 12 [2,1,11,10,6,7,0,8,0,4,5] [] [] t147885 = true := by
  decide +kernel
def t147884 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147884_ok : checkTreeNode 12 85 12 [2,1,0,10,6,7,0,8,0,4,5] [11] [] t147884 = true := by
  decide +kernel
def t147883 : CertTree := (.conflictDup 6 8 8 11)
theorem t147883_ok : checkTreeNode 12 85 12 [2,1,0,0,6,7,8,11,10,4,5] [] [] t147883 = true := by
  decide +kernel
def t147882 : CertTree := (.branch false t179859 [(2,t179860),(7,t179861)])
theorem t147882_ok : checkTreeNode 12 85 12 [2,1,0,11,6,7,8,0,10,4,5] [] [] t147882 = true := by
  dsimp only [t147882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179859_ok,t179860_ok,t179861_ok]
  decide +kernel
def t147881 : CertTree := (.conflictDup 0 3 8 10)
theorem t147881_ok : checkTreeNode 12 85 12 [2,1,11,0,6,7,8,0,10,4,5] [] [] t147881 = true := by
  decide +kernel
def t147880 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t147880_ok : checkTreeNode 12 85 12 [2,1,0,0,6,7,8,0,10,4,5] [11] [] t147880 = true := by
  decide +kernel
def t147879 : CertTree := (.conflictDup 5 7 8 10)
theorem t147879_ok : checkTreeNode 12 85 12 [2,1,0,0,6,7,8,10,11,4,5] [] [] t147879 = true := by
  decide +kernel
def t147878 : CertTree := (.branch false t179856 [(2,t179857),(8,t179858)])
theorem t147878_ok : checkTreeNode 12 85 12 [2,1,0,11,6,7,8,10,0,4,5] [] [] t147878 = true := by
  dsimp only [t147878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179856_ok,t179857_ok,t179858_ok]
  decide +kernel
def t147877 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t147877_ok : checkTreeNode 12 85 12 [2,1,11,0,6,7,8,10,0,4,5] [] [] t147877 = true := by
  decide +kernel
def t147876 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147876_ok : checkTreeNode 12 85 12 [2,1,0,0,6,7,8,10,0,4,5] [11] [] t147876 = true := by
  decide +kernel
def t147875 : CertTree := (.conflictDup 5 7 8 10)
theorem t147875_ok : checkTreeNode 12 85 12 [2,1,0,10,6,7,8,0,11,4,5] [] [] t147875 = true := by
  decide +kernel
def t147874 : CertTree := (.branch false t179853 [(2,t179854),(8,t179855)])
theorem t147874_ok : checkTreeNode 12 85 12 [2,1,0,10,6,7,8,11,0,4,5] [] [] t147874 = true := by
  dsimp only [t147874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179853_ok,t179854_ok,t179855_ok]
  decide +kernel
def t147873 : CertTree := (.conflictDup 2 4 4 7)
theorem t147873_ok : checkTreeNode 12 85 12 [2,1,11,10,6,7,8,0,0,4,5] [] [] t147873 = true := by
  decide +kernel
def t147872 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147872_ok : checkTreeNode 12 85 12 [2,1,0,10,6,7,8,0,0,4,5] [11] [] t147872 = true := by
  decide +kernel
def t147871 : CertTree := (.conflictDup 3 6 7 9)
theorem t147871_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,0,10,11,4,5] [] [] t147871 = true := by
  decide +kernel
def t147870 : CertTree := (.conflictDup 3 6 6 8)
theorem t147870_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,11,10,0,4,5] [] [] t147870 = true := by
  decide +kernel
def t147869 : CertTree := (.conflictDup 0 3 3 5)
theorem t147869_ok : checkTreeNode 12 85 12 [2,1,11,8,6,7,0,10,0,4,5] [] [] t147869 = true := by
  decide +kernel
def t147868 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147868_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,0,10,0,4,5] [11] [] t147868 = true := by
  decide +kernel
def t147867 : CertTree := (.branch false t179850 [(2,t179851),(7,t179852)])
theorem t147867_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,10,0,11,4,5] [] [] t147867 = true := by
  dsimp only [t147867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179850_ok,t179851_ok,t179852_ok]
  decide +kernel
def t147866 : CertTree := (.conflictDup 3 6 6 8)
theorem t147866_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,10,11,0,4,5] [] [] t147866 = true := by
  decide +kernel
def t147865 : CertTree := (.conflictDup 0 3 3 5)
theorem t147865_ok : checkTreeNode 12 85 12 [2,1,11,8,6,7,10,0,0,4,5] [] [] t147865 = true := by
  decide +kernel
def t147864 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147864_ok : checkTreeNode 12 85 12 [2,1,0,8,6,7,10,0,0,4,5] [11] [] t147864 = true := by
  decide +kernel
def t147863 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2),(3,p 0x318c)] [])
theorem t147863_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,10,11,8,4,5] [] [] t147863 = true := by
  decide +kernel
def t147862 : CertTree := (.conflictDup 4 6 8 11)
theorem t147862_ok : checkTreeNode 12 85 12 [2,1,0,7,6,11,10,0,8,4,5] [] [] t147862 = true := by
  decide +kernel
def t147861 : CertTree := (.conflictDup 1 3 8 10)
theorem t147861_ok : checkTreeNode 12 85 12 [2,1,11,7,6,0,10,0,8,4,5] [] [] t147861 = true := by
  decide +kernel
def t147860 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t147860_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,10,0,8,4,5] [11] [] t147860 = true := by
  decide +kernel
def t147859 : CertTree := (.conflictDup 3 6 7 10)
theorem t147859_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,0,11,8,4,5] [] [] t147859 = true := by
  decide +kernel
def t147858 : CertTree := (.advance 8 10 t179849)
theorem t147858_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,11,0,8,4,5] [] [] t147858 = true := by
  dsimp only [t147858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179849_ok]
  decide +kernel
def t147857 : CertTree := (.conflictDup 1 3 8 10)
theorem t147857_ok : checkTreeNode 12 85 12 [2,1,11,7,6,10,0,0,8,4,5] [] [] t147857 = true := by
  decide +kernel
def t147856 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t147856_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,0,0,8,4,5] [11] [] t147856 = true := by
  decide +kernel
def t147855 : CertTree := (.conflictDup 6 8 8 11)
theorem t147855_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,11,8,10,4,5] [] [] t147855 = true := by
  decide +kernel
def t147854 : CertTree := (.branch false t179846 [(2,t179847),(6,t179848)])
theorem t147854_ok : checkTreeNode 12 85 12 [2,1,0,7,6,11,0,8,10,4,5] [] [] t147854 = true := by
  dsimp only [t147854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179846_ok,t179847_ok,t179848_ok]
  decide +kernel
def t147853 : CertTree := (.conflictDup 1 4 8 11)
theorem t147853_ok : checkTreeNode 12 85 12 [2,1,11,7,6,0,0,8,10,4,5] [] [] t147853 = true := by
  decide +kernel
def t147852 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t147852_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,0,8,10,4,5] [11] [] t147852 = true := by
  decide +kernel
def t147851 : CertTree := (.branch false t179843 [(2,t179844),(5,t179845)])
theorem t147851_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,10,8,11,4,5] [] [] t147851 = true := by
  dsimp only [t147851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179843_ok,t179844_ok,t179845_ok]
  decide +kernel
def t147850 : CertTree := (.branch false t179840 [(2,t179841),(8,t179842)])
theorem t147850_ok : checkTreeNode 12 85 12 [2,1,0,7,6,11,10,8,0,4,5] [] [] t147850 = true := by
  dsimp only [t147850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179840_ok,t179841_ok,t179842_ok]
  decide +kernel
def t147849 : CertTree := (.conflictDup 2 4 6 8)
theorem t147849_ok : checkTreeNode 12 85 12 [2,1,11,7,6,0,10,8,0,4,5] [] [] t147849 = true := by
  decide +kernel
def t147848 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t147848_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,10,8,0,4,5] [11] [] t147848 = true := by
  decide +kernel
def t147847 : CertTree := (.conflictDup 3 6 7 10)
theorem t147847_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,0,8,11,4,5] [] [] t147847 = true := by
  decide +kernel
def t147846 : CertTree := (.branch false t179837 [(2,t179838),(8,t179839)])
theorem t147846_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,11,8,0,4,5] [] [] t147846 = true := by
  dsimp only [t147846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179837_ok,t179838_ok,t179839_ok]
  decide +kernel
def t147845 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t147845_ok : checkTreeNode 12 85 12 [2,1,11,7,6,10,0,8,0,4,5] [] [] t147845 = true := by
  decide +kernel
def t147844 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147844_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,0,8,0,4,5] [11] [] t147844 = true := by
  decide +kernel
def t147843 : CertTree := (.conflictDup 6 8 8 11)
theorem t147843_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,8,11,10,4,5] [] [] t147843 = true := by
  decide +kernel
def t147842 : CertTree := (.conflictDup 5 7 8 11)
theorem t147842_ok : checkTreeNode 12 85 12 [2,1,0,7,6,11,8,0,10,4,5] [] [] t147842 = true := by
  decide +kernel
def t147841 : CertTree := (.conflictDup 1 4 8 11)
theorem t147841_ok : checkTreeNode 12 85 12 [2,1,11,7,6,0,8,0,10,4,5] [] [] t147841 = true := by
  decide +kernel
def t147840 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t147840_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,8,0,10,4,5] [11] [] t147840 = true := by
  decide +kernel
def t147839 : CertTree := (.branch false t179834 [(2,t179835),(5,t179836)])
theorem t147839_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,8,10,11,4,5] [] [] t147839 = true := by
  dsimp only [t147839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179834_ok,t179835_ok,t179836_ok]
  decide +kernel
def t147838 : CertTree := (.branch false t179831 [(2,t179832),(8,t179833)])
theorem t147838_ok : checkTreeNode 12 85 12 [2,1,0,7,6,11,8,10,0,4,5] [] [] t147838 = true := by
  dsimp only [t147838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179831_ok,t179832_ok,t179833_ok]
  decide +kernel
def t147837 : CertTree := (.conflictDup 2 4 6 8)
theorem t147837_ok : checkTreeNode 12 85 12 [2,1,11,7,6,0,8,10,0,4,5] [] [] t147837 = true := by
  decide +kernel
def t147836 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t147836_ok : checkTreeNode 12 85 12 [2,1,0,7,6,0,8,10,0,4,5] [11] [] t147836 = true := by
  decide +kernel
def t147835 : CertTree := (.branch false t179828 [(2,t179829),(7,t179830)])
theorem t147835_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,8,0,11,4,5] [] [] t147835 = true := by
  dsimp only [t147835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179828_ok,t179829_ok,t179830_ok]
  decide +kernel
def t147834 : CertTree := (.branch false t179825 [(2,t179826),(8,t179827)])
theorem t147834_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,8,11,0,4,5] [] [] t147834 = true := by
  dsimp only [t147834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179825_ok,t179826_ok,t179827_ok]
  decide +kernel
def t147833 : CertTree := (.conflictDup 2 4 5 7)
theorem t147833_ok : checkTreeNode 12 85 12 [2,1,11,7,6,10,8,0,0,4,5] [] [] t147833 = true := by
  decide +kernel
def t147832 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147832_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,8,0,0,4,5] [11] [] t147832 = true := by
  decide +kernel
def t147831 : CertTree := (.conflictDup 3 6 7 9)
theorem t147831_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,0,10,11,4,5] [] [] t147831 = true := by
  decide +kernel
def t147830 : CertTree := (.conflictDup 3 6 6 8)
theorem t147830_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,11,10,0,4,5] [] [] t147830 = true := by
  decide +kernel
def t147829 : CertTree := (.conflictDup 0 3 4 6)
theorem t147829_ok : checkTreeNode 12 85 12 [2,1,11,7,6,8,0,10,0,4,5] [] [] t147829 = true := by
  decide +kernel
def t147828 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t147828_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,0,10,0,4,5] [11] [] t147828 = true := by
  decide +kernel
def t147827 : CertTree := (.branch false t179822 [(2,t179823),(7,t179824)])
theorem t147827_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,10,0,11,4,5] [] [] t147827 = true := by
  dsimp only [t147827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179822_ok,t179823_ok,t179824_ok]
  decide +kernel
def t147826 : CertTree := (.conflictDup 3 6 6 8)
theorem t147826_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,10,11,0,4,5] [] [] t147826 = true := by
  decide +kernel
def t147825 : CertTree := (.conflictDup 2 4 5 7)
theorem t147825_ok : checkTreeNode 12 85 12 [2,1,11,7,6,8,10,0,0,4,5] [] [] t147825 = true := by
  decide +kernel
def t147824 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147824_ok : checkTreeNode 12 85 12 [2,1,0,7,6,8,10,0,0,4,5] [11] [] t147824 = true := by
  decide +kernel
def t147823 : CertTree := (.branch false t179818 [(2,t179819),(4,t179820),(7,t179821)])
theorem t147823_ok : checkTreeNode 12 85 12 [2,1,0,6,0,10,8,0,7,4,5] [] [] t147823 = true := by
  dsimp only [t147823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179818_ok,t179819_ok,t179820_ok,t179821_ok]
  decide +kernel
def t147822 : CertTree := (.branch false t179814 [(2,t179815),(4,t179816),(7,t179817)])
theorem t147822_ok : checkTreeNode 12 85 12 [2,1,0,6,0,8,10,0,7,4,5] [] [] t147822 = true := by
  dsimp only [t147822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179814_ok,t179815_ok,t179816_ok,t179817_ok]
  decide +kernel
def t147821 : CertTree := (.branch false t179810 [(2,t179811),(5,t179812),(7,t179813)])
theorem t147821_ok : checkTreeNode 12 85 12 [2,1,0,6,8,0,10,0,7,4,5] [] [] t147821 = true := by
  dsimp only [t147821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179810_ok,t179811_ok,t179812_ok,t179813_ok]
  decide +kernel
def t108329 : CertTree := (.conflictDup 6 8 8 11)
theorem t108329_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,7,10,8,4,5] [] [] t108329 = true := by
  decide +kernel
def t108328 : CertTree := (.conflictDup 5 7 8 11)
theorem t108328_ok : checkTreeNode 12 85 11 [2,1,0,0,6,10,7,0,8,4,5] [] [] t108328 = true := by
  decide +kernel
def t108327 : CertTree := (.branch false t147924 [(2,t147925),(5,t147926),(7,t147927)])
theorem t108327_ok : checkTreeNode 12 85 11 [2,1,0,10,6,0,7,0,8,4,5] [] [] t108327 = true := by
  dsimp only [t108327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147924_ok,t147925_ok,t147926_ok,t147927_ok]
  decide +kernel
def t108326 : CertTree := (.dual 2 [(1,p 0x42103463142908),(1,p 0x4210)] [])
theorem t108326_ok : checkTreeNode 12 85 11 [2,1,10,0,6,0,7,0,8,4,5] [] [] t108326 = true := by
  decide +kernel
def t108325 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t108325_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,7,0,8,4,5] [10] [] t108325 = true := by
  decide +kernel
def t108324 : CertTree := (.branch false t147920 [(2,t147921),(3,t147922),(5,t147923)])
theorem t108324_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,7,8,10,4,5] [] [] t108324 = true := by
  dsimp only [t108324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147920_ok,t147921_ok,t147922_ok,t147923_ok]
  decide +kernel
def t108323 : CertTree := (.branch false t147916 [(2,t147917),(3,t147918),(8,t147919)])
theorem t108323_ok : checkTreeNode 12 85 11 [2,1,0,0,6,10,7,8,0,4,5] [] [] t108323 = true := by
  dsimp only [t108323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147916_ok,t147917_ok,t147918_ok,t147919_ok]
  decide +kernel
def t108322 : CertTree := (.branch false t147912 [(2,t147913),(5,t147914),(8,t147915)])
theorem t108322_ok : checkTreeNode 12 85 11 [2,1,0,10,6,0,7,8,0,4,5] [] [] t108322 = true := by
  dsimp only [t108322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147912_ok,t147913_ok,t147914_ok,t147915_ok]
  decide +kernel
def t108321 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t108321_ok : checkTreeNode 12 85 11 [2,1,10,0,6,0,7,8,0,4,5] [] [] t108321 = true := by
  decide +kernel
def t108320 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108320_ok : checkTreeNode 12 85 11 [2,1,0,0,6,0,7,8,0,4,5] [10] [] t108320 = true := by
  decide +kernel
def t108319 : CertTree := (.conflictDup 4 6 8 10)
theorem t108319_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,7,0,10,4,5] [] [] t108319 = true := by
  decide +kernel
def t108318 : CertTree := (.branch false t147908 [(2,t147909),(3,t147910),(8,t147911)])
theorem t108318_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,7,10,0,4,5] [] [] t108318 = true := by
  dsimp only [t108318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147908_ok,t147909_ok,t147910_ok,t147911_ok]
  decide +kernel
def t108317 : CertTree := (.branch false t147904 [(2,t147905),(7,t147906),(8,t147907)])
theorem t108317_ok : checkTreeNode 12 85 11 [2,1,0,10,6,8,7,0,0,4,5] [] [] t108317 = true := by
  dsimp only [t108317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147904_ok,t147905_ok,t147906_ok,t147907_ok]
  decide +kernel
def t108316 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t108316_ok : checkTreeNode 12 85 11 [2,1,10,0,6,8,7,0,0,4,5] [] [] t108316 = true := by
  decide +kernel
def t108315 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t108315_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,7,0,0,4,5] [10] [] t108315 = true := by
  decide +kernel
def t108314 : CertTree := (.conflictDup 3 5 8 10)
theorem t108314_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,7,0,10,4,5] [] [] t108314 = true := by
  decide +kernel
def t108313 : CertTree := (.branch false t147900 [(2,t147901),(5,t147902),(8,t147903)])
theorem t108313_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,7,10,0,4,5] [] [] t108313 = true := by
  dsimp only [t108313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147900_ok,t147901_ok,t147902_ok,t147903_ok]
  decide +kernel
def t108312 : CertTree := (.branch false t147896 [(2,t147897),(7,t147898),(8,t147899)])
theorem t108312_ok : checkTreeNode 12 85 11 [2,1,0,8,6,10,7,0,0,4,5] [] [] t108312 = true := by
  dsimp only [t108312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147896_ok,t147897_ok,t147898_ok,t147899_ok]
  decide +kernel
def t108311 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t108311_ok : checkTreeNode 12 85 11 [2,1,10,8,6,0,7,0,0,4,5] [] [] t108311 = true := by
  decide +kernel
def t108310 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108310_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,7,0,0,4,5] [10] [] t108310 = true := by
  decide +kernel
def t108309 : CertTree := (.branch false t147892 [(2,t147893),(3,t147894),(6,t147895)])
theorem t108309_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,0,8,10,4,5] [] [] t108309 = true := by
  dsimp only [t108309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147892_ok,t147893_ok,t147894_ok,t147895_ok]
  decide +kernel
def t108308 : CertTree := (.branch false t147888 [(2,t147889),(3,t147890),(8,t147891)])
theorem t108308_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,10,8,0,4,5] [] [] t108308 = true := by
  dsimp only [t108308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147888_ok,t147889_ok,t147890_ok,t147891_ok]
  decide +kernel
def t108307 : CertTree := (.branch false t147884 [(2,t147885),(6,t147886),(8,t147887)])
theorem t108307_ok : checkTreeNode 12 85 11 [2,1,0,10,6,7,0,8,0,4,5] [] [] t108307 = true := by
  dsimp only [t108307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147884_ok,t147885_ok,t147886_ok,t147887_ok]
  decide +kernel
def t108306 : CertTree := (.conflictDup 0 3 4 6)
theorem t108306_ok : checkTreeNode 12 85 11 [2,1,10,0,6,7,0,8,0,4,5] [] [] t108306 = true := by
  decide +kernel
def t108305 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108305_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,0,8,0,4,5] [10] [] t108305 = true := by
  decide +kernel
def t108304 : CertTree := (.branch false t147880 [(2,t147881),(3,t147882),(7,t147883)])
theorem t108304_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,8,0,10,4,5] [] [] t108304 = true := by
  dsimp only [t108304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147880_ok,t147881_ok,t147882_ok,t147883_ok]
  decide +kernel
def t108303 : CertTree := (.branch false t147876 [(2,t147877),(3,t147878),(8,t147879)])
theorem t108303_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,8,10,0,4,5] [] [] t108303 = true := by
  dsimp only [t108303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147876_ok,t147877_ok,t147878_ok,t147879_ok]
  decide +kernel
def t108302 : CertTree := (.branch false t147872 [(2,t147873),(7,t147874),(8,t147875)])
theorem t108302_ok : checkTreeNode 12 85 11 [2,1,0,10,6,7,8,0,0,4,5] [] [] t108302 = true := by
  dsimp only [t108302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147872_ok,t147873_ok,t147874_ok,t147875_ok]
  decide +kernel
def t108301 : CertTree := (.conflictDup 0 3 4 6)
theorem t108301_ok : checkTreeNode 12 85 11 [2,1,10,0,6,7,8,0,0,4,5] [] [] t108301 = true := by
  decide +kernel
def t108300 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t108300_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,8,0,0,4,5] [10] [] t108300 = true := by
  decide +kernel
def t108299 : CertTree := (.conflictDup 3 5 8 10)
theorem t108299_ok : checkTreeNode 12 85 11 [2,1,0,8,6,7,0,0,10,4,5] [] [] t108299 = true := by
  decide +kernel
def t108298 : CertTree := (.branch false t147868 [(2,t147869),(6,t147870),(8,t147871)])
theorem t108298_ok : checkTreeNode 12 85 11 [2,1,0,8,6,7,0,10,0,4,5] [] [] t108298 = true := by
  dsimp only [t108298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147868_ok,t147869_ok,t147870_ok,t147871_ok]
  decide +kernel
def t108297 : CertTree := (.branch false t147864 [(2,t147865),(7,t147866),(8,t147867)])
theorem t108297_ok : checkTreeNode 12 85 11 [2,1,0,8,6,7,10,0,0,4,5] [] [] t108297 = true := by
  dsimp only [t108297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147864_ok,t147865_ok,t147866_ok,t147867_ok]
  decide +kernel
def t108296 : CertTree := (.conflictDup 0 3 4 6)
theorem t108296_ok : checkTreeNode 12 85 11 [2,1,10,8,6,7,0,0,0,4,5] [] [] t108296 = true := by
  decide +kernel
def t108295 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t108295_ok : checkTreeNode 12 85 11 [2,1,0,8,6,7,0,0,0,4,5] [10] [] t108295 = true := by
  decide +kernel
def t108294 : CertTree := (.dual 9 [(1,p 0x1544731431882c518828c2),(2,p 0x1e318c)] [])
theorem t108294_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,0,10,8,4,5] [] [] t108294 = true := by
  decide +kernel
def t108293 : CertTree := (.branch false t147860 [(2,t147861),(5,t147862),(7,t147863)])
theorem t108293_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,10,0,8,4,5] [] [] t108293 = true := by
  dsimp only [t108293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147860_ok,t147861_ok,t147862_ok,t147863_ok]
  decide +kernel
def t108292 : CertTree := (.branch false t147856 [(2,t147857),(6,t147858),(7,t147859)])
theorem t108292_ok : checkTreeNode 12 85 11 [2,1,0,7,6,10,0,0,8,4,5] [] [] t108292 = true := by
  dsimp only [t108292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147856_ok,t147857_ok,t147858_ok,t147859_ok]
  decide +kernel
def t108291 : CertTree := (.conflictDup 2 4 8 11)
theorem t108291_ok : checkTreeNode 12 85 11 [2,1,10,7,6,0,0,0,8,4,5] [] [] t108291 = true := by
  decide +kernel
def t108290 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t108290_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,0,0,8,4,5] [10] [] t108290 = true := by
  decide +kernel
def t108289 : CertTree := (.branch false t147852 [(2,t147853),(5,t147854),(6,t147855)])
theorem t108289_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,0,8,10,4,5] [] [] t108289 = true := by
  dsimp only [t108289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147852_ok,t147853_ok,t147854_ok,t147855_ok]
  decide +kernel
def t108288 : CertTree := (.branch false t147848 [(2,t147849),(5,t147850),(8,t147851)])
theorem t108288_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,10,8,0,4,5] [] [] t108288 = true := by
  dsimp only [t108288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147848_ok,t147849_ok,t147850_ok,t147851_ok]
  decide +kernel
def t108287 : CertTree := (.branch false t147844 [(2,t147845),(6,t147846),(8,t147847)])
theorem t108287_ok : checkTreeNode 12 85 11 [2,1,0,7,6,10,0,8,0,4,5] [] [] t108287 = true := by
  dsimp only [t108287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147844_ok,t147845_ok,t147846_ok,t147847_ok]
  decide +kernel
def t108286 : CertTree := (.conflictDup 0 3 3 5)
theorem t108286_ok : checkTreeNode 12 85 11 [2,1,10,7,6,0,0,8,0,4,5] [] [] t108286 = true := by
  decide +kernel
def t108285 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108285_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,0,8,0,4,5] [10] [] t108285 = true := by
  decide +kernel
def t108284 : CertTree := (.branch false t147840 [(2,t147841),(5,t147842),(7,t147843)])
theorem t108284_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,8,0,10,4,5] [] [] t108284 = true := by
  dsimp only [t108284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147840_ok,t147841_ok,t147842_ok,t147843_ok]
  decide +kernel
def t108283 : CertTree := (.branch false t147836 [(2,t147837),(5,t147838),(8,t147839)])
theorem t108283_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,8,10,0,4,5] [] [] t108283 = true := by
  dsimp only [t108283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147836_ok,t147837_ok,t147838_ok,t147839_ok]
  decide +kernel
def t108282 : CertTree := (.branch false t147832 [(2,t147833),(7,t147834),(8,t147835)])
theorem t108282_ok : checkTreeNode 12 85 11 [2,1,0,7,6,10,8,0,0,4,5] [] [] t108282 = true := by
  dsimp only [t108282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147832_ok,t147833_ok,t147834_ok,t147835_ok]
  decide +kernel
def t108281 : CertTree := (.conflictDup 0 3 3 5)
theorem t108281_ok : checkTreeNode 12 85 11 [2,1,10,7,6,0,8,0,0,4,5] [] [] t108281 = true := by
  decide +kernel
def t108280 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108280_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,8,0,0,4,5] [10] [] t108280 = true := by
  decide +kernel
def t108279 : CertTree := (.conflictDup 4 6 8 10)
theorem t108279_ok : checkTreeNode 12 85 11 [2,1,0,7,6,8,0,0,10,4,5] [] [] t108279 = true := by
  decide +kernel
def t108278 : CertTree := (.branch false t147828 [(2,t147829),(6,t147830),(8,t147831)])
theorem t108278_ok : checkTreeNode 12 85 11 [2,1,0,7,6,8,0,10,0,4,5] [] [] t108278 = true := by
  dsimp only [t108278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147828_ok,t147829_ok,t147830_ok,t147831_ok]
  decide +kernel
def t108277 : CertTree := (.branch false t147824 [(2,t147825),(7,t147826),(8,t147827)])
theorem t108277_ok : checkTreeNode 12 85 11 [2,1,0,7,6,8,10,0,0,4,5] [] [] t108277 = true := by
  dsimp only [t108277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147824_ok,t147825_ok,t147826_ok,t147827_ok]
  decide +kernel
def t108276 : CertTree := (.conflictDup 0 3 3 5)
theorem t108276_ok : checkTreeNode 12 85 11 [2,1,10,7,6,8,0,0,0,4,5] [] [] t108276 = true := by
  decide +kernel
def t108275 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t108275_ok : checkTreeNode 12 85 11 [2,1,0,7,6,8,0,0,0,4,5] [10] [] t108275 = true := by
  decide +kernel
def t108274 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t108274_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,8,10,7,4,5] [] [] t108274 = true := by
  decide +kernel
def t108273 : CertTree := (.advance 8 10 t147823)
theorem t108273_ok : checkTreeNode 12 85 11 [2,1,0,6,0,10,8,0,7,4,5] [] [] t108273 = true := by
  dsimp only [t108273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147823_ok]
  decide +kernel
def t108272 : CertTree := (.conflictDup 3 5 8 11)
theorem t108272_ok : checkTreeNode 12 85 11 [2,1,0,6,10,0,8,0,7,4,5] [] [] t108272 = true := by
  decide +kernel
def t108271 : CertTree := (.conflictDup 2 4 8 11)
theorem t108271_ok : checkTreeNode 12 85 11 [2,1,10,6,0,0,8,0,7,4,5] [] [] t108271 = true := by
  decide +kernel
def t108270 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t108270_ok : checkTreeNode 12 85 11 [2,1,0,6,0,0,8,0,7,4,5] [10] [] t108270 = true := by
  decide +kernel
def t108269 : CertTree := (.dual 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t108269_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,0,10,7,4,5] [] [] t108269 = true := by
  decide +kernel
def t108268 : CertTree := (.advance 8 10 t147822)
theorem t108268_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,10,0,7,4,5] [] [] t108268 = true := by
  dsimp only [t108268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147822_ok]
  decide +kernel
def t108267 : CertTree := (.conflictDup 3 5 8 11)
theorem t108267_ok : checkTreeNode 12 85 11 [2,1,0,6,10,8,0,0,7,4,5] [] [] t108267 = true := by
  decide +kernel
def t108266 : CertTree := (.conflictDup 2 4 8 11)
theorem t108266_ok : checkTreeNode 12 85 11 [2,1,10,6,0,8,0,0,7,4,5] [] [] t108266 = true := by
  decide +kernel
def t108265 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t108265_ok : checkTreeNode 12 85 11 [2,1,0,6,0,8,0,0,7,4,5] [10] [] t108265 = true := by
  decide +kernel
def t108264 : CertTree := (.dual 9 [(1,p 0x1544731431882c518828c2),(2,p 0x1e318c)] [])
theorem t108264_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,0,10,7,4,5] [] [] t108264 = true := by
  decide +kernel
def t108263 : CertTree := (.advance 8 10 t147821)
theorem t108263_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,10,0,7,4,5] [] [] t108263 = true := by
  dsimp only [t108263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147821_ok]
  decide +kernel
def t108262 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce),(1667,p 0x39ce)] [])
theorem t108262_ok : checkTreeNode 12 85 11 [2,1,0,6,8,10,0,0,7,4,5] [] [] t108262 = true := by
  decide +kernel
def t108261 : CertTree := (.conflictDup 2 4 8 11)
theorem t108261_ok : checkTreeNode 12 85 11 [2,1,10,6,8,0,0,0,7,4,5] [] [] t108261 = true := by
  decide +kernel
def t108260 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t108260_ok : checkTreeNode 12 85 11 [2,1,0,6,8,0,0,0,7,4,5] [10] [] t108260 = true := by
  decide +kernel
def t70469 : CertTree := (.branch false t108325 [(2,t108326),(3,t108327),(5,t108328),(7,t108329)])
theorem t70469_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,7,0,8,4,5] [] [] t70469 = true := by
  dsimp only [t70469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108325_ok,t108326_ok,t108327_ok,t108328_ok,t108329_ok]
  decide +kernel
def t70468 : CertTree := (.branch false t108320 [(2,t108321),(3,t108322),(5,t108323),(8,t108324)])
theorem t70468_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,7,8,0,4,5] [] [] t70468 = true := by
  dsimp only [t70468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108320_ok,t108321_ok,t108322_ok,t108323_ok,t108324_ok]
  decide +kernel
def t70467 : CertTree := (.branch false t108315 [(2,t108316),(3,t108317),(7,t108318),(8,t108319)])
theorem t70467_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,7,0,0,4,5] [] [] t70467 = true := by
  dsimp only [t70467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108315_ok,t108316_ok,t108317_ok,t108318_ok,t108319_ok]
  decide +kernel
def t70466 : CertTree := (.branch false t108310 [(2,t108311),(5,t108312),(7,t108313),(8,t108314)])
theorem t70466_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,7,0,0,4,5] [] [] t70466 = true := by
  dsimp only [t70466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108310_ok,t108311_ok,t108312_ok,t108313_ok,t108314_ok]
  decide +kernel
def t70465 : CertTree := (.branch false t108305 [(2,t108306),(3,t108307),(6,t108308),(8,t108309)])
theorem t70465_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,0,8,0,4,5] [] [] t70465 = true := by
  dsimp only [t70465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108305_ok,t108306_ok,t108307_ok,t108308_ok,t108309_ok]
  decide +kernel
def t70464 : CertTree := (.branch false t108300 [(2,t108301),(3,t108302),(7,t108303),(8,t108304)])
theorem t70464_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,8,0,0,4,5] [] [] t70464 = true := by
  dsimp only [t70464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108300_ok,t108301_ok,t108302_ok,t108303_ok,t108304_ok]
  decide +kernel
def t70463 : CertTree := (.branch false t108295 [(2,t108296),(6,t108297),(7,t108298),(8,t108299)])
theorem t70463_ok : checkTreeNode 12 85 10 [2,1,0,8,6,7,0,0,0,4,5] [] [] t70463 = true := by
  dsimp only [t70463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108295_ok,t108296_ok,t108297_ok,t108298_ok,t108299_ok]
  decide +kernel
def t70462 : CertTree := (.branch false t108290 [(2,t108291),(5,t108292),(6,t108293),(7,t108294)])
theorem t70462_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,0,0,8,4,5] [] [] t70462 = true := by
  dsimp only [t70462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108290_ok,t108291_ok,t108292_ok,t108293_ok,t108294_ok]
  decide +kernel
def t70461 : CertTree := (.branch false t108285 [(2,t108286),(5,t108287),(6,t108288),(8,t108289)])
theorem t70461_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,0,8,0,4,5] [] [] t70461 = true := by
  dsimp only [t70461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108285_ok,t108286_ok,t108287_ok,t108288_ok,t108289_ok]
  decide +kernel
def t70460 : CertTree := (.branch false t108280 [(2,t108281),(5,t108282),(7,t108283),(8,t108284)])
theorem t70460_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,8,0,0,4,5] [] [] t70460 = true := by
  dsimp only [t70460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108280_ok,t108281_ok,t108282_ok,t108283_ok,t108284_ok]
  decide +kernel
def t70459 : CertTree := (.branch false t108275 [(2,t108276),(6,t108277),(7,t108278),(8,t108279)])
theorem t70459_ok : checkTreeNode 12 85 10 [2,1,0,7,6,8,0,0,0,4,5] [] [] t70459 = true := by
  dsimp only [t70459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108275_ok,t108276_ok,t108277_ok,t108278_ok,t108279_ok]
  decide +kernel
def t70458 : CertTree := (.branch false t108270 [(2,t108271),(4,t108272),(5,t108273),(7,t108274)])
theorem t70458_ok : checkTreeNode 12 85 10 [2,1,0,6,0,0,8,0,7,4,5] [] [] t70458 = true := by
  dsimp only [t70458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108270_ok,t108271_ok,t108272_ok,t108273_ok,t108274_ok]
  decide +kernel
def t70457 : CertTree := (.branch false t108265 [(2,t108266),(4,t108267),(6,t108268),(7,t108269)])
theorem t70457_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,0,0,7,4,5] [] [] t70457 = true := by
  dsimp only [t70457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108265_ok,t108266_ok,t108267_ok,t108268_ok,t108269_ok]
  decide +kernel
def t70456 : CertTree := (.branch false t108260 [(2,t108261),(5,t108262),(6,t108263),(7,t108264)])
theorem t70456_ok : checkTreeNode 12 85 10 [2,1,0,6,8,0,0,0,7,4,5] [] [] t70456 = true := by
  dsimp only [t70456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108260_ok,t108261_ok,t108262_ok,t108263_ok,t108264_ok]
  decide +kernel
def t37809 : CertTree := (.advance 9 11 t70469)
theorem t37809_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,0,8,4,5] [] [] t37809 = true := by
  dsimp only [t37809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70469_ok]
  decide +kernel
def t37808 : CertTree := (.advance 9 11 t70468)
theorem t37808_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,8,0,4,5] [] [] t37808 = true := by
  dsimp only [t37808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70468_ok]
  decide +kernel
def t37807 : CertTree := (.advance 9 11 t70467)
theorem t37807_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,7,0,0,4,5] [] [] t37807 = true := by
  dsimp only [t37807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70467_ok]
  decide +kernel
def t37806 : CertTree := (.advance 9 11 t70466)
theorem t37806_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,7,0,0,4,5] [] [] t37806 = true := by
  dsimp only [t37806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70466_ok]
  decide +kernel
def t37805 : CertTree := (.conflictDup 1 3 9 11)
theorem t37805_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,7,0,0,4,5] [] [] t37805 = true := by
  decide +kernel
def t37804 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t37804_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,0,0,4,5] [8] [] t37804 = true := by
  decide +kernel
def t37803 : CertTree := (.dual 10000 [(3333,p 0x2678e730b1c318818c2),(3334,p 0x44739c2108)] [])
theorem t37803_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,0,8,4,5] [] [] t37803 = true := by
  decide +kernel
def t37802 : CertTree := (.advance 9 11 t70465)
theorem t37802_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,8,0,4,5] [] [] t37802 = true := by
  dsimp only [t37802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70465_ok]
  decide +kernel
def t37801 : CertTree := (.advance 9 11 t70464)
theorem t37801_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,8,0,0,4,5] [] [] t37801 = true := by
  dsimp only [t37801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70464_ok]
  decide +kernel
def t37800 : CertTree := (.advance 9 11 t70463)
theorem t37800_ok : checkTreeNode 12 85 9 [2,1,0,8,6,7,0,0,0,4,5] [] [] t37800 = true := by
  dsimp only [t37800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70463_ok]
  decide +kernel
def t37799 : CertTree := (.conflictDup 1 3 9 11)
theorem t37799_ok : checkTreeNode 12 85 9 [2,1,8,0,6,7,0,0,0,4,5] [] [] t37799 = true := by
  decide +kernel
def t37798 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t37798_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,0,0,4,5] [8] [] t37798 = true := by
  decide +kernel
def t37797 : CertTree := (.advance 9 11 t70462)
theorem t37797_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,0,8,4,5] [] [] t37797 = true := by
  dsimp only [t37797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70462_ok]
  decide +kernel
def t37796 : CertTree := (.advance 9 11 t70461)
theorem t37796_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,8,0,4,5] [] [] t37796 = true := by
  dsimp only [t37796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70461_ok]
  decide +kernel
def t37795 : CertTree := (.advance 9 11 t70460)
theorem t37795_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,8,0,0,4,5] [] [] t37795 = true := by
  dsimp only [t37795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70460_ok]
  decide +kernel
def t37794 : CertTree := (.advance 9 11 t70459)
theorem t37794_ok : checkTreeNode 12 85 9 [2,1,0,7,6,8,0,0,0,4,5] [] [] t37794 = true := by
  dsimp only [t37794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70459_ok]
  decide +kernel
def t37793 : CertTree := (.conflictDup 1 3 9 11)
theorem t37793_ok : checkTreeNode 12 85 9 [2,1,8,7,6,0,0,0,0,4,5] [] [] t37793 = true := by
  decide +kernel
def t37792 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t37792_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,0,0,4,5] [8] [] t37792 = true := by
  decide +kernel
def t37791 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t37791_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,8,7,4,5] [] [] t37791 = true := by
  decide +kernel
def t37790 : CertTree := (.advance 9 11 t70458)
theorem t37790_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,8,0,7,4,5] [] [] t37790 = true := by
  dsimp only [t37790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70458_ok]
  decide +kernel
def t37789 : CertTree := (.advance 9 11 t70457)
theorem t37789_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,0,0,7,4,5] [] [] t37789 = true := by
  dsimp only [t37789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70457_ok]
  decide +kernel
def t37788 : CertTree := (.advance 9 11 t70456)
theorem t37788_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,0,0,7,4,5] [] [] t37788 = true := by
  dsimp only [t37788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70456_ok]
  decide +kernel
def t37787 : CertTree := (.conflictDup 1 3 9 11)
theorem t37787_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,0,0,7,4,5] [] [] t37787 = true := by
  decide +kernel
def t37786 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t37786_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,0,7,4,5] [8] [] t37786 = true := by
  decide +kernel
def t19012 : CertTree := (.branch false t37804 [(2,t37805),(3,t37806),(5,t37807),(7,t37808),(8,t37809)])
theorem t19012_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,7,0,0,4,5] [] [] t19012 = true := by
  dsimp only [t19012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37804_ok,t37805_ok,t37806_ok,t37807_ok,t37808_ok,t37809_ok]
  decide +kernel
def t19011 : CertTree := (.branch false t37798 [(2,t37799),(3,t37800),(6,t37801),(7,t37802),(8,t37803)])
theorem t19011_ok : checkTreeNode 12 85 8 [2,1,0,0,6,7,0,0,0,4,5] [] [] t19011 = true := by
  dsimp only [t19011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37798_ok,t37799_ok,t37800_ok,t37801_ok,t37802_ok,t37803_ok]
  decide +kernel
def t19010 : CertTree := (.branch false t37792 [(2,t37793),(5,t37794),(6,t37795),(7,t37796),(8,t37797)])
theorem t19010_ok : checkTreeNode 12 85 8 [2,1,0,7,6,0,0,0,0,4,5] [] [] t19010 = true := by
  dsimp only [t19010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37792_ok,t37793_ok,t37794_ok,t37795_ok,t37796_ok,t37797_ok]
  decide +kernel
def t19009 : CertTree := (.dual 1 [(1,p 0x4d13c63182108)] [])
theorem t19009_ok : checkTreeNode 12 85 8 [2,1,7,0,6,0,0,0,0,4,5] [] [] t19009 = true := by
  decide +kernel
def t19008 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t19008_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,0,0,4,5] [7] [] t19008 = true := by
  decide +kernel
def t19007 : CertTree := (.branch false t37786 [(2,t37787),(4,t37788),(5,t37789),(6,t37790),(7,t37791)])
theorem t19007_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,0,7,4,5] [] [] t19007 = true := by
  dsimp only [t19007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37786_ok,t37787_ok,t37788_ok,t37789_ok,t37790_ok,t37791_ok]
  decide +kernel
end Pure12L85
