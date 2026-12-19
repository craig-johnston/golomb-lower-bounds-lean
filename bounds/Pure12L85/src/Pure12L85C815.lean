import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t193858 : CertTree := (.conflictDup 4 7 7 10)
theorem t193858_ok : checkTreeNode 12 85 14 [1,4,0,3,9,7,11,6,13,8,2] [] [] t193858 = true := by
  decide +kernel
def t193857 : CertTree := (.conflictDup 1 3 6 8)
theorem t193857_ok : checkTreeNode 12 85 14 [1,4,13,3,9,7,11,6,0,8,2] [] [] t193857 = true := by
  decide +kernel
def t193856 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193856_ok : checkTreeNode 12 85 14 [1,4,0,3,9,7,11,6,0,8,2] [13] [] t193856 = true := by
  decide +kernel
def t193855 : CertTree := (.conflictDup 5 7 7 11)
theorem t193855_ok : checkTreeNode 12 85 14 [1,4,0,3,7,13,12,6,8,9,2] [] [] t193855 = true := by
  decide +kernel
def t193854 : CertTree := (.conflictDup 1 3 8 10)
theorem t193854_ok : checkTreeNode 12 85 14 [1,4,13,3,7,0,12,6,8,9,2] [] [] t193854 = true := by
  decide +kernel
def t193853 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193853_ok : checkTreeNode 12 85 14 [1,4,0,3,7,0,12,6,8,9,2] [13] [] t193853 = true := by
  decide +kernel
def t193852 : CertTree := (.conflictDup 5 7 8 11)
theorem t193852_ok : checkTreeNode 12 85 14 [1,4,0,3,8,13,6,12,10,7,2] [] [] t193852 = true := by
  decide +kernel
def t193851 : CertTree := (.conflictDup 1 3 8 10)
theorem t193851_ok : checkTreeNode 12 85 14 [1,4,13,3,8,0,6,12,10,7,2] [] [] t193851 = true := by
  decide +kernel
def t193850 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193850_ok : checkTreeNode 12 85 14 [1,4,0,3,8,0,6,12,10,7,2] [13] [] t193850 = true := by
  decide +kernel
def t193849 : CertTree := (.conflictDup 6 8 8 11)
theorem t193849_ok : checkTreeNode 12 85 14 [1,4,0,3,8,12,6,13,10,7,2] [] [] t193849 = true := by
  decide +kernel
def t193848 : CertTree := (.conflictDup 1 3 8 10)
theorem t193848_ok : checkTreeNode 12 85 14 [1,4,13,3,8,12,6,0,10,7,2] [] [] t193848 = true := by
  decide +kernel
def t193847 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t193847_ok : checkTreeNode 12 85 14 [1,4,0,3,8,12,6,0,10,7,2] [13] [] t193847 = true := by
  decide +kernel
def t193846 : CertTree := (.conflictDup 4 6 8 11)
theorem t193846_ok : checkTreeNode 12 85 14 [1,4,0,3,8,13,6,10,12,7,2] [] [] t193846 = true := by
  decide +kernel
def t193845 : CertTree := (.conflictDup 0 4 8 11)
theorem t193845_ok : checkTreeNode 12 85 14 [1,4,13,3,8,0,6,10,12,7,2] [] [] t193845 = true := by
  decide +kernel
def t193844 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193844_ok : checkTreeNode 12 85 14 [1,4,0,3,8,0,6,10,12,7,2] [13] [] t193844 = true := by
  decide +kernel
def t193843 : CertTree := (.conflictDup 4 6 8 10)
theorem t193843_ok : checkTreeNode 12 85 14 [1,4,0,3,8,12,6,10,13,7,2] [] [] t193843 = true := by
  decide +kernel
def t193842 : CertTree := (.conflictDup 2 4 6 8)
theorem t193842_ok : checkTreeNode 12 85 14 [1,4,13,3,8,12,6,10,0,7,2] [] [] t193842 = true := by
  decide +kernel
def t193841 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t193841_ok : checkTreeNode 12 85 14 [1,4,0,3,8,12,6,10,0,7,2] [13] [] t193841 = true := by
  decide +kernel
def t171893 : CertTree := (.conflictDup 5 7 8 11)
theorem t171893_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,12,6,9,8,2] [] [] t171893 = true := by
  decide +kernel
def t171892 : CertTree := (.conflictDup 1 4 8 11)
theorem t171892_ok : checkTreeNode 12 85 13 [1,4,12,3,11,7,0,6,9,8,2] [] [] t171892 = true := by
  decide +kernel
def t171891 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171891_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,0,6,9,8,2] [12] [] t171891 = true := by
  decide +kernel
def t171890 : CertTree := (.conflictDup 4 6 8 10)
theorem t171890_ok : checkTreeNode 12 85 13 [1,4,0,3,12,7,9,6,11,8,2] [] [] t171890 = true := by
  decide +kernel
def t171889 : CertTree := (.conflictDup 1 4 8 10)
theorem t171889_ok : checkTreeNode 12 85 13 [1,4,12,3,0,7,9,6,11,8,2] [] [] t171889 = true := by
  decide +kernel
def t171888 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171888_ok : checkTreeNode 12 85 13 [1,4,0,3,0,7,9,6,11,8,2] [12] [] t171888 = true := by
  decide +kernel
def t171887 : CertTree := (.conflictDup 5 8 8 11)
theorem t171887_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,9,6,12,8,2] [] [] t171887 = true := by
  decide +kernel
def t171886 : CertTree := (.conflictDup 2 4 6 8)
theorem t171886_ok : checkTreeNode 12 85 13 [1,4,12,3,11,7,9,6,0,8,2] [] [] t171886 = true := by
  decide +kernel
def t171885 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171885_ok : checkTreeNode 12 85 13 [1,4,0,3,11,7,9,6,0,8,2] [12] [] t171885 = true := by
  decide +kernel
def t171884 : CertTree := (.branch false t193856 [(2,t193857),(8,t193858)])
theorem t171884_ok : checkTreeNode 12 85 13 [1,4,0,3,9,7,11,6,0,8,2] [] [] t171884 = true := by
  dsimp only [t171884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193856_ok,t193857_ok,t193858_ok]
  decide +kernel
def t171883 : CertTree := (.branch false t193853 [(2,t193854),(5,t193855)])
theorem t171883_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,12,6,8,9,2] [] [] t171883 = true := by
  dsimp only [t171883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193853_ok,t193854_ok,t193855_ok]
  decide +kernel
def t171882 : CertTree := (.conflictDup 4 6 8 11)
theorem t171882_ok : checkTreeNode 12 85 13 [1,4,0,3,7,12,0,6,8,9,2] [] [] t171882 = true := by
  decide +kernel
def t171881 : CertTree := (.conflictDup 1 4 8 11)
theorem t171881_ok : checkTreeNode 12 85 13 [1,4,12,3,7,0,0,6,8,9,2] [] [] t171881 = true := by
  decide +kernel
def t171880 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t171880_ok : checkTreeNode 12 85 13 [1,4,0,3,7,0,0,6,8,9,2] [12] [] t171880 = true := by
  decide +kernel
def t171879 : CertTree := (.conflictDup 3 6 7 9)
theorem t171879_ok : checkTreeNode 12 85 13 [1,4,0,3,7,8,0,6,12,9,2] [] [] t171879 = true := by
  decide +kernel
def t171878 : CertTree := (.conflictDup 3 6 6 8)
theorem t171878_ok : checkTreeNode 12 85 13 [1,4,0,3,7,8,12,6,0,9,2] [] [] t171878 = true := by
  decide +kernel
def t171877 : CertTree := (.conflictDup 2 4 4 6)
theorem t171877_ok : checkTreeNode 12 85 13 [1,4,12,3,7,8,0,6,0,9,2] [] [] t171877 = true := by
  decide +kernel
def t171876 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171876_ok : checkTreeNode 12 85 13 [1,4,0,3,7,8,0,6,0,9,2] [12] [] t171876 = true := by
  decide +kernel
def t171875 : CertTree := (.conflictDup 5 7 7 9)
theorem t171875_ok : checkTreeNode 12 85 13 [1,4,0,3,11,12,6,10,8,7,2] [] [] t171875 = true := by
  decide +kernel
def t171874 : CertTree := (.conflictDup 0 3 8 11)
theorem t171874_ok : checkTreeNode 12 85 13 [1,4,12,3,11,0,6,10,8,7,2] [] [] t171874 = true := by
  decide +kernel
def t171873 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171873_ok : checkTreeNode 12 85 13 [1,4,0,3,11,0,6,10,8,7,2] [12] [] t171873 = true := by
  decide +kernel
def t171872 : CertTree := (.conflictDup 4 7 7 10)
theorem t171872_ok : checkTreeNode 12 85 13 [1,4,0,3,11,10,6,12,8,7,2] [] [] t171872 = true := by
  decide +kernel
def t171871 : CertTree := (.conflictDup 0 3 8 11)
theorem t171871_ok : checkTreeNode 12 85 13 [1,4,12,3,11,10,6,0,8,7,2] [] [] t171871 = true := by
  decide +kernel
def t171870 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171870_ok : checkTreeNode 12 85 13 [1,4,0,3,11,10,6,0,8,7,2] [12] [] t171870 = true := by
  decide +kernel
def t171869 : CertTree := (.conflictDup 4 7 7 11)
theorem t171869_ok : checkTreeNode 12 85 13 [1,4,0,3,12,10,6,8,11,7,2] [] [] t171869 = true := by
  decide +kernel
def t171868 : CertTree := (.conflictDup 0 4 8 11)
theorem t171868_ok : checkTreeNode 12 85 13 [1,4,12,3,0,10,6,8,11,7,2] [] [] t171868 = true := by
  decide +kernel
def t171867 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171867_ok : checkTreeNode 12 85 13 [1,4,0,3,0,10,6,8,11,7,2] [12] [] t171867 = true := by
  decide +kernel
def t171866 : CertTree := (.conflictDup 5 7 8 10)
theorem t171866_ok : checkTreeNode 12 85 13 [1,4,0,3,10,12,6,8,11,7,2] [] [] t171866 = true := by
  decide +kernel
def t171865 : CertTree := (.conflictDup 0 4 8 11)
theorem t171865_ok : checkTreeNode 12 85 13 [1,4,12,3,10,0,6,8,11,7,2] [] [] t171865 = true := by
  decide +kernel
def t171864 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171864_ok : checkTreeNode 12 85 13 [1,4,0,3,10,0,6,8,11,7,2] [12] [] t171864 = true := by
  decide +kernel
def t171863 : CertTree := (.conflictDup 4 6 8 11)
theorem t171863_ok : checkTreeNode 12 85 13 [1,4,0,3,10,11,6,8,12,7,2] [] [] t171863 = true := by
  decide +kernel
def t171862 : CertTree := (.conflictDup 2 5 5 8)
theorem t171862_ok : checkTreeNode 12 85 13 [1,4,12,3,10,11,6,8,0,7,2] [] [] t171862 = true := by
  decide +kernel
def t171861 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171861_ok : checkTreeNode 12 85 13 [1,4,0,3,10,11,6,8,0,7,2] [12] [] t171861 = true := by
  decide +kernel
def t171860 : CertTree := (.conflictDup 4 6 8 11)
theorem t171860_ok : checkTreeNode 12 85 13 [1,4,0,3,12,8,6,10,11,7,2] [] [] t171860 = true := by
  decide +kernel
def t171859 : CertTree := (.conflictDup 0 4 8 11)
theorem t171859_ok : checkTreeNode 12 85 13 [1,4,12,3,0,8,6,10,11,7,2] [] [] t171859 = true := by
  decide +kernel
def t171858 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171858_ok : checkTreeNode 12 85 13 [1,4,0,3,0,8,6,10,11,7,2] [12] [] t171858 = true := by
  decide +kernel
def t171857 : CertTree := (.conflictDup 3 6 8 11)
theorem t171857_ok : checkTreeNode 12 85 13 [1,4,0,3,10,8,6,11,12,7,2] [] [] t171857 = true := by
  decide +kernel
def t171856 : CertTree := (.conflictDup 0 3 6 8)
theorem t171856_ok : checkTreeNode 12 85 13 [1,4,12,3,10,8,6,11,0,7,2] [] [] t171856 = true := by
  decide +kernel
def t171855 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171855_ok : checkTreeNode 12 85 13 [1,4,0,3,10,8,6,11,0,7,2] [12] [] t171855 = true := by
  decide +kernel
def t171854 : CertTree := (.branch false t193850 [(2,t193851),(5,t193852)])
theorem t171854_ok : checkTreeNode 12 85 13 [1,4,0,3,8,0,6,12,10,7,2] [] [] t171854 = true := by
  dsimp only [t171854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193850_ok,t193851_ok,t193852_ok]
  decide +kernel
def t171853 : CertTree := (.branch false t193847 [(2,t193848),(7,t193849)])
theorem t171853_ok : checkTreeNode 12 85 13 [1,4,0,3,8,12,6,0,10,7,2] [] [] t171853 = true := by
  dsimp only [t171853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193847_ok,t193848_ok,t193849_ok]
  decide +kernel
def t171852 : CertTree := (.conflictDup 1 4 8 11)
theorem t171852_ok : checkTreeNode 12 85 13 [1,4,12,3,8,0,6,0,10,7,2] [] [] t171852 = true := by
  decide +kernel
def t171851 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t171851_ok : checkTreeNode 12 85 13 [1,4,0,3,8,0,6,0,10,7,2] [12] [] t171851 = true := by
  decide +kernel
def t171850 : CertTree := (.branch false t193844 [(2,t193845),(5,t193846)])
theorem t171850_ok : checkTreeNode 12 85 13 [1,4,0,3,8,0,6,10,12,7,2] [] [] t171850 = true := by
  dsimp only [t171850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193844_ok,t193845_ok,t193846_ok]
  decide +kernel
def t171849 : CertTree := (.branch false t193841 [(2,t193842),(8,t193843)])
theorem t171849_ok : checkTreeNode 12 85 13 [1,4,0,3,8,12,6,10,0,7,2] [] [] t171849 = true := by
  dsimp only [t171849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193841_ok,t193842_ok,t193843_ok]
  decide +kernel
def t171848 : CertTree := (.conflictDup 1 3 6 8)
theorem t171848_ok : checkTreeNode 12 85 13 [1,4,12,3,8,0,6,10,0,7,2] [] [] t171848 = true := by
  decide +kernel
def t171847 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t171847_ok : checkTreeNode 12 85 13 [1,4,0,3,8,0,6,10,0,7,2] [12] [] t171847 = true := by
  decide +kernel
def t171846 : CertTree := (.conflictDup 3 6 8 11)
theorem t171846_ok : checkTreeNode 12 85 13 [1,4,0,3,8,10,6,0,12,7,2] [] [] t171846 = true := by
  decide +kernel
def t171845 : CertTree := (.conflictDup 4 6 6 8)
theorem t171845_ok : checkTreeNode 12 85 13 [1,4,0,3,8,10,6,12,0,7,2] [] [] t171845 = true := by
  decide +kernel
def t171844 : CertTree := (.conflictDup 1 3 5 7)
theorem t171844_ok : checkTreeNode 12 85 13 [1,4,12,3,8,10,6,0,0,7,2] [] [] t171844 = true := by
  decide +kernel
def t171843 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t171843_ok : checkTreeNode 12 85 13 [1,4,0,3,8,10,6,0,0,7,2] [12] [] t171843 = true := by
  decide +kernel
def t137208 : CertTree := (.conflictDup 6 8 8 10)
theorem t137208_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,11,6,9,8,2] [] [] t137208 = true := by
  decide +kernel
def t137207 : CertTree := (.branch false t171891 [(2,t171892),(6,t171893)])
theorem t137207_ok : checkTreeNode 12 85 12 [1,4,0,3,11,7,0,6,9,8,2] [] [] t137207 = true := by
  dsimp only [t137207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171891_ok,t171892_ok,t171893_ok]
  decide +kernel
def t137206 : CertTree := (.conflictDup 0 4 8 11)
theorem t137206_ok : checkTreeNode 12 85 12 [1,4,11,3,0,7,0,6,9,8,2] [] [] t137206 = true := by
  decide +kernel
def t137205 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137205_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,0,6,9,8,2] [11] [] t137205 = true := by
  decide +kernel
def t137204 : CertTree := (.branch false t171888 [(2,t171889),(4,t171890)])
theorem t137204_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,9,6,11,8,2] [] [] t137204 = true := by
  dsimp only [t137204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171888_ok,t171889_ok,t171890_ok]
  decide +kernel
def t137203 : CertTree := (.branch false t171885 [(2,t171886),(8,t171887)])
theorem t137203_ok : checkTreeNode 12 85 12 [1,4,0,3,11,7,9,6,0,8,2] [] [] t137203 = true := by
  dsimp only [t137203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171885_ok,t171886_ok,t171887_ok]
  decide +kernel
def t137202 : CertTree := (.conflictDup 1 3 6 8)
theorem t137202_ok : checkTreeNode 12 85 12 [1,4,11,3,0,7,9,6,0,8,2] [] [] t137202 = true := by
  decide +kernel
def t137201 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137201_ok : checkTreeNode 12 85 12 [1,4,0,3,0,7,9,6,0,8,2] [11] [] t137201 = true := by
  decide +kernel
def t137200 : CertTree := (.conflictDup 3 6 8 10)
theorem t137200_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,0,6,11,8,2] [] [] t137200 = true := by
  decide +kernel
def t137199 : CertTree := (.advance 3 5 t171884)
theorem t137199_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,11,6,0,8,2] [] [] t137199 = true := by
  dsimp only [t137199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171884_ok]
  decide +kernel
def t137198 : CertTree := (.conflictDup 0 3 4 6)
theorem t137198_ok : checkTreeNode 12 85 12 [1,4,11,3,9,7,0,6,0,8,2] [] [] t137198 = true := by
  decide +kernel
def t137197 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137197_ok : checkTreeNode 12 85 12 [1,4,0,3,9,7,0,6,0,8,2] [11] [] t137197 = true := by
  decide +kernel
def t137196 : CertTree := (.branch false t171880 [(2,t171881),(5,t171882),(6,t171883)])
theorem t137196_ok : checkTreeNode 12 85 12 [1,4,0,3,7,0,0,6,8,9,2] [] [] t137196 = true := by
  dsimp only [t137196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171880_ok,t171881_ok,t171882_ok,t171883_ok]
  decide +kernel
def t137195 : CertTree := (.conflictDup 3 6 8 10)
theorem t137195_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,0,6,8,11,2] [] [] t137195 = true := by
  decide +kernel
def t137194 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t137194_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,11,6,8,0,2] [] [] t137194 = true := by
  decide +kernel
def t137193 : CertTree := (.conflictDup 2 4 7 9)
theorem t137193_ok : checkTreeNode 12 85 12 [1,4,11,3,7,9,0,6,8,0,2] [] [] t137193 = true := by
  decide +kernel
def t137192 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t137192_ok : checkTreeNode 12 85 12 [1,4,0,3,7,9,0,6,8,0,2] [11] [] t137192 = true := by
  decide +kernel
def t137191 : CertTree := (.branch false t171876 [(2,t171877),(6,t171878),(8,t171879)])
theorem t137191_ok : checkTreeNode 12 85 12 [1,4,0,3,7,8,0,6,0,9,2] [] [] t137191 = true := by
  dsimp only [t137191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171876_ok,t171877_ok,t171878_ok,t171879_ok]
  decide +kernel
def t137190 : CertTree := (.conflictDup 5 7 8 11)
theorem t137190_ok : checkTreeNode 12 85 12 [1,4,0,3,0,11,6,10,8,7,2] [] [] t137190 = true := by
  decide +kernel
def t137189 : CertTree := (.branch false t171873 [(2,t171874),(5,t171875)])
theorem t137189_ok : checkTreeNode 12 85 12 [1,4,0,3,11,0,6,10,8,7,2] [] [] t137189 = true := by
  dsimp only [t137189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171873_ok,t171874_ok,t171875_ok]
  decide +kernel
def t137188 : CertTree := (.conflictDup 1 3 8 10)
theorem t137188_ok : checkTreeNode 12 85 12 [1,4,11,3,0,0,6,10,8,7,2] [] [] t137188 = true := by
  decide +kernel
def t137187 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137187_ok : checkTreeNode 12 85 12 [1,4,0,3,0,0,6,10,8,7,2] [11] [] t137187 = true := by
  decide +kernel
def t137186 : CertTree := (.conflictDup 6 8 8 11)
theorem t137186_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,6,11,8,7,2] [] [] t137186 = true := by
  decide +kernel
def t137185 : CertTree := (.branch false t171870 [(2,t171871),(7,t171872)])
theorem t137185_ok : checkTreeNode 12 85 12 [1,4,0,3,11,10,6,0,8,7,2] [] [] t137185 = true := by
  dsimp only [t137185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171870_ok,t171871_ok,t171872_ok]
  decide +kernel
def t137184 : CertTree := (.conflictDup 1 3 8 10)
theorem t137184_ok : checkTreeNode 12 85 12 [1,4,11,3,0,10,6,0,8,7,2] [] [] t137184 = true := by
  decide +kernel
def t137183 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137183_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,6,0,8,7,2] [11] [] t137183 = true := by
  decide +kernel
def t137182 : CertTree := (.conflictDup 6 8 8 11)
theorem t137182_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,6,11,8,7,2] [] [] t137182 = true := by
  decide +kernel
def t137181 : CertTree := (.conflictDup 5 7 8 11)
theorem t137181_ok : checkTreeNode 12 85 12 [1,4,0,3,10,11,6,0,8,7,2] [] [] t137181 = true := by
  decide +kernel
def t137180 : CertTree := (.conflictDup 1 3 8 10)
theorem t137180_ok : checkTreeNode 12 85 12 [1,4,11,3,10,0,6,0,8,7,2] [] [] t137180 = true := by
  decide +kernel
def t137179 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137179_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,6,0,8,7,2] [11] [] t137179 = true := by
  decide +kernel
def t137178 : CertTree := (.conflictDup 5 7 8 10)
theorem t137178_ok : checkTreeNode 12 85 12 [1,4,0,3,0,11,6,8,10,7,2] [] [] t137178 = true := by
  decide +kernel
def t137177 : CertTree := (.conflictDup 3 5 6 8)
theorem t137177_ok : checkTreeNode 12 85 12 [1,4,0,3,11,0,6,8,10,7,2] [] [] t137177 = true := by
  decide +kernel
def t137176 : CertTree := (.conflictDup 0 4 8 11)
theorem t137176_ok : checkTreeNode 12 85 12 [1,4,11,3,0,0,6,8,10,7,2] [] [] t137176 = true := by
  decide +kernel
def t137175 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137175_ok : checkTreeNode 12 85 12 [1,4,0,3,0,0,6,8,10,7,2] [11] [] t137175 = true := by
  decide +kernel
def t137174 : CertTree := (.branch false t171867 [(2,t171868),(4,t171869)])
theorem t137174_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,6,8,11,7,2] [] [] t137174 = true := by
  dsimp only [t137174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171867_ok,t171868_ok,t171869_ok]
  decide +kernel
def t137173 : CertTree := (.conflictDup 3 5 6 8)
theorem t137173_ok : checkTreeNode 12 85 12 [1,4,0,3,11,10,6,8,0,7,2] [] [] t137173 = true := by
  decide +kernel
def t137172 : CertTree := (.conflictDup 2 4 6 8)
theorem t137172_ok : checkTreeNode 12 85 12 [1,4,11,3,0,10,6,8,0,7,2] [] [] t137172 = true := by
  decide +kernel
def t137171 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137171_ok : checkTreeNode 12 85 12 [1,4,0,3,0,10,6,8,0,7,2] [11] [] t137171 = true := by
  decide +kernel
def t137170 : CertTree := (.branch false t171864 [(2,t171865),(5,t171866)])
theorem t137170_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,6,8,11,7,2] [] [] t137170 = true := by
  dsimp only [t137170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171864_ok,t171865_ok,t171866_ok]
  decide +kernel
def t137169 : CertTree := (.branch false t171861 [(2,t171862),(8,t171863)])
theorem t137169_ok : checkTreeNode 12 85 12 [1,4,0,3,10,11,6,8,0,7,2] [] [] t137169 = true := by
  dsimp only [t137169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171861_ok,t171862_ok,t171863_ok]
  decide +kernel
def t137168 : CertTree := (.conflictDup 2 4 6 8)
theorem t137168_ok : checkTreeNode 12 85 12 [1,4,11,3,10,0,6,8,0,7,2] [] [] t137168 = true := by
  decide +kernel
def t137167 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t137167_ok : checkTreeNode 12 85 12 [1,4,0,3,10,0,6,8,0,7,2] [11] [] t137167 = true := by
  decide +kernel
def t137166 : CertTree := (.conflictDup 6 8 8 10)
theorem t137166_ok : checkTreeNode 12 85 12 [1,4,0,3,0,8,6,11,10,7,2] [] [] t137166 = true := by
  decide +kernel
def t137165 : CertTree := (.conflictDup 4 6 8 11)
theorem t137165_ok : checkTreeNode 12 85 12 [1,4,0,3,11,8,6,0,10,7,2] [] [] t137165 = true := by
  decide +kernel
def t137164 : CertTree := (.conflictDup 0 4 8 11)
theorem t137164_ok : checkTreeNode 12 85 12 [1,4,11,3,0,8,6,0,10,7,2] [] [] t137164 = true := by
  decide +kernel
def t137163 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137163_ok : checkTreeNode 12 85 12 [1,4,0,3,0,8,6,0,10,7,2] [11] [] t137163 = true := by
  decide +kernel
def t137162 : CertTree := (.branch false t171858 [(2,t171859),(4,t171860)])
theorem t137162_ok : checkTreeNode 12 85 12 [1,4,0,3,0,8,6,10,11,7,2] [] [] t137162 = true := by
  dsimp only [t137162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171858_ok,t171859_ok,t171860_ok]
  decide +kernel
def t137161 : CertTree := (.conflictDup 3 5 5 7)
theorem t137161_ok : checkTreeNode 12 85 12 [1,4,0,3,11,8,6,10,0,7,2] [] [] t137161 = true := by
  decide +kernel
def t137160 : CertTree := (.conflictDup 0 3 6 8)
theorem t137160_ok : checkTreeNode 12 85 12 [1,4,11,3,0,8,6,10,0,7,2] [] [] t137160 = true := by
  decide +kernel
def t137159 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137159_ok : checkTreeNode 12 85 12 [1,4,0,3,0,8,6,10,0,7,2] [11] [] t137159 = true := by
  decide +kernel
def t137158 : CertTree := (.conflictDup 4 6 8 10)
theorem t137158_ok : checkTreeNode 12 85 12 [1,4,0,3,10,8,6,0,11,7,2] [] [] t137158 = true := by
  decide +kernel
def t137157 : CertTree := (.branch false t171855 [(2,t171856),(8,t171857)])
theorem t137157_ok : checkTreeNode 12 85 12 [1,4,0,3,10,8,6,11,0,7,2] [] [] t137157 = true := by
  dsimp only [t137157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171855_ok,t171856_ok,t171857_ok]
  decide +kernel
def t137156 : CertTree := (.conflictDup 2 4 5 7)
theorem t137156_ok : checkTreeNode 12 85 12 [1,4,11,3,10,8,6,0,0,7,2] [] [] t137156 = true := by
  decide +kernel
def t137155 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t137155_ok : checkTreeNode 12 85 12 [1,4,0,3,10,8,6,0,0,7,2] [11] [] t137155 = true := by
  decide +kernel
def t137154 : CertTree := (.branch false t171851 [(2,t171852),(5,t171853),(7,t171854)])
theorem t137154_ok : checkTreeNode 12 85 12 [1,4,0,3,8,0,6,0,10,7,2] [] [] t137154 = true := by
  dsimp only [t137154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171851_ok,t171852_ok,t171853_ok,t171854_ok]
  decide +kernel
def t137153 : CertTree := (.branch false t171847 [(2,t171848),(5,t171849),(8,t171850)])
theorem t137153_ok : checkTreeNode 12 85 12 [1,4,0,3,8,0,6,10,0,7,2] [] [] t137153 = true := by
  dsimp only [t137153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171847_ok,t171848_ok,t171849_ok,t171850_ok]
  decide +kernel
def t137152 : CertTree := (.branch false t171843 [(2,t171844),(7,t171845),(8,t171846)])
theorem t137152_ok : checkTreeNode 12 85 12 [1,4,0,3,8,10,6,0,0,7,2] [] [] t137152 = true := by
  dsimp only [t137152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171843_ok,t171844_ok,t171845_ok,t171846_ok]
  decide +kernel
def t137151 : CertTree := (.conflictDup 6 8 8 11)
theorem t137151_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,6,11,7,8,2] [] [] t137151 = true := by
  decide +kernel
def t137150 : CertTree := (.conflictDup 5 7 8 11)
theorem t137150_ok : checkTreeNode 12 85 12 [1,4,0,3,9,11,6,0,7,8,2] [] [] t137150 = true := by
  decide +kernel
def t137149 : CertTree := (.conflictDup 1 3 8 10)
theorem t137149_ok : checkTreeNode 12 85 12 [1,4,11,3,9,0,6,0,7,8,2] [] [] t137149 = true := by
  decide +kernel
def t137148 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t137148_ok : checkTreeNode 12 85 12 [1,4,0,3,9,0,6,0,7,8,2] [11] [] t137148 = true := by
  decide +kernel
def t98748 : CertTree := (.branch false t137205 [(2,t137206),(4,t137207),(6,t137208)])
theorem t98748_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,0,6,9,8,2] [] [] t98748 = true := by
  dsimp only [t98748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137205_ok,t137206_ok,t137207_ok,t137208_ok]
  decide +kernel
def t98747 : CertTree := (.branch false t137201 [(2,t137202),(4,t137203),(8,t137204)])
theorem t98747_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,9,6,0,8,2] [] [] t98747 = true := by
  dsimp only [t98747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137201_ok,t137202_ok,t137203_ok,t137204_ok]
  decide +kernel
def t98746 : CertTree := (.branch false t137197 [(2,t137198),(6,t137199),(8,t137200)])
theorem t98746_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,0,6,0,8,2] [] [] t98746 = true := by
  dsimp only [t98746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137197_ok,t137198_ok,t137199_ok,t137200_ok]
  decide +kernel
def t98745 : CertTree := (.conflictDup 5 7 8 10)
theorem t98745_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,10,6,8,9,2] [] [] t98745 = true := by
  decide +kernel
def t98744 : CertTree := (.conflictDup 4 6 8 10)
theorem t98744_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,0,6,8,9,2] [] [] t98744 = true := by
  decide +kernel
def t98743 : CertTree := (.conflictDup 1 4 8 10)
theorem t98743_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,0,6,8,9,2] [] [] t98743 = true := by
  decide +kernel
def t98742 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98742_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,0,6,8,9,2] [10] [] t98742 = true := by
  decide +kernel
def t98741 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t98741_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,9,6,8,10,2] [] [] t98741 = true := by
  decide +kernel
def t98740 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c5a8c34518828c2)] [])
theorem t98740_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,9,6,8,0,2] [] [] t98740 = true := by
  decide +kernel
def t98739 : CertTree := (.conflictDup 1 3 7 9)
theorem t98739_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,9,6,8,0,2] [] [] t98739 = true := by
  decide +kernel
def t98738 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t98738_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,9,6,8,0,2] [10] [] t98738 = true := by
  decide +kernel
def t98737 : CertTree := (.conflictDup 3 5 9 11)
theorem t98737_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,0,6,8,10,2] [] [] t98737 = true := by
  decide +kernel
def t98736 : CertTree := (.conflictDup 4 6 6 8)
theorem t98736_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,10,6,8,0,2] [] [] t98736 = true := by
  decide +kernel
def t98735 : CertTree := (.conflictDup 1 3 7 9)
theorem t98735_ok : checkTreeNode 12 85 11 [1,4,10,3,9,7,0,6,8,0,2] [] [] t98735 = true := by
  decide +kernel
def t98734 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t98734_ok : checkTreeNode 12 85 11 [1,4,0,3,9,7,0,6,8,0,2] [10] [] t98734 = true := by
  decide +kernel
def t98733 : CertTree := (.conflictDup 5 8 8 11)
theorem t98733_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,8,6,10,9,2] [] [] t98733 = true := by
  decide +kernel
def t98732 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t98732_ok : checkTreeNode 12 85 11 [1,4,0,3,10,7,8,6,0,9,2] [] [] t98732 = true := by
  decide +kernel
def t98731 : CertTree := (.conflictDup 1 3 6 8)
theorem t98731_ok : checkTreeNode 12 85 11 [1,4,10,3,0,7,8,6,0,9,2] [] [] t98731 = true := by
  decide +kernel
def t98730 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t98730_ok : checkTreeNode 12 85 11 [1,4,0,3,0,7,8,6,0,9,2] [10] [] t98730 = true := by
  decide +kernel
def t98729 : CertTree := (.advance 9 11 t137196)
theorem t98729_ok : checkTreeNode 12 85 11 [1,4,0,3,7,0,0,6,8,9,2] [] [] t98729 = true := by
  dsimp only [t98729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137196_ok]
  decide +kernel
def t98728 : CertTree := (.branch false t137192 [(2,t137193),(6,t137194),(9,t137195)])
theorem t98728_ok : checkTreeNode 12 85 11 [1,4,0,3,7,9,0,6,8,0,2] [] [] t98728 = true := by
  dsimp only [t98728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137192_ok,t137193_ok,t137194_ok,t137195_ok]
  decide +kernel
def t98727 : CertTree := (.advance 9 11 t137191)
theorem t98727_ok : checkTreeNode 12 85 11 [1,4,0,3,7,8,0,6,0,9,2] [] [] t98727 = true := by
  dsimp only [t98727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137191_ok]
  decide +kernel
def t98726 : CertTree := (.branch false t137187 [(2,t137188),(4,t137189),(5,t137190)])
theorem t98726_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,6,10,8,7,2] [] [] t98726 = true := by
  dsimp only [t98726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137187_ok,t137188_ok,t137189_ok,t137190_ok]
  decide +kernel
def t98725 : CertTree := (.branch false t137183 [(2,t137184),(4,t137185),(7,t137186)])
theorem t98725_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,6,0,8,7,2] [] [] t98725 = true := by
  dsimp only [t98725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137183_ok,t137184_ok,t137185_ok,t137186_ok]
  decide +kernel
def t98724 : CertTree := (.branch false t137179 [(2,t137180),(5,t137181),(7,t137182)])
theorem t98724_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,6,0,8,7,2] [] [] t98724 = true := by
  dsimp only [t98724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137179_ok,t137180_ok,t137181_ok,t137182_ok]
  decide +kernel
def t98723 : CertTree := (.conflictDup 1 4 8 11)
theorem t98723_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,6,0,8,7,2] [] [] t98723 = true := by
  decide +kernel
def t98722 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t98722_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,6,0,8,7,2] [10] [] t98722 = true := by
  decide +kernel
def t98721 : CertTree := (.branch false t137175 [(2,t137176),(4,t137177),(5,t137178)])
theorem t98721_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,6,8,10,7,2] [] [] t98721 = true := by
  dsimp only [t98721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137175_ok,t137176_ok,t137177_ok,t137178_ok]
  decide +kernel
def t98720 : CertTree := (.branch false t137171 [(2,t137172),(4,t137173),(8,t137174)])
theorem t98720_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,6,8,0,7,2] [] [] t98720 = true := by
  dsimp only [t98720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137171_ok,t137172_ok,t137173_ok,t137174_ok]
  decide +kernel
def t98719 : CertTree := (.branch false t137167 [(2,t137168),(5,t137169),(8,t137170)])
theorem t98719_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,6,8,0,7,2] [] [] t98719 = true := by
  dsimp only [t98719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137167_ok,t137168_ok,t137169_ok,t137170_ok]
  decide +kernel
def t98718 : CertTree := (.conflictDup 1 3 6 8)
theorem t98718_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,6,8,0,7,2] [] [] t98718 = true := by
  decide +kernel
def t98717 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98717_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,6,8,0,7,2] [10] [] t98717 = true := by
  decide +kernel
def t98716 : CertTree := (.branch false t137163 [(2,t137164),(4,t137165),(7,t137166)])
theorem t98716_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,6,0,10,7,2] [] [] t98716 = true := by
  dsimp only [t98716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137163_ok,t137164_ok,t137165_ok,t137166_ok]
  decide +kernel
def t98715 : CertTree := (.branch false t137159 [(2,t137160),(4,t137161),(8,t137162)])
theorem t98715_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,6,10,0,7,2] [] [] t98715 = true := by
  dsimp only [t98715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137159_ok,t137160_ok,t137161_ok,t137162_ok]
  decide +kernel
def t98714 : CertTree := (.branch false t137155 [(2,t137156),(7,t137157),(8,t137158)])
theorem t98714_ok : checkTreeNode 12 85 11 [1,4,0,3,10,8,6,0,0,7,2] [] [] t98714 = true := by
  dsimp only [t98714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137155_ok,t137156_ok,t137157_ok,t137158_ok]
  decide +kernel
def t98713 : CertTree := (.conflictDup 1 3 5 7)
theorem t98713_ok : checkTreeNode 12 85 11 [1,4,10,3,0,8,6,0,0,7,2] [] [] t98713 = true := by
  decide +kernel
def t98712 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t98712_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,6,0,0,7,2] [10] [] t98712 = true := by
  decide +kernel
def t98711 : CertTree := (.advance 3 5 t137154)
theorem t98711_ok : checkTreeNode 12 85 11 [1,4,0,3,8,0,6,0,10,7,2] [] [] t98711 = true := by
  dsimp only [t98711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137154_ok]
  decide +kernel
def t98710 : CertTree := (.advance 3 5 t137153)
theorem t98710_ok : checkTreeNode 12 85 11 [1,4,0,3,8,0,6,10,0,7,2] [] [] t98710 = true := by
  dsimp only [t98710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137153_ok]
  decide +kernel
def t98709 : CertTree := (.advance 3 5 t137152)
theorem t98709_ok : checkTreeNode 12 85 11 [1,4,0,3,8,10,6,0,0,7,2] [] [] t98709 = true := by
  dsimp only [t98709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137152_ok]
  decide +kernel
def t98708 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t98708_ok : checkTreeNode 12 85 11 [1,4,10,3,8,0,6,0,0,7,2] [] [] t98708 = true := by
  decide +kernel
def t98707 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t98707_ok : checkTreeNode 12 85 11 [1,4,0,3,8,0,6,0,0,7,2] [10] [] t98707 = true := by
  decide +kernel
def t98706 : CertTree := (.branch false t137148 [(2,t137149),(5,t137150),(7,t137151)])
theorem t98706_ok : checkTreeNode 12 85 11 [1,4,0,3,9,0,6,0,7,8,2] [] [] t98706 = true := by
  dsimp only [t98706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137148_ok,t137149_ok,t137150_ok,t137151_ok]
  decide +kernel
def t98705 : CertTree := (.conflictDup 5 7 8 10)
theorem t98705_ok : checkTreeNode 12 85 11 [1,4,0,3,0,10,6,8,7,9,2] [] [] t98705 = true := by
  decide +kernel
def t98704 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t98704_ok : checkTreeNode 12 85 11 [1,4,0,3,10,0,6,8,7,9,2] [] [] t98704 = true := by
  decide +kernel
def t98703 : CertTree := (.conflictDup 0 4 8 11)
theorem t98703_ok : checkTreeNode 12 85 11 [1,4,10,3,0,0,6,8,7,9,2] [] [] t98703 = true := by
  decide +kernel
def t98702 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t98702_ok : checkTreeNode 12 85 11 [1,4,0,3,0,0,6,8,7,9,2] [10] [] t98702 = true := by
  decide +kernel
def t98701 : CertTree := (.conflictDup 6 8 8 10)
theorem t98701_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,6,10,7,9,2] [] [] t98701 = true := by
  decide +kernel
def t98700 : CertTree := (.conflictDup 4 6 8 11)
theorem t98700_ok : checkTreeNode 12 85 11 [1,4,0,3,10,8,6,0,7,9,2] [] [] t98700 = true := by
  decide +kernel
def t98699 : CertTree := (.conflictDup 0 4 8 11)
theorem t98699_ok : checkTreeNode 12 85 11 [1,4,10,3,0,8,6,0,7,9,2] [] [] t98699 = true := by
  decide +kernel
def t98698 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t98698_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,6,0,7,9,2] [10] [] t98698 = true := by
  decide +kernel
def t98697 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t98697_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,6,9,7,10,2] [] [] t98697 = true := by
  decide +kernel
def t98696 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c5a8c34518828c2)] [])
theorem t98696_ok : checkTreeNode 12 85 11 [1,4,0,3,10,8,6,9,7,0,2] [] [] t98696 = true := by
  decide +kernel
def t98695 : CertTree := (.conflictDup 0 3 6 8)
theorem t98695_ok : checkTreeNode 12 85 11 [1,4,10,3,0,8,6,9,7,0,2] [] [] t98695 = true := by
  decide +kernel
def t98694 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t98694_ok : checkTreeNode 12 85 11 [1,4,0,3,0,8,6,9,7,0,2] [10] [] t98694 = true := by
  decide +kernel
def t98693 : CertTree := (.conflictDup 3 5 9 11)
theorem t98693_ok : checkTreeNode 12 85 11 [1,4,0,3,9,8,6,0,7,10,2] [] [] t98693 = true := by
  decide +kernel
def t98692 : CertTree := (.conflictDup 4 6 7 9)
theorem t98692_ok : checkTreeNode 12 85 11 [1,4,0,3,9,8,6,10,7,0,2] [] [] t98692 = true := by
  decide +kernel
def t98691 : CertTree := (.conflictDup 1 3 5 7)
theorem t98691_ok : checkTreeNode 12 85 11 [1,4,10,3,9,8,6,0,7,0,2] [] [] t98691 = true := by
  decide +kernel
def t98690 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t98690_ok : checkTreeNode 12 85 11 [1,4,0,3,9,8,6,0,7,0,2] [10] [] t98690 = true := by
  decide +kernel
def t98689 : CertTree := (.conflictDup 4 6 8 10)
theorem t98689_ok : checkTreeNode 12 85 11 [1,4,0,3,8,9,6,0,7,10,2] [] [] t98689 = true := by
  decide +kernel
def t98688 : CertTree := (.conflictDup 4 6 7 9)
theorem t98688_ok : checkTreeNode 12 85 11 [1,4,0,3,8,9,6,10,7,0,2] [] [] t98688 = true := by
  decide +kernel
def t98687 : CertTree := (.conflictDup 0 3 5 7)
theorem t98687_ok : checkTreeNode 12 85 11 [1,4,10,3,8,9,6,0,7,0,2] [] [] t98687 = true := by
  decide +kernel
def t98686 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t98686_ok : checkTreeNode 12 85 11 [1,4,0,3,8,9,6,0,7,0,2] [10] [] t98686 = true := by
  decide +kernel
def t60847 : CertTree := (.advance 9 11 t98748)
theorem t60847_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,0,6,9,8,2] [] [] t60847 = true := by
  dsimp only [t60847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98748_ok]
  decide +kernel
def t60846 : CertTree := (.advance 9 11 t98747)
theorem t60846_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,9,6,0,8,2] [] [] t60846 = true := by
  dsimp only [t60846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98747_ok]
  decide +kernel
def t60845 : CertTree := (.advance 9 11 t98746)
theorem t60845_ok : checkTreeNode 12 85 10 [1,4,0,3,9,7,0,6,0,8,2] [] [] t60845 = true := by
  dsimp only [t60845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98746_ok]
  decide +kernel
def t60844 : CertTree := (.dual 10000 [(1429,p 0xb92941120e61a3148),(1428,p 0xa9294111ce61a2948)] [])
theorem t60844_ok : checkTreeNode 12 85 10 [1,4,9,3,0,7,0,6,0,8,2] [] [] t60844 = true := by
  decide +kernel
def t60843 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60843_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,0,6,0,8,2] [9] [] t60843 = true := by
  decide +kernel
def t60842 : CertTree := (.branch false t98742 [(2,t98743),(4,t98744),(6,t98745)])
theorem t60842_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,0,6,8,9,2] [] [] t60842 = true := by
  dsimp only [t60842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98742_ok,t98743_ok,t98744_ok,t98745_ok]
  decide +kernel
def t60841 : CertTree := (.branch false t98738 [(2,t98739),(4,t98740),(9,t98741)])
theorem t60841_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,9,6,8,0,2] [] [] t60841 = true := by
  dsimp only [t60841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98738_ok,t98739_ok,t98740_ok,t98741_ok]
  decide +kernel
def t60840 : CertTree := (.branch false t98734 [(2,t98735),(6,t98736),(9,t98737)])
theorem t60840_ok : checkTreeNode 12 85 10 [1,4,0,3,9,7,0,6,8,0,2] [] [] t60840 = true := by
  dsimp only [t60840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98734_ok,t98735_ok,t98736_ok,t98737_ok]
  decide +kernel
def t60839 : CertTree := (.conflictDup 0 3 7 9)
theorem t60839_ok : checkTreeNode 12 85 10 [1,4,9,3,0,7,0,6,8,0,2] [] [] t60839 = true := by
  decide +kernel
def t60838 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t60838_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,0,6,8,0,2] [9] [] t60838 = true := by
  decide +kernel
def t60837 : CertTree := (.branch false t98730 [(2,t98731),(4,t98732),(8,t98733)])
theorem t60837_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,8,6,0,9,2] [] [] t60837 = true := by
  dsimp only [t60837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98730_ok,t98731_ok,t98732_ok,t98733_ok]
  decide +kernel
def t60836 : CertTree := (.conflictDup 5 7 7 9)
theorem t60836_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,8,6,9,0,2] [] [] t60836 = true := by
  decide +kernel
def t60835 : CertTree := (.dual 9998 [(769,p 0x5d72d2816938b4984a4a3c618830c2),(1154,p 0x5a94)] [])
theorem t60835_ok : checkTreeNode 12 85 10 [1,4,0,3,9,7,8,6,0,0,2] [] [] t60835 = true := by
  decide +kernel
def t60834 : CertTree := (.conflictDup 0 3 6 8)
theorem t60834_ok : checkTreeNode 12 85 10 [1,4,9,3,0,7,8,6,0,0,2] [] [] t60834 = true := by
  decide +kernel
def t60833 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t60833_ok : checkTreeNode 12 85 10 [1,4,0,3,0,7,8,6,0,0,2] [9] [] t60833 = true := by
  decide +kernel
def t60832 : CertTree := (.conflictDup 3 5 9 11)
theorem t60832_ok : checkTreeNode 12 85 10 [1,4,0,3,8,7,0,6,0,9,2] [] [] t60832 = true := by
  decide +kernel
def t60831 : CertTree := (.conflictDup 4 6 7 9)
theorem t60831_ok : checkTreeNode 12 85 10 [1,4,0,3,8,7,0,6,9,0,2] [] [] t60831 = true := by
  decide +kernel
def t60830 : CertTree := (.conflictDup 4 6 6 8)
theorem t60830_ok : checkTreeNode 12 85 10 [1,4,0,3,8,7,9,6,0,0,2] [] [] t60830 = true := by
  decide +kernel
def t60829 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t60829_ok : checkTreeNode 12 85 10 [1,4,9,3,8,7,0,6,0,0,2] [] [] t60829 = true := by
  decide +kernel
def t60828 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t60828_ok : checkTreeNode 12 85 10 [1,4,0,3,8,7,0,6,0,0,2] [9] [] t60828 = true := by
  decide +kernel
def t60827 : CertTree := (.advance 3 5 t98729)
theorem t60827_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,0,6,8,9,2] [] [] t60827 = true := by
  dsimp only [t60827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98729_ok]
  decide +kernel
def t60826 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2),(1111,p 0x5294)] [])
theorem t60826_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,9,6,8,0,2] [] [] t60826 = true := by
  decide +kernel
def t60825 : CertTree := (.advance 3 5 t98728)
theorem t60825_ok : checkTreeNode 12 85 10 [1,4,0,3,7,9,0,6,8,0,2] [] [] t60825 = true := by
  dsimp only [t60825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98728_ok]
  decide +kernel
def t60824 : CertTree := (.conflictDup 0 3 7 9)
theorem t60824_ok : checkTreeNode 12 85 10 [1,4,9,3,7,0,0,6,8,0,2] [] [] t60824 = true := by
  decide +kernel
def t60823 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t60823_ok : checkTreeNode 12 85 10 [1,4,0,3,7,0,0,6,8,0,2] [9] [] t60823 = true := by
  decide +kernel
def t60822 : CertTree := (.advance 3 5 t98727)
theorem t60822_ok : checkTreeNode 12 85 10 [1,4,0,3,7,8,0,6,0,9,2] [] [] t60822 = true := by
  dsimp only [t60822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98727_ok]
  decide +kernel
def t60821 : CertTree := (.conflictDup 4 6 7 9)
theorem t60821_ok : checkTreeNode 12 85 10 [1,4,0,3,7,8,0,6,9,0,2] [] [] t60821 = true := by
  decide +kernel
def t60820 : CertTree := (.conflictDup 4 6 6 8)
theorem t60820_ok : checkTreeNode 12 85 10 [1,4,0,3,7,8,9,6,0,0,2] [] [] t60820 = true := by
  decide +kernel
def t60819 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t60819_ok : checkTreeNode 12 85 10 [1,4,9,3,7,8,0,6,0,0,2] [] [] t60819 = true := by
  decide +kernel
def t60818 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t60818_ok : checkTreeNode 12 85 10 [1,4,0,3,7,8,0,6,0,0,2] [9] [] t60818 = true := by
  decide +kernel
def t60817 : CertTree := (.branch false t98722 [(2,t98723),(4,t98724),(5,t98725),(7,t98726)])
theorem t60817_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,6,0,8,7,2] [] [] t60817 = true := by
  dsimp only [t60817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98722_ok,t98723_ok,t98724_ok,t98725_ok,t98726_ok]
  decide +kernel
def t60816 : CertTree := (.branch false t98717 [(2,t98718),(4,t98719),(5,t98720),(8,t98721)])
theorem t60816_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,6,8,0,7,2] [] [] t60816 = true := by
  dsimp only [t60816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98717_ok,t98718_ok,t98719_ok,t98720_ok,t98721_ok]
  decide +kernel
def t60815 : CertTree := (.branch false t98712 [(2,t98713),(4,t98714),(7,t98715),(8,t98716)])
theorem t60815_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,6,0,0,7,2] [] [] t60815 = true := by
  dsimp only [t60815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98712_ok,t98713_ok,t98714_ok,t98715_ok,t98716_ok]
  decide +kernel
def t60814 : CertTree := (.branch false t98707 [(2,t98708),(5,t98709),(7,t98710),(8,t98711)])
theorem t60814_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,6,0,0,7,2] [] [] t60814 = true := by
  dsimp only [t60814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98707_ok,t98708_ok,t98709_ok,t98710_ok,t98711_ok]
  decide +kernel
def t60813 : CertTree := (.conflictDup 6 8 8 10)
theorem t60813_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,6,9,7,8,2] [] [] t60813 = true := by
  decide +kernel
def t60812 : CertTree := (.conflictDup 5 7 8 10)
theorem t60812_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,6,0,7,8,2] [] [] t60812 = true := by
  decide +kernel
def t60811 : CertTree := (.advance 9 11 t98706)
theorem t60811_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,6,0,7,8,2] [] [] t60811 = true := by
  dsimp only [t60811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98706_ok]
  decide +kernel
def t60810 : CertTree := (.conflictDup 0 4 8 11)
theorem t60810_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,6,0,7,8,2] [] [] t60810 = true := by
  decide +kernel
def t60809 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t60809_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,6,0,7,8,2] [9] [] t60809 = true := by
  decide +kernel
def t60808 : CertTree := (.branch false t98702 [(2,t98703),(4,t98704),(5,t98705)])
theorem t60808_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,6,8,7,9,2] [] [] t60808 = true := by
  dsimp only [t60808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98702_ok,t98703_ok,t98704_ok,t98705_ok]
  decide +kernel
def t60807 : CertTree := (.conflictDup 5 7 7 9)
theorem t60807_ok : checkTreeNode 12 85 10 [1,4,0,3,0,9,6,8,7,0,2] [] [] t60807 = true := by
  decide +kernel
def t60806 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2),(1111,p 0x5294)] [])
theorem t60806_ok : checkTreeNode 12 85 10 [1,4,0,3,9,0,6,8,7,0,2] [] [] t60806 = true := by
  decide +kernel
def t60805 : CertTree := (.conflictDup 0 3 6 8)
theorem t60805_ok : checkTreeNode 12 85 10 [1,4,9,3,0,0,6,8,7,0,2] [] [] t60805 = true := by
  decide +kernel
def t60804 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t60804_ok : checkTreeNode 12 85 10 [1,4,0,3,0,0,6,8,7,0,2] [9] [] t60804 = true := by
  decide +kernel
def t60803 : CertTree := (.branch false t98698 [(2,t98699),(4,t98700),(7,t98701)])
theorem t60803_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,6,0,7,9,2] [] [] t60803 = true := by
  dsimp only [t60803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98698_ok,t98699_ok,t98700_ok,t98701_ok]
  decide +kernel
def t60802 : CertTree := (.branch false t98694 [(2,t98695),(4,t98696),(9,t98697)])
theorem t60802_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,6,9,7,0,2] [] [] t60802 = true := by
  dsimp only [t60802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98694_ok,t98695_ok,t98696_ok,t98697_ok]
  decide +kernel
def t60801 : CertTree := (.branch false t98690 [(2,t98691),(7,t98692),(9,t98693)])
theorem t60801_ok : checkTreeNode 12 85 10 [1,4,0,3,9,8,6,0,7,0,2] [] [] t60801 = true := by
  dsimp only [t60801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98690_ok,t98691_ok,t98692_ok,t98693_ok]
  decide +kernel
def t60800 : CertTree := (.conflictDup 0 3 5 7)
theorem t60800_ok : checkTreeNode 12 85 10 [1,4,9,3,0,8,6,0,7,0,2] [] [] t60800 = true := by
  decide +kernel
def t60799 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t60799_ok : checkTreeNode 12 85 10 [1,4,0,3,0,8,6,0,7,0,2] [9] [] t60799 = true := by
  decide +kernel
def t60798 : CertTree := (.conflictDup 3 5 9 11)
theorem t60798_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,6,0,7,9,2] [] [] t60798 = true := by
  decide +kernel
def t60797 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2),(1111,p 0x5294)] [])
theorem t60797_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,6,9,7,0,2] [] [] t60797 = true := by
  decide +kernel
def t60796 : CertTree := (.branch false t98686 [(2,t98687),(7,t98688),(9,t98689)])
theorem t60796_ok : checkTreeNode 12 85 10 [1,4,0,3,8,9,6,0,7,0,2] [] [] t60796 = true := by
  dsimp only [t60796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98686_ok,t98687_ok,t98688_ok,t98689_ok]
  decide +kernel
def t60795 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t60795_ok : checkTreeNode 12 85 10 [1,4,9,3,8,0,6,0,7,0,2] [] [] t60795 = true := by
  decide +kernel
def t60794 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t60794_ok : checkTreeNode 12 85 10 [1,4,0,3,8,0,6,0,7,0,2] [9] [] t60794 = true := by
  decide +kernel
def t32301 : CertTree := (.branch false t60843 [(2,t60844),(4,t60845),(6,t60846),(8,t60847)])
theorem t32301_ok : checkTreeNode 12 85 9 [1,4,0,3,0,7,0,6,0,8,2] [] [] t32301 = true := by
  dsimp only [t32301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60843_ok,t60844_ok,t60845_ok,t60846_ok,t60847_ok]
  decide +kernel
def t32300 : CertTree := (.branch false t60838 [(2,t60839),(4,t60840),(6,t60841),(9,t60842)])
theorem t32300_ok : checkTreeNode 12 85 9 [1,4,0,3,0,7,0,6,8,0,2] [] [] t32300 = true := by
  dsimp only [t32300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60838_ok,t60839_ok,t60840_ok,t60841_ok,t60842_ok]
  decide +kernel
def t32299 : CertTree := (.branch false t60833 [(2,t60834),(4,t60835),(8,t60836),(9,t60837)])
theorem t32299_ok : checkTreeNode 12 85 9 [1,4,0,3,0,7,8,6,0,0,2] [] [] t32299 = true := by
  dsimp only [t32299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60833_ok,t60834_ok,t60835_ok,t60836_ok,t60837_ok]
  decide +kernel
def t32298 : CertTree := (.branch false t60828 [(2,t60829),(6,t60830),(8,t60831),(9,t60832)])
theorem t32298_ok : checkTreeNode 12 85 9 [1,4,0,3,8,7,0,6,0,0,2] [] [] t32298 = true := by
  dsimp only [t32298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60828_ok,t60829_ok,t60830_ok,t60831_ok,t60832_ok]
  decide +kernel
def t32297 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t32297_ok : checkTreeNode 12 85 9 [1,4,8,3,0,7,0,6,0,0,2] [] [] t32297 = true := by
  decide +kernel
def t32296 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t32296_ok : checkTreeNode 12 85 9 [1,4,0,3,0,7,0,6,0,0,2] [8] [] t32296 = true := by
  decide +kernel
def t32295 : CertTree := (.conflictDup 3 5 9 11)
theorem t32295_ok : checkTreeNode 12 85 9 [1,4,0,3,7,0,0,6,0,8,2] [] [] t32295 = true := by
  decide +kernel
def t32294 : CertTree := (.branch false t60823 [(2,t60824),(5,t60825),(6,t60826),(9,t60827)])
theorem t32294_ok : checkTreeNode 12 85 9 [1,4,0,3,7,0,0,6,8,0,2] [] [] t32294 = true := by
  dsimp only [t32294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60823_ok,t60824_ok,t60825_ok,t60826_ok,t60827_ok]
  decide +kernel
def t32293 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t32293_ok : checkTreeNode 12 85 9 [1,4,0,3,7,0,8,6,0,0,2] [] [] t32293 = true := by
  decide +kernel
def t32292 : CertTree := (.branch false t60818 [(2,t60819),(6,t60820),(8,t60821),(9,t60822)])
theorem t32292_ok : checkTreeNode 12 85 9 [1,4,0,3,7,8,0,6,0,0,2] [] [] t32292 = true := by
  dsimp only [t32292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60818_ok,t60819_ok,t60820_ok,t60821_ok,t60822_ok]
  decide +kernel
def t32291 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t32291_ok : checkTreeNode 12 85 9 [1,4,8,3,7,0,0,6,0,0,2] [] [] t32291 = true := by
  decide +kernel
def t32290 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t32290_ok : checkTreeNode 12 85 9 [1,4,0,3,7,0,0,6,0,0,2] [8] [] t32290 = true := by
  decide +kernel
def t32289 : CertTree := (.advance 9 11 t60817)
theorem t32289_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,6,0,8,7,2] [] [] t32289 = true := by
  dsimp only [t32289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60817_ok]
  decide +kernel
def t32288 : CertTree := (.advance 9 11 t60816)
theorem t32288_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,6,8,0,7,2] [] [] t32288 = true := by
  dsimp only [t32288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60816_ok]
  decide +kernel
def t32287 : CertTree := (.advance 9 11 t60815)
theorem t32287_ok : checkTreeNode 12 85 9 [1,4,0,3,0,8,6,0,0,7,2] [] [] t32287 = true := by
  dsimp only [t32287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60815_ok]
  decide +kernel
def t32286 : CertTree := (.advance 9 11 t60814)
theorem t32286_ok : checkTreeNode 12 85 9 [1,4,0,3,8,0,6,0,0,7,2] [] [] t32286 = true := by
  dsimp only [t32286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60814_ok]
  decide +kernel
def t32285 : CertTree := (.dual 10001 [(1667,p 0x1744841c79a2948),(1666,p 0x1744841c7962948),(834,p 0x1121071e294a),(833,p 0x44841c294a)] [])
theorem t32285_ok : checkTreeNode 12 85 9 [1,4,8,3,0,0,6,0,0,7,2] [] [] t32285 = true := by
  decide +kernel
def t32284 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t32284_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,6,0,0,7,2] [8] [] t32284 = true := by
  decide +kernel
def t32283 : CertTree := (.branch false t60809 [(2,t60810),(4,t60811),(5,t60812),(7,t60813)])
theorem t32283_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,6,0,7,8,2] [] [] t32283 = true := by
  dsimp only [t32283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60809_ok,t60810_ok,t60811_ok,t60812_ok,t60813_ok]
  decide +kernel
def t32282 : CertTree := (.branch false t60804 [(2,t60805),(4,t60806),(5,t60807),(9,t60808)])
theorem t32282_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,6,8,7,0,2] [] [] t32282 = true := by
  dsimp only [t32282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60804_ok,t60805_ok,t60806_ok,t60807_ok,t60808_ok]
  decide +kernel
def t32281 : CertTree := (.branch false t60799 [(2,t60800),(4,t60801),(7,t60802),(9,t60803)])
theorem t32281_ok : checkTreeNode 12 85 9 [1,4,0,3,0,8,6,0,7,0,2] [] [] t32281 = true := by
  dsimp only [t32281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60799_ok,t60800_ok,t60801_ok,t60802_ok,t60803_ok]
  decide +kernel
def t32280 : CertTree := (.branch false t60794 [(2,t60795),(5,t60796),(7,t60797),(9,t60798)])
theorem t32280_ok : checkTreeNode 12 85 9 [1,4,0,3,8,0,6,0,7,0,2] [] [] t32280 = true := by
  dsimp only [t32280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60794_ok,t60795_ok,t60796_ok,t60797_ok,t60798_ok]
  decide +kernel
def t32279 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t32279_ok : checkTreeNode 12 85 9 [1,4,8,3,0,0,6,0,7,0,2] [] [] t32279 = true := by
  decide +kernel
def t32278 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t32278_ok : checkTreeNode 12 85 9 [1,4,0,3,0,0,6,0,7,0,2] [8] [] t32278 = true := by
  decide +kernel
def t16169 : CertTree := (.branch false t32296 [(2,t32297),(4,t32298),(6,t32299),(8,t32300),(9,t32301)])
theorem t16169_ok : checkTreeNode 12 85 8 [1,4,0,3,0,7,0,6,0,0,2] [] [] t16169 = true := by
  dsimp only [t16169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32296_ok,t32297_ok,t32298_ok,t32299_ok,t32300_ok,t32301_ok]
  decide +kernel
def t16168 : CertTree := (.branch false t32290 [(2,t32291),(5,t32292),(6,t32293),(8,t32294),(9,t32295)])
theorem t16168_ok : checkTreeNode 12 85 8 [1,4,0,3,7,0,0,6,0,0,2] [] [] t16168 = true := by
  dsimp only [t16168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32290_ok,t32291_ok,t32292_ok,t32293_ok,t32294_ok,t32295_ok]
  decide +kernel
def t16167 : CertTree := (.dual 10000 [(833,p 0xbae5a504d13c62902946),(417,p 0xbae4a504513452902946),(417,p 0x5d725282279a2948),(416,p 0x1725292279a2948),(417,p 0x172529226962948)] [])
theorem t16167_ok : checkTreeNode 12 85 8 [1,4,7,3,0,0,0,6,0,0,2] [] [] t16167 = true := by
  decide +kernel
def t16166 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t16166_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,0,6,0,0,2] [7] [] t16166 = true := by
  decide +kernel
def t16165 : CertTree := (.branch false t32284 [(2,t32285),(4,t32286),(5,t32287),(7,t32288),(8,t32289)])
theorem t16165_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,6,0,0,7,2] [] [] t16165 = true := by
  dsimp only [t16165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32284_ok,t32285_ok,t32286_ok,t32287_ok,t32288_ok,t32289_ok]
  decide +kernel
def t16164 : CertTree := (.branch false t32278 [(2,t32279),(4,t32280),(5,t32281),(7,t32282),(9,t32283)])
theorem t16164_ok : checkTreeNode 12 85 8 [1,4,0,3,0,0,6,0,7,0,2] [] [] t16164 = true := by
  dsimp only [t16164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32278_ok,t32279_ok,t32280_ok,t32281_ok,t32282_ok,t32283_ok]
  decide +kernel
end Pure12L85
