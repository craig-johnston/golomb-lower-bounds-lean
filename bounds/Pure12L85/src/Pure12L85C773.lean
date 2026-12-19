import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211231 : CertTree := (.conflictDup 2 4 6 9)
theorem t211231_ok : checkTreeNode 12 85 20 [1,7,19,9,4,11,10,6,12,2,3] [] [] t211231 = true := by
  decide +kernel
def t211230 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211230_ok : checkTreeNode 12 85 20 [1,7,0,9,4,11,10,6,12,2,3] [19] [] t211230 = true := by
  decide +kernel
def t211151 : CertTree := (.branch false t211230 [(2,t211231)])
theorem t211151_ok : checkTreeNode 12 85 19 [1,7,0,9,4,11,10,6,12,2,3] [] [] t211151 = true := by
  dsimp only [t211151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211230_ok,t211231_ok]
  decide +kernel
def t210975 : CertTree := (.advance 7 9 t211151)
theorem t210975_ok : checkTreeNode 12 85 18 [1,7,0,9,4,11,10,6,12,2,3] [] [] t210975 = true := by
  dsimp only [t210975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211151_ok]
  decide +kernel
def t210411 : CertTree := (.advance 8 11 t210975)
theorem t210411_ok : checkTreeNode 12 85 17 [1,7,0,9,4,11,10,6,12,2,3] [] [] t210411 = true := by
  dsimp only [t210411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210975_ok]
  decide +kernel
def t208862 : CertTree := (.advance 6 8 t210411)
theorem t208862_ok : checkTreeNode 12 85 16 [1,7,0,9,4,11,10,6,12,2,3] [] [] t208862 = true := by
  dsimp only [t208862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210411_ok]
  decide +kernel
def t208861 : CertTree := (.conflictDup 0 3 8 11)
theorem t208861_ok : checkTreeNode 12 85 16 [1,10,9,0,4,8,6,7,15,2,3] [] [] t208861 = true := by
  decide +kernel
def t208860 : CertTree := (.conflictDup 1 3 3 5)
theorem t208860_ok : checkTreeNode 12 85 16 [1,10,9,15,4,8,6,7,0,2,3] [] [] t208860 = true := by
  decide +kernel
def t208859 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208859_ok : checkTreeNode 12 85 16 [1,10,9,0,4,8,6,7,0,2,3] [15] [] t208859 = true := by
  decide +kernel
def t208858 : CertTree := (.conflictDup 1 3 8 11)
theorem t208858_ok : checkTreeNode 12 85 16 [1,8,12,14,4,7,6,10,15,2,3] [] [] t208858 = true := by
  decide +kernel
def t208857 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208857_ok : checkTreeNode 12 85 16 [1,8,12,14,4,7,6,10,0,2,3] [15] [] t208857 = true := by
  decide +kernel
def t203725 : CertTree := (.advance 4 6 t208862)
theorem t203725_ok : checkTreeNode 12 85 15 [1,7,0,9,4,11,10,6,12,2,3] [] [] t203725 = true := by
  dsimp only [t203725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208862_ok]
  decide +kernel
def t203724 : CertTree := (.conflictDup 2 4 7 9)
theorem t203724_ok : checkTreeNode 12 85 15 [1,10,8,13,4,0,6,14,7,2,3] [] [] t203724 = true := by
  decide +kernel
def t203723 : CertTree := (.conflictDup 1 3 4 6)
theorem t203723_ok : checkTreeNode 12 85 15 [1,10,8,13,4,14,6,0,7,2,3] [] [] t203723 = true := by
  decide +kernel
def t203722 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203722_ok : checkTreeNode 12 85 15 [1,10,8,13,4,0,6,0,7,2,3] [14] [] t203722 = true := by
  decide +kernel
def t203721 : CertTree := (.branch false t208859 [(3,t208860),(8,t208861)])
theorem t203721_ok : checkTreeNode 12 85 15 [1,10,9,0,4,8,6,7,0,2,3] [] [] t203721 = true := by
  dsimp only [t203721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208859_ok,t208860_ok,t208861_ok]
  decide +kernel
def t203720 : CertTree := (.conflictDup 0 3 8 11)
theorem t203720_ok : checkTreeNode 12 85 15 [1,8,10,12,4,11,6,7,14,2,3] [] [] t203720 = true := by
  decide +kernel
def t203719 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203719_ok : checkTreeNode 12 85 15 [1,8,10,12,4,11,6,7,0,2,3] [14] [] t203719 = true := by
  decide +kernel
def t203718 : CertTree := (.conflictDup 6 8 8 10)
theorem t203718_ok : checkTreeNode 12 85 15 [1,8,12,0,4,7,6,10,14,2,3] [] [] t203718 = true := by
  decide +kernel
def t203717 : CertTree := (.branch false t208857 [(8,t208858)])
theorem t203717_ok : checkTreeNode 12 85 15 [1,8,12,14,4,7,6,10,0,2,3] [] [] t203717 = true := by
  dsimp only [t203717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208857_ok,t208858_ok]
  decide +kernel
def t203716 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203716_ok : checkTreeNode 12 85 15 [1,8,12,0,4,7,6,10,0,2,3] [14] [] t203716 = true := by
  decide +kernel
def t191405 : CertTree := (.advance 8 10 t203725)
theorem t191405_ok : checkTreeNode 12 85 14 [1,7,0,9,4,11,10,6,12,2,3] [] [] t191405 = true := by
  dsimp only [t191405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203725_ok]
  decide +kernel
def t191404 : CertTree := (.conflictDup 3 6 7 11)
theorem t191404_ok : checkTreeNode 12 85 14 [1,0,8,11,4,10,6,13,7,2,3] [] [] t191404 = true := by
  decide +kernel
def t191403 : CertTree := (.conflictDup 0 2 4 6)
theorem t191403_ok : checkTreeNode 12 85 14 [1,13,8,11,4,10,6,0,7,2,3] [] [] t191403 = true := by
  decide +kernel
def t191402 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191402_ok : checkTreeNode 12 85 14 [1,0,8,11,4,10,6,0,7,2,3] [13] [] t191402 = true := by
  decide +kernel
def t191401 : CertTree := (.conflictDup 3 6 7 11)
theorem t191401_ok : checkTreeNode 12 85 14 [1,0,8,10,4,11,6,13,7,2,3] [] [] t191401 = true := by
  decide +kernel
def t191400 : CertTree := (.conflictDup 1 3 4 7)
theorem t191400_ok : checkTreeNode 12 85 14 [1,13,8,10,4,11,6,0,7,2,3] [] [] t191400 = true := by
  decide +kernel
def t191399 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191399_ok : checkTreeNode 12 85 14 [1,0,8,10,4,11,6,0,7,2,3] [13] [] t191399 = true := by
  decide +kernel
def t191398 : CertTree := (.conflictDup 0 3 6 8)
theorem t191398_ok : checkTreeNode 12 85 14 [1,10,8,0,4,0,6,13,7,2,3] [] [] t191398 = true := by
  decide +kernel
def t191397 : CertTree := (.conflictDup 0 3 5 7)
theorem t191397_ok : checkTreeNode 12 85 14 [1,10,8,0,4,13,6,0,7,2,3] [] [] t191397 = true := by
  decide +kernel
def t191396 : CertTree := (.branch false t203722 [(5,t203723),(7,t203724)])
theorem t191396_ok : checkTreeNode 12 85 14 [1,10,8,13,4,0,6,0,7,2,3] [] [] t191396 = true := by
  dsimp only [t191396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203722_ok,t203723_ok,t203724_ok]
  decide +kernel
def t191395 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t191395_ok : checkTreeNode 12 85 14 [1,10,8,0,4,0,6,0,7,2,3] [13] [] t191395 = true := by
  decide +kernel
def t191394 : CertTree := (.advance 5 7 t203721)
theorem t191394_ok : checkTreeNode 12 85 14 [1,10,9,0,4,8,6,7,0,2,3] [] [] t191394 = true := by
  dsimp only [t191394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203721_ok]
  decide +kernel
def t191393 : CertTree := (.branch false t203719 [(8,t203720)])
theorem t191393_ok : checkTreeNode 12 85 14 [1,8,10,12,4,11,6,7,0,2,3] [] [] t191393 = true := by
  dsimp only [t191393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203719_ok,t203720_ok]
  decide +kernel
def t191392 : CertTree := (.branch false t203716 [(3,t203717),(8,t203718)])
theorem t191392_ok : checkTreeNode 12 85 14 [1,8,12,0,4,7,6,10,0,2,3] [] [] t191392 = true := by
  dsimp only [t191392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203716_ok,t203717_ok,t203718_ok]
  decide +kernel
def t166898 : CertTree := (.conflictDup 4 6 8 11)
theorem t166898_ok : checkTreeNode 12 85 13 [1,7,0,10,4,12,9,6,11,2,3] [] [] t166898 = true := by
  decide +kernel
def t166897 : CertTree := (.conflictDup 2 4 7 11)
theorem t166897_ok : checkTreeNode 12 85 13 [1,7,12,10,4,0,9,6,11,2,3] [] [] t166897 = true := by
  decide +kernel
def t166896 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t166896_ok : checkTreeNode 12 85 13 [1,7,0,10,4,0,9,6,11,2,3] [12] [] t166896 = true := by
  decide +kernel
def t166895 : CertTree := (.conflictDup 3 5 8 10)
theorem t166895_ok : checkTreeNode 12 85 13 [1,7,11,10,4,0,9,6,12,2,3] [] [] t166895 = true := by
  decide +kernel
def t166894 : CertTree := (.conflictDup 2 4 5 7)
theorem t166894_ok : checkTreeNode 12 85 13 [1,7,11,10,4,12,9,6,0,2,3] [] [] t166894 = true := by
  decide +kernel
def t166893 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166893_ok : checkTreeNode 12 85 13 [1,7,11,10,4,0,9,6,0,2,3] [12] [] t166893 = true := by
  decide +kernel
def t166892 : CertTree := (.conflictDup 4 7 7 11)
theorem t166892_ok : checkTreeNode 12 85 13 [1,7,0,11,4,9,10,6,12,2,3] [] [] t166892 = true := by
  decide +kernel
def t166891 : CertTree := (.conflictDup 1 3 5 7)
theorem t166891_ok : checkTreeNode 12 85 13 [1,7,12,11,4,9,10,6,0,2,3] [] [] t166891 = true := by
  decide +kernel
def t166890 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166890_ok : checkTreeNode 12 85 13 [1,7,0,11,4,9,10,6,0,2,3] [12] [] t166890 = true := by
  decide +kernel
def t166889 : CertTree := (.conflictDup 6 8 8 11)
theorem t166889_ok : checkTreeNode 12 85 13 [1,7,0,10,4,9,11,6,12,2,3] [] [] t166889 = true := by
  decide +kernel
def t166888 : CertTree := (.conflictDup 2 5 5 8)
theorem t166888_ok : checkTreeNode 12 85 13 [1,7,12,10,4,9,11,6,0,2,3] [] [] t166888 = true := by
  decide +kernel
def t166887 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166887_ok : checkTreeNode 12 85 13 [1,7,0,10,4,9,11,6,0,2,3] [12] [] t166887 = true := by
  decide +kernel
def t166886 : CertTree := (.conflictDup 3 5 8 10)
theorem t166886_ok : checkTreeNode 12 85 13 [1,7,11,10,4,9,0,6,12,2,3] [] [] t166886 = true := by
  decide +kernel
def t166885 : CertTree := (.conflictDup 1 3 6 8)
theorem t166885_ok : checkTreeNode 12 85 13 [1,7,11,10,4,9,12,6,0,2,3] [] [] t166885 = true := by
  decide +kernel
def t166884 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166884_ok : checkTreeNode 12 85 13 [1,7,11,10,4,9,0,6,0,2,3] [12] [] t166884 = true := by
  decide +kernel
def t166883 : CertTree := (.conflictDup 1 3 8 11)
theorem t166883_ok : checkTreeNode 12 85 13 [1,7,10,11,4,9,0,6,12,2,3] [] [] t166883 = true := by
  decide +kernel
def t166882 : CertTree := (.conflictDup 0 3 6 8)
theorem t166882_ok : checkTreeNode 12 85 13 [1,7,10,11,4,9,12,6,0,2,3] [] [] t166882 = true := by
  decide +kernel
def t166881 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166881_ok : checkTreeNode 12 85 13 [1,7,10,11,4,9,0,6,0,2,3] [12] [] t166881 = true := by
  decide +kernel
def t166880 : CertTree := (.advance 3 5 t191405)
theorem t166880_ok : checkTreeNode 12 85 13 [1,7,0,9,4,11,10,6,12,2,3] [] [] t166880 = true := by
  dsimp only [t166880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191405_ok]
  decide +kernel
def t166879 : CertTree := (.conflictDup 2 4 5 7)
theorem t166879_ok : checkTreeNode 12 85 13 [1,7,12,9,4,11,10,6,0,2,3] [] [] t166879 = true := by
  decide +kernel
def t166878 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166878_ok : checkTreeNode 12 85 13 [1,7,0,9,4,11,10,6,0,2,3] [12] [] t166878 = true := by
  decide +kernel
def t166877 : CertTree := (.conflictDup 2 4 7 10)
theorem t166877_ok : checkTreeNode 12 85 13 [1,7,11,9,4,0,10,6,12,2,3] [] [] t166877 = true := by
  decide +kernel
def t166876 : CertTree := (.conflictDup 4 6 6 8)
theorem t166876_ok : checkTreeNode 12 85 13 [1,7,11,9,4,12,10,6,0,2,3] [] [] t166876 = true := by
  decide +kernel
def t166875 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166875_ok : checkTreeNode 12 85 13 [1,7,11,9,4,0,10,6,0,2,3] [12] [] t166875 = true := by
  decide +kernel
def t166874 : CertTree := (.conflictDup 6 8 8 11)
theorem t166874_ok : checkTreeNode 12 85 13 [1,7,0,9,4,10,11,6,12,2,3] [] [] t166874 = true := by
  decide +kernel
def t166873 : CertTree := (.conflictDup 2 4 5 7)
theorem t166873_ok : checkTreeNode 12 85 13 [1,7,12,9,4,10,11,6,0,2,3] [] [] t166873 = true := by
  decide +kernel
def t166872 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166872_ok : checkTreeNode 12 85 13 [1,7,0,9,4,10,11,6,0,2,3] [12] [] t166872 = true := by
  decide +kernel
def t166871 : CertTree := (.conflictDup 4 6 8 10)
theorem t166871_ok : checkTreeNode 12 85 13 [1,7,11,9,4,10,0,6,12,2,3] [] [] t166871 = true := by
  decide +kernel
def t166870 : CertTree := (.conflictDup 1 3 6 8)
theorem t166870_ok : checkTreeNode 12 85 13 [1,7,11,9,4,10,12,6,0,2,3] [] [] t166870 = true := by
  decide +kernel
def t166869 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166869_ok : checkTreeNode 12 85 13 [1,7,11,9,4,10,0,6,0,2,3] [12] [] t166869 = true := by
  decide +kernel
def t166868 : CertTree := (.conflictDup 1 3 8 11)
theorem t166868_ok : checkTreeNode 12 85 13 [1,7,10,9,4,11,0,6,12,2,3] [] [] t166868 = true := by
  decide +kernel
def t166867 : CertTree := (.conflictDup 0 3 6 8)
theorem t166867_ok : checkTreeNode 12 85 13 [1,7,10,9,4,11,12,6,0,2,3] [] [] t166867 = true := by
  decide +kernel
def t166866 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166866_ok : checkTreeNode 12 85 13 [1,7,10,9,4,11,0,6,0,2,3] [12] [] t166866 = true := by
  decide +kernel
def t166865 : CertTree := (.conflictDup 0 3 8 11)
theorem t166865_ok : checkTreeNode 12 85 13 [1,7,9,11,4,10,0,6,12,2,3] [] [] t166865 = true := by
  decide +kernel
def t166864 : CertTree := (.conflictDup 0 4 5 8)
theorem t166864_ok : checkTreeNode 12 85 13 [1,7,9,11,4,10,12,6,0,2,3] [] [] t166864 = true := by
  decide +kernel
def t166863 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166863_ok : checkTreeNode 12 85 13 [1,7,9,11,4,10,0,6,0,2,3] [12] [] t166863 = true := by
  decide +kernel
def t166862 : CertTree := (.conflictDup 0 3 8 11)
theorem t166862_ok : checkTreeNode 12 85 13 [1,7,9,10,4,11,0,6,12,2,3] [] [] t166862 = true := by
  decide +kernel
def t166861 : CertTree := (.conflictDup 2 5 5 7)
theorem t166861_ok : checkTreeNode 12 85 13 [1,7,9,10,4,11,12,6,0,2,3] [] [] t166861 = true := by
  decide +kernel
def t166860 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t166860_ok : checkTreeNode 12 85 13 [1,7,9,10,4,11,0,6,0,2,3] [12] [] t166860 = true := by
  decide +kernel
def t166859 : CertTree := (.branch false t191402 [(1,t191403),(7,t191404)])
theorem t166859_ok : checkTreeNode 12 85 13 [1,0,8,11,4,10,6,0,7,2,3] [] [] t166859 = true := by
  dsimp only [t166859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191402_ok,t191403_ok,t191404_ok]
  decide +kernel
def t166858 : CertTree := (.branch false t191399 [(1,t191400),(7,t191401)])
theorem t166858_ok : checkTreeNode 12 85 13 [1,0,8,10,4,11,6,0,7,2,3] [] [] t166858 = true := by
  dsimp only [t166858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191399_ok,t191400_ok,t191401_ok]
  decide +kernel
def t166857 : CertTree := (.branch false t191395 [(3,t191396),(5,t191397),(7,t191398)])
theorem t166857_ok : checkTreeNode 12 85 13 [1,10,8,0,4,0,6,0,7,2,3] [] [] t166857 = true := by
  dsimp only [t166857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191395_ok,t191396_ok,t191397_ok,t191398_ok]
  decide +kernel
def t166856 : CertTree := (.advance 6 8 t191394)
theorem t166856_ok : checkTreeNode 12 85 13 [1,10,9,0,4,8,6,7,0,2,3] [] [] t166856 = true := by
  dsimp only [t166856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191394_ok]
  decide +kernel
def t166855 : CertTree := (.conflictDup 1 3 8 11)
theorem t166855_ok : checkTreeNode 12 85 13 [1,9,8,11,4,0,6,7,12,2,3] [] [] t166855 = true := by
  decide +kernel
def t166854 : CertTree := (.conflictDup 0 3 5 7)
theorem t166854_ok : checkTreeNode 12 85 13 [1,9,8,11,4,12,6,7,0,2,3] [] [] t166854 = true := by
  decide +kernel
def t166853 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166853_ok : checkTreeNode 12 85 13 [1,9,8,11,4,0,6,7,0,2,3] [12] [] t166853 = true := by
  decide +kernel
def t166852 : CertTree := (.conflictDup 4 6 8 10)
theorem t166852_ok : checkTreeNode 12 85 13 [1,8,0,11,4,10,6,7,12,2,3] [] [] t166852 = true := by
  decide +kernel
def t166851 : CertTree := (.conflictDup 2 4 5 8)
theorem t166851_ok : checkTreeNode 12 85 13 [1,8,12,11,4,10,6,7,0,2,3] [] [] t166851 = true := by
  decide +kernel
def t166850 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166850_ok : checkTreeNode 12 85 13 [1,8,0,11,4,10,6,7,0,2,3] [12] [] t166850 = true := by
  decide +kernel
def t166849 : CertTree := (.conflictDup 5 7 8 11)
theorem t166849_ok : checkTreeNode 12 85 13 [1,8,0,10,4,11,6,7,12,2,3] [] [] t166849 = true := by
  decide +kernel
def t166848 : CertTree := (.conflictDup 0 3 4 7)
theorem t166848_ok : checkTreeNode 12 85 13 [1,8,12,10,4,11,6,7,0,2,3] [] [] t166848 = true := by
  decide +kernel
def t166847 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166847_ok : checkTreeNode 12 85 13 [1,8,0,10,4,11,6,7,0,2,3] [12] [] t166847 = true := by
  decide +kernel
def t166846 : CertTree := (.conflictDup 3 5 8 10)
theorem t166846_ok : checkTreeNode 12 85 13 [1,8,11,10,4,0,6,7,12,2,3] [] [] t166846 = true := by
  decide +kernel
def t166845 : CertTree := (.conflictDup 2 5 5 8)
theorem t166845_ok : checkTreeNode 12 85 13 [1,8,11,10,4,12,6,7,0,2,3] [] [] t166845 = true := by
  decide +kernel
def t166844 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166844_ok : checkTreeNode 12 85 13 [1,8,11,10,4,0,6,7,0,2,3] [12] [] t166844 = true := by
  decide +kernel
def t166843 : CertTree := (.conflictDup 5 7 8 11)
theorem t166843_ok : checkTreeNode 12 85 13 [1,8,10,0,4,11,6,7,12,2,3] [] [] t166843 = true := by
  decide +kernel
def t166842 : CertTree := (.advance 6 8 t191393)
theorem t166842_ok : checkTreeNode 12 85 13 [1,8,10,12,4,11,6,7,0,2,3] [] [] t166842 = true := by
  dsimp only [t166842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191393_ok]
  decide +kernel
def t166841 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166841_ok : checkTreeNode 12 85 13 [1,8,10,0,4,11,6,7,0,2,3] [12] [] t166841 = true := by
  decide +kernel
def t166840 : CertTree := (.conflictDup 2 4 7 10)
theorem t166840_ok : checkTreeNode 12 85 13 [1,8,10,11,4,0,6,7,12,2,3] [] [] t166840 = true := by
  decide +kernel
def t166839 : CertTree := (.conflictDup 2 5 5 8)
theorem t166839_ok : checkTreeNode 12 85 13 [1,8,10,11,4,12,6,7,0,2,3] [] [] t166839 = true := by
  decide +kernel
def t166838 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166838_ok : checkTreeNode 12 85 13 [1,8,10,11,4,0,6,7,0,2,3] [12] [] t166838 = true := by
  decide +kernel
def t166837 : CertTree := (.conflictDup 4 7 8 11)
theorem t166837_ok : checkTreeNode 12 85 13 [1,9,0,0,4,7,6,8,12,2,3] [] [] t166837 = true := by
  decide +kernel
def t166836 : CertTree := (.dual 14 [(1,p 0x172d2816938b498524a3c618830c2)] [])
theorem t166836_ok : checkTreeNode 12 85 13 [1,9,0,12,4,7,6,8,0,2,3] [] [] t166836 = true := by
  decide +kernel
def t166835 : CertTree := (.conflictDup 1 3 5 8)
theorem t166835_ok : checkTreeNode 12 85 13 [1,9,12,0,4,7,6,8,0,2,3] [] [] t166835 = true := by
  decide +kernel
def t166834 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t166834_ok : checkTreeNode 12 85 13 [1,9,0,0,4,7,6,8,0,2,3] [12] [] t166834 = true := by
  decide +kernel
def t166833 : CertTree := (.conflictDup 4 7 8 11)
theorem t166833_ok : checkTreeNode 12 85 13 [1,8,0,0,4,7,6,10,12,2,3] [] [] t166833 = true := by
  decide +kernel
def t166832 : CertTree := (.conflictDup 3 5 6 8)
theorem t166832_ok : checkTreeNode 12 85 13 [1,8,0,12,4,7,6,10,0,2,3] [] [] t166832 = true := by
  decide +kernel
def t166831 : CertTree := (.advance 5 7 t191392)
theorem t166831_ok : checkTreeNode 12 85 13 [1,8,12,0,4,7,6,10,0,2,3] [] [] t166831 = true := by
  dsimp only [t166831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191392_ok]
  decide +kernel
def t166830 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t166830_ok : checkTreeNode 12 85 13 [1,8,0,0,4,7,6,10,0,2,3] [12] [] t166830 = true := by
  decide +kernel
def t166829 : CertTree := (.conflictDup 4 7 8 11)
theorem t166829_ok : checkTreeNode 12 85 13 [1,8,0,10,4,7,6,0,12,2,3] [] [] t166829 = true := by
  decide +kernel
def t166828 : CertTree := (.dual 2 [(1,p 0xa4a418c6),(1,p 0x18c6)] [])
theorem t166828_ok : checkTreeNode 12 85 13 [1,8,0,10,4,7,6,12,0,2,3] [] [] t166828 = true := by
  decide +kernel
def t166827 : CertTree := (.conflictDup 0 3 3 6)
theorem t166827_ok : checkTreeNode 12 85 13 [1,8,12,10,4,7,6,0,0,2,3] [] [] t166827 = true := by
  decide +kernel
def t166826 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t166826_ok : checkTreeNode 12 85 13 [1,8,0,10,4,7,6,0,0,2,3] [12] [] t166826 = true := by
  decide +kernel
def t166825 : CertTree := (.conflictDup 4 7 8 11)
theorem t166825_ok : checkTreeNode 12 85 13 [1,8,10,0,4,7,6,0,12,2,3] [] [] t166825 = true := by
  decide +kernel
def t166824 : CertTree := (.conflictDup 1 3 6 8)
theorem t166824_ok : checkTreeNode 12 85 13 [1,8,10,0,4,7,6,12,0,2,3] [] [] t166824 = true := by
  decide +kernel
def t166823 : CertTree := (.dual 9999 [(3333,p 0xba2420e)] [])
theorem t166823_ok : checkTreeNode 12 85 13 [1,8,10,12,4,7,6,0,0,2,3] [] [] t166823 = true := by
  decide +kernel
def t166822 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t166822_ok : checkTreeNode 12 85 13 [1,8,10,0,4,7,6,0,0,2,3] [12] [] t166822 = true := by
  decide +kernel
def t131003 : CertTree := (.conflictDup 5 7 7 10)
theorem t131003_ok : checkTreeNode 12 85 12 [1,7,0,0,4,10,9,6,11,2,3] [] [] t131003 = true := by
  decide +kernel
def t131002 : CertTree := (.conflictDup 3 5 6 8)
theorem t131002_ok : checkTreeNode 12 85 12 [1,7,0,11,4,10,9,6,0,2,3] [] [] t131002 = true := by
  decide +kernel
def t131001 : CertTree := (.conflictDup 0 3 5 7)
theorem t131001_ok : checkTreeNode 12 85 12 [1,7,11,0,4,10,9,6,0,2,3] [] [] t131001 = true := by
  decide +kernel
def t131000 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131000_ok : checkTreeNode 12 85 12 [1,7,0,0,4,10,9,6,0,2,3] [11] [] t131000 = true := by
  decide +kernel
def t130999 : CertTree := (.branch false t166896 [(2,t166897),(5,t166898)])
theorem t130999_ok : checkTreeNode 12 85 12 [1,7,0,10,4,0,9,6,11,2,3] [] [] t130999 = true := by
  dsimp only [t130999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166896_ok,t166897_ok,t166898_ok]
  decide +kernel
def t130998 : CertTree := (.conflictDup 4 6 6 8)
theorem t130998_ok : checkTreeNode 12 85 12 [1,7,0,10,4,11,9,6,0,2,3] [] [] t130998 = true := by
  decide +kernel
def t130997 : CertTree := (.branch false t166893 [(5,t166894),(8,t166895)])
theorem t130997_ok : checkTreeNode 12 85 12 [1,7,11,10,4,0,9,6,0,2,3] [] [] t130997 = true := by
  dsimp only [t130997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166893_ok,t166894_ok,t166895_ok]
  decide +kernel
def t130996 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130996_ok : checkTreeNode 12 85 12 [1,7,0,10,4,0,9,6,0,2,3] [11] [] t130996 = true := by
  decide +kernel
def t130995 : CertTree := (.conflictDup 1 3 7 9)
theorem t130995_ok : checkTreeNode 12 85 12 [1,7,10,0,4,0,9,6,11,2,3] [] [] t130995 = true := by
  decide +kernel
def t130994 : CertTree := (.conflictDup 4 6 6 8)
theorem t130994_ok : checkTreeNode 12 85 12 [1,7,10,0,4,11,9,6,0,2,3] [] [] t130994 = true := by
  decide +kernel
def t130993 : CertTree := (.conflictDup 3 5 6 8)
theorem t130993_ok : checkTreeNode 12 85 12 [1,7,10,11,4,0,9,6,0,2,3] [] [] t130993 = true := by
  decide +kernel
def t130992 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130992_ok : checkTreeNode 12 85 12 [1,7,10,0,4,0,9,6,0,2,3] [11] [] t130992 = true := by
  decide +kernel
def t130991 : CertTree := (.conflictDup 6 8 8 11)
theorem t130991_ok : checkTreeNode 12 85 12 [1,7,0,0,4,9,10,6,11,2,3] [] [] t130991 = true := by
  decide +kernel
def t130990 : CertTree := (.branch false t166890 [(2,t166891),(8,t166892)])
theorem t130990_ok : checkTreeNode 12 85 12 [1,7,0,11,4,9,10,6,0,2,3] [] [] t130990 = true := by
  dsimp only [t130990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166890_ok,t166891_ok,t166892_ok]
  decide +kernel
def t130989 : CertTree := (.conflictDup 0 3 5 7)
theorem t130989_ok : checkTreeNode 12 85 12 [1,7,11,0,4,9,10,6,0,2,3] [] [] t130989 = true := by
  decide +kernel
def t130988 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t130988_ok : checkTreeNode 12 85 12 [1,7,0,0,4,9,10,6,0,2,3] [11] [] t130988 = true := by
  decide +kernel
def t130987 : CertTree := (.conflictDup 4 6 8 10)
theorem t130987_ok : checkTreeNode 12 85 12 [1,7,0,10,4,9,0,6,11,2,3] [] [] t130987 = true := by
  decide +kernel
def t130986 : CertTree := (.branch false t166887 [(2,t166888),(8,t166889)])
theorem t130986_ok : checkTreeNode 12 85 12 [1,7,0,10,4,9,11,6,0,2,3] [] [] t130986 = true := by
  dsimp only [t130986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166887_ok,t166888_ok,t166889_ok]
  decide +kernel
def t130985 : CertTree := (.branch false t166884 [(6,t166885),(8,t166886)])
theorem t130985_ok : checkTreeNode 12 85 12 [1,7,11,10,4,9,0,6,0,2,3] [] [] t130985 = true := by
  dsimp only [t130985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166884_ok,t166885_ok,t166886_ok]
  decide +kernel
def t130984 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130984_ok : checkTreeNode 12 85 12 [1,7,0,10,4,9,0,6,0,2,3] [11] [] t130984 = true := by
  decide +kernel
def t130983 : CertTree := (.conflictDup 4 6 8 10)
theorem t130983_ok : checkTreeNode 12 85 12 [1,7,10,0,4,9,0,6,11,2,3] [] [] t130983 = true := by
  decide +kernel
def t130982 : CertTree := (.conflictDup 1 3 6 8)
theorem t130982_ok : checkTreeNode 12 85 12 [1,7,10,0,4,9,11,6,0,2,3] [] [] t130982 = true := by
  decide +kernel
def t130981 : CertTree := (.branch false t166881 [(6,t166882),(8,t166883)])
theorem t130981_ok : checkTreeNode 12 85 12 [1,7,10,11,4,9,0,6,0,2,3] [] [] t130981 = true := by
  dsimp only [t130981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166881_ok,t166882_ok,t166883_ok]
  decide +kernel
def t130980 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t130980_ok : checkTreeNode 12 85 12 [1,7,10,0,4,9,0,6,0,2,3] [11] [] t130980 = true := by
  decide +kernel
def t130979 : CertTree := (.conflictDup 6 8 8 11)
theorem t130979_ok : checkTreeNode 12 85 12 [1,7,0,9,4,0,10,6,11,2,3] [] [] t130979 = true := by
  decide +kernel
def t130978 : CertTree := (.branch false t166878 [(2,t166879),(8,t166880)])
theorem t130978_ok : checkTreeNode 12 85 12 [1,7,0,9,4,11,10,6,0,2,3] [] [] t130978 = true := by
  dsimp only [t130978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166878_ok,t166879_ok,t166880_ok]
  decide +kernel
def t130977 : CertTree := (.branch false t166875 [(5,t166876),(8,t166877)])
theorem t130977_ok : checkTreeNode 12 85 12 [1,7,11,9,4,0,10,6,0,2,3] [] [] t130977 = true := by
  dsimp only [t130977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166875_ok,t166876_ok,t166877_ok]
  decide +kernel
def t130976 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130976_ok : checkTreeNode 12 85 12 [1,7,0,9,4,0,10,6,0,2,3] [11] [] t130976 = true := by
  decide +kernel
def t130975 : CertTree := (.conflictDup 3 5 8 10)
theorem t130975_ok : checkTreeNode 12 85 12 [1,7,0,9,4,10,0,6,11,2,3] [] [] t130975 = true := by
  decide +kernel
def t130974 : CertTree := (.branch false t166872 [(2,t166873),(8,t166874)])
theorem t130974_ok : checkTreeNode 12 85 12 [1,7,0,9,4,10,11,6,0,2,3] [] [] t130974 = true := by
  dsimp only [t130974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166872_ok,t166873_ok,t166874_ok]
  decide +kernel
def t130973 : CertTree := (.branch false t166869 [(6,t166870),(8,t166871)])
theorem t130973_ok : checkTreeNode 12 85 12 [1,7,11,9,4,10,0,6,0,2,3] [] [] t130973 = true := by
  dsimp only [t130973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166869_ok,t166870_ok,t166871_ok]
  decide +kernel
def t130972 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130972_ok : checkTreeNode 12 85 12 [1,7,0,9,4,10,0,6,0,2,3] [11] [] t130972 = true := by
  decide +kernel
def t130971 : CertTree := (.conflictDup 3 5 8 10)
theorem t130971_ok : checkTreeNode 12 85 12 [1,7,10,9,4,0,0,6,11,2,3] [] [] t130971 = true := by
  decide +kernel
def t130970 : CertTree := (.conflictDup 1 3 6 8)
theorem t130970_ok : checkTreeNode 12 85 12 [1,7,10,9,4,0,11,6,0,2,3] [] [] t130970 = true := by
  decide +kernel
def t130969 : CertTree := (.branch false t166866 [(6,t166867),(8,t166868)])
theorem t130969_ok : checkTreeNode 12 85 12 [1,7,10,9,4,11,0,6,0,2,3] [] [] t130969 = true := by
  dsimp only [t130969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166866_ok,t166867_ok,t166868_ok]
  decide +kernel
def t130968 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t130968_ok : checkTreeNode 12 85 12 [1,7,10,9,4,0,0,6,0,2,3] [11] [] t130968 = true := by
  decide +kernel
def t130967 : CertTree := (.conflictDup 1 3 8 11)
theorem t130967_ok : checkTreeNode 12 85 12 [1,7,9,0,4,10,0,6,11,2,3] [] [] t130967 = true := by
  decide +kernel
def t130966 : CertTree := (.conflictDup 0 3 6 8)
theorem t130966_ok : checkTreeNode 12 85 12 [1,7,9,0,4,10,11,6,0,2,3] [] [] t130966 = true := by
  decide +kernel
def t130965 : CertTree := (.branch false t166863 [(6,t166864),(8,t166865)])
theorem t130965_ok : checkTreeNode 12 85 12 [1,7,9,11,4,10,0,6,0,2,3] [] [] t130965 = true := by
  dsimp only [t130965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166863_ok,t166864_ok,t166865_ok]
  decide +kernel
def t130964 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t130964_ok : checkTreeNode 12 85 12 [1,7,9,0,4,10,0,6,0,2,3] [11] [] t130964 = true := by
  decide +kernel
def t130963 : CertTree := (.conflictDup 1 3 8 11)
theorem t130963_ok : checkTreeNode 12 85 12 [1,7,9,10,4,0,0,6,11,2,3] [] [] t130963 = true := by
  decide +kernel
def t130962 : CertTree := (.conflictDup 0 3 6 8)
theorem t130962_ok : checkTreeNode 12 85 12 [1,7,9,10,4,0,11,6,0,2,3] [] [] t130962 = true := by
  decide +kernel
def t130961 : CertTree := (.branch false t166860 [(6,t166861),(8,t166862)])
theorem t130961_ok : checkTreeNode 12 85 12 [1,7,9,10,4,11,0,6,0,2,3] [] [] t130961 = true := by
  dsimp only [t130961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166860_ok,t166861_ok,t166862_ok]
  decide +kernel
def t130960 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t130960_ok : checkTreeNode 12 85 12 [1,7,9,10,4,0,0,6,0,2,3] [11] [] t130960 = true := by
  decide +kernel
def t130959 : CertTree := (.conflictDup 4 7 7 10)
theorem t130959_ok : checkTreeNode 12 85 12 [1,0,8,0,4,10,6,11,7,2,3] [] [] t130959 = true := by
  decide +kernel
def t130958 : CertTree := (.advance 8 11 t166859)
theorem t130958_ok : checkTreeNode 12 85 12 [1,0,8,11,4,10,6,0,7,2,3] [] [] t130958 = true := by
  dsimp only [t130958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166859_ok]
  decide +kernel
def t130957 : CertTree := (.conflictDup 0 2 8 11)
theorem t130957_ok : checkTreeNode 12 85 12 [1,11,8,0,4,10,6,0,7,2,3] [] [] t130957 = true := by
  decide +kernel
def t130956 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t130956_ok : checkTreeNode 12 85 12 [1,0,8,0,4,10,6,0,7,2,3] [11] [] t130956 = true := by
  decide +kernel
def t130955 : CertTree := (.conflictDup 2 4 7 9)
theorem t130955_ok : checkTreeNode 12 85 12 [1,0,8,10,4,0,6,11,7,2,3] [] [] t130955 = true := by
  decide +kernel
def t130954 : CertTree := (.advance 8 11 t166858)
theorem t130954_ok : checkTreeNode 12 85 12 [1,0,8,10,4,11,6,0,7,2,3] [] [] t130954 = true := by
  dsimp only [t130954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166858_ok]
  decide +kernel
def t130953 : CertTree := (.conflictDup 0 2 8 11)
theorem t130953_ok : checkTreeNode 12 85 12 [1,11,8,10,4,0,6,0,7,2,3] [] [] t130953 = true := by
  decide +kernel
def t130952 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t130952_ok : checkTreeNode 12 85 12 [1,0,8,10,4,0,6,0,7,2,3] [11] [] t130952 = true := by
  decide +kernel
def t130951 : CertTree := (.advance 8 11 t166857)
theorem t130951_ok : checkTreeNode 12 85 12 [1,10,8,0,4,0,6,0,7,2,3] [] [] t130951 = true := by
  dsimp only [t130951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166857_ok]
  decide +kernel
def t130950 : CertTree := (.advance 4 6 t166856)
theorem t130950_ok : checkTreeNode 12 85 12 [1,10,9,0,4,8,6,7,0,2,3] [] [] t130950 = true := by
  dsimp only [t130950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166856_ok]
  decide +kernel
def t130949 : CertTree := (.conflictDup 6 8 8 10)
theorem t130949_ok : checkTreeNode 12 85 12 [1,9,0,0,4,8,6,7,11,2,3] [] [] t130949 = true := by
  decide +kernel
def t130948 : CertTree := (.dual 9997 [(714,p 0x172d2816938b498524a3c518828c2),(2143,p 0x18c6)] [])
theorem t130948_ok : checkTreeNode 12 85 12 [1,9,0,11,4,8,6,7,0,2,3] [] [] t130948 = true := by
  decide +kernel
def t130947 : CertTree := (.conflictDup 0 3 5 8)
theorem t130947_ok : checkTreeNode 12 85 12 [1,9,11,0,4,8,6,7,0,2,3] [] [] t130947 = true := by
  decide +kernel
def t130946 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t130946_ok : checkTreeNode 12 85 12 [1,9,0,0,4,8,6,7,0,2,3] [11] [] t130946 = true := by
  decide +kernel
def t130945 : CertTree := (.conflictDup 6 8 8 10)
theorem t130945_ok : checkTreeNode 12 85 12 [1,9,8,0,4,0,6,7,11,2,3] [] [] t130945 = true := by
  decide +kernel
def t130944 : CertTree := (.conflictDup 1 3 5 7)
theorem t130944_ok : checkTreeNode 12 85 12 [1,9,8,0,4,11,6,7,0,2,3] [] [] t130944 = true := by
  decide +kernel
def t130943 : CertTree := (.branch false t166853 [(5,t166854),(8,t166855)])
theorem t130943_ok : checkTreeNode 12 85 12 [1,9,8,11,4,0,6,7,0,2,3] [] [] t130943 = true := by
  dsimp only [t130943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166853_ok,t166854_ok,t166855_ok]
  decide +kernel
def t130942 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130942_ok : checkTreeNode 12 85 12 [1,9,8,0,4,0,6,7,0,2,3] [11] [] t130942 = true := by
  decide +kernel
def t130941 : CertTree := (.conflictDup 5 7 8 11)
theorem t130941_ok : checkTreeNode 12 85 12 [1,8,0,0,4,10,6,7,11,2,3] [] [] t130941 = true := by
  decide +kernel
def t130940 : CertTree := (.branch false t166850 [(2,t166851),(8,t166852)])
theorem t130940_ok : checkTreeNode 12 85 12 [1,8,0,11,4,10,6,7,0,2,3] [] [] t130940 = true := by
  dsimp only [t130940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166850_ok,t166851_ok,t166852_ok]
  decide +kernel
def t130939 : CertTree := (.conflictDup 0 3 4 7)
theorem t130939_ok : checkTreeNode 12 85 12 [1,8,11,0,4,10,6,7,0,2,3] [] [] t130939 = true := by
  decide +kernel
def t130938 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t130938_ok : checkTreeNode 12 85 12 [1,8,0,0,4,10,6,7,0,2,3] [11] [] t130938 = true := by
  decide +kernel
def t130937 : CertTree := (.conflictDup 6 8 8 10)
theorem t130937_ok : checkTreeNode 12 85 12 [1,8,0,10,4,0,6,7,11,2,3] [] [] t130937 = true := by
  decide +kernel
def t130936 : CertTree := (.branch false t166847 [(2,t166848),(8,t166849)])
theorem t130936_ok : checkTreeNode 12 85 12 [1,8,0,10,4,11,6,7,0,2,3] [] [] t130936 = true := by
  dsimp only [t130936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166847_ok,t166848_ok,t166849_ok]
  decide +kernel
def t130935 : CertTree := (.branch false t166844 [(5,t166845),(8,t166846)])
theorem t130935_ok : checkTreeNode 12 85 12 [1,8,11,10,4,0,6,7,0,2,3] [] [] t130935 = true := by
  dsimp only [t130935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166844_ok,t166845_ok,t166846_ok]
  decide +kernel
def t130934 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130934_ok : checkTreeNode 12 85 12 [1,8,0,10,4,0,6,7,0,2,3] [11] [] t130934 = true := by
  decide +kernel
def t130933 : CertTree := (.conflictDup 6 8 8 10)
theorem t130933_ok : checkTreeNode 12 85 12 [1,8,10,0,4,0,6,7,11,2,3] [] [] t130933 = true := by
  decide +kernel
def t130932 : CertTree := (.branch false t166841 [(3,t166842),(8,t166843)])
theorem t130932_ok : checkTreeNode 12 85 12 [1,8,10,0,4,11,6,7,0,2,3] [] [] t130932 = true := by
  dsimp only [t130932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166841_ok,t166842_ok,t166843_ok]
  decide +kernel
def t130931 : CertTree := (.branch false t166838 [(5,t166839),(8,t166840)])
theorem t130931_ok : checkTreeNode 12 85 12 [1,8,10,11,4,0,6,7,0,2,3] [] [] t130931 = true := by
  dsimp only [t130931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166838_ok,t166839_ok,t166840_ok]
  decide +kernel
def t130930 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t130930_ok : checkTreeNode 12 85 12 [1,8,10,0,4,0,6,7,0,2,3] [11] [] t130930 = true := by
  decide +kernel
def t130929 : CertTree := (.branch false t166834 [(2,t166835),(3,t166836),(8,t166837)])
theorem t130929_ok : checkTreeNode 12 85 12 [1,9,0,0,4,7,6,8,0,2,3] [] [] t130929 = true := by
  dsimp only [t130929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166834_ok,t166835_ok,t166836_ok,t166837_ok]
  decide +kernel
def t130928 : CertTree := (.branch false t166830 [(2,t166831),(3,t166832),(8,t166833)])
theorem t130928_ok : checkTreeNode 12 85 12 [1,8,0,0,4,7,6,10,0,2,3] [] [] t130928 = true := by
  dsimp only [t130928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166830_ok,t166831_ok,t166832_ok,t166833_ok]
  decide +kernel
def t130927 : CertTree := (.branch false t166826 [(2,t166827),(7,t166828),(8,t166829)])
theorem t130927_ok : checkTreeNode 12 85 12 [1,8,0,10,4,7,6,0,0,2,3] [] [] t130927 = true := by
  dsimp only [t130927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166826_ok,t166827_ok,t166828_ok,t166829_ok]
  decide +kernel
def t130926 : CertTree := (.branch false t166822 [(3,t166823),(7,t166824),(8,t166825)])
theorem t130926_ok : checkTreeNode 12 85 12 [1,8,10,0,4,7,6,0,0,2,3] [] [] t130926 = true := by
  dsimp only [t130926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166822_ok,t166823_ok,t166824_ok,t166825_ok]
  decide +kernel
def t93048 : CertTree := (.conflictDup 6 8 8 11)
theorem t93048_ok : checkTreeNode 12 85 11 [1,7,0,0,4,0,9,6,10,2,3] [] [] t93048 = true := by
  decide +kernel
def t93047 : CertTree := (.branch false t131000 [(2,t131001),(3,t131002),(8,t131003)])
theorem t93047_ok : checkTreeNode 12 85 11 [1,7,0,0,4,10,9,6,0,2,3] [] [] t93047 = true := by
  dsimp only [t93047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131000_ok,t131001_ok,t131002_ok,t131003_ok]
  decide +kernel
def t93046 : CertTree := (.branch false t130996 [(2,t130997),(5,t130998),(8,t130999)])
theorem t93046_ok : checkTreeNode 12 85 11 [1,7,0,10,4,0,9,6,0,2,3] [] [] t93046 = true := by
  dsimp only [t93046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130996_ok,t130997_ok,t130998_ok,t130999_ok]
  decide +kernel
def t93045 : CertTree := (.branch false t130992 [(3,t130993),(5,t130994),(8,t130995)])
theorem t93045_ok : checkTreeNode 12 85 11 [1,7,10,0,4,0,9,6,0,2,3] [] [] t93045 = true := by
  dsimp only [t93045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130992_ok,t130993_ok,t130994_ok,t130995_ok]
  decide +kernel
def t93044 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93044_ok : checkTreeNode 12 85 11 [1,7,0,0,4,0,9,6,0,2,3] [10] [] t93044 = true := by
  decide +kernel
def t93043 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t93043_ok : checkTreeNode 12 85 11 [1,7,0,0,4,9,0,6,10,2,3] [] [] t93043 = true := by
  decide +kernel
def t93042 : CertTree := (.branch false t130988 [(2,t130989),(3,t130990),(8,t130991)])
theorem t93042_ok : checkTreeNode 12 85 11 [1,7,0,0,4,9,10,6,0,2,3] [] [] t93042 = true := by
  dsimp only [t93042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130988_ok,t130989_ok,t130990_ok,t130991_ok]
  decide +kernel
def t93041 : CertTree := (.branch false t130984 [(2,t130985),(6,t130986),(8,t130987)])
theorem t93041_ok : checkTreeNode 12 85 11 [1,7,0,10,4,9,0,6,0,2,3] [] [] t93041 = true := by
  dsimp only [t93041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130984_ok,t130985_ok,t130986_ok,t130987_ok]
  decide +kernel
def t93040 : CertTree := (.branch false t130980 [(3,t130981),(6,t130982),(8,t130983)])
theorem t93040_ok : checkTreeNode 12 85 11 [1,7,10,0,4,9,0,6,0,2,3] [] [] t93040 = true := by
  dsimp only [t93040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130980_ok,t130981_ok,t130982_ok,t130983_ok]
  decide +kernel
def t93039 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93039_ok : checkTreeNode 12 85 11 [1,7,0,0,4,9,0,6,0,2,3] [10] [] t93039 = true := by
  decide +kernel
def t93038 : CertTree := (.dual 10001 [(1667,p 0x89a318a24318818c2),(3333,p 0x1134631418c6)] [])
theorem t93038_ok : checkTreeNode 12 85 11 [1,7,0,9,4,0,0,6,10,2,3] [] [] t93038 = true := by
  decide +kernel
def t93037 : CertTree := (.branch false t130976 [(2,t130977),(5,t130978),(8,t130979)])
theorem t93037_ok : checkTreeNode 12 85 11 [1,7,0,9,4,0,10,6,0,2,3] [] [] t93037 = true := by
  dsimp only [t93037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130976_ok,t130977_ok,t130978_ok,t130979_ok]
  decide +kernel
def t93036 : CertTree := (.branch false t130972 [(2,t130973),(6,t130974),(8,t130975)])
theorem t93036_ok : checkTreeNode 12 85 11 [1,7,0,9,4,10,0,6,0,2,3] [] [] t93036 = true := by
  dsimp only [t93036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130972_ok,t130973_ok,t130974_ok,t130975_ok]
  decide +kernel
def t93035 : CertTree := (.branch false t130968 [(5,t130969),(6,t130970),(8,t130971)])
theorem t93035_ok : checkTreeNode 12 85 11 [1,7,10,9,4,0,0,6,0,2,3] [] [] t93035 = true := by
  dsimp only [t93035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130968_ok,t130969_ok,t130970_ok,t130971_ok]
  decide +kernel
def t93034 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93034_ok : checkTreeNode 12 85 11 [1,7,0,9,4,0,0,6,0,2,3] [10] [] t93034 = true := by
  decide +kernel
def t93033 : CertTree := (.conflictDup 1 3 7 9)
theorem t93033_ok : checkTreeNode 12 85 11 [1,7,9,0,4,0,0,6,10,2,3] [] [] t93033 = true := by
  decide +kernel
def t93032 : CertTree := (.conflictDup 1 3 6 8)
theorem t93032_ok : checkTreeNode 12 85 11 [1,7,9,0,4,0,10,6,0,2,3] [] [] t93032 = true := by
  decide +kernel
def t93031 : CertTree := (.branch false t130964 [(3,t130965),(6,t130966),(8,t130967)])
theorem t93031_ok : checkTreeNode 12 85 11 [1,7,9,0,4,10,0,6,0,2,3] [] [] t93031 = true := by
  dsimp only [t93031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130964_ok,t130965_ok,t130966_ok,t130967_ok]
  decide +kernel
def t93030 : CertTree := (.branch false t130960 [(5,t130961),(6,t130962),(8,t130963)])
theorem t93030_ok : checkTreeNode 12 85 11 [1,7,9,10,4,0,0,6,0,2,3] [] [] t93030 = true := by
  dsimp only [t93030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130960_ok,t130961_ok,t130962_ok,t130963_ok]
  decide +kernel
def t93029 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t93029_ok : checkTreeNode 12 85 11 [1,7,9,0,4,0,0,6,0,2,3] [10] [] t93029 = true := by
  decide +kernel
def t93028 : CertTree := (.dual 10000 [(234,p 0xb8e628f1883122082),(351,p 0x78e628d1483122082),(351,p 0x78e628d14830e1882),(204,p 0x78e628d10830e1882),(410,p 0x78c628b10830e1882),(146,p 0x78c628b10830a1082),(29,p 0x1e318a14840a1082),(1140,p 0x318c10840a1082)] [])
theorem t93028_ok : checkTreeNode 12 85 11 [1,0,8,0,4,0,6,10,7,2,3] [] [] t93028 = true := by
  decide +kernel
def t93027 : CertTree := (.branch false t130956 [(1,t130957),(3,t130958),(7,t130959)])
theorem t93027_ok : checkTreeNode 12 85 11 [1,0,8,0,4,10,6,0,7,2,3] [] [] t93027 = true := by
  dsimp only [t93027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130956_ok,t130957_ok,t130958_ok,t130959_ok]
  decide +kernel
def t93026 : CertTree := (.branch false t130952 [(1,t130953),(5,t130954),(7,t130955)])
theorem t93026_ok : checkTreeNode 12 85 11 [1,0,8,10,4,0,6,0,7,2,3] [] [] t93026 = true := by
  dsimp only [t93026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130952_ok,t130953_ok,t130954_ok,t130955_ok]
  decide +kernel
def t93025 : CertTree := (.advance 0 2 t130951)
theorem t93025_ok : checkTreeNode 12 85 11 [1,10,8,0,4,0,6,0,7,2,3] [] [] t93025 = true := by
  dsimp only [t93025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130951_ok]
  decide +kernel
def t93024 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t93024_ok : checkTreeNode 12 85 11 [1,0,8,0,4,0,6,0,7,2,3] [10] [] t93024 = true := by
  decide +kernel
def t93023 : CertTree := (.conflictDup 4 6 8 10)
theorem t93023_ok : checkTreeNode 12 85 11 [1,0,9,0,4,8,6,7,10,2,3] [] [] t93023 = true := by
  decide +kernel
def t93022 : CertTree := (.conflictDup 3 5 5 7)
theorem t93022_ok : checkTreeNode 12 85 11 [1,0,9,10,4,8,6,7,0,2,3] [] [] t93022 = true := by
  decide +kernel
def t93021 : CertTree := (.advance 0 2 t130950)
theorem t93021_ok : checkTreeNode 12 85 11 [1,10,9,0,4,8,6,7,0,2,3] [] [] t93021 = true := by
  dsimp only [t93021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130950_ok]
  decide +kernel
def t93020 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93020_ok : checkTreeNode 12 85 11 [1,0,9,0,4,8,6,7,0,2,3] [10] [] t93020 = true := by
  decide +kernel
def t93019 : CertTree := (.branch false t130946 [(2,t130947),(3,t130948),(8,t130949)])
theorem t93019_ok : checkTreeNode 12 85 11 [1,9,0,0,4,8,6,7,0,2,3] [] [] t93019 = true := by
  dsimp only [t93019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130946_ok,t130947_ok,t130948_ok,t130949_ok]
  decide +kernel
def t93018 : CertTree := (.branch false t130942 [(3,t130943),(5,t130944),(8,t130945)])
theorem t93018_ok : checkTreeNode 12 85 11 [1,9,8,0,4,0,6,7,0,2,3] [] [] t93018 = true := by
  dsimp only [t93018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130942_ok,t130943_ok,t130944_ok,t130945_ok]
  decide +kernel
def t93017 : CertTree := (.dual 7 [(1,p 0x890628d2c418820c2)] [])
theorem t93017_ok : checkTreeNode 12 85 11 [1,8,0,0,4,0,6,7,10,2,3] [] [] t93017 = true := by
  decide +kernel
def t93016 : CertTree := (.branch false t130938 [(2,t130939),(3,t130940),(8,t130941)])
theorem t93016_ok : checkTreeNode 12 85 11 [1,8,0,0,4,10,6,7,0,2,3] [] [] t93016 = true := by
  dsimp only [t93016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130938_ok,t130939_ok,t130940_ok,t130941_ok]
  decide +kernel
def t93015 : CertTree := (.branch false t130934 [(2,t130935),(5,t130936),(8,t130937)])
theorem t93015_ok : checkTreeNode 12 85 11 [1,8,0,10,4,0,6,7,0,2,3] [] [] t93015 = true := by
  dsimp only [t93015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130934_ok,t130935_ok,t130936_ok,t130937_ok]
  decide +kernel
def t93014 : CertTree := (.branch false t130930 [(3,t130931),(5,t130932),(8,t130933)])
theorem t93014_ok : checkTreeNode 12 85 11 [1,8,10,0,4,0,6,7,0,2,3] [] [] t93014 = true := by
  dsimp only [t93014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130930_ok,t130931_ok,t130932_ok,t130933_ok]
  decide +kernel
def t93013 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93013_ok : checkTreeNode 12 85 11 [1,8,0,0,4,0,6,7,0,2,3] [10] [] t93013 = true := by
  decide +kernel
def t93012 : CertTree := (.advance 4 6 t130929)
theorem t93012_ok : checkTreeNode 12 85 11 [1,9,0,0,4,7,6,8,0,2,3] [] [] t93012 = true := by
  dsimp only [t93012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130929_ok]
  decide +kernel
def t93011 : CertTree := (.conflictDup 6 8 8 11)
theorem t93011_ok : checkTreeNode 12 85 11 [1,0,8,0,4,7,6,9,10,2,3] [] [] t93011 = true := by
  decide +kernel
def t93010 : CertTree := (.conflictDup 2 5 5 8)
theorem t93010_ok : checkTreeNode 12 85 11 [1,0,8,10,4,7,6,9,0,2,3] [] [] t93010 = true := by
  decide +kernel
def t93009 : CertTree := (.conflictDup 0 2 4 6)
theorem t93009_ok : checkTreeNode 12 85 11 [1,10,8,0,4,7,6,9,0,2,3] [] [] t93009 = true := by
  decide +kernel
def t93008 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93008_ok : checkTreeNode 12 85 11 [1,0,8,0,4,7,6,9,0,2,3] [10] [] t93008 = true := by
  decide +kernel
def t93007 : CertTree := (.dual 10000 [(3333,p 0x890838b1c318818c2),(3334,p 0x84202108)] [])
theorem t93007_ok : checkTreeNode 12 85 11 [1,8,0,0,4,7,6,0,10,2,3] [] [] t93007 = true := by
  decide +kernel
def t93006 : CertTree := (.advance 4 6 t130928)
theorem t93006_ok : checkTreeNode 12 85 11 [1,8,0,0,4,7,6,10,0,2,3] [] [] t93006 = true := by
  dsimp only [t93006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130928_ok]
  decide +kernel
def t93005 : CertTree := (.advance 4 6 t130927)
theorem t93005_ok : checkTreeNode 12 85 11 [1,8,0,10,4,7,6,0,0,2,3] [] [] t93005 = true := by
  dsimp only [t93005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130927_ok]
  decide +kernel
def t93004 : CertTree := (.advance 4 6 t130926)
theorem t93004_ok : checkTreeNode 12 85 11 [1,8,10,0,4,7,6,0,0,2,3] [] [] t93004 = true := by
  dsimp only [t93004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130926_ok]
  decide +kernel
def t93003 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t93003_ok : checkTreeNode 12 85 11 [1,8,0,0,4,7,6,0,0,2,3] [10] [] t93003 = true := by
  decide +kernel
def t56444 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t56444_ok : checkTreeNode 12 85 10 [1,7,0,0,4,0,0,6,9,2,3] [] [] t56444 = true := by
  decide +kernel
def t56443 : CertTree := (.branch false t93044 [(2,t93045),(3,t93046),(5,t93047),(8,t93048)])
theorem t56443_ok : checkTreeNode 12 85 10 [1,7,0,0,4,0,9,6,0,2,3] [] [] t56443 = true := by
  dsimp only [t56443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93044_ok,t93045_ok,t93046_ok,t93047_ok,t93048_ok]
  decide +kernel
def t56442 : CertTree := (.branch false t93039 [(2,t93040),(3,t93041),(6,t93042),(8,t93043)])
theorem t56442_ok : checkTreeNode 12 85 10 [1,7,0,0,4,9,0,6,0,2,3] [] [] t56442 = true := by
  dsimp only [t56442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93039_ok,t93040_ok,t93041_ok,t93042_ok,t93043_ok]
  decide +kernel
def t56441 : CertTree := (.branch false t93034 [(2,t93035),(5,t93036),(6,t93037),(8,t93038)])
theorem t56441_ok : checkTreeNode 12 85 10 [1,7,0,9,4,0,0,6,0,2,3] [] [] t56441 = true := by
  dsimp only [t56441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93034_ok,t93035_ok,t93036_ok,t93037_ok,t93038_ok]
  decide +kernel
def t56440 : CertTree := (.branch false t93029 [(3,t93030),(5,t93031),(6,t93032),(8,t93033)])
theorem t56440_ok : checkTreeNode 12 85 10 [1,7,9,0,4,0,0,6,0,2,3] [] [] t56440 = true := by
  dsimp only [t56440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93029_ok,t93030_ok,t93031_ok,t93032_ok,t93033_ok]
  decide +kernel
def t56439 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t56439_ok : checkTreeNode 12 85 10 [1,7,0,0,4,0,0,6,0,2,3] [9] [] t56439 = true := by
  decide +kernel
def t56438 : CertTree := (.branch false t93024 [(1,t93025),(3,t93026),(5,t93027),(7,t93028)])
theorem t56438_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,6,0,7,2,3] [] [] t56438 = true := by
  dsimp only [t56438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93024_ok,t93025_ok,t93026_ok,t93027_ok,t93028_ok]
  decide +kernel
def t56437 : CertTree := (.conflictDup 5 7 8 11)
theorem t56437_ok : checkTreeNode 12 85 10 [1,0,0,0,4,8,6,7,9,2,3] [] [] t56437 = true := by
  decide +kernel
def t56436 : CertTree := (.conflictDup 3 5 6 8)
theorem t56436_ok : checkTreeNode 12 85 10 [1,0,0,9,4,8,6,7,0,2,3] [] [] t56436 = true := by
  decide +kernel
def t56435 : CertTree := (.branch false t93020 [(1,t93021),(3,t93022),(8,t93023)])
theorem t56435_ok : checkTreeNode 12 85 10 [1,0,9,0,4,8,6,7,0,2,3] [] [] t56435 = true := by
  dsimp only [t56435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93020_ok,t93021_ok,t93022_ok,t93023_ok]
  decide +kernel
def t56434 : CertTree := (.advance 0 2 t93019)
theorem t56434_ok : checkTreeNode 12 85 10 [1,9,0,0,4,8,6,7,0,2,3] [] [] t56434 = true := by
  dsimp only [t56434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93019_ok]
  decide +kernel
def t56433 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t56433_ok : checkTreeNode 12 85 10 [1,0,0,0,4,8,6,7,0,2,3] [9] [] t56433 = true := by
  decide +kernel
def t56432 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t56432_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,6,7,9,2,3] [] [] t56432 = true := by
  decide +kernel
def t56431 : CertTree := (.conflictDup 4 6 6 8)
theorem t56431_ok : checkTreeNode 12 85 10 [1,0,8,0,4,9,6,7,0,2,3] [] [] t56431 = true := by
  decide +kernel
def t56430 : CertTree := (.conflictDup 3 5 6 8)
theorem t56430_ok : checkTreeNode 12 85 10 [1,0,8,9,4,0,6,7,0,2,3] [] [] t56430 = true := by
  decide +kernel
def t56429 : CertTree := (.advance 0 2 t93018)
theorem t56429_ok : checkTreeNode 12 85 10 [1,9,8,0,4,0,6,7,0,2,3] [] [] t56429 = true := by
  dsimp only [t56429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93018_ok]
  decide +kernel
def t56428 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t56428_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,6,7,0,2,3] [9] [] t56428 = true := by
  decide +kernel
def t56427 : CertTree := (.branch false t93013 [(2,t93014),(3,t93015),(5,t93016),(8,t93017)])
theorem t56427_ok : checkTreeNode 12 85 10 [1,8,0,0,4,0,6,7,0,2,3] [] [] t56427 = true := by
  dsimp only [t56427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93013_ok,t93014_ok,t93015_ok,t93016_ok,t93017_ok]
  decide +kernel
def t56426 : CertTree := (.conflictDup 6 8 8 11)
theorem t56426_ok : checkTreeNode 12 85 10 [1,0,0,0,4,7,6,8,9,2,3] [] [] t56426 = true := by
  decide +kernel
def t56425 : CertTree := (.conflictDup 3 5 5 7)
theorem t56425_ok : checkTreeNode 12 85 10 [1,0,0,9,4,7,6,8,0,2,3] [] [] t56425 = true := by
  decide +kernel
def t56424 : CertTree := (.dual 10005 [(667,p 0x5cb4a05a4e2d261692911c831a3082),(1666,p 0xa1082)] [])
theorem t56424_ok : checkTreeNode 12 85 10 [1,0,9,0,4,7,6,8,0,2,3] [] [] t56424 = true := by
  decide +kernel
def t56423 : CertTree := (.advance 0 2 t93012)
theorem t56423_ok : checkTreeNode 12 85 10 [1,9,0,0,4,7,6,8,0,2,3] [] [] t56423 = true := by
  dsimp only [t56423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93012_ok]
  decide +kernel
def t56422 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t56422_ok : checkTreeNode 12 85 10 [1,0,0,0,4,7,6,8,0,2,3] [9] [] t56422 = true := by
  decide +kernel
def t56421 : CertTree := (.conflictDup 4 6 8 10)
theorem t56421_ok : checkTreeNode 12 85 10 [1,0,8,0,4,7,6,0,9,2,3] [] [] t56421 = true := by
  decide +kernel
def t56420 : CertTree := (.branch false t93008 [(1,t93009),(3,t93010),(8,t93011)])
theorem t56420_ok : checkTreeNode 12 85 10 [1,0,8,0,4,7,6,9,0,2,3] [] [] t56420 = true := by
  dsimp only [t56420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93008_ok,t93009_ok,t93010_ok,t93011_ok]
  decide +kernel
def t56419 : CertTree := (.conflictDup 3 5 5 7)
theorem t56419_ok : checkTreeNode 12 85 10 [1,0,8,9,4,7,6,0,0,2,3] [] [] t56419 = true := by
  decide +kernel
def t56418 : CertTree := (.conflictDup 1 3 4 7)
theorem t56418_ok : checkTreeNode 12 85 10 [1,9,8,0,4,7,6,0,0,2,3] [] [] t56418 = true := by
  decide +kernel
def t56417 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t56417_ok : checkTreeNode 12 85 10 [1,0,8,0,4,7,6,0,0,2,3] [9] [] t56417 = true := by
  decide +kernel
def t56416 : CertTree := (.branch false t93003 [(2,t93004),(3,t93005),(7,t93006),(8,t93007)])
theorem t56416_ok : checkTreeNode 12 85 10 [1,8,0,0,4,7,6,0,0,2,3] [] [] t56416 = true := by
  dsimp only [t56416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93003_ok,t93004_ok,t93005_ok,t93006_ok,t93007_ok]
  decide +kernel
def t30199 : CertTree := (.branch false t56439 [(2,t56440),(3,t56441),(5,t56442),(6,t56443),(8,t56444)])
theorem t30199_ok : checkTreeNode 12 85 9 [1,7,0,0,4,0,0,6,0,2,3] [] [] t30199 = true := by
  dsimp only [t30199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56439_ok,t56440_ok,t56441_ok,t56442_ok,t56443_ok,t56444_ok]
  decide +kernel
def t30198 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t30198_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,6,8,7,2,3] [] [] t30198 = true := by
  decide +kernel
def t30197 : CertTree := (.conflictDup 4 6 8 11)
theorem t30197_ok : checkTreeNode 12 85 9 [1,0,0,0,4,8,6,0,7,2,3] [] [] t30197 = true := by
  decide +kernel
def t30196 : CertTree := (.conflictDup 3 5 8 11)
theorem t30196_ok : checkTreeNode 12 85 9 [1,0,0,8,4,0,6,0,7,2,3] [] [] t30196 = true := by
  decide +kernel
def t30195 : CertTree := (.advance 8 10 t56438)
theorem t30195_ok : checkTreeNode 12 85 9 [1,0,8,0,4,0,6,0,7,2,3] [] [] t30195 = true := by
  dsimp only [t30195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56438_ok]
  decide +kernel
def t30194 : CertTree := (.conflictDup 0 2 8 10)
theorem t30194_ok : checkTreeNode 12 85 9 [1,8,0,0,4,0,6,0,7,2,3] [] [] t30194 = true := by
  decide +kernel
def t30193 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t30193_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,6,0,7,2,3] [8] [] t30193 = true := by
  decide +kernel
def t30192 : CertTree := (.conflictDup 6 8 8 11)
theorem t30192_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,6,7,8,2,3] [] [] t30192 = true := by
  decide +kernel
def t30191 : CertTree := (.branch false t56433 [(1,t56434),(2,t56435),(3,t56436),(8,t56437)])
theorem t30191_ok : checkTreeNode 12 85 9 [1,0,0,0,4,8,6,7,0,2,3] [] [] t30191 = true := by
  dsimp only [t30191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56433_ok,t56434_ok,t56435_ok,t56436_ok,t56437_ok]
  decide +kernel
def t30190 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30190_ok : checkTreeNode 12 85 9 [1,0,0,8,4,0,6,7,0,2,3] [] [] t30190 = true := by
  decide +kernel
def t30189 : CertTree := (.branch false t56428 [(1,t56429),(3,t56430),(5,t56431),(8,t56432)])
theorem t30189_ok : checkTreeNode 12 85 9 [1,0,8,0,4,0,6,7,0,2,3] [] [] t30189 = true := by
  dsimp only [t30189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56428_ok,t56429_ok,t56430_ok,t56431_ok,t56432_ok]
  decide +kernel
def t30188 : CertTree := (.advance 0 2 t56427)
theorem t30188_ok : checkTreeNode 12 85 9 [1,8,0,0,4,0,6,7,0,2,3] [] [] t30188 = true := by
  dsimp only [t30188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56427_ok]
  decide +kernel
def t30187 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t30187_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,6,7,0,2,3] [8] [] t30187 = true := by
  decide +kernel
def t30186 : CertTree := (.conflictDup 5 7 8 11)
theorem t30186_ok : checkTreeNode 12 85 9 [1,0,0,0,4,7,6,0,8,2,3] [] [] t30186 = true := by
  decide +kernel
def t30185 : CertTree := (.branch false t56422 [(1,t56423),(2,t56424),(3,t56425),(8,t56426)])
theorem t30185_ok : checkTreeNode 12 85 9 [1,0,0,0,4,7,6,8,0,2,3] [] [] t30185 = true := by
  dsimp only [t30185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56422_ok,t56423_ok,t56424_ok,t56425_ok,t56426_ok]
  decide +kernel
def t30184 : CertTree := (.dual 10000 [(263,p 0xbae5a0e2d0614828841089e3882),(790,p 0x2e890838841858e1882),(1315,p 0x1744841c38a1082),(527,p 0x842038a1082)] [])
theorem t30184_ok : checkTreeNode 12 85 9 [1,0,0,8,4,7,6,0,0,2,3] [] [] t30184 = true := by
  decide +kernel
def t30183 : CertTree := (.branch false t56417 [(1,t56418),(3,t56419),(7,t56420),(8,t56421)])
theorem t30183_ok : checkTreeNode 12 85 9 [1,0,8,0,4,7,6,0,0,2,3] [] [] t30183 = true := by
  dsimp only [t30183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56417_ok,t56418_ok,t56419_ok,t56420_ok,t56421_ok]
  decide +kernel
def t30182 : CertTree := (.advance 0 2 t56416)
theorem t30182_ok : checkTreeNode 12 85 9 [1,8,0,0,4,7,6,0,0,2,3] [] [] t30182 = true := by
  dsimp only [t30182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56416_ok]
  decide +kernel
def t30181 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t30181_ok : checkTreeNode 12 85 9 [1,0,0,0,4,7,6,0,0,2,3] [8] [] t30181 = true := by
  decide +kernel
def t15279 : CertTree := (.advance 0 2 t30199)
theorem t15279_ok : checkTreeNode 12 85 8 [1,7,0,0,4,0,0,6,0,2,3] [] [] t15279 = true := by
  dsimp only [t15279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30199_ok]
  decide +kernel
def t15278 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t15278_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,0,6,0,2,3] [7] [] t15278 = true := by
  decide +kernel
def t15277 : CertTree := (.branch false t30193 [(1,t30194),(2,t30195),(3,t30196),(5,t30197),(7,t30198)])
theorem t15277_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,6,0,7,2,3] [] [] t15277 = true := by
  dsimp only [t15277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30193_ok,t30194_ok,t30195_ok,t30196_ok,t30197_ok,t30198_ok]
  decide +kernel
def t15276 : CertTree := (.branch false t30187 [(1,t30188),(2,t30189),(3,t30190),(5,t30191),(8,t30192)])
theorem t15276_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,6,7,0,2,3] [] [] t15276 = true := by
  dsimp only [t15276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30187_ok,t30188_ok,t30189_ok,t30190_ok,t30191_ok,t30192_ok]
  decide +kernel
def t15275 : CertTree := (.branch false t30181 [(1,t30182),(2,t30183),(3,t30184),(7,t30185),(8,t30186)])
theorem t15275_ok : checkTreeNode 12 85 8 [1,0,0,0,4,7,6,0,0,2,3] [] [] t15275 = true := by
  dsimp only [t15275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30181_ok,t30182_ok,t30183_ok,t30184_ok,t30185_ok,t30186_ok]
  decide +kernel
end Pure12L85
