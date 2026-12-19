import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208903 : CertTree := (.conflictDup 3 5 8 11)
theorem t208903_ok : checkTreeNode 12 85 16 [1,8,10,14,6,7,4,12,15,2,3] [] [] t208903 = true := by
  decide +kernel
def t208902 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208902_ok : checkTreeNode 12 85 16 [1,8,10,14,6,7,4,12,0,2,3] [15] [] t208902 = true := by
  decide +kernel
def t203933 : CertTree := (.conflictDup 3 5 8 10)
theorem t203933_ok : checkTreeNode 12 85 15 [1,8,12,10,6,7,4,0,14,2,3] [] [] t203933 = true := by
  decide +kernel
def t203932 : CertTree := (.conflictDup 0 4 4 8)
theorem t203932_ok : checkTreeNode 12 85 15 [1,8,12,10,6,7,4,14,0,2,3] [] [] t203932 = true := by
  decide +kernel
def t203931 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t203931_ok : checkTreeNode 12 85 15 [1,8,12,10,6,7,4,0,0,2,3] [14] [] t203931 = true := by
  decide +kernel
def t203930 : CertTree := (.conflictDup 0 3 8 11)
theorem t203930_ok : checkTreeNode 12 85 15 [1,8,10,0,6,7,4,12,14,2,3] [] [] t203930 = true := by
  decide +kernel
def t203929 : CertTree := (.branch false t208902 [(8,t208903)])
theorem t203929_ok : checkTreeNode 12 85 15 [1,8,10,14,6,7,4,12,0,2,3] [] [] t203929 = true := by
  dsimp only [t203929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208902_ok,t208903_ok]
  decide +kernel
def t203928 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203928_ok : checkTreeNode 12 85 15 [1,8,10,0,6,7,4,12,0,2,3] [14] [] t203928 = true := by
  decide +kernel
def t203927 : CertTree := (.conflictDup 1 4 7 10)
theorem t203927_ok : checkTreeNode 12 85 15 [1,8,11,7,6,0,4,14,10,2,3] [] [] t203927 = true := by
  decide +kernel
def t203926 : CertTree := (.conflictDup 2 4 5 7)
theorem t203926_ok : checkTreeNode 12 85 15 [1,8,11,7,6,14,4,0,10,2,3] [] [] t203926 = true := by
  decide +kernel
def t203925 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203925_ok : checkTreeNode 12 85 15 [1,8,11,7,6,0,4,0,10,2,3] [14] [] t203925 = true := by
  decide +kernel
def t191882 : CertTree := (.conflictDup 2 5 7 11)
theorem t191882_ok : checkTreeNode 12 85 14 [1,0,8,11,6,10,4,13,7,2,3] [] [] t191882 = true := by
  decide +kernel
def t191881 : CertTree := (.conflictDup 0 2 5 7)
theorem t191881_ok : checkTreeNode 12 85 14 [1,13,8,11,6,10,4,0,7,2,3] [] [] t191881 = true := by
  decide +kernel
def t191880 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191880_ok : checkTreeNode 12 85 14 [1,0,8,11,6,10,4,0,7,2,3] [13] [] t191880 = true := by
  decide +kernel
def t191879 : CertTree := (.conflictDup 2 5 6 9)
theorem t191879_ok : checkTreeNode 12 85 14 [1,0,8,10,6,11,4,13,7,2,3] [] [] t191879 = true := by
  decide +kernel
def t191878 : CertTree := (.conflictDup 1 3 4 7)
theorem t191878_ok : checkTreeNode 12 85 14 [1,13,8,10,6,11,4,0,7,2,3] [] [] t191878 = true := by
  decide +kernel
def t191877 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t191877_ok : checkTreeNode 12 85 14 [1,0,8,10,6,11,4,0,7,2,3] [13] [] t191877 = true := by
  decide +kernel
def t191876 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t191876_ok : checkTreeNode 12 85 14 [1,10,8,0,6,0,4,13,7,2,3] [] [] t191876 = true := by
  decide +kernel
def t191875 : CertTree := (.conflictDup 0 3 4 6)
theorem t191875_ok : checkTreeNode 12 85 14 [1,10,8,0,6,13,4,0,7,2,3] [] [] t191875 = true := by
  decide +kernel
def t191874 : CertTree := (.conflictDup 0 3 3 5)
theorem t191874_ok : checkTreeNode 12 85 14 [1,10,8,13,6,0,4,0,7,2,3] [] [] t191874 = true := by
  decide +kernel
def t191873 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t191873_ok : checkTreeNode 12 85 14 [1,10,8,0,6,0,4,0,7,2,3] [13] [] t191873 = true := by
  decide +kernel
def t191872 : CertTree := (.conflictDup 3 5 8 11)
theorem t191872_ok : checkTreeNode 12 85 14 [1,8,0,12,6,10,4,7,13,2,3] [] [] t191872 = true := by
  decide +kernel
def t191871 : CertTree := (.conflictDup 1 3 5 8)
theorem t191871_ok : checkTreeNode 12 85 14 [1,8,13,12,6,10,4,7,0,2,3] [] [] t191871 = true := by
  decide +kernel
def t191870 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191870_ok : checkTreeNode 12 85 14 [1,8,0,12,6,10,4,7,0,2,3] [13] [] t191870 = true := by
  decide +kernel
def t191869 : CertTree := (.conflictDup 2 4 7 10)
theorem t191869_ok : checkTreeNode 12 85 14 [1,8,12,10,6,0,4,7,13,2,3] [] [] t191869 = true := by
  decide +kernel
def t191868 : CertTree := (.conflictDup 1 4 4 8)
theorem t191868_ok : checkTreeNode 12 85 14 [1,8,12,10,6,13,4,7,0,2,3] [] [] t191868 = true := by
  decide +kernel
def t191867 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191867_ok : checkTreeNode 12 85 14 [1,8,12,10,6,0,4,7,0,2,3] [13] [] t191867 = true := by
  decide +kernel
def t191866 : CertTree := (.branch false t203931 [(7,t203932),(8,t203933)])
theorem t191866_ok : checkTreeNode 12 85 14 [1,8,12,10,6,7,4,0,0,2,3] [] [] t191866 = true := by
  dsimp only [t191866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203931_ok,t203932_ok,t203933_ok]
  decide +kernel
def t191865 : CertTree := (.branch false t203928 [(3,t203929),(8,t203930)])
theorem t191865_ok : checkTreeNode 12 85 14 [1,8,10,0,6,7,4,12,0,2,3] [] [] t191865 = true := by
  dsimp only [t191865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203928_ok,t203929_ok,t203930_ok]
  decide +kernel
def t191864 : CertTree := (.branch false t203925 [(5,t203926),(7,t203927)])
theorem t191864_ok : checkTreeNode 12 85 14 [1,8,11,7,6,0,4,0,10,2,3] [] [] t191864 = true := by
  dsimp only [t191864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203925_ok,t203926_ok,t203927_ok]
  decide +kernel
def t168142 : CertTree := (.conflictDup 3 5 8 11)
theorem t168142_ok : checkTreeNode 12 85 13 [1,7,0,11,6,10,9,4,12,2,3] [] [] t168142 = true := by
  decide +kernel
def t168141 : CertTree := (.conflictDup 2 4 5 8)
theorem t168141_ok : checkTreeNode 12 85 13 [1,7,12,11,6,10,9,4,0,2,3] [] [] t168141 = true := by
  decide +kernel
def t168140 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168140_ok : checkTreeNode 12 85 13 [1,7,0,11,6,10,9,4,0,2,3] [12] [] t168140 = true := by
  decide +kernel
def t168139 : CertTree := (.conflictDup 4 6 8 11)
theorem t168139_ok : checkTreeNode 12 85 13 [1,7,0,10,6,11,9,4,12,2,3] [] [] t168139 = true := by
  decide +kernel
def t168138 : CertTree := (.conflictDup 0 3 5 7)
theorem t168138_ok : checkTreeNode 12 85 13 [1,7,12,10,6,11,9,4,0,2,3] [] [] t168138 = true := by
  decide +kernel
def t168137 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168137_ok : checkTreeNode 12 85 13 [1,7,0,10,6,11,9,4,0,2,3] [12] [] t168137 = true := by
  decide +kernel
def t168136 : CertTree := (.conflictDup 2 4 7 11)
theorem t168136_ok : checkTreeNode 12 85 13 [1,7,11,10,6,0,9,4,12,2,3] [] [] t168136 = true := by
  decide +kernel
def t168135 : CertTree := (.conflictDup 2 4 5 7)
theorem t168135_ok : checkTreeNode 12 85 13 [1,7,11,10,6,12,9,4,0,2,3] [] [] t168135 = true := by
  decide +kernel
def t168134 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t168134_ok : checkTreeNode 12 85 13 [1,7,11,10,6,0,9,4,0,2,3] [12] [] t168134 = true := by
  decide +kernel
def t168133 : CertTree := (.conflictDup 3 5 8 11)
theorem t168133_ok : checkTreeNode 12 85 13 [1,7,0,11,6,9,10,4,12,2,3] [] [] t168133 = true := by
  decide +kernel
def t168132 : CertTree := (.conflictDup 2 4 5 8)
theorem t168132_ok : checkTreeNode 12 85 13 [1,7,12,11,6,9,10,4,0,2,3] [] [] t168132 = true := by
  decide +kernel
def t168131 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168131_ok : checkTreeNode 12 85 13 [1,7,0,11,6,9,10,4,0,2,3] [12] [] t168131 = true := by
  decide +kernel
def t168130 : CertTree := (.conflictDup 2 4 7 11)
theorem t168130_ok : checkTreeNode 12 85 13 [1,7,11,10,6,9,0,4,12,2,3] [] [] t168130 = true := by
  decide +kernel
def t168129 : CertTree := (.conflictDup 3 5 6 8)
theorem t168129_ok : checkTreeNode 12 85 13 [1,7,11,10,6,9,12,4,0,2,3] [] [] t168129 = true := by
  decide +kernel
def t168128 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168128_ok : checkTreeNode 12 85 13 [1,7,11,10,6,9,0,4,0,2,3] [12] [] t168128 = true := by
  decide +kernel
def t168127 : CertTree := (.conflictDup 4 6 8 11)
theorem t168127_ok : checkTreeNode 12 85 13 [1,7,0,9,6,11,10,4,12,2,3] [] [] t168127 = true := by
  decide +kernel
def t168126 : CertTree := (.conflictDup 2 4 5 7)
theorem t168126_ok : checkTreeNode 12 85 13 [1,7,12,9,6,11,10,4,0,2,3] [] [] t168126 = true := by
  decide +kernel
def t168125 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168125_ok : checkTreeNode 12 85 13 [1,7,0,9,6,11,10,4,0,2,3] [12] [] t168125 = true := by
  decide +kernel
def t168124 : CertTree := (.conflictDup 6 8 8 10)
theorem t168124_ok : checkTreeNode 12 85 13 [1,7,11,9,6,0,10,4,12,2,3] [] [] t168124 = true := by
  decide +kernel
def t168123 : CertTree := (.conflictDup 2 5 5 8)
theorem t168123_ok : checkTreeNode 12 85 13 [1,7,11,9,6,12,10,4,0,2,3] [] [] t168123 = true := by
  decide +kernel
def t168122 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t168122_ok : checkTreeNode 12 85 13 [1,7,11,9,6,0,10,4,0,2,3] [12] [] t168122 = true := by
  decide +kernel
def t168121 : CertTree := (.conflictDup 1 3 7 10)
theorem t168121_ok : checkTreeNode 12 85 13 [1,7,11,9,6,10,0,4,12,2,3] [] [] t168121 = true := by
  decide +kernel
def t168120 : CertTree := (.conflictDup 4 6 6 8)
theorem t168120_ok : checkTreeNode 12 85 13 [1,7,11,9,6,10,12,4,0,2,3] [] [] t168120 = true := by
  decide +kernel
def t168119 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t168119_ok : checkTreeNode 12 85 13 [1,7,11,9,6,10,0,4,0,2,3] [12] [] t168119 = true := by
  decide +kernel
def t167699 : CertTree := (.branch false t191880 [(1,t191881),(7,t191882)])
theorem t167699_ok : checkTreeNode 12 85 13 [1,0,8,11,6,10,4,0,7,2,3] [] [] t167699 = true := by
  dsimp only [t167699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191880_ok,t191881_ok,t191882_ok]
  decide +kernel
def t167698 : CertTree := (.branch false t191877 [(1,t191878),(7,t191879)])
theorem t167698_ok : checkTreeNode 12 85 13 [1,0,8,10,6,11,4,0,7,2,3] [] [] t167698 = true := by
  dsimp only [t167698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191877_ok,t191878_ok,t191879_ok]
  decide +kernel
def t167697 : CertTree := (.branch false t191873 [(3,t191874),(5,t191875),(7,t191876)])
theorem t167697_ok : checkTreeNode 12 85 13 [1,10,8,0,6,0,4,0,7,2,3] [] [] t167697 = true := by
  dsimp only [t167697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191873_ok,t191874_ok,t191875_ok,t191876_ok]
  decide +kernel
def t167696 : CertTree := (.conflictDup 1 3 8 11)
theorem t167696_ok : checkTreeNode 12 85 13 [1,9,8,0,6,0,4,7,12,2,3] [] [] t167696 = true := by
  decide +kernel
def t167695 : CertTree := (.conflictDup 0 3 4 6)
theorem t167695_ok : checkTreeNode 12 85 13 [1,9,8,0,6,12,4,7,0,2,3] [] [] t167695 = true := by
  decide +kernel
def t167694 : CertTree := (.conflictDup 0 3 3 5)
theorem t167694_ok : checkTreeNode 12 85 13 [1,9,8,12,6,0,4,7,0,2,3] [] [] t167694 = true := by
  decide +kernel
def t167693 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t167693_ok : checkTreeNode 12 85 13 [1,9,8,0,6,0,4,7,0,2,3] [12] [] t167693 = true := by
  decide +kernel
def t167692 : CertTree := (.conflictDup 5 7 8 10)
theorem t167692_ok : checkTreeNode 12 85 13 [1,8,0,0,6,10,4,7,12,2,3] [] [] t167692 = true := by
  decide +kernel
def t167691 : CertTree := (.branch false t191870 [(2,t191871),(8,t191872)])
theorem t167691_ok : checkTreeNode 12 85 13 [1,8,0,12,6,10,4,7,0,2,3] [] [] t167691 = true := by
  dsimp only [t167691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191870_ok,t191871_ok,t191872_ok]
  decide +kernel
def t167690 : CertTree := (.conflictDup 0 3 5 8)
theorem t167690_ok : checkTreeNode 12 85 13 [1,8,12,0,6,10,4,7,0,2,3] [] [] t167690 = true := by
  decide +kernel
def t167689 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t167689_ok : checkTreeNode 12 85 13 [1,8,0,0,6,10,4,7,0,2,3] [12] [] t167689 = true := by
  decide +kernel
def t167688 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t167688_ok : checkTreeNode 12 85 13 [1,8,0,10,6,0,4,7,12,2,3] [] [] t167688 = true := by
  decide +kernel
def t167687 : CertTree := (.conflictDup 3 5 5 7)
theorem t167687_ok : checkTreeNode 12 85 13 [1,8,0,10,6,12,4,7,0,2,3] [] [] t167687 = true := by
  decide +kernel
def t167686 : CertTree := (.branch false t191867 [(5,t191868),(8,t191869)])
theorem t167686_ok : checkTreeNode 12 85 13 [1,8,12,10,6,0,4,7,0,2,3] [] [] t167686 = true := by
  dsimp only [t167686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191867_ok,t191868_ok,t191869_ok]
  decide +kernel
def t167685 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t167685_ok : checkTreeNode 12 85 13 [1,8,0,10,6,0,4,7,0,2,3] [12] [] t167685 = true := by
  decide +kernel
def t167684 : CertTree := (.conflictDup 0 3 7 9)
theorem t167684_ok : checkTreeNode 12 85 13 [1,8,10,0,6,0,4,7,12,2,3] [] [] t167684 = true := by
  decide +kernel
def t167683 : CertTree := (.conflictDup 1 3 4 6)
theorem t167683_ok : checkTreeNode 12 85 13 [1,8,10,0,6,12,4,7,0,2,3] [] [] t167683 = true := by
  decide +kernel
def t167682 : CertTree := (.conflictDup 1 3 3 5)
theorem t167682_ok : checkTreeNode 12 85 13 [1,8,10,12,6,0,4,7,0,2,3] [] [] t167682 = true := by
  decide +kernel
def t167681 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t167681_ok : checkTreeNode 12 85 13 [1,8,10,0,6,0,4,7,0,2,3] [12] [] t167681 = true := by
  decide +kernel
def t167680 : CertTree := (.conflictDup 4 7 8 11)
theorem t167680_ok : checkTreeNode 12 85 13 [1,9,0,8,6,7,4,0,12,2,3] [] [] t167680 = true := by
  decide +kernel
def t167679 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t167679_ok : checkTreeNode 12 85 13 [1,9,0,8,6,7,4,12,0,2,3] [] [] t167679 = true := by
  decide +kernel
def t167678 : CertTree := (.conflictDup 1 3 3 6)
theorem t167678_ok : checkTreeNode 12 85 13 [1,9,12,8,6,7,4,0,0,2,3] [] [] t167678 = true := by
  decide +kernel
def t167677 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167677_ok : checkTreeNode 12 85 13 [1,9,0,8,6,7,4,0,0,2,3] [12] [] t167677 = true := by
  decide +kernel
def t167676 : CertTree := (.conflictDup 4 7 8 11)
theorem t167676_ok : checkTreeNode 12 85 13 [1,8,0,0,6,7,4,10,12,2,3] [] [] t167676 = true := by
  decide +kernel
def t167675 : CertTree := (.dual 2 [(1,p 0xa4a418c6),(1,p 0x18c6)] [])
theorem t167675_ok : checkTreeNode 12 85 13 [1,8,0,12,6,7,4,10,0,2,3] [] [] t167675 = true := by
  decide +kernel
def t167674 : CertTree := (.conflictDup 0 3 5 8)
theorem t167674_ok : checkTreeNode 12 85 13 [1,8,12,0,6,7,4,10,0,2,3] [] [] t167674 = true := by
  decide +kernel
def t167673 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t167673_ok : checkTreeNode 12 85 13 [1,8,0,0,6,7,4,10,0,2,3] [12] [] t167673 = true := by
  decide +kernel
def t167672 : CertTree := (.conflictDup 4 7 8 11)
theorem t167672_ok : checkTreeNode 12 85 13 [1,8,0,10,6,7,4,0,12,2,3] [] [] t167672 = true := by
  decide +kernel
def t167671 : CertTree := (.conflictDup 3 5 6 8)
theorem t167671_ok : checkTreeNode 12 85 13 [1,8,0,10,6,7,4,12,0,2,3] [] [] t167671 = true := by
  decide +kernel
def t167670 : CertTree := (.advance 4 6 t191866)
theorem t167670_ok : checkTreeNode 12 85 13 [1,8,12,10,6,7,4,0,0,2,3] [] [] t167670 = true := by
  dsimp only [t167670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191866_ok]
  decide +kernel
def t167669 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t167669_ok : checkTreeNode 12 85 13 [1,8,0,10,6,7,4,0,0,2,3] [12] [] t167669 = true := by
  decide +kernel
def t167668 : CertTree := (.conflictDup 4 7 8 11)
theorem t167668_ok : checkTreeNode 12 85 13 [1,8,10,0,6,7,4,0,12,2,3] [] [] t167668 = true := by
  decide +kernel
def t167667 : CertTree := (.advance 4 6 t191865)
theorem t167667_ok : checkTreeNode 12 85 13 [1,8,10,0,6,7,4,12,0,2,3] [] [] t167667 = true := by
  dsimp only [t167667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191865_ok]
  decide +kernel
def t167666 : CertTree := (.conflictDup 1 3 3 5)
theorem t167666_ok : checkTreeNode 12 85 13 [1,8,10,12,6,7,4,0,0,2,3] [] [] t167666 = true := by
  decide +kernel
def t167665 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t167665_ok : checkTreeNode 12 85 13 [1,8,10,0,6,7,4,0,0,2,3] [12] [] t167665 = true := by
  decide +kernel
def t167664 : CertTree := (.advance 3 5 t191864)
theorem t167664_ok : checkTreeNode 12 85 13 [1,8,11,7,6,0,4,0,10,2,3] [] [] t167664 = true := by
  dsimp only [t167664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191864_ok]
  decide +kernel
def t167663 : CertTree := (.conflictDup 4 6 8 11)
theorem t167663_ok : checkTreeNode 12 85 13 [1,8,0,7,6,11,4,10,12,2,3] [] [] t167663 = true := by
  decide +kernel
def t167662 : CertTree := (.conflictDup 2 5 5 8)
theorem t167662_ok : checkTreeNode 12 85 13 [1,8,12,7,6,11,4,10,0,2,3] [] [] t167662 = true := by
  decide +kernel
def t167661 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167661_ok : checkTreeNode 12 85 13 [1,8,0,7,6,11,4,10,0,2,3] [12] [] t167661 = true := by
  decide +kernel
def t167660 : CertTree := (.conflictDup 6 8 8 10)
theorem t167660_ok : checkTreeNode 12 85 13 [1,8,11,7,6,0,4,10,12,2,3] [] [] t167660 = true := by
  decide +kernel
def t167659 : CertTree := (.conflictDup 1 4 5 8)
theorem t167659_ok : checkTreeNode 12 85 13 [1,8,11,7,6,12,4,10,0,2,3] [] [] t167659 = true := by
  decide +kernel
def t167658 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167658_ok : checkTreeNode 12 85 13 [1,8,11,7,6,0,4,10,0,2,3] [12] [] t167658 = true := by
  decide +kernel
def t167657 : CertTree := (.conflictDup 5 7 8 10)
theorem t167657_ok : checkTreeNode 12 85 13 [1,8,0,7,6,10,4,11,12,2,3] [] [] t167657 = true := by
  decide +kernel
def t167656 : CertTree := (.conflictDup 2 5 5 8)
theorem t167656_ok : checkTreeNode 12 85 13 [1,8,12,7,6,10,4,11,0,2,3] [] [] t167656 = true := by
  decide +kernel
def t167655 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167655_ok : checkTreeNode 12 85 13 [1,8,0,7,6,10,4,11,0,2,3] [12] [] t167655 = true := by
  decide +kernel
def t167654 : CertTree := (.conflictDup 2 4 8 11)
theorem t167654_ok : checkTreeNode 12 85 13 [1,8,10,7,6,0,4,11,12,2,3] [] [] t167654 = true := by
  decide +kernel
def t167653 : CertTree := (.conflictDup 1 3 4 6)
theorem t167653_ok : checkTreeNode 12 85 13 [1,8,10,7,6,12,4,11,0,2,3] [] [] t167653 = true := by
  decide +kernel
def t167652 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167652_ok : checkTreeNode 12 85 13 [1,8,10,7,6,0,4,11,0,2,3] [12] [] t167652 = true := by
  decide +kernel
def t132619 : CertTree := (.conflictDup 4 6 8 11)
theorem t132619_ok : checkTreeNode 12 85 12 [1,7,0,0,6,10,9,4,11,2,3] [] [] t132619 = true := by
  decide +kernel
def t132618 : CertTree := (.branch false t168140 [(2,t168141),(8,t168142)])
theorem t132618_ok : checkTreeNode 12 85 12 [1,7,0,11,6,10,9,4,0,2,3] [] [] t132618 = true := by
  dsimp only [t132618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168140_ok,t168141_ok,t168142_ok]
  decide +kernel
def t132617 : CertTree := (.conflictDup 0 3 5 7)
theorem t132617_ok : checkTreeNode 12 85 12 [1,7,11,0,6,10,9,4,0,2,3] [] [] t132617 = true := by
  decide +kernel
def t132616 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132616_ok : checkTreeNode 12 85 12 [1,7,0,0,6,10,9,4,0,2,3] [11] [] t132616 = true := by
  decide +kernel
def t132615 : CertTree := (.conflictDup 3 5 8 11)
theorem t132615_ok : checkTreeNode 12 85 12 [1,7,0,10,6,0,9,4,11,2,3] [] [] t132615 = true := by
  decide +kernel
def t132614 : CertTree := (.branch false t168137 [(2,t168138),(8,t168139)])
theorem t132614_ok : checkTreeNode 12 85 12 [1,7,0,10,6,11,9,4,0,2,3] [] [] t132614 = true := by
  dsimp only [t132614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168137_ok,t168138_ok,t168139_ok]
  decide +kernel
def t132613 : CertTree := (.branch false t168134 [(5,t168135),(8,t168136)])
theorem t132613_ok : checkTreeNode 12 85 12 [1,7,11,10,6,0,9,4,0,2,3] [] [] t132613 = true := by
  dsimp only [t132613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168134_ok,t168135_ok,t168136_ok]
  decide +kernel
def t132612 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132612_ok : checkTreeNode 12 85 12 [1,7,0,10,6,0,9,4,0,2,3] [11] [] t132612 = true := by
  decide +kernel
def t132611 : CertTree := (.conflictDup 6 8 8 10)
theorem t132611_ok : checkTreeNode 12 85 12 [1,7,10,0,6,0,9,4,11,2,3] [] [] t132611 = true := by
  decide +kernel
def t132610 : CertTree := (.conflictDup 1 3 4 6)
theorem t132610_ok : checkTreeNode 12 85 12 [1,7,10,0,6,11,9,4,0,2,3] [] [] t132610 = true := by
  decide +kernel
def t132609 : CertTree := (.conflictDup 1 3 3 5)
theorem t132609_ok : checkTreeNode 12 85 12 [1,7,10,11,6,0,9,4,0,2,3] [] [] t132609 = true := by
  decide +kernel
def t132608 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t132608_ok : checkTreeNode 12 85 12 [1,7,10,0,6,0,9,4,0,2,3] [11] [] t132608 = true := by
  decide +kernel
def t132607 : CertTree := (.conflictDup 4 6 7 9)
theorem t132607_ok : checkTreeNode 12 85 12 [1,7,0,0,6,9,10,4,11,2,3] [] [] t132607 = true := by
  decide +kernel
def t132606 : CertTree := (.branch false t168131 [(2,t168132),(8,t168133)])
theorem t132606_ok : checkTreeNode 12 85 12 [1,7,0,11,6,9,10,4,0,2,3] [] [] t132606 = true := by
  dsimp only [t132606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168131_ok,t168132_ok,t168133_ok]
  decide +kernel
def t132605 : CertTree := (.conflictDup 0 3 5 7)
theorem t132605_ok : checkTreeNode 12 85 12 [1,7,11,0,6,9,10,4,0,2,3] [] [] t132605 = true := by
  decide +kernel
def t132604 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132604_ok : checkTreeNode 12 85 12 [1,7,0,0,6,9,10,4,0,2,3] [11] [] t132604 = true := by
  decide +kernel
def t132603 : CertTree := (.conflictDup 3 5 8 11)
theorem t132603_ok : checkTreeNode 12 85 12 [1,7,0,10,6,9,0,4,11,2,3] [] [] t132603 = true := by
  decide +kernel
def t132602 : CertTree := (.conflictDup 4 6 6 8)
theorem t132602_ok : checkTreeNode 12 85 12 [1,7,0,10,6,9,11,4,0,2,3] [] [] t132602 = true := by
  decide +kernel
def t132601 : CertTree := (.branch false t168128 [(6,t168129),(8,t168130)])
theorem t132601_ok : checkTreeNode 12 85 12 [1,7,11,10,6,9,0,4,0,2,3] [] [] t132601 = true := by
  dsimp only [t132601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168128_ok,t168129_ok,t168130_ok]
  decide +kernel
def t132600 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132600_ok : checkTreeNode 12 85 12 [1,7,0,10,6,9,0,4,0,2,3] [11] [] t132600 = true := by
  decide +kernel
def t132599 : CertTree := (.conflictDup 1 3 7 10)
theorem t132599_ok : checkTreeNode 12 85 12 [1,7,10,0,6,9,0,4,11,2,3] [] [] t132599 = true := by
  decide +kernel
def t132598 : CertTree := (.conflictDup 4 6 6 8)
theorem t132598_ok : checkTreeNode 12 85 12 [1,7,10,0,6,9,11,4,0,2,3] [] [] t132598 = true := by
  decide +kernel
def t132597 : CertTree := (.conflictDup 1 3 3 5)
theorem t132597_ok : checkTreeNode 12 85 12 [1,7,10,11,6,9,0,4,0,2,3] [] [] t132597 = true := by
  decide +kernel
def t132596 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132596_ok : checkTreeNode 12 85 12 [1,7,10,0,6,9,0,4,0,2,3] [11] [] t132596 = true := by
  decide +kernel
def t132595 : CertTree := (.conflictDup 3 5 7 9)
theorem t132595_ok : checkTreeNode 12 85 12 [1,7,0,9,6,0,10,4,11,2,3] [] [] t132595 = true := by
  decide +kernel
def t132594 : CertTree := (.branch false t168125 [(2,t168126),(8,t168127)])
theorem t132594_ok : checkTreeNode 12 85 12 [1,7,0,9,6,11,10,4,0,2,3] [] [] t132594 = true := by
  dsimp only [t132594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168125_ok,t168126_ok,t168127_ok]
  decide +kernel
def t132593 : CertTree := (.branch false t168122 [(5,t168123),(8,t168124)])
theorem t132593_ok : checkTreeNode 12 85 12 [1,7,11,9,6,0,10,4,0,2,3] [] [] t132593 = true := by
  dsimp only [t132593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168122_ok,t168123_ok,t168124_ok]
  decide +kernel
def t132592 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132592_ok : checkTreeNode 12 85 12 [1,7,0,9,6,0,10,4,0,2,3] [11] [] t132592 = true := by
  decide +kernel
def t132591 : CertTree := (.conflictDup 4 6 8 11)
theorem t132591_ok : checkTreeNode 12 85 12 [1,7,0,9,6,10,0,4,11,2,3] [] [] t132591 = true := by
  decide +kernel
def t132590 : CertTree := (.conflictDup 3 5 6 8)
theorem t132590_ok : checkTreeNode 12 85 12 [1,7,0,9,6,10,11,4,0,2,3] [] [] t132590 = true := by
  decide +kernel
def t132589 : CertTree := (.branch false t168119 [(6,t168120),(8,t168121)])
theorem t132589_ok : checkTreeNode 12 85 12 [1,7,11,9,6,10,0,4,0,2,3] [] [] t132589 = true := by
  dsimp only [t132589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168119_ok,t168120_ok,t168121_ok]
  decide +kernel
def t132588 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132588_ok : checkTreeNode 12 85 12 [1,7,0,9,6,10,0,4,0,2,3] [11] [] t132588 = true := by
  decide +kernel
def t132587 : CertTree := (.conflictDup 1 3 7 10)
theorem t132587_ok : checkTreeNode 12 85 12 [1,7,10,9,6,0,0,4,11,2,3] [] [] t132587 = true := by
  decide +kernel
def t132586 : CertTree := (.conflictDup 3 5 6 8)
theorem t132586_ok : checkTreeNode 12 85 12 [1,7,10,9,6,0,11,4,0,2,3] [] [] t132586 = true := by
  decide +kernel
def t132585 : CertTree := (.conflictDup 1 3 4 6)
theorem t132585_ok : checkTreeNode 12 85 12 [1,7,10,9,6,11,0,4,0,2,3] [] [] t132585 = true := by
  decide +kernel
def t132584 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t132584_ok : checkTreeNode 12 85 12 [1,7,10,9,6,0,0,4,0,2,3] [11] [] t132584 = true := by
  decide +kernel
def t132583 : CertTree := (.conflictDup 1 3 8 11)
theorem t132583_ok : checkTreeNode 12 85 12 [1,7,9,0,6,0,10,4,11,2,3] [] [] t132583 = true := by
  decide +kernel
def t132582 : CertTree := (.conflictDup 0 3 4 6)
theorem t132582_ok : checkTreeNode 12 85 12 [1,7,9,0,6,11,10,4,0,2,3] [] [] t132582 = true := by
  decide +kernel
def t132581 : CertTree := (.conflictDup 0 3 3 5)
theorem t132581_ok : checkTreeNode 12 85 12 [1,7,9,11,6,0,10,4,0,2,3] [] [] t132581 = true := by
  decide +kernel
def t132580 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t132580_ok : checkTreeNode 12 85 12 [1,7,9,0,6,0,10,4,0,2,3] [11] [] t132580 = true := by
  decide +kernel
def t132102 : CertTree := (.conflictDup 2 4 7 9)
theorem t132102_ok : checkTreeNode 12 85 12 [1,0,10,8,6,0,4,11,7,2,3] [] [] t132102 = true := by
  decide +kernel
def t132101 : CertTree := (.dual 9998 [(833,p 0x2e5a0e2106122082),(2500,p 0x21080a1082)] [])
theorem t132101_ok : checkTreeNode 12 85 12 [1,0,10,8,6,11,4,0,7,2,3] [] [] t132101 = true := by
  decide +kernel
def t132100 : CertTree := (.conflictDup 0 2 8 11)
theorem t132100_ok : checkTreeNode 12 85 12 [1,11,10,8,6,0,4,0,7,2,3] [] [] t132100 = true := by
  decide +kernel
def t132099 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t132099_ok : checkTreeNode 12 85 12 [1,0,10,8,6,0,4,0,7,2,3] [11] [] t132099 = true := by
  decide +kernel
def t132098 : CertTree := (.conflictDup 4 7 7 10)
theorem t132098_ok : checkTreeNode 12 85 12 [1,0,8,0,6,10,4,11,7,2,3] [] [] t132098 = true := by
  decide +kernel
def t132097 : CertTree := (.advance 8 11 t167699)
theorem t132097_ok : checkTreeNode 12 85 12 [1,0,8,11,6,10,4,0,7,2,3] [] [] t132097 = true := by
  dsimp only [t132097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167699_ok]
  decide +kernel
def t132096 : CertTree := (.conflictDup 0 2 8 11)
theorem t132096_ok : checkTreeNode 12 85 12 [1,11,8,0,6,10,4,0,7,2,3] [] [] t132096 = true := by
  decide +kernel
def t132095 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t132095_ok : checkTreeNode 12 85 12 [1,0,8,0,6,10,4,0,7,2,3] [11] [] t132095 = true := by
  decide +kernel
def t132094 : CertTree := (.conflictDup 2 4 7 9)
theorem t132094_ok : checkTreeNode 12 85 12 [1,0,8,10,6,0,4,11,7,2,3] [] [] t132094 = true := by
  decide +kernel
def t132093 : CertTree := (.advance 8 11 t167698)
theorem t132093_ok : checkTreeNode 12 85 12 [1,0,8,10,6,11,4,0,7,2,3] [] [] t132093 = true := by
  dsimp only [t132093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167698_ok]
  decide +kernel
def t132092 : CertTree := (.conflictDup 0 2 8 11)
theorem t132092_ok : checkTreeNode 12 85 12 [1,11,8,10,6,0,4,0,7,2,3] [] [] t132092 = true := by
  decide +kernel
def t132091 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t132091_ok : checkTreeNode 12 85 12 [1,0,8,10,6,0,4,0,7,2,3] [11] [] t132091 = true := by
  decide +kernel
def t132090 : CertTree := (.advance 8 11 t167697)
theorem t132090_ok : checkTreeNode 12 85 12 [1,10,8,0,6,0,4,0,7,2,3] [] [] t132090 = true := by
  dsimp only [t132090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167697_ok]
  decide +kernel
def t132089 : CertTree := (.branch false t167693 [(3,t167694),(5,t167695),(8,t167696)])
theorem t132089_ok : checkTreeNode 12 85 12 [1,9,8,0,6,0,4,7,0,2,3] [] [] t132089 = true := by
  dsimp only [t132089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167693_ok,t167694_ok,t167695_ok,t167696_ok]
  decide +kernel
def t132088 : CertTree := (.branch false t167689 [(2,t167690),(3,t167691),(8,t167692)])
theorem t132088_ok : checkTreeNode 12 85 12 [1,8,0,0,6,10,4,7,0,2,3] [] [] t132088 = true := by
  dsimp only [t132088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167689_ok,t167690_ok,t167691_ok,t167692_ok]
  decide +kernel
def t132087 : CertTree := (.branch false t167685 [(2,t167686),(5,t167687),(8,t167688)])
theorem t132087_ok : checkTreeNode 12 85 12 [1,8,0,10,6,0,4,7,0,2,3] [] [] t132087 = true := by
  dsimp only [t132087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167685_ok,t167686_ok,t167687_ok,t167688_ok]
  decide +kernel
def t132086 : CertTree := (.branch false t167681 [(3,t167682),(5,t167683),(8,t167684)])
theorem t132086_ok : checkTreeNode 12 85 12 [1,8,10,0,6,0,4,7,0,2,3] [] [] t132086 = true := by
  dsimp only [t132086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167681_ok,t167682_ok,t167683_ok,t167684_ok]
  decide +kernel
def t132085 : CertTree := (.branch false t167677 [(2,t167678),(7,t167679),(8,t167680)])
theorem t132085_ok : checkTreeNode 12 85 12 [1,9,0,8,6,7,4,0,0,2,3] [] [] t132085 = true := by
  dsimp only [t132085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167677_ok,t167678_ok,t167679_ok,t167680_ok]
  decide +kernel
def t132084 : CertTree := (.branch false t167673 [(2,t167674),(3,t167675),(8,t167676)])
theorem t132084_ok : checkTreeNode 12 85 12 [1,8,0,0,6,7,4,10,0,2,3] [] [] t132084 = true := by
  dsimp only [t132084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167673_ok,t167674_ok,t167675_ok,t167676_ok]
  decide +kernel
def t132083 : CertTree := (.branch false t167669 [(2,t167670),(7,t167671),(8,t167672)])
theorem t132083_ok : checkTreeNode 12 85 12 [1,8,0,10,6,7,4,0,0,2,3] [] [] t132083 = true := by
  dsimp only [t132083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167669_ok,t167670_ok,t167671_ok,t167672_ok]
  decide +kernel
def t132082 : CertTree := (.branch false t167665 [(3,t167666),(7,t167667),(8,t167668)])
theorem t132082_ok : checkTreeNode 12 85 12 [1,8,10,0,6,7,4,0,0,2,3] [] [] t132082 = true := by
  dsimp only [t132082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167665_ok,t167666_ok,t167667_ok,t167668_ok]
  decide +kernel
def t132081 : CertTree := (.conflictDup 3 5 8 10)
theorem t132081_ok : checkTreeNode 12 85 12 [1,9,0,7,6,8,4,0,11,2,3] [] [] t132081 = true := by
  decide +kernel
def t132080 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c3c518828c2)] [])
theorem t132080_ok : checkTreeNode 12 85 12 [1,9,0,7,6,8,4,11,0,2,3] [] [] t132080 = true := by
  decide +kernel
def t132079 : CertTree := (.conflictDup 2 4 4 7)
theorem t132079_ok : checkTreeNode 12 85 12 [1,9,11,7,6,8,4,0,0,2,3] [] [] t132079 = true := by
  decide +kernel
def t132078 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t132078_ok : checkTreeNode 12 85 12 [1,9,0,7,6,8,4,0,0,2,3] [11] [] t132078 = true := by
  decide +kernel
def t132077 : CertTree := (.conflictDup 3 5 8 10)
theorem t132077_ok : checkTreeNode 12 85 12 [1,9,8,7,6,0,4,0,11,2,3] [] [] t132077 = true := by
  decide +kernel
def t132076 : CertTree := (.conflictDup 2 4 6 8)
theorem t132076_ok : checkTreeNode 12 85 12 [1,9,8,7,6,0,4,11,0,2,3] [] [] t132076 = true := by
  decide +kernel
def t132075 : CertTree := (.conflictDup 2 4 5 7)
theorem t132075_ok : checkTreeNode 12 85 12 [1,9,8,7,6,11,4,0,0,2,3] [] [] t132075 = true := by
  decide +kernel
def t132074 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t132074_ok : checkTreeNode 12 85 12 [1,9,8,7,6,0,4,0,0,2,3] [11] [] t132074 = true := by
  decide +kernel
def t132073 : CertTree := (.conflictDup 6 8 8 11)
theorem t132073_ok : checkTreeNode 12 85 12 [1,8,0,7,6,0,4,11,10,2,3] [] [] t132073 = true := by
  decide +kernel
def t132072 : CertTree := (.conflictDup 5 7 8 11)
theorem t132072_ok : checkTreeNode 12 85 12 [1,8,0,7,6,11,4,0,10,2,3] [] [] t132072 = true := by
  decide +kernel
def t132071 : CertTree := (.advance 8 10 t167664)
theorem t132071_ok : checkTreeNode 12 85 12 [1,8,11,7,6,0,4,0,10,2,3] [] [] t132071 = true := by
  dsimp only [t132071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167664_ok]
  decide +kernel
def t132070 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t132070_ok : checkTreeNode 12 85 12 [1,8,0,7,6,0,4,0,10,2,3] [11] [] t132070 = true := by
  decide +kernel
def t132069 : CertTree := (.conflictDup 3 5 8 10)
theorem t132069_ok : checkTreeNode 12 85 12 [1,8,0,7,6,0,4,10,11,2,3] [] [] t132069 = true := by
  decide +kernel
def t132068 : CertTree := (.branch false t167661 [(2,t167662),(8,t167663)])
theorem t132068_ok : checkTreeNode 12 85 12 [1,8,0,7,6,11,4,10,0,2,3] [] [] t132068 = true := by
  dsimp only [t132068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167661_ok,t167662_ok,t167663_ok]
  decide +kernel
def t132067 : CertTree := (.branch false t167658 [(5,t167659),(8,t167660)])
theorem t132067_ok : checkTreeNode 12 85 12 [1,8,11,7,6,0,4,10,0,2,3] [] [] t132067 = true := by
  dsimp only [t132067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167658_ok,t167659_ok,t167660_ok]
  decide +kernel
def t132066 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132066_ok : checkTreeNode 12 85 12 [1,8,0,7,6,0,4,10,0,2,3] [11] [] t132066 = true := by
  decide +kernel
def t132065 : CertTree := (.conflictDup 4 6 8 11)
theorem t132065_ok : checkTreeNode 12 85 12 [1,8,0,7,6,10,4,0,11,2,3] [] [] t132065 = true := by
  decide +kernel
def t132064 : CertTree := (.branch false t167655 [(2,t167656),(8,t167657)])
theorem t132064_ok : checkTreeNode 12 85 12 [1,8,0,7,6,10,4,11,0,2,3] [] [] t132064 = true := by
  dsimp only [t132064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167655_ok,t167656_ok,t167657_ok]
  decide +kernel
def t132063 : CertTree := (.conflictDup 0 3 4 7)
theorem t132063_ok : checkTreeNode 12 85 12 [1,8,11,7,6,10,4,0,0,2,3] [] [] t132063 = true := by
  decide +kernel
def t132062 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t132062_ok : checkTreeNode 12 85 12 [1,8,0,7,6,10,4,0,0,2,3] [11] [] t132062 = true := by
  decide +kernel
def t132061 : CertTree := (.conflictDup 3 5 8 10)
theorem t132061_ok : checkTreeNode 12 85 12 [1,8,10,7,6,0,4,0,11,2,3] [] [] t132061 = true := by
  decide +kernel
def t132060 : CertTree := (.branch false t167652 [(5,t167653),(8,t167654)])
theorem t132060_ok : checkTreeNode 12 85 12 [1,8,10,7,6,0,4,11,0,2,3] [] [] t132060 = true := by
  dsimp only [t132060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167652_ok,t167653_ok,t167654_ok]
  decide +kernel
def t132059 : CertTree := (.conflictDup 2 4 4 6)
theorem t132059_ok : checkTreeNode 12 85 12 [1,8,10,7,6,11,4,0,0,2,3] [] [] t132059 = true := by
  decide +kernel
def t132058 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t132058_ok : checkTreeNode 12 85 12 [1,8,10,7,6,0,4,0,0,2,3] [11] [] t132058 = true := by
  decide +kernel
def t94138 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94138_ok : checkTreeNode 12 85 11 [1,7,0,0,6,0,9,4,10,2,3] [] [] t94138 = true := by
  decide +kernel
def t94137 : CertTree := (.branch false t132616 [(2,t132617),(3,t132618),(8,t132619)])
theorem t94137_ok : checkTreeNode 12 85 11 [1,7,0,0,6,10,9,4,0,2,3] [] [] t94137 = true := by
  dsimp only [t94137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132616_ok,t132617_ok,t132618_ok,t132619_ok]
  decide +kernel
def t94136 : CertTree := (.branch false t132612 [(2,t132613),(5,t132614),(8,t132615)])
theorem t94136_ok : checkTreeNode 12 85 11 [1,7,0,10,6,0,9,4,0,2,3] [] [] t94136 = true := by
  dsimp only [t94136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132612_ok,t132613_ok,t132614_ok,t132615_ok]
  decide +kernel
def t94135 : CertTree := (.branch false t132608 [(3,t132609),(5,t132610),(8,t132611)])
theorem t94135_ok : checkTreeNode 12 85 11 [1,7,10,0,6,0,9,4,0,2,3] [] [] t94135 = true := by
  dsimp only [t94135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132608_ok,t132609_ok,t132610_ok,t132611_ok]
  decide +kernel
def t94134 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t94134_ok : checkTreeNode 12 85 11 [1,7,0,0,6,0,9,4,0,2,3] [10] [] t94134 = true := by
  decide +kernel
def t94133 : CertTree := (.conflictDup 4 6 8 11)
theorem t94133_ok : checkTreeNode 12 85 11 [1,7,0,0,6,9,0,4,10,2,3] [] [] t94133 = true := by
  decide +kernel
def t94132 : CertTree := (.branch false t132604 [(2,t132605),(3,t132606),(8,t132607)])
theorem t94132_ok : checkTreeNode 12 85 11 [1,7,0,0,6,9,10,4,0,2,3] [] [] t94132 = true := by
  dsimp only [t94132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132604_ok,t132605_ok,t132606_ok,t132607_ok]
  decide +kernel
def t94131 : CertTree := (.branch false t132600 [(2,t132601),(6,t132602),(8,t132603)])
theorem t94131_ok : checkTreeNode 12 85 11 [1,7,0,10,6,9,0,4,0,2,3] [] [] t94131 = true := by
  dsimp only [t94131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132600_ok,t132601_ok,t132602_ok,t132603_ok]
  decide +kernel
def t94130 : CertTree := (.branch false t132596 [(3,t132597),(6,t132598),(8,t132599)])
theorem t94130_ok : checkTreeNode 12 85 11 [1,7,10,0,6,9,0,4,0,2,3] [] [] t94130 = true := by
  dsimp only [t94130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132596_ok,t132597_ok,t132598_ok,t132599_ok]
  decide +kernel
def t94129 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94129_ok : checkTreeNode 12 85 11 [1,7,0,0,6,9,0,4,0,2,3] [10] [] t94129 = true := by
  decide +kernel
def t94128 : CertTree := (.conflictDup 3 5 8 11)
theorem t94128_ok : checkTreeNode 12 85 11 [1,7,0,9,6,0,0,4,10,2,3] [] [] t94128 = true := by
  decide +kernel
def t94127 : CertTree := (.branch false t132592 [(2,t132593),(5,t132594),(8,t132595)])
theorem t94127_ok : checkTreeNode 12 85 11 [1,7,0,9,6,0,10,4,0,2,3] [] [] t94127 = true := by
  dsimp only [t94127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132592_ok,t132593_ok,t132594_ok,t132595_ok]
  decide +kernel
def t94126 : CertTree := (.branch false t132588 [(2,t132589),(6,t132590),(8,t132591)])
theorem t94126_ok : checkTreeNode 12 85 11 [1,7,0,9,6,10,0,4,0,2,3] [] [] t94126 = true := by
  dsimp only [t94126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132588_ok,t132589_ok,t132590_ok,t132591_ok]
  decide +kernel
def t94125 : CertTree := (.branch false t132584 [(5,t132585),(6,t132586),(8,t132587)])
theorem t94125_ok : checkTreeNode 12 85 11 [1,7,10,9,6,0,0,4,0,2,3] [] [] t94125 = true := by
  dsimp only [t94125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132584_ok,t132585_ok,t132586_ok,t132587_ok]
  decide +kernel
def t94124 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t94124_ok : checkTreeNode 12 85 11 [1,7,0,9,6,0,0,4,0,2,3] [10] [] t94124 = true := by
  decide +kernel
def t94123 : CertTree := (.conflictDup 1 3 7 10)
theorem t94123_ok : checkTreeNode 12 85 11 [1,7,9,0,6,0,0,4,10,2,3] [] [] t94123 = true := by
  decide +kernel
def t94122 : CertTree := (.branch false t132580 [(3,t132581),(5,t132582),(8,t132583)])
theorem t94122_ok : checkTreeNode 12 85 11 [1,7,9,0,6,0,10,4,0,2,3] [] [] t94122 = true := by
  dsimp only [t94122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132580_ok,t132581_ok,t132582_ok,t132583_ok]
  decide +kernel
def t94121 : CertTree := (.conflictDup 1 3 4 6)
theorem t94121_ok : checkTreeNode 12 85 11 [1,7,9,0,6,10,0,4,0,2,3] [] [] t94121 = true := by
  decide +kernel
def t94120 : CertTree := (.conflictDup 1 3 3 5)
theorem t94120_ok : checkTreeNode 12 85 11 [1,7,9,10,6,0,0,4,0,2,3] [] [] t94120 = true := by
  decide +kernel
def t94119 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t94119_ok : checkTreeNode 12 85 11 [1,7,9,0,6,0,0,4,0,2,3] [10] [] t94119 = true := by
  decide +kernel
def t93838 : CertTree := (.conflictDup 3 5 6 8)
theorem t93838_ok : checkTreeNode 12 85 11 [1,0,0,8,6,0,4,10,7,2,3] [] [] t93838 = true := by
  decide +kernel
def t93837 : CertTree := (.conflictDup 3 5 5 7)
theorem t93837_ok : checkTreeNode 12 85 11 [1,0,0,8,6,10,4,0,7,2,3] [] [] t93837 = true := by
  decide +kernel
def t93836 : CertTree := (.branch false t132099 [(1,t132100),(5,t132101),(7,t132102)])
theorem t93836_ok : checkTreeNode 12 85 11 [1,0,10,8,6,0,4,0,7,2,3] [] [] t93836 = true := by
  dsimp only [t93836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132099_ok,t132100_ok,t132101_ok,t132102_ok]
  decide +kernel
def t93835 : CertTree := (.dual 1 [(1,p 0x10840631818c6)] [])
theorem t93835_ok : checkTreeNode 12 85 11 [1,10,0,8,6,0,4,0,7,2,3] [] [] t93835 = true := by
  decide +kernel
def t93834 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t93834_ok : checkTreeNode 12 85 11 [1,0,0,8,6,0,4,0,7,2,3] [10] [] t93834 = true := by
  decide +kernel
def t93833 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t93833_ok : checkTreeNode 12 85 11 [1,0,8,0,6,0,4,10,7,2,3] [] [] t93833 = true := by
  decide +kernel
def t93832 : CertTree := (.branch false t132095 [(1,t132096),(3,t132097),(7,t132098)])
theorem t93832_ok : checkTreeNode 12 85 11 [1,0,8,0,6,10,4,0,7,2,3] [] [] t93832 = true := by
  dsimp only [t93832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132095_ok,t132096_ok,t132097_ok,t132098_ok]
  decide +kernel
def t93831 : CertTree := (.branch false t132091 [(1,t132092),(5,t132093),(7,t132094)])
theorem t93831_ok : checkTreeNode 12 85 11 [1,0,8,10,6,0,4,0,7,2,3] [] [] t93831 = true := by
  dsimp only [t93831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132091_ok,t132092_ok,t132093_ok,t132094_ok]
  decide +kernel
def t93830 : CertTree := (.advance 0 2 t132090)
theorem t93830_ok : checkTreeNode 12 85 11 [1,10,8,0,6,0,4,0,7,2,3] [] [] t93830 = true := by
  dsimp only [t93830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132090_ok]
  decide +kernel
def t93829 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t93829_ok : checkTreeNode 12 85 11 [1,0,8,0,6,0,4,0,7,2,3] [10] [] t93829 = true := by
  decide +kernel
def t93828 : CertTree := (.conflictDup 4 6 8 11)
theorem t93828_ok : checkTreeNode 12 85 11 [1,0,8,0,6,9,4,7,10,2,3] [] [] t93828 = true := by
  decide +kernel
def t93827 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t93827_ok : checkTreeNode 12 85 11 [1,0,8,10,6,9,4,7,0,2,3] [] [] t93827 = true := by
  decide +kernel
def t93826 : CertTree := (.conflictDup 0 2 6 8)
theorem t93826_ok : checkTreeNode 12 85 11 [1,10,8,0,6,9,4,7,0,2,3] [] [] t93826 = true := by
  decide +kernel
def t93825 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93825_ok : checkTreeNode 12 85 11 [1,0,8,0,6,9,4,7,0,2,3] [10] [] t93825 = true := by
  decide +kernel
def t93824 : CertTree := (.advance 6 8 t132089)
theorem t93824_ok : checkTreeNode 12 85 11 [1,9,8,0,6,0,4,7,0,2,3] [] [] t93824 = true := by
  dsimp only [t93824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132089_ok]
  decide +kernel
def t93823 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93823_ok : checkTreeNode 12 85 11 [1,8,0,0,6,0,4,7,10,2,3] [] [] t93823 = true := by
  decide +kernel
def t93822 : CertTree := (.advance 6 8 t132088)
theorem t93822_ok : checkTreeNode 12 85 11 [1,8,0,0,6,10,4,7,0,2,3] [] [] t93822 = true := by
  dsimp only [t93822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132088_ok]
  decide +kernel
def t93821 : CertTree := (.advance 6 8 t132087)
theorem t93821_ok : checkTreeNode 12 85 11 [1,8,0,10,6,0,4,7,0,2,3] [] [] t93821 = true := by
  dsimp only [t93821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132087_ok]
  decide +kernel
def t93820 : CertTree := (.advance 6 8 t132086)
theorem t93820_ok : checkTreeNode 12 85 11 [1,8,10,0,6,0,4,7,0,2,3] [] [] t93820 = true := by
  dsimp only [t93820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132086_ok]
  decide +kernel
def t93819 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93819_ok : checkTreeNode 12 85 11 [1,8,0,0,6,0,4,7,0,2,3] [10] [] t93819 = true := by
  decide +kernel
def t93818 : CertTree := (.advance 5 7 t132085)
theorem t93818_ok : checkTreeNode 12 85 11 [1,9,0,8,6,7,4,0,0,2,3] [] [] t93818 = true := by
  dsimp only [t93818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132085_ok]
  decide +kernel
def t93817 : CertTree := (.dual 10000 [(3333,p 0x890838b1c318818c2),(3334,p 0x84202108)] [])
theorem t93817_ok : checkTreeNode 12 85 11 [1,8,0,0,6,7,4,0,10,2,3] [] [] t93817 = true := by
  decide +kernel
def t93816 : CertTree := (.advance 5 7 t132084)
theorem t93816_ok : checkTreeNode 12 85 11 [1,8,0,0,6,7,4,10,0,2,3] [] [] t93816 = true := by
  dsimp only [t93816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132084_ok]
  decide +kernel
def t93815 : CertTree := (.advance 5 7 t132083)
theorem t93815_ok : checkTreeNode 12 85 11 [1,8,0,10,6,7,4,0,0,2,3] [] [] t93815 = true := by
  dsimp only [t93815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132083_ok]
  decide +kernel
def t93814 : CertTree := (.advance 5 7 t132082)
theorem t93814_ok : checkTreeNode 12 85 11 [1,8,10,0,6,7,4,0,0,2,3] [] [] t93814 = true := by
  dsimp only [t93814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132082_ok]
  decide +kernel
def t93813 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t93813_ok : checkTreeNode 12 85 11 [1,8,0,0,6,7,4,0,0,2,3] [10] [] t93813 = true := by
  decide +kernel
def t93812 : CertTree := (.branch false t132078 [(2,t132079),(7,t132080),(8,t132081)])
theorem t93812_ok : checkTreeNode 12 85 11 [1,9,0,7,6,8,4,0,0,2,3] [] [] t93812 = true := by
  dsimp only [t93812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132078_ok,t132079_ok,t132080_ok,t132081_ok]
  decide +kernel
def t93811 : CertTree := (.branch false t132074 [(5,t132075),(7,t132076),(8,t132077)])
theorem t93811_ok : checkTreeNode 12 85 11 [1,9,8,7,6,0,4,0,0,2,3] [] [] t93811 = true := by
  dsimp only [t93811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132074_ok,t132075_ok,t132076_ok,t132077_ok]
  decide +kernel
def t93810 : CertTree := (.branch false t132070 [(2,t132071),(5,t132072),(7,t132073)])
theorem t93810_ok : checkTreeNode 12 85 11 [1,8,0,7,6,0,4,0,10,2,3] [] [] t93810 = true := by
  dsimp only [t93810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132070_ok,t132071_ok,t132072_ok,t132073_ok]
  decide +kernel
def t93809 : CertTree := (.branch false t132066 [(2,t132067),(5,t132068),(8,t132069)])
theorem t93809_ok : checkTreeNode 12 85 11 [1,8,0,7,6,0,4,10,0,2,3] [] [] t93809 = true := by
  dsimp only [t93809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132066_ok,t132067_ok,t132068_ok,t132069_ok]
  decide +kernel
def t93808 : CertTree := (.branch false t132062 [(2,t132063),(7,t132064),(8,t132065)])
theorem t93808_ok : checkTreeNode 12 85 11 [1,8,0,7,6,10,4,0,0,2,3] [] [] t93808 = true := by
  dsimp only [t93808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132062_ok,t132063_ok,t132064_ok,t132065_ok]
  decide +kernel
def t93807 : CertTree := (.branch false t132058 [(5,t132059),(7,t132060),(8,t132061)])
theorem t93807_ok : checkTreeNode 12 85 11 [1,8,10,7,6,0,4,0,0,2,3] [] [] t93807 = true := by
  dsimp only [t93807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132058_ok,t132059_ok,t132060_ok,t132061_ok]
  decide +kernel
def t93806 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t93806_ok : checkTreeNode 12 85 11 [1,8,0,7,6,0,4,0,0,2,3] [10] [] t93806 = true := by
  decide +kernel
def t57288 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t57288_ok : checkTreeNode 12 85 10 [1,7,0,0,6,0,0,4,9,2,3] [] [] t57288 = true := by
  decide +kernel
def t57287 : CertTree := (.branch false t94134 [(2,t94135),(3,t94136),(5,t94137),(8,t94138)])
theorem t57287_ok : checkTreeNode 12 85 10 [1,7,0,0,6,0,9,4,0,2,3] [] [] t57287 = true := by
  dsimp only [t57287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94134_ok,t94135_ok,t94136_ok,t94137_ok,t94138_ok]
  decide +kernel
def t57286 : CertTree := (.branch false t94129 [(2,t94130),(3,t94131),(6,t94132),(8,t94133)])
theorem t57286_ok : checkTreeNode 12 85 10 [1,7,0,0,6,9,0,4,0,2,3] [] [] t57286 = true := by
  dsimp only [t57286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94129_ok,t94130_ok,t94131_ok,t94132_ok,t94133_ok]
  decide +kernel
def t57285 : CertTree := (.branch false t94124 [(2,t94125),(5,t94126),(6,t94127),(8,t94128)])
theorem t57285_ok : checkTreeNode 12 85 10 [1,7,0,9,6,0,0,4,0,2,3] [] [] t57285 = true := by
  dsimp only [t57285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94124_ok,t94125_ok,t94126_ok,t94127_ok,t94128_ok]
  decide +kernel
def t57284 : CertTree := (.branch false t94119 [(3,t94120),(5,t94121),(6,t94122),(8,t94123)])
theorem t57284_ok : checkTreeNode 12 85 10 [1,7,9,0,6,0,0,4,0,2,3] [] [] t57284 = true := by
  dsimp only [t57284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94119_ok,t94120_ok,t94121_ok,t94122_ok,t94123_ok]
  decide +kernel
def t57283 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t57283_ok : checkTreeNode 12 85 10 [1,7,0,0,6,0,0,4,0,2,3] [9] [] t57283 = true := by
  decide +kernel
def t57053 : CertTree := (.branch false t93834 [(1,t93835),(2,t93836),(5,t93837),(7,t93838)])
theorem t57053_ok : checkTreeNode 12 85 10 [1,0,0,8,6,0,4,0,7,2,3] [] [] t57053 = true := by
  dsimp only [t57053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93834_ok,t93835_ok,t93836_ok,t93837_ok,t93838_ok]
  decide +kernel
def t57052 : CertTree := (.branch false t93829 [(1,t93830),(3,t93831),(5,t93832),(7,t93833)])
theorem t57052_ok : checkTreeNode 12 85 10 [1,0,8,0,6,0,4,0,7,2,3] [] [] t57052 = true := by
  dsimp only [t57052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93829_ok,t93830_ok,t93831_ok,t93832_ok,t93833_ok]
  decide +kernel
def t57051 : CertTree := (.conflictDup 6 8 8 10)
theorem t57051_ok : checkTreeNode 12 85 10 [1,0,8,0,6,0,4,7,9,2,3] [] [] t57051 = true := by
  decide +kernel
def t57050 : CertTree := (.branch false t93825 [(1,t93826),(3,t93827),(8,t93828)])
theorem t57050_ok : checkTreeNode 12 85 10 [1,0,8,0,6,9,4,7,0,2,3] [] [] t57050 = true := by
  dsimp only [t57050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93825_ok,t93826_ok,t93827_ok,t93828_ok]
  decide +kernel
def t57049 : CertTree := (.dual 10000 [(1111,p 0x5cb4a05a4e448314398818c3162882),(556,p 0xa1082)] [])
theorem t57049_ok : checkTreeNode 12 85 10 [1,0,8,9,6,0,4,7,0,2,3] [] [] t57049 = true := by
  decide +kernel
def t57048 : CertTree := (.advance 0 2 t93824)
theorem t57048_ok : checkTreeNode 12 85 10 [1,9,8,0,6,0,4,7,0,2,3] [] [] t57048 = true := by
  dsimp only [t57048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93824_ok]
  decide +kernel
def t57047 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t57047_ok : checkTreeNode 12 85 10 [1,0,8,0,6,0,4,7,0,2,3] [9] [] t57047 = true := by
  decide +kernel
def t57046 : CertTree := (.branch false t93819 [(2,t93820),(3,t93821),(5,t93822),(8,t93823)])
theorem t57046_ok : checkTreeNode 12 85 10 [1,8,0,0,6,0,4,7,0,2,3] [] [] t57046 = true := by
  dsimp only [t57046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93819_ok,t93820_ok,t93821_ok,t93822_ok,t93823_ok]
  decide +kernel
def t57045 : CertTree := (.conflictDup 3 5 8 11)
theorem t57045_ok : checkTreeNode 12 85 10 [1,0,0,8,6,7,4,0,9,2,3] [] [] t57045 = true := by
  decide +kernel
def t57044 : CertTree := (.conflictDup 4 6 6 8)
theorem t57044_ok : checkTreeNode 12 85 10 [1,0,0,8,6,7,4,9,0,2,3] [] [] t57044 = true := by
  decide +kernel
def t57043 : CertTree := (.conflictDup 2 4 4 7)
theorem t57043_ok : checkTreeNode 12 85 10 [1,0,9,8,6,7,4,0,0,2,3] [] [] t57043 = true := by
  decide +kernel
def t57042 : CertTree := (.advance 0 2 t93818)
theorem t57042_ok : checkTreeNode 12 85 10 [1,9,0,8,6,7,4,0,0,2,3] [] [] t57042 = true := by
  dsimp only [t57042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93818_ok]
  decide +kernel
def t57041 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t57041_ok : checkTreeNode 12 85 10 [1,0,0,8,6,7,4,0,0,2,3] [9] [] t57041 = true := by
  decide +kernel
def t57040 : CertTree := (.conflictDup 5 7 8 10)
theorem t57040_ok : checkTreeNode 12 85 10 [1,0,8,0,6,7,4,0,9,2,3] [] [] t57040 = true := by
  decide +kernel
def t57039 : CertTree := (.conflictDup 4 6 6 8)
theorem t57039_ok : checkTreeNode 12 85 10 [1,0,8,0,6,7,4,9,0,2,3] [] [] t57039 = true := by
  decide +kernel
def t57038 : CertTree := (.conflictDup 2 4 4 7)
theorem t57038_ok : checkTreeNode 12 85 10 [1,0,8,9,6,7,4,0,0,2,3] [] [] t57038 = true := by
  decide +kernel
def t57037 : CertTree := (.conflictDup 1 3 4 7)
theorem t57037_ok : checkTreeNode 12 85 10 [1,9,8,0,6,7,4,0,0,2,3] [] [] t57037 = true := by
  decide +kernel
def t57036 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t57036_ok : checkTreeNode 12 85 10 [1,0,8,0,6,7,4,0,0,2,3] [9] [] t57036 = true := by
  decide +kernel
def t57035 : CertTree := (.branch false t93813 [(2,t93814),(3,t93815),(7,t93816),(8,t93817)])
theorem t57035_ok : checkTreeNode 12 85 10 [1,8,0,0,6,7,4,0,0,2,3] [] [] t57035 = true := by
  dsimp only [t57035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93813_ok,t93814_ok,t93815_ok,t93816_ok,t93817_ok]
  decide +kernel
def t57034 : CertTree := (.conflictDup 4 6 8 11)
theorem t57034_ok : checkTreeNode 12 85 10 [1,0,0,7,6,8,4,0,9,2,3] [] [] t57034 = true := by
  decide +kernel
def t57033 : CertTree := (.conflictDup 3 5 6 8)
theorem t57033_ok : checkTreeNode 12 85 10 [1,0,0,7,6,8,4,9,0,2,3] [] [] t57033 = true := by
  decide +kernel
def t57032 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t57032_ok : checkTreeNode 12 85 10 [1,0,9,7,6,8,4,0,0,2,3] [] [] t57032 = true := by
  decide +kernel
def t57031 : CertTree := (.advance 0 2 t93812)
theorem t57031_ok : checkTreeNode 12 85 10 [1,9,0,7,6,8,4,0,0,2,3] [] [] t57031 = true := by
  dsimp only [t57031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93812_ok]
  decide +kernel
def t57030 : CertTree := (.dual 48 [(2,p 0x5d72d071283084146962882),(1,p 0x2eb9283884185922082),(2,p 0x2eb9083884184922082),(3,p 0x1744841c38e1882),(1,p 0x21080a1082)] [])
theorem t57030_ok : checkTreeNode 12 85 10 [1,0,0,7,6,8,4,0,0,2,3] [9] [] t57030 = true := by
  decide +kernel
def t57029 : CertTree := (.dual 20 [(1,p 0x2e5a0e44731439881cc3162882),(1,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f18c50e1882)] [])
theorem t57029_ok : checkTreeNode 12 85 10 [1,0,8,7,6,0,4,0,9,2,3] [] [] t57029 = true := by
  decide +kernel
def t57028 : CertTree := (.conflictDup 3 5 6 8)
theorem t57028_ok : checkTreeNode 12 85 10 [1,0,8,7,6,0,4,9,0,2,3] [] [] t57028 = true := by
  decide +kernel
def t57027 : CertTree := (.conflictDup 3 5 5 7)
theorem t57027_ok : checkTreeNode 12 85 10 [1,0,8,7,6,9,4,0,0,2,3] [] [] t57027 = true := by
  decide +kernel
def t57026 : CertTree := (.advance 0 2 t93811)
theorem t57026_ok : checkTreeNode 12 85 10 [1,9,8,7,6,0,4,0,0,2,3] [] [] t57026 = true := by
  dsimp only [t57026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93811_ok]
  decide +kernel
def t57025 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t57025_ok : checkTreeNode 12 85 10 [1,0,8,7,6,0,4,0,0,2,3] [9] [] t57025 = true := by
  decide +kernel
def t57024 : CertTree := (.branch false t93806 [(2,t93807),(5,t93808),(7,t93809),(8,t93810)])
theorem t57024_ok : checkTreeNode 12 85 10 [1,8,0,7,6,0,4,0,0,2,3] [] [] t57024 = true := by
  dsimp only [t57024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93806_ok,t93807_ok,t93808_ok,t93809_ok,t93810_ok]
  decide +kernel
def t30569 : CertTree := (.branch false t57283 [(2,t57284),(3,t57285),(5,t57286),(6,t57287),(8,t57288)])
theorem t30569_ok : checkTreeNode 12 85 9 [1,7,0,0,6,0,0,4,0,2,3] [] [] t30569 = true := by
  dsimp only [t30569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57283_ok,t57284_ok,t57285_ok,t57286_ok,t57287_ok,t57288_ok]
  decide +kernel
def t30471 : CertTree := (.conflictDup 6 8 8 11)
theorem t30471_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,4,8,7,2,3] [] [] t30471 = true := by
  decide +kernel
def t30470 : CertTree := (.conflictDup 5 7 8 11)
theorem t30470_ok : checkTreeNode 12 85 9 [1,0,0,0,6,8,4,0,7,2,3] [] [] t30470 = true := by
  decide +kernel
def t30469 : CertTree := (.advance 8 10 t57053)
theorem t30469_ok : checkTreeNode 12 85 9 [1,0,0,8,6,0,4,0,7,2,3] [] [] t30469 = true := by
  dsimp only [t30469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57053_ok]
  decide +kernel
def t30468 : CertTree := (.advance 8 10 t57052)
theorem t30468_ok : checkTreeNode 12 85 9 [1,0,8,0,6,0,4,0,7,2,3] [] [] t30468 = true := by
  dsimp only [t30468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57052_ok]
  decide +kernel
def t30467 : CertTree := (.conflictDup 0 2 8 10)
theorem t30467_ok : checkTreeNode 12 85 9 [1,8,0,0,6,0,4,0,7,2,3] [] [] t30467 = true := by
  decide +kernel
def t30466 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t30466_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,4,0,7,2,3] [8] [] t30466 = true := by
  decide +kernel
def t30465 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t30465_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,4,7,8,2,3] [] [] t30465 = true := by
  decide +kernel
def t30464 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d25227962882),(1333,p 0x1238a1082),(1000,p 0x38a1082)] [])
theorem t30464_ok : checkTreeNode 12 85 9 [1,0,0,0,6,8,4,7,0,2,3] [] [] t30464 = true := by
  decide +kernel
def t30463 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30463_ok : checkTreeNode 12 85 9 [1,0,0,8,6,0,4,7,0,2,3] [] [] t30463 = true := by
  decide +kernel
def t30462 : CertTree := (.branch false t57047 [(1,t57048),(3,t57049),(5,t57050),(8,t57051)])
theorem t30462_ok : checkTreeNode 12 85 9 [1,0,8,0,6,0,4,7,0,2,3] [] [] t30462 = true := by
  dsimp only [t30462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57047_ok,t57048_ok,t57049_ok,t57050_ok,t57051_ok]
  decide +kernel
def t30461 : CertTree := (.advance 0 2 t57046)
theorem t30461_ok : checkTreeNode 12 85 9 [1,8,0,0,6,0,4,7,0,2,3] [] [] t30461 = true := by
  dsimp only [t30461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57046_ok]
  decide +kernel
def t30460 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t30460_ok : checkTreeNode 12 85 9 [1,0,0,0,6,0,4,7,0,2,3] [8] [] t30460 = true := by
  decide +kernel
def t30459 : CertTree := (.conflictDup 4 6 8 11)
theorem t30459_ok : checkTreeNode 12 85 9 [1,0,0,0,6,7,4,0,8,2,3] [] [] t30459 = true := by
  decide +kernel
def t30458 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082),(333,p 0xa1082)] [])
theorem t30458_ok : checkTreeNode 12 85 9 [1,0,0,0,6,7,4,8,0,2,3] [] [] t30458 = true := by
  decide +kernel
def t30457 : CertTree := (.branch false t57041 [(1,t57042),(2,t57043),(7,t57044),(8,t57045)])
theorem t30457_ok : checkTreeNode 12 85 9 [1,0,0,8,6,7,4,0,0,2,3] [] [] t30457 = true := by
  dsimp only [t30457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57041_ok,t57042_ok,t57043_ok,t57044_ok,t57045_ok]
  decide +kernel
def t30456 : CertTree := (.branch false t57036 [(1,t57037),(3,t57038),(7,t57039),(8,t57040)])
theorem t30456_ok : checkTreeNode 12 85 9 [1,0,8,0,6,7,4,0,0,2,3] [] [] t30456 = true := by
  dsimp only [t30456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57036_ok,t57037_ok,t57038_ok,t57039_ok,t57040_ok]
  decide +kernel
def t30455 : CertTree := (.advance 0 2 t57035)
theorem t30455_ok : checkTreeNode 12 85 9 [1,8,0,0,6,7,4,0,0,2,3] [] [] t30455 = true := by
  dsimp only [t30455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57035_ok]
  decide +kernel
def t30454 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t30454_ok : checkTreeNode 12 85 9 [1,0,0,0,6,7,4,0,0,2,3] [8] [] t30454 = true := by
  decide +kernel
def t30453 : CertTree := (.conflictDup 3 5 8 11)
theorem t30453_ok : checkTreeNode 12 85 9 [1,0,0,7,6,0,4,0,8,2,3] [] [] t30453 = true := by
  decide +kernel
def t30452 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30452_ok : checkTreeNode 12 85 9 [1,0,0,7,6,0,4,8,0,2,3] [] [] t30452 = true := by
  decide +kernel
def t30451 : CertTree := (.branch false t57030 [(1,t57031),(2,t57032),(7,t57033),(8,t57034)])
theorem t30451_ok : checkTreeNode 12 85 9 [1,0,0,7,6,8,4,0,0,2,3] [] [] t30451 = true := by
  dsimp only [t30451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57030_ok,t57031_ok,t57032_ok,t57033_ok,t57034_ok]
  decide +kernel
def t30450 : CertTree := (.branch false t57025 [(1,t57026),(5,t57027),(7,t57028),(8,t57029)])
theorem t30450_ok : checkTreeNode 12 85 9 [1,0,8,7,6,0,4,0,0,2,3] [] [] t30450 = true := by
  dsimp only [t30450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57025_ok,t57026_ok,t57027_ok,t57028_ok,t57029_ok]
  decide +kernel
def t30449 : CertTree := (.advance 0 2 t57024)
theorem t30449_ok : checkTreeNode 12 85 9 [1,8,0,7,6,0,4,0,0,2,3] [] [] t30449 = true := by
  dsimp only [t30449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57024_ok]
  decide +kernel
def t30448 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t30448_ok : checkTreeNode 12 85 9 [1,0,0,7,6,0,4,0,0,2,3] [8] [] t30448 = true := by
  decide +kernel
def t15394 : CertTree := (.advance 0 2 t30569)
theorem t15394_ok : checkTreeNode 12 85 8 [1,7,0,0,6,0,0,4,0,2,3] [] [] t15394 = true := by
  dsimp only [t15394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30569_ok]
  decide +kernel
def t15393 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t15393_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,0,4,0,2,3] [7] [] t15393 = true := by
  decide +kernel
def t15356 : CertTree := (.branch false t30466 [(1,t30467),(2,t30468),(3,t30469),(5,t30470),(7,t30471)])
theorem t15356_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,4,0,7,2,3] [] [] t15356 = true := by
  dsimp only [t15356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30466_ok,t30467_ok,t30468_ok,t30469_ok,t30470_ok,t30471_ok]
  decide +kernel
def t15355 : CertTree := (.branch false t30460 [(1,t30461),(2,t30462),(3,t30463),(5,t30464),(8,t30465)])
theorem t15355_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,4,7,0,2,3] [] [] t15355 = true := by
  dsimp only [t15355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30460_ok,t30461_ok,t30462_ok,t30463_ok,t30464_ok,t30465_ok]
  decide +kernel
def t15354 : CertTree := (.branch false t30454 [(1,t30455),(2,t30456),(3,t30457),(7,t30458),(8,t30459)])
theorem t15354_ok : checkTreeNode 12 85 8 [1,0,0,0,6,7,4,0,0,2,3] [] [] t15354 = true := by
  dsimp only [t15354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30454_ok,t30455_ok,t30456_ok,t30457_ok,t30458_ok,t30459_ok]
  decide +kernel
def t15353 : CertTree := (.branch false t30448 [(1,t30449),(2,t30450),(5,t30451),(7,t30452),(8,t30453)])
theorem t15353_ok : checkTreeNode 12 85 8 [1,0,0,7,6,0,4,0,0,2,3] [] [] t15353 = true := by
  dsimp only [t15353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30448_ok,t30449_ok,t30450_ok,t30451_ok,t30452_ok,t30453_ok]
  decide +kernel
end Pure12L85
