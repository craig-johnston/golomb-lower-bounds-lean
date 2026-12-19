import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228546 : CertTree := (.conflictDup 2 5 7 10)
theorem t228546_ok : checkTreeNode 11 72 17 [1,11,2,7,15,4,6,16,5,3] [] [] t228546 = true := by
  decide +kernel
def t228545 : CertTree := (.dual 7 [(1,p 0x54a41c420c)] [])
theorem t228545_ok : checkTreeNode 11 72 17 [1,11,2,7,15,4,6,0,5,3] [16] [] t228545 = true := by
  decide +kernel
def t225954 : CertTree := (.conflictDup 1 4 7 9)
theorem t225954_ok : checkTreeNode 11 72 16 [1,11,2,7,0,4,6,15,5,3] [] [] t225954 = true := by
  decide +kernel
def t225953 : CertTree := (.branch false t228545 [(7,t228546)])
theorem t225953_ok : checkTreeNode 11 72 16 [1,11,2,7,15,4,6,0,5,3] [] [] t225953 = true := by
  dsimp only [t225953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228545_ok,t228546_ok]
  decide +kernel
def t225952 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t225952_ok : checkTreeNode 11 72 16 [1,11,2,7,0,4,6,0,5,3] [15] [] t225952 = true := by
  decide +kernel
def t225951 : CertTree := (.conflictDup 0 4 6 8)
theorem t225951_ok : checkTreeNode 11 72 16 [1,11,2,6,0,4,5,15,7,3] [] [] t225951 = true := by
  decide +kernel
def t225950 : CertTree := (.conflictDup 1 4 4 6)
theorem t225950_ok : checkTreeNode 11 72 16 [1,11,2,6,15,4,5,0,7,3] [] [] t225950 = true := by
  decide +kernel
def t225949 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t225949_ok : checkTreeNode 11 72 16 [1,11,2,6,0,4,5,0,7,3] [15] [] t225949 = true := by
  decide +kernel
def t220550 : CertTree := (.branch false t225952 [(4,t225953),(7,t225954)])
theorem t220550_ok : checkTreeNode 11 72 15 [1,11,2,7,0,4,6,0,5,3] [] [] t220550 = true := by
  dsimp only [t220550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225952_ok,t225953_ok,t225954_ok]
  decide +kernel
def t220549 : CertTree := (.branch false t225949 [(4,t225950),(7,t225951)])
theorem t220549_ok : checkTreeNode 11 72 15 [1,11,2,6,0,4,5,0,7,3] [] [] t220549 = true := by
  dsimp only [t220549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225949_ok,t225950_ok,t225951_ok]
  decide +kernel
def t208196 : CertTree := (.advance 0 3 t220550)
theorem t208196_ok : checkTreeNode 11 72 14 [1,11,2,7,0,4,6,0,5,3] [] [] t208196 = true := by
  dsimp only [t208196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220550_ok]
  decide +kernel
def t208195 : CertTree := (.advance 0 3 t220549)
theorem t208195_ok : checkTreeNode 11 72 14 [1,11,2,6,0,4,5,0,7,3] [] [] t208195 = true := by
  dsimp only [t208195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220549_ok]
  decide +kernel
def t184882 : CertTree := (.conflictDup 3 5 7 10)
theorem t184882_ok : checkTreeNode 11 72 13 [1,0,2,7,12,4,6,11,5,3] [] [] t184882 = true := by
  decide +kernel
def t184881 : CertTree := (.conflictDup 0 4 6 9)
theorem t184881_ok : checkTreeNode 11 72 13 [1,12,2,7,0,4,6,11,5,3] [] [] t184881 = true := by
  decide +kernel
def t184880 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t184880_ok : checkTreeNode 11 72 13 [1,0,2,7,0,4,6,11,5,3] [12] [] t184880 = true := by
  decide +kernel
def t184879 : CertTree := (.conflictDup 2 5 7 10)
theorem t184879_ok : checkTreeNode 11 72 13 [1,0,2,7,11,4,6,12,5,3] [] [] t184879 = true := by
  decide +kernel
def t184878 : CertTree := (.conflictDup 1 4 4 7)
theorem t184878_ok : checkTreeNode 11 72 13 [1,12,2,7,11,4,6,0,5,3] [] [] t184878 = true := by
  decide +kernel
def t184877 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t184877_ok : checkTreeNode 11 72 13 [1,0,2,7,11,4,6,0,5,3] [12] [] t184877 = true := by
  decide +kernel
def t184876 : CertTree := (.advance 1 3 t208196)
theorem t184876_ok : checkTreeNode 11 72 13 [1,11,2,7,0,4,6,0,5,3] [] [] t184876 = true := by
  dsimp only [t184876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208196_ok]
  decide +kernel
def t184875 : CertTree := (.conflictDup 5 7 8 10)
theorem t184875_ok : checkTreeNode 11 72 13 [1,6,2,0,10,4,11,5,12,3] [] [] t184875 = true := by
  decide +kernel
def t184874 : CertTree := (.conflictDup 1 4 5 8)
theorem t184874_ok : checkTreeNode 11 72 13 [1,6,2,12,10,4,11,5,0,3] [] [] t184874 = true := by
  decide +kernel
def t184873 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184873_ok : checkTreeNode 11 72 13 [1,6,2,0,10,4,11,5,0,3] [12] [] t184873 = true := by
  decide +kernel
def t184872 : CertTree := (.conflictDup 0 4 7 10)
theorem t184872_ok : checkTreeNode 11 72 13 [1,6,2,11,10,4,0,5,12,3] [] [] t184872 = true := by
  decide +kernel
def t184871 : CertTree := (.conflictDup 3 5 5 8)
theorem t184871_ok : checkTreeNode 11 72 13 [1,6,2,11,10,4,12,5,0,3] [] [] t184871 = true := by
  decide +kernel
def t184870 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t184870_ok : checkTreeNode 11 72 13 [1,6,2,11,10,4,0,5,0,3] [12] [] t184870 = true := by
  decide +kernel
def t184869 : CertTree := (.conflictDup 4 7 7 10)
theorem t184869_ok : checkTreeNode 11 72 13 [1,0,2,6,12,4,5,11,7,3] [] [] t184869 = true := by
  decide +kernel
def t184868 : CertTree := (.conflictDup 0 4 7 10)
theorem t184868_ok : checkTreeNode 11 72 13 [1,12,2,6,0,4,5,11,7,3] [] [] t184868 = true := by
  decide +kernel
def t184867 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t184867_ok : checkTreeNode 11 72 13 [1,0,2,6,0,4,5,11,7,3] [12] [] t184867 = true := by
  decide +kernel
def t184866 : CertTree := (.advance 1 3 t208195)
theorem t184866_ok : checkTreeNode 11 72 13 [1,11,2,6,0,4,5,0,7,3] [] [] t184866 = true := by
  dsimp only [t184866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208195_ok]
  decide +kernel
def t184865 : CertTree := (.conflictDup 3 5 7 9)
theorem t184865_ok : checkTreeNode 11 72 13 [1,0,2,5,12,4,6,9,8,3] [] [] t184865 = true := by
  decide +kernel
def t184864 : CertTree := (.conflictDup 0 4 7 10)
theorem t184864_ok : checkTreeNode 11 72 13 [1,12,2,5,0,4,6,9,8,3] [] [] t184864 = true := by
  decide +kernel
def t184863 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t184863_ok : checkTreeNode 11 72 13 [1,0,2,5,0,4,6,9,8,3] [12] [] t184863 = true := by
  decide +kernel
def t152909 : CertTree := (.branch false t184880 [(1,t184881),(4,t184882)])
theorem t152909_ok : checkTreeNode 11 72 12 [1,0,2,7,0,4,6,11,5,3] [] [] t152909 = true := by
  dsimp only [t152909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184880_ok,t184881_ok,t184882_ok]
  decide +kernel
def t152908 : CertTree := (.branch false t184877 [(1,t184878),(7,t184879)])
theorem t152908_ok : checkTreeNode 11 72 12 [1,0,2,7,11,4,6,0,5,3] [] [] t152908 = true := by
  dsimp only [t152908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184877_ok,t184878_ok,t184879_ok]
  decide +kernel
def t152907 : CertTree := (.advance 0 2 t184876)
theorem t152907_ok : checkTreeNode 11 72 12 [1,11,2,7,0,4,6,0,5,3] [] [] t152907 = true := by
  dsimp only [t152907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184876_ok]
  decide +kernel
def t152906 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152906_ok : checkTreeNode 11 72 12 [1,0,2,7,0,4,6,0,5,3] [11] [] t152906 = true := by
  decide +kernel
def t152905 : CertTree := (.conflictDup 5 7 7 9)
theorem t152905_ok : checkTreeNode 11 72 12 [1,6,2,0,0,4,11,5,10,3] [] [] t152905 = true := by
  decide +kernel
def t152904 : CertTree := (.conflictDup 4 6 7 9)
theorem t152904_ok : checkTreeNode 11 72 12 [1,6,2,0,11,4,0,5,10,3] [] [] t152904 = true := by
  decide +kernel
def t152903 : CertTree := (.conflictDup 2 4 8 10)
theorem t152903_ok : checkTreeNode 11 72 12 [1,6,2,11,0,4,0,5,10,3] [] [] t152903 = true := by
  decide +kernel
def t152902 : CertTree := (.dual 3 [(1,p 0x88e730d24420c2104)] [])
theorem t152902_ok : checkTreeNode 11 72 12 [1,6,2,0,0,4,0,5,10,3] [11] [] t152902 = true := by
  decide +kernel
def t152901 : CertTree := (.conflictDup 5 7 8 10)
theorem t152901_ok : checkTreeNode 11 72 12 [1,6,2,0,0,4,10,5,11,3] [] [] t152901 = true := by
  decide +kernel
def t152900 : CertTree := (.conflictDup 4 6 6 8)
theorem t152900_ok : checkTreeNode 11 72 12 [1,6,2,0,11,4,10,5,0,3] [] [] t152900 = true := by
  decide +kernel
def t152899 : CertTree := (.conflictDup 1 4 5 8)
theorem t152899_ok : checkTreeNode 11 72 12 [1,6,2,11,0,4,10,5,0,3] [] [] t152899 = true := by
  decide +kernel
def t152898 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t152898_ok : checkTreeNode 11 72 12 [1,6,2,0,0,4,10,5,0,3] [11] [] t152898 = true := by
  decide +kernel
def t152897 : CertTree := (.conflictDup 4 6 8 10)
theorem t152897_ok : checkTreeNode 11 72 12 [1,6,2,0,10,4,0,5,11,3] [] [] t152897 = true := by
  decide +kernel
def t152896 : CertTree := (.branch false t184873 [(3,t184874),(8,t184875)])
theorem t152896_ok : checkTreeNode 11 72 12 [1,6,2,0,10,4,11,5,0,3] [] [] t152896 = true := by
  dsimp only [t152896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184873_ok,t184874_ok,t184875_ok]
  decide +kernel
def t152895 : CertTree := (.branch false t184870 [(6,t184871),(8,t184872)])
theorem t152895_ok : checkTreeNode 11 72 12 [1,6,2,11,10,4,0,5,0,3] [] [] t152895 = true := by
  dsimp only [t152895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184870_ok,t184871_ok,t184872_ok]
  decide +kernel
def t152894 : CertTree := (.dual 8 [(1,p 0x54a4a0a90730739468a41842082102),(1,p 0x14948739c2108)] [])
theorem t152894_ok : checkTreeNode 11 72 12 [1,6,2,0,10,4,0,5,0,3] [11] [] t152894 = true := by
  decide +kernel
def t152893 : CertTree := (.branch false t184867 [(1,t184868),(4,t184869)])
theorem t152893_ok : checkTreeNode 11 72 12 [1,0,2,6,0,4,5,11,7,3] [] [] t152893 = true := by
  dsimp only [t152893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184867_ok,t184868_ok,t184869_ok]
  decide +kernel
def t152892 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t152892_ok : checkTreeNode 11 72 12 [1,0,2,6,11,4,5,0,7,3] [] [] t152892 = true := by
  decide +kernel
def t152891 : CertTree := (.advance 0 2 t184866)
theorem t152891_ok : checkTreeNode 11 72 12 [1,11,2,6,0,4,5,0,7,3] [] [] t152891 = true := by
  dsimp only [t152891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184866_ok]
  decide +kernel
def t152890 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152890_ok : checkTreeNode 11 72 12 [1,0,2,6,0,4,5,0,7,3] [11] [] t152890 = true := by
  decide +kernel
def t152889 : CertTree := (.conflictDup 3 5 7 9)
theorem t152889_ok : checkTreeNode 11 72 12 [1,0,2,5,11,4,8,10,6,3] [] [] t152889 = true := by
  decide +kernel
def t152888 : CertTree := (.conflictDup 0 4 7 10)
theorem t152888_ok : checkTreeNode 11 72 12 [1,11,2,5,0,4,8,10,6,3] [] [] t152888 = true := by
  decide +kernel
def t152887 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152887_ok : checkTreeNode 11 72 12 [1,0,2,5,0,4,8,10,6,3] [11] [] t152887 = true := by
  decide +kernel
def t152886 : CertTree := (.branch false t184863 [(1,t184864),(4,t184865)])
theorem t152886_ok : checkTreeNode 11 72 12 [1,0,2,5,0,4,6,9,8,3] [] [] t152886 = true := by
  dsimp only [t152886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184863_ok,t184864_ok,t184865_ok]
  decide +kernel
def t114847 : CertTree := (.conflictDup 5 7 7 10)
theorem t114847_ok : checkTreeNode 11 72 11 [1,0,2,7,0,4,10,6,5,3] [] [] t114847 = true := by
  decide +kernel
def t114846 : CertTree := (.conflictDup 4 6 7 10)
theorem t114846_ok : checkTreeNode 11 72 11 [1,0,2,7,10,4,0,6,5,3] [] [] t114846 = true := by
  decide +kernel
def t114845 : CertTree := (.conflictDup 0 2 7 9)
theorem t114845_ok : checkTreeNode 11 72 11 [1,10,2,7,0,4,0,6,5,3] [] [] t114845 = true := by
  decide +kernel
def t114844 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t114844_ok : checkTreeNode 11 72 11 [1,0,2,7,0,4,0,6,5,3] [10] [] t114844 = true := by
  decide +kernel
def t114843 : CertTree := (.branch false t152906 [(1,t152907),(4,t152908),(7,t152909)])
theorem t114843_ok : checkTreeNode 11 72 11 [1,0,2,7,0,4,6,0,5,3] [] [] t114843 = true := by
  dsimp only [t114843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152906_ok,t152907_ok,t152908_ok,t152909_ok]
  decide +kernel
def t114842 : CertTree := (.branch false t152902 [(3,t152903),(4,t152904),(6,t152905)])
theorem t114842_ok : checkTreeNode 11 72 11 [1,6,2,0,0,4,0,5,10,3] [] [] t114842 = true := by
  dsimp only [t114842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152902_ok,t152903_ok,t152904_ok,t152905_ok]
  decide +kernel
def t114841 : CertTree := (.branch false t152898 [(3,t152899),(4,t152900),(8,t152901)])
theorem t114841_ok : checkTreeNode 11 72 11 [1,6,2,0,0,4,10,5,0,3] [] [] t114841 = true := by
  dsimp only [t114841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152898_ok,t152899_ok,t152900_ok,t152901_ok]
  decide +kernel
def t114840 : CertTree := (.branch false t152894 [(3,t152895),(6,t152896),(8,t152897)])
theorem t114840_ok : checkTreeNode 11 72 11 [1,6,2,0,10,4,0,5,0,3] [] [] t114840 = true := by
  dsimp only [t114840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152894_ok,t152895_ok,t152896_ok,t152897_ok]
  decide +kernel
def t114839 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t114839_ok : checkTreeNode 11 72 11 [1,6,2,10,0,4,0,5,0,3] [] [] t114839 = true := by
  decide +kernel
def t114838 : CertTree := (.dual 16 [(1,p 0xa94941324e61e68c41862082102),(1,p 0x54a4a0890730f24420c2104),(1,p 0x54a4a078e730d24420c2104),(1,p 0x52523c7398314a)] [])
theorem t114838_ok : checkTreeNode 11 72 11 [1,6,2,0,0,4,0,5,0,3] [10] [] t114838 = true := by
  decide +kernel
def t114837 : CertTree := (.branch false t152890 [(1,t152891),(4,t152892),(7,t152893)])
theorem t114837_ok : checkTreeNode 11 72 11 [1,0,2,6,0,4,5,0,7,3] [] [] t114837 = true := by
  dsimp only [t114837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152890_ok,t152891_ok,t152892_ok,t152893_ok]
  decide +kernel
def t114836 : CertTree := (.dual 10003 [(1429,p 0x1e314818a3122082),(357,p 0xe1882)] [])
theorem t114836_ok : checkTreeNode 11 72 11 [1,0,2,6,0,4,5,7,10,3] [] [] t114836 = true := by
  decide +kernel
def t114835 : CertTree := (.conflictDup 3 5 5 8)
theorem t114835_ok : checkTreeNode 11 72 11 [1,0,2,6,10,4,5,7,0,3] [] [] t114835 = true := by
  decide +kernel
def t114834 : CertTree := (.conflictDup 1 3 6 8)
theorem t114834_ok : checkTreeNode 11 72 11 [1,10,2,6,0,4,5,7,0,3] [] [] t114834 = true := by
  decide +kernel
def t114833 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t114833_ok : checkTreeNode 11 72 11 [1,0,2,6,0,4,5,7,0,3] [10] [] t114833 = true := by
  decide +kernel
def t114832 : CertTree := (.conflictDup 5 7 7 9)
theorem t114832_ok : checkTreeNode 11 72 11 [1,0,2,5,0,4,10,8,6,3] [] [] t114832 = true := by
  decide +kernel
def t114831 : CertTree := (.conflictDup 2 5 7 10)
theorem t114831_ok : checkTreeNode 11 72 11 [1,0,2,5,10,4,0,8,6,3] [] [] t114831 = true := by
  decide +kernel
def t114830 : CertTree := (.conflictDup 1 4 7 10)
theorem t114830_ok : checkTreeNode 11 72 11 [1,10,2,5,0,4,0,8,6,3] [] [] t114830 = true := by
  decide +kernel
def t114829 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t114829_ok : checkTreeNode 11 72 11 [1,0,2,5,0,4,0,8,6,3] [10] [] t114829 = true := by
  decide +kernel
def t114828 : CertTree := (.branch false t152887 [(1,t152888),(4,t152889)])
theorem t114828_ok : checkTreeNode 11 72 11 [1,0,2,5,0,4,8,10,6,3] [] [] t114828 = true := by
  dsimp only [t114828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152887_ok,t152888_ok,t152889_ok]
  decide +kernel
def t114827 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t114827_ok : checkTreeNode 11 72 11 [1,0,2,5,10,4,8,0,6,3] [] [] t114827 = true := by
  decide +kernel
def t114826 : CertTree := (.conflictDup 1 3 5 7)
theorem t114826_ok : checkTreeNode 11 72 11 [1,10,2,5,0,4,8,0,6,3] [] [] t114826 = true := by
  decide +kernel
def t114825 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114825_ok : checkTreeNode 11 72 11 [1,0,2,5,0,4,8,0,6,3] [10] [] t114825 = true := by
  decide +kernel
def t114824 : CertTree := (.advance 8 10 t152886)
theorem t114824_ok : checkTreeNode 11 72 11 [1,0,2,5,0,4,6,9,8,3] [] [] t114824 = true := by
  dsimp only [t114824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152886_ok]
  decide +kernel
def t76126 : CertTree := (.branch false t114844 [(1,t114845),(4,t114846),(6,t114847)])
theorem t76126_ok : checkTreeNode 11 72 10 [1,0,2,7,0,4,0,6,5,3] [] [] t76126 = true := by
  dsimp only [t76126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114844_ok,t114845_ok,t114846_ok,t114847_ok]
  decide +kernel
def t76125 : CertTree := (.conflictDup 4 7 7 10)
theorem t76125_ok : checkTreeNode 11 72 10 [1,0,2,0,7,4,6,9,5,3] [] [] t76125 = true := by
  decide +kernel
def t76124 : CertTree := (.conflictDup 2 4 4 6)
theorem t76124_ok : checkTreeNode 11 72 10 [1,0,2,9,7,4,6,0,5,3] [] [] t76124 = true := by
  decide +kernel
def t76123 : CertTree := (.conflictDup 0 2 5 7)
theorem t76123_ok : checkTreeNode 11 72 10 [1,9,2,0,7,4,6,0,5,3] [] [] t76123 = true := by
  decide +kernel
def t76122 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t76122_ok : checkTreeNode 11 72 10 [1,0,2,0,7,4,6,0,5,3] [9] [] t76122 = true := by
  decide +kernel
def t76121 : CertTree := (.advance 5 7 t114843)
theorem t76121_ok : checkTreeNode 11 72 10 [1,0,2,7,0,4,6,0,5,3] [] [] t76121 = true := by
  dsimp only [t76121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114843_ok]
  decide +kernel
def t76120 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t76120_ok : checkTreeNode 11 72 10 [1,0,2,0,6,4,9,7,5,3] [] [] t76120 = true := by
  decide +kernel
def t76119 : CertTree := (.conflictDup 3 5 7 10)
theorem t76119_ok : checkTreeNode 11 72 10 [1,0,2,9,6,4,0,7,5,3] [] [] t76119 = true := by
  decide +kernel
def t76118 : CertTree := (.conflictDup 0 3 7 9)
theorem t76118_ok : checkTreeNode 11 72 10 [1,9,2,0,6,4,0,7,5,3] [] [] t76118 = true := by
  decide +kernel
def t76117 : CertTree := (.dual 9998 [(833,p 0x1524e610728d1883122082),(834,p 0x78e730b10830e1882),(416,p 0x1e39cc14840e1882)] [])
theorem t76117_ok : checkTreeNode 11 72 10 [1,0,2,0,6,4,0,7,5,3] [9] [] t76117 = true := by
  decide +kernel
def t76116 : CertTree := (.conflictDup 4 7 7 10)
theorem t76116_ok : checkTreeNode 11 72 10 [1,0,2,0,6,4,7,9,5,3] [] [] t76116 = true := by
  decide +kernel
def t76115 : CertTree := (.conflictDup 2 4 5 7)
theorem t76115_ok : checkTreeNode 11 72 10 [1,0,2,9,6,4,7,0,5,3] [] [] t76115 = true := by
  decide +kernel
def t76114 : CertTree := (.conflictDup 1 3 5 7)
theorem t76114_ok : checkTreeNode 11 72 10 [1,9,2,0,6,4,7,0,5,3] [] [] t76114 = true := by
  decide +kernel
def t76113 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t76113_ok : checkTreeNode 11 72 10 [1,0,2,0,6,4,7,0,5,3] [9] [] t76113 = true := by
  decide +kernel
def t76112 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t76112_ok : checkTreeNode 11 72 10 [1,0,2,6,0,4,9,5,7,3] [] [] t76112 = true := by
  decide +kernel
def t76111 : CertTree := (.conflictDup 3 5 7 10)
theorem t76111_ok : checkTreeNode 11 72 10 [1,0,2,6,9,4,0,5,7,3] [] [] t76111 = true := by
  decide +kernel
def t76110 : CertTree := (.conflictDup 0 2 8 10)
theorem t76110_ok : checkTreeNode 11 72 10 [1,9,2,6,0,4,0,5,7,3] [] [] t76110 = true := by
  decide +kernel
def t76109 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t76109_ok : checkTreeNode 11 72 10 [1,0,2,6,0,4,0,5,7,3] [9] [] t76109 = true := by
  decide +kernel
def t76108 : CertTree := (.conflictDup 6 8 8 10)
theorem t76108_ok : checkTreeNode 11 72 10 [1,0,2,6,0,4,7,5,9,3] [] [] t76108 = true := by
  decide +kernel
def t76107 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t76107_ok : checkTreeNode 11 72 10 [1,0,2,6,9,4,7,5,0,3] [] [] t76107 = true := by
  decide +kernel
def t76106 : CertTree := (.conflictDup 0 3 6 8)
theorem t76106_ok : checkTreeNode 11 72 10 [1,9,2,6,0,4,7,5,0,3] [] [] t76106 = true := by
  decide +kernel
def t76105 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t76105_ok : checkTreeNode 11 72 10 [1,0,2,6,0,4,7,5,0,3] [9] [] t76105 = true := by
  decide +kernel
def t76104 : CertTree := (.branch false t114838 [(3,t114839),(4,t114840),(6,t114841),(8,t114842)])
theorem t76104_ok : checkTreeNode 11 72 10 [1,6,2,0,0,4,0,5,0,3] [] [] t76104 = true := by
  dsimp only [t76104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114838_ok,t114839_ok,t114840_ok,t114841_ok,t114842_ok]
  decide +kernel
def t76103 : CertTree := (.advance 8 10 t114837)
theorem t76103_ok : checkTreeNode 11 72 10 [1,0,2,6,0,4,5,0,7,3] [] [] t76103 = true := by
  dsimp only [t76103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114837_ok]
  decide +kernel
def t76102 : CertTree := (.branch false t114833 [(1,t114834),(4,t114835),(8,t114836)])
theorem t76102_ok : checkTreeNode 11 72 10 [1,0,2,6,0,4,5,7,0,3] [] [] t76102 = true := by
  dsimp only [t76102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114833_ok,t114834_ok,t114835_ok,t114836_ok]
  decide +kernel
def t76101 : CertTree := (.branch false t114829 [(1,t114830),(4,t114831),(6,t114832)])
theorem t76101_ok : checkTreeNode 11 72 10 [1,0,2,5,0,4,0,8,6,3] [] [] t76101 = true := by
  dsimp only [t76101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114829_ok,t114830_ok,t114831_ok,t114832_ok]
  decide +kernel
def t76100 : CertTree := (.branch false t114825 [(1,t114826),(4,t114827),(7,t114828)])
theorem t76100_ok : checkTreeNode 11 72 10 [1,0,2,5,0,4,8,0,6,3] [] [] t76100 = true := by
  dsimp only [t76100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114825_ok,t114826_ok,t114827_ok,t114828_ok]
  decide +kernel
def t76099 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t76099_ok : checkTreeNode 11 72 10 [1,0,2,5,0,4,9,6,8,3] [] [] t76099 = true := by
  decide +kernel
def t76098 : CertTree := (.conflictDup 3 5 7 9)
theorem t76098_ok : checkTreeNode 11 72 10 [1,0,2,5,9,4,0,6,8,3] [] [] t76098 = true := by
  decide +kernel
def t76097 : CertTree := (.conflictDup 1 3 8 10)
theorem t76097_ok : checkTreeNode 11 72 10 [1,9,2,5,0,4,0,6,8,3] [] [] t76097 = true := by
  decide +kernel
def t76096 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t76096_ok : checkTreeNode 11 72 10 [1,0,2,5,0,4,0,6,8,3] [9] [] t76096 = true := by
  decide +kernel
def t76095 : CertTree := (.conflictDup 5 7 8 10)
theorem t76095_ok : checkTreeNode 11 72 10 [1,0,2,5,0,4,8,6,9,3] [] [] t76095 = true := by
  decide +kernel
def t76094 : CertTree := (.conflictDup 3 5 6 8)
theorem t76094_ok : checkTreeNode 11 72 10 [1,0,2,5,9,4,8,6,0,3] [] [] t76094 = true := by
  decide +kernel
def t76093 : CertTree := (.conflictDup 0 3 5 7)
theorem t76093_ok : checkTreeNode 11 72 10 [1,9,2,5,0,4,8,6,0,3] [] [] t76093 = true := by
  decide +kernel
def t76092 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t76092_ok : checkTreeNode 11 72 10 [1,0,2,5,0,4,8,6,0,3] [9] [] t76092 = true := by
  decide +kernel
def t76091 : CertTree := (.advance 5 7 t114824)
theorem t76091_ok : checkTreeNode 11 72 10 [1,0,2,5,0,4,6,9,8,3] [] [] t76091 = true := by
  dsimp only [t76091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114824_ok]
  decide +kernel
def t76090 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t76090_ok : checkTreeNode 11 72 10 [1,0,2,5,9,4,6,0,8,3] [] [] t76090 = true := by
  decide +kernel
def t76089 : CertTree := (.conflictDup 1 3 8 10)
theorem t76089_ok : checkTreeNode 11 72 10 [1,9,2,5,0,4,6,0,8,3] [] [] t76089 = true := by
  decide +kernel
def t76088 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t76088_ok : checkTreeNode 11 72 10 [1,0,2,5,0,4,6,0,8,3] [9] [] t76088 = true := by
  decide +kernel
def t76087 : CertTree := (.dual 10002 [(1111,p 0x1e314818a3122082),(556,p 0x1a294814a3122082)] [])
theorem t76087_ok : checkTreeNode 11 72 10 [1,0,2,5,0,4,6,8,9,3] [] [] t76087 = true := by
  decide +kernel
def t76086 : CertTree := (.conflictDup 3 5 6 8)
theorem t76086_ok : checkTreeNode 11 72 10 [1,0,2,5,9,4,6,8,0,3] [] [] t76086 = true := by
  decide +kernel
def t76085 : CertTree := (.conflictDup 0 2 5 7)
theorem t76085_ok : checkTreeNode 11 72 10 [1,9,2,5,0,4,6,8,0,3] [] [] t76085 = true := by
  decide +kernel
def t76084 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t76084_ok : checkTreeNode 11 72 10 [1,0,2,5,0,4,6,8,0,3] [9] [] t76084 = true := by
  decide +kernel
def t43182 : CertTree := (.advance 2 4 t76126)
theorem t43182_ok : checkTreeNode 11 72 9 [1,0,2,7,0,4,0,6,5,3] [] [] t43182 = true := by
  dsimp only [t43182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76126_ok]
  decide +kernel
def t43181 : CertTree := (.branch false t76122 [(1,t76123),(3,t76124),(7,t76125)])
theorem t43181_ok : checkTreeNode 11 72 9 [1,0,2,0,7,4,6,0,5,3] [] [] t43181 = true := by
  dsimp only [t43181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76122_ok,t76123_ok,t76124_ok,t76125_ok]
  decide +kernel
def t43180 : CertTree := (.advance 2 4 t76121)
theorem t43180_ok : checkTreeNode 11 72 9 [1,0,2,7,0,4,6,0,5,3] [] [] t43180 = true := by
  dsimp only [t43180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76121_ok]
  decide +kernel
def t43179 : CertTree := (.branch false t76117 [(1,t76118),(3,t76119),(6,t76120)])
theorem t43179_ok : checkTreeNode 11 72 9 [1,0,2,0,6,4,0,7,5,3] [] [] t43179 = true := by
  dsimp only [t43179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76117_ok,t76118_ok,t76119_ok,t76120_ok]
  decide +kernel
def t43178 : CertTree := (.branch false t76113 [(1,t76114),(3,t76115),(7,t76116)])
theorem t43178_ok : checkTreeNode 11 72 9 [1,0,2,0,6,4,7,0,5,3] [] [] t43178 = true := by
  dsimp only [t43178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76113_ok,t76114_ok,t76115_ok,t76116_ok]
  decide +kernel
def t43177 : CertTree := (.conflictDup 6 8 8 10)
theorem t43177_ok : checkTreeNode 11 72 9 [1,0,2,7,0,4,6,5,8,3] [] [] t43177 = true := by
  decide +kernel
def t43176 : CertTree := (.conflictDup 3 5 5 8)
theorem t43176_ok : checkTreeNode 11 72 9 [1,0,2,7,8,4,6,5,0,3] [] [] t43176 = true := by
  decide +kernel
def t43175 : CertTree := (.conflictDup 0 3 6 8)
theorem t43175_ok : checkTreeNode 11 72 9 [1,8,2,7,0,4,6,5,0,3] [] [] t43175 = true := by
  decide +kernel
def t43174 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t43174_ok : checkTreeNode 11 72 9 [1,0,2,7,0,4,6,5,0,3] [8] [] t43174 = true := by
  decide +kernel
def t43173 : CertTree := (.conflictDup 5 7 8 10)
theorem t43173_ok : checkTreeNode 11 72 9 [1,0,2,0,6,4,7,5,8,3] [] [] t43173 = true := by
  decide +kernel
def t43172 : CertTree := (.conflictDup 2 5 5 8)
theorem t43172_ok : checkTreeNode 11 72 9 [1,0,2,8,6,4,7,5,0,3] [] [] t43172 = true := by
  decide +kernel
def t43171 : CertTree := (.conflictDup 0 3 5 7)
theorem t43171_ok : checkTreeNode 11 72 9 [1,8,2,0,6,4,7,5,0,3] [] [] t43171 = true := by
  decide +kernel
def t43170 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43170_ok : checkTreeNode 11 72 9 [1,0,2,0,6,4,7,5,0,3] [8] [] t43170 = true := by
  decide +kernel
def t43169 : CertTree := (.branch false t76109 [(1,t76110),(4,t76111),(6,t76112)])
theorem t43169_ok : checkTreeNode 11 72 9 [1,0,2,6,0,4,0,5,7,3] [] [] t43169 = true := by
  dsimp only [t43169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76109_ok,t76110_ok,t76111_ok,t76112_ok]
  decide +kernel
def t43168 : CertTree := (.branch false t76105 [(1,t76106),(4,t76107),(8,t76108)])
theorem t43168_ok : checkTreeNode 11 72 9 [1,0,2,6,0,4,7,5,0,3] [] [] t43168 = true := by
  dsimp only [t43168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76105_ok,t76106_ok,t76107_ok,t76108_ok]
  decide +kernel
def t43167 : CertTree := (.advance 0 3 t76104)
theorem t43167_ok : checkTreeNode 11 72 9 [1,6,2,0,0,4,0,5,0,3] [] [] t43167 = true := by
  dsimp only [t43167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76104_ok]
  decide +kernel
def t43166 : CertTree := (.conflictDup 4 7 7 9)
theorem t43166_ok : checkTreeNode 11 72 9 [1,0,2,0,6,4,5,7,8,3] [] [] t43166 = true := by
  decide +kernel
def t43165 : CertTree := (.conflictDup 2 5 5 8)
theorem t43165_ok : checkTreeNode 11 72 9 [1,0,2,8,6,4,5,7,0,3] [] [] t43165 = true := by
  decide +kernel
def t43164 : CertTree := (.conflictDup 0 2 5 7)
theorem t43164_ok : checkTreeNode 11 72 9 [1,8,2,0,6,4,5,7,0,3] [] [] t43164 = true := by
  decide +kernel
def t43163 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43163_ok : checkTreeNode 11 72 9 [1,0,2,0,6,4,5,7,0,3] [8] [] t43163 = true := by
  decide +kernel
def t43162 : CertTree := (.advance 5 7 t76103)
theorem t43162_ok : checkTreeNode 11 72 9 [1,0,2,6,0,4,5,0,7,3] [] [] t43162 = true := by
  dsimp only [t43162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76103_ok]
  decide +kernel
def t43161 : CertTree := (.advance 5 7 t76102)
theorem t43161_ok : checkTreeNode 11 72 9 [1,0,2,6,0,4,5,7,0,3] [] [] t43161 = true := by
  dsimp only [t43161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76102_ok]
  decide +kernel
def t43160 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t43160_ok : checkTreeNode 11 72 9 [1,0,2,0,5,4,8,6,7,3] [] [] t43160 = true := by
  decide +kernel
def t43159 : CertTree := (.conflictDup 2 4 8 10)
theorem t43159_ok : checkTreeNode 11 72 9 [1,0,2,8,5,4,0,6,7,3] [] [] t43159 = true := by
  decide +kernel
def t43158 : CertTree := (.conflictDup 1 3 8 10)
theorem t43158_ok : checkTreeNode 11 72 9 [1,8,2,0,5,4,0,6,7,3] [] [] t43158 = true := by
  decide +kernel
def t43157 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t43157_ok : checkTreeNode 11 72 9 [1,0,2,0,5,4,0,6,7,3] [8] [] t43157 = true := by
  decide +kernel
def t43156 : CertTree := (.conflictDup 5 7 8 10)
theorem t43156_ok : checkTreeNode 11 72 9 [1,0,2,0,5,4,7,6,8,3] [] [] t43156 = true := by
  decide +kernel
def t43155 : CertTree := (.conflictDup 3 5 6 8)
theorem t43155_ok : checkTreeNode 11 72 9 [1,0,2,8,5,4,7,6,0,3] [] [] t43155 = true := by
  decide +kernel
def t43154 : CertTree := (.conflictDup 0 3 5 7)
theorem t43154_ok : checkTreeNode 11 72 9 [1,8,2,0,5,4,7,6,0,3] [] [] t43154 = true := by
  decide +kernel
def t43153 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43153_ok : checkTreeNode 11 72 9 [1,0,2,0,5,4,7,6,0,3] [8] [] t43153 = true := by
  decide +kernel
def t43152 : CertTree := (.conflictDup 4 7 7 9)
theorem t43152_ok : checkTreeNode 11 72 9 [1,0,2,0,5,4,6,7,8,3] [] [] t43152 = true := by
  decide +kernel
def t43151 : CertTree := (.conflictDup 3 5 6 8)
theorem t43151_ok : checkTreeNode 11 72 9 [1,0,2,8,5,4,6,7,0,3] [] [] t43151 = true := by
  decide +kernel
def t43150 : CertTree := (.conflictDup 1 3 5 7)
theorem t43150_ok : checkTreeNode 11 72 9 [1,8,2,0,5,4,6,7,0,3] [] [] t43150 = true := by
  decide +kernel
def t43149 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43149_ok : checkTreeNode 11 72 9 [1,0,2,0,5,4,6,7,0,3] [8] [] t43149 = true := by
  decide +kernel
def t43148 : CertTree := (.advance 8 10 t76101)
theorem t43148_ok : checkTreeNode 11 72 9 [1,0,2,5,0,4,0,8,6,3] [] [] t43148 = true := by
  dsimp only [t43148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76101_ok]
  decide +kernel
def t43147 : CertTree := (.advance 8 10 t76100)
theorem t43147_ok : checkTreeNode 11 72 9 [1,0,2,5,0,4,8,0,6,3] [] [] t43147 = true := by
  dsimp only [t43147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76100_ok]
  decide +kernel
def t43146 : CertTree := (.dual 10005 [(455,p 0x2aa94730839439c81ce31a3082),(909,p 0xaa241cc1ce5122082),(909,p 0x4210)] [])
theorem t43146_ok : checkTreeNode 11 72 9 [1,0,2,5,8,4,0,0,6,3] [] [] t43146 = true := by
  decide +kernel
def t43145 : CertTree := (.conflictDup 0 2 8 10)
theorem t43145_ok : checkTreeNode 11 72 9 [1,8,2,5,0,4,0,0,6,3] [] [] t43145 = true := by
  decide +kernel
def t43144 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t43144_ok : checkTreeNode 11 72 9 [1,0,2,5,0,4,0,0,6,3] [8] [] t43144 = true := by
  decide +kernel
def t43143 : CertTree := (.branch false t76096 [(1,t76097),(4,t76098),(6,t76099)])
theorem t43143_ok : checkTreeNode 11 72 9 [1,0,2,5,0,4,0,6,8,3] [] [] t43143 = true := by
  dsimp only [t43143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76096_ok,t76097_ok,t76098_ok,t76099_ok]
  decide +kernel
def t43142 : CertTree := (.branch false t76092 [(1,t76093),(4,t76094),(8,t76095)])
theorem t43142_ok : checkTreeNode 11 72 9 [1,0,2,5,0,4,8,6,0,3] [] [] t43142 = true := by
  dsimp only [t43142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76092_ok,t76093_ok,t76094_ok,t76095_ok]
  decide +kernel
def t43141 : CertTree := (.dual 10002 [(294,p 0x54a4a0a94730839441c820e31a3082),(1177,p 0x1529282241cc1ce5122082)] [])
theorem t43141_ok : checkTreeNode 11 72 9 [1,0,2,5,8,4,0,6,0,3] [] [] t43141 = true := by
  decide +kernel
def t43140 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t43140_ok : checkTreeNode 11 72 9 [1,8,2,5,0,4,0,6,0,3] [] [] t43140 = true := by
  decide +kernel
def t43139 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t43139_ok : checkTreeNode 11 72 9 [1,0,2,5,0,4,0,6,0,3] [8] [] t43139 = true := by
  decide +kernel
def t43138 : CertTree := (.branch false t76088 [(1,t76089),(4,t76090),(7,t76091)])
theorem t43138_ok : checkTreeNode 11 72 9 [1,0,2,5,0,4,6,0,8,3] [] [] t43138 = true := by
  dsimp only [t43138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76088_ok,t76089_ok,t76090_ok,t76091_ok]
  decide +kernel
def t43137 : CertTree := (.branch false t76084 [(1,t76085),(4,t76086),(8,t76087)])
theorem t43137_ok : checkTreeNode 11 72 9 [1,0,2,5,0,4,6,8,0,3] [] [] t43137 = true := by
  dsimp only [t43137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76084_ok,t76085_ok,t76086_ok,t76087_ok]
  decide +kernel
def t43136 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t43136_ok : checkTreeNode 11 72 9 [1,0,2,5,8,4,6,0,0,3] [] [] t43136 = true := by
  decide +kernel
def t43135 : CertTree := (.conflictDup 1 3 5 7)
theorem t43135_ok : checkTreeNode 11 72 9 [1,8,2,5,0,4,6,0,0,3] [] [] t43135 = true := by
  decide +kernel
def t43134 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t43134_ok : checkTreeNode 11 72 9 [1,0,2,5,0,4,6,0,0,3] [8] [] t43134 = true := by
  decide +kernel
def t21002 : CertTree := (.conflictDup 5 7 7 9)
theorem t21002_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,7,6,5,3] [] [] t21002 = true := by
  decide +kernel
def t21001 : CertTree := (.conflictDup 4 6 7 9)
theorem t21001_ok : checkTreeNode 11 72 8 [1,0,2,0,7,4,0,6,5,3] [] [] t21001 = true := by
  decide +kernel
def t21000 : CertTree := (.advance 8 10 t43182)
theorem t21000_ok : checkTreeNode 11 72 8 [1,0,2,7,0,4,0,6,5,3] [] [] t21000 = true := by
  dsimp only [t21000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43182_ok]
  decide +kernel
def t20999 : CertTree := (.conflictDup 0 2 8 10)
theorem t20999_ok : checkTreeNode 11 72 8 [1,7,2,0,0,4,0,6,5,3] [] [] t20999 = true := by
  decide +kernel
def t20998 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20998_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,0,6,5,3] [7] [] t20998 = true := by
  decide +kernel
def t20997 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t20997_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,6,7,5,3] [] [] t20997 = true := by
  decide +kernel
def t20996 : CertTree := (.advance 8 10 t43181)
theorem t20996_ok : checkTreeNode 11 72 8 [1,0,2,0,7,4,6,0,5,3] [] [] t20996 = true := by
  dsimp only [t20996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43181_ok]
  decide +kernel
def t20995 : CertTree := (.advance 8 10 t43180)
theorem t20995_ok : checkTreeNode 11 72 8 [1,0,2,7,0,4,6,0,5,3] [] [] t20995 = true := by
  dsimp only [t20995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43180_ok]
  decide +kernel
def t20994 : CertTree := (.conflictDup 0 2 8 10)
theorem t20994_ok : checkTreeNode 11 72 8 [1,7,2,0,0,4,6,0,5,3] [] [] t20994 = true := by
  decide +kernel
def t20993 : CertTree := (.dual 8 [(1,p 0x54a41c420c3cd1483122082),(1,p 0x10840d10840a1082)] [])
theorem t20993_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,6,0,5,3] [7] [] t20993 = true := by
  decide +kernel
def t20992 : CertTree := (.advance 8 10 t43179)
theorem t20992_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,0,7,5,3] [] [] t20992 = true := by
  dsimp only [t20992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43179_ok]
  decide +kernel
def t20991 : CertTree := (.advance 8 10 t43178)
theorem t20991_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,7,0,5,3] [] [] t20991 = true := by
  dsimp only [t20991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43178_ok]
  decide +kernel
def t20990 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t20990_ok : checkTreeNode 11 72 8 [1,0,2,7,6,4,0,0,5,3] [] [] t20990 = true := by
  decide +kernel
def t20989 : CertTree := (.conflictDup 0 2 8 10)
theorem t20989_ok : checkTreeNode 11 72 8 [1,7,2,0,6,4,0,0,5,3] [] [] t20989 = true := by
  decide +kernel
def t20988 : CertTree := (.dual 10000 [(714,p 0x55528e610728f1883162882),(953,p 0xa9e39cc14840e1882),(238,p 0x39ce10840a1082)] [])
theorem t20988_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,0,0,5,3] [7] [] t20988 = true := by
  decide +kernel
def t20987 : CertTree := (.conflictDup 5 7 7 9)
theorem t20987_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,7,5,6,3] [] [] t20987 = true := by
  decide +kernel
def t20986 : CertTree := (.conflictDup 4 6 7 9)
theorem t20986_ok : checkTreeNode 11 72 8 [1,0,2,0,7,4,0,5,6,3] [] [] t20986 = true := by
  decide +kernel
def t20985 : CertTree := (.conflictDup 2 4 8 10)
theorem t20985_ok : checkTreeNode 11 72 8 [1,0,2,7,0,4,0,5,6,3] [] [] t20985 = true := by
  decide +kernel
def t20984 : CertTree := (.conflictDup 1 3 8 10)
theorem t20984_ok : checkTreeNode 11 72 8 [1,7,2,0,0,4,0,5,6,3] [] [] t20984 = true := by
  decide +kernel
def t20983 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20983_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,0,5,6,3] [7] [] t20983 = true := by
  decide +kernel
def t20982 : CertTree := (.conflictDup 5 7 8 10)
theorem t20982_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,6,5,7,3] [] [] t20982 = true := by
  decide +kernel
def t20981 : CertTree := (.conflictDup 4 6 6 8)
theorem t20981_ok : checkTreeNode 11 72 8 [1,0,2,0,7,4,6,5,0,3] [] [] t20981 = true := by
  decide +kernel
def t20980 : CertTree := (.branch false t43174 [(1,t43175),(4,t43176),(8,t43177)])
theorem t20980_ok : checkTreeNode 11 72 8 [1,0,2,7,0,4,6,5,0,3] [] [] t20980 = true := by
  dsimp only [t20980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43174_ok,t43175_ok,t43176_ok,t43177_ok]
  decide +kernel
def t20979 : CertTree := (.conflictDup 0 3 5 7)
theorem t20979_ok : checkTreeNode 11 72 8 [1,7,2,0,0,4,6,5,0,3] [] [] t20979 = true := by
  decide +kernel
def t20978 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t20978_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,6,5,0,3] [7] [] t20978 = true := by
  decide +kernel
def t20977 : CertTree := (.conflictDup 4 6 8 10)
theorem t20977_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,0,5,7,3] [] [] t20977 = true := by
  decide +kernel
def t20976 : CertTree := (.branch false t43170 [(1,t43171),(3,t43172),(8,t43173)])
theorem t20976_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,7,5,0,3] [] [] t20976 = true := by
  dsimp only [t20976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43170_ok,t43171_ok,t43172_ok,t43173_ok]
  decide +kernel
def t20975 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t20975_ok : checkTreeNode 11 72 8 [1,0,2,7,6,4,0,5,0,3] [] [] t20975 = true := by
  decide +kernel
def t20974 : CertTree := (.conflictDup 0 3 4 6)
theorem t20974_ok : checkTreeNode 11 72 8 [1,7,2,0,6,4,0,5,0,3] [] [] t20974 = true := by
  decide +kernel
def t20973 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20973_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,0,5,0,3] [7] [] t20973 = true := by
  decide +kernel
def t20972 : CertTree := (.advance 2 4 t43169)
theorem t20972_ok : checkTreeNode 11 72 8 [1,0,2,6,0,4,0,5,7,3] [] [] t20972 = true := by
  dsimp only [t20972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43169_ok]
  decide +kernel
def t20971 : CertTree := (.advance 2 4 t43168)
theorem t20971_ok : checkTreeNode 11 72 8 [1,0,2,6,0,4,7,5,0,3] [] [] t20971 = true := by
  dsimp only [t20971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43168_ok]
  decide +kernel
def t20970 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t20970_ok : checkTreeNode 11 72 8 [1,0,2,6,7,4,0,5,0,3] [] [] t20970 = true := by
  decide +kernel
def t20969 : CertTree := (.conflictDup 0 2 2 4)
theorem t20969_ok : checkTreeNode 11 72 8 [1,7,2,6,0,4,0,5,0,3] [] [] t20969 = true := by
  decide +kernel
def t20968 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t20968_ok : checkTreeNode 11 72 8 [1,0,2,6,0,4,0,5,0,3] [7] [] t20968 = true := by
  decide +kernel
def t20967 : CertTree := (.advance 1 3 t43167)
theorem t20967_ok : checkTreeNode 11 72 8 [1,6,2,0,0,4,0,5,0,3] [] [] t20967 = true := by
  dsimp only [t20967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43167_ok]
  decide +kernel
def t20966 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t20966_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,5,6,7,3] [] [] t20966 = true := by
  decide +kernel
def t20965 : CertTree := (.conflictDup 4 6 6 8)
theorem t20965_ok : checkTreeNode 11 72 8 [1,0,2,0,7,4,5,6,0,3] [] [] t20965 = true := by
  decide +kernel
def t20964 : CertTree := (.conflictDup 2 4 5 7)
theorem t20964_ok : checkTreeNode 11 72 8 [1,0,2,7,0,4,5,6,0,3] [] [] t20964 = true := by
  decide +kernel
def t20963 : CertTree := (.conflictDup 1 3 5 7)
theorem t20963_ok : checkTreeNode 11 72 8 [1,7,2,0,0,4,5,6,0,3] [] [] t20963 = true := by
  decide +kernel
def t20962 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t20962_ok : checkTreeNode 11 72 8 [1,0,2,0,0,4,5,6,0,3] [7] [] t20962 = true := by
  decide +kernel
def t20961 : CertTree := (.conflictDup 4 6 8 10)
theorem t20961_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,5,0,7,3] [] [] t20961 = true := by
  decide +kernel
def t20960 : CertTree := (.branch false t43163 [(1,t43164),(3,t43165),(8,t43166)])
theorem t20960_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,5,7,0,3] [] [] t20960 = true := by
  dsimp only [t20960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43163_ok,t43164_ok,t43165_ok,t43166_ok]
  decide +kernel
def t20959 : CertTree := (.conflictDup 2 4 5 7)
theorem t20959_ok : checkTreeNode 11 72 8 [1,0,2,7,6,4,5,0,0,3] [] [] t20959 = true := by
  decide +kernel
def t20958 : CertTree := (.conflictDup 1 3 5 7)
theorem t20958_ok : checkTreeNode 11 72 8 [1,7,2,0,6,4,5,0,0,3] [] [] t20958 = true := by
  decide +kernel
def t20957 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t20957_ok : checkTreeNode 11 72 8 [1,0,2,0,6,4,5,0,0,3] [7] [] t20957 = true := by
  decide +kernel
def t20956 : CertTree := (.advance 2 4 t43162)
theorem t20956_ok : checkTreeNode 11 72 8 [1,0,2,6,0,4,5,0,7,3] [] [] t20956 = true := by
  dsimp only [t20956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43162_ok]
  decide +kernel
def t20955 : CertTree := (.advance 2 4 t43161)
theorem t20955_ok : checkTreeNode 11 72 8 [1,0,2,6,0,4,5,7,0,3] [] [] t20955 = true := by
  dsimp only [t20955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43161_ok]
  decide +kernel
def t20954 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t20954_ok : checkTreeNode 11 72 8 [1,0,2,6,7,4,5,0,0,3] [] [] t20954 = true := by
  decide +kernel
def t20953 : CertTree := (.conflictDup 1 3 5 7)
theorem t20953_ok : checkTreeNode 11 72 8 [1,7,2,6,0,4,5,0,0,3] [] [] t20953 = true := by
  decide +kernel
def t20952 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t20952_ok : checkTreeNode 11 72 8 [1,0,2,6,0,4,5,0,0,3] [7] [] t20952 = true := by
  decide +kernel
def t20951 : CertTree := (.branch false t43157 [(1,t43158),(3,t43159),(6,t43160)])
theorem t20951_ok : checkTreeNode 11 72 8 [1,0,2,0,5,4,0,6,7,3] [] [] t20951 = true := by
  dsimp only [t20951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43157_ok,t43158_ok,t43159_ok,t43160_ok]
  decide +kernel
def t20950 : CertTree := (.branch false t43153 [(1,t43154),(3,t43155),(8,t43156)])
theorem t20950_ok : checkTreeNode 11 72 8 [1,0,2,0,5,4,7,6,0,3] [] [] t20950 = true := by
  dsimp only [t20950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43153_ok,t43154_ok,t43155_ok,t43156_ok]
  decide +kernel
def t20949 : CertTree := (.conflictDup 2 4 4 6)
theorem t20949_ok : checkTreeNode 11 72 8 [1,0,2,7,5,4,0,6,0,3] [] [] t20949 = true := by
  decide +kernel
def t20948 : CertTree := (.conflictDup 1 3 4 6)
theorem t20948_ok : checkTreeNode 11 72 8 [1,7,2,0,5,4,0,6,0,3] [] [] t20948 = true := by
  decide +kernel
def t20947 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20947_ok : checkTreeNode 11 72 8 [1,0,2,0,5,4,0,6,0,3] [7] [] t20947 = true := by
  decide +kernel
def t20946 : CertTree := (.conflictDup 5 7 8 10)
theorem t20946_ok : checkTreeNode 11 72 8 [1,0,2,0,5,4,6,0,7,3] [] [] t20946 = true := by
  decide +kernel
def t20945 : CertTree := (.branch false t43149 [(1,t43150),(3,t43151),(8,t43152)])
theorem t20945_ok : checkTreeNode 11 72 8 [1,0,2,0,5,4,6,7,0,3] [] [] t20945 = true := by
  dsimp only [t20945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43149_ok,t43150_ok,t43151_ok,t43152_ok]
  decide +kernel
def t20944 : CertTree := (.conflictDup 2 4 4 6)
theorem t20944_ok : checkTreeNode 11 72 8 [1,0,2,7,5,4,6,0,0,3] [] [] t20944 = true := by
  decide +kernel
def t20943 : CertTree := (.conflictDup 0 3 5 7)
theorem t20943_ok : checkTreeNode 11 72 8 [1,7,2,0,5,4,6,0,0,3] [] [] t20943 = true := by
  decide +kernel
def t20942 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t20942_ok : checkTreeNode 11 72 8 [1,0,2,0,5,4,6,0,0,3] [7] [] t20942 = true := by
  decide +kernel
def t20941 : CertTree := (.branch false t43144 [(1,t43145),(4,t43146),(6,t43147),(7,t43148)])
theorem t20941_ok : checkTreeNode 11 72 8 [1,0,2,5,0,4,0,0,6,3] [] [] t20941 = true := by
  dsimp only [t20941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43144_ok,t43145_ok,t43146_ok,t43147_ok,t43148_ok]
  decide +kernel
def t20940 : CertTree := (.branch false t43139 [(1,t43140),(4,t43141),(6,t43142),(8,t43143)])
theorem t20940_ok : checkTreeNode 11 72 8 [1,0,2,5,0,4,0,6,0,3] [] [] t20940 = true := by
  dsimp only [t20940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43139_ok,t43140_ok,t43141_ok,t43142_ok,t43143_ok]
  decide +kernel
def t20939 : CertTree := (.branch false t43134 [(1,t43135),(4,t43136),(7,t43137),(8,t43138)])
theorem t20939_ok : checkTreeNode 11 72 8 [1,0,2,5,0,4,6,0,0,3] [] [] t20939 = true := by
  dsimp only [t20939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43134_ok,t43135_ok,t43136_ok,t43137_ok,t43138_ok]
  decide +kernel
def t7750 : CertTree := (.branch false t20998 [(1,t20999),(3,t21000),(4,t21001),(6,t21002)])
theorem t7750_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,0,6,5,3] [] [] t7750 = true := by
  dsimp only [t7750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20998_ok,t20999_ok,t21000_ok,t21001_ok,t21002_ok]
  decide +kernel
def t7749 : CertTree := (.branch false t20993 [(1,t20994),(3,t20995),(4,t20996),(7,t20997)])
theorem t7749_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,6,0,5,3] [] [] t7749 = true := by
  dsimp only [t7749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20993_ok,t20994_ok,t20995_ok,t20996_ok,t20997_ok]
  decide +kernel
def t7748 : CertTree := (.branch false t20988 [(1,t20989),(3,t20990),(6,t20991),(7,t20992)])
theorem t7748_ok : checkTreeNode 11 72 7 [1,0,2,0,6,4,0,0,5,3] [] [] t7748 = true := by
  dsimp only [t7748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20988_ok,t20989_ok,t20990_ok,t20991_ok,t20992_ok]
  decide +kernel
def t7747 : CertTree := (.conflictDup 2 4 8 10)
theorem t7747_ok : checkTreeNode 11 72 7 [1,0,2,6,0,4,0,0,5,3] [] [] t7747 = true := by
  decide +kernel
def t7746 : CertTree := (.conflictDup 1 3 8 10)
theorem t7746_ok : checkTreeNode 11 72 7 [1,6,2,0,0,4,0,0,5,3] [] [] t7746 = true := by
  decide +kernel
def t7745 : CertTree := (.dual 10002 [(366,p 0xaaa51cc44f1883162882),(610,p 0xaaa41cc3cd1483122082),(244,p 0xa9e39cc34b10830e1882),(365,p 0x2a78e730d14840e1882),(244,p 0x2278e730d10840e1882)] [])
theorem t7745_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,0,0,5,3] [6] [] t7745 = true := by
  decide +kernel
def t7744 : CertTree := (.branch false t20983 [(1,t20984),(3,t20985),(4,t20986),(6,t20987)])
theorem t7744_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,0,5,6,3] [] [] t7744 = true := by
  dsimp only [t7744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20983_ok,t20984_ok,t20985_ok,t20986_ok,t20987_ok]
  decide +kernel
def t7743 : CertTree := (.branch false t20978 [(1,t20979),(3,t20980),(4,t20981),(8,t20982)])
theorem t7743_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,6,5,0,3] [] [] t7743 = true := by
  dsimp only [t7743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20978_ok,t20979_ok,t20980_ok,t20981_ok,t20982_ok]
  decide +kernel
def t7742 : CertTree := (.branch false t20973 [(1,t20974),(3,t20975),(6,t20976),(8,t20977)])
theorem t7742_ok : checkTreeNode 11 72 7 [1,0,2,0,6,4,0,5,0,3] [] [] t7742 = true := by
  dsimp only [t7742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20973_ok,t20974_ok,t20975_ok,t20976_ok,t20977_ok]
  decide +kernel
def t7741 : CertTree := (.branch false t20968 [(1,t20969),(4,t20970),(6,t20971),(8,t20972)])
theorem t7741_ok : checkTreeNode 11 72 7 [1,0,2,6,0,4,0,5,0,3] [] [] t7741 = true := by
  dsimp only [t7741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20968_ok,t20969_ok,t20970_ok,t20971_ok,t20972_ok]
  decide +kernel
def t7740 : CertTree := (.advance 0 2 t20967)
theorem t7740_ok : checkTreeNode 11 72 7 [1,6,2,0,0,4,0,5,0,3] [] [] t7740 = true := by
  dsimp only [t7740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20967_ok]
  decide +kernel
def t7739 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t7739_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,0,5,0,3] [6] [] t7739 = true := by
  decide +kernel
def t7738 : CertTree := (.conflictDup 5 7 8 10)
theorem t7738_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,5,0,6,3] [] [] t7738 = true := by
  decide +kernel
def t7737 : CertTree := (.branch false t20962 [(1,t20963),(3,t20964),(4,t20965),(8,t20966)])
theorem t7737_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,5,6,0,3] [] [] t7737 = true := by
  dsimp only [t7737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20962_ok,t20963_ok,t20964_ok,t20965_ok,t20966_ok]
  decide +kernel
def t7736 : CertTree := (.branch false t20957 [(1,t20958),(3,t20959),(7,t20960),(8,t20961)])
theorem t7736_ok : checkTreeNode 11 72 7 [1,0,2,0,6,4,5,0,0,3] [] [] t7736 = true := by
  dsimp only [t7736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20957_ok,t20958_ok,t20959_ok,t20960_ok,t20961_ok]
  decide +kernel
def t7735 : CertTree := (.branch false t20952 [(1,t20953),(4,t20954),(7,t20955),(8,t20956)])
theorem t7735_ok : checkTreeNode 11 72 7 [1,0,2,6,0,4,5,0,0,3] [] [] t7735 = true := by
  dsimp only [t7735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20952_ok,t20953_ok,t20954_ok,t20955_ok,t20956_ok]
  decide +kernel
def t7734 : CertTree := (.conflictDup 0 3 5 7)
theorem t7734_ok : checkTreeNode 11 72 7 [1,6,2,0,0,4,5,0,0,3] [] [] t7734 = true := by
  decide +kernel
def t7733 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t7733_ok : checkTreeNode 11 72 7 [1,0,2,0,0,4,5,0,0,3] [6] [] t7733 = true := by
  decide +kernel
def t7732 : CertTree := (.conflictDup 4 6 8 10)
theorem t7732_ok : checkTreeNode 11 72 7 [1,0,2,0,5,4,0,0,6,3] [] [] t7732 = true := by
  decide +kernel
def t7731 : CertTree := (.branch false t20947 [(1,t20948),(3,t20949),(6,t20950),(8,t20951)])
theorem t7731_ok : checkTreeNode 11 72 7 [1,0,2,0,5,4,0,6,0,3] [] [] t7731 = true := by
  dsimp only [t7731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20947_ok,t20948_ok,t20949_ok,t20950_ok,t20951_ok]
  decide +kernel
def t7730 : CertTree := (.branch false t20942 [(1,t20943),(3,t20944),(7,t20945),(8,t20946)])
theorem t7730_ok : checkTreeNode 11 72 7 [1,0,2,0,5,4,6,0,0,3] [] [] t7730 = true := by
  dsimp only [t7730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20942_ok,t20943_ok,t20944_ok,t20945_ok,t20946_ok]
  decide +kernel
def t7729 : CertTree := (.dual 10005 [(556,p 0x55554a39851ca1ce41a3082),(555,p 0x2aa9e39cc1ce50e1882),(556,p 0x1554f1ce60e1882)] [])
theorem t7729_ok : checkTreeNode 11 72 7 [1,0,2,6,5,4,0,0,0,3] [] [] t7729 = true := by
  decide +kernel
def t7728 : CertTree := (.conflictDup 0 3 4 6)
theorem t7728_ok : checkTreeNode 11 72 7 [1,6,2,0,5,4,0,0,0,3] [] [] t7728 = true := by
  decide +kernel
def t7727 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t7727_ok : checkTreeNode 11 72 7 [1,0,2,0,5,4,0,0,0,3] [6] [] t7727 = true := by
  decide +kernel
def t7726 : CertTree := (.advance 2 4 t20941)
theorem t7726_ok : checkTreeNode 11 72 7 [1,0,2,5,0,4,0,0,6,3] [] [] t7726 = true := by
  dsimp only [t7726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20941_ok]
  decide +kernel
def t7725 : CertTree := (.advance 2 4 t20940)
theorem t7725_ok : checkTreeNode 11 72 7 [1,0,2,5,0,4,0,6,0,3] [] [] t7725 = true := by
  dsimp only [t7725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20940_ok]
  decide +kernel
def t7724 : CertTree := (.advance 2 4 t20939)
theorem t7724_ok : checkTreeNode 11 72 7 [1,0,2,5,0,4,6,0,0,3] [] [] t7724 = true := by
  dsimp only [t7724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20939_ok]
  decide +kernel
def t7723 : CertTree := (.dual 10005 [(556,p 0x55554a39851ca1ce41a3082),(555,p 0x2aa9e39cc1ce50e1882),(556,p 0x1554f1ce60e1882)] [])
theorem t7723_ok : checkTreeNode 11 72 7 [1,0,2,5,6,4,0,0,0,3] [] [] t7723 = true := by
  decide +kernel
def t7722 : CertTree := (.conflictDup 0 2 2 4)
theorem t7722_ok : checkTreeNode 11 72 7 [1,6,2,5,0,4,0,0,0,3] [] [] t7722 = true := by
  decide +kernel
def t7721 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t7721_ok : checkTreeNode 11 72 7 [1,0,2,5,0,4,0,0,0,3] [6] [] t7721 = true := by
  decide +kernel
def t2234 : CertTree := (.branch false t7745 [(1,t7746),(3,t7747),(4,t7748),(6,t7749),(7,t7750)])
theorem t2234_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,0,0,5,3] [] [] t2234 = true := by
  dsimp only [t2234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7745_ok,t7746_ok,t7747_ok,t7748_ok,t7749_ok,t7750_ok]
  decide +kernel
def t2233 : CertTree := (.branch false t7739 [(1,t7740),(3,t7741),(4,t7742),(6,t7743),(8,t7744)])
theorem t2233_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,0,5,0,3] [] [] t2233 = true := by
  dsimp only [t2233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7739_ok,t7740_ok,t7741_ok,t7742_ok,t7743_ok,t7744_ok]
  decide +kernel
def t2232 : CertTree := (.branch false t7733 [(1,t7734),(3,t7735),(4,t7736),(7,t7737),(8,t7738)])
theorem t2232_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,5,0,0,3] [] [] t2232 = true := by
  dsimp only [t2232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7733_ok,t7734_ok,t7735_ok,t7736_ok,t7737_ok,t7738_ok]
  decide +kernel
def t2231 : CertTree := (.branch false t7727 [(1,t7728),(3,t7729),(6,t7730),(7,t7731),(8,t7732)])
theorem t2231_ok : checkTreeNode 11 72 6 [1,0,2,0,5,4,0,0,0,3] [] [] t2231 = true := by
  dsimp only [t2231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7727_ok,t7728_ok,t7729_ok,t7730_ok,t7731_ok,t7732_ok]
  decide +kernel
def t2230 : CertTree := (.branch false t7721 [(1,t7722),(4,t7723),(6,t7724),(7,t7725),(8,t7726)])
theorem t2230_ok : checkTreeNode 11 72 6 [1,0,2,5,0,4,0,0,0,3] [] [] t2230 = true := by
  dsimp only [t2230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7721_ok,t7722_ok,t7723_ok,t7724_ok,t7725_ok,t7726_ok]
  decide +kernel
def t2229 : CertTree := (.dual 2 [(1,p 0x5513c73986922106),(1,p 0x4210)] [])
theorem t2229_ok : checkTreeNode 11 72 6 [1,5,2,0,0,4,0,0,0,3] [] [] t2229 = true := by
  decide +kernel
def t2228 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f1883162882),(2,p 0x2aaaa41cc3cd1483122082),(2,p 0xaaa78e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t2228_ok : checkTreeNode 11 72 6 [1,0,2,0,0,4,0,0,0,3] [5] [] t2228 = true := by
  decide +kernel
def t444 : CertTree := (.branch false t2228 [(1,t2229),(3,t2230),(4,t2231),(6,t2232),(7,t2233),(8,t2234)])
theorem t444_ok : checkTreeNode 11 72 5 [1,0,2,0,0,4,0,0,0,3] [] [] t444 = true := by
  dsimp only [t444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2228_ok,t2229_ok,t2230_ok,t2231_ok,t2232_ok,t2233_ok,t2234_ok]
  decide +kernel
end Pure11L72
