import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t69748 : CertTree := (.conflictDup 0 3 7 9)
theorem t69748_ok : checkTreeNode 11 72 9 [5,7,2,0,1,0,3,8,6,4] [] [] t69748 = true := by
  decide +kernel
def t69747 : CertTree := (.conflictDup 0 2 4 7)
theorem t69747_ok : checkTreeNode 11 72 9 [5,7,2,0,1,8,3,0,6,4] [] [] t69747 = true := by
  decide +kernel
def t69746 : CertTree := (.conflictDup 2 4 8 10)
theorem t69746_ok : checkTreeNode 11 72 9 [5,7,2,8,1,0,3,0,6,4] [] [] t69746 = true := by
  decide +kernel
def t69745 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t69745_ok : checkTreeNode 11 72 9 [5,7,2,0,1,0,3,0,6,4] [8] [] t69745 = true := by
  decide +kernel
def t37890 : CertTree := (.conflictDup 6 8 8 10)
theorem t37890_ok : checkTreeNode 11 72 8 [5,0,2,0,1,0,7,3,6,4] [] [] t37890 = true := by
  decide +kernel
def t37889 : CertTree := (.dual 10 [(1,p 0x1524e612728d1883162882),(1,p 0x1884)] [])
theorem t37889_ok : checkTreeNode 11 72 8 [5,0,2,0,1,7,0,3,6,4] [] [] t37889 = true := by
  decide +kernel
def t37888 : CertTree := (.conflictDup 2 5 8 10)
theorem t37888_ok : checkTreeNode 11 72 8 [5,0,2,7,1,0,0,3,6,4] [] [] t37888 = true := by
  decide +kernel
def t37887 : CertTree := (.conflictDup 1 3 7 9)
theorem t37887_ok : checkTreeNode 11 72 8 [5,7,2,0,1,0,0,3,6,4] [] [] t37887 = true := by
  decide +kernel
def t37886 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37886_ok : checkTreeNode 11 72 8 [5,0,2,0,1,0,0,3,6,4] [7] [] t37886 = true := by
  decide +kernel
def t37885 : CertTree := (.conflictDup 0 2 8 10)
theorem t37885_ok : checkTreeNode 11 72 8 [5,6,2,0,1,0,0,3,7,4] [] [] t37885 = true := by
  decide +kernel
def t37884 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e44831468a41842082102),(834,p 0x2a5250292722398a2c520c2104)] [])
theorem t37884_ok : checkTreeNode 11 72 8 [5,6,2,0,1,0,7,3,0,4] [] [] t37884 = true := by
  decide +kernel
def t37883 : CertTree := (.conflictDup 1 3 4 6)
theorem t37883_ok : checkTreeNode 11 72 8 [5,6,2,0,1,7,0,3,0,4] [] [] t37883 = true := by
  decide +kernel
def t37882 : CertTree := (.conflictDup 1 3 3 5)
theorem t37882_ok : checkTreeNode 11 72 8 [5,6,2,7,1,0,0,3,0,4] [] [] t37882 = true := by
  decide +kernel
def t37881 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t37881_ok : checkTreeNode 11 72 8 [5,6,2,0,1,0,0,3,0,4] [7] [] t37881 = true := by
  decide +kernel
def t37880 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37880_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,7,3,6,5] [] [] t37880 = true := by
  decide +kernel
def t37879 : CertTree := (.dual 10 [(1,p 0x1524e612728d1883162882),(1,p 0x1884)] [])
theorem t37879_ok : checkTreeNode 11 72 8 [4,0,2,0,1,7,0,3,6,5] [] [] t37879 = true := by
  decide +kernel
def t37878 : CertTree := (.conflictDup 2 4 7 9)
theorem t37878_ok : checkTreeNode 11 72 8 [4,0,2,7,1,0,0,3,6,5] [] [] t37878 = true := by
  decide +kernel
def t37877 : CertTree := (.conflictDup 0 2 8 10)
theorem t37877_ok : checkTreeNode 11 72 8 [4,7,2,0,1,0,0,3,6,5] [] [] t37877 = true := by
  decide +kernel
def t37876 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37876_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,0,3,6,5] [7] [] t37876 = true := by
  decide +kernel
def t37875 : CertTree := (.conflictDup 6 8 8 10)
theorem t37875_ok : checkTreeNode 11 72 8 [5,0,2,0,1,0,3,7,6,4] [] [] t37875 = true := by
  decide +kernel
def t37874 : CertTree := (.conflictDup 5 7 8 10)
theorem t37874_ok : checkTreeNode 11 72 8 [5,0,2,0,1,7,3,0,6,4] [] [] t37874 = true := by
  decide +kernel
def t37873 : CertTree := (.conflictDup 2 5 8 10)
theorem t37873_ok : checkTreeNode 11 72 8 [5,0,2,7,1,0,3,0,6,4] [] [] t37873 = true := by
  decide +kernel
def t37872 : CertTree := (.branch false t69745 [(3,t69746),(5,t69747),(7,t69748)])
theorem t37872_ok : checkTreeNode 11 72 8 [5,7,2,0,1,0,3,0,6,4] [] [] t37872 = true := by
  dsimp only [t37872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69745_ok,t69746_ok,t69747_ok,t69748_ok]
  decide +kernel
def t37871 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37871_ok : checkTreeNode 11 72 8 [5,0,2,0,1,0,3,0,6,4] [7] [] t37871 = true := by
  decide +kernel
def t37870 : CertTree := (.conflictDup 0 2 8 10)
theorem t37870_ok : checkTreeNode 11 72 8 [5,6,2,0,1,0,3,0,7,4] [] [] t37870 = true := by
  decide +kernel
def t37869 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e44831468a41842082102),(834,p 0x2a5250292722398a2c520c2104)] [])
theorem t37869_ok : checkTreeNode 11 72 8 [5,6,2,0,1,0,3,7,0,4] [] [] t37869 = true := by
  decide +kernel
def t37868 : CertTree := (.conflictDup 0 2 4 7)
theorem t37868_ok : checkTreeNode 11 72 8 [5,6,2,0,1,7,3,0,0,4] [] [] t37868 = true := by
  decide +kernel
def t37867 : CertTree := (.conflictDup 1 3 3 5)
theorem t37867_ok : checkTreeNode 11 72 8 [5,6,2,7,1,0,3,0,0,4] [] [] t37867 = true := by
  decide +kernel
def t37866 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t37866_ok : checkTreeNode 11 72 8 [5,6,2,0,1,0,3,0,0,4] [7] [] t37866 = true := by
  decide +kernel
def t37865 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37865_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,3,7,6,5] [] [] t37865 = true := by
  decide +kernel
def t37864 : CertTree := (.conflictDup 4 7 8 10)
theorem t37864_ok : checkTreeNode 11 72 8 [4,0,2,0,1,7,3,0,6,5] [] [] t37864 = true := by
  decide +kernel
def t37863 : CertTree := (.dual 5000 [(156,p 0x2a520e548314398818c3162882),(469,p 0x2a520e3c7314398818c3162882)] [])
theorem t37863_ok : checkTreeNode 11 72 8 [4,0,2,7,1,0,3,0,6,5] [] [] t37863 = true := by
  decide +kernel
def t37862 : CertTree := (.conflictDup 0 2 8 10)
theorem t37862_ok : checkTreeNode 11 72 8 [4,7,2,0,1,0,3,0,6,5] [] [] t37862 = true := by
  decide +kernel
def t37861 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37861_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,3,0,6,5] [7] [] t37861 = true := by
  decide +kernel
def t37860 : CertTree := (.conflictDup 0 3 8 10)
theorem t37860_ok : checkTreeNode 11 72 8 [4,6,2,0,1,0,3,0,7,5] [] [] t37860 = true := by
  decide +kernel
def t37859 : CertTree := (.conflictDup 0 2 6 8)
theorem t37859_ok : checkTreeNode 11 72 8 [4,6,2,0,1,0,3,7,0,5] [] [] t37859 = true := by
  decide +kernel
def t37858 : CertTree := (.conflictDup 0 2 5 7)
theorem t37858_ok : checkTreeNode 11 72 8 [4,6,2,0,1,7,3,0,0,5] [] [] t37858 = true := by
  decide +kernel
def t37857 : CertTree := (.conflictDup 1 3 3 5)
theorem t37857_ok : checkTreeNode 11 72 8 [4,6,2,7,1,0,3,0,0,5] [] [] t37857 = true := by
  decide +kernel
def t37856 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t37856_ok : checkTreeNode 11 72 8 [4,6,2,0,1,0,3,0,0,5] [7] [] t37856 = true := by
  decide +kernel
def t17868 : CertTree := (.branch false t37886 [(1,t37887),(3,t37888),(5,t37889),(6,t37890)])
theorem t17868_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,0,3,6,4] [] [] t17868 = true := by
  dsimp only [t17868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37886_ok,t37887_ok,t37888_ok,t37889_ok,t37890_ok]
  decide +kernel
def t17867 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t17867_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,6,3,0,4] [] [] t17867 = true := by
  decide +kernel
def t17866 : CertTree := (.dual 10000 [(455,p 0xa94941528e614728d18831a2882),(454,p 0xa94941524e612728d18831a2882),(1818,p 0x94a41084)] [])
theorem t17866_ok : checkTreeNode 11 72 7 [5,0,2,0,1,6,0,3,0,4] [] [] t17866 = true := by
  decide +kernel
def t17865 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t17865_ok : checkTreeNode 11 72 7 [5,0,2,6,1,0,0,3,0,4] [] [] t17865 = true := by
  decide +kernel
def t17864 : CertTree := (.branch false t37881 [(3,t37882),(5,t37883),(6,t37884),(8,t37885)])
theorem t17864_ok : checkTreeNode 11 72 7 [5,6,2,0,1,0,0,3,0,4] [] [] t17864 = true := by
  dsimp only [t17864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37881_ok,t37882_ok,t37883_ok,t37884_ok,t37885_ok]
  decide +kernel
def t17863 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t17863_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,0,3,0,4] [6] [] t17863 = true := by
  decide +kernel
def t17862 : CertTree := (.branch false t37876 [(1,t37877),(3,t37878),(5,t37879),(6,t37880)])
theorem t17862_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,0,3,6,5] [] [] t17862 = true := by
  dsimp only [t17862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37876_ok,t37877_ok,t37878_ok,t37879_ok,t37880_ok]
  decide +kernel
def t17861 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t17861_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,6,3,0,5] [] [] t17861 = true := by
  decide +kernel
def t17860 : CertTree := (.dual 10000 [(455,p 0xa94941528e614728d18831a2882),(454,p 0xa94941524e612728d18831a2882),(1818,p 0x94a41084)] [])
theorem t17860_ok : checkTreeNode 11 72 7 [4,0,2,0,1,6,0,3,0,5] [] [] t17860 = true := by
  decide +kernel
def t17859 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t17859_ok : checkTreeNode 11 72 7 [4,0,2,6,1,0,0,3,0,5] [] [] t17859 = true := by
  decide +kernel
def t17858 : CertTree := (.dual 10 [(1,p 0xa94941544831468c41852082902),(1,p 0x54a4a089a318a)] [])
theorem t17858_ok : checkTreeNode 11 72 7 [4,6,2,0,1,0,0,3,0,5] [] [] t17858 = true := by
  decide +kernel
def t17857 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t17857_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,0,3,0,5] [6] [] t17857 = true := by
  decide +kernel
def t17856 : CertTree := (.branch false t37871 [(1,t37872),(3,t37873),(5,t37874),(7,t37875)])
theorem t17856_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,3,0,6,4] [] [] t17856 = true := by
  dsimp only [t17856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37871_ok,t37872_ok,t37873_ok,t37874_ok,t37875_ok]
  decide +kernel
def t17855 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t17855_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,3,6,0,4] [] [] t17855 = true := by
  decide +kernel
def t17854 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t17854_ok : checkTreeNode 11 72 7 [5,0,2,0,1,6,3,0,0,4] [] [] t17854 = true := by
  decide +kernel
def t17853 : CertTree := (.dual 9 [(1,p 0x555290722418a20c4162882),(1,p 0x94a41084)] [])
theorem t17853_ok : checkTreeNode 11 72 7 [5,0,2,6,1,0,3,0,0,4] [] [] t17853 = true := by
  decide +kernel
def t17852 : CertTree := (.branch false t37866 [(3,t37867),(5,t37868),(7,t37869),(8,t37870)])
theorem t17852_ok : checkTreeNode 11 72 7 [5,6,2,0,1,0,3,0,0,4] [] [] t17852 = true := by
  dsimp only [t17852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37866_ok,t37867_ok,t37868_ok,t37869_ok,t37870_ok]
  decide +kernel
def t17851 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17851_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,3,0,0,4] [6] [] t17851 = true := by
  decide +kernel
def t17850 : CertTree := (.branch false t37861 [(1,t37862),(3,t37863),(5,t37864),(7,t37865)])
theorem t17850_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,3,0,6,5] [] [] t17850 = true := by
  dsimp only [t17850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37861_ok,t37862_ok,t37863_ok,t37864_ok,t37865_ok]
  decide +kernel
def t17849 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t17849_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,3,6,0,5] [] [] t17849 = true := by
  decide +kernel
def t17848 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t17848_ok : checkTreeNode 11 72 7 [4,0,2,0,1,6,3,0,0,5] [] [] t17848 = true := by
  decide +kernel
def t17847 : CertTree := (.dual 9 [(1,p 0x555290722418a20c4162882),(1,p 0x94a41084)] [])
theorem t17847_ok : checkTreeNode 11 72 7 [4,0,2,6,1,0,3,0,0,5] [] [] t17847 = true := by
  decide +kernel
def t17846 : CertTree := (.branch false t37856 [(3,t37857),(5,t37858),(7,t37859),(8,t37860)])
theorem t17846_ok : checkTreeNode 11 72 7 [4,6,2,0,1,0,3,0,0,5] [] [] t17846 = true := by
  dsimp only [t17846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37856_ok,t37857_ok,t37858_ok,t37859_ok,t37860_ok]
  decide +kernel
def t17845 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17845_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,3,0,0,5] [6] [] t17845 = true := by
  decide +kernel
def t6405 : CertTree := (.dual 10000 [(392,p 0x55528c51a31062c9),(196,p 0x55320c51a31062c9),(1177,p 0x4cd18c51629061c7),(588,p 0x1a318a1c3)] [])
theorem t6405_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,0,3,5,4] [] [] t6405 = true := by
  decide +kernel
def t6404 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t6404_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,5,3,0,4] [] [] t6404 = true := by
  decide +kernel
def t6403 : CertTree := (.dual 20 [(2,p 0x1529282a51cc20e51a3106349),(1,p 0x2a4a501c3),(1,p 0x4a521c3)] [])
theorem t6403_ok : checkTreeNode 11 72 6 [0,0,2,0,1,5,0,3,0,4] [] [] t6403 = true := by
  decide +kernel
def t6402 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731031862cb),(2,p 0xa9494154473143188249),(2,p 0x54a4a079e318a1c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t6402_ok : checkTreeNode 11 72 6 [0,0,2,5,1,0,0,3,0,4] [] [] t6402 = true := by
  decide +kernel
def t6401 : CertTree := (.dual 10 [(1,p 0x1529282a890628d18830a410b),(1,p 0x1529282268c6287),(2,p 0x3)] [])
theorem t6401_ok : checkTreeNode 11 72 6 [0,5,2,0,1,0,0,3,0,4] [] [] t6401 = true := by
  decide +kernel
def t6400 : CertTree := (.branch false t17863 [(1,t17864),(3,t17865),(5,t17866),(6,t17867),(8,t17868)])
theorem t6400_ok : checkTreeNode 11 72 6 [5,0,2,0,1,0,0,3,0,4] [] [] t6400 = true := by
  dsimp only [t6400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17863_ok,t17864_ok,t17865_ok,t17866_ok,t17867_ok,t17868_ok]
  decide +kernel
def t6399 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e31062cb),(2,p 0x2a52505511cc51a2906249),(2,p 0xa94940f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t6399_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,0,3,0,4] [5] [] t6399 = true := by
  decide +kernel
def t6398 : CertTree := (.branch false t17857 [(1,t17858),(3,t17859),(5,t17860),(6,t17861),(8,t17862)])
theorem t6398_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,0,3,0,5] [] [] t6398 = true := by
  dsimp only [t6398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17857_ok,t17858_ok,t17859_ok,t17860_ok,t17861_ok,t17862_ok]
  decide +kernel
def t6397 : CertTree := (.dual 10000 [(789,p 0x2a529229482a992628d1883162882),(264,p 0x2a529229482678c628b14830e1882),(263,p 0x2a529229482268c628b14830e1882),(131,p 0x54a524529044d18c50e1882),(264,p 0x54a52452903cd18c50e1882)] [])
theorem t6397_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,0,3,5,0] [] [] t6397 = true := by
  decide +kernel
def t6396 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t6396_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,5,3,0,0] [] [] t6396 = true := by
  decide +kernel
def t6395 : CertTree := (.dual 9998 [(714,p 0x2aa94941528e614729118831a3082),(1429,p 0x1525290a1082)] [])
theorem t6395_ok : checkTreeNode 11 72 6 [4,0,2,0,1,5,0,3,0,0] [] [] t6395 = true := by
  decide +kernel
def t6394 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398818c3162882),(2,p 0x1554a4a0aa2398a18c4122082),(2,p 0xaaa52503cf18c50e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t6394_ok : checkTreeNode 11 72 6 [4,0,2,5,1,0,0,3,0,0] [] [] t6394 = true := by
  decide +kernel
def t6393 : CertTree := (.dual 10000 [(909,p 0x2aa94941544831468a41852082902),(909,p 0x2aa9294113463142908),(909,p 0x154c94a079a318a),(3637,p 0x5294)] [])
theorem t6393_ok : checkTreeNode 11 72 6 [4,5,2,0,1,0,0,3,0,0] [] [] t6393 = true := by
  decide +kernel
def t6392 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t6392_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,0,3,0,0] [5] [] t6392 = true := by
  decide +kernel
def t6391 : CertTree := (.dual 9998 [(476,p 0xa94839528c51e390634b),(476,p 0xa94838f1cc51629062c7),(238,p 0xa94838f1cc51629061c7),(953,p 0x1c3)] [])
theorem t6391_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,3,0,5,4] [] [] t6391 = true := by
  decide +kernel
def t6390 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t6390_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,3,5,0,4] [] [] t6390 = true := by
  decide +kernel
def t6389 : CertTree := (.dual 10005 [(556,p 0x1554a41c520c21051e3906349),(1111,p 0xaa6420e2106122106247),(4444,p 0x3)] [])
theorem t6389_ok : checkTreeNode 11 72 6 [0,0,2,0,1,5,3,0,0,4] [] [] t6389 = true := by
  decide +kernel
def t6388 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628731031862cb),(2,p 0xaaa520e4473143188249),(2,p 0x1529081e318a1c7),(1,p 0xa4a4318c145),(9,p 0x3)] [])
theorem t6388_ok : checkTreeNode 11 72 6 [0,0,2,5,1,0,3,0,0,4] [] [] t6388 = true := by
  decide +kernel
def t6387 : CertTree := (.dual 10002 [(345,p 0x1554a41ca94628f1c830e410b),(517,p 0x1554a41c890628b14830a4107),(345,p 0x1554941c78e628b14830a4107),(1724,p 0x129483),(3966,p 0x3)] [])
theorem t6387_ok : checkTreeNode 11 72 6 [0,5,2,0,1,0,3,0,0,4] [] [] t6387 = true := by
  decide +kernel
def t6386 : CertTree := (.branch false t17851 [(1,t17852),(3,t17853),(5,t17854),(7,t17855),(8,t17856)])
theorem t6386_ok : checkTreeNode 11 72 6 [5,0,2,0,1,0,3,0,0,4] [] [] t6386 = true := by
  dsimp only [t6386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17851_ok,t17852_ok,t17853_ok,t17854_ok,t17855_ok,t17856_ok]
  decide +kernel
def t6385 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e31062cb),(2,p 0x2aa9483911cc51a2906249),(2,p 0x2a52103c631429081c7),(1,p 0x1494863182108145),(9,p 0x3)] [])
theorem t6385_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,3,0,0,4] [5] [] t6385 = true := by
  decide +kernel
def t6384 : CertTree := (.branch false t17845 [(1,t17846),(3,t17847),(5,t17848),(7,t17849),(8,t17850)])
theorem t6384_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,3,0,0,5] [] [] t6384 = true := by
  dsimp only [t6384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17845_ok,t17846_ok,t17847_ok,t17848_ok,t17849_ok,t17850_ok]
  decide +kernel
def t6383 : CertTree := (.dual 20 [(1,p 0x2a529254a41c992628f1c83162882),(2,p 0x2a529254941c78e628b14830e1882),(2,p 0xa5281884)] [])
theorem t6383_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,3,0,5,0] [] [] t6383 = true := by
  decide +kernel
def t6382 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t6382_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,3,5,0,0] [] [] t6382 = true := by
  decide +kernel
def t6381 : CertTree := (.dual 9998 [(714,p 0x2aaaa520e290614828f1c831a3082),(1429,p 0x55321080a1082)] [])
theorem t6381_ok : checkTreeNode 11 72 6 [4,0,2,0,1,5,3,0,0,0] [] [] t6381 = true := by
  decide +kernel
def t6380 : CertTree := (.dual 30 [(1,p 0x2aaaa520e548314398818c3162882),(2,p 0x15555290722398a18c4122082),(2,p 0x2aa94840f18c50e1882),(1,p 0x2a525218c60a1082),(9,p 0x5294)] [])
theorem t6380_ok : checkTreeNode 11 72 6 [4,0,2,5,1,0,3,0,0,0] [] [] t6380 = true := by
  decide +kernel
def t6379 : CertTree := (.dual 10001 [(455,p 0x2aaaa520e4c931478e41862082902),(681,p 0x15555290722418a2c520c2904),(2273,p 0x2a4a52)] [])
theorem t6379_ok : checkTreeNode 11 72 6 [4,5,2,0,1,0,3,0,0,0] [] [] t6379 = true := by
  decide +kernel
def t6378 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t6378_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,3,0,0,0] [5] [] t6378 = true := by
  decide +kernel
def t1796 : CertTree := (.branch false t6399 [(0,t6400),(1,t6401),(3,t6402),(5,t6403),(6,t6404),(8,t6405)])
theorem t1796_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,0,3,0,4] [] [] t1796 = true := by
  dsimp only [t1796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6399_ok,t6400_ok,t6401_ok,t6402_ok,t6403_ok,t6404_ok,t6405_ok]
  decide +kernel
def t1795 : CertTree := (.dual 10000 [(652,p 0x54a524529055524c51a31062cb),(435,p 0x54a52452904cf18c51629061c7),(326,p 0x54a524529044d18c51629061c7),(109,p 0x54a52452903cd18c51629061c7),(326,p 0xa94a48a52079a318a1c7),(3152,p 0x14a503)] [])
theorem t1795_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,0,3,4,0] [] [] t1795 = true := by
  decide +kernel
def t1794 : CertTree := (.dual 10002 [(333,p 0x555292814939120c51a2906249),(1000,p 0x55529281493911cc51a2906249),(334,p 0x1554a4a0524e44731429081c5),(3333,p 0x14a503)] [])
theorem t1794_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,4,3,0,0] [] [] t1794 = true := by
  decide +kernel
def t1793 : CertTree := (.dual 10000 [(714,p 0x55529282a51cc28e51e390634d),(715,p 0xaaa4a501c7),(3571,p 0x14a503)] [])
theorem t1793_ok : checkTreeNode 11 72 5 [0,0,2,0,1,4,0,3,0,0] [] [] t1793 = true := by
  decide +kernel
def t1792 : CertTree := (.dual 30 [(1,p 0x55529282aa90628731031862cb),(2,p 0x2aa9494154473143188249),(2,p 0x1554a4a079e318a1c7),(1,p 0x1529291e318c145),(9,p 0x14a503)] [])
theorem t1792_ok : checkTreeNode 11 72 5 [0,0,2,4,1,0,0,3,0,0] [] [] t1792 = true := by
  decide +kernel
def t1791 : CertTree := (.dual 10001 [(667,p 0x55529282a890628d14830a410b),(666,p 0x55529282678e628b14830a4107),(1334,p 0x1529291e68c6287),(666,p 0x14a503)] [])
theorem t1791_ok : checkTreeNode 11 72 5 [0,4,2,0,1,0,0,3,0,0] [] [] t1791 = true := by
  decide +kernel
def t1790 : CertTree := (.branch false t6392 [(1,t6393),(3,t6394),(5,t6395),(6,t6396),(8,t6397),(9,t6398)])
theorem t1790_ok : checkTreeNode 11 72 5 [4,0,2,0,1,0,0,3,0,0] [] [] t1790 = true := by
  dsimp only [t1790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6392_ok,t6393_ok,t6394_ok,t6395_ok,t6396_ok,t6397_ok,t6398_ok]
  decide +kernel
def t1789 : CertTree := (.dual 30 [(1,p 0xaaa525055520c51e31062cb),(2,p 0xaaa52505511cc51a2906249),(2,p 0x2aa94940f3c631429081c7),(1,p 0x2a52523c63182108145),(9,p 0x14a503)] [])
theorem t1789_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,0,3,0,0] [4] [] t1789 = true := by
  decide +kernel
def t1788 : CertTree := (.branch false t6385 [(0,t6386),(1,t6387),(3,t6388),(5,t6389),(7,t6390),(8,t6391)])
theorem t1788_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,3,0,0,4] [] [] t1788 = true := by
  dsimp only [t1788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6385_ok,t6386_ok,t6387_ok,t6388_ok,t6389_ok,t6390_ok,t6391_ok]
  decide +kernel
def t1787 : CertTree := (.dual 10003 [(417,p 0x54a524a94839524c51e390634b),(277,p 0x54a524a9483911cc5162906247),(417,p 0x54a524a92838f1cc5162906247),(278,p 0x54a524a92838f1cc51629061c7),(833,p 0x2a52921c3),(3056,p 0x14a503)] [])
theorem t1787_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,3,0,4,0] [] [] t1787 = true := by
  decide +kernel
def t1786 : CertTree := (.dual 10002 [(333,p 0x555292814939120c51a2906249),(1000,p 0x55529281493911cc51a2906249),(334,p 0x1554a4a0524e44731429081c5),(3333,p 0x14a503)] [])
theorem t1786_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,3,4,0,0] [] [] t1786 = true := by
  decide +kernel
def t1785 : CertTree := (.dual 30 [(1,p 0x55554a41c520c21051e31062cb),(2,p 0x2aaaa520e21061a2906249),(2,p 0x1554a42029081c7),(1,p 0x54a4a42108145),(9,p 0x14a503)] [])
theorem t1785_ok : checkTreeNode 11 72 5 [0,0,2,0,1,4,3,0,0,0] [] [] t1785 = true := by
  decide +kernel
def t1784 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628731031862cb),(2,p 0x2aaaa520e4473143188249),(2,p 0x55529081e318a1c7),(1,p 0x54a4a4318c145),(9,p 0x14a503)] [])
theorem t1784_ok : checkTreeNode 11 72 5 [0,0,2,4,1,0,3,0,0,0] [] [] t1784 = true := by
  decide +kernel
def t1783 : CertTree := (.dual 10001 [(667,p 0x55554a41c890628d14830a410b),(666,p 0x55554941c78e628b14830a4107),(1334,p 0x1554842068c6287),(666,p 0x14a503)] [])
theorem t1783_ok : checkTreeNode 11 72 5 [0,4,2,0,1,0,3,0,0,0] [] [] t1783 = true := by
  decide +kernel
def t1782 : CertTree := (.branch false t6378 [(1,t6379),(3,t6380),(5,t6381),(7,t6382),(8,t6383),(9,t6384)])
theorem t1782_ok : checkTreeNode 11 72 5 [4,0,2,0,1,0,3,0,0,0] [] [] t1782 = true := by
  dsimp only [t1782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6378_ok,t6379_ok,t6380_ok,t6381_ok,t6382_ok,t6383_ok,t6384_ok]
  decide +kernel
def t1781 : CertTree := (.dual 30 [(1,p 0xaaaa94839520c51e31062cb),(2,p 0xaaaa9483911cc51a2906249),(2,p 0xaaa52103c631429081c7),(1,p 0xa9494863182108145),(9,p 0x14a503)] [])
theorem t1781_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,3,0,0,0] [4] [] t1781 = true := by
  decide +kernel
def t344 : CertTree := (.branch false t1789 [(0,t1790),(1,t1791),(3,t1792),(5,t1793),(6,t1794),(8,t1795),(9,t1796)])
theorem t344_ok : checkTreeNode 11 72 4 [0,0,2,0,1,0,0,3,0,0] [] [] t344 = true := by
  dsimp only [t344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1789_ok,t1790_ok,t1791_ok,t1792_ok,t1793_ok,t1794_ok,t1795_ok,t1796_ok]
  decide +kernel
def t343 : CertTree := (.branch false t1781 [(0,t1782),(1,t1783),(3,t1784),(5,t1785),(7,t1786),(8,t1787),(9,t1788)])
theorem t343_ok : checkTreeNode 11 72 4 [0,0,2,0,1,0,3,0,0,0] [] [] t343 = true := by
  dsimp only [t343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1781_ok,t1782_ok,t1783_ok,t1784_ok,t1785_ok,t1786_ok,t1787_ok,t1788_ok]
  decide +kernel
end Pure11L72
