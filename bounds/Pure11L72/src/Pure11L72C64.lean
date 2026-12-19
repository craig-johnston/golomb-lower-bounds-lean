import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225960 : CertTree := (.conflictDup 1 4 7 9)
theorem t225960_ok : checkTreeNode 11 72 16 [1,11,2,7,0,6,4,15,5,3] [] [] t225960 = true := by
  decide +kernel
def t225959 : CertTree := (.conflictDup 0 4 4 6)
theorem t225959_ok : checkTreeNode 11 72 16 [1,11,2,7,15,6,4,0,5,3] [] [] t225959 = true := by
  decide +kernel
def t225958 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t225958_ok : checkTreeNode 11 72 16 [1,11,2,7,0,6,4,0,5,3] [15] [] t225958 = true := by
  decide +kernel
def t225957 : CertTree := (.conflictDup 1 4 6 8)
theorem t225957_ok : checkTreeNode 11 72 16 [1,11,2,6,0,5,4,15,7,3] [] [] t225957 = true := by
  decide +kernel
def t225956 : CertTree := (.conflictDup 0 4 4 6)
theorem t225956_ok : checkTreeNode 11 72 16 [1,11,2,6,15,5,4,0,7,3] [] [] t225956 = true := by
  decide +kernel
def t225955 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t225955_ok : checkTreeNode 11 72 16 [1,11,2,6,0,5,4,0,7,3] [15] [] t225955 = true := by
  decide +kernel
def t220552 : CertTree := (.branch false t225958 [(4,t225959),(7,t225960)])
theorem t220552_ok : checkTreeNode 11 72 15 [1,11,2,7,0,6,4,0,5,3] [] [] t220552 = true := by
  dsimp only [t220552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225958_ok,t225959_ok,t225960_ok]
  decide +kernel
def t220551 : CertTree := (.branch false t225955 [(4,t225956),(7,t225957)])
theorem t220551_ok : checkTreeNode 11 72 15 [1,11,2,6,0,5,4,0,7,3] [] [] t220551 = true := by
  dsimp only [t220551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225955_ok,t225956_ok,t225957_ok]
  decide +kernel
def t208198 : CertTree := (.advance 0 3 t220552)
theorem t208198_ok : checkTreeNode 11 72 14 [1,11,2,7,0,6,4,0,5,3] [] [] t208198 = true := by
  dsimp only [t208198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220552_ok]
  decide +kernel
def t208197 : CertTree := (.advance 0 3 t220551)
theorem t208197_ok : checkTreeNode 11 72 14 [1,11,2,6,0,5,4,0,7,3] [] [] t208197 = true := by
  dsimp only [t208197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220551_ok]
  decide +kernel
def t184905 : CertTree := (.conflictDup 4 7 7 9)
theorem t184905_ok : checkTreeNode 11 72 13 [1,0,2,9,7,6,4,12,5,3] [] [] t184905 = true := by
  decide +kernel
def t184904 : CertTree := (.conflictDup 0 2 4 6)
theorem t184904_ok : checkTreeNode 11 72 13 [1,12,2,9,7,6,4,0,5,3] [] [] t184904 = true := by
  decide +kernel
def t184903 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t184903_ok : checkTreeNode 11 72 13 [1,0,2,9,7,6,4,0,5,3] [12] [] t184903 = true := by
  decide +kernel
def t184902 : CertTree := (.conflictDup 3 5 7 10)
theorem t184902_ok : checkTreeNode 11 72 13 [1,0,2,7,12,6,4,11,5,3] [] [] t184902 = true := by
  decide +kernel
def t184901 : CertTree := (.conflictDup 0 3 6 8)
theorem t184901_ok : checkTreeNode 11 72 13 [1,12,2,7,0,6,4,11,5,3] [] [] t184901 = true := by
  decide +kernel
def t184900 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t184900_ok : checkTreeNode 11 72 13 [1,0,2,7,0,6,4,11,5,3] [12] [] t184900 = true := by
  decide +kernel
def t184899 : CertTree := (.conflictDup 2 5 7 10)
theorem t184899_ok : checkTreeNode 11 72 13 [1,0,2,7,11,6,4,12,5,3] [] [] t184899 = true := by
  decide +kernel
def t184898 : CertTree := (.conflictDup 1 4 4 7)
theorem t184898_ok : checkTreeNode 11 72 13 [1,12,2,7,11,6,4,0,5,3] [] [] t184898 = true := by
  decide +kernel
def t184897 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t184897_ok : checkTreeNode 11 72 13 [1,0,2,7,11,6,4,0,5,3] [12] [] t184897 = true := by
  decide +kernel
def t184896 : CertTree := (.advance 1 3 t208198)
theorem t184896_ok : checkTreeNode 11 72 13 [1,11,2,7,0,6,4,0,5,3] [] [] t184896 = true := by
  dsimp only [t184896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208198_ok]
  decide +kernel
def t184895 : CertTree := (.conflictDup 4 7 7 10)
theorem t184895_ok : checkTreeNode 11 72 13 [1,0,2,6,12,5,4,11,7,3] [] [] t184895 = true := by
  decide +kernel
def t184894 : CertTree := (.conflictDup 0 4 7 10)
theorem t184894_ok : checkTreeNode 11 72 13 [1,12,2,6,0,5,4,11,7,3] [] [] t184894 = true := by
  decide +kernel
def t184893 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t184893_ok : checkTreeNode 11 72 13 [1,0,2,6,0,5,4,11,7,3] [12] [] t184893 = true := by
  decide +kernel
def t184892 : CertTree := (.advance 1 3 t208197)
theorem t184892_ok : checkTreeNode 11 72 13 [1,11,2,6,0,5,4,0,7,3] [] [] t184892 = true := by
  dsimp only [t184892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208197_ok]
  decide +kernel
def t184891 : CertTree := (.conflictDup 4 7 7 9)
theorem t184891_ok : checkTreeNode 11 72 13 [1,6,2,0,5,12,4,11,10,3] [] [] t184891 = true := by
  decide +kernel
def t184890 : CertTree := (.conflictDup 0 4 7 9)
theorem t184890_ok : checkTreeNode 11 72 13 [1,6,2,12,5,0,4,11,10,3] [] [] t184890 = true := by
  decide +kernel
def t184889 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t184889_ok : checkTreeNode 11 72 13 [1,6,2,0,5,0,4,11,10,3] [12] [] t184889 = true := by
  decide +kernel
def t184888 : CertTree := (.conflictDup 4 6 6 8)
theorem t184888_ok : checkTreeNode 11 72 13 [1,6,2,0,5,11,4,12,10,3] [] [] t184888 = true := by
  decide +kernel
def t184887 : CertTree := (.conflictDup 1 4 4 7)
theorem t184887_ok : checkTreeNode 11 72 13 [1,6,2,12,5,11,4,0,10,3] [] [] t184887 = true := by
  decide +kernel
def t184886 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t184886_ok : checkTreeNode 11 72 13 [1,6,2,0,5,11,4,0,10,3] [12] [] t184886 = true := by
  decide +kernel
def t184885 : CertTree := (.conflictDup 5 7 8 10)
theorem t184885_ok : checkTreeNode 11 72 13 [1,6,2,0,5,11,4,10,12,3] [] [] t184885 = true := by
  decide +kernel
def t184884 : CertTree := (.conflictDup 2 4 6 8)
theorem t184884_ok : checkTreeNode 11 72 13 [1,6,2,12,5,11,4,10,0,3] [] [] t184884 = true := by
  decide +kernel
def t184883 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184883_ok : checkTreeNode 11 72 13 [1,6,2,0,5,11,4,10,0,3] [12] [] t184883 = true := by
  decide +kernel
def t152936 : CertTree := (.branch false t184903 [(1,t184904),(7,t184905)])
theorem t152936_ok : checkTreeNode 11 72 12 [1,0,2,9,7,6,4,0,5,3] [] [] t152936 = true := by
  dsimp only [t152936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184903_ok,t184904_ok,t184905_ok]
  decide +kernel
def t152935 : CertTree := (.branch false t184900 [(1,t184901),(4,t184902)])
theorem t152935_ok : checkTreeNode 11 72 12 [1,0,2,7,0,6,4,11,5,3] [] [] t152935 = true := by
  dsimp only [t152935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184900_ok,t184901_ok,t184902_ok]
  decide +kernel
def t152934 : CertTree := (.branch false t184897 [(1,t184898),(7,t184899)])
theorem t152934_ok : checkTreeNode 11 72 12 [1,0,2,7,11,6,4,0,5,3] [] [] t152934 = true := by
  dsimp only [t152934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184897_ok,t184898_ok,t184899_ok]
  decide +kernel
def t152933 : CertTree := (.advance 0 2 t184896)
theorem t152933_ok : checkTreeNode 11 72 12 [1,11,2,7,0,6,4,0,5,3] [] [] t152933 = true := by
  dsimp only [t152933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184896_ok]
  decide +kernel
def t152932 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152932_ok : checkTreeNode 11 72 12 [1,0,2,7,0,6,4,0,5,3] [11] [] t152932 = true := by
  decide +kernel
def t152931 : CertTree := (.branch false t184893 [(1,t184894),(4,t184895)])
theorem t152931_ok : checkTreeNode 11 72 12 [1,0,2,6,0,5,4,11,7,3] [] [] t152931 = true := by
  dsimp only [t152931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184893_ok,t184894_ok,t184895_ok]
  decide +kernel
def t152930 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t152930_ok : checkTreeNode 11 72 12 [1,0,2,6,11,5,4,0,7,3] [] [] t152930 = true := by
  decide +kernel
def t152929 : CertTree := (.advance 0 2 t184892)
theorem t152929_ok : checkTreeNode 11 72 12 [1,11,2,6,0,5,4,0,7,3] [] [] t152929 = true := by
  dsimp only [t152929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184892_ok]
  decide +kernel
def t152928 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152928_ok : checkTreeNode 11 72 12 [1,0,2,6,0,5,4,0,7,3] [11] [] t152928 = true := by
  decide +kernel
def t152927 : CertTree := (.branch false t184889 [(3,t184890),(5,t184891)])
theorem t152927_ok : checkTreeNode 11 72 12 [1,6,2,0,5,0,4,11,10,3] [] [] t152927 = true := by
  dsimp only [t152927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184889_ok,t184890_ok,t184891_ok]
  decide +kernel
def t152926 : CertTree := (.branch false t184886 [(3,t184887),(7,t184888)])
theorem t152926_ok : checkTreeNode 11 72 12 [1,6,2,0,5,11,4,0,10,3] [] [] t152926 = true := by
  dsimp only [t152926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184886_ok,t184887_ok,t184888_ok]
  decide +kernel
def t152925 : CertTree := (.conflictDup 2 4 8 10)
theorem t152925_ok : checkTreeNode 11 72 12 [1,6,2,11,5,0,4,0,10,3] [] [] t152925 = true := by
  decide +kernel
def t152924 : CertTree := (.dual 10004 [(556,p 0x2a520e44831478a41852082902),(1111,p 0xa92838f1cc5162906)] [])
theorem t152924_ok : checkTreeNode 11 72 12 [1,6,2,0,5,0,4,0,10,3] [11] [] t152924 = true := by
  decide +kernel
def t152923 : CertTree := (.conflictDup 6 8 8 10)
theorem t152923_ok : checkTreeNode 11 72 12 [1,6,2,0,5,0,4,10,11,3] [] [] t152923 = true := by
  decide +kernel
def t152922 : CertTree := (.branch false t184883 [(3,t184884),(8,t184885)])
theorem t152922_ok : checkTreeNode 11 72 12 [1,6,2,0,5,11,4,10,0,3] [] [] t152922 = true := by
  dsimp only [t152922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184883_ok,t184884_ok,t184885_ok]
  decide +kernel
def t152921 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t152921_ok : checkTreeNode 11 72 12 [1,6,2,11,5,0,4,10,0,3] [] [] t152921 = true := by
  decide +kernel
def t152920 : CertTree := (.dual 10 [(1,p 0x54a4a0524e44831468c41852082902),(2,p 0x94a4318c)] [])
theorem t152920_ok : checkTreeNode 11 72 12 [1,6,2,0,5,0,4,10,0,3] [11] [] t152920 = true := by
  decide +kernel
def t152919 : CertTree := (.conflictDup 5 7 8 10)
theorem t152919_ok : checkTreeNode 11 72 12 [1,6,2,0,5,10,4,0,11,3] [] [] t152919 = true := by
  decide +kernel
def t152918 : CertTree := (.conflictDup 4 6 6 8)
theorem t152918_ok : checkTreeNode 11 72 12 [1,6,2,0,5,10,4,11,0,3] [] [] t152918 = true := by
  decide +kernel
def t152917 : CertTree := (.conflictDup 1 4 4 7)
theorem t152917_ok : checkTreeNode 11 72 12 [1,6,2,11,5,10,4,0,0,3] [] [] t152917 = true := by
  decide +kernel
def t152916 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(3334,p 0x264210)] [])
theorem t152916_ok : checkTreeNode 11 72 12 [1,6,2,0,5,10,4,0,0,3] [11] [] t152916 = true := by
  decide +kernel
def t152915 : CertTree := (.conflictDup 4 6 7 10)
theorem t152915_ok : checkTreeNode 11 72 12 [1,0,2,5,11,8,4,10,6,3] [] [] t152915 = true := by
  decide +kernel
def t152914 : CertTree := (.conflictDup 0 4 7 10)
theorem t152914_ok : checkTreeNode 11 72 12 [1,11,2,5,0,8,4,10,6,3] [] [] t152914 = true := by
  decide +kernel
def t152913 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t152913_ok : checkTreeNode 11 72 12 [1,0,2,5,0,8,4,10,6,3] [11] [] t152913 = true := by
  decide +kernel
def t152912 : CertTree := (.conflictDup 4 6 7 10)
theorem t152912_ok : checkTreeNode 11 72 12 [1,0,2,5,8,11,4,10,6,3] [] [] t152912 = true := by
  decide +kernel
def t152911 : CertTree := (.conflictDup 0 4 7 10)
theorem t152911_ok : checkTreeNode 11 72 12 [1,11,2,5,8,0,4,10,6,3] [] [] t152911 = true := by
  decide +kernel
def t152910 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t152910_ok : checkTreeNode 11 72 12 [1,0,2,5,8,0,4,10,6,3] [11] [] t152910 = true := by
  decide +kernel
def t114883 : CertTree := (.advance 2 4 t152936)
theorem t114883_ok : checkTreeNode 11 72 11 [1,0,2,9,7,6,4,0,5,3] [] [] t114883 = true := by
  dsimp only [t114883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152936_ok]
  decide +kernel
def t114882 : CertTree := (.branch false t152932 [(1,t152933),(4,t152934),(7,t152935)])
theorem t114882_ok : checkTreeNode 11 72 11 [1,0,2,7,0,6,4,0,5,3] [] [] t114882 = true := by
  dsimp only [t114882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152932_ok,t152933_ok,t152934_ok,t152935_ok]
  decide +kernel
def t114881 : CertTree := (.conflictDup 2 5 7 9)
theorem t114881_ok : checkTreeNode 11 72 11 [1,0,2,7,6,0,4,10,5,3] [] [] t114881 = true := by
  decide +kernel
def t114880 : CertTree := (.dual 10001 [(417,p 0x54a41c520c2105162882),(833,p 0x2a520e2106162882)] [])
theorem t114880_ok : checkTreeNode 11 72 11 [1,0,2,7,6,10,4,0,5,3] [] [] t114880 = true := by
  decide +kernel
def t114879 : CertTree := (.conflictDup 0 3 3 5)
theorem t114879_ok : checkTreeNode 11 72 11 [1,10,2,7,6,0,4,0,5,3] [] [] t114879 = true := by
  decide +kernel
def t114878 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t114878_ok : checkTreeNode 11 72 11 [1,0,2,7,6,0,4,0,5,3] [10] [] t114878 = true := by
  decide +kernel
def t114877 : CertTree := (.dual 10003 [(1429,p 0x1e314818a3122082),(357,p 0xe1882)] [])
theorem t114877_ok : checkTreeNode 11 72 11 [1,0,2,6,0,7,4,5,10,3] [] [] t114877 = true := by
  decide +kernel
def t114876 : CertTree := (.conflictDup 3 5 5 8)
theorem t114876_ok : checkTreeNode 11 72 11 [1,0,2,6,10,7,4,5,0,3] [] [] t114876 = true := by
  decide +kernel
def t114875 : CertTree := (.conflictDup 0 2 5 7)
theorem t114875_ok : checkTreeNode 11 72 11 [1,10,2,6,0,7,4,5,0,3] [] [] t114875 = true := by
  decide +kernel
def t114874 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t114874_ok : checkTreeNode 11 72 11 [1,0,2,6,0,7,4,5,0,3] [10] [] t114874 = true := by
  decide +kernel
def t114873 : CertTree := (.conflictDup 3 5 8 10)
theorem t114873_ok : checkTreeNode 11 72 11 [1,0,2,6,7,0,4,5,10,3] [] [] t114873 = true := by
  decide +kernel
def t114872 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t114872_ok : checkTreeNode 11 72 11 [1,0,2,6,7,10,4,5,0,3] [] [] t114872 = true := by
  decide +kernel
def t114871 : CertTree := (.conflictDup 0 3 3 5)
theorem t114871_ok : checkTreeNode 11 72 11 [1,10,2,6,7,0,4,5,0,3] [] [] t114871 = true := by
  decide +kernel
def t114870 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t114870_ok : checkTreeNode 11 72 11 [1,0,2,6,7,0,4,5,0,3] [10] [] t114870 = true := by
  decide +kernel
def t114869 : CertTree := (.branch false t152928 [(1,t152929),(4,t152930),(7,t152931)])
theorem t114869_ok : checkTreeNode 11 72 11 [1,0,2,6,0,5,4,0,7,3] [] [] t114869 = true := by
  dsimp only [t114869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152928_ok,t152929_ok,t152930_ok,t152931_ok]
  decide +kernel
def t114868 : CertTree := (.dual 10003 [(1429,p 0x1e314818a3122082),(357,p 0xe1882)] [])
theorem t114868_ok : checkTreeNode 11 72 11 [1,0,2,6,0,5,4,7,10,3] [] [] t114868 = true := by
  decide +kernel
def t114867 : CertTree := (.conflictDup 3 5 5 8)
theorem t114867_ok : checkTreeNode 11 72 11 [1,0,2,6,10,5,4,7,0,3] [] [] t114867 = true := by
  decide +kernel
def t114866 : CertTree := (.conflictDup 0 2 6 8)
theorem t114866_ok : checkTreeNode 11 72 11 [1,10,2,6,0,5,4,7,0,3] [] [] t114866 = true := by
  decide +kernel
def t114865 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t114865_ok : checkTreeNode 11 72 11 [1,0,2,6,0,5,4,7,0,3] [10] [] t114865 = true := by
  decide +kernel
def t114864 : CertTree := (.branch false t152924 [(3,t152925),(5,t152926),(7,t152927)])
theorem t114864_ok : checkTreeNode 11 72 11 [1,6,2,0,5,0,4,0,10,3] [] [] t114864 = true := by
  dsimp only [t114864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152924_ok,t152925_ok,t152926_ok,t152927_ok]
  decide +kernel
def t114863 : CertTree := (.branch false t152920 [(3,t152921),(5,t152922),(8,t152923)])
theorem t114863_ok : checkTreeNode 11 72 11 [1,6,2,0,5,0,4,10,0,3] [] [] t114863 = true := by
  dsimp only [t114863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152920_ok,t152921_ok,t152922_ok,t152923_ok]
  decide +kernel
def t114862 : CertTree := (.branch false t152916 [(3,t152917),(7,t152918),(8,t152919)])
theorem t114862_ok : checkTreeNode 11 72 11 [1,6,2,0,5,10,4,0,0,3] [] [] t114862 = true := by
  dsimp only [t114862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152916_ok,t152917_ok,t152918_ok,t152919_ok]
  decide +kernel
def t114861 : CertTree := (.dual 10000 [(3333,p 0x55121071e318a),(3334,p 0x264210)] [])
theorem t114861_ok : checkTreeNode 11 72 11 [1,6,2,10,5,0,4,0,0,3] [] [] t114861 = true := by
  decide +kernel
def t114860 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t114860_ok : checkTreeNode 11 72 11 [1,6,2,0,5,0,4,0,0,3] [10] [] t114860 = true := by
  decide +kernel
def t114859 : CertTree := (.conflictDup 5 7 7 9)
theorem t114859_ok : checkTreeNode 11 72 11 [1,0,2,5,0,10,4,8,6,3] [] [] t114859 = true := by
  decide +kernel
def t114858 : CertTree := (.conflictDup 2 5 7 10)
theorem t114858_ok : checkTreeNode 11 72 11 [1,0,2,5,10,0,4,8,6,3] [] [] t114858 = true := by
  decide +kernel
def t114857 : CertTree := (.conflictDup 1 4 7 10)
theorem t114857_ok : checkTreeNode 11 72 11 [1,10,2,5,0,0,4,8,6,3] [] [] t114857 = true := by
  decide +kernel
def t114856 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t114856_ok : checkTreeNode 11 72 11 [1,0,2,5,0,0,4,8,6,3] [10] [] t114856 = true := by
  decide +kernel
def t114855 : CertTree := (.branch false t152913 [(1,t152914),(4,t152915)])
theorem t114855_ok : checkTreeNode 11 72 11 [1,0,2,5,0,8,4,10,6,3] [] [] t114855 = true := by
  dsimp only [t114855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152913_ok,t152914_ok,t152915_ok]
  decide +kernel
def t114854 : CertTree := (.dual 9998 [(385,p 0x2a520e2506162882),(1153,p 0x2a4a0e2106122082)] [])
theorem t114854_ok : checkTreeNode 11 72 11 [1,0,2,5,10,8,4,0,6,3] [] [] t114854 = true := by
  decide +kernel
def t114853 : CertTree := (.conflictDup 1 3 5 7)
theorem t114853_ok : checkTreeNode 11 72 11 [1,10,2,5,0,8,4,0,6,3] [] [] t114853 = true := by
  decide +kernel
def t114852 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t114852_ok : checkTreeNode 11 72 11 [1,0,2,5,0,8,4,0,6,3] [10] [] t114852 = true := by
  decide +kernel
def t114851 : CertTree := (.branch false t152910 [(1,t152911),(5,t152912)])
theorem t114851_ok : checkTreeNode 11 72 11 [1,0,2,5,8,0,4,10,6,3] [] [] t114851 = true := by
  dsimp only [t114851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152910_ok,t152911_ok,t152912_ok]
  decide +kernel
def t114850 : CertTree := (.dual 8 [(1,p 0x2a520e2106162882)] [])
theorem t114850_ok : checkTreeNode 11 72 11 [1,0,2,5,8,10,4,0,6,3] [] [] t114850 = true := by
  decide +kernel
def t114849 : CertTree := (.conflictDup 0 3 3 5)
theorem t114849_ok : checkTreeNode 11 72 11 [1,10,2,5,8,0,4,0,6,3] [] [] t114849 = true := by
  decide +kernel
def t114848 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t114848_ok : checkTreeNode 11 72 11 [1,0,2,5,8,0,4,0,6,3] [10] [] t114848 = true := by
  decide +kernel
def t76168 : CertTree := (.conflictDup 4 7 7 10)
theorem t76168_ok : checkTreeNode 11 72 10 [1,0,2,0,7,6,4,9,5,3] [] [] t76168 = true := by
  decide +kernel
def t76167 : CertTree := (.advance 5 7 t114883)
theorem t76167_ok : checkTreeNode 11 72 10 [1,0,2,9,7,6,4,0,5,3] [] [] t76167 = true := by
  dsimp only [t76167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114883_ok]
  decide +kernel
def t76166 : CertTree := (.conflictDup 0 2 5 7)
theorem t76166_ok : checkTreeNode 11 72 10 [1,9,2,0,7,6,4,0,5,3] [] [] t76166 = true := by
  decide +kernel
def t76165 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t76165_ok : checkTreeNode 11 72 10 [1,0,2,0,7,6,4,0,5,3] [9] [] t76165 = true := by
  decide +kernel
def t76164 : CertTree := (.advance 5 7 t114882)
theorem t76164_ok : checkTreeNode 11 72 10 [1,0,2,7,0,6,4,0,5,3] [] [] t76164 = true := by
  dsimp only [t76164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114882_ok]
  decide +kernel
def t76163 : CertTree := (.conflictDup 4 7 7 10)
theorem t76163_ok : checkTreeNode 11 72 10 [1,0,2,0,6,7,4,9,5,3] [] [] t76163 = true := by
  decide +kernel
def t76162 : CertTree := (.conflictDup 2 4 5 7)
theorem t76162_ok : checkTreeNode 11 72 10 [1,0,2,9,6,7,4,0,5,3] [] [] t76162 = true := by
  decide +kernel
def t76161 : CertTree := (.conflictDup 1 3 5 7)
theorem t76161_ok : checkTreeNode 11 72 10 [1,9,2,0,6,7,4,0,5,3] [] [] t76161 = true := by
  decide +kernel
def t76160 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t76160_ok : checkTreeNode 11 72 10 [1,0,2,0,6,7,4,0,5,3] [9] [] t76160 = true := by
  decide +kernel
def t76159 : CertTree := (.branch false t114878 [(1,t114879),(5,t114880),(7,t114881)])
theorem t76159_ok : checkTreeNode 11 72 10 [1,0,2,7,6,0,4,0,5,3] [] [] t76159 = true := by
  dsimp only [t76159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114878_ok,t114879_ok,t114880_ok,t114881_ok]
  decide +kernel
def t76158 : CertTree := (.branch false t114874 [(1,t114875),(4,t114876),(8,t114877)])
theorem t76158_ok : checkTreeNode 11 72 10 [1,0,2,6,0,7,4,5,0,3] [] [] t76158 = true := by
  dsimp only [t76158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114874_ok,t114875_ok,t114876_ok,t114877_ok]
  decide +kernel
def t76157 : CertTree := (.branch false t114870 [(1,t114871),(5,t114872),(8,t114873)])
theorem t76157_ok : checkTreeNode 11 72 10 [1,0,2,6,7,0,4,5,0,3] [] [] t76157 = true := by
  dsimp only [t76157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114870_ok,t114871_ok,t114872_ok,t114873_ok]
  decide +kernel
def t76156 : CertTree := (.advance 8 10 t114869)
theorem t76156_ok : checkTreeNode 11 72 10 [1,0,2,6,0,5,4,0,7,3] [] [] t76156 = true := by
  dsimp only [t76156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114869_ok]
  decide +kernel
def t76155 : CertTree := (.branch false t114865 [(1,t114866),(4,t114867),(8,t114868)])
theorem t76155_ok : checkTreeNode 11 72 10 [1,0,2,6,0,5,4,7,0,3] [] [] t76155 = true := by
  dsimp only [t76155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114865_ok,t114866_ok,t114867_ok,t114868_ok]
  decide +kernel
def t76154 : CertTree := (.conflictDup 2 5 6 8)
theorem t76154_ok : checkTreeNode 11 72 10 [1,0,2,6,5,0,4,9,7,3] [] [] t76154 = true := by
  decide +kernel
def t76153 : CertTree := (.conflictDup 2 5 5 7)
theorem t76153_ok : checkTreeNode 11 72 10 [1,0,2,6,5,9,4,0,7,3] [] [] t76153 = true := by
  decide +kernel
def t76152 : CertTree := (.conflictDup 0 2 8 10)
theorem t76152_ok : checkTreeNode 11 72 10 [1,9,2,6,5,0,4,0,7,3] [] [] t76152 = true := by
  decide +kernel
def t76151 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t76151_ok : checkTreeNode 11 72 10 [1,0,2,6,5,0,4,0,7,3] [9] [] t76151 = true := by
  decide +kernel
def t76150 : CertTree := (.branch false t114860 [(3,t114861),(5,t114862),(7,t114863),(8,t114864)])
theorem t76150_ok : checkTreeNode 11 72 10 [1,6,2,0,5,0,4,0,0,3] [] [] t76150 = true := by
  dsimp only [t76150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114860_ok,t114861_ok,t114862_ok,t114863_ok,t114864_ok]
  decide +kernel
def t76149 : CertTree := (.branch false t114856 [(1,t114857),(4,t114858),(5,t114859)])
theorem t76149_ok : checkTreeNode 11 72 10 [1,0,2,5,0,0,4,8,6,3] [] [] t76149 = true := by
  dsimp only [t76149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114856_ok,t114857_ok,t114858_ok,t114859_ok]
  decide +kernel
def t76148 : CertTree := (.branch false t114852 [(1,t114853),(4,t114854),(7,t114855)])
theorem t76148_ok : checkTreeNode 11 72 10 [1,0,2,5,0,8,4,0,6,3] [] [] t76148 = true := by
  dsimp only [t76148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114852_ok,t114853_ok,t114854_ok,t114855_ok]
  decide +kernel
def t76147 : CertTree := (.branch false t114848 [(1,t114849),(5,t114850),(7,t114851)])
theorem t76147_ok : checkTreeNode 11 72 10 [1,0,2,5,8,0,4,0,6,3] [] [] t76147 = true := by
  dsimp only [t76147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114848_ok,t114849_ok,t114850_ok,t114851_ok]
  decide +kernel
def t76146 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t76146_ok : checkTreeNode 11 72 10 [1,0,2,5,0,9,4,6,8,3] [] [] t76146 = true := by
  decide +kernel
def t76145 : CertTree := (.conflictDup 3 5 7 9)
theorem t76145_ok : checkTreeNode 11 72 10 [1,0,2,5,9,0,4,6,8,3] [] [] t76145 = true := by
  decide +kernel
def t76144 : CertTree := (.conflictDup 1 3 8 10)
theorem t76144_ok : checkTreeNode 11 72 10 [1,9,2,5,0,0,4,6,8,3] [] [] t76144 = true := by
  decide +kernel
def t76143 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t76143_ok : checkTreeNode 11 72 10 [1,0,2,5,0,0,4,6,8,3] [9] [] t76143 = true := by
  decide +kernel
def t76142 : CertTree := (.conflictDup 5 7 8 10)
theorem t76142_ok : checkTreeNode 11 72 10 [1,0,2,5,0,8,4,6,9,3] [] [] t76142 = true := by
  decide +kernel
def t76141 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t76141_ok : checkTreeNode 11 72 10 [1,0,2,5,9,8,4,6,0,3] [] [] t76141 = true := by
  decide +kernel
def t76140 : CertTree := (.conflictDup 0 2 6 8)
theorem t76140_ok : checkTreeNode 11 72 10 [1,9,2,5,0,8,4,6,0,3] [] [] t76140 = true := by
  decide +kernel
def t76139 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t76139_ok : checkTreeNode 11 72 10 [1,0,2,5,0,8,4,6,0,3] [9] [] t76139 = true := by
  decide +kernel
def t76138 : CertTree := (.conflictDup 2 5 7 9)
theorem t76138_ok : checkTreeNode 11 72 10 [1,0,2,5,8,0,4,6,9,3] [] [] t76138 = true := by
  decide +kernel
def t76137 : CertTree := (.conflictDup 3 5 5 7)
theorem t76137_ok : checkTreeNode 11 72 10 [1,0,2,5,8,9,4,6,0,3] [] [] t76137 = true := by
  decide +kernel
def t76136 : CertTree := (.conflictDup 0 2 6 8)
theorem t76136_ok : checkTreeNode 11 72 10 [1,9,2,5,8,0,4,6,0,3] [] [] t76136 = true := by
  decide +kernel
def t76135 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t76135_ok : checkTreeNode 11 72 10 [1,0,2,5,8,0,4,6,0,3] [9] [] t76135 = true := by
  decide +kernel
def t76134 : CertTree := (.dual 10002 [(1111,p 0x1e314818a3122082),(556,p 0x1a294814a3122082)] [])
theorem t76134_ok : checkTreeNode 11 72 10 [1,0,2,5,0,6,4,9,8,3] [] [] t76134 = true := by
  decide +kernel
def t76133 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t76133_ok : checkTreeNode 11 72 10 [1,0,2,5,9,6,4,0,8,3] [] [] t76133 = true := by
  decide +kernel
def t76132 : CertTree := (.conflictDup 1 3 8 10)
theorem t76132_ok : checkTreeNode 11 72 10 [1,9,2,5,0,6,4,0,8,3] [] [] t76132 = true := by
  decide +kernel
def t76131 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t76131_ok : checkTreeNode 11 72 10 [1,0,2,5,0,6,4,0,8,3] [9] [] t76131 = true := by
  decide +kernel
def t76130 : CertTree := (.conflictDup 6 8 8 10)
theorem t76130_ok : checkTreeNode 11 72 10 [1,0,2,5,0,6,4,8,9,3] [] [] t76130 = true := by
  decide +kernel
def t76129 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t76129_ok : checkTreeNode 11 72 10 [1,0,2,5,9,6,4,8,0,3] [] [] t76129 = true := by
  decide +kernel
def t76128 : CertTree := (.conflictDup 0 3 6 8)
theorem t76128_ok : checkTreeNode 11 72 10 [1,9,2,5,0,6,4,8,0,3] [] [] t76128 = true := by
  decide +kernel
def t76127 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t76127_ok : checkTreeNode 11 72 10 [1,0,2,5,0,6,4,8,0,3] [9] [] t76127 = true := by
  decide +kernel
def t43231 : CertTree := (.branch false t76165 [(1,t76166),(3,t76167),(7,t76168)])
theorem t43231_ok : checkTreeNode 11 72 9 [1,0,2,0,7,6,4,0,5,3] [] [] t43231 = true := by
  dsimp only [t43231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76165_ok,t76166_ok,t76167_ok,t76168_ok]
  decide +kernel
def t43230 : CertTree := (.advance 2 4 t76164)
theorem t43230_ok : checkTreeNode 11 72 9 [1,0,2,7,0,6,4,0,5,3] [] [] t43230 = true := by
  dsimp only [t43230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76164_ok]
  decide +kernel
def t43229 : CertTree := (.branch false t76160 [(1,t76161),(3,t76162),(7,t76163)])
theorem t43229_ok : checkTreeNode 11 72 9 [1,0,2,0,6,7,4,0,5,3] [] [] t43229 = true := by
  dsimp only [t43229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76160_ok,t76161_ok,t76162_ok,t76163_ok]
  decide +kernel
def t43228 : CertTree := (.advance 2 4 t76159)
theorem t43228_ok : checkTreeNode 11 72 9 [1,0,2,7,6,0,4,0,5,3] [] [] t43228 = true := by
  dsimp only [t43228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76159_ok]
  decide +kernel
def t43227 : CertTree := (.conflictDup 4 6 7 9)
theorem t43227_ok : checkTreeNode 11 72 9 [1,0,2,0,7,6,4,5,8,3] [] [] t43227 = true := by
  decide +kernel
def t43226 : CertTree := (.conflictDup 3 5 5 8)
theorem t43226_ok : checkTreeNode 11 72 9 [1,0,2,8,7,6,4,5,0,3] [] [] t43226 = true := by
  decide +kernel
def t43225 : CertTree := (.conflictDup 0 2 6 8)
theorem t43225_ok : checkTreeNode 11 72 9 [1,8,2,0,7,6,4,5,0,3] [] [] t43225 = true := by
  decide +kernel
def t43224 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43224_ok : checkTreeNode 11 72 9 [1,0,2,0,7,6,4,5,0,3] [8] [] t43224 = true := by
  decide +kernel
def t43223 : CertTree := (.conflictDup 5 7 8 10)
theorem t43223_ok : checkTreeNode 11 72 9 [1,0,2,0,6,7,4,5,8,3] [] [] t43223 = true := by
  decide +kernel
def t43222 : CertTree := (.conflictDup 2 5 5 8)
theorem t43222_ok : checkTreeNode 11 72 9 [1,0,2,8,6,7,4,5,0,3] [] [] t43222 = true := by
  decide +kernel
def t43221 : CertTree := (.conflictDup 0 2 6 8)
theorem t43221_ok : checkTreeNode 11 72 9 [1,8,2,0,6,7,4,5,0,3] [] [] t43221 = true := by
  decide +kernel
def t43220 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43220_ok : checkTreeNode 11 72 9 [1,0,2,0,6,7,4,5,0,3] [8] [] t43220 = true := by
  decide +kernel
def t43219 : CertTree := (.advance 6 8 t76158)
theorem t43219_ok : checkTreeNode 11 72 9 [1,0,2,6,0,7,4,5,0,3] [] [] t43219 = true := by
  dsimp only [t43219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76158_ok]
  decide +kernel
def t43218 : CertTree := (.advance 6 8 t76157)
theorem t43218_ok : checkTreeNode 11 72 9 [1,0,2,6,7,0,4,5,0,3] [] [] t43218 = true := by
  dsimp only [t43218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76157_ok]
  decide +kernel
def t43217 : CertTree := (.conflictDup 4 7 7 9)
theorem t43217_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,4,8,7,3] [] [] t43217 = true := by
  decide +kernel
def t43216 : CertTree := (.conflictDup 2 4 8 10)
theorem t43216_ok : checkTreeNode 11 72 9 [1,0,2,8,6,5,4,0,7,3] [] [] t43216 = true := by
  decide +kernel
def t43215 : CertTree := (.conflictDup 1 3 8 10)
theorem t43215_ok : checkTreeNode 11 72 9 [1,8,2,0,6,5,4,0,7,3] [] [] t43215 = true := by
  decide +kernel
def t43214 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t43214_ok : checkTreeNode 11 72 9 [1,0,2,0,6,5,4,0,7,3] [8] [] t43214 = true := by
  decide +kernel
def t43213 : CertTree := (.advance 5 7 t76156)
theorem t43213_ok : checkTreeNode 11 72 9 [1,0,2,6,0,5,4,0,7,3] [] [] t43213 = true := by
  dsimp only [t43213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76156_ok]
  decide +kernel
def t43212 : CertTree := (.advance 5 7 t76155)
theorem t43212_ok : checkTreeNode 11 72 9 [1,0,2,6,0,5,4,7,0,3] [] [] t43212 = true := by
  dsimp only [t43212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76155_ok]
  decide +kernel
def t43211 : CertTree := (.conflictDup 4 6 6 8)
theorem t43211_ok : checkTreeNode 11 72 9 [1,0,2,0,5,7,4,8,6,3] [] [] t43211 = true := by
  decide +kernel
def t43210 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t43210_ok : checkTreeNode 11 72 9 [1,0,2,8,5,7,4,0,6,3] [] [] t43210 = true := by
  decide +kernel
def t43209 : CertTree := (.conflictDup 0 2 8 10)
theorem t43209_ok : checkTreeNode 11 72 9 [1,8,2,0,5,7,4,0,6,3] [] [] t43209 = true := by
  decide +kernel
def t43208 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t43208_ok : checkTreeNode 11 72 9 [1,0,2,0,5,7,4,0,6,3] [8] [] t43208 = true := by
  decide +kernel
def t43207 : CertTree := (.conflictDup 5 7 8 10)
theorem t43207_ok : checkTreeNode 11 72 9 [1,0,2,0,5,7,4,6,8,3] [] [] t43207 = true := by
  decide +kernel
def t43206 : CertTree := (.conflictDup 2 4 6 8)
theorem t43206_ok : checkTreeNode 11 72 9 [1,0,2,8,5,7,4,6,0,3] [] [] t43206 = true := by
  decide +kernel
def t43205 : CertTree := (.conflictDup 1 3 6 8)
theorem t43205_ok : checkTreeNode 11 72 9 [1,8,2,0,5,7,4,6,0,3] [] [] t43205 = true := by
  decide +kernel
def t43204 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t43204_ok : checkTreeNode 11 72 9 [1,0,2,0,5,7,4,6,0,3] [8] [] t43204 = true := by
  decide +kernel
def t43203 : CertTree := (.conflictDup 2 5 7 9)
theorem t43203_ok : checkTreeNode 11 72 9 [1,0,2,7,5,0,4,6,8,3] [] [] t43203 = true := by
  decide +kernel
def t43202 : CertTree := (.conflictDup 3 5 5 7)
theorem t43202_ok : checkTreeNode 11 72 9 [1,0,2,7,5,8,4,6,0,3] [] [] t43202 = true := by
  decide +kernel
def t43201 : CertTree := (.conflictDup 1 3 6 8)
theorem t43201_ok : checkTreeNode 11 72 9 [1,8,2,7,5,0,4,6,0,3] [] [] t43201 = true := by
  decide +kernel
def t43200 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t43200_ok : checkTreeNode 11 72 9 [1,0,2,7,5,0,4,6,0,3] [8] [] t43200 = true := by
  decide +kernel
def t43199 : CertTree := (.branch false t76151 [(1,t76152),(5,t76153),(7,t76154)])
theorem t43199_ok : checkTreeNode 11 72 9 [1,0,2,6,5,0,4,0,7,3] [] [] t43199 = true := by
  dsimp only [t43199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76151_ok,t76152_ok,t76153_ok,t76154_ok]
  decide +kernel
def t43198 : CertTree := (.advance 0 3 t76150)
theorem t43198_ok : checkTreeNode 11 72 9 [1,6,2,0,5,0,4,0,0,3] [] [] t43198 = true := by
  dsimp only [t43198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76150_ok]
  decide +kernel
def t43197 : CertTree := (.advance 8 10 t76149)
theorem t43197_ok : checkTreeNode 11 72 9 [1,0,2,5,0,0,4,8,6,3] [] [] t43197 = true := by
  dsimp only [t43197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76149_ok]
  decide +kernel
def t43196 : CertTree := (.advance 8 10 t76148)
theorem t43196_ok : checkTreeNode 11 72 9 [1,0,2,5,0,8,4,0,6,3] [] [] t43196 = true := by
  dsimp only [t43196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76148_ok]
  decide +kernel
def t43195 : CertTree := (.advance 8 10 t76147)
theorem t43195_ok : checkTreeNode 11 72 9 [1,0,2,5,8,0,4,0,6,3] [] [] t43195 = true := by
  dsimp only [t43195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76147_ok]
  decide +kernel
def t43194 : CertTree := (.conflictDup 0 2 8 10)
theorem t43194_ok : checkTreeNode 11 72 9 [1,8,2,5,0,0,4,0,6,3] [] [] t43194 = true := by
  decide +kernel
def t43193 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t43193_ok : checkTreeNode 11 72 9 [1,0,2,5,0,0,4,0,6,3] [8] [] t43193 = true := by
  decide +kernel
def t43192 : CertTree := (.branch false t76143 [(1,t76144),(4,t76145),(5,t76146)])
theorem t43192_ok : checkTreeNode 11 72 9 [1,0,2,5,0,0,4,6,8,3] [] [] t43192 = true := by
  dsimp only [t43192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76143_ok,t76144_ok,t76145_ok,t76146_ok]
  decide +kernel
def t43191 : CertTree := (.branch false t76139 [(1,t76140),(4,t76141),(8,t76142)])
theorem t43191_ok : checkTreeNode 11 72 9 [1,0,2,5,0,8,4,6,0,3] [] [] t43191 = true := by
  dsimp only [t43191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76139_ok,t76140_ok,t76141_ok,t76142_ok]
  decide +kernel
def t43190 : CertTree := (.branch false t76135 [(1,t76136),(5,t76137),(8,t76138)])
theorem t43190_ok : checkTreeNode 11 72 9 [1,0,2,5,8,0,4,6,0,3] [] [] t43190 = true := by
  dsimp only [t43190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76135_ok,t76136_ok,t76137_ok,t76138_ok]
  decide +kernel
def t43189 : CertTree := (.conflictDup 1 3 6 8)
theorem t43189_ok : checkTreeNode 11 72 9 [1,8,2,5,0,0,4,6,0,3] [] [] t43189 = true := by
  decide +kernel
def t43188 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t43188_ok : checkTreeNode 11 72 9 [1,0,2,5,0,0,4,6,0,3] [8] [] t43188 = true := by
  decide +kernel
def t43187 : CertTree := (.branch false t76131 [(1,t76132),(4,t76133),(7,t76134)])
theorem t43187_ok : checkTreeNode 11 72 9 [1,0,2,5,0,6,4,0,8,3] [] [] t43187 = true := by
  dsimp only [t43187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76131_ok,t76132_ok,t76133_ok,t76134_ok]
  decide +kernel
def t43186 : CertTree := (.branch false t76127 [(1,t76128),(4,t76129),(8,t76130)])
theorem t43186_ok : checkTreeNode 11 72 9 [1,0,2,5,0,6,4,8,0,3] [] [] t43186 = true := by
  dsimp only [t43186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76127_ok,t76128_ok,t76129_ok,t76130_ok]
  decide +kernel
def t43185 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t43185_ok : checkTreeNode 11 72 9 [1,0,2,5,8,6,4,0,0,3] [] [] t43185 = true := by
  decide +kernel
def t43184 : CertTree := (.conflictDup 1 3 5 7)
theorem t43184_ok : checkTreeNode 11 72 9 [1,8,2,5,0,6,4,0,0,3] [] [] t43184 = true := by
  decide +kernel
def t43183 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t43183_ok : checkTreeNode 11 72 9 [1,0,2,5,0,6,4,0,0,3] [8] [] t43183 = true := by
  decide +kernel
def t21066 : CertTree := (.dual 10002 [(417,p 0x34d1883122082),(1458,p 0x34b14830e1882),(417,p 0x34910830e1882),(833,p 0x294a)] [])
theorem t21066_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,4,7,5,3] [] [] t21066 = true := by
  decide +kernel
def t21065 : CertTree := (.advance 8 10 t43231)
theorem t21065_ok : checkTreeNode 11 72 8 [1,0,2,0,7,6,4,0,5,3] [] [] t21065 = true := by
  dsimp only [t21065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43231_ok]
  decide +kernel
def t21064 : CertTree := (.advance 8 10 t43230)
theorem t21064_ok : checkTreeNode 11 72 8 [1,0,2,7,0,6,4,0,5,3] [] [] t21064 = true := by
  dsimp only [t21064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43230_ok]
  decide +kernel
def t21063 : CertTree := (.conflictDup 0 2 8 10)
theorem t21063_ok : checkTreeNode 11 72 8 [1,7,2,0,0,6,4,0,5,3] [] [] t21063 = true := by
  decide +kernel
def t21062 : CertTree := (.dual 8 [(1,p 0x54a41c420c3cd1483122082),(1,p 0x10840d10840a1082)] [])
theorem t21062_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,4,0,5,3] [7] [] t21062 = true := by
  decide +kernel
def t21061 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t21061_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,4,7,5,3] [] [] t21061 = true := by
  decide +kernel
def t21060 : CertTree := (.advance 8 10 t43229)
theorem t21060_ok : checkTreeNode 11 72 8 [1,0,2,0,6,7,4,0,5,3] [] [] t21060 = true := by
  dsimp only [t21060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43229_ok]
  decide +kernel
def t21059 : CertTree := (.advance 8 10 t43228)
theorem t21059_ok : checkTreeNode 11 72 8 [1,0,2,7,6,0,4,0,5,3] [] [] t21059 = true := by
  dsimp only [t21059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43228_ok]
  decide +kernel
def t21058 : CertTree := (.conflictDup 0 2 8 10)
theorem t21058_ok : checkTreeNode 11 72 8 [1,7,2,0,6,0,4,0,5,3] [] [] t21058 = true := by
  decide +kernel
def t21057 : CertTree := (.dual 9998 [(217,p 0x54a41c990628f1883162882),(1087,p 0x54a41c88e628d1483122082),(435,p 0x10840f18c50e1882)] [])
theorem t21057_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,4,0,5,3] [7] [] t21057 = true := by
  decide +kernel
def t21056 : CertTree := (.conflictDup 5 7 8 10)
theorem t21056_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,4,5,7,3] [] [] t21056 = true := by
  decide +kernel
def t21055 : CertTree := (.branch false t43224 [(1,t43225),(3,t43226),(8,t43227)])
theorem t21055_ok : checkTreeNode 11 72 8 [1,0,2,0,7,6,4,5,0,3] [] [] t21055 = true := by
  dsimp only [t21055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43224_ok,t43225_ok,t43226_ok,t43227_ok]
  decide +kernel
def t21054 : CertTree := (.conflictDup 2 4 6 8)
theorem t21054_ok : checkTreeNode 11 72 8 [1,0,2,7,0,6,4,5,0,3] [] [] t21054 = true := by
  decide +kernel
def t21053 : CertTree := (.conflictDup 1 3 6 8)
theorem t21053_ok : checkTreeNode 11 72 8 [1,7,2,0,0,6,4,5,0,3] [] [] t21053 = true := by
  decide +kernel
def t21052 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t21052_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,4,5,0,3] [7] [] t21052 = true := by
  decide +kernel
def t21051 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t21051_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,4,5,7,3] [] [] t21051 = true := by
  decide +kernel
def t21050 : CertTree := (.branch false t43220 [(1,t43221),(3,t43222),(8,t43223)])
theorem t21050_ok : checkTreeNode 11 72 8 [1,0,2,0,6,7,4,5,0,3] [] [] t21050 = true := by
  dsimp only [t21050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43220_ok,t43221_ok,t43222_ok,t43223_ok]
  decide +kernel
def t21049 : CertTree := (.conflictDup 2 4 6 8)
theorem t21049_ok : checkTreeNode 11 72 8 [1,0,2,7,6,0,4,5,0,3] [] [] t21049 = true := by
  decide +kernel
def t21048 : CertTree := (.conflictDup 1 3 6 8)
theorem t21048_ok : checkTreeNode 11 72 8 [1,7,2,0,6,0,4,5,0,3] [] [] t21048 = true := by
  decide +kernel
def t21047 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t21047_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,4,5,0,3] [7] [] t21047 = true := by
  decide +kernel
def t21046 : CertTree := (.dual 4 [(1,p 0x89a294814a30e1882)] [])
theorem t21046_ok : checkTreeNode 11 72 8 [1,0,2,6,0,0,4,5,7,3] [] [] t21046 = true := by
  decide +kernel
def t21045 : CertTree := (.advance 2 4 t43219)
theorem t21045_ok : checkTreeNode 11 72 8 [1,0,2,6,0,7,4,5,0,3] [] [] t21045 = true := by
  dsimp only [t21045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43219_ok]
  decide +kernel
def t21044 : CertTree := (.advance 2 4 t43218)
theorem t21044_ok : checkTreeNode 11 72 8 [1,0,2,6,7,0,4,5,0,3] [] [] t21044 = true := by
  dsimp only [t21044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43218_ok]
  decide +kernel
def t21043 : CertTree := (.conflictDup 1 3 6 8)
theorem t21043_ok : checkTreeNode 11 72 8 [1,7,2,6,0,0,4,5,0,3] [] [] t21043 = true := by
  decide +kernel
def t21042 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t21042_ok : checkTreeNode 11 72 8 [1,0,2,6,0,0,4,5,0,3] [7] [] t21042 = true := by
  decide +kernel
def t21041 : CertTree := (.conflictDup 6 8 8 10)
theorem t21041_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,4,6,7,3] [] [] t21041 = true := by
  decide +kernel
def t21040 : CertTree := (.dual 10004 [(455,p 0x2a5250292714930f1c83122082),(909,p 0x15292812938b14830e1882),(909,p 0x14948910830e1882)] [])
theorem t21040_ok : checkTreeNode 11 72 8 [1,0,2,0,7,5,4,6,0,3] [] [] t21040 = true := by
  decide +kernel
def t21039 : CertTree := (.conflictDup 2 4 5 7)
theorem t21039_ok : checkTreeNode 11 72 8 [1,0,2,7,0,5,4,6,0,3] [] [] t21039 = true := by
  decide +kernel
def t21038 : CertTree := (.conflictDup 0 3 6 8)
theorem t21038_ok : checkTreeNode 11 72 8 [1,7,2,0,0,5,4,6,0,3] [] [] t21038 = true := by
  decide +kernel
def t21037 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t21037_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,4,6,0,3] [7] [] t21037 = true := by
  decide +kernel
def t21036 : CertTree := (.branch false t43214 [(1,t43215),(3,t43216),(7,t43217)])
theorem t21036_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,4,0,7,3] [] [] t21036 = true := by
  dsimp only [t21036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43214_ok,t43215_ok,t43216_ok,t43217_ok]
  decide +kernel
def t21035 : CertTree := (.conflictDup 4 6 6 8)
theorem t21035_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,4,7,0,3] [] [] t21035 = true := by
  decide +kernel
def t21034 : CertTree := (.conflictDup 2 4 5 7)
theorem t21034_ok : checkTreeNode 11 72 8 [1,0,2,7,6,5,4,0,0,3] [] [] t21034 = true := by
  decide +kernel
def t21033 : CertTree := (.conflictDup 1 3 5 7)
theorem t21033_ok : checkTreeNode 11 72 8 [1,7,2,0,6,5,4,0,0,3] [] [] t21033 = true := by
  decide +kernel
def t21032 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t21032_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,4,0,0,3] [7] [] t21032 = true := by
  decide +kernel
def t21031 : CertTree := (.advance 2 4 t43213)
theorem t21031_ok : checkTreeNode 11 72 8 [1,0,2,6,0,5,4,0,7,3] [] [] t21031 = true := by
  dsimp only [t21031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43213_ok]
  decide +kernel
def t21030 : CertTree := (.advance 2 4 t43212)
theorem t21030_ok : checkTreeNode 11 72 8 [1,0,2,6,0,5,4,7,0,3] [] [] t21030 = true := by
  dsimp only [t21030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43212_ok]
  decide +kernel
def t21029 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t21029_ok : checkTreeNode 11 72 8 [1,0,2,6,7,5,4,0,0,3] [] [] t21029 = true := by
  decide +kernel
def t21028 : CertTree := (.conflictDup 1 3 5 7)
theorem t21028_ok : checkTreeNode 11 72 8 [1,7,2,6,0,5,4,0,0,3] [] [] t21028 = true := by
  decide +kernel
def t21027 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t21027_ok : checkTreeNode 11 72 8 [1,0,2,6,0,5,4,0,0,3] [7] [] t21027 = true := by
  decide +kernel
def t21026 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t21026_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,4,7,6,3] [] [] t21026 = true := by
  decide +kernel
def t21025 : CertTree := (.branch false t43208 [(1,t43209),(3,t43210),(7,t43211)])
theorem t21025_ok : checkTreeNode 11 72 8 [1,0,2,0,5,7,4,0,6,3] [] [] t21025 = true := by
  dsimp only [t21025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43208_ok,t43209_ok,t43210_ok,t43211_ok]
  decide +kernel
def t21024 : CertTree := (.conflictDup 2 4 8 10)
theorem t21024_ok : checkTreeNode 11 72 8 [1,0,2,7,5,0,4,0,6,3] [] [] t21024 = true := by
  decide +kernel
def t21023 : CertTree := (.conflictDup 1 3 8 10)
theorem t21023_ok : checkTreeNode 11 72 8 [1,7,2,0,5,0,4,0,6,3] [] [] t21023 = true := by
  decide +kernel
def t21022 : CertTree := (.dual 9998 [(217,p 0x54a41c990628f1883162882),(1087,p 0x54a41c88e628d1483122082),(435,p 0x10840f18c50e1882)] [])
theorem t21022_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,4,0,6,3] [7] [] t21022 = true := by
  decide +kernel
def t21021 : CertTree := (.conflictDup 6 8 8 10)
theorem t21021_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,4,6,7,3] [] [] t21021 = true := by
  decide +kernel
def t21020 : CertTree := (.branch false t43204 [(1,t43205),(3,t43206),(8,t43207)])
theorem t21020_ok : checkTreeNode 11 72 8 [1,0,2,0,5,7,4,6,0,3] [] [] t21020 = true := by
  dsimp only [t21020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43204_ok,t43205_ok,t43206_ok,t43207_ok]
  decide +kernel
def t21019 : CertTree := (.branch false t43200 [(1,t43201),(5,t43202),(8,t43203)])
theorem t21019_ok : checkTreeNode 11 72 8 [1,0,2,7,5,0,4,6,0,3] [] [] t21019 = true := by
  dsimp only [t21019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43200_ok,t43201_ok,t43202_ok,t43203_ok]
  decide +kernel
def t21018 : CertTree := (.conflictDup 0 3 6 8)
theorem t21018_ok : checkTreeNode 11 72 8 [1,7,2,0,5,0,4,6,0,3] [] [] t21018 = true := by
  decide +kernel
def t21017 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t21017_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,4,6,0,3] [7] [] t21017 = true := by
  decide +kernel
def t21016 : CertTree := (.conflictDup 5 7 8 10)
theorem t21016_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,4,0,7,3] [] [] t21016 = true := by
  decide +kernel
def t21015 : CertTree := (.conflictDup 4 6 6 8)
theorem t21015_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,4,7,0,3] [] [] t21015 = true := by
  decide +kernel
def t21014 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t21014_ok : checkTreeNode 11 72 8 [1,0,2,7,5,6,4,0,0,3] [] [] t21014 = true := by
  decide +kernel
def t21013 : CertTree := (.conflictDup 0 3 5 7)
theorem t21013_ok : checkTreeNode 11 72 8 [1,7,2,0,5,6,4,0,0,3] [] [] t21013 = true := by
  decide +kernel
def t21012 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t21012_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,4,0,0,3] [7] [] t21012 = true := by
  decide +kernel
def t21011 : CertTree := (.advance 2 4 t43199)
theorem t21011_ok : checkTreeNode 11 72 8 [1,0,2,6,5,0,4,0,7,3] [] [] t21011 = true := by
  dsimp only [t21011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43199_ok]
  decide +kernel
def t21010 : CertTree := (.conflictDup 3 5 6 8)
theorem t21010_ok : checkTreeNode 11 72 8 [1,0,2,6,5,0,4,7,0,3] [] [] t21010 = true := by
  decide +kernel
def t21009 : CertTree := (.conflictDup 3 5 5 7)
theorem t21009_ok : checkTreeNode 11 72 8 [1,0,2,6,5,7,4,0,0,3] [] [] t21009 = true := by
  decide +kernel
def t21008 : CertTree := (.conflictDup 0 2 2 4)
theorem t21008_ok : checkTreeNode 11 72 8 [1,7,2,6,5,0,4,0,0,3] [] [] t21008 = true := by
  decide +kernel
def t21007 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398818c3162882),(2,p 0x555290722398a18c4122082),(2,p 0xa94840f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t21007_ok : checkTreeNode 11 72 8 [1,0,2,6,5,0,4,0,0,3] [7] [] t21007 = true := by
  decide +kernel
def t21006 : CertTree := (.advance 1 3 t43198)
theorem t21006_ok : checkTreeNode 11 72 8 [1,6,2,0,5,0,4,0,0,3] [] [] t21006 = true := by
  dsimp only [t21006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43198_ok]
  decide +kernel
def t21005 : CertTree := (.branch false t43193 [(1,t43194),(4,t43195),(5,t43196),(7,t43197)])
theorem t21005_ok : checkTreeNode 11 72 8 [1,0,2,5,0,0,4,0,6,3] [] [] t21005 = true := by
  dsimp only [t21005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43193_ok,t43194_ok,t43195_ok,t43196_ok,t43197_ok]
  decide +kernel
def t21004 : CertTree := (.branch false t43188 [(1,t43189),(4,t43190),(5,t43191),(8,t43192)])
theorem t21004_ok : checkTreeNode 11 72 8 [1,0,2,5,0,0,4,6,0,3] [] [] t21004 = true := by
  dsimp only [t21004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43188_ok,t43189_ok,t43190_ok,t43191_ok,t43192_ok]
  decide +kernel
def t21003 : CertTree := (.branch false t43183 [(1,t43184),(4,t43185),(7,t43186),(8,t43187)])
theorem t21003_ok : checkTreeNode 11 72 8 [1,0,2,5,0,6,4,0,0,3] [] [] t21003 = true := by
  dsimp only [t21003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43183_ok,t43184_ok,t43185_ok,t43186_ok,t43187_ok]
  decide +kernel
def t7780 : CertTree := (.dual 10001 [(1667,p 0x113cb14830e1882),(833,p 0xf2cb10830e1882)] [])
theorem t7780_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,4,6,5,3] [] [] t7780 = true := by
  decide +kernel
def t7779 : CertTree := (.branch false t21062 [(1,t21063),(3,t21064),(4,t21065),(7,t21066)])
theorem t7779_ok : checkTreeNode 11 72 7 [1,0,2,0,0,6,4,0,5,3] [] [] t7779 = true := by
  dsimp only [t7779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21062_ok,t21063_ok,t21064_ok,t21065_ok,t21066_ok]
  decide +kernel
def t7778 : CertTree := (.branch false t21057 [(1,t21058),(3,t21059),(5,t21060),(7,t21061)])
theorem t7778_ok : checkTreeNode 11 72 7 [1,0,2,0,6,0,4,0,5,3] [] [] t7778 = true := by
  dsimp only [t7778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21057_ok,t21058_ok,t21059_ok,t21060_ok,t21061_ok]
  decide +kernel
def t7777 : CertTree := (.conflictDup 2 4 8 10)
theorem t7777_ok : checkTreeNode 11 72 7 [1,0,2,6,0,0,4,0,5,3] [] [] t7777 = true := by
  decide +kernel
def t7776 : CertTree := (.conflictDup 1 3 8 10)
theorem t7776_ok : checkTreeNode 11 72 7 [1,6,2,0,0,0,4,0,5,3] [] [] t7776 = true := by
  decide +kernel
def t7775 : CertTree := (.dual 10001 [(1250,p 0xa9483913cd1483122082),(417,p 0x52103cd14840e1882),(416,p 0x34b10840a1082)] [])
theorem t7775_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,4,0,5,3] [6] [] t7775 = true := by
  decide +kernel
def t7774 : CertTree := (.conflictDup 6 8 8 10)
theorem t7774_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,4,5,6,3] [] [] t7774 = true := by
  decide +kernel
def t7773 : CertTree := (.branch false t21052 [(1,t21053),(3,t21054),(4,t21055),(8,t21056)])
theorem t7773_ok : checkTreeNode 11 72 7 [1,0,2,0,0,6,4,5,0,3] [] [] t7773 = true := by
  dsimp only [t7773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21052_ok,t21053_ok,t21054_ok,t21055_ok,t21056_ok]
  decide +kernel
def t7772 : CertTree := (.branch false t21047 [(1,t21048),(3,t21049),(5,t21050),(8,t21051)])
theorem t7772_ok : checkTreeNode 11 72 7 [1,0,2,0,6,0,4,5,0,3] [] [] t7772 = true := by
  dsimp only [t7772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21047_ok,t21048_ok,t21049_ok,t21050_ok,t21051_ok]
  decide +kernel
def t7771 : CertTree := (.branch false t21042 [(1,t21043),(4,t21044),(5,t21045),(8,t21046)])
theorem t7771_ok : checkTreeNode 11 72 7 [1,0,2,6,0,0,4,5,0,3] [] [] t7771 = true := by
  dsimp only [t7771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21042_ok,t21043_ok,t21044_ok,t21045_ok,t21046_ok]
  decide +kernel
def t7770 : CertTree := (.conflictDup 0 3 6 8)
theorem t7770_ok : checkTreeNode 11 72 7 [1,6,2,0,0,0,4,5,0,3] [] [] t7770 = true := by
  decide +kernel
def t7769 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t7769_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,4,5,0,3] [6] [] t7769 = true := by
  decide +kernel
def t7768 : CertTree := (.conflictDup 5 7 8 10)
theorem t7768_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,4,0,6,3] [] [] t7768 = true := by
  decide +kernel
def t7767 : CertTree := (.branch false t21037 [(1,t21038),(3,t21039),(4,t21040),(8,t21041)])
theorem t7767_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,4,6,0,3] [] [] t7767 = true := by
  dsimp only [t7767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21037_ok,t21038_ok,t21039_ok,t21040_ok,t21041_ok]
  decide +kernel
def t7766 : CertTree := (.branch false t21032 [(1,t21033),(3,t21034),(7,t21035),(8,t21036)])
theorem t7766_ok : checkTreeNode 11 72 7 [1,0,2,0,6,5,4,0,0,3] [] [] t7766 = true := by
  dsimp only [t7766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21032_ok,t21033_ok,t21034_ok,t21035_ok,t21036_ok]
  decide +kernel
def t7765 : CertTree := (.branch false t21027 [(1,t21028),(4,t21029),(7,t21030),(8,t21031)])
theorem t7765_ok : checkTreeNode 11 72 7 [1,0,2,6,0,5,4,0,0,3] [] [] t7765 = true := by
  dsimp only [t7765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21027_ok,t21028_ok,t21029_ok,t21030_ok,t21031_ok]
  decide +kernel
def t7764 : CertTree := (.conflictDup 0 3 5 7)
theorem t7764_ok : checkTreeNode 11 72 7 [1,6,2,0,0,5,4,0,0,3] [] [] t7764 = true := by
  decide +kernel
def t7763 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t7763_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,4,0,0,3] [6] [] t7763 = true := by
  decide +kernel
def t7762 : CertTree := (.branch false t21022 [(1,t21023),(3,t21024),(5,t21025),(7,t21026)])
theorem t7762_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,4,0,6,3] [] [] t7762 = true := by
  dsimp only [t7762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21022_ok,t21023_ok,t21024_ok,t21025_ok,t21026_ok]
  decide +kernel
def t7761 : CertTree := (.branch false t21017 [(1,t21018),(3,t21019),(5,t21020),(8,t21021)])
theorem t7761_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,4,6,0,3] [] [] t7761 = true := by
  dsimp only [t7761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21017_ok,t21018_ok,t21019_ok,t21020_ok,t21021_ok]
  decide +kernel
def t7760 : CertTree := (.branch false t21012 [(1,t21013),(3,t21014),(7,t21015),(8,t21016)])
theorem t7760_ok : checkTreeNode 11 72 7 [1,0,2,0,5,6,4,0,0,3] [] [] t7760 = true := by
  dsimp only [t7760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21012_ok,t21013_ok,t21014_ok,t21015_ok,t21016_ok]
  decide +kernel
def t7759 : CertTree := (.branch false t21007 [(1,t21008),(5,t21009),(7,t21010),(8,t21011)])
theorem t7759_ok : checkTreeNode 11 72 7 [1,0,2,6,5,0,4,0,0,3] [] [] t7759 = true := by
  dsimp only [t7759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21007_ok,t21008_ok,t21009_ok,t21010_ok,t21011_ok]
  decide +kernel
def t7758 : CertTree := (.advance 0 2 t21006)
theorem t7758_ok : checkTreeNode 11 72 7 [1,6,2,0,5,0,4,0,0,3] [] [] t7758 = true := by
  dsimp only [t7758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21006_ok]
  decide +kernel
def t7757 : CertTree := (.dual 9998 [(217,p 0x1554a41c990628f1883162882),(1087,p 0x1554a41c88e628d1483122082),(435,p 0xa90840f18c50e1882)] [])
theorem t7757_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,4,0,0,3] [6] [] t7757 = true := by
  decide +kernel
def t7756 : CertTree := (.advance 2 4 t21005)
theorem t7756_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,4,0,6,3] [] [] t7756 = true := by
  dsimp only [t7756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21005_ok]
  decide +kernel
def t7755 : CertTree := (.advance 2 4 t21004)
theorem t7755_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,4,6,0,3] [] [] t7755 = true := by
  dsimp only [t7755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21004_ok]
  decide +kernel
def t7754 : CertTree := (.advance 2 4 t21003)
theorem t7754_ok : checkTreeNode 11 72 7 [1,0,2,5,0,6,4,0,0,3] [] [] t7754 = true := by
  dsimp only [t7754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21003_ok]
  decide +kernel
def t7753 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t7753_ok : checkTreeNode 11 72 7 [1,0,2,5,6,0,4,0,0,3] [] [] t7753 = true := by
  decide +kernel
def t7752 : CertTree := (.conflictDup 0 2 2 4)
theorem t7752_ok : checkTreeNode 11 72 7 [1,6,2,5,0,0,4,0,0,3] [] [] t7752 = true := by
  decide +kernel
def t7751 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t7751_ok : checkTreeNode 11 72 7 [1,0,2,5,0,0,4,0,0,3] [6] [] t7751 = true := by
  decide +kernel
def t2241 : CertTree := (.branch false t7775 [(1,t7776),(3,t7777),(4,t7778),(5,t7779),(7,t7780)])
theorem t2241_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,4,0,5,3] [] [] t2241 = true := by
  dsimp only [t2241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7775_ok,t7776_ok,t7777_ok,t7778_ok,t7779_ok,t7780_ok]
  decide +kernel
def t2240 : CertTree := (.branch false t7769 [(1,t7770),(3,t7771),(4,t7772),(5,t7773),(8,t7774)])
theorem t2240_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,4,5,0,3] [] [] t2240 = true := by
  dsimp only [t2240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7769_ok,t7770_ok,t7771_ok,t7772_ok,t7773_ok,t7774_ok]
  decide +kernel
def t2239 : CertTree := (.branch false t7763 [(1,t7764),(3,t7765),(4,t7766),(7,t7767),(8,t7768)])
theorem t2239_ok : checkTreeNode 11 72 6 [1,0,2,0,0,5,4,0,0,3] [] [] t2239 = true := by
  dsimp only [t2239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7763_ok,t7764_ok,t7765_ok,t7766_ok,t7767_ok,t7768_ok]
  decide +kernel
def t2238 : CertTree := (.branch false t7757 [(1,t7758),(3,t7759),(5,t7760),(7,t7761),(8,t7762)])
theorem t2238_ok : checkTreeNode 11 72 6 [1,0,2,0,5,0,4,0,0,3] [] [] t2238 = true := by
  dsimp only [t2238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7757_ok,t7758_ok,t7759_ok,t7760_ok,t7761_ok,t7762_ok]
  decide +kernel
def t2237 : CertTree := (.branch false t7751 [(1,t7752),(4,t7753),(5,t7754),(7,t7755),(8,t7756)])
theorem t2237_ok : checkTreeNode 11 72 6 [1,0,2,5,0,0,4,0,0,3] [] [] t2237 = true := by
  dsimp only [t2237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7751_ok,t7752_ok,t7753_ok,t7754_ok,t7755_ok,t7756_ok]
  decide +kernel
def t2236 : CertTree := (.dual 2 [(1,p 0x55121071e5922106),(1,p 0x294a)] [])
theorem t2236_ok : checkTreeNode 11 72 6 [1,5,2,0,0,0,4,0,0,3] [] [] t2236 = true := by
  decide +kernel
def t2235 : CertTree := (.dual 30 [(1,p 0x2aa94839544f1883162882),(2,p 0x2aa9483913cd1483122082),(2,p 0x2a52103cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t2235_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,4,0,0,3] [5] [] t2235 = true := by
  decide +kernel
def t461 : CertTree := (.dual 10003 [(526,p 0x55554a41c99062883106962882),(527,p 0x55554a41c89062873105962882),(526,p 0x55321080a1082),(263,p 0x1525290a1082),(2369,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t461_ok : checkTreeNode 11 72 5 [1,0,0,2,3,0,4,0,0,0] [] [] t461 = true := by
  decide +kernel
def t460 : CertTree := (.dual 50 [(2,p 0x55555528e612728939069a2882),(1,p 0x55555520e60e72873906962882),(2,p 0x5555551ce60e72873905962882),(3,p 0x155484201084),(2,p 0x154c84201084),(3,p 0x5494a41084),(17,p 0x5294)] [])
theorem t460_ok : checkTreeNode 11 72 5 [1,0,0,2,3,4,0,0,0,0] [] [] t460 = true := by
  decide +kernel
def t459 : CertTree := (.dual 10000 [(263,p 0x5555554c731439881cc3162882),(921,p 0x555555446314318818c3122082),(132,p 0x5555533c6314318818c3122082),(263,p 0x5554d11cc6122082),(526,p 0x1525291e318c),(132,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t459_ok : checkTreeNode 11 72 5 [1,0,4,2,3,0,0,0,0,0] [] [] t459 = true := by
  decide +kernel
def t458 : CertTree := (.conflictDup 0 2 3 5)
theorem t458_ok : checkTreeNode 11 72 5 [1,4,0,2,3,0,0,0,0,0] [] [] t458 = true := by
  decide +kernel
def t457 : CertTree := (.dual 30 [(1,p 0xaaaaaaa9062873106962882),(2,p 0xaaaaaa88e62863105922082),(2,p 0x55554f3c631438e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t457_ok : checkTreeNode 11 72 5 [1,0,0,2,3,0,0,0,0,0] [4] [] t457 = true := by
  decide +kernel
def t445 : CertTree := (.branch false t2235 [(1,t2236),(3,t2237),(4,t2238),(5,t2239),(7,t2240),(8,t2241)])
theorem t445_ok : checkTreeNode 11 72 5 [1,0,2,0,0,0,4,0,0,3] [] [] t445 = true := by
  dsimp only [t445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2235_ok,t2236_ok,t2237_ok,t2238_ok,t2239_ok,t2240_ok,t2241_ok]
  decide +kernel
end Pure11L72
