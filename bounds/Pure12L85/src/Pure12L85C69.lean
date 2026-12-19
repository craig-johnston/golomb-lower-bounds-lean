import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202709 : CertTree := (.conflictDup 4 6 8 11)
theorem t202709_ok : checkTreeNode 12 85 15 [1,7,4,0,5,14,2,13,10,6,3] [] [] t202709 = true := by
  decide +kernel
def t202708 : CertTree := (.conflictDup 3 5 8 11)
theorem t202708_ok : checkTreeNode 12 85 15 [1,7,4,14,5,0,2,13,10,6,3] [] [] t202708 = true := by
  decide +kernel
def t202707 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202707_ok : checkTreeNode 12 85 15 [1,7,4,0,5,0,2,13,10,6,3] [14] [] t202707 = true := by
  decide +kernel
def t202706 : CertTree := (.conflictDup 4 7 7 9)
theorem t202706_ok : checkTreeNode 12 85 15 [1,6,4,0,5,14,2,13,8,9,3] [] [] t202706 = true := by
  decide +kernel
def t202705 : CertTree := (.conflictDup 0 5 7 10)
theorem t202705_ok : checkTreeNode 12 85 15 [1,6,4,14,5,0,2,13,8,9,3] [] [] t202705 = true := by
  decide +kernel
def t202704 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t202704_ok : checkTreeNode 12 85 15 [1,6,4,0,5,0,2,13,8,9,3] [14] [] t202704 = true := by
  decide +kernel
def t189310 : CertTree := (.branch false t202707 [(3,t202708),(5,t202709)])
theorem t189310_ok : checkTreeNode 12 85 14 [1,7,4,0,5,0,2,13,10,6,3] [] [] t189310 = true := by
  dsimp only [t189310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202707_ok,t202708_ok,t202709_ok]
  decide +kernel
def t189309 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t189309_ok : checkTreeNode 12 85 14 [1,7,4,0,5,13,2,0,10,6,3] [] [] t189309 = true := by
  decide +kernel
def t189308 : CertTree := (.dual 10000 [(1429,p 0x1321071e398a),(1428,p 0x1121071e318a)] [])
theorem t189308_ok : checkTreeNode 12 85 14 [1,7,4,13,5,0,2,0,10,6,3] [] [] t189308 = true := by
  decide +kernel
def t189307 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t189307_ok : checkTreeNode 12 85 14 [1,7,4,0,5,0,2,0,10,6,3] [13] [] t189307 = true := by
  decide +kernel
def t189306 : CertTree := (.branch false t202704 [(3,t202705),(5,t202706)])
theorem t189306_ok : checkTreeNode 12 85 14 [1,6,4,0,5,0,2,13,8,9,3] [] [] t189306 = true := by
  dsimp only [t189306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202704_ok,t202705_ok,t202706_ok]
  decide +kernel
def t189305 : CertTree := (.conflictDup 4 7 8 11)
theorem t189305_ok : checkTreeNode 12 85 14 [1,6,4,0,5,13,2,0,8,9,3] [] [] t189305 = true := by
  decide +kernel
def t189304 : CertTree := (.conflictDup 2 4 8 10)
theorem t189304_ok : checkTreeNode 12 85 14 [1,6,4,13,5,0,2,0,8,9,3] [] [] t189304 = true := by
  decide +kernel
def t189303 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t189303_ok : checkTreeNode 12 85 14 [1,6,4,0,5,0,2,0,8,9,3] [13] [] t189303 = true := by
  decide +kernel
def t162832 : CertTree := (.dual 13 [(1,p 0x44831468a41852082902),(1,p 0x1120c5162906)] [])
theorem t162832_ok : checkTreeNode 12 85 13 [1,10,4,0,6,0,2,7,12,5,3] [] [] t162832 = true := by
  decide +kernel
def t162831 : CertTree := (.conflictDup 1 3 5 7)
theorem t162831_ok : checkTreeNode 12 85 13 [1,10,4,0,6,12,2,7,0,5,3] [] [] t162831 = true := by
  decide +kernel
def t162830 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t162830_ok : checkTreeNode 12 85 13 [1,10,4,12,6,0,2,7,0,5,3] [] [] t162830 = true := by
  decide +kernel
def t162829 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t162829_ok : checkTreeNode 12 85 13 [1,10,4,0,6,0,2,7,0,5,3] [12] [] t162829 = true := by
  decide +kernel
def t162828 : CertTree := (.dual 10002 [(357,p 0x22314814a3122082),(1072,p 0x1e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t162828_ok : checkTreeNode 12 85 13 [1,0,4,6,0,7,2,12,11,5,3] [] [] t162828 = true := by
  decide +kernel
def t162827 : CertTree := (.conflictDup 4 6 8 11)
theorem t162827_ok : checkTreeNode 12 85 13 [1,0,4,6,12,7,2,0,11,5,3] [] [] t162827 = true := by
  decide +kernel
def t162826 : CertTree := (.conflictDup 1 3 8 10)
theorem t162826_ok : checkTreeNode 12 85 13 [1,12,4,6,0,7,2,0,11,5,3] [] [] t162826 = true := by
  decide +kernel
def t162825 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t162825_ok : checkTreeNode 12 85 13 [1,0,4,6,0,7,2,0,11,5,3] [12] [] t162825 = true := by
  decide +kernel
def t162824 : CertTree := (.branch false t189307 [(3,t189308),(5,t189309),(7,t189310)])
theorem t162824_ok : checkTreeNode 12 85 13 [1,7,4,0,5,0,2,0,10,6,3] [] [] t162824 = true := by
  dsimp only [t162824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189307_ok,t189308_ok,t189309_ok,t189310_ok]
  decide +kernel
def t162823 : CertTree := (.branch false t189303 [(3,t189304),(5,t189305),(7,t189306)])
theorem t162823_ok : checkTreeNode 12 85 13 [1,6,4,0,5,0,2,0,8,9,3] [] [] t162823 = true := by
  dsimp only [t162823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189303_ok,t189304_ok,t189305_ok,t189306_ok]
  decide +kernel
def t124890 : CertTree := (.conflictDup 1 3 6 8)
theorem t124890_ok : checkTreeNode 12 85 12 [1,9,4,0,6,0,2,11,7,5,3] [] [] t124890 = true := by
  decide +kernel
def t124889 : CertTree := (.conflictDup 1 3 5 7)
theorem t124889_ok : checkTreeNode 12 85 12 [1,9,4,0,6,11,2,0,7,5,3] [] [] t124889 = true := by
  decide +kernel
def t124888 : CertTree := (.conflictDup 2 4 8 11)
theorem t124888_ok : checkTreeNode 12 85 12 [1,9,4,11,6,0,2,0,7,5,3] [] [] t124888 = true := by
  decide +kernel
def t124887 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t124887_ok : checkTreeNode 12 85 12 [1,9,4,0,6,0,2,0,7,5,3] [11] [] t124887 = true := by
  decide +kernel
def t124886 : CertTree := (.branch false t162829 [(3,t162830),(5,t162831),(8,t162832)])
theorem t124886_ok : checkTreeNode 12 85 12 [1,10,4,0,6,0,2,7,0,5,3] [] [] t124886 = true := by
  dsimp only [t124886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162829_ok,t162830_ok,t162831_ok,t162832_ok]
  decide +kernel
def t124885 : CertTree := (.branch false t162825 [(1,t162826),(4,t162827),(7,t162828)])
theorem t124885_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,2,0,11,5,3] [] [] t124885 = true := by
  dsimp only [t124885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162825_ok,t162826_ok,t162827_ok,t162828_ok]
  decide +kernel
def t124884 : CertTree := (.dual 9998 [(588,p 0x5cb4a05a4e2d262241481ca31a3082),(147,p 0x5cb4a0524e25261e394818a3122082),(1618,p 0x25290a1082)] [])
theorem t124884_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,2,11,0,5,3] [] [] t124884 = true := by
  decide +kernel
def t124883 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t124883_ok : checkTreeNode 12 85 12 [1,0,4,6,11,7,2,0,0,5,3] [] [] t124883 = true := by
  decide +kernel
def t124882 : CertTree := (.dual 10002 [(1429,p 0x1744841c420c3c52902946),(2857,p 0x1544841c294a)] [])
theorem t124882_ok : checkTreeNode 12 85 12 [1,11,4,6,0,7,2,0,0,5,3] [] [] t124882 = true := by
  decide +kernel
def t124881 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t124881_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,2,0,0,5,3] [11] [] t124881 = true := by
  decide +kernel
def t124880 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t124880_ok : checkTreeNode 12 85 12 [1,0,4,8,0,5,2,11,10,6,3] [] [] t124880 = true := by
  decide +kernel
def t124879 : CertTree := (.conflictDup 3 5 8 11)
theorem t124879_ok : checkTreeNode 12 85 12 [1,0,4,8,11,5,2,0,10,6,3] [] [] t124879 = true := by
  decide +kernel
def t124878 : CertTree := (.conflictDup 0 3 8 10)
theorem t124878_ok : checkTreeNode 12 85 12 [1,11,4,8,0,5,2,0,10,6,3] [] [] t124878 = true := by
  decide +kernel
def t124877 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t124877_ok : checkTreeNode 12 85 12 [1,0,4,8,0,5,2,0,10,6,3] [11] [] t124877 = true := by
  decide +kernel
def t124876 : CertTree := (.advance 0 3 t162824)
theorem t124876_ok : checkTreeNode 12 85 12 [1,7,4,0,5,0,2,0,10,6,3] [] [] t124876 = true := by
  dsimp only [t124876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162824_ok]
  decide +kernel
def t124875 : CertTree := (.advance 9 11 t162823)
theorem t124875_ok : checkTreeNode 12 85 12 [1,6,4,0,5,0,2,0,8,9,3] [] [] t124875 = true := by
  dsimp only [t124875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162823_ok]
  decide +kernel
def t87949 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t87949_ok : checkTreeNode 12 85 11 [1,0,4,0,0,7,2,10,6,5,3] [] [] t87949 = true := by
  decide +kernel
def t87948 : CertTree := (.dual 10000 [(357,p 0x2e5a0e2d0612828f1c83162882),(357,p 0x990838b14830e1882),(1072,p 0x990838b10830e1882),(357,p 0x890838b10830e1882)] [])
theorem t87948_ok : checkTreeNode 12 85 11 [1,0,4,0,10,7,2,0,6,5,3] [] [] t87948 = true := by
  decide +kernel
def t87947 : CertTree := (.conflictDup 2 4 8 11)
theorem t87947_ok : checkTreeNode 12 85 11 [1,0,4,10,0,7,2,0,6,5,3] [] [] t87947 = true := by
  decide +kernel
def t87946 : CertTree := (.conflictDup 1 3 8 11)
theorem t87946_ok : checkTreeNode 12 85 11 [1,10,4,0,0,7,2,0,6,5,3] [] [] t87946 = true := by
  decide +kernel
def t87945 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t87945_ok : checkTreeNode 12 85 11 [1,0,4,0,0,7,2,0,6,5,3] [10] [] t87945 = true := by
  decide +kernel
def t87944 : CertTree := (.branch false t124887 [(3,t124888),(5,t124889),(7,t124890)])
theorem t87944_ok : checkTreeNode 12 85 11 [1,9,4,0,6,0,2,0,7,5,3] [] [] t87944 = true := by
  dsimp only [t87944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124887_ok,t124888_ok,t124889_ok,t124890_ok]
  decide +kernel
def t87943 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t87943_ok : checkTreeNode 12 85 11 [1,0,4,0,6,0,2,7,10,5,3] [] [] t87943 = true := by
  decide +kernel
def t87942 : CertTree := (.dual 9998 [(769,p 0x5cb4a05a4e2d261292911c83162882),(1923,p 0xa1082)] [])
theorem t87942_ok : checkTreeNode 12 85 11 [1,0,4,0,6,10,2,7,0,5,3] [] [] t87942 = true := by
  decide +kernel
def t87941 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t87941_ok : checkTreeNode 12 85 11 [1,0,4,10,6,0,2,7,0,5,3] [] [] t87941 = true := by
  decide +kernel
def t87940 : CertTree := (.advance 0 2 t124886)
theorem t87940_ok : checkTreeNode 12 85 11 [1,10,4,0,6,0,2,7,0,5,3] [] [] t87940 = true := by
  dsimp only [t87940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124886_ok]
  decide +kernel
def t87939 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t87939_ok : checkTreeNode 12 85 11 [1,0,4,0,6,0,2,7,0,5,3] [10] [] t87939 = true := by
  decide +kernel
def t87938 : CertTree := (.branch false t124881 [(1,t124882),(4,t124883),(7,t124884),(8,t124885)])
theorem t87938_ok : checkTreeNode 12 85 11 [1,0,4,6,0,7,2,0,0,5,3] [] [] t87938 = true := by
  dsimp only [t87938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124881_ok,t124882_ok,t124883_ok,t124884_ok,t124885_ok]
  decide +kernel
def t87937 : CertTree := (.conflictDup 5 8 8 11)
theorem t87937_ok : checkTreeNode 12 85 11 [1,0,4,0,0,5,2,10,8,6,3] [] [] t87937 = true := by
  decide +kernel
def t87936 : CertTree := (.conflictDup 4 7 8 11)
theorem t87936_ok : checkTreeNode 12 85 11 [1,0,4,0,10,5,2,0,8,6,3] [] [] t87936 = true := by
  decide +kernel
def t87935 : CertTree := (.conflictDup 2 4 8 10)
theorem t87935_ok : checkTreeNode 12 85 11 [1,0,4,10,0,5,2,0,8,6,3] [] [] t87935 = true := by
  decide +kernel
def t87934 : CertTree := (.conflictDup 1 3 8 10)
theorem t87934_ok : checkTreeNode 12 85 11 [1,10,4,0,0,5,2,0,8,6,3] [] [] t87934 = true := by
  decide +kernel
def t87933 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t87933_ok : checkTreeNode 12 85 11 [1,0,4,0,0,5,2,0,8,6,3] [10] [] t87933 = true := by
  decide +kernel
def t87932 : CertTree := (.branch false t124877 [(1,t124878),(4,t124879),(7,t124880)])
theorem t87932_ok : checkTreeNode 12 85 11 [1,0,4,8,0,5,2,0,10,6,3] [] [] t87932 = true := by
  dsimp only [t87932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124877_ok,t124878_ok,t124879_ok,t124880_ok]
  decide +kernel
def t87931 : CertTree := (.conflictDup 2 4 6 8)
theorem t87931_ok : checkTreeNode 12 85 11 [1,0,4,8,0,5,2,10,0,6,3] [] [] t87931 = true := by
  decide +kernel
def t87930 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t87930_ok : checkTreeNode 12 85 11 [1,0,4,8,10,5,2,0,0,6,3] [] [] t87930 = true := by
  decide +kernel
def t87929 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t87929_ok : checkTreeNode 12 85 11 [1,10,4,8,0,5,2,0,0,6,3] [] [] t87929 = true := by
  decide +kernel
def t87928 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t87928_ok : checkTreeNode 12 85 11 [1,0,4,8,0,5,2,0,0,6,3] [10] [] t87928 = true := by
  decide +kernel
def t87927 : CertTree := (.advance 1 3 t124876)
theorem t87927_ok : checkTreeNode 12 85 11 [1,7,4,0,5,0,2,0,10,6,3] [] [] t87927 = true := by
  dsimp only [t87927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124876_ok]
  decide +kernel
def t87926 : CertTree := (.conflictDup 0 3 6 8)
theorem t87926_ok : checkTreeNode 12 85 11 [1,7,4,0,5,0,2,10,0,6,3] [] [] t87926 = true := by
  decide +kernel
def t87925 : CertTree := (.conflictDup 0 3 5 7)
theorem t87925_ok : checkTreeNode 12 85 11 [1,7,4,0,5,10,2,0,0,6,3] [] [] t87925 = true := by
  decide +kernel
def t87924 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t87924_ok : checkTreeNode 12 85 11 [1,7,4,10,5,0,2,0,0,6,3] [] [] t87924 = true := by
  decide +kernel
def t87923 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87923_ok : checkTreeNode 12 85 11 [1,7,4,0,5,0,2,0,0,6,3] [10] [] t87923 = true := by
  decide +kernel
def t87922 : CertTree := (.advance 0 3 t124875)
theorem t87922_ok : checkTreeNode 12 85 11 [1,6,4,0,5,0,2,0,8,9,3] [] [] t87922 = true := by
  dsimp only [t87922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124875_ok]
  decide +kernel
def t51985 : CertTree := (.branch false t87945 [(1,t87946),(3,t87947),(4,t87948),(7,t87949)])
theorem t51985_ok : checkTreeNode 12 85 10 [1,0,4,0,0,7,2,0,6,5,3] [] [] t51985 = true := by
  dsimp only [t51985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87945_ok,t87946_ok,t87947_ok,t87948_ok,t87949_ok]
  decide +kernel
def t51984 : CertTree := (.conflictDup 6 8 8 10)
theorem t51984_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,2,9,6,5,3] [] [] t51984 = true := by
  decide +kernel
def t51983 : CertTree := (.conflictDup 5 7 8 10)
theorem t51983_ok : checkTreeNode 12 85 10 [1,0,4,0,7,9,2,0,6,5,3] [] [] t51983 = true := by
  decide +kernel
def t51982 : CertTree := (.dual 10001 [(417,p 0x2e5a0e44831439881cc3162882),(833,p 0x2e520e3c7314398818c3162882)] [])
theorem t51982_ok : checkTreeNode 12 85 10 [1,0,4,9,7,0,2,0,6,5,3] [] [] t51982 = true := by
  decide +kernel
def t51981 : CertTree := (.conflictDup 0 3 8 11)
theorem t51981_ok : checkTreeNode 12 85 10 [1,9,4,0,7,0,2,0,6,5,3] [] [] t51981 = true := by
  decide +kernel
def t51980 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t51980_ok : checkTreeNode 12 85 10 [1,0,4,0,7,0,2,0,6,5,3] [9] [] t51980 = true := by
  decide +kernel
def t51979 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t51979_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,2,9,7,5,3] [] [] t51979 = true := by
  decide +kernel
def t51978 : CertTree := (.conflictDup 4 6 8 11)
theorem t51978_ok : checkTreeNode 12 85 10 [1,0,4,0,6,9,2,0,7,5,3] [] [] t51978 = true := by
  decide +kernel
def t51977 : CertTree := (.conflictDup 3 5 8 11)
theorem t51977_ok : checkTreeNode 12 85 10 [1,0,4,9,6,0,2,0,7,5,3] [] [] t51977 = true := by
  decide +kernel
def t51976 : CertTree := (.advance 0 2 t87944)
theorem t51976_ok : checkTreeNode 12 85 10 [1,9,4,0,6,0,2,0,7,5,3] [] [] t51976 = true := by
  dsimp only [t51976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87944_ok]
  decide +kernel
def t51975 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t51975_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,2,0,7,5,3] [9] [] t51975 = true := by
  decide +kernel
def t51974 : CertTree := (.branch false t87939 [(1,t87940),(3,t87941),(5,t87942),(8,t87943)])
theorem t51974_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,2,7,0,5,3] [] [] t51974 = true := by
  dsimp only [t51974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87939_ok,t87940_ok,t87941_ok,t87942_ok,t87943_ok]
  decide +kernel
def t51973 : CertTree := (.advance 2 4 t87938)
theorem t51973_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,2,0,0,5,3] [] [] t51973 = true := by
  dsimp only [t51973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87938_ok]
  decide +kernel
def t51972 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t51972_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,2,9,5,7,3] [] [] t51972 = true := by
  decide +kernel
def t51971 : CertTree := (.conflictDup 4 6 8 11)
theorem t51971_ok : checkTreeNode 12 85 10 [1,0,4,0,9,6,2,0,5,7,3] [] [] t51971 = true := by
  decide +kernel
def t51970 : CertTree := (.dual 10 [(1,p 0x2e5a0e25061e39481ca3122082),(1,p 0x14a50e1882)] [])
theorem t51970_ok : checkTreeNode 12 85 10 [1,0,4,9,0,6,2,0,5,7,3] [] [] t51970 = true := by
  decide +kernel
def t51969 : CertTree := (.conflictDup 0 2 9 11)
theorem t51969_ok : checkTreeNode 12 85 10 [1,9,4,0,0,6,2,0,5,7,3] [] [] t51969 = true := by
  decide +kernel
def t51968 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t51968_ok : checkTreeNode 12 85 10 [1,0,4,0,0,6,2,0,5,7,3] [9] [] t51968 = true := by
  decide +kernel
def t51967 : CertTree := (.branch false t87933 [(1,t87934),(3,t87935),(4,t87936),(7,t87937)])
theorem t51967_ok : checkTreeNode 12 85 10 [1,0,4,0,0,5,2,0,8,6,3] [] [] t51967 = true := by
  dsimp only [t51967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87933_ok,t87934_ok,t87935_ok,t87936_ok,t87937_ok]
  decide +kernel
def t51966 : CertTree := (.branch false t87928 [(1,t87929),(4,t87930),(7,t87931),(8,t87932)])
theorem t51966_ok : checkTreeNode 12 85 10 [1,0,4,8,0,5,2,0,0,6,3] [] [] t51966 = true := by
  dsimp only [t51966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87928_ok,t87929_ok,t87930_ok,t87931_ok,t87932_ok]
  decide +kernel
def t51965 : CertTree := (.conflictDup 6 8 9 11)
theorem t51965_ok : checkTreeNode 12 85 10 [1,0,4,0,0,5,2,9,6,8,3] [] [] t51965 = true := by
  decide +kernel
def t51964 : CertTree := (.conflictDup 4 6 8 10)
theorem t51964_ok : checkTreeNode 12 85 10 [1,0,4,0,9,5,2,0,6,8,3] [] [] t51964 = true := by
  decide +kernel
def t51963 : CertTree := (.dual 10 [(1,p 0x2e5a0e25061e39481ca3122082),(1,p 0x14a50e1882)] [])
theorem t51963_ok : checkTreeNode 12 85 10 [1,0,4,9,0,5,2,0,6,8,3] [] [] t51963 = true := by
  decide +kernel
def t51962 : CertTree := (.conflictDup 0 3 8 10)
theorem t51962_ok : checkTreeNode 12 85 10 [1,9,4,0,0,5,2,0,6,8,3] [] [] t51962 = true := by
  decide +kernel
def t51961 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t51961_ok : checkTreeNode 12 85 10 [1,0,4,0,0,5,2,0,6,8,3] [9] [] t51961 = true := by
  decide +kernel
def t51960 : CertTree := (.branch false t87923 [(3,t87924),(5,t87925),(7,t87926),(8,t87927)])
theorem t51960_ok : checkTreeNode 12 85 10 [1,7,4,0,5,0,2,0,0,6,3] [] [] t51960 = true := by
  dsimp only [t51960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87923_ok,t87924_ok,t87925_ok,t87926_ok,t87927_ok]
  decide +kernel
def t51959 : CertTree := (.advance 1 3 t87922)
theorem t51959_ok : checkTreeNode 12 85 10 [1,6,4,0,5,0,2,0,8,9,3] [] [] t51959 = true := by
  dsimp only [t51959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87922_ok]
  decide +kernel
def t51958 : CertTree := (.conflictDup 0 3 6 8)
theorem t51958_ok : checkTreeNode 12 85 10 [1,6,4,0,5,0,2,9,8,0,3] [] [] t51958 = true := by
  decide +kernel
def t51957 : CertTree := (.conflictDup 0 3 5 7)
theorem t51957_ok : checkTreeNode 12 85 10 [1,6,4,0,5,9,2,0,8,0,3] [] [] t51957 = true := by
  decide +kernel
def t51956 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t51956_ok : checkTreeNode 12 85 10 [1,6,4,9,5,0,2,0,8,0,3] [] [] t51956 = true := by
  decide +kernel
def t51955 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t51955_ok : checkTreeNode 12 85 10 [1,6,4,0,5,0,2,0,8,0,3] [9] [] t51955 = true := by
  decide +kernel
def t27358 : CertTree := (.advance 5 7 t51985)
theorem t27358_ok : checkTreeNode 12 85 9 [1,0,4,0,0,7,2,0,6,5,3] [] [] t27358 = true := by
  dsimp only [t27358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51985_ok]
  decide +kernel
def t27357 : CertTree := (.branch false t51980 [(1,t51981),(3,t51982),(5,t51983),(7,t51984)])
theorem t27357_ok : checkTreeNode 12 85 9 [1,0,4,0,7,0,2,0,6,5,3] [] [] t27357 = true := by
  dsimp only [t27357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51980_ok,t51981_ok,t51982_ok,t51983_ok,t51984_ok]
  decide +kernel
def t27356 : CertTree := (.branch false t51975 [(1,t51976),(3,t51977),(5,t51978),(7,t51979)])
theorem t27356_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,2,0,7,5,3] [] [] t27356 = true := by
  dsimp only [t27356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51975_ok,t51976_ok,t51977_ok,t51978_ok,t51979_ok]
  decide +kernel
def t27355 : CertTree := (.advance 6 8 t51974)
theorem t27355_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,2,7,0,5,3] [] [] t27355 = true := by
  dsimp only [t27355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51974_ok]
  decide +kernel
def t27354 : CertTree := (.advance 5 7 t51973)
theorem t27354_ok : checkTreeNode 12 85 9 [1,0,4,6,0,7,2,0,0,5,3] [] [] t27354 = true := by
  dsimp only [t27354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51973_ok]
  decide +kernel
def t27353 : CertTree := (.branch false t51968 [(1,t51969),(3,t51970),(4,t51971),(7,t51972)])
theorem t27353_ok : checkTreeNode 12 85 9 [1,0,4,0,0,6,2,0,5,7,3] [] [] t27353 = true := by
  dsimp only [t27353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51968_ok,t51969_ok,t51970_ok,t51971_ok,t51972_ok]
  decide +kernel
def t27352 : CertTree := (.advance 9 11 t51967)
theorem t27352_ok : checkTreeNode 12 85 9 [1,0,4,0,0,5,2,0,8,6,3] [] [] t27352 = true := by
  dsimp only [t27352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51967_ok]
  decide +kernel
def t27351 : CertTree := (.dual 9998 [(208,p 0xb96940b49c5a4c44f1883122082),(625,p 0xb96940a49c524c44f1883122082),(1250,p 0x4a5234910830e1882)] [])
theorem t27351_ok : checkTreeNode 12 85 9 [1,0,4,0,0,5,2,8,0,6,3] [] [] t27351 = true := by
  decide +kernel
def t27350 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t27350_ok : checkTreeNode 12 85 9 [1,0,4,0,8,5,2,0,0,6,3] [] [] t27350 = true := by
  decide +kernel
def t27349 : CertTree := (.advance 9 11 t51966)
theorem t27349_ok : checkTreeNode 12 85 9 [1,0,4,8,0,5,2,0,0,6,3] [] [] t27349 = true := by
  dsimp only [t27349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51966_ok]
  decide +kernel
def t27348 : CertTree := (.conflictDup 0 2 9 11)
theorem t27348_ok : checkTreeNode 12 85 9 [1,8,4,0,0,5,2,0,0,6,3] [] [] t27348 = true := by
  decide +kernel
def t27347 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t27347_ok : checkTreeNode 12 85 9 [1,0,4,0,0,5,2,0,0,6,3] [8] [] t27347 = true := by
  decide +kernel
def t27346 : CertTree := (.branch false t51961 [(1,t51962),(3,t51963),(4,t51964),(7,t51965)])
theorem t27346_ok : checkTreeNode 12 85 9 [1,0,4,0,0,5,2,0,6,8,3] [] [] t27346 = true := by
  dsimp only [t27346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51961_ok,t51962_ok,t51963_ok,t51964_ok,t51965_ok]
  decide +kernel
def t27345 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t27345_ok : checkTreeNode 12 85 9 [1,0,4,0,0,5,2,8,6,0,3] [] [] t27345 = true := by
  decide +kernel
def t27344 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t27344_ok : checkTreeNode 12 85 9 [1,0,4,0,8,5,2,0,6,0,3] [] [] t27344 = true := by
  decide +kernel
def t27343 : CertTree := (.dual 20 [(1,p 0x172d492a4a0e25061e394818a3122082),(1,p 0x172d492a4a0e25061e314814a3122082),(1,p 0x172d49264a0e25061e314814a3122082),(1,p 0x2d4a0a1082)] [])
theorem t27343_ok : checkTreeNode 12 85 9 [1,0,4,8,0,5,2,0,6,0,3] [] [] t27343 = true := by
  decide +kernel
def t27342 : CertTree := (.dual 10000 [(1818,p 0x172d49264a0e21061e58841842082102),(455,p 0xb96a49121071e2108),(454,p 0x2d4a162108),(909,p 0x294a)] [])
theorem t27342_ok : checkTreeNode 12 85 9 [1,8,4,0,0,5,2,0,6,0,3] [] [] t27342 = true := by
  decide +kernel
def t27341 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t27341_ok : checkTreeNode 12 85 9 [1,0,4,0,0,5,2,0,6,0,3] [8] [] t27341 = true := by
  decide +kernel
def t27340 : CertTree := (.advance 9 11 t51960)
theorem t27340_ok : checkTreeNode 12 85 9 [1,7,4,0,5,0,2,0,0,6,3] [] [] t27340 = true := by
  dsimp only [t27340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51960_ok]
  decide +kernel
def t27339 : CertTree := (.conflictDup 0 3 9 11)
theorem t27339_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,2,0,0,8,3] [] [] t27339 = true := by
  decide +kernel
def t27338 : CertTree := (.branch false t51955 [(3,t51956),(5,t51957),(7,t51958),(9,t51959)])
theorem t27338_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,2,0,8,0,3] [] [] t27338 = true := by
  dsimp only [t27338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51955_ok,t51956_ok,t51957_ok,t51958_ok,t51959_ok]
  decide +kernel
def t27337 : CertTree := (.conflictDup 1 3 6 8)
theorem t27337_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,2,8,0,0,3] [] [] t27337 = true := by
  decide +kernel
def t27336 : CertTree := (.conflictDup 1 3 5 7)
theorem t27336_ok : checkTreeNode 12 85 9 [1,6,4,0,5,8,2,0,0,0,3] [] [] t27336 = true := by
  decide +kernel
def t27335 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t27335_ok : checkTreeNode 12 85 9 [1,6,4,8,5,0,2,0,0,0,3] [] [] t27335 = true := by
  decide +kernel
def t27334 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t27334_ok : checkTreeNode 12 85 9 [1,6,4,0,5,0,2,0,0,0,3] [8] [] t27334 = true := by
  decide +kernel
def t13710 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t13710_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,2,7,6,5,3] [] [] t13710 = true := by
  decide +kernel
def t13709 : CertTree := (.advance 9 11 t27358)
theorem t13709_ok : checkTreeNode 12 85 8 [1,0,4,0,0,7,2,0,6,5,3] [] [] t13709 = true := by
  dsimp only [t13709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27358_ok]
  decide +kernel
def t13708 : CertTree := (.advance 9 11 t27357)
theorem t13708_ok : checkTreeNode 12 85 8 [1,0,4,0,7,0,2,0,6,5,3] [] [] t13708 = true := by
  dsimp only [t13708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27357_ok]
  decide +kernel
def t13707 : CertTree := (.conflictDup 2 4 8 10)
theorem t13707_ok : checkTreeNode 12 85 8 [1,0,4,7,0,0,2,0,6,5,3] [] [] t13707 = true := by
  decide +kernel
def t13706 : CertTree := (.conflictDup 0 2 9 11)
theorem t13706_ok : checkTreeNode 12 85 8 [1,7,4,0,0,0,2,0,6,5,3] [] [] t13706 = true := by
  decide +kernel
def t13705 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t13705_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,2,0,6,5,3] [7] [] t13705 = true := by
  decide +kernel
def t13704 : CertTree := (.advance 9 11 t27356)
theorem t13704_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,2,0,7,5,3] [] [] t13704 = true := by
  dsimp only [t13704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27356_ok]
  decide +kernel
def t13703 : CertTree := (.advance 9 11 t27355)
theorem t13703_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,2,7,0,5,3] [] [] t13703 = true := by
  dsimp only [t13703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27355_ok]
  decide +kernel
def t13702 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t13702_ok : checkTreeNode 12 85 8 [1,0,4,0,6,7,2,0,0,5,3] [] [] t13702 = true := by
  decide +kernel
def t13701 : CertTree := (.dual 10000 [(117,p 0xbae5a0e4c831439881cc3162882),(430,p 0xbae5a0e4c8314398818c3162882),(117,p 0xbae5a0e448314398818c3162882),(78,p 0x2eb9683911cc5122082),(860,p 0x2e890838f18c50e1882),(195,p 0x9a2420e1cc60e1882)] [])
theorem t13701_ok : checkTreeNode 12 85 8 [1,0,4,7,6,0,2,0,0,5,3] [] [] t13701 = true := by
  decide +kernel
def t13700 : CertTree := (.conflictDup 0 2 9 11)
theorem t13700_ok : checkTreeNode 12 85 8 [1,7,4,0,6,0,2,0,0,5,3] [] [] t13700 = true := by
  decide +kernel
def t13699 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13699_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,2,0,0,5,3] [7] [] t13699 = true := by
  decide +kernel
def t13698 : CertTree := (.dual 10000 [(714,p 0x5cb41c99e39481ca3162882),(238,p 0x5cb41c89e314814a3122082),(715,p 0x10840f14a50e1882)] [])
theorem t13698_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,2,0,7,5,3] [] [] t13698 = true := by
  decide +kernel
def t13697 : CertTree := (.dual 10002 [(625,p 0xb96940b49c9a2394818a3162882),(625,p 0xb94940949c89e294814a3122082),(313,p 0x1cc60e1882)] [])
theorem t13697_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,2,7,0,5,3] [] [] t13697 = true := by
  decide +kernel
def t13696 : CertTree := (.advance 9 11 t27354)
theorem t13696_ok : checkTreeNode 12 85 8 [1,0,4,6,0,7,2,0,0,5,3] [] [] t13696 = true := by
  dsimp only [t13696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27354_ok]
  decide +kernel
def t13695 : CertTree := (.dual 10000 [(117,p 0xbae5a0e4c831439881cc3162882),(430,p 0xbae5a0e4c8314398818c3162882),(117,p 0xbae5a0e448314398818c3162882),(78,p 0x2eb9683911cc5122082),(860,p 0x2e890838f18c50e1882),(195,p 0x9a2420e1cc60e1882)] [])
theorem t13695_ok : checkTreeNode 12 85 8 [1,0,4,6,7,0,2,0,0,5,3] [] [] t13695 = true := by
  decide +kernel
def t13694 : CertTree := (.conflictDup 0 2 9 11)
theorem t13694_ok : checkTreeNode 12 85 8 [1,7,4,6,0,0,2,0,0,5,3] [] [] t13694 = true := by
  decide +kernel
def t13693 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t13693_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,2,0,0,5,3] [7] [] t13693 = true := by
  decide +kernel
def t13692 : CertTree := (.conflictDup 6 8 9 11)
theorem t13692_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,2,7,5,6,3] [] [] t13692 = true := by
  decide +kernel
def t13691 : CertTree := (.conflictDup 5 7 9 11)
theorem t13691_ok : checkTreeNode 12 85 8 [1,0,4,0,0,7,2,0,5,6,3] [] [] t13691 = true := by
  decide +kernel
def t13690 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t13690_ok : checkTreeNode 12 85 8 [1,0,4,0,7,0,2,0,5,6,3] [] [] t13690 = true := by
  decide +kernel
def t13689 : CertTree := (.conflictDup 2 4 8 10)
theorem t13689_ok : checkTreeNode 12 85 8 [1,0,4,7,0,0,2,0,5,6,3] [] [] t13689 = true := by
  decide +kernel
def t13688 : CertTree := (.conflictDup 1 3 8 10)
theorem t13688_ok : checkTreeNode 12 85 8 [1,7,4,0,0,0,2,0,5,6,3] [] [] t13688 = true := by
  decide +kernel
def t13687 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t13687_ok : checkTreeNode 12 85 8 [1,0,4,0,0,0,2,0,5,6,3] [7] [] t13687 = true := by
  decide +kernel
def t13686 : CertTree := (.advance 5 7 t27353)
theorem t13686_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,2,0,5,7,3] [] [] t13686 = true := by
  dsimp only [t13686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27353_ok]
  decide +kernel
def t13685 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t13685_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,2,7,5,0,3] [] [] t13685 = true := by
  decide +kernel
def t13684 : CertTree := (.dual 10006 [(417,p 0x172d492e5a0e2d061682931c831e3882),(1250,p 0x172d4922420e14840e1882)] [])
theorem t13684_ok : checkTreeNode 12 85 8 [1,0,4,0,7,6,2,0,5,0,3] [] [] t13684 = true := by
  decide +kernel
def t13683 : CertTree := (.dual 9999 [(417,p 0x172d492e520e25061e39481ca3122082),(520,p 0x172d492e4a0e21061e314814a3122082),(521,p 0x172d49264a0e21061e314814a3122082),(625,p 0x1729490a1082)] [])
theorem t13683_ok : checkTreeNode 12 85 8 [1,0,4,7,0,6,2,0,5,0,3] [] [] t13683 = true := by
  decide +kernel
def t13682 : CertTree := (.conflictDup 0 2 5 7)
theorem t13682_ok : checkTreeNode 12 85 8 [1,7,4,0,0,6,2,0,5,0,3] [] [] t13682 = true := by
  decide +kernel
def t13681 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t13681_ok : checkTreeNode 12 85 8 [1,0,4,0,0,6,2,0,5,0,3] [7] [] t13681 = true := by
  decide +kernel
def t13680 : CertTree := (.branch false t27347 [(1,t27348),(3,t27349),(4,t27350),(7,t27351),(8,t27352)])
theorem t13680_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,2,0,0,6,3] [] [] t13680 = true := by
  dsimp only [t13680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27347_ok,t27348_ok,t27349_ok,t27350_ok,t27351_ok,t27352_ok]
  decide +kernel
def t13679 : CertTree := (.branch false t27341 [(1,t27342),(3,t27343),(4,t27344),(7,t27345),(9,t27346)])
theorem t13679_ok : checkTreeNode 12 85 8 [1,0,4,0,0,5,2,0,6,0,3] [] [] t13679 = true := by
  dsimp only [t13679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27341_ok,t27342_ok,t27343_ok,t27344_ok,t27345_ok,t27346_ok]
  decide +kernel
def t13678 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t13678_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,2,0,7,6,3] [] [] t13678 = true := by
  decide +kernel
def t13677 : CertTree := (.conflictDup 6 8 9 11)
theorem t13677_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,2,7,0,6,3] [] [] t13677 = true := by
  decide +kernel
def t13676 : CertTree := (.conflictDup 5 7 9 11)
theorem t13676_ok : checkTreeNode 12 85 8 [1,0,4,0,5,7,2,0,0,6,3] [] [] t13676 = true := by
  decide +kernel
def t13675 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t13675_ok : checkTreeNode 12 85 8 [1,0,4,7,5,0,2,0,0,6,3] [] [] t13675 = true := by
  decide +kernel
def t13674 : CertTree := (.advance 0 2 t27340)
theorem t13674_ok : checkTreeNode 12 85 8 [1,7,4,0,5,0,2,0,0,6,3] [] [] t13674 = true := by
  dsimp only [t13674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27340_ok]
  decide +kernel
def t13673 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13673_ok : checkTreeNode 12 85 8 [1,0,4,0,5,0,2,0,0,6,3] [7] [] t13673 = true := by
  decide +kernel
def t13672 : CertTree := (.branch false t27334 [(3,t27335),(5,t27336),(7,t27337),(8,t27338),(9,t27339)])
theorem t13672_ok : checkTreeNode 12 85 8 [1,6,4,0,5,0,2,0,0,0,3] [] [] t13672 = true := by
  dsimp only [t13672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27334_ok,t27335_ok,t27336_ok,t27337_ok,t27338_ok,t27339_ok]
  decide +kernel
def t6187 : CertTree := (.branch false t13705 [(1,t13706),(3,t13707),(4,t13708),(5,t13709),(7,t13710)])
theorem t6187_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,2,0,6,5,3] [] [] t6187 = true := by
  dsimp only [t6187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13705_ok,t13706_ok,t13707_ok,t13708_ok,t13709_ok,t13710_ok]
  decide +kernel
def t6186 : CertTree := (.conflictDup 6 8 9 11)
theorem t6186_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,2,6,0,5,3] [] [] t6186 = true := by
  decide +kernel
def t6185 : CertTree := (.conflictDup 5 7 9 11)
theorem t6185_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,2,0,0,5,3] [] [] t6185 = true := by
  decide +kernel
def t6184 : CertTree := (.branch false t13699 [(1,t13700),(3,t13701),(5,t13702),(7,t13703),(8,t13704)])
theorem t6184_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,2,0,0,5,3] [] [] t6184 = true := by
  dsimp only [t6184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13699_ok,t13700_ok,t13701_ok,t13702_ok,t13703_ok,t13704_ok]
  decide +kernel
def t6183 : CertTree := (.branch false t13693 [(1,t13694),(4,t13695),(5,t13696),(7,t13697),(8,t13698)])
theorem t6183_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,2,0,0,5,3] [] [] t6183 = true := by
  dsimp only [t6183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13693_ok,t13694_ok,t13695_ok,t13696_ok,t13697_ok,t13698_ok]
  decide +kernel
def t6182 : CertTree := (.dual 2 [(1,p 0x55121071e5922106)] [])
theorem t6182_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,2,0,0,5,3] [] [] t6182 = true := by
  decide +kernel
def t6181 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t6181_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,2,0,0,5,3] [6] [] t6181 = true := by
  decide +kernel
def t6180 : CertTree := (.branch false t13687 [(1,t13688),(3,t13689),(4,t13690),(5,t13691),(7,t13692)])
theorem t6180_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,2,0,5,6,3] [] [] t6180 = true := by
  dsimp only [t6180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13687_ok,t13688_ok,t13689_ok,t13690_ok,t13691_ok,t13692_ok]
  decide +kernel
def t6179 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t6179_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,2,6,5,0,3] [] [] t6179 = true := by
  decide +kernel
def t6178 : CertTree := (.branch false t13681 [(1,t13682),(3,t13683),(4,t13684),(7,t13685),(9,t13686)])
theorem t6178_ok : checkTreeNode 12 85 7 [1,0,4,0,0,6,2,0,5,0,3] [] [] t6178 = true := by
  dsimp only [t6178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13681_ok,t13682_ok,t13683_ok,t13684_ok,t13685_ok,t13686_ok]
  decide +kernel
def t6177 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6177_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,2,0,5,0,3] [] [] t6177 = true := by
  decide +kernel
def t6176 : CertTree := (.dual 10002 [(417,p 0x2e5a925cb41c99e39481ca3162882),(833,p 0x2e5a925c941c89e314814a3122082),(417,p 0xb96a48f14a50e1882)] [])
theorem t6176_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,2,0,5,0,3] [] [] t6176 = true := by
  decide +kernel
def t6175 : CertTree := (.dual 10001 [(68,p 0x2e5a925cb41c99e58a41842082102),(405,p 0x2e5a924c941c89e58a41842082102),(608,p 0x2e5a924c941c79e58a41842082102),(811,p 0xb96a49325071e7962106),(405,p 0xb96a49325071e7922106),(135,p 0x172d491e5922106)] [])
theorem t6175_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,2,0,5,0,3] [] [] t6175 = true := by
  decide +kernel
def t6174 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t6174_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,2,0,5,0,3] [6] [] t6174 = true := by
  decide +kernel
def t6173 : CertTree := (.advance 5 7 t13680)
theorem t6173_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,2,0,0,6,3] [] [] t6173 = true := by
  dsimp only [t6173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13680_ok]
  decide +kernel
def t6172 : CertTree := (.advance 5 7 t13679)
theorem t6172_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,2,0,6,0,3] [] [] t6172 = true := by
  dsimp only [t6172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13679_ok]
  decide +kernel
def t6171 : CertTree := (.dual 10000 [(511,p 0x2eb96940b49c5a4c44f1c831a3082),(57,p 0x2eb96940b49c5a4c44f1483122082),(227,p 0xbae4a503c91083121882),(569,p 0x2e5a523c910830e1882),(568,p 0x2e4a5210840a1082)] [])
theorem t6171_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,2,6,0,0,3] [] [] t6171 = true := by
  decide +kernel
def t6170 : CertTree := (.dual 10000 [(511,p 0x2ebae5a0e2d0610828f1c831a3082),(57,p 0x2ebae5a0e2d0610828f1483122082),(227,p 0x175d321071083091083121882),(569,p 0x175d1210710830910830e1882),(568,p 0x2e4a5210840a1082)] [])
theorem t6170_ok : checkTreeNode 12 85 7 [1,0,4,0,6,5,2,0,0,0,3] [] [] t6170 = true := by
  decide +kernel
def t6169 : CertTree := (.dual 10005 [(337,p 0x2ebae5a0e2d062241481ca31e3882),(240,p 0x2ebae5a0e29061e39481ca3122082),(529,p 0x175d3250710830f14a4122082),(673,p 0x1725290a1082)] [])
theorem t6169_ok : checkTreeNode 12 85 7 [1,0,4,6,0,5,2,0,0,0,3] [] [] t6169 = true := by
  decide +kernel
def t6168 : CertTree := (.conflictDup 0 2 5 7)
theorem t6168_ok : checkTreeNode 12 85 7 [1,6,4,0,0,5,2,0,0,0,3] [] [] t6168 = true := by
  decide +kernel
def t6167 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f1883162882),(1,p 0x5d75c941c420c3cd1483122082),(2,p 0x5d75c841c420c3cd1083122082),(3,p 0xbae890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t6167_ok : checkTreeNode 12 85 7 [1,0,4,0,0,5,2,0,0,0,3] [6] [] t6167 = true := by
  decide +kernel
def t6166 : CertTree := (.branch false t13673 [(1,t13674),(3,t13675),(5,t13676),(7,t13677),(8,t13678)])
theorem t6166_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,2,0,0,6,3] [] [] t6166 = true := by
  dsimp only [t6166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13673_ok,t13674_ok,t13675_ok,t13676_ok,t13677_ok,t13678_ok]
  decide +kernel
def t6165 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6165_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,2,0,6,0,3] [] [] t6165 = true := by
  decide +kernel
def t6164 : CertTree := (.dual 10000 [(909,p 0x2eb96940b49c992628f1883162882),(1364,p 0x2d4a0a1082)] [])
theorem t6164_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,2,6,0,0,3] [] [] t6164 = true := by
  decide +kernel
def t6163 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0614829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t6163_ok : checkTreeNode 12 85 7 [1,0,4,0,5,6,2,0,0,0,3] [] [] t6163 = true := by
  decide +kernel
def t6162 : CertTree := (.dual 10000 [(106,p 0x2ebae5a0e5cb314418820c31e3882),(639,p 0x175d72d0722418a1cc4162882),(851,p 0xbae890838f18c50e1882),(106,p 0x1725290a1082)] [])
theorem t6162_ok : checkTreeNode 12 85 7 [1,0,4,6,5,0,2,0,0,0,3] [] [] t6162 = true := by
  decide +kernel
def t6161 : CertTree := (.advance 0 2 t13672)
theorem t6161_ok : checkTreeNode 12 85 7 [1,6,4,0,5,0,2,0,0,0,3] [] [] t6161 = true := by
  dsimp only [t6161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13672_ok]
  decide +kernel
def t6160 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t6160_ok : checkTreeNode 12 85 7 [1,0,4,0,5,0,2,0,0,0,3] [6] [] t6160 = true := by
  decide +kernel
def t2292 : CertTree := (.branch false t6181 [(1,t6182),(3,t6183),(4,t6184),(5,t6185),(7,t6186),(8,t6187)])
theorem t2292_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,2,0,0,5,3] [] [] t2292 = true := by
  dsimp only [t2292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6181_ok,t6182_ok,t6183_ok,t6184_ok,t6185_ok,t6186_ok,t6187_ok]
  decide +kernel
def t2291 : CertTree := (.branch false t6174 [(1,t6175),(3,t6176),(4,t6177),(5,t6178),(7,t6179),(9,t6180)])
theorem t2291_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,2,0,5,0,3] [] [] t2291 = true := by
  dsimp only [t2291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6174_ok,t6175_ok,t6176_ok,t6177_ok,t6178_ok,t6179_ok,t6180_ok]
  decide +kernel
def t2290 : CertTree := (.dual 10004 [(703,p 0x5d72d2816939344f1883162882),(78,p 0x5d72d2816939344b1483162882),(78,p 0x5d72d2816939344b1483122082),(79,p 0x5d72d2816939144b1483122082),(703,p 0x2e4a523cb10840e1882)] [])
theorem t2290_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,2,5,0,0,3] [] [] t2290 = true := by
  decide +kernel
def t2289 : CertTree := (.branch false t6167 [(1,t6168),(3,t6169),(4,t6170),(7,t6171),(8,t6172),(9,t6173)])
theorem t2289_ok : checkTreeNode 12 85 6 [1,0,4,0,0,5,2,0,0,0,3] [] [] t2289 = true := by
  dsimp only [t2289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6167_ok,t6168_ok,t6169_ok,t6170_ok,t6171_ok,t6172_ok,t6173_ok]
  decide +kernel
def t2288 : CertTree := (.branch false t6160 [(1,t6161),(3,t6162),(5,t6163),(7,t6164),(8,t6165),(9,t6166)])
theorem t2288_ok : checkTreeNode 12 85 6 [1,0,4,0,5,0,2,0,0,0,3] [] [] t2288 = true := by
  dsimp only [t2288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6160_ok,t6161_ok,t6162_ok,t6163_ok,t6164_ok,t6165_ok,t6166_ok]
  decide +kernel
def t2287 : CertTree := (.dual 10002 [(857,p 0x5d75cb41c99e39481ca3162882),(143,p 0x2eba2420e44b14a4122082),(143,p 0xbae890839114a5122082),(143,p 0xbae890838f14a5122082),(143,p 0x2e9a2420e1cc60e1882)] [])
theorem t2287_ok : checkTreeNode 12 85 6 [1,0,4,5,0,0,2,0,0,0,3] [] [] t2287 = true := by
  decide +kernel
def t2286 : CertTree := (.dual 10002 [(1429,p 0x5d74c941c89e58a41842082102),(1428,p 0x5d344841c7962108),(1429,p 0x5494a4294a)] [])
theorem t2286_ok : checkTreeNode 12 85 6 [1,5,4,0,0,0,2,0,0,0,3] [] [] t2286 = true := by
  decide +kernel
def t2285 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f1883162882),(1,p 0xbaeb9283913cd1483122082),(2,p 0xbaeb9083913cd1083122082),(3,p 0x2eba2420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t2285_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,2,0,0,0,3] [5] [] t2285 = true := by
  decide +kernel
def t675 : CertTree := (.branch false t2285 [(1,t2286),(3,t2287),(4,t2288),(5,t2289),(7,t2290),(8,t2291),(9,t2292)])
theorem t675_ok : checkTreeNode 12 85 5 [1,0,4,0,0,0,2,0,0,0,3] [] [] t675 = true := by
  dsimp only [t675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2285_ok,t2286_ok,t2287_ok,t2288_ok,t2289_ok,t2290_ok,t2291_ok,t2292_ok]
  decide +kernel
end Pure12L85
