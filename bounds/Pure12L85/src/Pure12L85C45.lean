import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t159822 : CertTree := (.conflictDup 6 8 8 10)
theorem t159822_ok : checkTreeNode 12 85 13 [1,0,2,7,0,6,4,12,11,5,3] [] [] t159822 = true := by
  decide +kernel
def t159821 : CertTree := (.conflictDup 3 5 8 11)
theorem t159821_ok : checkTreeNode 12 85 13 [1,0,2,7,12,6,4,0,11,5,3] [] [] t159821 = true := by
  decide +kernel
def t159820 : CertTree := (.dual 10000 [(1667,p 0x22420e21061a2948),(1666,p 0x44841c314a),(1667,p 0x8420294a)] [])
theorem t159820_ok : checkTreeNode 12 85 13 [1,12,2,7,0,6,4,0,11,5,3] [] [] t159820 = true := by
  decide +kernel
def t159819 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t159819_ok : checkTreeNode 12 85 13 [1,0,2,7,0,6,4,0,11,5,3] [12] [] t159819 = true := by
  decide +kernel
def t121150 : CertTree := (.conflictDup 5 8 8 11)
theorem t121150_ok : checkTreeNode 12 85 12 [1,0,2,0,7,9,4,6,11,5,3] [] [] t121150 = true := by
  decide +kernel
def t121149 : CertTree := (.conflictDup 2 4 5 7)
theorem t121149_ok : checkTreeNode 12 85 12 [1,0,2,11,7,9,4,6,0,5,3] [] [] t121149 = true := by
  decide +kernel
def t121148 : CertTree := (.conflictDup 1 3 5 7)
theorem t121148_ok : checkTreeNode 12 85 12 [1,11,2,0,7,9,4,6,0,5,3] [] [] t121148 = true := by
  decide +kernel
def t121147 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t121147_ok : checkTreeNode 12 85 12 [1,0,2,0,7,9,4,6,0,5,3] [11] [] t121147 = true := by
  decide +kernel
def t121146 : CertTree := (.branch false t159819 [(1,t159820),(4,t159821),(7,t159822)])
theorem t121146_ok : checkTreeNode 12 85 12 [1,0,2,7,0,6,4,0,11,5,3] [] [] t121146 = true := by
  dsimp only [t121146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159819_ok,t159820_ok,t159821_ok,t159822_ok]
  decide +kernel
def t121145 : CertTree := (.dual 40 [(3,p 0x5cb4a05a4e2d262239481ca3162882),(4,p 0x4a5214a50e1882)] [])
theorem t121145_ok : checkTreeNode 12 85 12 [1,0,2,7,0,6,4,11,0,5,3] [] [] t121145 = true := by
  decide +kernel
def t121144 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t121144_ok : checkTreeNode 12 85 12 [1,0,2,7,11,6,4,0,0,5,3] [] [] t121144 = true := by
  decide +kernel
def t121143 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t121143_ok : checkTreeNode 12 85 12 [1,11,2,7,0,6,4,0,0,5,3] [] [] t121143 = true := by
  decide +kernel
def t121142 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t121142_ok : checkTreeNode 12 85 12 [1,0,2,7,0,6,4,0,0,5,3] [11] [] t121142 = true := by
  decide +kernel
def t83894 : CertTree := (.branch false t121147 [(1,t121148),(3,t121149),(8,t121150)])
theorem t83894_ok : checkTreeNode 12 85 11 [1,0,2,0,7,9,4,6,0,5,3] [] [] t83894 = true := by
  dsimp only [t83894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121147_ok,t121148_ok,t121149_ok,t121150_ok]
  decide +kernel
def t83893 : CertTree := (.branch false t121142 [(1,t121143),(4,t121144),(7,t121145),(8,t121146)])
theorem t83893_ok : checkTreeNode 12 85 11 [1,0,2,7,0,6,4,0,0,5,3] [] [] t83893 = true := by
  dsimp only [t83893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121142_ok,t121143_ok,t121144_ok,t121145_ok,t121146_ok]
  decide +kernel
def t83892 : CertTree := (.conflictDup 4 6 8 10)
theorem t83892_ok : checkTreeNode 12 85 11 [1,0,2,0,6,9,4,7,10,5,3] [] [] t83892 = true := by
  decide +kernel
def t83891 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t83891_ok : checkTreeNode 12 85 11 [1,0,2,10,6,9,4,7,0,5,3] [] [] t83891 = true := by
  decide +kernel
def t83890 : CertTree := (.conflictDup 0 2 6 8)
theorem t83890_ok : checkTreeNode 12 85 11 [1,10,2,0,6,9,4,7,0,5,3] [] [] t83890 = true := by
  decide +kernel
def t83889 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t83889_ok : checkTreeNode 12 85 11 [1,0,2,0,6,9,4,7,0,5,3] [10] [] t83889 = true := by
  decide +kernel
def t47952 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47952_ok : checkTreeNode 12 85 10 [1,0,2,0,7,0,4,9,6,5,3] [] [] t47952 = true := by
  decide +kernel
def t47951 : CertTree := (.dual 10004 [(313,p 0x2e5a0e2d0612828f1c83162882),(1249,p 0x990838b14830e1882),(625,p 0x990838910830e1882)] [])
theorem t47951_ok : checkTreeNode 12 85 10 [1,0,2,0,7,9,4,0,6,5,3] [] [] t47951 = true := by
  decide +kernel
def t47950 : CertTree := (.conflictDup 2 4 8 10)
theorem t47950_ok : checkTreeNode 12 85 10 [1,0,2,9,7,0,4,0,6,5,3] [] [] t47950 = true := by
  decide +kernel
def t47949 : CertTree := (.conflictDup 1 3 8 10)
theorem t47949_ok : checkTreeNode 12 85 10 [1,9,2,0,7,0,4,0,6,5,3] [] [] t47949 = true := by
  decide +kernel
def t47948 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t47948_ok : checkTreeNode 12 85 10 [1,0,2,0,7,0,4,0,6,5,3] [9] [] t47948 = true := by
  decide +kernel
def t47947 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47947_ok : checkTreeNode 12 85 10 [1,0,2,0,7,0,4,6,9,5,3] [] [] t47947 = true := by
  decide +kernel
def t47946 : CertTree := (.advance 6 8 t83894)
theorem t47946_ok : checkTreeNode 12 85 10 [1,0,2,0,7,9,4,6,0,5,3] [] [] t47946 = true := by
  dsimp only [t47946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83894_ok]
  decide +kernel
def t47945 : CertTree := (.dual 10000 [(588,p 0x5cb4a05a4e4c8314398818c3162882),(294,p 0x5cb4a0524e448314318818c3162882),(147,p 0x16948f1cc50e1882),(368,p 0x16948d18c50e1882),(221,p 0x12948d18c50e1882)] [])
theorem t47945_ok : checkTreeNode 12 85 10 [1,0,2,9,7,0,4,6,0,5,3] [] [] t47945 = true := by
  decide +kernel
def t47944 : CertTree := (.conflictDup 0 2 6 8)
theorem t47944_ok : checkTreeNode 12 85 10 [1,9,2,0,7,0,4,6,0,5,3] [] [] t47944 = true := by
  decide +kernel
def t47943 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47943_ok : checkTreeNode 12 85 10 [1,0,2,0,7,0,4,6,0,5,3] [9] [] t47943 = true := by
  decide +kernel
def t47942 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t47942_ok : checkTreeNode 12 85 10 [1,0,2,0,0,6,4,9,7,5,3] [] [] t47942 = true := by
  decide +kernel
def t47941 : CertTree := (.conflictDup 4 6 8 11)
theorem t47941_ok : checkTreeNode 12 85 10 [1,0,2,0,9,6,4,0,7,5,3] [] [] t47941 = true := by
  decide +kernel
def t47940 : CertTree := (.dual 10000 [(333,p 0x2e5a0e29061e39481ca3122082),(667,p 0x2e520e21061e39481ca3122082),(1000,p 0x421014a50e1882)] [])
theorem t47940_ok : checkTreeNode 12 85 10 [1,0,2,9,0,6,4,0,7,5,3] [] [] t47940 = true := by
  decide +kernel
def t47939 : CertTree := (.conflictDup 0 3 8 10)
theorem t47939_ok : checkTreeNode 12 85 10 [1,9,2,0,0,6,4,0,7,5,3] [] [] t47939 = true := by
  decide +kernel
def t47938 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t47938_ok : checkTreeNode 12 85 10 [1,0,2,0,0,6,4,0,7,5,3] [9] [] t47938 = true := by
  decide +kernel
def t47937 : CertTree := (.advance 5 7 t83893)
theorem t47937_ok : checkTreeNode 12 85 10 [1,0,2,7,0,6,4,0,0,5,3] [] [] t47937 = true := by
  dsimp only [t47937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83893_ok]
  decide +kernel
def t47936 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47936_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,4,9,7,5,3] [] [] t47936 = true := by
  decide +kernel
def t47935 : CertTree := (.conflictDup 4 6 8 11)
theorem t47935_ok : checkTreeNode 12 85 10 [1,0,2,0,6,9,4,0,7,5,3] [] [] t47935 = true := by
  decide +kernel
def t47934 : CertTree := (.conflictDup 3 5 8 11)
theorem t47934_ok : checkTreeNode 12 85 10 [1,0,2,9,6,0,4,0,7,5,3] [] [] t47934 = true := by
  decide +kernel
def t47933 : CertTree := (.conflictDup 0 3 8 10)
theorem t47933_ok : checkTreeNode 12 85 10 [1,9,2,0,6,0,4,0,7,5,3] [] [] t47933 = true := by
  decide +kernel
def t47932 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t47932_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,4,0,7,5,3] [9] [] t47932 = true := by
  decide +kernel
def t47931 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47931_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,4,7,9,5,3] [] [] t47931 = true := by
  decide +kernel
def t47930 : CertTree := (.branch false t83889 [(1,t83890),(3,t83891),(8,t83892)])
theorem t47930_ok : checkTreeNode 12 85 10 [1,0,2,0,6,9,4,7,0,5,3] [] [] t47930 = true := by
  dsimp only [t47930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83889_ok,t83890_ok,t83891_ok,t83892_ok]
  decide +kernel
def t47929 : CertTree := (.conflictDup 2 4 6 8)
theorem t47929_ok : checkTreeNode 12 85 10 [1,0,2,9,6,0,4,7,0,5,3] [] [] t47929 = true := by
  decide +kernel
def t47928 : CertTree := (.conflictDup 1 3 6 8)
theorem t47928_ok : checkTreeNode 12 85 10 [1,9,2,0,6,0,4,7,0,5,3] [] [] t47928 = true := by
  decide +kernel
def t47927 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t47927_ok : checkTreeNode 12 85 10 [1,0,2,0,6,0,4,7,0,5,3] [9] [] t47927 = true := by
  decide +kernel
def t24528 : CertTree := (.branch false t47948 [(1,t47949),(3,t47950),(5,t47951),(7,t47952)])
theorem t24528_ok : checkTreeNode 12 85 9 [1,0,2,0,7,0,4,0,6,5,3] [] [] t24528 = true := by
  dsimp only [t24528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47948_ok,t47949_ok,t47950_ok,t47951_ok,t47952_ok]
  decide +kernel
def t24527 : CertTree := (.branch false t47943 [(1,t47944),(3,t47945),(5,t47946),(8,t47947)])
theorem t24527_ok : checkTreeNode 12 85 9 [1,0,2,0,7,0,4,6,0,5,3] [] [] t24527 = true := by
  dsimp only [t24527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47943_ok,t47944_ok,t47945_ok,t47946_ok,t47947_ok]
  decide +kernel
def t24526 : CertTree := (.branch false t47938 [(1,t47939),(3,t47940),(4,t47941),(7,t47942)])
theorem t24526_ok : checkTreeNode 12 85 9 [1,0,2,0,0,6,4,0,7,5,3] [] [] t24526 = true := by
  dsimp only [t24526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47938_ok,t47939_ok,t47940_ok,t47941_ok,t47942_ok]
  decide +kernel
def t24525 : CertTree := (.advance 2 4 t47937)
theorem t24525_ok : checkTreeNode 12 85 9 [1,0,2,7,0,6,4,0,0,5,3] [] [] t24525 = true := by
  dsimp only [t24525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47937_ok]
  decide +kernel
def t24524 : CertTree := (.branch false t47932 [(1,t47933),(3,t47934),(5,t47935),(7,t47936)])
theorem t24524_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,4,0,7,5,3] [] [] t24524 = true := by
  dsimp only [t24524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47932_ok,t47933_ok,t47934_ok,t47935_ok,t47936_ok]
  decide +kernel
def t24523 : CertTree := (.branch false t47927 [(1,t47928),(3,t47929),(5,t47930),(8,t47931)])
theorem t24523_ok : checkTreeNode 12 85 9 [1,0,2,0,6,0,4,7,0,5,3] [] [] t24523 = true := by
  dsimp only [t24523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47927_ok,t47928_ok,t47929_ok,t47930_ok,t47931_ok]
  decide +kernel
def t24522 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24522_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,4,7,8,6,3] [] [] t24522 = true := by
  decide +kernel
def t24521 : CertTree := (.dual 10006 [(179,p 0x5cb4a05a4e2d2614929120831e3882),(357,p 0x2e5a502d2714930f1c83162882),(1071,p 0x16948910830e1882),(179,p 0x14948910830e1882)] [])
theorem t24521_ok : checkTreeNode 12 85 9 [1,0,2,0,5,8,4,7,0,6,3] [] [] t24521 = true := by
  decide +kernel
def t24520 : CertTree := (.dual 10002 [(556,p 0x5cb4a05a4e4c8314398818c3162882),(555,p 0x2e5a50292722398a18c4122082),(556,p 0x1cc60e1882)] [])
theorem t24520_ok : checkTreeNode 12 85 9 [1,0,2,8,5,0,4,7,0,6,3] [] [] t24520 = true := by
  decide +kernel
def t24519 : CertTree := (.conflictDup 0 2 9 11)
theorem t24519_ok : checkTreeNode 12 85 9 [1,8,2,0,5,0,4,7,0,6,3] [] [] t24519 = true := by
  decide +kernel
def t24518 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t24518_ok : checkTreeNode 12 85 9 [1,0,2,0,5,0,4,7,0,6,3] [8] [] t24518 = true := by
  decide +kernel
def t11871 : CertTree := (.conflictDup 6 8 8 10)
theorem t11871_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,4,7,6,5,3] [] [] t11871 = true := by
  decide +kernel
def t11870 : CertTree := (.conflictDup 5 7 8 10)
theorem t11870_ok : checkTreeNode 12 85 8 [1,0,2,0,0,7,4,0,6,5,3] [] [] t11870 = true := by
  decide +kernel
def t11869 : CertTree := (.advance 9 11 t24528)
theorem t11869_ok : checkTreeNode 12 85 8 [1,0,2,0,7,0,4,0,6,5,3] [] [] t11869 = true := by
  dsimp only [t11869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24528_ok]
  decide +kernel
def t11868 : CertTree := (.dual 10002 [(417,p 0x5cb41c99e39481ca3162882),(833,p 0x5c941c89e314814a3122082),(417,p 0xf14a50e1882)] [])
theorem t11868_ok : checkTreeNode 12 85 8 [1,0,2,7,0,0,4,0,6,5,3] [] [] t11868 = true := by
  decide +kernel
def t11867 : CertTree := (.conflictDup 0 2 9 11)
theorem t11867_ok : checkTreeNode 12 85 8 [1,7,2,0,0,0,4,0,6,5,3] [] [] t11867 = true := by
  decide +kernel
def t11866 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t11866_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,4,0,6,5,3] [7] [] t11866 = true := by
  decide +kernel
def t11865 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t11865_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,4,6,7,5,3] [] [] t11865 = true := by
  decide +kernel
def t11864 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t11864_ok : checkTreeNode 12 85 8 [1,0,2,0,0,7,4,6,0,5,3] [] [] t11864 = true := by
  decide +kernel
def t11863 : CertTree := (.advance 9 11 t24527)
theorem t11863_ok : checkTreeNode 12 85 8 [1,0,2,0,7,0,4,6,0,5,3] [] [] t11863 = true := by
  dsimp only [t11863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24527_ok]
  decide +kernel
def t11862 : CertTree := (.dual 10000 [(769,p 0xb96940b49c9a2394818a3162882),(385,p 0xb94940949c89a294814a3122082),(384,p 0x1cc60e1882)] [])
theorem t11862_ok : checkTreeNode 12 85 8 [1,0,2,7,0,0,4,6,0,5,3] [] [] t11862 = true := by
  decide +kernel
def t11861 : CertTree := (.conflictDup 0 2 9 11)
theorem t11861_ok : checkTreeNode 12 85 8 [1,7,2,0,0,0,4,6,0,5,3] [] [] t11861 = true := by
  decide +kernel
def t11860 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t11860_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,4,6,0,5,3] [7] [] t11860 = true := by
  decide +kernel
def t11859 : CertTree := (.advance 9 11 t24526)
theorem t11859_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,4,0,7,5,3] [] [] t11859 = true := by
  dsimp only [t11859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24526_ok]
  decide +kernel
def t11858 : CertTree := (.dual 16 [(1,p 0xb96940b49c5a4c44f1c83162882),(2,p 0x525234910830e1882)] [])
theorem t11858_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,4,7,0,5,3] [] [] t11858 = true := by
  decide +kernel
def t11857 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0x2e890838910830e1882)] [])
theorem t11857_ok : checkTreeNode 12 85 8 [1,0,2,0,7,6,4,0,0,5,3] [] [] t11857 = true := by
  decide +kernel
def t11856 : CertTree := (.advance 9 11 t24525)
theorem t11856_ok : checkTreeNode 12 85 8 [1,0,2,7,0,6,4,0,0,5,3] [] [] t11856 = true := by
  dsimp only [t11856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24525_ok]
  decide +kernel
def t11855 : CertTree := (.conflictDup 0 2 9 11)
theorem t11855_ok : checkTreeNode 12 85 8 [1,7,2,0,0,6,4,0,0,5,3] [] [] t11855 = true := by
  decide +kernel
def t11854 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t11854_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,4,0,0,5,3] [7] [] t11854 = true := by
  decide +kernel
def t11853 : CertTree := (.advance 9 11 t24524)
theorem t11853_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,4,0,7,5,3] [] [] t11853 = true := by
  dsimp only [t11853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24524_ok]
  decide +kernel
def t11852 : CertTree := (.advance 9 11 t24523)
theorem t11852_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,4,7,0,5,3] [] [] t11852 = true := by
  dsimp only [t11852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24523_ok]
  decide +kernel
def t11851 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0x2e890838910830e1882)] [])
theorem t11851_ok : checkTreeNode 12 85 8 [1,0,2,0,6,7,4,0,0,5,3] [] [] t11851 = true := by
  decide +kernel
def t11850 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t11850_ok : checkTreeNode 12 85 8 [1,0,2,7,6,0,4,0,0,5,3] [] [] t11850 = true := by
  decide +kernel
def t11849 : CertTree := (.conflictDup 0 2 9 11)
theorem t11849_ok : checkTreeNode 12 85 8 [1,7,2,0,6,0,4,0,0,5,3] [] [] t11849 = true := by
  decide +kernel
def t11848 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t11848_ok : checkTreeNode 12 85 8 [1,0,2,0,6,0,4,0,0,5,3] [7] [] t11848 = true := by
  decide +kernel
def t11847 : CertTree := (.conflictDup 6 8 8 10)
theorem t11847_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,4,7,5,6,3] [] [] t11847 = true := by
  decide +kernel
def t11846 : CertTree := (.conflictDup 5 7 8 10)
theorem t11846_ok : checkTreeNode 12 85 8 [1,0,2,0,0,7,4,0,5,6,3] [] [] t11846 = true := by
  decide +kernel
def t11845 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t11845_ok : checkTreeNode 12 85 8 [1,0,2,0,7,0,4,0,5,6,3] [] [] t11845 = true := by
  decide +kernel
def t11844 : CertTree := (.conflictDup 2 4 9 11)
theorem t11844_ok : checkTreeNode 12 85 8 [1,0,2,7,0,0,4,0,5,6,3] [] [] t11844 = true := by
  decide +kernel
def t11843 : CertTree := (.conflictDup 1 3 9 11)
theorem t11843_ok : checkTreeNode 12 85 8 [1,7,2,0,0,0,4,0,5,6,3] [] [] t11843 = true := by
  decide +kernel
def t11842 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t11842_ok : checkTreeNode 12 85 8 [1,0,2,0,0,0,4,0,5,6,3] [7] [] t11842 = true := by
  decide +kernel
def t11841 : CertTree := (.conflictDup 5 7 9 11)
theorem t11841_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,4,0,5,7,3] [] [] t11841 = true := by
  decide +kernel
def t11840 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t11840_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,4,7,5,0,3] [] [] t11840 = true := by
  decide +kernel
def t11839 : CertTree := (.dual 10006 [(111,p 0x172d492e5a0e2d0616828f1c831a3082),(445,p 0x172d492e520e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t11839_ok : checkTreeNode 12 85 8 [1,0,2,0,7,6,4,0,5,0,3] [] [] t11839 = true := by
  decide +kernel
def t11838 : CertTree := (.dual 10000 [(333,p 0x172d492e520e25061e39481ca3162882),(1000,p 0x172d492e4a0e21061e314814a3122082),(334,p 0x2e5a9214a50e1882)] [])
theorem t11838_ok : checkTreeNode 12 85 8 [1,0,2,7,0,6,4,0,5,0,3] [] [] t11838 = true := by
  decide +kernel
def t11837 : CertTree := (.conflictDup 0 3 5 7)
theorem t11837_ok : checkTreeNode 12 85 8 [1,7,2,0,0,6,4,0,5,0,3] [] [] t11837 = true := by
  decide +kernel
def t11836 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t11836_ok : checkTreeNode 12 85 8 [1,0,2,0,0,6,4,0,5,0,3] [7] [] t11836 = true := by
  decide +kernel
def t11835 : CertTree := (.dual 16 [(1,p 0x5cb41c5a0c44f1c83162882),(1,p 0x22420e34910830e1882),(1,p 0x421034910830e1882)] [])
theorem t11835_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,4,0,6,7,3] [] [] t11835 = true := by
  decide +kernel
def t11834 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t11834_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,4,7,6,0,3] [] [] t11834 = true := by
  decide +kernel
def t11833 : CertTree := (.dual 10006 [(111,p 0x172d492e5a0e2d0616828f1c831a3082),(445,p 0x172d492e520e250612828f1c831a3082),(1111,p 0x5cb524990838910830e1882)] [])
theorem t11833_ok : checkTreeNode 12 85 8 [1,0,2,0,7,5,4,0,6,0,3] [] [] t11833 = true := by
  decide +kernel
def t11832 : CertTree := (.conflictDup 2 4 5 7)
theorem t11832_ok : checkTreeNode 12 85 8 [1,0,2,7,0,5,4,0,6,0,3] [] [] t11832 = true := by
  decide +kernel
def t11831 : CertTree := (.conflictDup 1 3 5 7)
theorem t11831_ok : checkTreeNode 12 85 8 [1,7,2,0,0,5,4,0,6,0,3] [] [] t11831 = true := by
  decide +kernel
def t11830 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t11830_ok : checkTreeNode 12 85 8 [1,0,2,0,0,5,4,0,6,0,3] [7] [] t11830 = true := by
  decide +kernel
def t11829 : CertTree := (.dual 4 [(1,p 0x4c941c78e628b14830e1882)] [])
theorem t11829_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,4,0,7,6,3] [] [] t11829 = true := by
  decide +kernel
def t11828 : CertTree := (.branch false t24518 [(1,t24519),(3,t24520),(5,t24521),(8,t24522)])
theorem t11828_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,4,7,0,6,3] [] [] t11828 = true := by
  dsimp only [t11828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24518_ok,t24519_ok,t24520_ok,t24521_ok,t24522_ok]
  decide +kernel
def t11827 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0x2e890838910830e1882)] [])
theorem t11827_ok : checkTreeNode 12 85 8 [1,0,2,0,5,7,4,0,0,6,3] [] [] t11827 = true := by
  decide +kernel
def t11826 : CertTree := (.conflictDup 2 4 9 11)
theorem t11826_ok : checkTreeNode 12 85 8 [1,0,2,7,5,0,4,0,0,6,3] [] [] t11826 = true := by
  decide +kernel
def t11825 : CertTree := (.conflictDup 1 3 9 11)
theorem t11825_ok : checkTreeNode 12 85 8 [1,7,2,0,5,0,4,0,0,6,3] [] [] t11825 = true := by
  decide +kernel
def t11824 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t11824_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,4,0,0,6,3] [7] [] t11824 = true := by
  decide +kernel
def t11823 : CertTree := (.conflictDup 6 8 9 11)
theorem t11823_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,4,6,0,7,3] [] [] t11823 = true := by
  decide +kernel
def t11822 : CertTree := (.dual 9998 [(526,p 0x172d4916a40b51c990628f1883162882),(181,p 0x172d4916a40b51c990628b1483162882),(115,p 0x172d4916a40b51c990628b1483122082),(181,p 0x172d4916a40b51c890628b1483122082),(148,p 0x2d4a10630910830e1882),(148,p 0xb528418c10840e1882),(543,p 0xb528318c10840a1082),(148,p 0x5a9418c60a1082)] [])
theorem t11822_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,4,6,7,0,3] [] [] t11822 = true := by
  decide +kernel
def t11821 : CertTree := (.dual 40 [(1,p 0x175cb4a05a4e2d2614929120831e3882),(2,p 0x5d72d2812938d1483122082),(4,p 0x2e5a5214840e1882)] [])
theorem t11821_ok : checkTreeNode 12 85 8 [1,0,2,0,5,7,4,6,0,0,3] [] [] t11821 = true := by
  decide +kernel
def t11820 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398818c3162882),(1,p 0xbae5a50252722398a18c4122082),(2,p 0x5d72d2822398a18c4122082),(3,p 0xb96948f18c50e1882),(1,p 0x5a9418c60a1082)] [])
theorem t11820_ok : checkTreeNode 12 85 8 [1,0,2,7,5,0,4,6,0,0,3] [] [] t11820 = true := by
  decide +kernel
def t11819 : CertTree := (.conflictDup 0 3 6 8)
theorem t11819_ok : checkTreeNode 12 85 8 [1,7,2,0,5,0,4,6,0,0,3] [] [] t11819 = true := by
  decide +kernel
def t11818 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f1883162882),(1,p 0x2eb96940949c88e628d1483122082),(2,p 0x175cb4a088e628d1083122082),(3,p 0x172d291e318a14840e1882),(1,p 0xb528318c10840a1082)] [])
theorem t11818_ok : checkTreeNode 12 85 8 [1,0,2,0,5,0,4,6,0,0,3] [7] [] t11818 = true := by
  decide +kernel
def t4876 : CertTree := (.branch false t11866 [(1,t11867),(3,t11868),(4,t11869),(5,t11870),(7,t11871)])
theorem t4876_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,4,0,6,5,3] [] [] t4876 = true := by
  dsimp only [t4876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11866_ok,t11867_ok,t11868_ok,t11869_ok,t11870_ok,t11871_ok]
  decide +kernel
def t4875 : CertTree := (.branch false t11860 [(1,t11861),(3,t11862),(4,t11863),(5,t11864),(8,t11865)])
theorem t4875_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,4,6,0,5,3] [] [] t4875 = true := by
  dsimp only [t4875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11860_ok,t11861_ok,t11862_ok,t11863_ok,t11864_ok,t11865_ok]
  decide +kernel
def t4874 : CertTree := (.branch false t11854 [(1,t11855),(3,t11856),(4,t11857),(7,t11858),(8,t11859)])
theorem t4874_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,4,0,0,5,3] [] [] t4874 = true := by
  dsimp only [t4874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11854_ok,t11855_ok,t11856_ok,t11857_ok,t11858_ok,t11859_ok]
  decide +kernel
def t4873 : CertTree := (.branch false t11848 [(1,t11849),(3,t11850),(5,t11851),(7,t11852),(8,t11853)])
theorem t4873_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,4,0,0,5,3] [] [] t4873 = true := by
  dsimp only [t4873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11848_ok,t11849_ok,t11850_ok,t11851_ok,t11852_ok,t11853_ok]
  decide +kernel
def t4872 : CertTree := (.conflictDup 2 4 9 11)
theorem t4872_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,4,0,0,5,3] [] [] t4872 = true := by
  decide +kernel
def t4871 : CertTree := (.conflictDup 1 3 9 11)
theorem t4871_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,4,0,0,5,3] [] [] t4871 = true := by
  decide +kernel
def t4870 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t4870_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,4,0,0,5,3] [6] [] t4870 = true := by
  decide +kernel
def t4869 : CertTree := (.branch false t11842 [(1,t11843),(3,t11844),(4,t11845),(5,t11846),(7,t11847)])
theorem t4869_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,4,0,5,6,3] [] [] t4869 = true := by
  dsimp only [t4869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11842_ok,t11843_ok,t11844_ok,t11845_ok,t11846_ok,t11847_ok]
  decide +kernel
def t4868 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t4868_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,4,6,5,0,3] [] [] t4868 = true := by
  decide +kernel
def t4867 : CertTree := (.branch false t11836 [(1,t11837),(3,t11838),(4,t11839),(7,t11840),(9,t11841)])
theorem t4867_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,4,0,5,0,3] [] [] t4867 = true := by
  dsimp only [t4867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11836_ok,t11837_ok,t11838_ok,t11839_ok,t11840_ok,t11841_ok]
  decide +kernel
def t4866 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t4866_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,4,0,5,0,3] [] [] t4866 = true := by
  decide +kernel
def t4865 : CertTree := (.dual 10002 [(417,p 0x2e5a925cb41c99e39481ca3162882),(833,p 0x2e5a925c941c89e314814a3122082),(417,p 0xb96a48f14a50e1882)] [])
theorem t4865_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,4,0,5,0,3] [] [] t4865 = true := by
  decide +kernel
def t4864 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c79e58a41842082102),(1,p 0xb96a49325071e7922106)] [])
theorem t4864_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,4,0,5,0,3] [] [] t4864 = true := by
  decide +kernel
def t4863 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t4863_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,4,0,5,0,3] [6] [] t4863 = true := by
  decide +kernel
def t4862 : CertTree := (.conflictDup 6 8 9 11)
theorem t4862_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,4,5,0,6,3] [] [] t4862 = true := by
  decide +kernel
def t4861 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t4861_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,4,5,6,0,3] [] [] t4861 = true := by
  decide +kernel
def t4860 : CertTree := (.dual 10000 [(588,p 0x2eb96940b49c5a4c44f1c831a2882),(588,p 0x2e5a5234910830e1882),(589,p 0x2e525234910830e1882)] [])
theorem t4860_ok : checkTreeNode 12 85 7 [1,0,2,0,0,6,4,5,0,0,3] [] [] t4860 = true := by
  decide +kernel
def t4859 : CertTree := (.dual 9998 [(56,p 0x2eb96940b49cb92628f1c83162882),(678,p 0x2eb96940b49c990628f1883162882),(311,p 0x2eb96940a49c890628b1483122082),(565,p 0x5a9418c60e1882)] [])
theorem t4859_ok : checkTreeNode 12 85 7 [1,0,2,0,6,0,4,5,0,0,3] [] [] t4859 = true := by
  decide +kernel
def t4858 : CertTree := (.dual 10000 [(638,p 0x2eb96940b49c9a2394818a3162882),(107,p 0x2eb96940b49c9a2294814a3162882),(106,p 0x2eb96940b49c8a2294814a3162882),(106,p 0x2eb96940b49c8a2294814a3122082),(320,p 0xb92949114a50e1882),(319,p 0xb92948f14a50e1882)] [])
theorem t4858_ok : checkTreeNode 12 85 7 [1,0,2,6,0,0,4,5,0,0,3] [] [] t4858 = true := by
  decide +kernel
def t4857 : CertTree := (.conflictDup 0 3 6 8)
theorem t4857_ok : checkTreeNode 12 85 7 [1,6,2,0,0,0,4,5,0,0,3] [] [] t4857 = true := by
  decide +kernel
def t4856 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f1883162882),(1,p 0x5d72d281293913cd1483122082),(2,p 0x2eb9694113cd1083122082),(3,p 0x2e5a523cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t4856_ok : checkTreeNode 12 85 7 [1,0,2,0,0,0,4,5,0,0,3] [6] [] t4856 = true := by
  decide +kernel
def t4855 : CertTree := (.conflictDup 5 7 9 11)
theorem t4855_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,4,0,0,6,3] [] [] t4855 = true := by
  decide +kernel
def t4854 : CertTree := (.branch false t11830 [(1,t11831),(3,t11832),(4,t11833),(7,t11834),(9,t11835)])
theorem t4854_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,4,0,6,0,3] [] [] t4854 = true := by
  dsimp only [t4854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11830_ok,t11831_ok,t11832_ok,t11833_ok,t11834_ok,t11835_ok]
  decide +kernel
def t4853 : CertTree := (.dual 10000 [(588,p 0x2eb96940b49c5a4c44f1c831a2882),(588,p 0x2e5a5234910830e1882),(589,p 0x2e525234910830e1882)] [])
theorem t4853_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,4,6,0,0,3] [] [] t4853 = true := by
  decide +kernel
def t4852 : CertTree := (.dual 10000 [(588,p 0x2ebae5a0e2d0610828f1c831a2882),(588,p 0xbae890838910830e1882),(589,p 0xbaa890838910830e1882)] [])
theorem t4852_ok : checkTreeNode 12 85 7 [1,0,2,0,6,5,4,0,0,0,3] [] [] t4852 = true := by
  decide +kernel
def t4851 : CertTree := (.dual 10003 [(417,p 0x2ebae520e25061e39481ca3122082),(625,p 0x2ebaa4a0e21061e314818a3122082),(625,p 0x175d3210710830d14a4122082)] [])
theorem t4851_ok : checkTreeNode 12 85 7 [1,0,2,6,0,5,4,0,0,0,3] [] [] t4851 = true := by
  decide +kernel
def t4850 : CertTree := (.conflictDup 0 3 5 7)
theorem t4850_ok : checkTreeNode 12 85 7 [1,6,2,0,0,5,4,0,0,0,3] [] [] t4850 = true := by
  decide +kernel
def t4849 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f1883162882),(1,p 0x5d75c941c420c3cd1483122082),(2,p 0x5d75c841c420c3cd1083122082),(3,p 0xbae890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t4849_ok : checkTreeNode 12 85 7 [1,0,2,0,0,5,4,0,0,0,3] [6] [] t4849 = true := by
  decide +kernel
def t4848 : CertTree := (.branch false t11824 [(1,t11825),(3,t11826),(5,t11827),(7,t11828),(8,t11829)])
theorem t4848_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,4,0,0,6,3] [] [] t4848 = true := by
  dsimp only [t4848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11824_ok,t11825_ok,t11826_ok,t11827_ok,t11828_ok,t11829_ok]
  decide +kernel
def t4847 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t4847_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,4,0,6,0,3] [] [] t4847 = true := by
  decide +kernel
def t4846 : CertTree := (.branch false t11818 [(1,t11819),(3,t11820),(5,t11821),(8,t11822),(9,t11823)])
theorem t4846_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,4,6,0,0,3] [] [] t4846 = true := by
  dsimp only [t4846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11818_ok,t11819_ok,t11820_ok,t11821_ok,t11822_ok,t11823_ok]
  decide +kernel
def t4845 : CertTree := (.dual 10000 [(588,p 0x2ebae5a0e2d0610828f1c831a2882),(588,p 0xbae890838910830e1882),(589,p 0xbaa890838910830e1882)] [])
theorem t4845_ok : checkTreeNode 12 85 7 [1,0,2,0,5,6,4,0,0,0,3] [] [] t4845 = true := by
  decide +kernel
def t4844 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398818c3162882),(1,p 0x175d7250722398a18c4122082),(2,p 0x175d7210722398a18c4122082),(3,p 0xbae890838f18c50e1882),(1,p 0xb528421018c60a1082)] [])
theorem t4844_ok : checkTreeNode 12 85 7 [1,0,2,6,5,0,4,0,0,0,3] [] [] t4844 = true := by
  decide +kernel
def t4843 : CertTree := (.dual 8 [(1,p 0x2eba64a0e44731458a41852082902),(1,p 0x174c8420318c),(2,p 0x154c8420318c)] [])
theorem t4843_ok : checkTreeNode 12 85 7 [1,6,2,0,5,0,4,0,0,0,3] [] [] t4843 = true := by
  decide +kernel
def t4842 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f1883162882),(1,p 0x5d75c941c88e628d1483122082),(2,p 0x5d75c841c88e628d1083122082),(3,p 0x175d121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t4842_ok : checkTreeNode 12 85 7 [1,0,2,0,5,0,4,0,0,0,3] [6] [] t4842 = true := by
  decide +kernel
def t1709 : CertTree := (.branch false t4870 [(1,t4871),(3,t4872),(4,t4873),(5,t4874),(7,t4875),(8,t4876)])
theorem t1709_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,4,0,0,5,3] [] [] t1709 = true := by
  dsimp only [t1709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4870_ok,t4871_ok,t4872_ok,t4873_ok,t4874_ok,t4875_ok,t4876_ok]
  decide +kernel
def t1708 : CertTree := (.branch false t4863 [(1,t4864),(3,t4865),(4,t4866),(5,t4867),(7,t4868),(9,t4869)])
theorem t1708_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,4,0,5,0,3] [] [] t1708 = true := by
  dsimp only [t1708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4863_ok,t4864_ok,t4865_ok,t4866_ok,t4867_ok,t4868_ok,t4869_ok]
  decide +kernel
def t1707 : CertTree := (.branch false t4856 [(1,t4857),(3,t4858),(4,t4859),(5,t4860),(8,t4861),(9,t4862)])
theorem t1707_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,4,5,0,0,3] [] [] t1707 = true := by
  dsimp only [t1707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4856_ok,t4857_ok,t4858_ok,t4859_ok,t4860_ok,t4861_ok,t4862_ok]
  decide +kernel
def t1706 : CertTree := (.branch false t4849 [(1,t4850),(3,t4851),(4,t4852),(7,t4853),(8,t4854),(9,t4855)])
theorem t1706_ok : checkTreeNode 12 85 6 [1,0,2,0,0,5,4,0,0,0,3] [] [] t1706 = true := by
  dsimp only [t1706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4849_ok,t4850_ok,t4851_ok,t4852_ok,t4853_ok,t4854_ok,t4855_ok]
  decide +kernel
def t1705 : CertTree := (.branch false t4842 [(1,t4843),(3,t4844),(5,t4845),(7,t4846),(8,t4847),(9,t4848)])
theorem t1705_ok : checkTreeNode 12 85 6 [1,0,2,0,5,0,4,0,0,0,3] [] [] t1705 = true := by
  dsimp only [t1705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4842_ok,t4843_ok,t4844_ok,t4845_ok,t4846_ok,t4847_ok,t4848_ok]
  decide +kernel
def t1704 : CertTree := (.dual 10002 [(833,p 0x5d75c941c89e314814a3122082),(834,p 0x5d74c941c89e314814a3122082)] [])
theorem t1704_ok : checkTreeNode 12 85 6 [1,0,2,5,0,0,4,0,0,0,3] [] [] t1704 = true := by
  decide +kernel
def t1703 : CertTree := (.dual 10003 [(1429,p 0x5d754941c89e58a41852082102),(1428,p 0x5d321081e294a)] [])
theorem t1703_ok : checkTreeNode 12 85 6 [1,5,2,0,0,0,4,0,0,0,3] [] [] t1703 = true := by
  decide +kernel
def t1702 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f1883162882),(1,p 0xbaeb9283913cd1483122082),(2,p 0xbaeb9083913cd1083122082),(3,p 0x2eba2420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t1702_ok : checkTreeNode 12 85 6 [1,0,2,0,0,0,4,0,0,0,3] [5] [] t1702 = true := by
  decide +kernel
def t440 : CertTree := (.branch false t1702 [(1,t1703),(3,t1704),(4,t1705),(5,t1706),(7,t1707),(8,t1708),(9,t1709)])
theorem t440_ok : checkTreeNode 12 85 5 [1,0,2,0,0,0,4,0,0,0,3] [] [] t440 = true := by
  dsimp only [t440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1702_ok,t1703_ok,t1704_ok,t1705_ok,t1706_ok,t1707_ok,t1708_ok,t1709_ok]
  decide +kernel
end Pure12L85
