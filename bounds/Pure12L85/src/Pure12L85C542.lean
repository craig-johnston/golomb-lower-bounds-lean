import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t190964 : CertTree := (.conflictDup 4 7 7 11)
theorem t190964_ok : checkTreeNode 12 85 14 [1,0,4,6,12,8,7,13,9,2,3] [] [] t190964 = true := by
  decide +kernel
def t190963 : CertTree := (.conflictDup 0 2 8 11)
theorem t190963_ok : checkTreeNode 12 85 14 [1,13,4,6,12,8,7,0,9,2,3] [] [] t190963 = true := by
  decide +kernel
def t190962 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t190962_ok : checkTreeNode 12 85 14 [1,0,4,6,12,8,7,0,9,2,3] [13] [] t190962 = true := by
  decide +kernel
def t166044 : CertTree := (.dual 10002 [(357,p 0x22314814a3122082),(1072,p 0x1e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t166044_ok : checkTreeNode 12 85 13 [1,0,4,6,0,8,7,12,9,2,3] [] [] t166044 = true := by
  decide +kernel
def t166043 : CertTree := (.branch false t190962 [(1,t190963),(7,t190964)])
theorem t166043_ok : checkTreeNode 12 85 13 [1,0,4,6,12,8,7,0,9,2,3] [] [] t166043 = true := by
  dsimp only [t166043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190962_ok,t190963_ok,t190964_ok]
  decide +kernel
def t166042 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t166042_ok : checkTreeNode 12 85 13 [1,12,4,6,0,8,7,0,9,2,3] [] [] t166042 = true := by
  decide +kernel
def t166041 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t166041_ok : checkTreeNode 12 85 13 [1,0,4,6,0,8,7,0,9,2,3] [12] [] t166041 = true := by
  decide +kernel
def t166040 : CertTree := (.dual 10000 [(60,p 0x1e39481ca3162882),(181,p 0x1e39481ca3122082),(1205,p 0x1e314814a3122082),(120,p 0xd14a4122082),(121,p 0x14a50e1882)] [])
theorem t166040_ok : checkTreeNode 12 85 13 [1,0,4,6,0,7,8,12,9,2,3] [] [] t166040 = true := by
  decide +kernel
def t166039 : CertTree := (.dual 6 [(1,p 0x2e420e2106122082)] [])
theorem t166039_ok : checkTreeNode 12 85 13 [1,0,4,6,12,7,8,0,9,2,3] [] [] t166039 = true := by
  decide +kernel
def t166038 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t166038_ok : checkTreeNode 12 85 13 [1,12,4,6,0,7,8,0,9,2,3] [] [] t166038 = true := by
  decide +kernel
def t166037 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t166037_ok : checkTreeNode 12 85 13 [1,0,4,6,0,7,8,0,9,2,3] [12] [] t166037 = true := by
  decide +kernel
def t129924 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t129924_ok : checkTreeNode 12 85 12 [1,0,4,6,0,9,8,7,11,2,3] [] [] t129924 = true := by
  decide +kernel
def t129923 : CertTree := (.conflictDup 3 5 5 7)
theorem t129923_ok : checkTreeNode 12 85 12 [1,0,4,6,11,9,8,7,0,2,3] [] [] t129923 = true := by
  decide +kernel
def t129922 : CertTree := (.conflictDup 1 3 6 8)
theorem t129922_ok : checkTreeNode 12 85 12 [1,11,4,6,0,9,8,7,0,2,3] [] [] t129922 = true := by
  decide +kernel
def t129921 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t129921_ok : checkTreeNode 12 85 12 [1,0,4,6,0,9,8,7,0,2,3] [11] [] t129921 = true := by
  decide +kernel
def t129920 : CertTree := (.conflictDup 6 8 8 11)
theorem t129920_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,9,7,11,2,3] [] [] t129920 = true := by
  decide +kernel
def t129919 : CertTree := (.conflictDup 3 5 5 7)
theorem t129919_ok : checkTreeNode 12 85 12 [1,0,4,6,11,8,9,7,0,2,3] [] [] t129919 = true := by
  decide +kernel
def t129918 : CertTree := (.conflictDup 0 3 6 8)
theorem t129918_ok : checkTreeNode 12 85 12 [1,11,4,6,0,8,9,7,0,2,3] [] [] t129918 = true := by
  decide +kernel
def t129917 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t129917_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,9,7,0,2,3] [11] [] t129917 = true := by
  decide +kernel
def t129916 : CertTree := (.conflictDup 5 7 8 11)
theorem t129916_ok : checkTreeNode 12 85 12 [1,0,4,6,0,9,7,8,11,2,3] [] [] t129916 = true := by
  decide +kernel
def t129915 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t129915_ok : checkTreeNode 12 85 12 [1,0,4,6,11,9,7,8,0,2,3] [] [] t129915 = true := by
  decide +kernel
def t129914 : CertTree := (.conflictDup 1 3 6 8)
theorem t129914_ok : checkTreeNode 12 85 12 [1,11,4,6,0,9,7,8,0,2,3] [] [] t129914 = true := by
  decide +kernel
def t129913 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t129913_ok : checkTreeNode 12 85 12 [1,0,4,6,0,9,7,8,0,2,3] [11] [] t129913 = true := by
  decide +kernel
def t129912 : CertTree := (.branch false t166041 [(1,t166042),(4,t166043),(7,t166044)])
theorem t129912_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,7,0,9,2,3] [] [] t129912 = true := by
  dsimp only [t129912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166041_ok,t166042_ok,t166043_ok,t166044_ok]
  decide +kernel
def t129911 : CertTree := (.conflictDup 6 8 8 11)
theorem t129911_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,7,9,11,2,3] [] [] t129911 = true := by
  decide +kernel
def t129910 : CertTree := (.dual 10002 [(213,p 0x5cb4a05a4e2526162882),(425,p 0x2e5a502d27162882),(213,p 0x2e5a502d27162082),(426,p 0x2e4a502527122082),(425,p 0xa1082)] [])
theorem t129910_ok : checkTreeNode 12 85 12 [1,0,4,6,11,8,7,9,0,2,3] [] [] t129910 = true := by
  decide +kernel
def t129909 : CertTree := (.conflictDup 0 3 6 8)
theorem t129909_ok : checkTreeNode 12 85 12 [1,11,4,6,0,8,7,9,0,2,3] [] [] t129909 = true := by
  decide +kernel
def t129908 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t129908_ok : checkTreeNode 12 85 12 [1,0,4,6,0,8,7,9,0,2,3] [11] [] t129908 = true := by
  decide +kernel
def t129907 : CertTree := (.conflictDup 5 7 8 11)
theorem t129907_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,9,8,11,2,3] [] [] t129907 = true := by
  decide +kernel
def t129906 : CertTree := (.conflictDup 3 5 6 8)
theorem t129906_ok : checkTreeNode 12 85 12 [1,0,4,6,11,7,9,8,0,2,3] [] [] t129906 = true := by
  decide +kernel
def t129905 : CertTree := (.conflictDup 0 3 5 7)
theorem t129905_ok : checkTreeNode 12 85 12 [1,11,4,6,0,7,9,8,0,2,3] [] [] t129905 = true := by
  decide +kernel
def t129904 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t129904_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,9,8,0,2,3] [11] [] t129904 = true := by
  decide +kernel
def t129903 : CertTree := (.branch false t166037 [(1,t166038),(4,t166039),(7,t166040)])
theorem t129903_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,8,0,9,2,3] [] [] t129903 = true := by
  dsimp only [t129903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166037_ok,t166038_ok,t166039_ok,t166040_ok]
  decide +kernel
def t129902 : CertTree := (.dual 10002 [(357,p 0x22314814a3122082),(1072,p 0x1e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t129902_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,8,9,11,2,3] [] [] t129902 = true := by
  decide +kernel
def t129901 : CertTree := (.conflictDup 3 5 6 8)
theorem t129901_ok : checkTreeNode 12 85 12 [1,0,4,6,11,7,8,9,0,2,3] [] [] t129901 = true := by
  decide +kernel
def t129900 : CertTree := (.conflictDup 1 3 5 7)
theorem t129900_ok : checkTreeNode 12 85 12 [1,11,4,6,0,7,8,9,0,2,3] [] [] t129900 = true := by
  decide +kernel
def t129899 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t129899_ok : checkTreeNode 12 85 12 [1,0,4,6,0,7,8,9,0,2,3] [11] [] t129899 = true := by
  decide +kernel
def t92198 : CertTree := (.branch false t129921 [(1,t129922),(4,t129923),(8,t129924)])
theorem t92198_ok : checkTreeNode 12 85 11 [1,0,4,6,0,9,8,7,0,2,3] [] [] t92198 = true := by
  dsimp only [t92198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129921_ok,t129922_ok,t129923_ok,t129924_ok]
  decide +kernel
def t92197 : CertTree := (.branch false t129917 [(1,t129918),(4,t129919),(8,t129920)])
theorem t92197_ok : checkTreeNode 12 85 11 [1,0,4,6,0,8,9,7,0,2,3] [] [] t92197 = true := by
  dsimp only [t92197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129917_ok,t129918_ok,t129919_ok,t129920_ok]
  decide +kernel
def t92196 : CertTree := (.branch false t129913 [(1,t129914),(4,t129915),(8,t129916)])
theorem t92196_ok : checkTreeNode 12 85 11 [1,0,4,6,0,9,7,8,0,2,3] [] [] t92196 = true := by
  dsimp only [t92196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129913_ok,t129914_ok,t129915_ok,t129916_ok]
  decide +kernel
def t92195 : CertTree := (.advance 8 10 t129912)
theorem t92195_ok : checkTreeNode 12 85 11 [1,0,4,6,0,8,7,0,9,2,3] [] [] t92195 = true := by
  dsimp only [t92195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129912_ok]
  decide +kernel
def t92194 : CertTree := (.branch false t129908 [(1,t129909),(4,t129910),(8,t129911)])
theorem t92194_ok : checkTreeNode 12 85 11 [1,0,4,6,0,8,7,9,0,2,3] [] [] t92194 = true := by
  dsimp only [t92194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129908_ok,t129909_ok,t129910_ok,t129911_ok]
  decide +kernel
def t92193 : CertTree := (.branch false t129904 [(1,t129905),(4,t129906),(8,t129907)])
theorem t92193_ok : checkTreeNode 12 85 11 [1,0,4,6,0,7,9,8,0,2,3] [] [] t92193 = true := by
  dsimp only [t92193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129904_ok,t129905_ok,t129906_ok,t129907_ok]
  decide +kernel
def t92192 : CertTree := (.advance 8 10 t129903)
theorem t92192_ok : checkTreeNode 12 85 11 [1,0,4,6,0,7,8,0,9,2,3] [] [] t92192 = true := by
  dsimp only [t92192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129903_ok]
  decide +kernel
def t92191 : CertTree := (.branch false t129899 [(1,t129900),(4,t129901),(8,t129902)])
theorem t92191_ok : checkTreeNode 12 85 11 [1,0,4,6,0,7,8,9,0,2,3] [] [] t92191 = true := by
  dsimp only [t92191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129899_ok,t129900_ok,t129901_ok,t129902_ok]
  decide +kernel
def t55728 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55728_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,8,7,9,2,3] [] [] t55728 = true := by
  decide +kernel
def t55727 : CertTree := (.advance 2 4 t92198)
theorem t55727_ok : checkTreeNode 12 85 10 [1,0,4,6,0,9,8,7,0,2,3] [] [] t55727 = true := by
  dsimp only [t55727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92198_ok]
  decide +kernel
def t55726 : CertTree := (.conflictDup 3 5 6 8)
theorem t55726_ok : checkTreeNode 12 85 10 [1,0,4,6,9,0,8,7,0,2,3] [] [] t55726 = true := by
  decide +kernel
def t55725 : CertTree := (.conflictDup 0 2 2 4)
theorem t55725_ok : checkTreeNode 12 85 10 [1,9,4,6,0,0,8,7,0,2,3] [] [] t55725 = true := by
  decide +kernel
def t55724 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55724_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,8,7,0,2,3] [9] [] t55724 = true := by
  decide +kernel
def t55723 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t55723_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,0,7,9,2,3] [] [] t55723 = true := by
  decide +kernel
def t55722 : CertTree := (.advance 2 4 t92197)
theorem t55722_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,9,7,0,2,3] [] [] t55722 = true := by
  dsimp only [t55722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92197_ok]
  decide +kernel
def t55721 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55721_ok : checkTreeNode 12 85 10 [1,0,4,6,9,8,0,7,0,2,3] [] [] t55721 = true := by
  decide +kernel
def t55720 : CertTree := (.conflictDup 0 2 2 4)
theorem t55720_ok : checkTreeNode 12 85 10 [1,9,4,6,0,8,0,7,0,2,3] [] [] t55720 = true := by
  decide +kernel
def t55719 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55719_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,0,7,0,2,3] [9] [] t55719 = true := by
  decide +kernel
def t55718 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55718_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,7,8,9,2,3] [] [] t55718 = true := by
  decide +kernel
def t55717 : CertTree := (.advance 2 4 t92196)
theorem t55717_ok : checkTreeNode 12 85 10 [1,0,4,6,0,9,7,8,0,2,3] [] [] t55717 = true := by
  dsimp only [t55717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92196_ok]
  decide +kernel
def t55716 : CertTree := (.conflictDup 3 5 6 8)
theorem t55716_ok : checkTreeNode 12 85 10 [1,0,4,6,9,0,7,8,0,2,3] [] [] t55716 = true := by
  decide +kernel
def t55715 : CertTree := (.conflictDup 0 2 2 4)
theorem t55715_ok : checkTreeNode 12 85 10 [1,9,4,6,0,0,7,8,0,2,3] [] [] t55715 = true := by
  decide +kernel
def t55714 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55714_ok : checkTreeNode 12 85 10 [1,0,4,6,0,0,7,8,0,2,3] [9] [] t55714 = true := by
  decide +kernel
def t55713 : CertTree := (.advance 2 4 t92195)
theorem t55713_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,7,0,9,2,3] [] [] t55713 = true := by
  dsimp only [t55713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92195_ok]
  decide +kernel
def t55712 : CertTree := (.advance 2 4 t92194)
theorem t55712_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,7,9,0,2,3] [] [] t55712 = true := by
  dsimp only [t55712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92194_ok]
  decide +kernel
def t55711 : CertTree := (.conflictDup 3 5 5 7)
theorem t55711_ok : checkTreeNode 12 85 10 [1,0,4,6,9,8,7,0,0,2,3] [] [] t55711 = true := by
  decide +kernel
def t55710 : CertTree := (.conflictDup 0 2 2 4)
theorem t55710_ok : checkTreeNode 12 85 10 [1,9,4,6,0,8,7,0,0,2,3] [] [] t55710 = true := by
  decide +kernel
def t55709 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t55709_ok : checkTreeNode 12 85 10 [1,0,4,6,0,8,7,0,0,2,3] [9] [] t55709 = true := by
  decide +kernel
def t55708 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t55708_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,0,8,9,2,3] [] [] t55708 = true := by
  decide +kernel
def t55707 : CertTree := (.advance 2 4 t92193)
theorem t55707_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,9,8,0,2,3] [] [] t55707 = true := by
  dsimp only [t55707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92193_ok]
  decide +kernel
def t55706 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55706_ok : checkTreeNode 12 85 10 [1,0,4,6,9,7,0,8,0,2,3] [] [] t55706 = true := by
  decide +kernel
def t55705 : CertTree := (.conflictDup 0 2 2 4)
theorem t55705_ok : checkTreeNode 12 85 10 [1,9,4,6,0,7,0,8,0,2,3] [] [] t55705 = true := by
  decide +kernel
def t55704 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55704_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,0,8,0,2,3] [9] [] t55704 = true := by
  decide +kernel
def t55703 : CertTree := (.advance 2 4 t92192)
theorem t55703_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,8,0,9,2,3] [] [] t55703 = true := by
  dsimp only [t55703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92192_ok]
  decide +kernel
def t55702 : CertTree := (.advance 2 4 t92191)
theorem t55702_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,8,9,0,2,3] [] [] t55702 = true := by
  dsimp only [t55702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92191_ok]
  decide +kernel
def t55701 : CertTree := (.conflictDup 3 5 5 7)
theorem t55701_ok : checkTreeNode 12 85 10 [1,0,4,6,9,7,8,0,0,2,3] [] [] t55701 = true := by
  decide +kernel
def t55700 : CertTree := (.conflictDup 0 2 2 4)
theorem t55700_ok : checkTreeNode 12 85 10 [1,9,4,6,0,7,8,0,0,2,3] [] [] t55700 = true := by
  decide +kernel
def t55699 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t55699_ok : checkTreeNode 12 85 10 [1,0,4,6,0,7,8,0,0,2,3] [9] [] t55699 = true := by
  decide +kernel
def t29844 : CertTree := (.conflictDup 2 4 8 10)
theorem t29844_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,0,7,8,2,3] [] [] t29844 = true := by
  decide +kernel
def t29843 : CertTree := (.branch false t55724 [(1,t55725),(4,t55726),(5,t55727),(8,t55728)])
theorem t29843_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,8,7,0,2,3] [] [] t29843 = true := by
  dsimp only [t29843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55724_ok,t55725_ok,t55726_ok,t55727_ok,t55728_ok]
  decide +kernel
def t29842 : CertTree := (.branch false t55719 [(1,t55720),(4,t55721),(6,t55722),(8,t55723)])
theorem t29842_ok : checkTreeNode 12 85 9 [1,0,4,6,0,8,0,7,0,2,3] [] [] t29842 = true := by
  dsimp only [t29842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55719_ok,t55720_ok,t55721_ok,t55722_ok,t55723_ok]
  decide +kernel
def t29841 : CertTree := (.dual 10002 [(385,p 0xb9694174c8314398818c3162882),(769,p 0xb969415447314318818c3162882),(384,p 0xf18c60a1082)] [])
theorem t29841_ok : checkTreeNode 12 85 9 [1,0,4,6,8,0,0,7,0,2,3] [] [] t29841 = true := by
  decide +kernel
def t29840 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513462902946),(1666,p 0x89a294a)] [])
theorem t29840_ok : checkTreeNode 12 85 9 [1,8,4,6,0,0,0,7,0,2,3] [] [] t29840 = true := by
  decide +kernel
def t29839 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t29839_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,0,7,0,2,3] [8] [] t29839 = true := by
  decide +kernel
def t29838 : CertTree := (.conflictDup 2 4 8 10)
theorem t29838_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,7,0,8,2,3] [] [] t29838 = true := by
  decide +kernel
def t29837 : CertTree := (.branch false t55714 [(1,t55715),(4,t55716),(5,t55717),(8,t55718)])
theorem t29837_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,7,8,0,2,3] [] [] t29837 = true := by
  dsimp only [t29837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55714_ok,t55715_ok,t55716_ok,t55717_ok,t55718_ok]
  decide +kernel
def t29836 : CertTree := (.branch false t55709 [(1,t55710),(4,t55711),(7,t55712),(8,t55713)])
theorem t29836_ok : checkTreeNode 12 85 9 [1,0,4,6,0,8,7,0,0,2,3] [] [] t29836 = true := by
  dsimp only [t29836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55709_ok,t55710_ok,t55711_ok,t55712_ok,t55713_ok]
  decide +kernel
def t29835 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29835_ok : checkTreeNode 12 85 9 [1,0,4,6,8,0,7,0,0,2,3] [] [] t29835 = true := by
  decide +kernel
def t29834 : CertTree := (.dual 10001 [(1667,p 0x1744841c79a2948),(1666,p 0x1744841c7962948),(834,p 0x1121071e294a),(833,p 0x44841c294a)] [])
theorem t29834_ok : checkTreeNode 12 85 9 [1,8,4,6,0,0,7,0,0,2,3] [] [] t29834 = true := by
  decide +kernel
def t29833 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t29833_ok : checkTreeNode 12 85 9 [1,0,4,6,0,0,7,0,0,2,3] [8] [] t29833 = true := by
  decide +kernel
def t29832 : CertTree := (.conflictDup 2 4 8 10)
theorem t29832_ok : checkTreeNode 12 85 9 [1,0,4,6,0,7,0,0,8,2,3] [] [] t29832 = true := by
  decide +kernel
def t29831 : CertTree := (.branch false t55704 [(1,t55705),(4,t55706),(6,t55707),(8,t55708)])
theorem t29831_ok : checkTreeNode 12 85 9 [1,0,4,6,0,7,0,8,0,2,3] [] [] t29831 = true := by
  dsimp only [t29831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55704_ok,t55705_ok,t55706_ok,t55707_ok,t55708_ok]
  decide +kernel
def t29830 : CertTree := (.branch false t55699 [(1,t55700),(4,t55701),(7,t55702),(8,t55703)])
theorem t29830_ok : checkTreeNode 12 85 9 [1,0,4,6,0,7,8,0,0,2,3] [] [] t29830 = true := by
  dsimp only [t29830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55699_ok,t55700_ok,t55701_ok,t55702_ok,t55703_ok]
  decide +kernel
def t29829 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t29829_ok : checkTreeNode 12 85 9 [1,0,4,6,8,7,0,0,0,2,3] [] [] t29829 = true := by
  decide +kernel
def t29828 : CertTree := (.dual 10000 [(769,p 0x175511ce61a2948),(1539,p 0x5513c7398314a),(1538,p 0x1544739c294a),(3077,p 0x44739c294a)] [])
theorem t29828_ok : checkTreeNode 12 85 9 [1,8,4,6,0,7,0,0,0,2,3] [] [] t29828 = true := by
  decide +kernel
def t29827 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t29827_ok : checkTreeNode 12 85 9 [1,0,4,6,0,7,0,0,0,2,3] [8] [] t29827 = true := by
  decide +kernel
def t15170 : CertTree := (.dual 8 [(1,p 0xba689e314814a3122082),(1,p 0x113cd14a50a1082),(1,p 0x79a294a)] [])
theorem t15170_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,0,0,7,2,3] [] [] t15170 = true := by
  decide +kernel
def t15169 : CertTree := (.branch false t29839 [(1,t29840),(4,t29841),(5,t29842),(6,t29843),(8,t29844)])
theorem t15169_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,0,7,0,2,3] [] [] t15169 = true := by
  dsimp only [t15169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29839_ok,t29840_ok,t29841_ok,t29842_ok,t29843_ok,t29844_ok]
  decide +kernel
def t15168 : CertTree := (.branch false t29833 [(1,t29834),(4,t29835),(5,t29836),(7,t29837),(8,t29838)])
theorem t15168_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,7,0,0,2,3] [] [] t15168 = true := by
  dsimp only [t15168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29833_ok,t29834_ok,t29835_ok,t29836_ok,t29837_ok,t29838_ok]
  decide +kernel
def t15167 : CertTree := (.branch false t29827 [(1,t29828),(4,t29829),(6,t29830),(7,t29831),(8,t29832)])
theorem t15167_ok : checkTreeNode 12 85 8 [1,0,4,6,0,7,0,0,0,2,3] [] [] t15167 = true := by
  dsimp only [t15167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29827_ok,t29828_ok,t29829_ok,t29830_ok,t29831_ok,t29832_ok]
  decide +kernel
def t15166 : CertTree := (.dual 10002 [(789,p 0x175d7447314398818c3162882),(264,p 0x175d5447314318818c3162882),(263,p 0x5d144f18c50e1882),(263,p 0x44f18c60a1082)] [])
theorem t15166_ok : checkTreeNode 12 85 8 [1,0,4,6,7,0,0,0,0,2,3] [] [] t15166 = true := by
  decide +kernel
def t15165 : CertTree := (.dual 3 [(1,p 0x2e8a279a2948)] [])
theorem t15165_ok : checkTreeNode 12 85 8 [1,7,4,6,0,0,0,0,0,2,3] [] [] t15165 = true := by
  decide +kernel
def t15164 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394818a3162882),(1,p 0x2eba689e314814a3122082),(2,p 0x175d144f18a4122082),(3,p 0x174513cd14a40e1882),(1,p 0x113cd14a50a1082)] [])
theorem t15164_ok : checkTreeNode 12 85 8 [1,0,4,6,0,0,0,0,0,2,3] [7] [] t15164 = true := by
  decide +kernel
def t7147 : CertTree := (.branch false t15164 [(1,t15165),(4,t15166),(5,t15167),(6,t15168),(7,t15169),(8,t15170)])
theorem t7147_ok : checkTreeNode 12 85 7 [1,0,4,6,0,0,0,0,0,2,3] [] [] t7147 = true := by
  dsimp only [t7147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15164_ok,t15165_ok,t15166_ok,t15167_ok,t15168_ok,t15169_ok,t15170_ok]
  decide +kernel
end Pure12L85
