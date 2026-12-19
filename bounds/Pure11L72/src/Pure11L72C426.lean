import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186902 : CertTree := (.conflictDup 4 6 7 10)
theorem t186902_ok : checkTreeNode 11 72 13 [1,0,0,6,2,12,5,4,7,3] [] [] t186902 = true := by
  decide +kernel
def t186901 : CertTree := (.dual 2 [(1,p 0xd18c50a1082)] [])
theorem t186901_ok : checkTreeNode 11 72 13 [1,0,12,6,2,0,5,4,7,3] [] [] t186901 = true := by
  decide +kernel
def t186900 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t186900_ok : checkTreeNode 11 72 13 [1,12,0,6,2,0,5,4,7,3] [] [] t186900 = true := by
  decide +kernel
def t186899 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t186899_ok : checkTreeNode 11 72 13 [1,0,0,6,2,0,5,4,7,3] [12] [] t186899 = true := by
  decide +kernel
def t186898 : CertTree := (.conflictDup 4 6 8 10)
theorem t186898_ok : checkTreeNode 11 72 13 [1,6,0,8,2,12,5,4,11,3] [] [] t186898 = true := by
  decide +kernel
def t186897 : CertTree := (.conflictDup 1 3 7 10)
theorem t186897_ok : checkTreeNode 11 72 13 [1,6,12,8,2,0,5,4,11,3] [] [] t186897 = true := by
  decide +kernel
def t186896 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186896_ok : checkTreeNode 11 72 13 [1,6,0,8,2,0,5,4,11,3] [12] [] t186896 = true := by
  decide +kernel
def t186895 : CertTree := (.conflictDup 5 7 7 9)
theorem t186895_ok : checkTreeNode 11 72 13 [1,6,0,8,2,11,5,4,12,3] [] [] t186895 = true := by
  decide +kernel
def t186894 : CertTree := (.conflictDup 2 4 5 8)
theorem t186894_ok : checkTreeNode 11 72 13 [1,6,12,8,2,11,5,4,0,3] [] [] t186894 = true := by
  decide +kernel
def t186893 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t186893_ok : checkTreeNode 11 72 13 [1,6,0,8,2,11,5,4,0,3] [12] [] t186893 = true := by
  decide +kernel
def t186892 : CertTree := (.conflictDup 2 4 7 10)
theorem t186892_ok : checkTreeNode 11 72 13 [1,6,11,8,2,0,5,4,12,3] [] [] t186892 = true := by
  decide +kernel
def t186891 : CertTree := (.conflictDup 2 5 5 8)
theorem t186891_ok : checkTreeNode 11 72 13 [1,6,11,8,2,12,5,4,0,3] [] [] t186891 = true := by
  decide +kernel
def t186890 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t186890_ok : checkTreeNode 11 72 13 [1,6,11,8,2,0,5,4,0,3] [12] [] t186890 = true := by
  decide +kernel
def t155729 : CertTree := (.branch false t186899 [(1,t186900),(2,t186901),(5,t186902)])
theorem t155729_ok : checkTreeNode 11 72 12 [1,0,0,6,2,0,5,4,7,3] [] [] t155729 = true := by
  dsimp only [t155729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186899_ok,t186900_ok,t186901_ok,t186902_ok]
  decide +kernel
def t155728 : CertTree := (.conflictDup 0 3 8 10)
theorem t155728_ok : checkTreeNode 11 72 12 [1,7,6,0,2,10,5,4,11,3] [] [] t155728 = true := by
  decide +kernel
def t155727 : CertTree := (.conflictDup 2 5 5 8)
theorem t155727_ok : checkTreeNode 11 72 12 [1,7,6,11,2,10,5,4,0,3] [] [] t155727 = true := by
  decide +kernel
def t155726 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t155726_ok : checkTreeNode 11 72 12 [1,7,6,0,2,10,5,4,0,3] [11] [] t155726 = true := by
  decide +kernel
def t155725 : CertTree := (.conflictDup 4 7 7 9)
theorem t155725_ok : checkTreeNode 11 72 12 [1,6,0,0,2,8,5,4,11,3] [] [] t155725 = true := by
  decide +kernel
def t155724 : CertTree := (.conflictDup 3 5 5 7)
theorem t155724_ok : checkTreeNode 11 72 12 [1,6,0,11,2,8,5,4,0,3] [] [] t155724 = true := by
  decide +kernel
def t155723 : CertTree := (.conflictDup 1 3 5 8)
theorem t155723_ok : checkTreeNode 11 72 12 [1,6,11,0,2,8,5,4,0,3] [] [] t155723 = true := by
  decide +kernel
def t155722 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t155722_ok : checkTreeNode 11 72 12 [1,6,0,0,2,8,5,4,0,3] [11] [] t155722 = true := by
  decide +kernel
def t155721 : CertTree := (.branch false t186896 [(2,t186897),(5,t186898)])
theorem t155721_ok : checkTreeNode 11 72 12 [1,6,0,8,2,0,5,4,11,3] [] [] t155721 = true := by
  dsimp only [t155721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186896_ok,t186897_ok,t186898_ok]
  decide +kernel
def t155720 : CertTree := (.branch false t186893 [(2,t186894),(8,t186895)])
theorem t155720_ok : checkTreeNode 11 72 12 [1,6,0,8,2,11,5,4,0,3] [] [] t155720 = true := by
  dsimp only [t155720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186893_ok,t186894_ok,t186895_ok]
  decide +kernel
def t155719 : CertTree := (.branch false t186890 [(5,t186891),(8,t186892)])
theorem t155719_ok : checkTreeNode 11 72 12 [1,6,11,8,2,0,5,4,0,3] [] [] t155719 = true := by
  dsimp only [t155719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186890_ok,t186891_ok,t186892_ok]
  decide +kernel
def t155718 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t155718_ok : checkTreeNode 11 72 12 [1,6,0,8,2,0,5,4,0,3] [11] [] t155718 = true := by
  decide +kernel
def t155717 : CertTree := (.conflictDup 1 3 8 10)
theorem t155717_ok : checkTreeNode 11 72 12 [1,6,8,10,2,0,5,4,11,3] [] [] t155717 = true := by
  decide +kernel
def t155716 : CertTree := (.conflictDup 2 5 5 8)
theorem t155716_ok : checkTreeNode 11 72 12 [1,6,8,10,2,11,5,4,0,3] [] [] t155716 = true := by
  decide +kernel
def t155715 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t155715_ok : checkTreeNode 11 72 12 [1,6,8,10,2,0,5,4,0,3] [11] [] t155715 = true := by
  decide +kernel
def t118305 : CertTree := (.dual 4 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t118305_ok : checkTreeNode 11 72 11 [1,6,0,0,2,0,10,4,5,3] [] [] t118305 = true := by
  decide +kernel
def t118304 : CertTree := (.conflictDup 4 6 7 10)
theorem t118304_ok : checkTreeNode 11 72 11 [1,6,0,0,2,10,0,4,5,3] [] [] t118304 = true := by
  decide +kernel
def t118303 : CertTree := (.conflictDup 3 5 7 10)
theorem t118303_ok : checkTreeNode 11 72 11 [1,6,0,10,2,0,0,4,5,3] [] [] t118303 = true := by
  decide +kernel
def t118302 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t118302_ok : checkTreeNode 11 72 11 [1,6,10,0,2,0,0,4,5,3] [] [] t118302 = true := by
  decide +kernel
def t118301 : CertTree := (.dual 16 [(1,p 0x2a992628d34518828c2),(2,p 0x1334631458e18c4),(1,p 0xd18c51618c6),(1,p 0x18c6)] [])
theorem t118301_ok : checkTreeNode 11 72 11 [1,6,0,0,2,0,0,4,5,3] [10] [] t118301 = true := by
  decide +kernel
def t118300 : CertTree := (.advance 7 9 t155729)
theorem t118300_ok : checkTreeNode 11 72 11 [1,0,0,6,2,0,5,4,7,3] [] [] t118300 = true := by
  dsimp only [t118300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155729_ok]
  decide +kernel
def t118299 : CertTree := (.conflictDup 2 4 8 10)
theorem t118299_ok : checkTreeNode 11 72 11 [1,0,7,6,2,0,5,4,10,3] [] [] t118299 = true := by
  decide +kernel
def t118298 : CertTree := (.conflictDup 2 5 5 7)
theorem t118298_ok : checkTreeNode 11 72 11 [1,0,7,6,2,10,5,4,0,3] [] [] t118298 = true := by
  decide +kernel
def t118297 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t118297_ok : checkTreeNode 11 72 11 [1,10,7,6,2,0,5,4,0,3] [] [] t118297 = true := by
  decide +kernel
def t118296 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t118296_ok : checkTreeNode 11 72 11 [1,0,7,6,2,0,5,4,0,3] [10] [] t118296 = true := by
  decide +kernel
def t118295 : CertTree := (.conflictDup 1 3 8 10)
theorem t118295_ok : checkTreeNode 11 72 11 [1,7,6,0,2,0,5,4,10,3] [] [] t118295 = true := by
  decide +kernel
def t118294 : CertTree := (.branch false t155726 [(3,t155727),(8,t155728)])
theorem t118294_ok : checkTreeNode 11 72 11 [1,7,6,0,2,10,5,4,0,3] [] [] t118294 = true := by
  dsimp only [t118294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155726_ok,t155727_ok,t155728_ok]
  decide +kernel
def t118293 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t118293_ok : checkTreeNode 11 72 11 [1,7,6,10,2,0,5,4,0,3] [] [] t118293 = true := by
  decide +kernel
def t118292 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t118292_ok : checkTreeNode 11 72 11 [1,7,6,0,2,0,5,4,0,3] [10] [] t118292 = true := by
  decide +kernel
def t118291 : CertTree := (.conflictDup 5 7 7 10)
theorem t118291_ok : checkTreeNode 11 72 11 [1,6,0,0,2,10,5,4,8,3] [] [] t118291 = true := by
  decide +kernel
def t118290 : CertTree := (.conflictDup 3 5 7 9)
theorem t118290_ok : checkTreeNode 11 72 11 [1,6,0,10,2,0,5,4,8,3] [] [] t118290 = true := by
  decide +kernel
def t118289 : CertTree := (.conflictDup 0 3 6 9)
theorem t118289_ok : checkTreeNode 11 72 11 [1,6,10,0,2,0,5,4,8,3] [] [] t118289 = true := by
  decide +kernel
def t118288 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t118288_ok : checkTreeNode 11 72 11 [1,6,0,0,2,0,5,4,8,3] [10] [] t118288 = true := by
  decide +kernel
def t118287 : CertTree := (.branch false t155722 [(2,t155723),(3,t155724),(8,t155725)])
theorem t118287_ok : checkTreeNode 11 72 11 [1,6,0,0,2,8,5,4,0,3] [] [] t118287 = true := by
  dsimp only [t118287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155722_ok,t155723_ok,t155724_ok,t155725_ok]
  decide +kernel
def t118286 : CertTree := (.branch false t155718 [(2,t155719),(5,t155720),(8,t155721)])
theorem t118286_ok : checkTreeNode 11 72 11 [1,6,0,8,2,0,5,4,0,3] [] [] t118286 = true := by
  dsimp only [t118286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155718_ok,t155719_ok,t155720_ok,t155721_ok]
  decide +kernel
def t118285 : CertTree := (.conflictDup 1 3 7 9)
theorem t118285_ok : checkTreeNode 11 72 11 [1,6,8,0,2,0,5,4,10,3] [] [] t118285 = true := by
  decide +kernel
def t118284 : CertTree := (.conflictDup 0 3 5 7)
theorem t118284_ok : checkTreeNode 11 72 11 [1,6,8,0,2,10,5,4,0,3] [] [] t118284 = true := by
  decide +kernel
def t118283 : CertTree := (.branch false t155715 [(5,t155716),(8,t155717)])
theorem t118283_ok : checkTreeNode 11 72 11 [1,6,8,10,2,0,5,4,0,3] [] [] t118283 = true := by
  dsimp only [t118283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155715_ok,t155716_ok,t155717_ok]
  decide +kernel
def t118282 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t118282_ok : checkTreeNode 11 72 11 [1,6,8,0,2,0,5,4,0,3] [10] [] t118282 = true := by
  decide +kernel
def t79772 : CertTree := (.branch false t118301 [(2,t118302),(3,t118303),(5,t118304),(6,t118305)])
theorem t79772_ok : checkTreeNode 11 72 10 [1,6,0,0,2,0,0,4,5,3] [] [] t79772 = true := by
  dsimp only [t79772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118301_ok,t118302_ok,t118303_ok,t118304_ok,t118305_ok]
  decide +kernel
def t79771 : CertTree := (.advance 8 10 t118300)
theorem t79771_ok : checkTreeNode 11 72 10 [1,0,0,6,2,0,5,4,7,3] [] [] t79771 = true := by
  dsimp only [t79771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118300_ok]
  decide +kernel
def t79770 : CertTree := (.branch false t118296 [(1,t118297),(5,t118298),(8,t118299)])
theorem t79770_ok : checkTreeNode 11 72 10 [1,0,7,6,2,0,5,4,0,3] [] [] t79770 = true := by
  dsimp only [t79770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118296_ok,t118297_ok,t118298_ok,t118299_ok]
  decide +kernel
def t79769 : CertTree := (.branch false t118292 [(3,t118293),(5,t118294),(8,t118295)])
theorem t79769_ok : checkTreeNode 11 72 10 [1,7,6,0,2,0,5,4,0,3] [] [] t79769 = true := by
  dsimp only [t79769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118292_ok,t118293_ok,t118294_ok,t118295_ok]
  decide +kernel
def t79768 : CertTree := (.branch false t118288 [(2,t118289),(3,t118290),(5,t118291)])
theorem t79768_ok : checkTreeNode 11 72 10 [1,6,0,0,2,0,5,4,8,3] [] [] t79768 = true := by
  dsimp only [t79768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118288_ok,t118289_ok,t118290_ok,t118291_ok]
  decide +kernel
def t79767 : CertTree := (.advance 4 6 t118287)
theorem t79767_ok : checkTreeNode 11 72 10 [1,6,0,0,2,8,5,4,0,3] [] [] t79767 = true := by
  dsimp only [t79767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118287_ok]
  decide +kernel
def t79766 : CertTree := (.advance 3 5 t118286)
theorem t79766_ok : checkTreeNode 11 72 10 [1,6,0,8,2,0,5,4,0,3] [] [] t79766 = true := by
  dsimp only [t79766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118286_ok]
  decide +kernel
def t79765 : CertTree := (.branch false t118282 [(3,t118283),(5,t118284),(8,t118285)])
theorem t79765_ok : checkTreeNode 11 72 10 [1,6,8,0,2,0,5,4,0,3] [] [] t79765 = true := by
  dsimp only [t79765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118282_ok,t118283_ok,t118284_ok,t118285_ok]
  decide +kernel
def t46264 : CertTree := (.advance 7 9 t79772)
theorem t46264_ok : checkTreeNode 11 72 9 [1,6,0,0,2,0,0,4,5,3] [] [] t46264 = true := by
  dsimp only [t46264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79772_ok]
  decide +kernel
def t46263 : CertTree := (.advance 6 8 t79771)
theorem t46263_ok : checkTreeNode 11 72 9 [1,0,0,6,2,0,5,4,7,3] [] [] t46263 = true := by
  dsimp only [t46263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79771_ok]
  decide +kernel
def t46262 : CertTree := (.advance 6 8 t79770)
theorem t46262_ok : checkTreeNode 11 72 9 [1,0,7,6,2,0,5,4,0,3] [] [] t46262 = true := by
  dsimp only [t46262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79770_ok]
  decide +kernel
def t46261 : CertTree := (.advance 6 8 t79769)
theorem t46261_ok : checkTreeNode 11 72 9 [1,7,6,0,2,0,5,4,0,3] [] [] t46261 = true := by
  dsimp only [t46261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79769_ok]
  decide +kernel
def t46260 : CertTree := (.advance 6 8 t79768)
theorem t46260_ok : checkTreeNode 11 72 9 [1,6,0,0,2,0,5,4,8,3] [] [] t46260 = true := by
  dsimp only [t46260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79768_ok]
  decide +kernel
def t46259 : CertTree := (.advance 6 8 t79767)
theorem t46259_ok : checkTreeNode 11 72 9 [1,6,0,0,2,8,5,4,0,3] [] [] t46259 = true := by
  dsimp only [t46259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79767_ok]
  decide +kernel
def t46258 : CertTree := (.advance 6 8 t79766)
theorem t46258_ok : checkTreeNode 11 72 9 [1,6,0,8,2,0,5,4,0,3] [] [] t46258 = true := by
  dsimp only [t46258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79766_ok]
  decide +kernel
def t46257 : CertTree := (.advance 6 8 t79765)
theorem t46257_ok : checkTreeNode 11 72 9 [1,6,8,0,2,0,5,4,0,3] [] [] t46257 = true := by
  dsimp only [t46257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79765_ok]
  decide +kernel
def t46256 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t46256_ok : checkTreeNode 11 72 9 [1,6,0,0,2,0,5,4,0,3] [8] [] t46256 = true := by
  decide +kernel
def t22992 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22992_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,7,4,5,3] [] [] t22992 = true := by
  decide +kernel
def t22991 : CertTree := (.conflictDup 4 6 7 9)
theorem t22991_ok : checkTreeNode 11 72 8 [1,0,6,0,2,7,0,4,5,3] [] [] t22991 = true := by
  decide +kernel
def t22990 : CertTree := (.conflictDup 3 5 7 9)
theorem t22990_ok : checkTreeNode 11 72 8 [1,0,6,7,2,0,0,4,5,3] [] [] t22990 = true := by
  decide +kernel
def t22989 : CertTree := (.conflictDup 0 2 8 10)
theorem t22989_ok : checkTreeNode 11 72 8 [1,7,6,0,2,0,0,4,5,3] [] [] t22989 = true := by
  decide +kernel
def t22988 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t22988_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,0,4,5,3] [7] [] t22988 = true := by
  decide +kernel
def t22987 : CertTree := (.advance 8 10 t46264)
theorem t22987_ok : checkTreeNode 11 72 8 [1,6,0,0,2,0,0,4,5,3] [] [] t22987 = true := by
  dsimp only [t22987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46264_ok]
  decide +kernel
def t22986 : CertTree := (.advance 3 5 t46263)
theorem t22986_ok : checkTreeNode 11 72 8 [1,0,0,6,2,0,5,4,7,3] [] [] t22986 = true := by
  dsimp only [t22986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46263_ok]
  decide +kernel
def t22985 : CertTree := (.conflictDup 4 6 6 8)
theorem t22985_ok : checkTreeNode 11 72 8 [1,0,0,6,2,7,5,4,0,3] [] [] t22985 = true := by
  decide +kernel
def t22984 : CertTree := (.advance 3 5 t46262)
theorem t22984_ok : checkTreeNode 11 72 8 [1,0,7,6,2,0,5,4,0,3] [] [] t22984 = true := by
  dsimp only [t22984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46262_ok]
  decide +kernel
def t22983 : CertTree := (.conflictDup 0 2 3 5)
theorem t22983_ok : checkTreeNode 11 72 8 [1,7,0,6,2,0,5,4,0,3] [] [] t22983 = true := by
  decide +kernel
def t22982 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t22982_ok : checkTreeNode 11 72 8 [1,0,0,6,2,0,5,4,0,3] [7] [] t22982 = true := by
  decide +kernel
def t22981 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22981_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,5,4,7,3] [] [] t22981 = true := by
  decide +kernel
def t22980 : CertTree := (.conflictDup 4 6 6 8)
theorem t22980_ok : checkTreeNode 11 72 8 [1,0,6,0,2,7,5,4,0,3] [] [] t22980 = true := by
  decide +kernel
def t22979 : CertTree := (.conflictDup 3 5 6 8)
theorem t22979_ok : checkTreeNode 11 72 8 [1,0,6,7,2,0,5,4,0,3] [] [] t22979 = true := by
  decide +kernel
def t22978 : CertTree := (.advance 0 2 t46261)
theorem t22978_ok : checkTreeNode 11 72 8 [1,7,6,0,2,0,5,4,0,3] [] [] t22978 = true := by
  dsimp only [t22978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46261_ok]
  decide +kernel
def t22977 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22977_ok : checkTreeNode 11 72 8 [1,0,6,0,2,0,5,4,0,3] [7] [] t22977 = true := by
  decide +kernel
def t22976 : CertTree := (.branch false t46256 [(2,t46257),(3,t46258),(5,t46259),(8,t46260)])
theorem t22976_ok : checkTreeNode 11 72 8 [1,6,0,0,2,0,5,4,0,3] [] [] t22976 = true := by
  dsimp only [t22976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46256_ok,t46257_ok,t46258_ok,t46259_ok,t46260_ok]
  decide +kernel
def t8871 : CertTree := (.dual 10001 [(556,p 0x1120c51658e1882),(1111,p 0xf18c51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t8871_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,6,4,5,3] [] [] t8871 = true := by
  decide +kernel
def t8870 : CertTree := (.conflictDup 4 6 8 10)
theorem t8870_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,0,4,5,3] [] [] t8870 = true := by
  decide +kernel
def t8869 : CertTree := (.conflictDup 3 5 8 10)
theorem t8869_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,0,4,5,3] [] [] t8869 = true := by
  decide +kernel
def t8868 : CertTree := (.branch false t22988 [(1,t22989),(3,t22990),(5,t22991),(6,t22992)])
theorem t8868_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,0,4,5,3] [] [] t8868 = true := by
  dsimp only [t8868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22988_ok,t22989_ok,t22990_ok,t22991_ok,t22992_ok]
  decide +kernel
def t8867 : CertTree := (.advance 0 2 t22987)
theorem t8867_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,0,4,5,3] [] [] t8867 = true := by
  dsimp only [t8867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22987_ok]
  decide +kernel
def t8866 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t8866_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,0,4,5,3] [6] [] t8866 = true := by
  decide +kernel
def t8865 : CertTree := (.conflictDup 6 8 8 10)
theorem t8865_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,5,4,6,3] [] [] t8865 = true := by
  decide +kernel
def t8864 : CertTree := (.dual 9996 [(581,p 0xa94940a49c524c29252279a3082),(407,p 0x1529281a38e1882),(59,p 0x29291238a1082),(1162,p 0xa4a438a1082),(58,p 0x29290a1082)] [])
theorem t8864_ok : checkTreeNode 11 72 7 [1,0,0,0,2,6,5,4,0,3] [] [] t8864 = true := by
  decide +kernel
def t8863 : CertTree := (.branch false t22982 [(1,t22983),(2,t22984),(5,t22985),(8,t22986)])
theorem t8863_ok : checkTreeNode 11 72 7 [1,0,0,6,2,0,5,4,0,3] [] [] t8863 = true := by
  dsimp only [t8863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22982_ok,t22983_ok,t22984_ok,t22985_ok,t22986_ok]
  decide +kernel
def t8862 : CertTree := (.branch false t22977 [(1,t22978),(3,t22979),(5,t22980),(8,t22981)])
theorem t8862_ok : checkTreeNode 11 72 7 [1,0,6,0,2,0,5,4,0,3] [] [] t8862 = true := by
  dsimp only [t8862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22977_ok,t22978_ok,t22979_ok,t22980_ok,t22981_ok]
  decide +kernel
def t8861 : CertTree := (.advance 0 2 t22976)
theorem t8861_ok : checkTreeNode 11 72 7 [1,6,0,0,2,0,5,4,0,3] [] [] t8861 = true := by
  dsimp only [t8861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22976_ok]
  decide +kernel
def t8860 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t8860_ok : checkTreeNode 11 72 7 [1,0,0,0,2,0,5,4,0,3] [6] [] t8860 = true := by
  decide +kernel
def t2677 : CertTree := (.dual 10001 [(833,p 0x155511cc51a5922082),(834,p 0x1544f1cc51a48e1882),(833,p 0x44f18c61238a1082)] [])
theorem t2677_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,0,0,4,3] [5] [] t2677 = true := by
  decide +kernel
def t2676 : CertTree := (.branch false t8866 [(1,t8867),(2,t8868),(3,t8869),(5,t8870),(6,t8871)])
theorem t2676_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,0,4,5,3] [] [] t2676 = true := by
  dsimp only [t2676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8866_ok,t8867_ok,t8868_ok,t8869_ok,t8870_ok,t8871_ok]
  decide +kernel
def t2675 : CertTree := (.branch false t8860 [(1,t8861),(2,t8862),(3,t8863),(5,t8864),(8,t8865)])
theorem t2675_ok : checkTreeNode 11 72 6 [1,0,0,0,2,0,5,4,0,3] [] [] t2675 = true := by
  dsimp only [t2675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8860_ok,t8861_ok,t8862_ok,t8863_ok,t8864_ok,t8865_ok]
  decide +kernel
end Pure11L72
