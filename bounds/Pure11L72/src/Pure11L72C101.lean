import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230373 : CertTree := (.conflictDup 1 4 6 10)
theorem t230373_ok : checkTreeNode 11 72 19 [1,10,3,18,6,2,15,4,5,7] [] [] t230373 = true := by
  decide +kernel
def t230372 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230372_ok : checkTreeNode 11 72 19 [1,10,3,0,6,2,15,4,5,7] [18] [] t230372 = true := by
  decide +kernel
def t229914 : CertTree := (.branch false t230372 [(3,t230373)])
theorem t229914_ok : checkTreeNode 11 72 18 [1,10,3,0,6,2,15,4,5,7] [] [] t229914 = true := by
  dsimp only [t229914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230372_ok,t230373_ok]
  decide +kernel
def t229913 : CertTree := (.conflictDup 2 6 6 9)
theorem t229913_ok : checkTreeNode 11 72 18 [1,10,3,15,6,2,17,4,5,7] [] [] t229913 = true := by
  decide +kernel
def t229912 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229912_ok : checkTreeNode 11 72 18 [1,10,3,15,6,2,0,4,5,7] [17] [] t229912 = true := by
  decide +kernel
def t228678 : CertTree := (.advance 5 7 t229914)
theorem t228678_ok : checkTreeNode 11 72 17 [1,10,3,0,6,2,15,4,5,7] [] [] t228678 = true := by
  dsimp only [t228678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229914_ok]
  decide +kernel
def t228677 : CertTree := (.branch false t229912 [(6,t229913)])
theorem t228677_ok : checkTreeNode 11 72 17 [1,10,3,15,6,2,0,4,5,7] [] [] t228677 = true := by
  dsimp only [t228677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229912_ok,t229913_ok]
  decide +kernel
def t226176 : CertTree := (.advance 7 10 t228678)
theorem t226176_ok : checkTreeNode 11 72 16 [1,10,3,0,6,2,15,4,5,7] [] [] t226176 = true := by
  dsimp only [t226176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228678_ok]
  decide +kernel
def t226175 : CertTree := (.advance 7 10 t228677)
theorem t226175_ok : checkTreeNode 11 72 16 [1,10,3,15,6,2,0,4,5,7] [] [] t226175 = true := by
  dsimp only [t226175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228677_ok]
  decide +kernel
def t226174 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t226174_ok : checkTreeNode 11 72 16 [1,10,3,0,6,2,0,4,5,7] [15] [] t226174 = true := by
  decide +kernel
def t221143 : CertTree := (.branch false t226174 [(3,t226175),(6,t226176)])
theorem t221143_ok : checkTreeNode 11 72 15 [1,10,3,0,6,2,0,4,5,7] [] [] t221143 = true := by
  dsimp only [t221143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226174_ok,t226175_ok,t226176_ok]
  decide +kernel
def t209510 : CertTree := (.advance 0 3 t221143)
theorem t209510_ok : checkTreeNode 11 72 14 [1,10,3,0,6,2,0,4,5,7] [] [] t209510 = true := by
  dsimp only [t209510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221143_ok]
  decide +kernel
def t209509 : CertTree := (.conflictDup 4 7 7 10)
theorem t209509_ok : checkTreeNode 11 72 14 [1,8,3,0,5,2,13,4,10,6] [] [] t209509 = true := by
  decide +kernel
def t209508 : CertTree := (.conflictDup 2 4 8 10)
theorem t209508_ok : checkTreeNode 11 72 14 [1,8,3,13,5,2,0,4,10,6] [] [] t209508 = true := by
  decide +kernel
def t209507 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209507_ok : checkTreeNode 11 72 14 [1,8,3,0,5,2,0,4,10,6] [13] [] t209507 = true := by
  decide +kernel
def t209506 : CertTree := (.conflictDup 5 7 7 9)
theorem t209506_ok : checkTreeNode 11 72 14 [1,5,3,0,10,2,13,4,11,7] [] [] t209506 = true := by
  decide +kernel
def t209505 : CertTree := (.conflictDup 0 4 7 10)
theorem t209505_ok : checkTreeNode 11 72 14 [1,5,3,13,10,2,0,4,11,7] [] [] t209505 = true := by
  decide +kernel
def t209504 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209504_ok : checkTreeNode 11 72 14 [1,5,3,0,10,2,0,4,11,7] [13] [] t209504 = true := by
  decide +kernel
def t187141 : CertTree := (.advance 1 3 t209510)
theorem t187141_ok : checkTreeNode 11 72 13 [1,10,3,0,6,2,0,4,5,7] [] [] t187141 = true := by
  dsimp only [t187141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209510_ok]
  decide +kernel
def t187140 : CertTree := (.branch false t209507 [(3,t209508),(6,t209509)])
theorem t187140_ok : checkTreeNode 11 72 13 [1,8,3,0,5,2,0,4,10,6] [] [] t187140 = true := by
  dsimp only [t187140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209507_ok,t209508_ok,t209509_ok]
  decide +kernel
def t187139 : CertTree := (.branch false t209504 [(3,t209505),(6,t209506)])
theorem t187139_ok : checkTreeNode 11 72 13 [1,5,3,0,10,2,0,4,11,7] [] [] t187139 = true := by
  dsimp only [t187139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209504_ok,t209505_ok,t209506_ok]
  decide +kernel
def t156079 : CertTree := (.advance 8 10 t187141)
theorem t156079_ok : checkTreeNode 11 72 12 [1,10,3,0,6,2,0,4,5,7] [] [] t156079 = true := by
  dsimp only [t156079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187141_ok]
  decide +kernel
def t156078 : CertTree := (.advance 0 3 t187140)
theorem t156078_ok : checkTreeNode 11 72 12 [1,8,3,0,5,2,0,4,10,6] [] [] t156078 = true := by
  dsimp only [t156078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187140_ok]
  decide +kernel
def t156077 : CertTree := (.advance 4 6 t187139)
theorem t156077_ok : checkTreeNode 11 72 12 [1,5,3,0,10,2,0,4,11,7] [] [] t156077 = true := by
  dsimp only [t156077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187139_ok]
  decide +kernel
def t156076 : CertTree := (.dual 10 [(1,p 0x54a4a058a41842082102),(2,p 0x152528122106)] [])
theorem t156076_ok : checkTreeNode 11 72 12 [1,5,3,0,10,2,11,4,0,7] [] [] t156076 = true := by
  decide +kernel
def t156075 : CertTree := (.dual 10003 [(1429,p 0x2a52504c839841ca),(2857,p 0x4a52)] [])
theorem t156075_ok : checkTreeNode 11 72 12 [1,5,3,11,10,2,0,4,0,7] [] [] t156075 = true := by
  decide +kernel
def t156074 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t156074_ok : checkTreeNode 11 72 12 [1,5,3,0,10,2,0,4,0,7] [11] [] t156074 = true := by
  decide +kernel
def t118845 : CertTree := (.conflictDup 5 7 8 10)
theorem t118845_ok : checkTreeNode 11 72 11 [1,0,3,0,6,2,10,4,5,7] [] [] t118845 = true := by
  decide +kernel
def t118844 : CertTree := (.conflictDup 3 5 7 10)
theorem t118844_ok : checkTreeNode 11 72 11 [1,0,3,10,6,2,0,4,5,7] [] [] t118844 = true := by
  decide +kernel
def t118843 : CertTree := (.advance 0 2 t156079)
theorem t118843_ok : checkTreeNode 11 72 11 [1,10,3,0,6,2,0,4,5,7] [] [] t118843 = true := by
  dsimp only [t118843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156079_ok]
  decide +kernel
def t118842 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t118842_ok : checkTreeNode 11 72 11 [1,0,3,0,6,2,0,4,5,7] [10] [] t118842 = true := by
  decide +kernel
def t118841 : CertTree := (.advance 1 3 t156078)
theorem t118841_ok : checkTreeNode 11 72 11 [1,8,3,0,5,2,0,4,10,6] [] [] t118841 = true := by
  dsimp only [t118841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156078_ok]
  decide +kernel
def t118840 : CertTree := (.conflictDup 0 3 5 7)
theorem t118840_ok : checkTreeNode 11 72 11 [1,8,3,0,5,2,10,4,0,6] [] [] t118840 = true := by
  decide +kernel
def t118839 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t118839_ok : checkTreeNode 11 72 11 [1,8,3,10,5,2,0,4,0,6] [] [] t118839 = true := by
  decide +kernel
def t118838 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t118838_ok : checkTreeNode 11 72 11 [1,8,3,0,5,2,0,4,0,6] [10] [] t118838 = true := by
  decide +kernel
def t118837 : CertTree := (.dual 4 [(1,p 0x1120e61a48841842082102)] [])
theorem t118837_ok : checkTreeNode 11 72 11 [1,5,3,0,0,2,0,4,10,7] [] [] t118837 = true := by
  decide +kernel
def t118836 : CertTree := (.dual 10001 [(1667,p 0x1525281a48841842082102),(3333,p 0x25291a2108)] [])
theorem t118836_ok : checkTreeNode 11 72 11 [1,5,3,0,0,2,10,4,0,7] [] [] t118836 = true := by
  decide +kernel
def t118835 : CertTree := (.branch false t156074 [(3,t156075),(6,t156076),(8,t156077)])
theorem t118835_ok : checkTreeNode 11 72 11 [1,5,3,0,10,2,0,4,0,7] [] [] t118835 = true := by
  dsimp only [t118835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156074_ok,t156075_ok,t156076_ok,t156077_ok]
  decide +kernel
def t118834 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948)] [])
theorem t118834_ok : checkTreeNode 11 72 11 [1,5,3,10,0,2,0,4,0,7] [] [] t118834 = true := by
  decide +kernel
def t118833 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t118833_ok : checkTreeNode 11 72 11 [1,5,3,0,0,2,0,4,0,7] [10] [] t118833 = true := by
  decide +kernel
def t80284 : CertTree := (.conflictDup 5 7 7 9)
theorem t80284_ok : checkTreeNode 11 72 10 [1,0,3,0,6,2,9,4,7,5] [] [] t80284 = true := by
  decide +kernel
def t80283 : CertTree := (.conflictDup 2 4 8 10)
theorem t80283_ok : checkTreeNode 11 72 10 [1,0,3,9,6,2,0,4,7,5] [] [] t80283 = true := by
  decide +kernel
def t80282 : CertTree := (.conflictDup 1 3 8 10)
theorem t80282_ok : checkTreeNode 11 72 10 [1,9,3,0,6,2,0,4,7,5] [] [] t80282 = true := by
  decide +kernel
def t80281 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80281_ok : checkTreeNode 11 72 10 [1,0,3,0,6,2,0,4,7,5] [9] [] t80281 = true := by
  decide +kernel
def t80280 : CertTree := (.branch false t118842 [(1,t118843),(3,t118844),(6,t118845)])
theorem t80280_ok : checkTreeNode 11 72 10 [1,0,3,0,6,2,0,4,5,7] [] [] t80280 = true := by
  dsimp only [t80280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118842_ok,t118843_ok,t118844_ok,t118845_ok]
  decide +kernel
def t80279 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t80279_ok : checkTreeNode 11 72 10 [1,0,3,0,5,2,9,4,8,6] [] [] t80279 = true := by
  decide +kernel
def t80278 : CertTree := (.conflictDup 3 5 8 10)
theorem t80278_ok : checkTreeNode 11 72 10 [1,0,3,9,5,2,0,4,8,6] [] [] t80278 = true := by
  decide +kernel
def t80277 : CertTree := (.conflictDup 1 3 7 9)
theorem t80277_ok : checkTreeNode 11 72 10 [1,9,3,0,5,2,0,4,8,6] [] [] t80277 = true := by
  decide +kernel
def t80276 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80276_ok : checkTreeNode 11 72 10 [1,0,3,0,5,2,0,4,8,6] [9] [] t80276 = true := by
  decide +kernel
def t80275 : CertTree := (.branch false t118838 [(3,t118839),(6,t118840),(8,t118841)])
theorem t80275_ok : checkTreeNode 11 72 10 [1,8,3,0,5,2,0,4,0,6] [] [] t80275 = true := by
  dsimp only [t80275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118838_ok,t118839_ok,t118840_ok,t118841_ok]
  decide +kernel
def t80274 : CertTree := (.branch false t118833 [(3,t118834),(4,t118835),(6,t118836),(8,t118837)])
theorem t80274_ok : checkTreeNode 11 72 10 [1,5,3,0,0,2,0,4,0,7] [] [] t80274 = true := by
  dsimp only [t80274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118833_ok,t118834_ok,t118835_ok,t118836_ok,t118837_ok]
  decide +kernel
def t46624 : CertTree := (.conflictDup 5 7 7 9)
theorem t46624_ok : checkTreeNode 11 72 9 [1,0,3,0,7,2,8,4,6,5] [] [] t46624 = true := by
  decide +kernel
def t46623 : CertTree := (.conflictDup 2 4 8 10)
theorem t46623_ok : checkTreeNode 11 72 9 [1,0,3,8,7,2,0,4,6,5] [] [] t46623 = true := by
  decide +kernel
def t46622 : CertTree := (.conflictDup 1 3 8 10)
theorem t46622_ok : checkTreeNode 11 72 9 [1,8,3,0,7,2,0,4,6,5] [] [] t46622 = true := by
  decide +kernel
def t46621 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t46621_ok : checkTreeNode 11 72 9 [1,0,3,0,7,2,0,4,6,5] [8] [] t46621 = true := by
  decide +kernel
def t46620 : CertTree := (.branch false t80281 [(1,t80282),(3,t80283),(6,t80284)])
theorem t46620_ok : checkTreeNode 11 72 9 [1,0,3,0,6,2,0,4,7,5] [] [] t46620 = true := by
  dsimp only [t46620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80281_ok,t80282_ok,t80283_ok,t80284_ok]
  decide +kernel
def t46619 : CertTree := (.dual 2 [(1,p 0x3c73986922106)] [])
theorem t46619_ok : checkTreeNode 11 72 9 [1,6,3,0,0,2,0,4,8,5] [] [] t46619 = true := by
  decide +kernel
def t46618 : CertTree := (.conflictDup 0 3 5 7)
theorem t46618_ok : checkTreeNode 11 72 9 [1,6,3,0,0,2,8,4,0,5] [] [] t46618 = true := by
  decide +kernel
def t46617 : CertTree := (.conflictDup 0 3 4 6)
theorem t46617_ok : checkTreeNode 11 72 9 [1,6,3,0,8,2,0,4,0,5] [] [] t46617 = true := by
  decide +kernel
def t46616 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0x2a5250448398314a)] [])
theorem t46616_ok : checkTreeNode 11 72 9 [1,6,3,8,0,2,0,4,0,5] [] [] t46616 = true := by
  decide +kernel
def t46615 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t46615_ok : checkTreeNode 11 72 9 [1,6,3,0,0,2,0,4,0,5] [8] [] t46615 = true := by
  decide +kernel
def t46614 : CertTree := (.advance 7 9 t80280)
theorem t46614_ok : checkTreeNode 11 72 9 [1,0,3,0,6,2,0,4,5,7] [] [] t46614 = true := by
  dsimp only [t46614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80280_ok]
  decide +kernel
def t46613 : CertTree := (.branch false t80276 [(1,t80277),(3,t80278),(6,t80279)])
theorem t46613_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,0,4,8,6] [] [] t46613 = true := by
  dsimp only [t46613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80276_ok,t80277_ok,t80278_ok,t80279_ok]
  decide +kernel
def t46612 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t46612_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,8,4,0,6] [] [] t46612 = true := by
  decide +kernel
def t46611 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t46611_ok : checkTreeNode 11 72 9 [1,0,3,8,5,2,0,4,0,6] [] [] t46611 = true := by
  decide +kernel
def t46610 : CertTree := (.advance 0 2 t80275)
theorem t46610_ok : checkTreeNode 11 72 9 [1,8,3,0,5,2,0,4,0,6] [] [] t46610 = true := by
  dsimp only [t46610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80275_ok]
  decide +kernel
def t46609 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t46609_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,0,4,0,6] [8] [] t46609 = true := by
  decide +kernel
def t46608 : CertTree := (.advance 0 3 t80274)
theorem t46608_ok : checkTreeNode 11 72 9 [1,5,3,0,0,2,0,4,0,7] [] [] t46608 = true := by
  dsimp only [t46608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80274_ok]
  decide +kernel
def t23200 : CertTree := (.conflictDup 6 8 8 10)
theorem t23200_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,7,4,6,5] [] [] t23200 = true := by
  decide +kernel
def t23199 : CertTree := (.branch false t46621 [(1,t46622),(3,t46623),(6,t46624)])
theorem t23199_ok : checkTreeNode 11 72 8 [1,0,3,0,7,2,0,4,6,5] [] [] t23199 = true := by
  dsimp only [t23199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46621_ok,t46622_ok,t46623_ok,t46624_ok]
  decide +kernel
def t23198 : CertTree := (.conflictDup 2 4 7 9)
theorem t23198_ok : checkTreeNode 11 72 8 [1,0,3,7,0,2,0,4,6,5] [] [] t23198 = true := by
  decide +kernel
def t23197 : CertTree := (.conflictDup 0 3 8 10)
theorem t23197_ok : checkTreeNode 11 72 8 [1,7,3,0,0,2,0,4,6,5] [] [] t23197 = true := by
  decide +kernel
def t23196 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23196_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,0,4,6,5] [7] [] t23196 = true := by
  decide +kernel
def t23195 : CertTree := (.advance 4 6 t46620)
theorem t23195_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,0,4,7,5] [] [] t23195 = true := by
  dsimp only [t23195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46620_ok]
  decide +kernel
def t23194 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t23194_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,7,4,0,5] [] [] t23194 = true := by
  decide +kernel
def t23193 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t23193_ok : checkTreeNode 11 72 8 [1,0,3,7,6,2,0,4,0,5] [] [] t23193 = true := by
  decide +kernel
def t23192 : CertTree := (.conflictDup 0 2 4 6)
theorem t23192_ok : checkTreeNode 11 72 8 [1,7,3,0,6,2,0,4,0,5] [] [] t23192 = true := by
  decide +kernel
def t23191 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t23191_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,0,4,0,5] [7] [] t23191 = true := by
  decide +kernel
def t23190 : CertTree := (.branch false t46615 [(3,t46616),(4,t46617),(6,t46618),(8,t46619)])
theorem t23190_ok : checkTreeNode 11 72 8 [1,6,3,0,0,2,0,4,0,5] [] [] t23190 = true := by
  dsimp only [t23190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46615_ok,t46616_ok,t46617_ok,t46618_ok,t46619_ok]
  decide +kernel
def t23189 : CertTree := (.conflictDup 6 8 8 10)
theorem t23189_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,7,4,5,6] [] [] t23189 = true := by
  decide +kernel
def t23188 : CertTree := (.conflictDup 4 6 7 9)
theorem t23188_ok : checkTreeNode 11 72 8 [1,0,3,0,7,2,0,4,5,6] [] [] t23188 = true := by
  decide +kernel
def t23187 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t23187_ok : checkTreeNode 11 72 8 [1,0,3,7,0,2,0,4,5,6] [] [] t23187 = true := by
  decide +kernel
def t23186 : CertTree := (.conflictDup 0 3 8 10)
theorem t23186_ok : checkTreeNode 11 72 8 [1,7,3,0,0,2,0,4,5,6] [] [] t23186 = true := by
  decide +kernel
def t23185 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23185_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,0,4,5,6] [7] [] t23185 = true := by
  decide +kernel
def t23184 : CertTree := (.advance 4 6 t46614)
theorem t23184_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,0,4,5,7] [] [] t23184 = true := by
  dsimp only [t23184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46614_ok]
  decide +kernel
def t23183 : CertTree := (.conflictDup 5 7 7 9)
theorem t23183_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,7,4,5,0] [] [] t23183 = true := by
  decide +kernel
def t23182 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t23182_ok : checkTreeNode 11 72 8 [1,0,3,7,6,2,0,4,5,0] [] [] t23182 = true := by
  decide +kernel
def t23181 : CertTree := (.conflictDup 0 2 4 6)
theorem t23181_ok : checkTreeNode 11 72 8 [1,7,3,0,6,2,0,4,5,0] [] [] t23181 = true := by
  decide +kernel
def t23180 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t23180_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,0,4,5,0] [7] [] t23180 = true := by
  decide +kernel
def t23179 : CertTree := (.branch false t46609 [(1,t46610),(3,t46611),(6,t46612),(8,t46613)])
theorem t23179_ok : checkTreeNode 11 72 8 [1,0,3,0,5,2,0,4,0,6] [] [] t23179 = true := by
  dsimp only [t23179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46609_ok,t46610_ok,t46611_ok,t46612_ok,t46613_ok]
  decide +kernel
def t23178 : CertTree := (.advance 1 3 t46608)
theorem t23178_ok : checkTreeNode 11 72 8 [1,5,3,0,0,2,0,4,0,7] [] [] t23178 = true := by
  dsimp only [t23178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46608_ok]
  decide +kernel
def t23177 : CertTree := (.dual 2 [(1,p 0x2a52923c73986922106)] [])
theorem t23177_ok : checkTreeNode 11 72 8 [1,5,3,0,0,2,0,4,7,0] [] [] t23177 = true := by
  decide +kernel
def t23176 : CertTree := (.conflictDup 0 3 5 7)
theorem t23176_ok : checkTreeNode 11 72 8 [1,5,3,0,0,2,7,4,0,0] [] [] t23176 = true := by
  decide +kernel
def t23175 : CertTree := (.conflictDup 0 3 4 6)
theorem t23175_ok : checkTreeNode 11 72 8 [1,5,3,0,7,2,0,4,0,0] [] [] t23175 = true := by
  decide +kernel
def t23174 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t23174_ok : checkTreeNode 11 72 8 [1,5,3,7,0,2,0,4,0,0] [] [] t23174 = true := by
  decide +kernel
def t23173 : CertTree := (.dual 30 [(1,p 0x2aa94941528e62278c41852082902),(2,p 0x2aa94941520e61e68a41842082102),(2,p 0x2aa94940f1ce61a2908),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t23173_ok : checkTreeNode 11 72 8 [1,5,3,0,0,2,0,4,0,0] [7] [] t23173 = true := by
  decide +kernel
def t8969 : CertTree := (.branch false t23196 [(1,t23197),(3,t23198),(4,t23199),(6,t23200)])
theorem t8969_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,0,4,6,5] [] [] t8969 = true := by
  dsimp only [t8969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23196_ok,t23197_ok,t23198_ok,t23199_ok,t23200_ok]
  decide +kernel
def t8968 : CertTree := (.dual 10 [(1,p 0xa94940a49c4a4c44d1883122082),(1,p 0x2a4a5034910830e1882)] [])
theorem t8968_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,6,4,0,5] [] [] t8968 = true := by
  decide +kernel
def t8967 : CertTree := (.branch false t23191 [(1,t23192),(3,t23193),(6,t23194),(8,t23195)])
theorem t8967_ok : checkTreeNode 11 72 7 [1,0,3,0,6,2,0,4,0,5] [] [] t8967 = true := by
  dsimp only [t8967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23191_ok,t23192_ok,t23193_ok,t23194_ok,t23195_ok]
  decide +kernel
def t8966 : CertTree := (.dual 10002 [(1111,p 0xa94941524e61a314818a3122082),(556,p 0xa94941120e61a314818a3122082)] [])
theorem t8966_ok : checkTreeNode 11 72 7 [1,0,3,6,0,2,0,4,0,5] [] [] t8966 = true := by
  decide +kernel
def t8965 : CertTree := (.advance 0 2 t23190)
theorem t8965_ok : checkTreeNode 11 72 7 [1,6,3,0,0,2,0,4,0,5] [] [] t8965 = true := by
  dsimp only [t8965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23190_ok]
  decide +kernel
def t8964 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t8964_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,0,4,0,5] [6] [] t8964 = true := by
  decide +kernel
def t8963 : CertTree := (.branch false t23185 [(1,t23186),(3,t23187),(4,t23188),(6,t23189)])
theorem t8963_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,0,4,5,6] [] [] t8963 = true := by
  dsimp only [t8963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23185_ok,t23186_ok,t23187_ok,t23188_ok,t23189_ok]
  decide +kernel
def t8962 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t8962_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,6,4,5,0] [] [] t8962 = true := by
  decide +kernel
def t8961 : CertTree := (.branch false t23180 [(1,t23181),(3,t23182),(6,t23183),(9,t23184)])
theorem t8961_ok : checkTreeNode 11 72 7 [1,0,3,0,6,2,0,4,5,0] [] [] t8961 = true := by
  dsimp only [t8961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23180_ok,t23181_ok,t23182_ok,t23183_ok,t23184_ok]
  decide +kernel
def t8960 : CertTree := (.conflictDup 2 4 7 9)
theorem t8960_ok : checkTreeNode 11 72 7 [1,0,3,6,0,2,0,4,5,0] [] [] t8960 = true := by
  decide +kernel
def t8959 : CertTree := (.conflictDup 1 3 7 9)
theorem t8959_ok : checkTreeNode 11 72 7 [1,6,3,0,0,2,0,4,5,0] [] [] t8959 = true := by
  decide +kernel
def t8958 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t8958_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,0,4,5,0] [6] [] t8958 = true := by
  decide +kernel
def t8957 : CertTree := (.advance 4 6 t23179)
theorem t8957_ok : checkTreeNode 11 72 7 [1,0,3,0,5,2,0,4,0,6] [] [] t8957 = true := by
  dsimp only [t8957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23179_ok]
  decide +kernel
def t8956 : CertTree := (.dual 16 [(2,p 0x15294914a41324e610728d1883122082),(1,p 0x1529490e1882),(8,p 0x5294)] [])
theorem t8956_ok : checkTreeNode 11 72 7 [1,0,3,0,5,2,0,4,6,0] [] [] t8956 = true := by
  decide +kernel
def t8955 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t8955_ok : checkTreeNode 11 72 7 [1,0,3,0,5,2,6,4,0,0] [] [] t8955 = true := by
  decide +kernel
def t8954 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t8954_ok : checkTreeNode 11 72 7 [1,0,3,6,5,2,0,4,0,0] [] [] t8954 = true := by
  decide +kernel
def t8953 : CertTree := (.conflictDup 0 2 4 6)
theorem t8953_ok : checkTreeNode 11 72 7 [1,6,3,0,5,2,0,4,0,0] [] [] t8953 = true := by
  decide +kernel
def t8952 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t8952_ok : checkTreeNode 11 72 7 [1,0,3,0,5,2,0,4,0,0] [6] [] t8952 = true := by
  decide +kernel
def t8951 : CertTree := (.branch false t23173 [(3,t23174),(4,t23175),(6,t23176),(8,t23177),(9,t23178)])
theorem t8951_ok : checkTreeNode 11 72 7 [1,5,3,0,0,2,0,4,0,0] [] [] t8951 = true := by
  dsimp only [t8951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23173_ok,t23174_ok,t23175_ok,t23176_ok,t23177_ok,t23178_ok]
  decide +kernel
def t2719 : CertTree := (.branch false t8964 [(1,t8965),(3,t8966),(4,t8967),(6,t8968),(8,t8969)])
theorem t2719_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,0,4,0,5] [] [] t2719 = true := by
  dsimp only [t2719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8964_ok,t8965_ok,t8966_ok,t8967_ok,t8968_ok,t8969_ok]
  decide +kernel
def t2718 : CertTree := (.branch false t8958 [(1,t8959),(3,t8960),(4,t8961),(6,t8962),(9,t8963)])
theorem t2718_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,0,4,5,0] [] [] t2718 = true := by
  dsimp only [t2718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8958_ok,t8959_ok,t8960_ok,t8961_ok,t8962_ok,t8963_ok]
  decide +kernel
def t2717 : CertTree := (.dual 10000 [(714,p 0x2aa94940a49c524c44f1c83122082),(1429,p 0x2a525234910830e1882),(1428,p 0x2a4a52)] [])
theorem t2717_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,5,4,0,0] [] [] t2717 = true := by
  decide +kernel
def t2716 : CertTree := (.branch false t8952 [(1,t8953),(3,t8954),(6,t8955),(8,t8956),(9,t8957)])
theorem t2716_ok : checkTreeNode 11 72 6 [1,0,3,0,5,2,0,4,0,0] [] [] t2716 = true := by
  dsimp only [t2716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8952_ok,t8953_ok,t8954_ok,t8955_ok,t8956_ok,t8957_ok]
  decide +kernel
def t2715 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2715_ok : checkTreeNode 11 72 6 [1,0,3,5,0,2,0,4,0,0] [] [] t2715 = true := by
  decide +kernel
def t2714 : CertTree := (.advance 0 2 t8951)
theorem t2714_ok : checkTreeNode 11 72 6 [1,5,3,0,0,2,0,4,0,0] [] [] t2714 = true := by
  dsimp only [t2714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8951_ok]
  decide +kernel
def t2713 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f1883162882),(2,p 0x55529282a41cc3cd1483122082),(2,p 0x1554a4a078e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t2713_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,0,4,0,0] [5] [] t2713 = true := by
  decide +kernel
def t568 : CertTree := (.branch false t2713 [(1,t2714),(3,t2715),(4,t2716),(6,t2717),(8,t2718),(9,t2719)])
theorem t568_ok : checkTreeNode 11 72 5 [1,0,3,0,0,2,0,4,0,0] [] [] t568 = true := by
  dsimp only [t568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2713_ok,t2714_ok,t2715_ok,t2716_ok,t2717_ok,t2718_ok,t2719_ok]
  decide +kernel
end Pure11L72
