import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t190725 : CertTree := (.conflictDup 6 8 8 10)
theorem t190725_ok : checkTreeNode 12 85 14 [1,11,5,9,0,3,7,8,13,2,4] [] [] t190725 = true := by
  decide +kernel
def t190724 : CertTree := (.conflictDup 1 3 4 6)
theorem t190724_ok : checkTreeNode 12 85 14 [1,11,5,9,13,3,7,8,0,2,4] [] [] t190724 = true := by
  decide +kernel
def t190723 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t190723_ok : checkTreeNode 12 85 14 [1,11,5,9,0,3,7,8,0,2,4] [13] [] t190723 = true := by
  decide +kernel
def t165562 : CertTree := (.conflictDup 1 3 8 10)
theorem t165562_ok : checkTreeNode 12 85 13 [1,9,5,0,8,3,0,7,12,2,4] [] [] t165562 = true := by
  decide +kernel
def t165561 : CertTree := (.conflictDup 0 3 5 7)
theorem t165561_ok : checkTreeNode 12 85 13 [1,9,5,0,8,3,12,7,0,2,4] [] [] t165561 = true := by
  decide +kernel
def t165560 : CertTree := (.dual 10002 [(204,p 0x172d282e59cc24e510720738c39c4),(204,p 0x5cb4a0890730839439c8),(1021,p 0x2e5a5044839839ca)] [])
theorem t165560_ok : checkTreeNode 12 85 13 [1,9,5,12,8,3,0,7,0,2,4] [] [] t165560 = true := by
  decide +kernel
def t165559 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165559_ok : checkTreeNode 12 85 13 [1,9,5,0,8,3,0,7,0,2,4] [12] [] t165559 = true := by
  decide +kernel
def t165558 : CertTree := (.branch false t190723 [(4,t190724),(8,t190725)])
theorem t165558_ok : checkTreeNode 12 85 13 [1,11,5,9,0,3,7,8,0,2,4] [] [] t165558 = true := by
  dsimp only [t165558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190723_ok,t190724_ok,t190725_ok]
  decide +kernel
def t165557 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t165557_ok : checkTreeNode 12 85 13 [1,0,5,8,0,3,7,12,9,2,4] [] [] t165557 = true := by
  decide +kernel
def t165556 : CertTree := (.conflictDup 4 6 8 11)
theorem t165556_ok : checkTreeNode 12 85 13 [1,0,5,8,12,3,7,0,9,2,4] [] [] t165556 = true := by
  decide +kernel
def t165555 : CertTree := (.conflictDup 0 2 2 4)
theorem t165555_ok : checkTreeNode 12 85 13 [1,12,5,8,0,3,7,0,9,2,4] [] [] t165555 = true := by
  decide +kernel
def t165554 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t165554_ok : checkTreeNode 12 85 13 [1,0,5,8,0,3,7,0,9,2,4] [12] [] t165554 = true := by
  decide +kernel
def t129093 : CertTree := (.branch false t165559 [(3,t165560),(6,t165561),(8,t165562)])
theorem t129093_ok : checkTreeNode 12 85 12 [1,9,5,0,8,3,0,7,0,2,4] [] [] t129093 = true := by
  dsimp only [t129093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165559_ok,t165560_ok,t165561_ok,t165562_ok]
  decide +kernel
def t129092 : CertTree := (.conflictDup 2 4 8 10)
theorem t129092_ok : checkTreeNode 12 85 12 [1,9,5,8,0,3,0,7,11,2,4] [] [] t129092 = true := by
  decide +kernel
def t129091 : CertTree := (.conflictDup 1 3 5 7)
theorem t129091_ok : checkTreeNode 12 85 12 [1,9,5,8,0,3,11,7,0,2,4] [] [] t129091 = true := by
  decide +kernel
def t129090 : CertTree := (.conflictDup 1 3 4 6)
theorem t129090_ok : checkTreeNode 12 85 12 [1,9,5,8,11,3,0,7,0,2,4] [] [] t129090 = true := by
  decide +kernel
def t129089 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129089_ok : checkTreeNode 12 85 12 [1,9,5,8,0,3,0,7,0,2,4] [11] [] t129089 = true := by
  decide +kernel
def t129088 : CertTree := (.conflictDup 1 3 8 10)
theorem t129088_ok : checkTreeNode 12 85 12 [1,8,5,10,0,3,0,7,11,2,4] [] [] t129088 = true := by
  decide +kernel
def t129087 : CertTree := (.conflictDup 0 3 5 7)
theorem t129087_ok : checkTreeNode 12 85 12 [1,8,5,10,0,3,11,7,0,2,4] [] [] t129087 = true := by
  decide +kernel
def t129086 : CertTree := (.conflictDup 0 3 4 6)
theorem t129086_ok : checkTreeNode 12 85 12 [1,8,5,10,11,3,0,7,0,2,4] [] [] t129086 = true := by
  decide +kernel
def t129085 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129085_ok : checkTreeNode 12 85 12 [1,8,5,10,0,3,0,7,0,2,4] [11] [] t129085 = true := by
  decide +kernel
def t129084 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t129084_ok : checkTreeNode 12 85 12 [1,0,5,9,0,3,7,8,11,2,4] [] [] t129084 = true := by
  decide +kernel
def t129083 : CertTree := (.conflictDup 2 4 4 6)
theorem t129083_ok : checkTreeNode 12 85 12 [1,0,5,9,11,3,7,8,0,2,4] [] [] t129083 = true := by
  decide +kernel
def t129082 : CertTree := (.advance 0 2 t165558)
theorem t129082_ok : checkTreeNode 12 85 12 [1,11,5,9,0,3,7,8,0,2,4] [] [] t129082 = true := by
  dsimp only [t129082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165558_ok]
  decide +kernel
def t129081 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t129081_ok : checkTreeNode 12 85 12 [1,0,5,9,0,3,7,8,0,2,4] [11] [] t129081 = true := by
  decide +kernel
def t129080 : CertTree := (.branch false t165554 [(1,t165555),(4,t165556),(7,t165557)])
theorem t129080_ok : checkTreeNode 12 85 12 [1,0,5,8,0,3,7,0,9,2,4] [] [] t129080 = true := by
  dsimp only [t129080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165554_ok,t165555_ok,t165556_ok,t165557_ok]
  decide +kernel
def t129079 : CertTree := (.conflictDup 2 4 8 10)
theorem t129079_ok : checkTreeNode 12 85 12 [1,0,5,8,0,3,7,9,11,2,4] [] [] t129079 = true := by
  decide +kernel
def t129078 : CertTree := (.conflictDup 3 5 5 8)
theorem t129078_ok : checkTreeNode 12 85 12 [1,0,5,8,11,3,7,9,0,2,4] [] [] t129078 = true := by
  decide +kernel
def t129077 : CertTree := (.conflictDup 1 3 6 8)
theorem t129077_ok : checkTreeNode 12 85 12 [1,11,5,8,0,3,7,9,0,2,4] [] [] t129077 = true := by
  decide +kernel
def t129076 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t129076_ok : checkTreeNode 12 85 12 [1,0,5,8,0,3,7,9,0,2,4] [11] [] t129076 = true := by
  decide +kernel
def t91626 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91626_ok : checkTreeNode 12 85 11 [1,0,5,9,0,3,8,7,10,2,4] [] [] t91626 = true := by
  decide +kernel
def t91625 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t91625_ok : checkTreeNode 12 85 11 [1,0,5,9,10,3,8,7,0,2,4] [] [] t91625 = true := by
  decide +kernel
def t91624 : CertTree := (.conflictDup 1 3 6 8)
theorem t91624_ok : checkTreeNode 12 85 11 [1,10,5,9,0,3,8,7,0,2,4] [] [] t91624 = true := by
  decide +kernel
def t91623 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91623_ok : checkTreeNode 12 85 11 [1,0,5,9,0,3,8,7,0,2,4] [10] [] t91623 = true := by
  decide +kernel
def t91622 : CertTree := (.advance 4 6 t129093)
theorem t91622_ok : checkTreeNode 12 85 11 [1,9,5,0,8,3,0,7,0,2,4] [] [] t91622 = true := by
  dsimp only [t91622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129093_ok]
  decide +kernel
def t91621 : CertTree := (.conflictDup 6 8 8 11)
theorem t91621_ok : checkTreeNode 12 85 11 [1,0,5,8,0,3,9,7,10,2,4] [] [] t91621 = true := by
  decide +kernel
def t91620 : CertTree := (.conflictDup 2 4 4 6)
theorem t91620_ok : checkTreeNode 12 85 11 [1,0,5,8,10,3,9,7,0,2,4] [] [] t91620 = true := by
  decide +kernel
def t91619 : CertTree := (.conflictDup 0 3 6 8)
theorem t91619_ok : checkTreeNode 12 85 11 [1,10,5,8,0,3,9,7,0,2,4] [] [] t91619 = true := by
  decide +kernel
def t91618 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91618_ok : checkTreeNode 12 85 11 [1,0,5,8,0,3,9,7,0,2,4] [10] [] t91618 = true := by
  decide +kernel
def t91617 : CertTree := (.branch false t129089 [(4,t129090),(6,t129091),(8,t129092)])
theorem t91617_ok : checkTreeNode 12 85 11 [1,9,5,8,0,3,0,7,0,2,4] [] [] t91617 = true := by
  dsimp only [t91617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129089_ok,t129090_ok,t129091_ok,t129092_ok]
  decide +kernel
def t91616 : CertTree := (.dual 8 [(1,p 0x1120e61a68841842082102),(2,p 0xf1ce61a2108)] [])
theorem t91616_ok : checkTreeNode 12 85 11 [1,8,5,0,0,3,0,7,10,2,4] [] [] t91616 = true := by
  decide +kernel
def t91615 : CertTree := (.conflictDup 1 3 5 7)
theorem t91615_ok : checkTreeNode 12 85 11 [1,8,5,0,0,3,10,7,0,2,4] [] [] t91615 = true := by
  decide +kernel
def t91614 : CertTree := (.conflictDup 1 3 4 6)
theorem t91614_ok : checkTreeNode 12 85 11 [1,8,5,0,10,3,0,7,0,2,4] [] [] t91614 = true := by
  decide +kernel
def t91613 : CertTree := (.branch false t129085 [(4,t129086),(6,t129087),(8,t129088)])
theorem t91613_ok : checkTreeNode 12 85 11 [1,8,5,10,0,3,0,7,0,2,4] [] [] t91613 = true := by
  dsimp only [t91613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129085_ok,t129086_ok,t129087_ok,t129088_ok]
  decide +kernel
def t91612 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t91612_ok : checkTreeNode 12 85 11 [1,8,5,0,0,3,0,7,0,2,4] [10] [] t91612 = true := by
  decide +kernel
def t91611 : CertTree := (.branch false t129081 [(1,t129082),(4,t129083),(8,t129084)])
theorem t91611_ok : checkTreeNode 12 85 11 [1,0,5,9,0,3,7,8,0,2,4] [] [] t91611 = true := by
  dsimp only [t91611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129081_ok,t129082_ok,t129083_ok,t129084_ok]
  decide +kernel
def t91610 : CertTree := (.advance 8 10 t129080)
theorem t91610_ok : checkTreeNode 12 85 11 [1,0,5,8,0,3,7,0,9,2,4] [] [] t91610 = true := by
  dsimp only [t91610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129080_ok]
  decide +kernel
def t91609 : CertTree := (.branch false t129076 [(1,t129077),(4,t129078),(8,t129079)])
theorem t91609_ok : checkTreeNode 12 85 11 [1,0,5,8,0,3,7,9,0,2,4] [] [] t91609 = true := by
  dsimp only [t91609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129076_ok,t129077_ok,t129078_ok,t129079_ok]
  decide +kernel
def t91608 : CertTree := (.conflictDup 2 4 8 10)
theorem t91608_ok : checkTreeNode 12 85 11 [1,0,5,7,0,3,8,9,10,2,4] [] [] t91608 = true := by
  decide +kernel
def t91607 : CertTree := (.conflictDup 3 5 6 8)
theorem t91607_ok : checkTreeNode 12 85 11 [1,0,5,7,10,3,8,9,0,2,4] [] [] t91607 = true := by
  decide +kernel
def t91606 : CertTree := (.conflictDup 0 2 5 7)
theorem t91606_ok : checkTreeNode 12 85 11 [1,10,5,7,0,3,8,9,0,2,4] [] [] t91606 = true := by
  decide +kernel
def t91605 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91605_ok : checkTreeNode 12 85 11 [1,0,5,7,0,3,8,9,0,2,4] [10] [] t91605 = true := by
  decide +kernel
def t55212 : CertTree := (.conflictDup 6 8 8 11)
theorem t55212_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,8,7,9,2,4] [] [] t55212 = true := by
  decide +kernel
def t55211 : CertTree := (.dual 10000 [(625,p 0x5cb4a05a4e2d261492911c831a3082),(312,p 0xb92940910830e1882),(1251,p 0xa1082)] [])
theorem t55211_ok : checkTreeNode 12 85 10 [1,0,5,0,9,3,8,7,0,2,4] [] [] t55211 = true := by
  decide +kernel
def t55210 : CertTree := (.branch false t91623 [(1,t91624),(4,t91625),(8,t91626)])
theorem t55210_ok : checkTreeNode 12 85 10 [1,0,5,9,0,3,8,7,0,2,4] [] [] t55210 = true := by
  dsimp only [t55210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91623_ok,t91624_ok,t91625_ok,t91626_ok]
  decide +kernel
def t55209 : CertTree := (.conflictDup 0 3 6 8)
theorem t55209_ok : checkTreeNode 12 85 10 [1,9,5,0,0,3,8,7,0,2,4] [] [] t55209 = true := by
  decide +kernel
def t55208 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t55208_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,8,7,0,2,4] [9] [] t55208 = true := by
  decide +kernel
def t55207 : CertTree := (.conflictDup 4 6 8 10)
theorem t55207_ok : checkTreeNode 12 85 10 [1,0,5,0,8,3,0,7,9,2,4] [] [] t55207 = true := by
  decide +kernel
def t55206 : CertTree := (.dual 10000 [(625,p 0x5cb4a05a4e2d261492911c831a3082),(312,p 0xb92940910830e1882),(1251,p 0xa1082)] [])
theorem t55206_ok : checkTreeNode 12 85 10 [1,0,5,0,8,3,9,7,0,2,4] [] [] t55206 = true := by
  decide +kernel
def t55205 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55205_ok : checkTreeNode 12 85 10 [1,0,5,9,8,3,0,7,0,2,4] [] [] t55205 = true := by
  decide +kernel
def t55204 : CertTree := (.advance 0 2 t91622)
theorem t55204_ok : checkTreeNode 12 85 10 [1,9,5,0,8,3,0,7,0,2,4] [] [] t55204 = true := by
  dsimp only [t55204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91622_ok]
  decide +kernel
def t55203 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55203_ok : checkTreeNode 12 85 10 [1,0,5,0,8,3,0,7,0,2,4] [9] [] t55203 = true := by
  decide +kernel
def t55202 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t55202_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,0,7,9,2,4] [] [] t55202 = true := by
  decide +kernel
def t55201 : CertTree := (.branch false t91618 [(1,t91619),(4,t91620),(8,t91621)])
theorem t55201_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,9,7,0,2,4] [] [] t55201 = true := by
  dsimp only [t55201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91618_ok,t91619_ok,t91620_ok,t91621_ok]
  decide +kernel
def t55200 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t55200_ok : checkTreeNode 12 85 10 [1,0,5,8,9,3,0,7,0,2,4] [] [] t55200 = true := by
  decide +kernel
def t55199 : CertTree := (.advance 0 2 t91617)
theorem t55199_ok : checkTreeNode 12 85 10 [1,9,5,8,0,3,0,7,0,2,4] [] [] t55199 = true := by
  dsimp only [t55199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91617_ok]
  decide +kernel
def t55198 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55198_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,0,7,0,2,4] [9] [] t55198 = true := by
  decide +kernel
def t55197 : CertTree := (.branch false t91612 [(3,t91613),(4,t91614),(6,t91615),(8,t91616)])
theorem t55197_ok : checkTreeNode 12 85 10 [1,8,5,0,0,3,0,7,0,2,4] [] [] t55197 = true := by
  dsimp only [t55197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91612_ok,t91613_ok,t91614_ok,t91615_ok,t91616_ok]
  decide +kernel
def t55196 : CertTree := (.conflictDup 6 8 8 11)
theorem t55196_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,7,8,9,2,4] [] [] t55196 = true := by
  decide +kernel
def t55195 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938b14830e1882),(1731,p 0xa1082)] [])
theorem t55195_ok : checkTreeNode 12 85 10 [1,0,5,0,9,3,7,8,0,2,4] [] [] t55195 = true := by
  decide +kernel
def t55194 : CertTree := (.advance 5 7 t91611)
theorem t55194_ok : checkTreeNode 12 85 10 [1,0,5,9,0,3,7,8,0,2,4] [] [] t55194 = true := by
  dsimp only [t55194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91611_ok]
  decide +kernel
def t55193 : CertTree := (.conflictDup 0 3 6 8)
theorem t55193_ok : checkTreeNode 12 85 10 [1,9,5,0,0,3,7,8,0,2,4] [] [] t55193 = true := by
  decide +kernel
def t55192 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t55192_ok : checkTreeNode 12 85 10 [1,0,5,0,0,3,7,8,0,2,4] [9] [] t55192 = true := by
  decide +kernel
def t55191 : CertTree := (.advance 5 7 t91610)
theorem t55191_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,7,0,9,2,4] [] [] t55191 = true := by
  dsimp only [t55191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91610_ok]
  decide +kernel
def t55190 : CertTree := (.advance 5 7 t91609)
theorem t55190_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,7,9,0,2,4] [] [] t55190 = true := by
  dsimp only [t55190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91609_ok]
  decide +kernel
def t55189 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t55189_ok : checkTreeNode 12 85 10 [1,0,5,8,9,3,7,0,0,2,4] [] [] t55189 = true := by
  decide +kernel
def t55188 : CertTree := (.conflictDup 0 2 5 7)
theorem t55188_ok : checkTreeNode 12 85 10 [1,9,5,8,0,3,7,0,0,2,4] [] [] t55188 = true := by
  decide +kernel
def t55187 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t55187_ok : checkTreeNode 12 85 10 [1,0,5,8,0,3,7,0,0,2,4] [9] [] t55187 = true := by
  decide +kernel
def t55186 : CertTree := (.dual 5 [(1,p 0x1120e60e728d14830e1882)] [])
theorem t55186_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,0,8,9,2,4] [] [] t55186 = true := by
  decide +kernel
def t55185 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938b14830e1882),(1731,p 0xa1082)] [])
theorem t55185_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,9,8,0,2,4] [] [] t55185 = true := by
  decide +kernel
def t55184 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t55184_ok : checkTreeNode 12 85 10 [1,0,5,9,7,3,0,8,0,2,4] [] [] t55184 = true := by
  decide +kernel
def t55183 : CertTree := (.conflictDup 0 2 4 6)
theorem t55183_ok : checkTreeNode 12 85 10 [1,9,5,0,7,3,0,8,0,2,4] [] [] t55183 = true := by
  decide +kernel
def t55182 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t55182_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,0,8,0,2,4] [9] [] t55182 = true := by
  decide +kernel
def t55181 : CertTree := (.conflictDup 5 7 8 10)
theorem t55181_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,8,0,9,2,4] [] [] t55181 = true := by
  decide +kernel
def t55180 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938b14830e1882),(1731,p 0xa1082)] [])
theorem t55180_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,8,9,0,2,4] [] [] t55180 = true := by
  decide +kernel
def t55179 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t55179_ok : checkTreeNode 12 85 10 [1,0,5,9,7,3,8,0,0,2,4] [] [] t55179 = true := by
  decide +kernel
def t55178 : CertTree := (.conflictDup 0 2 4 6)
theorem t55178_ok : checkTreeNode 12 85 10 [1,9,5,0,7,3,8,0,0,2,4] [] [] t55178 = true := by
  decide +kernel
def t55177 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t55177_ok : checkTreeNode 12 85 10 [1,0,5,0,7,3,8,0,0,2,4] [9] [] t55177 = true := by
  decide +kernel
def t55176 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t55176_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,0,8,9,2,4] [] [] t55176 = true := by
  decide +kernel
def t55175 : CertTree := (.conflictDup 2 4 5 7)
theorem t55175_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,9,8,0,2,4] [] [] t55175 = true := by
  decide +kernel
def t55174 : CertTree := (.conflictDup 2 4 4 6)
theorem t55174_ok : checkTreeNode 12 85 10 [1,0,5,7,9,3,0,8,0,2,4] [] [] t55174 = true := by
  decide +kernel
def t55173 : CertTree := (.dual 10001 [(667,p 0x1729282241cc3c62903146),(1333,p 0xb94941120e61a3148),(1333,p 0x39ce)] [])
theorem t55173_ok : checkTreeNode 12 85 10 [1,9,5,7,0,3,0,8,0,2,4] [] [] t55173 = true := by
  decide +kernel
def t55172 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55172_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,0,8,0,2,4] [9] [] t55172 = true := by
  decide +kernel
def t55171 : CertTree := (.conflictDup 5 7 8 10)
theorem t55171_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,8,0,9,2,4] [] [] t55171 = true := by
  decide +kernel
def t55170 : CertTree := (.branch false t91605 [(1,t91606),(4,t91607),(8,t91608)])
theorem t55170_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,8,9,0,2,4] [] [] t55170 = true := by
  dsimp only [t55170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91605_ok,t91606_ok,t91607_ok,t91608_ok]
  decide +kernel
def t55169 : CertTree := (.conflictDup 2 4 4 6)
theorem t55169_ok : checkTreeNode 12 85 10 [1,0,5,7,9,3,8,0,0,2,4] [] [] t55169 = true := by
  decide +kernel
def t55168 : CertTree := (.dual 10000 [(3333,p 0x5d121071a2948),(3334,p 0x4210)] [])
theorem t55168_ok : checkTreeNode 12 85 10 [1,9,5,7,0,3,8,0,0,2,4] [] [] t55168 = true := by
  decide +kernel
def t55167 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t55167_ok : checkTreeNode 12 85 10 [1,0,5,7,0,3,8,0,0,2,4] [9] [] t55167 = true := by
  decide +kernel
def t29522 : CertTree := (.dual 10000 [(86,p 0x2e51cc44d1883122082),(948,p 0x2641cc3cd1483122082),(259,p 0x2241cc3cd14830e1882),(690,p 0x88e730d14840e1882)] [])
theorem t29522_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,0,8,7,2,4] [] [] t29522 = true := by
  decide +kernel
def t29521 : CertTree := (.dual 9998 [(769,p 0x5cb41c520c3cf1883122082),(769,p 0x421034910830e1882),(385,p 0x421034910830a1082),(385,p 0x10840d10840a1082),(384,p 0xd10840a1082)] [])
theorem t29521_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,8,0,7,2,4] [] [] t29521 = true := by
  decide +kernel
def t29520 : CertTree := (.dual 10001 [(1667,p 0x5d11ce60e728d14830e1882),(1666,p 0x89e39cc10840a1082)] [])
theorem t29520_ok : checkTreeNode 12 85 9 [1,0,5,0,8,3,0,0,7,2,4] [] [] t29520 = true := by
  decide +kernel
def t29519 : CertTree := (.conflictDup 2 4 8 11)
theorem t29519_ok : checkTreeNode 12 85 9 [1,0,5,8,0,3,0,0,7,2,4] [] [] t29519 = true := by
  decide +kernel
def t29518 : CertTree := (.conflictDup 1 3 8 11)
theorem t29518_ok : checkTreeNode 12 85 9 [1,8,5,0,0,3,0,0,7,2,4] [] [] t29518 = true := by
  decide +kernel
def t29517 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t29517_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,0,0,7,2,4] [8] [] t29517 = true := by
  decide +kernel
def t29516 : CertTree := (.dual 10000 [(86,p 0x2e51cc44d1883122082),(948,p 0x2641cc3cd1483122082),(259,p 0x2241cc3cd14830e1882),(690,p 0x88e730d14840e1882)] [])
theorem t29516_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,0,7,8,2,4] [] [] t29516 = true := by
  decide +kernel
def t29515 : CertTree := (.branch false t55208 [(1,t55209),(3,t55210),(4,t55211),(8,t55212)])
theorem t29515_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,8,7,0,2,4] [] [] t29515 = true := by
  dsimp only [t29515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55208_ok,t55209_ok,t55210_ok,t55211_ok,t55212_ok]
  decide +kernel
def t29514 : CertTree := (.branch false t55203 [(1,t55204),(3,t55205),(6,t55206),(8,t55207)])
theorem t29514_ok : checkTreeNode 12 85 9 [1,0,5,0,8,3,0,7,0,2,4] [] [] t29514 = true := by
  dsimp only [t29514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55203_ok,t55204_ok,t55205_ok,t55206_ok,t55207_ok]
  decide +kernel
def t29513 : CertTree := (.branch false t55198 [(1,t55199),(4,t55200),(6,t55201),(8,t55202)])
theorem t29513_ok : checkTreeNode 12 85 9 [1,0,5,8,0,3,0,7,0,2,4] [] [] t29513 = true := by
  dsimp only [t29513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55198_ok,t55199_ok,t55200_ok,t55201_ok,t55202_ok]
  decide +kernel
def t29512 : CertTree := (.advance 0 2 t55197)
theorem t29512_ok : checkTreeNode 12 85 9 [1,8,5,0,0,3,0,7,0,2,4] [] [] t29512 = true := by
  dsimp only [t29512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55197_ok]
  decide +kernel
def t29511 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t29511_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,0,7,0,2,4] [8] [] t29511 = true := by
  decide +kernel
def t29510 : CertTree := (.conflictDup 5 7 8 10)
theorem t29510_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,7,0,8,2,4] [] [] t29510 = true := by
  decide +kernel
def t29509 : CertTree := (.branch false t55192 [(1,t55193),(3,t55194),(4,t55195),(8,t55196)])
theorem t29509_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,7,8,0,2,4] [] [] t29509 = true := by
  dsimp only [t29509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55192_ok,t55193_ok,t55194_ok,t55195_ok,t55196_ok]
  decide +kernel
def t29508 : CertTree := (.dual 10000 [(98,p 0xbae5a0e2d0616829120831e3882),(294,p 0xbae5a0e2d061482911c831a3082),(588,p 0x5d1210710830b10830e1882),(295,p 0x2e890838b10830e1882),(588,p 0x2e890838910830e1882)] [])
theorem t29508_ok : checkTreeNode 12 85 9 [1,0,5,0,8,3,7,0,0,2,4] [] [] t29508 = true := by
  decide +kernel
def t29507 : CertTree := (.branch false t55187 [(1,t55188),(4,t55189),(7,t55190),(8,t55191)])
theorem t29507_ok : checkTreeNode 12 85 9 [1,0,5,8,0,3,7,0,0,2,4] [] [] t29507 = true := by
  dsimp only [t29507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55187_ok,t55188_ok,t55189_ok,t55190_ok,t55191_ok]
  decide +kernel
def t29506 : CertTree := (.dual 5 [(1,p 0x2e89083884186922106),(1,p 0x5484206922106),(1,p 0x2108162108)] [])
theorem t29506_ok : checkTreeNode 12 85 9 [1,8,5,0,0,3,7,0,0,2,4] [] [] t29506 = true := by
  decide +kernel
def t29505 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t29505_ok : checkTreeNode 12 85 9 [1,0,5,0,0,3,7,0,0,2,4] [8] [] t29505 = true := by
  decide +kernel
def t29504 : CertTree := (.conflictDup 4 6 8 10)
theorem t29504_ok : checkTreeNode 12 85 9 [1,0,5,0,7,3,0,0,8,2,4] [] [] t29504 = true := by
  decide +kernel
def t29503 : CertTree := (.branch false t55182 [(1,t55183),(3,t55184),(6,t55185),(8,t55186)])
theorem t29503_ok : checkTreeNode 12 85 9 [1,0,5,0,7,3,0,8,0,2,4] [] [] t29503 = true := by
  dsimp only [t29503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55182_ok,t55183_ok,t55184_ok,t55185_ok,t55186_ok]
  decide +kernel
def t29502 : CertTree := (.branch false t55177 [(1,t55178),(3,t55179),(7,t55180),(8,t55181)])
theorem t29502_ok : checkTreeNode 12 85 9 [1,0,5,0,7,3,8,0,0,2,4] [] [] t29502 = true := by
  dsimp only [t29502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55177_ok,t55178_ok,t55179_ok,t55180_ok,t55181_ok]
  decide +kernel
def t29501 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t29501_ok : checkTreeNode 12 85 9 [1,0,5,8,7,3,0,0,0,2,4] [] [] t29501 = true := by
  decide +kernel
def t29500 : CertTree := (.dual 9999 [(833,p 0xbae890730739468c41842082102),(2500,p 0x5513c73982108),(834,p 0x44739c2108),(1666,p 0x4210)] [])
theorem t29500_ok : checkTreeNode 12 85 9 [1,8,5,0,7,3,0,0,0,2,4] [] [] t29500 = true := by
  decide +kernel
def t29499 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t29499_ok : checkTreeNode 12 85 9 [1,0,5,0,7,3,0,0,0,2,4] [8] [] t29499 = true := by
  decide +kernel
def t29498 : CertTree := (.dual 8 [(1,p 0x5d320e61e314818a3122082),(1,p 0x89e39cc14a50a1082)] [])
theorem t29498_ok : checkTreeNode 12 85 9 [1,0,5,7,0,3,0,0,8,2,4] [] [] t29498 = true := by
  decide +kernel
def t29497 : CertTree := (.branch false t55172 [(1,t55173),(4,t55174),(6,t55175),(8,t55176)])
theorem t29497_ok : checkTreeNode 12 85 9 [1,0,5,7,0,3,0,8,0,2,4] [] [] t29497 = true := by
  dsimp only [t29497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55172_ok,t55173_ok,t55174_ok,t55175_ok,t55176_ok]
  decide +kernel
def t29496 : CertTree := (.branch false t55167 [(1,t55168),(4,t55169),(7,t55170),(8,t55171)])
theorem t29496_ok : checkTreeNode 12 85 9 [1,0,5,7,0,3,8,0,0,2,4] [] [] t29496 = true := by
  dsimp only [t29496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55167_ok,t55168_ok,t55169_ok,t55170_ok,t55171_ok]
  decide +kernel
def t29495 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t29495_ok : checkTreeNode 12 85 9 [1,0,5,7,8,3,0,0,0,2,4] [] [] t29495 = true := by
  decide +kernel
def t29494 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t29494_ok : checkTreeNode 12 85 9 [1,8,5,7,0,3,0,0,0,2,4] [] [] t29494 = true := by
  decide +kernel
def t29493 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t29493_ok : checkTreeNode 12 85 9 [1,0,5,7,0,3,0,0,0,2,4] [8] [] t29493 = true := by
  decide +kernel
def t15021 : CertTree := (.branch false t29517 [(1,t29518),(3,t29519),(4,t29520),(6,t29521),(7,t29522)])
theorem t15021_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,0,0,7,2,4] [] [] t15021 = true := by
  dsimp only [t15021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29517_ok,t29518_ok,t29519_ok,t29520_ok,t29521_ok,t29522_ok]
  decide +kernel
def t15020 : CertTree := (.branch false t29511 [(1,t29512),(3,t29513),(4,t29514),(6,t29515),(8,t29516)])
theorem t15020_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,0,7,0,2,4] [] [] t15020 = true := by
  dsimp only [t15020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29511_ok,t29512_ok,t29513_ok,t29514_ok,t29515_ok,t29516_ok]
  decide +kernel
def t15019 : CertTree := (.branch false t29505 [(1,t29506),(3,t29507),(4,t29508),(7,t29509),(8,t29510)])
theorem t15019_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,7,0,0,2,4] [] [] t15019 = true := by
  dsimp only [t15019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29505_ok,t29506_ok,t29507_ok,t29508_ok,t29509_ok,t29510_ok]
  decide +kernel
def t15018 : CertTree := (.branch false t29499 [(1,t29500),(3,t29501),(6,t29502),(7,t29503),(8,t29504)])
theorem t15018_ok : checkTreeNode 12 85 8 [1,0,5,0,7,3,0,0,0,2,4] [] [] t15018 = true := by
  dsimp only [t15018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29499_ok,t29500_ok,t29501_ok,t29502_ok,t29503_ok,t29504_ok]
  decide +kernel
def t15017 : CertTree := (.branch false t29493 [(1,t29494),(4,t29495),(6,t29496),(7,t29497),(8,t29498)])
theorem t15017_ok : checkTreeNode 12 85 8 [1,0,5,7,0,3,0,0,0,2,4] [] [] t15017 = true := by
  dsimp only [t15017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29493_ok,t29494_ok,t29495_ok,t29496_ok,t29497_ok,t29498_ok]
  decide +kernel
def t15016 : CertTree := (.dual 2 [(1,p 0x5513c73986922106),(1,p 0x4210)] [])
theorem t15016_ok : checkTreeNode 12 85 8 [1,7,5,0,0,3,0,0,0,2,4] [] [] t15016 = true := by
  decide +kernel
def t15015 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t15015_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,0,0,0,2,4] [7] [] t15015 = true := by
  decide +kernel
def t7053 : CertTree := (.branch false t15015 [(1,t15016),(3,t15017),(4,t15018),(6,t15019),(7,t15020),(8,t15021)])
theorem t7053_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,0,0,0,2,4] [] [] t7053 = true := by
  dsimp only [t7053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15015_ok,t15016_ok,t15017_ok,t15018_ok,t15019_ok,t15020_ok,t15021_ok]
  decide +kernel
def t2737 : CertTree := (.advance 9 11 t7053)
theorem t2737_ok : checkTreeNode 12 85 6 [1,0,5,0,0,3,0,0,0,2,4] [] [] t2737 = true := by
  dsimp only [t2737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7053_ok]
  decide +kernel
end Pure12L85
