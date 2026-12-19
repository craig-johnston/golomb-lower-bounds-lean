import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226178 : CertTree := (.conflictDup 2 5 7 10)
theorem t226178_ok : checkTreeNode 11 72 16 [1,8,3,15,5,2,14,13,4,6] [] [] t226178 = true := by
  decide +kernel
def t226177 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t226177_ok : checkTreeNode 11 72 16 [1,8,3,0,5,2,14,13,4,6] [15] [] t226177 = true := by
  decide +kernel
def t221149 : CertTree := (.conflictDup 1 4 7 10)
theorem t221149_ok : checkTreeNode 11 72 15 [1,8,3,13,0,2,5,14,4,6] [] [] t221149 = true := by
  decide +kernel
def t221148 : CertTree := (.conflictDup 2 4 4 6)
theorem t221148_ok : checkTreeNode 11 72 15 [1,8,3,13,14,2,5,0,4,6] [] [] t221148 = true := by
  decide +kernel
def t221147 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t221147_ok : checkTreeNode 11 72 15 [1,8,3,13,0,2,5,0,4,6] [14] [] t221147 = true := by
  decide +kernel
def t221146 : CertTree := (.branch false t226177 [(3,t226178)])
theorem t221146_ok : checkTreeNode 11 72 15 [1,8,3,0,5,2,14,13,4,6] [] [] t221146 = true := by
  dsimp only [t221146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226177_ok,t226178_ok]
  decide +kernel
def t221145 : CertTree := (.conflictDup 2 4 7 9)
theorem t221145_ok : checkTreeNode 11 72 15 [1,8,3,14,5,2,0,13,4,6] [] [] t221145 = true := by
  decide +kernel
def t221144 : CertTree := (.dual 1 [] [])
theorem t221144_ok : checkTreeNode 11 72 15 [1,8,3,0,5,2,0,13,4,6] [14] [] t221144 = true := by
  decide +kernel
def t209524 : CertTree := (.conflictDup 0 4 7 10)
theorem t209524_ok : checkTreeNode 11 72 14 [1,11,3,7,0,2,6,13,4,5] [] [] t209524 = true := by
  decide +kernel
def t209523 : CertTree := (.conflictDup 1 4 4 7)
theorem t209523_ok : checkTreeNode 11 72 14 [1,11,3,7,13,2,6,0,4,5] [] [] t209523 = true := by
  decide +kernel
def t209522 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209522_ok : checkTreeNode 11 72 14 [1,11,3,7,0,2,6,0,4,5] [13] [] t209522 = true := by
  decide +kernel
def t209521 : CertTree := (.dual 2 [(1,p 0x6922106)] [])
theorem t209521_ok : checkTreeNode 11 72 14 [1,8,3,0,0,2,5,13,4,6] [] [] t209521 = true := by
  decide +kernel
def t209520 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t209520_ok : checkTreeNode 11 72 14 [1,8,3,0,13,2,5,0,4,6] [] [] t209520 = true := by
  decide +kernel
def t209519 : CertTree := (.branch false t221147 [(4,t221148),(7,t221149)])
theorem t209519_ok : checkTreeNode 11 72 14 [1,8,3,13,0,2,5,0,4,6] [] [] t209519 = true := by
  dsimp only [t209519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221147_ok,t221148_ok,t221149_ok]
  decide +kernel
def t209518 : CertTree := (.dual 10005 [(556,p 0x2a520e29062278e41862082102),(1111,p 0x13210710830f24420c2104)] [])
theorem t209518_ok : checkTreeNode 11 72 14 [1,8,3,0,0,2,5,0,4,6] [13] [] t209518 = true := by
  decide +kernel
def t209517 : CertTree := (.branch false t221144 [(3,t221145),(6,t221146)])
theorem t209517_ok : checkTreeNode 11 72 14 [1,8,3,0,5,2,0,13,4,6] [] [] t209517 = true := by
  dsimp only [t209517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221144_ok,t221145_ok,t221146_ok]
  decide +kernel
def t209516 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t209516_ok : checkTreeNode 11 72 14 [1,8,3,0,5,2,13,0,4,6] [] [] t209516 = true := by
  decide +kernel
def t209515 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t209515_ok : checkTreeNode 11 72 14 [1,8,3,13,5,2,0,0,4,6] [] [] t209515 = true := by
  decide +kernel
def t209514 : CertTree := (.dual 2 [(1,p 0xf1ce6122106)] [])
theorem t209514_ok : checkTreeNode 11 72 14 [1,8,3,0,5,2,0,0,4,6] [13] [] t209514 = true := by
  decide +kernel
def t209513 : CertTree := (.conflictDup 0 4 6 8)
theorem t209513_ok : checkTreeNode 11 72 14 [1,11,3,5,0,2,7,13,4,6] [] [] t209513 = true := by
  decide +kernel
def t209512 : CertTree := (.conflictDup 0 3 4 6)
theorem t209512_ok : checkTreeNode 11 72 14 [1,11,3,5,13,2,7,0,4,6] [] [] t209512 = true := by
  decide +kernel
def t209511 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209511_ok : checkTreeNode 11 72 14 [1,11,3,5,0,2,7,0,4,6] [13] [] t209511 = true := by
  decide +kernel
def t187145 : CertTree := (.branch false t209522 [(4,t209523),(7,t209524)])
theorem t187145_ok : checkTreeNode 11 72 13 [1,11,3,7,0,2,6,0,4,5] [] [] t187145 = true := by
  dsimp only [t187145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209522_ok,t209523_ok,t209524_ok]
  decide +kernel
def t187144 : CertTree := (.branch false t209518 [(3,t209519),(4,t209520),(7,t209521)])
theorem t187144_ok : checkTreeNode 11 72 13 [1,8,3,0,0,2,5,0,4,6] [] [] t187144 = true := by
  dsimp only [t187144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209518_ok,t209519_ok,t209520_ok,t209521_ok]
  decide +kernel
def t187143 : CertTree := (.branch false t209514 [(3,t209515),(6,t209516),(7,t209517)])
theorem t187143_ok : checkTreeNode 11 72 13 [1,8,3,0,5,2,0,0,4,6] [] [] t187143 = true := by
  dsimp only [t187143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209514_ok,t209515_ok,t209516_ok,t209517_ok]
  decide +kernel
def t187142 : CertTree := (.branch false t209511 [(4,t209512),(7,t209513)])
theorem t187142_ok : checkTreeNode 11 72 13 [1,11,3,5,0,2,7,0,4,6] [] [] t187142 = true := by
  dsimp only [t187142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209511_ok,t209512_ok,t209513_ok]
  decide +kernel
def t156089 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t156089_ok : checkTreeNode 11 72 12 [1,0,3,7,0,2,6,11,4,5] [] [] t156089 = true := by
  decide +kernel
def t156088 : CertTree := (.dual 16 [(1,p 0x2a520e25061a2882),(1,p 0x2a520e2506162082)] [])
theorem t156088_ok : checkTreeNode 11 72 12 [1,0,3,7,11,2,6,0,4,5] [] [] t156088 = true := by
  decide +kernel
def t156087 : CertTree := (.advance 0 2 t187145)
theorem t156087_ok : checkTreeNode 11 72 12 [1,11,3,7,0,2,6,0,4,5] [] [] t156087 = true := by
  dsimp only [t156087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187145_ok]
  decide +kernel
def t156086 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t156086_ok : checkTreeNode 11 72 12 [1,0,3,7,0,2,6,0,4,5] [11] [] t156086 = true := by
  decide +kernel
def t156085 : CertTree := (.advance 0 3 t187144)
theorem t156085_ok : checkTreeNode 11 72 12 [1,8,3,0,0,2,5,0,4,6] [] [] t156085 = true := by
  dsimp only [t156085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187144_ok]
  decide +kernel
def t156084 : CertTree := (.advance 0 3 t187143)
theorem t156084_ok : checkTreeNode 11 72 12 [1,8,3,0,5,2,0,0,4,6] [] [] t156084 = true := by
  dsimp only [t156084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187143_ok]
  decide +kernel
def t156083 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t156083_ok : checkTreeNode 11 72 12 [1,0,3,5,0,2,7,11,4,6] [] [] t156083 = true := by
  decide +kernel
def t156082 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t156082_ok : checkTreeNode 11 72 12 [1,0,3,5,11,2,7,0,4,6] [] [] t156082 = true := by
  decide +kernel
def t156081 : CertTree := (.advance 0 2 t187142)
theorem t156081_ok : checkTreeNode 11 72 12 [1,11,3,5,0,2,7,0,4,6] [] [] t156081 = true := by
  dsimp only [t156081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187142_ok]
  decide +kernel
def t156080 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t156080_ok : checkTreeNode 11 72 12 [1,0,3,5,0,2,7,0,4,6] [11] [] t156080 = true := by
  decide +kernel
def t118857 : CertTree := (.branch false t156086 [(1,t156087),(4,t156088),(7,t156089)])
theorem t118857_ok : checkTreeNode 11 72 11 [1,0,3,7,0,2,6,0,4,5] [] [] t118857 = true := by
  dsimp only [t118857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156086_ok,t156087_ok,t156088_ok,t156089_ok]
  decide +kernel
def t118856 : CertTree := (.dual 10001 [(1667,p 0xd14830e1882),(833,p 0x14840e1882)] [])
theorem t118856_ok : checkTreeNode 11 72 11 [1,0,3,0,6,2,10,7,4,5] [] [] t118856 = true := by
  decide +kernel
def t118855 : CertTree := (.conflictDup 3 5 7 10)
theorem t118855_ok : checkTreeNode 11 72 11 [1,0,3,10,6,2,0,7,4,5] [] [] t118855 = true := by
  decide +kernel
def t118854 : CertTree := (.conflictDup 0 2 7 9)
theorem t118854_ok : checkTreeNode 11 72 11 [1,10,3,0,6,2,0,7,4,5] [] [] t118854 = true := by
  decide +kernel
def t118853 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t118853_ok : checkTreeNode 11 72 11 [1,0,3,0,6,2,0,7,4,5] [10] [] t118853 = true := by
  decide +kernel
def t118852 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t118852_ok : checkTreeNode 11 72 11 [1,0,3,0,6,2,10,5,4,7] [] [] t118852 = true := by
  decide +kernel
def t118851 : CertTree := (.conflictDup 3 5 7 10)
theorem t118851_ok : checkTreeNode 11 72 11 [1,0,3,10,6,2,0,5,4,7] [] [] t118851 = true := by
  decide +kernel
def t118850 : CertTree := (.conflictDup 0 2 8 10)
theorem t118850_ok : checkTreeNode 11 72 11 [1,10,3,0,6,2,0,5,4,7] [] [] t118850 = true := by
  decide +kernel
def t118849 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t118849_ok : checkTreeNode 11 72 11 [1,0,3,0,6,2,0,5,4,7] [10] [] t118849 = true := by
  decide +kernel
def t118848 : CertTree := (.advance 1 3 t156085)
theorem t118848_ok : checkTreeNode 11 72 11 [1,8,3,0,0,2,5,0,4,6] [] [] t118848 = true := by
  dsimp only [t118848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156085_ok]
  decide +kernel
def t118847 : CertTree := (.advance 1 3 t156084)
theorem t118847_ok : checkTreeNode 11 72 11 [1,8,3,0,5,2,0,0,4,6] [] [] t118847 = true := by
  dsimp only [t118847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156084_ok]
  decide +kernel
def t118846 : CertTree := (.branch false t156080 [(1,t156081),(4,t156082),(7,t156083)])
theorem t118846_ok : checkTreeNode 11 72 11 [1,0,3,5,0,2,7,0,4,6] [] [] t118846 = true := by
  dsimp only [t118846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156080_ok,t156081_ok,t156082_ok,t156083_ok]
  decide +kernel
def t80302 : CertTree := (.advance 2 4 t118857)
theorem t80302_ok : checkTreeNode 11 72 10 [1,0,3,7,0,2,6,0,4,5] [] [] t80302 = true := by
  dsimp only [t80302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118857_ok]
  decide +kernel
def t80301 : CertTree := (.branch false t118853 [(1,t118854),(3,t118855),(6,t118856)])
theorem t80301_ok : checkTreeNode 11 72 10 [1,0,3,0,6,2,0,7,4,5] [] [] t80301 = true := by
  dsimp only [t80301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118853_ok,t118854_ok,t118855_ok,t118856_ok]
  decide +kernel
def t80300 : CertTree := (.branch false t118849 [(1,t118850),(3,t118851),(6,t118852)])
theorem t80300_ok : checkTreeNode 11 72 10 [1,0,3,0,6,2,0,5,4,7] [] [] t80300 = true := by
  dsimp only [t80300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118849_ok,t118850_ok,t118851_ok,t118852_ok]
  decide +kernel
def t80299 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80299_ok : checkTreeNode 11 72 10 [1,0,3,8,0,2,5,9,4,6] [] [] t80299 = true := by
  decide +kernel
def t80298 : CertTree := (.conflictDup 2 4 4 6)
theorem t80298_ok : checkTreeNode 11 72 10 [1,0,3,8,9,2,5,0,4,6] [] [] t80298 = true := by
  decide +kernel
def t80297 : CertTree := (.conflictDup 0 2 8 10)
theorem t80297_ok : checkTreeNode 11 72 10 [1,9,3,8,0,2,5,0,4,6] [] [] t80297 = true := by
  decide +kernel
def t80296 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t80296_ok : checkTreeNode 11 72 10 [1,0,3,8,0,2,5,0,4,6] [9] [] t80296 = true := by
  decide +kernel
def t80295 : CertTree := (.advance 8 10 t118848)
theorem t80295_ok : checkTreeNode 11 72 10 [1,8,3,0,0,2,5,0,4,6] [] [] t80295 = true := by
  dsimp only [t80295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118848_ok]
  decide +kernel
def t80294 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t80294_ok : checkTreeNode 11 72 10 [1,0,3,0,5,2,9,8,4,6] [] [] t80294 = true := by
  decide +kernel
def t80293 : CertTree := (.conflictDup 2 4 7 9)
theorem t80293_ok : checkTreeNode 11 72 10 [1,0,3,9,5,2,0,8,4,6] [] [] t80293 = true := by
  decide +kernel
def t80292 : CertTree := (.conflictDup 0 2 8 10)
theorem t80292_ok : checkTreeNode 11 72 10 [1,9,3,0,5,2,0,8,4,6] [] [] t80292 = true := by
  decide +kernel
def t80291 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80291_ok : checkTreeNode 11 72 10 [1,0,3,0,5,2,0,8,4,6] [9] [] t80291 = true := by
  decide +kernel
def t80290 : CertTree := (.advance 8 10 t118847)
theorem t80290_ok : checkTreeNode 11 72 10 [1,8,3,0,5,2,0,0,4,6] [] [] t80290 = true := by
  dsimp only [t80290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118847_ok]
  decide +kernel
def t80289 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t80289_ok : checkTreeNode 11 72 10 [1,0,3,0,5,2,9,6,4,8] [] [] t80289 = true := by
  decide +kernel
def t80288 : CertTree := (.conflictDup 2 4 8 10)
theorem t80288_ok : checkTreeNode 11 72 10 [1,0,3,9,5,2,0,6,4,8] [] [] t80288 = true := by
  decide +kernel
def t80287 : CertTree := (.conflictDup 1 3 8 10)
theorem t80287_ok : checkTreeNode 11 72 10 [1,9,3,0,5,2,0,6,4,8] [] [] t80287 = true := by
  decide +kernel
def t80286 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80286_ok : checkTreeNode 11 72 10 [1,0,3,0,5,2,0,6,4,8] [9] [] t80286 = true := by
  decide +kernel
def t80285 : CertTree := (.advance 8 10 t118846)
theorem t80285_ok : checkTreeNode 11 72 10 [1,0,3,5,0,2,7,0,4,6] [] [] t80285 = true := by
  dsimp only [t80285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118846_ok]
  decide +kernel
def t46643 : CertTree := (.advance 8 10 t80302)
theorem t46643_ok : checkTreeNode 11 72 9 [1,0,3,7,0,2,6,0,4,5] [] [] t46643 = true := by
  dsimp only [t46643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80302_ok]
  decide +kernel
def t46642 : CertTree := (.advance 8 10 t80301)
theorem t46642_ok : checkTreeNode 11 72 9 [1,0,3,0,6,2,0,7,4,5] [] [] t46642 = true := by
  dsimp only [t46642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80301_ok]
  decide +kernel
def t46641 : CertTree := (.advance 7 9 t80300)
theorem t46641_ok : checkTreeNode 11 72 9 [1,0,3,0,6,2,0,5,4,7] [] [] t46641 = true := by
  dsimp only [t46641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80300_ok]
  decide +kernel
def t46640 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t46640_ok : checkTreeNode 11 72 9 [1,0,3,0,0,2,5,8,4,6] [] [] t46640 = true := by
  decide +kernel
def t46639 : CertTree := (.conflictDup 4 6 8 10)
theorem t46639_ok : checkTreeNode 11 72 9 [1,0,3,0,8,2,5,0,4,6] [] [] t46639 = true := by
  decide +kernel
def t46638 : CertTree := (.branch false t80296 [(1,t80297),(4,t80298),(7,t80299)])
theorem t46638_ok : checkTreeNode 11 72 9 [1,0,3,8,0,2,5,0,4,6] [] [] t46638 = true := by
  dsimp only [t46638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80296_ok,t80297_ok,t80298_ok,t80299_ok]
  decide +kernel
def t46637 : CertTree := (.advance 0 2 t80295)
theorem t46637_ok : checkTreeNode 11 72 9 [1,8,3,0,0,2,5,0,4,6] [] [] t46637 = true := by
  dsimp only [t46637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80295_ok]
  decide +kernel
def t46636 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t46636_ok : checkTreeNode 11 72 9 [1,0,3,0,0,2,5,0,4,6] [8] [] t46636 = true := by
  decide +kernel
def t46635 : CertTree := (.branch false t80291 [(1,t80292),(3,t80293),(6,t80294)])
theorem t46635_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,0,8,4,6] [] [] t46635 = true := by
  dsimp only [t46635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80291_ok,t80292_ok,t80293_ok,t80294_ok]
  decide +kernel
def t46634 : CertTree := (.conflictDup 5 7 8 10)
theorem t46634_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,8,0,4,6] [] [] t46634 = true := by
  decide +kernel
def t46633 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t46633_ok : checkTreeNode 11 72 9 [1,0,3,8,5,2,0,0,4,6] [] [] t46633 = true := by
  decide +kernel
def t46632 : CertTree := (.advance 0 2 t80290)
theorem t46632_ok : checkTreeNode 11 72 9 [1,8,3,0,5,2,0,0,4,6] [] [] t46632 = true := by
  dsimp only [t46632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80290_ok]
  decide +kernel
def t46631 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t46631_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,0,0,4,6] [8] [] t46631 = true := by
  decide +kernel
def t46630 : CertTree := (.branch false t80286 [(1,t80287),(3,t80288),(6,t80289)])
theorem t46630_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,0,6,4,8] [] [] t46630 = true := by
  dsimp only [t46630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80286_ok,t80287_ok,t80288_ok,t80289_ok]
  decide +kernel
def t46629 : CertTree := (.conflictDup 5 7 7 9)
theorem t46629_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,8,6,4,0] [] [] t46629 = true := by
  decide +kernel
def t46628 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t46628_ok : checkTreeNode 11 72 9 [1,0,3,8,5,2,0,6,4,0] [] [] t46628 = true := by
  decide +kernel
def t46627 : CertTree := (.dual 9998 [(769,p 0xa94a48a520a92730939478c41862083102),(1539,p 0xa52839ce)] [])
theorem t46627_ok : checkTreeNode 11 72 9 [1,8,3,0,5,2,0,6,4,0] [] [] t46627 = true := by
  decide +kernel
def t46626 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t46626_ok : checkTreeNode 11 72 9 [1,0,3,0,5,2,0,6,4,0] [8] [] t46626 = true := by
  decide +kernel
def t46625 : CertTree := (.advance 5 7 t80285)
theorem t46625_ok : checkTreeNode 11 72 9 [1,0,3,5,0,2,7,0,4,6] [] [] t46625 = true := by
  dsimp only [t46625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80285_ok]
  decide +kernel
def t23233 : CertTree := (.conflictDup 5 7 8 10)
theorem t23233_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,7,6,4,5] [] [] t23233 = true := by
  decide +kernel
def t23232 : CertTree := (.conflictDup 4 6 8 10)
theorem t23232_ok : checkTreeNode 11 72 8 [1,0,3,0,7,2,0,6,4,5] [] [] t23232 = true := by
  decide +kernel
def t23231 : CertTree := (.conflictDup 2 4 7 9)
theorem t23231_ok : checkTreeNode 11 72 8 [1,0,3,7,0,2,0,6,4,5] [] [] t23231 = true := by
  decide +kernel
def t23230 : CertTree := (.conflictDup 1 3 7 9)
theorem t23230_ok : checkTreeNode 11 72 8 [1,7,3,0,0,2,0,6,4,5] [] [] t23230 = true := by
  decide +kernel
def t23229 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23229_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,0,6,4,5] [7] [] t23229 = true := by
  decide +kernel
def t23228 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t23228_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,6,7,4,5] [] [] t23228 = true := by
  decide +kernel
def t23227 : CertTree := (.conflictDup 4 6 8 10)
theorem t23227_ok : checkTreeNode 11 72 8 [1,0,3,0,7,2,6,0,4,5] [] [] t23227 = true := by
  decide +kernel
def t23226 : CertTree := (.advance 5 7 t46643)
theorem t23226_ok : checkTreeNode 11 72 8 [1,0,3,7,0,2,6,0,4,5] [] [] t23226 = true := by
  dsimp only [t23226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46643_ok]
  decide +kernel
def t23225 : CertTree := (.conflictDup 0 2 5 7)
theorem t23225_ok : checkTreeNode 11 72 8 [1,7,3,0,0,2,6,0,4,5] [] [] t23225 = true := by
  decide +kernel
def t23224 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t23224_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,6,0,4,5] [7] [] t23224 = true := by
  decide +kernel
def t23223 : CertTree := (.advance 4 6 t46642)
theorem t23223_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,0,7,4,5] [] [] t23223 = true := by
  dsimp only [t23223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46642_ok]
  decide +kernel
def t23222 : CertTree := (.conflictDup 5 7 8 10)
theorem t23222_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,7,0,4,5] [] [] t23222 = true := by
  decide +kernel
def t23221 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t23221_ok : checkTreeNode 11 72 8 [1,0,3,7,6,2,0,0,4,5] [] [] t23221 = true := by
  decide +kernel
def t23220 : CertTree := (.conflictDup 0 2 4 6)
theorem t23220_ok : checkTreeNode 11 72 8 [1,7,3,0,6,2,0,0,4,5] [] [] t23220 = true := by
  decide +kernel
def t23219 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t23219_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,0,0,4,5] [7] [] t23219 = true := by
  decide +kernel
def t23218 : CertTree := (.conflictDup 5 7 7 9)
theorem t23218_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,7,5,4,6] [] [] t23218 = true := by
  decide +kernel
def t23217 : CertTree := (.conflictDup 4 6 7 9)
theorem t23217_ok : checkTreeNode 11 72 8 [1,0,3,0,7,2,0,5,4,6] [] [] t23217 = true := by
  decide +kernel
def t23216 : CertTree := (.conflictDup 2 4 8 10)
theorem t23216_ok : checkTreeNode 11 72 8 [1,0,3,7,0,2,0,5,4,6] [] [] t23216 = true := by
  decide +kernel
def t23215 : CertTree := (.conflictDup 1 3 8 10)
theorem t23215_ok : checkTreeNode 11 72 8 [1,7,3,0,0,2,0,5,4,6] [] [] t23215 = true := by
  decide +kernel
def t23214 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23214_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,0,5,4,6] [7] [] t23214 = true := by
  decide +kernel
def t23213 : CertTree := (.advance 4 6 t46641)
theorem t23213_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,0,5,4,7] [] [] t23213 = true := by
  dsimp only [t23213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46641_ok]
  decide +kernel
def t23212 : CertTree := (.conflictDup 5 7 7 9)
theorem t23212_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,7,5,4,0] [] [] t23212 = true := by
  decide +kernel
def t23211 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t23211_ok : checkTreeNode 11 72 8 [1,0,3,7,6,2,0,5,4,0] [] [] t23211 = true := by
  decide +kernel
def t23210 : CertTree := (.conflictDup 0 2 4 6)
theorem t23210_ok : checkTreeNode 11 72 8 [1,7,3,0,6,2,0,5,4,0] [] [] t23210 = true := by
  decide +kernel
def t23209 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t23209_ok : checkTreeNode 11 72 8 [1,0,3,0,6,2,0,5,4,0] [7] [] t23209 = true := by
  decide +kernel
def t23208 : CertTree := (.branch false t46636 [(1,t46637),(3,t46638),(4,t46639),(7,t46640)])
theorem t23208_ok : checkTreeNode 11 72 8 [1,0,3,0,0,2,5,0,4,6] [] [] t23208 = true := by
  dsimp only [t23208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46636_ok,t46637_ok,t46638_ok,t46639_ok,t46640_ok]
  decide +kernel
def t23207 : CertTree := (.branch false t46631 [(1,t46632),(3,t46633),(6,t46634),(7,t46635)])
theorem t23207_ok : checkTreeNode 11 72 8 [1,0,3,0,5,2,0,0,4,6] [] [] t23207 = true := by
  dsimp only [t23207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46631_ok,t46632_ok,t46633_ok,t46634_ok,t46635_ok]
  decide +kernel
def t23206 : CertTree := (.branch false t46626 [(1,t46627),(3,t46628),(6,t46629),(9,t46630)])
theorem t23206_ok : checkTreeNode 11 72 8 [1,0,3,0,5,2,0,6,4,0] [] [] t23206 = true := by
  dsimp only [t23206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46626_ok,t46627_ok,t46628_ok,t46629_ok,t46630_ok]
  decide +kernel
def t23205 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t23205_ok : checkTreeNode 11 72 8 [1,0,3,5,0,2,0,7,4,6] [] [] t23205 = true := by
  decide +kernel
def t23204 : CertTree := (.advance 2 4 t46625)
theorem t23204_ok : checkTreeNode 11 72 8 [1,0,3,5,0,2,7,0,4,6] [] [] t23204 = true := by
  dsimp only [t23204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46625_ok]
  decide +kernel
def t23203 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t23203_ok : checkTreeNode 11 72 8 [1,0,3,5,7,2,0,0,4,6] [] [] t23203 = true := by
  decide +kernel
def t23202 : CertTree := (.conflictDup 1 3 8 10)
theorem t23202_ok : checkTreeNode 11 72 8 [1,7,3,5,0,2,0,0,4,6] [] [] t23202 = true := by
  decide +kernel
def t23201 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23201_ok : checkTreeNode 11 72 8 [1,0,3,5,0,2,0,0,4,6] [7] [] t23201 = true := by
  decide +kernel
def t8999 : CertTree := (.branch false t23229 [(1,t23230),(3,t23231),(4,t23232),(6,t23233)])
theorem t8999_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,0,6,4,5] [] [] t8999 = true := by
  dsimp only [t8999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23229_ok,t23230_ok,t23231_ok,t23232_ok,t23233_ok]
  decide +kernel
def t8998 : CertTree := (.branch false t23224 [(1,t23225),(3,t23226),(4,t23227),(7,t23228)])
theorem t8998_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,6,0,4,5] [] [] t8998 = true := by
  dsimp only [t8998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23224_ok,t23225_ok,t23226_ok,t23227_ok,t23228_ok]
  decide +kernel
def t8997 : CertTree := (.branch false t23219 [(1,t23220),(3,t23221),(6,t23222),(7,t23223)])
theorem t8997_ok : checkTreeNode 11 72 7 [1,0,3,0,6,2,0,0,4,5] [] [] t8997 = true := by
  dsimp only [t8997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23219_ok,t23220_ok,t23221_ok,t23222_ok,t23223_ok]
  decide +kernel
def t8996 : CertTree := (.conflictDup 2 4 8 10)
theorem t8996_ok : checkTreeNode 11 72 7 [1,0,3,6,0,2,0,0,4,5] [] [] t8996 = true := by
  decide +kernel
def t8995 : CertTree := (.conflictDup 1 3 8 10)
theorem t8995_ok : checkTreeNode 11 72 7 [1,6,3,0,0,2,0,0,4,5] [] [] t8995 = true := by
  decide +kernel
def t8994 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f1883162882),(2,p 0xaaa41cc3cd1483122082),(2,p 0x2a78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t8994_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,0,0,4,5] [6] [] t8994 = true := by
  decide +kernel
def t8993 : CertTree := (.branch false t23214 [(1,t23215),(3,t23216),(4,t23217),(6,t23218)])
theorem t8993_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,0,5,4,6] [] [] t8993 = true := by
  dsimp only [t8993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23214_ok,t23215_ok,t23216_ok,t23217_ok,t23218_ok]
  decide +kernel
def t8992 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t8992_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,6,5,4,0] [] [] t8992 = true := by
  decide +kernel
def t8991 : CertTree := (.branch false t23209 [(1,t23210),(3,t23211),(6,t23212),(9,t23213)])
theorem t8991_ok : checkTreeNode 11 72 7 [1,0,3,0,6,2,0,5,4,0] [] [] t8991 = true := by
  dsimp only [t8991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23209_ok,t23210_ok,t23211_ok,t23212_ok,t23213_ok]
  decide +kernel
def t8990 : CertTree := (.conflictDup 2 4 7 9)
theorem t8990_ok : checkTreeNode 11 72 7 [1,0,3,6,0,2,0,5,4,0] [] [] t8990 = true := by
  decide +kernel
def t8989 : CertTree := (.conflictDup 1 3 7 9)
theorem t8989_ok : checkTreeNode 11 72 7 [1,6,3,0,0,2,0,5,4,0] [] [] t8989 = true := by
  decide +kernel
def t8988 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t8988_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,0,5,4,0] [6] [] t8988 = true := by
  decide +kernel
def t8987 : CertTree := (.advance 5 7 t23208)
theorem t8987_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,5,0,4,6] [] [] t8987 = true := by
  dsimp only [t8987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23208_ok]
  decide +kernel
def t8986 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t8986_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,5,6,4,0] [] [] t8986 = true := by
  decide +kernel
def t8985 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t8985_ok : checkTreeNode 11 72 7 [1,0,3,0,6,2,5,0,4,0] [] [] t8985 = true := by
  decide +kernel
def t8984 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394818a3122082),(666,p 0x1529492a4a0e25061e314818a3122082),(500,p 0x1529490e1882)] [])
theorem t8984_ok : checkTreeNode 11 72 7 [1,0,3,6,0,2,5,0,4,0] [] [] t8984 = true := by
  decide +kernel
def t8983 : CertTree := (.conflictDup 0 2 5 7)
theorem t8983_ok : checkTreeNode 11 72 7 [1,6,3,0,0,2,5,0,4,0] [] [] t8983 = true := by
  decide +kernel
def t8982 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t8982_ok : checkTreeNode 11 72 7 [1,0,3,0,0,2,5,0,4,0] [6] [] t8982 = true := by
  decide +kernel
def t8981 : CertTree := (.advance 4 6 t23207)
theorem t8981_ok : checkTreeNode 11 72 7 [1,0,3,0,5,2,0,0,4,6] [] [] t8981 = true := by
  dsimp only [t8981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23207_ok]
  decide +kernel
def t8980 : CertTree := (.advance 4 6 t23206)
theorem t8980_ok : checkTreeNode 11 72 7 [1,0,3,0,5,2,0,6,4,0] [] [] t8980 = true := by
  dsimp only [t8980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23206_ok]
  decide +kernel
def t8979 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t8979_ok : checkTreeNode 11 72 7 [1,0,3,0,5,2,6,0,4,0] [] [] t8979 = true := by
  decide +kernel
def t8978 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t8978_ok : checkTreeNode 11 72 7 [1,0,3,6,5,2,0,0,4,0] [] [] t8978 = true := by
  decide +kernel
def t8977 : CertTree := (.conflictDup 0 2 4 6)
theorem t8977_ok : checkTreeNode 11 72 7 [1,6,3,0,5,2,0,0,4,0] [] [] t8977 = true := by
  decide +kernel
def t8976 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t8976_ok : checkTreeNode 11 72 7 [1,0,3,0,5,2,0,0,4,0] [6] [] t8976 = true := by
  decide +kernel
def t8975 : CertTree := (.branch false t23201 [(1,t23202),(4,t23203),(6,t23204),(7,t23205)])
theorem t8975_ok : checkTreeNode 11 72 7 [1,0,3,5,0,2,0,0,4,6] [] [] t8975 = true := by
  dsimp only [t8975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23201_ok,t23202_ok,t23203_ok,t23204_ok,t23205_ok]
  decide +kernel
def t8974 : CertTree := (.dual 10002 [(833,p 0x15294914a41524e61a314818a3122082),(834,p 0x15294914a41320e61a314814a3122082)] [])
theorem t8974_ok : checkTreeNode 11 72 7 [1,0,3,5,0,2,0,6,4,0] [] [] t8974 = true := by
  decide +kernel
def t8973 : CertTree := (.conflictDup 2 4 5 7)
theorem t8973_ok : checkTreeNode 11 72 7 [1,0,3,5,0,2,6,0,4,0] [] [] t8973 = true := by
  decide +kernel
def t8972 : CertTree := (.conflictDup 2 4 4 6)
theorem t8972_ok : checkTreeNode 11 72 7 [1,0,3,5,6,2,0,0,4,0] [] [] t8972 = true := by
  decide +kernel
def t8971 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t8971_ok : checkTreeNode 11 72 7 [1,6,3,5,0,2,0,0,4,0] [] [] t8971 = true := by
  decide +kernel
def t8970 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a3162882),(2,p 0x2a529255520e61e314814a3122082),(2,p 0x1529492a78e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t8970_ok : checkTreeNode 11 72 7 [1,0,3,5,0,2,0,0,4,0] [6] [] t8970 = true := by
  decide +kernel
def t2726 : CertTree := (.branch false t8994 [(1,t8995),(3,t8996),(4,t8997),(6,t8998),(7,t8999)])
theorem t2726_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,0,0,4,5] [] [] t2726 = true := by
  dsimp only [t2726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8994_ok,t8995_ok,t8996_ok,t8997_ok,t8998_ok,t8999_ok]
  decide +kernel
def t2725 : CertTree := (.branch false t8988 [(1,t8989),(3,t8990),(4,t8991),(6,t8992),(9,t8993)])
theorem t2725_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,0,5,4,0] [] [] t2725 = true := by
  dsimp only [t2725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8988_ok,t8989_ok,t8990_ok,t8991_ok,t8992_ok,t8993_ok]
  decide +kernel
def t2724 : CertTree := (.branch false t8982 [(1,t8983),(3,t8984),(4,t8985),(7,t8986),(9,t8987)])
theorem t2724_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,5,0,4,0] [] [] t2724 = true := by
  dsimp only [t2724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8982_ok,t8983_ok,t8984_ok,t8985_ok,t8986_ok,t8987_ok]
  decide +kernel
def t2723 : CertTree := (.branch false t8976 [(1,t8977),(3,t8978),(6,t8979),(7,t8980),(9,t8981)])
theorem t2723_ok : checkTreeNode 11 72 6 [1,0,3,0,5,2,0,0,4,0] [] [] t2723 = true := by
  dsimp only [t2723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8976_ok,t8977_ok,t8978_ok,t8979_ok,t8980_ok,t8981_ok]
  decide +kernel
def t2722 : CertTree := (.branch false t8970 [(1,t8971),(4,t8972),(6,t8973),(7,t8974),(9,t8975)])
theorem t2722_ok : checkTreeNode 11 72 6 [1,0,3,5,0,2,0,0,4,0] [] [] t2722 = true := by
  dsimp only [t2722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8970_ok,t8971_ok,t8972_ok,t8973_ok,t8974_ok,t8975_ok]
  decide +kernel
def t2721 : CertTree := (.dual 10000 [(208,p 0x2a529255324e62268c41862083102),(209,p 0x2a52924d11ce61a48841842082102),(1041,p 0xa94a4934473986922106),(2292,p 0xa94a4913c73986922106),(417,p 0x14a508420294a),(1875,p 0xa5284210)] [])
theorem t2721_ok : checkTreeNode 11 72 6 [1,5,3,0,0,2,0,0,4,0] [] [] t2721 = true := by
  decide +kernel
def t2720 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44f1883162882),(2,p 0x54a524aaa41cc3cd1483122082),(2,p 0x1529492a78e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t2720_ok : checkTreeNode 11 72 6 [1,0,3,0,0,2,0,0,4,0] [5] [] t2720 = true := by
  decide +kernel
def t571 : CertTree := (.dual 30 [(1,p 0xaaaaaa51cc4472906962882),(2,p 0xaaaaaa41cc3c62905922082),(2,p 0xaaaa9e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t571_ok : checkTreeNode 11 72 5 [1,0,0,3,0,2,0,0,0,0] [4] [] t571 = true := by
  decide +kernel
def t569 : CertTree := (.branch false t2720 [(1,t2721),(3,t2722),(4,t2723),(6,t2724),(7,t2725),(9,t2726)])
theorem t569_ok : checkTreeNode 11 72 5 [1,0,3,0,0,2,0,0,4,0] [] [] t569 = true := by
  dsimp only [t569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2720_ok,t2721_ok,t2722_ok,t2723_ok,t2724_ok,t2725_ok,t2726_ok]
  decide +kernel
end Pure11L72
