import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t197909 : CertTree := (.conflictDup 3 5 7 9)
theorem t197909_ok : checkTreeNode 12 85 14 [1,0,8,7,12,4,10,13,6,3,2] [] [] t197909 = true := by
  decide +kernel
def t197908 : CertTree := (.conflictDup 0 2 5 7)
theorem t197908_ok : checkTreeNode 12 85 14 [1,13,8,7,12,4,10,0,6,3,2] [] [] t197908 = true := by
  decide +kernel
def t197907 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197907_ok : checkTreeNode 12 85 14 [1,0,8,7,12,4,10,0,6,3,2] [13] [] t197907 = true := by
  decide +kernel
def t197906 : CertTree := (.dual 5001 [(682,p 0x1e314818a3122082),(227,p 0x14a50e1882)] [])
theorem t197906_ok : checkTreeNode 12 85 14 [1,0,7,10,0,4,8,13,6,3,2] [] [] t197906 = true := by
  decide +kernel
def t197905 : CertTree := (.conflictDup 2 4 4 6)
theorem t197905_ok : checkTreeNode 12 85 14 [1,0,7,10,13,4,8,0,6,3,2] [] [] t197905 = true := by
  decide +kernel
def t197904 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t197904_ok : checkTreeNode 12 85 14 [1,13,7,10,0,4,8,0,6,3,2] [] [] t197904 = true := by
  decide +kernel
def t197903 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t197903_ok : checkTreeNode 12 85 14 [1,0,7,10,0,4,8,0,6,3,2] [13] [] t197903 = true := by
  decide +kernel
def t197902 : CertTree := (.conflictDup 3 6 7 11)
theorem t197902_ok : checkTreeNode 12 85 14 [1,0,7,8,12,4,10,13,6,3,2] [] [] t197902 = true := by
  decide +kernel
def t197901 : CertTree := (.conflictDup 0 2 5 7)
theorem t197901_ok : checkTreeNode 12 85 14 [1,13,7,8,12,4,10,0,6,3,2] [] [] t197901 = true := by
  decide +kernel
def t197900 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197900_ok : checkTreeNode 12 85 14 [1,0,7,8,12,4,10,0,6,3,2] [13] [] t197900 = true := by
  decide +kernel
def t197899 : CertTree := (.conflictDup 3 6 7 10)
theorem t197899_ok : checkTreeNode 12 85 14 [1,0,7,8,10,4,12,13,6,3,2] [] [] t197899 = true := by
  decide +kernel
def t197898 : CertTree := (.conflictDup 0 2 4 6)
theorem t197898_ok : checkTreeNode 12 85 14 [1,13,7,8,10,4,12,0,6,3,2] [] [] t197898 = true := by
  decide +kernel
def t197897 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t197897_ok : checkTreeNode 12 85 14 [1,0,7,8,10,4,12,0,6,3,2] [13] [] t197897 = true := by
  decide +kernel
def t178479 : CertTree := (.dual 10002 [(357,p 0x22314814a3122082),(1072,p 0x1e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t178479_ok : checkTreeNode 12 85 13 [1,0,8,7,0,4,10,12,6,3,2] [] [] t178479 = true := by
  decide +kernel
def t178478 : CertTree := (.branch false t197907 [(1,t197908),(7,t197909)])
theorem t178478_ok : checkTreeNode 12 85 13 [1,0,8,7,12,4,10,0,6,3,2] [] [] t178478 = true := by
  dsimp only [t178478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197907_ok,t197908_ok,t197909_ok]
  decide +kernel
def t178477 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t178477_ok : checkTreeNode 12 85 13 [1,12,8,7,0,4,10,0,6,3,2] [] [] t178477 = true := by
  decide +kernel
def t178476 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t178476_ok : checkTreeNode 12 85 13 [1,0,8,7,0,4,10,0,6,3,2] [12] [] t178476 = true := by
  decide +kernel
def t178475 : CertTree := (.branch false t197903 [(1,t197904),(4,t197905),(7,t197906)])
theorem t178475_ok : checkTreeNode 12 85 13 [1,0,7,10,0,4,8,0,6,3,2] [] [] t178475 = true := by
  dsimp only [t178475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197903_ok,t197904_ok,t197905_ok,t197906_ok]
  decide +kernel
def t178474 : CertTree := (.dual 10002 [(357,p 0x22314814a3122082),(1072,p 0x1e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t178474_ok : checkTreeNode 12 85 13 [1,0,7,8,0,4,10,12,6,3,2] [] [] t178474 = true := by
  decide +kernel
def t178473 : CertTree := (.branch false t197900 [(1,t197901),(7,t197902)])
theorem t178473_ok : checkTreeNode 12 85 13 [1,0,7,8,12,4,10,0,6,3,2] [] [] t178473 = true := by
  dsimp only [t178473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197900_ok,t197901_ok,t197902_ok]
  decide +kernel
def t178472 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t178472_ok : checkTreeNode 12 85 13 [1,12,7,8,0,4,10,0,6,3,2] [] [] t178472 = true := by
  decide +kernel
def t178471 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t178471_ok : checkTreeNode 12 85 13 [1,0,7,8,0,4,10,0,6,3,2] [12] [] t178471 = true := by
  decide +kernel
def t178470 : CertTree := (.conflictDup 3 5 7 9)
theorem t178470_ok : checkTreeNode 12 85 13 [1,0,7,8,10,4,0,12,6,3,2] [] [] t178470 = true := by
  decide +kernel
def t178469 : CertTree := (.branch false t197897 [(1,t197898),(7,t197899)])
theorem t178469_ok : checkTreeNode 12 85 13 [1,0,7,8,10,4,12,0,6,3,2] [] [] t178469 = true := by
  dsimp only [t178469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197897_ok,t197898_ok,t197899_ok]
  decide +kernel
def t178468 : CertTree := (.dual 1 [(1,p 0x2239ce)] [])
theorem t178468_ok : checkTreeNode 12 85 13 [1,12,7,8,10,4,0,0,6,3,2] [] [] t178468 = true := by
  decide +kernel
def t178467 : CertTree := (.dual 48 [(2,p 0x175c939841ca1ce4162882),(1,p 0xba641cc1ce5122082),(2,p 0xba241cc1ce5122082),(3,p 0x4511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t178467_ok : checkTreeNode 12 85 13 [1,0,7,8,10,4,0,0,6,3,2] [12] [] t178467 = true := by
  decide +kernel
def t145768 : CertTree := (.branch false t178476 [(1,t178477),(4,t178478),(7,t178479)])
theorem t145768_ok : checkTreeNode 12 85 12 [1,0,8,7,0,4,10,0,6,3,2] [] [] t145768 = true := by
  dsimp only [t145768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178476_ok,t178477_ok,t178478_ok,t178479_ok]
  decide +kernel
def t145767 : CertTree := (.advance 5 7 t178475)
theorem t145767_ok : checkTreeNode 12 85 12 [1,0,7,10,0,4,8,0,6,3,2] [] [] t145767 = true := by
  dsimp only [t145767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178475_ok]
  decide +kernel
def t145766 : CertTree := (.branch false t178471 [(1,t178472),(4,t178473),(7,t178474)])
theorem t145766_ok : checkTreeNode 12 85 12 [1,0,7,8,0,4,10,0,6,3,2] [] [] t145766 = true := by
  dsimp only [t145766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178471_ok,t178472_ok,t178473_ok,t178474_ok]
  decide +kernel
def t145765 : CertTree := (.branch false t178467 [(1,t178468),(6,t178469),(7,t178470)])
theorem t145765_ok : checkTreeNode 12 85 12 [1,0,7,8,10,4,0,0,6,3,2] [] [] t145765 = true := by
  dsimp only [t145765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178467_ok,t178468_ok,t178469_ok,t178470_ok]
  decide +kernel
def t106217 : CertTree := (.dual 10002 [(556,p 0x1724e61e314818a3122082),(555,p 0x111ce61a314814a30e1882),(1111,p 0x88e730d14a40e1882)] [])
theorem t106217_ok : checkTreeNode 12 85 11 [1,0,8,7,0,4,0,10,6,3,2] [] [] t106217 = true := by
  decide +kernel
def t106216 : CertTree := (.advance 8 11 t145768)
theorem t106216_ok : checkTreeNode 12 85 11 [1,0,8,7,0,4,10,0,6,3,2] [] [] t106216 = true := by
  dsimp only [t106216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145768_ok]
  decide +kernel
def t106215 : CertTree := (.dual 2 [(1,p 0x4cf1ce60a1082)] [])
theorem t106215_ok : checkTreeNode 12 85 11 [1,0,8,7,10,4,0,0,6,3,2] [] [] t106215 = true := by
  decide +kernel
def t106214 : CertTree := (.conflictDup 0 2 8 11)
theorem t106214_ok : checkTreeNode 12 85 11 [1,10,8,7,0,4,0,0,6,3,2] [] [] t106214 = true := by
  decide +kernel
def t106213 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t106213_ok : checkTreeNode 12 85 11 [1,0,8,7,0,4,0,0,6,3,2] [10] [] t106213 = true := by
  decide +kernel
def t106212 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t106212_ok : checkTreeNode 12 85 11 [1,0,7,0,0,4,8,10,6,3,2] [] [] t106212 = true := by
  decide +kernel
def t106211 : CertTree := (.dual 2 [(1,p 0x421010840a1082),(1,p 0x84202108)] [])
theorem t106211_ok : checkTreeNode 12 85 11 [1,0,7,0,10,4,8,0,6,3,2] [] [] t106211 = true := by
  decide +kernel
def t106210 : CertTree := (.advance 8 11 t145767)
theorem t106210_ok : checkTreeNode 12 85 11 [1,0,7,10,0,4,8,0,6,3,2] [] [] t106210 = true := by
  dsimp only [t106210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145767_ok]
  decide +kernel
def t106209 : CertTree := (.conflictDup 0 2 8 11)
theorem t106209_ok : checkTreeNode 12 85 11 [1,10,7,0,0,4,8,0,6,3,2] [] [] t106209 = true := by
  decide +kernel
def t106208 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t106208_ok : checkTreeNode 12 85 11 [1,0,7,0,0,4,8,0,6,3,2] [10] [] t106208 = true := by
  decide +kernel
def t106207 : CertTree := (.dual 8 [(1,p 0x1320e60e728d18830e1882),(2,p 0x39ce10840a1082)] [])
theorem t106207_ok : checkTreeNode 12 85 11 [1,0,7,0,8,4,0,10,6,3,2] [] [] t106207 = true := by
  decide +kernel
def t106206 : CertTree := (.dual 2 [(1,p 0x421010840a1082),(1,p 0x84202108)] [])
theorem t106206_ok : checkTreeNode 12 85 11 [1,0,7,0,8,4,10,0,6,3,2] [] [] t106206 = true := by
  decide +kernel
def t106205 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(1666,p 0x44f1ce60a1082)] [])
theorem t106205_ok : checkTreeNode 12 85 11 [1,0,7,10,8,4,0,0,6,3,2] [] [] t106205 = true := by
  decide +kernel
def t106204 : CertTree := (.conflictDup 0 2 8 11)
theorem t106204_ok : checkTreeNode 12 85 11 [1,10,7,0,8,4,0,0,6,3,2] [] [] t106204 = true := by
  decide +kernel
def t106203 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t106203_ok : checkTreeNode 12 85 11 [1,0,7,0,8,4,0,0,6,3,2] [10] [] t106203 = true := by
  decide +kernel
def t106202 : CertTree := (.dual 10002 [(556,p 0x1724e61e314818a3122082),(555,p 0x111ce61a314814a30e1882),(1111,p 0x88e730d14a40e1882)] [])
theorem t106202_ok : checkTreeNode 12 85 11 [1,0,7,8,0,4,0,10,6,3,2] [] [] t106202 = true := by
  decide +kernel
def t106201 : CertTree := (.advance 8 11 t145766)
theorem t106201_ok : checkTreeNode 12 85 11 [1,0,7,8,0,4,10,0,6,3,2] [] [] t106201 = true := by
  dsimp only [t106201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145766_ok]
  decide +kernel
def t106200 : CertTree := (.advance 8 11 t145765)
theorem t106200_ok : checkTreeNode 12 85 11 [1,0,7,8,10,4,0,0,6,3,2] [] [] t106200 = true := by
  dsimp only [t106200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145765_ok]
  decide +kernel
def t106199 : CertTree := (.conflictDup 0 2 8 11)
theorem t106199_ok : checkTreeNode 12 85 11 [1,10,7,8,0,4,0,0,6,3,2] [] [] t106199 = true := by
  decide +kernel
def t106198 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t106198_ok : checkTreeNode 12 85 11 [1,0,7,8,0,4,0,0,6,3,2] [10] [] t106198 = true := by
  decide +kernel
def t68323 : CertTree := (.branch false t106213 [(1,t106214),(4,t106215),(6,t106216),(7,t106217)])
theorem t68323_ok : checkTreeNode 12 85 10 [1,0,8,7,0,4,0,0,6,3,2] [] [] t68323 = true := by
  dsimp only [t68323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106213_ok,t106214_ok,t106215_ok,t106216_ok,t106217_ok]
  decide +kernel
def t68322 : CertTree := (.branch false t106208 [(1,t106209),(3,t106210),(4,t106211),(7,t106212)])
theorem t68322_ok : checkTreeNode 12 85 10 [1,0,7,0,0,4,8,0,6,3,2] [] [] t68322 = true := by
  dsimp only [t68322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106208_ok,t106209_ok,t106210_ok,t106211_ok,t106212_ok]
  decide +kernel
def t68321 : CertTree := (.branch false t106203 [(1,t106204),(3,t106205),(6,t106206),(7,t106207)])
theorem t68321_ok : checkTreeNode 12 85 10 [1,0,7,0,8,4,0,0,6,3,2] [] [] t68321 = true := by
  dsimp only [t68321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106203_ok,t106204_ok,t106205_ok,t106206_ok,t106207_ok]
  decide +kernel
def t68320 : CertTree := (.branch false t106198 [(1,t106199),(4,t106200),(6,t106201),(7,t106202)])
theorem t68320_ok : checkTreeNode 12 85 10 [1,0,7,8,0,4,0,0,6,3,2] [] [] t68320 = true := by
  dsimp only [t68320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106198_ok,t106199_ok,t106200_ok,t106201_ok,t106202_ok]
  decide +kernel
def t36687 : CertTree := (.dual 8 [(1,p 0x2641cc34629048e1882),(1,p 0x2239cc34629048e1882)] [])
theorem t36687_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,0,8,6,3,2] [] [] t36687 = true := by
  decide +kernel
def t36686 : CertTree := (.dual 9998 [(714,p 0x5cb41c5a0c3c72906922082),(1429,p 0x10840629448a1082),(1428,p 0x529438a1082)] [])
theorem t36686_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,8,0,6,3,2] [] [] t36686 = true := by
  decide +kernel
def t36685 : CertTree := (.dual 10001 [(1667,p 0x173c739848a1082),(3333,p 0x113c739848a1082)] [])
theorem t36685_ok : checkTreeNode 12 85 9 [1,0,0,7,8,4,0,0,6,3,2] [] [] t36685 = true := by
  decide +kernel
def t36684 : CertTree := (.advance 8 10 t68323)
theorem t36684_ok : checkTreeNode 12 85 9 [1,0,8,7,0,4,0,0,6,3,2] [] [] t36684 = true := by
  dsimp only [t36684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68323_ok]
  decide +kernel
def t36683 : CertTree := (.conflictDup 0 2 8 10)
theorem t36683_ok : checkTreeNode 12 85 9 [1,8,0,7,0,4,0,0,6,3,2] [] [] t36683 = true := by
  decide +kernel
def t36682 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t36682_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,0,0,6,3,2] [8] [] t36682 = true := by
  decide +kernel
def t36681 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t36681_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,0,8,6,3,2] [] [] t36681 = true := by
  decide +kernel
def t36680 : CertTree := (.advance 8 10 t68322)
theorem t36680_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,8,0,6,3,2] [] [] t36680 = true := by
  dsimp only [t36680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68322_ok]
  decide +kernel
def t36679 : CertTree := (.advance 8 10 t68321)
theorem t36679_ok : checkTreeNode 12 85 9 [1,0,7,0,8,4,0,0,6,3,2] [] [] t36679 = true := by
  dsimp only [t36679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68321_ok]
  decide +kernel
def t36678 : CertTree := (.advance 8 10 t68320)
theorem t36678_ok : checkTreeNode 12 85 9 [1,0,7,8,0,4,0,0,6,3,2] [] [] t36678 = true := by
  dsimp only [t36678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68320_ok]
  decide +kernel
def t36677 : CertTree := (.conflictDup 0 2 8 10)
theorem t36677_ok : checkTreeNode 12 85 9 [1,8,7,0,0,4,0,0,6,3,2] [] [] t36677 = true := by
  decide +kernel
def t36676 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t36676_ok : checkTreeNode 12 85 9 [1,0,7,0,0,4,0,0,6,3,2] [8] [] t36676 = true := by
  decide +kernel
def t18536 : CertTree := (.dual 10001 [(1667,p 0x4c839869a48e1882),(833,p 0x3c739869a48e1882)] [])
theorem t18536_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,0,7,6,3,2] [] [] t18536 = true := by
  decide +kernel
def t18535 : CertTree := (.conflictDup 5 7 8 11)
theorem t18535_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,7,0,6,3,2] [] [] t18535 = true := by
  decide +kernel
def t18534 : CertTree := (.conflictDup 4 6 8 11)
theorem t18534_ok : checkTreeNode 12 85 8 [1,0,0,0,7,4,0,0,6,3,2] [] [] t18534 = true := by
  decide +kernel
def t18533 : CertTree := (.branch false t36682 [(1,t36683),(2,t36684),(4,t36685),(6,t36686),(7,t36687)])
theorem t18533_ok : checkTreeNode 12 85 8 [1,0,0,7,0,4,0,0,6,3,2] [] [] t18533 = true := by
  dsimp only [t18533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36682_ok,t36683_ok,t36684_ok,t36685_ok,t36686_ok,t36687_ok]
  decide +kernel
def t18532 : CertTree := (.branch false t36676 [(1,t36677),(3,t36678),(4,t36679),(6,t36680),(7,t36681)])
theorem t18532_ok : checkTreeNode 12 85 8 [1,0,7,0,0,4,0,0,6,3,2] [] [] t18532 = true := by
  dsimp only [t18532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36676_ok,t36677_ok,t36678_ok,t36679_ok,t36680_ok,t36681_ok]
  decide +kernel
def t18531 : CertTree := (.dual 2 [(1,p 0x113c739859218c6),(1,p 0x842059218c6)] [])
theorem t18531_ok : checkTreeNode 12 85 8 [1,7,0,0,0,4,0,0,6,3,2] [] [] t18531 = true := by
  decide +kernel
def t18530 : CertTree := (.dual 48 [(2,p 0x175c939889e6962882),(1,p 0x174c839879a5922082),(2,p 0x1744839879a4922082),(3,p 0x1144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t18530_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,0,0,6,3,2] [7] [] t18530 = true := by
  decide +kernel
def t8636 : CertTree := (.dual 48 [(2,p 0x5d72d072689e6962882),(1,p 0x5d725072279a5922082),(2,p 0x5d721072279a4922082),(3,p 0x5d121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t8636_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,4,0,0,3,2] [6] [] t8636 = true := by
  decide +kernel
def t8635 : CertTree := (.branch false t18530 [(1,t18531),(2,t18532),(3,t18533),(4,t18534),(6,t18535),(7,t18536)])
theorem t8635_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,0,6,3,2] [] [] t8635 = true := by
  dsimp only [t8635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18530_ok,t18531_ok,t18532_ok,t18533_ok,t18534_ok,t18535_ok,t18536_ok]
  decide +kernel
end Pure12L85
