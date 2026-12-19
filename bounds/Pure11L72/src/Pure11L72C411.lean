import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230350 : CertTree := (.conflictDup 3 5 7 9)
theorem t230350_ok : checkTreeNode 11 72 19 [1,5,9,2,18,4,8,13,7,3] [] [] t230350 = true := by
  decide +kernel
def t230349 : CertTree := (.dual 10000 [(1429,p 0x1a3148),(1428,p 0x1a2948)] [])
theorem t230349_ok : checkTreeNode 11 72 19 [1,5,9,2,0,4,8,13,7,3] [18] [] t230349 = true := by
  decide +kernel
def t229878 : CertTree := (.branch false t230349 [(4,t230350)])
theorem t229878_ok : checkTreeNode 11 72 18 [1,5,9,2,0,4,8,13,7,3] [] [] t229878 = true := by
  dsimp only [t229878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230349_ok,t230350_ok]
  decide +kernel
def t228574 : CertTree := (.advance 0 4 t229878)
theorem t228574_ok : checkTreeNode 11 72 17 [1,5,9,2,0,4,8,13,7,3] [] [] t228574 = true := by
  dsimp only [t228574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229878_ok]
  decide +kernel
def t226023 : CertTree := (.advance 1 4 t228574)
theorem t226023_ok : checkTreeNode 11 72 16 [1,5,9,2,0,4,8,13,7,3] [] [] t226023 = true := by
  dsimp only [t226023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228574_ok]
  decide +kernel
def t220716 : CertTree := (.conflictDup 2 5 6 8)
theorem t220716_ok : checkTreeNode 11 72 15 [1,10,5,2,14,4,8,13,6,3] [] [] t220716 = true := by
  decide +kernel
def t220715 : CertTree := (.dual 30 [(1,p 0x111ca40c51852882942),(2,p 0x3c62902946),(2,p 0x1a2948),(1,p 0x294a)] [])
theorem t220715_ok : checkTreeNode 11 72 15 [1,10,5,2,0,4,8,13,6,3] [14] [] t220715 = true := by
  decide +kernel
def t220714 : CertTree := (.conflictDup 4 7 7 9)
theorem t220714_ok : checkTreeNode 11 72 15 [1,5,0,2,9,4,8,14,7,3] [] [] t220714 = true := by
  decide +kernel
def t220713 : CertTree := (.conflictDup 1 4 4 7)
theorem t220713_ok : checkTreeNode 11 72 15 [1,5,14,2,9,4,8,0,7,3] [] [] t220713 = true := by
  decide +kernel
def t220712 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t220712_ok : checkTreeNode 11 72 15 [1,5,0,2,9,4,8,0,7,3] [14] [] t220712 = true := by
  decide +kernel
def t220711 : CertTree := (.advance 0 3 t226023)
theorem t220711_ok : checkTreeNode 11 72 15 [1,5,9,2,0,4,8,13,7,3] [] [] t220711 = true := by
  dsimp only [t220711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226023_ok]
  decide +kernel
def t208604 : CertTree := (.conflictDup 1 4 7 9)
theorem t208604_ok : checkTreeNode 11 72 14 [1,7,10,2,0,4,5,6,13,3] [] [] t208604 = true := by
  decide +kernel
def t208603 : CertTree := (.conflictDup 3 5 5 8)
theorem t208603_ok : checkTreeNode 11 72 14 [1,7,10,2,13,4,5,6,0,3] [] [] t208603 = true := by
  decide +kernel
def t208602 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t208602_ok : checkTreeNode 11 72 14 [1,7,10,2,0,4,5,6,0,3] [13] [] t208602 = true := by
  decide +kernel
def t208601 : CertTree := (.conflictDup 0 4 7 9)
theorem t208601_ok : checkTreeNode 11 72 14 [1,11,6,2,0,4,5,13,7,3] [] [] t208601 = true := by
  decide +kernel
def t208600 : CertTree := (.conflictDup 1 3 4 6)
theorem t208600_ok : checkTreeNode 11 72 14 [1,11,6,2,13,4,5,0,7,3] [] [] t208600 = true := by
  decide +kernel
def t208599 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208599_ok : checkTreeNode 11 72 14 [1,11,6,2,0,4,5,0,7,3] [13] [] t208599 = true := by
  decide +kernel
def t208598 : CertTree := (.conflictDup 3 7 7 9)
theorem t208598_ok : checkTreeNode 11 72 14 [1,6,0,2,10,4,5,13,8,3] [] [] t208598 = true := by
  decide +kernel
def t208597 : CertTree := (.conflictDup 1 3 4 7)
theorem t208597_ok : checkTreeNode 11 72 14 [1,6,13,2,10,4,5,0,8,3] [] [] t208597 = true := by
  decide +kernel
def t208596 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208596_ok : checkTreeNode 11 72 14 [1,6,0,2,10,4,5,0,8,3] [13] [] t208596 = true := by
  decide +kernel
def t208595 : CertTree := (.conflictDup 1 4 6 8)
theorem t208595_ok : checkTreeNode 11 72 14 [1,6,10,2,0,4,5,13,8,3] [] [] t208595 = true := by
  decide +kernel
def t208594 : CertTree := (.conflictDup 0 3 4 6)
theorem t208594_ok : checkTreeNode 11 72 14 [1,6,10,2,13,4,5,0,8,3] [] [] t208594 = true := by
  decide +kernel
def t208593 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t208593_ok : checkTreeNode 11 72 14 [1,6,10,2,0,4,5,0,8,3] [13] [] t208593 = true := by
  decide +kernel
def t208592 : CertTree := (.branch false t220715 [(4,t220716)])
theorem t208592_ok : checkTreeNode 11 72 14 [1,10,5,2,0,4,8,13,6,3] [] [] t208592 = true := by
  dsimp only [t208592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220715_ok,t220716_ok]
  decide +kernel
def t208591 : CertTree := (.conflictDup 1 4 4 6)
theorem t208591_ok : checkTreeNode 11 72 14 [1,10,5,2,13,4,8,0,6,3] [] [] t208591 = true := by
  decide +kernel
def t208590 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208590_ok : checkTreeNode 11 72 14 [1,10,5,2,0,4,8,0,6,3] [13] [] t208590 = true := by
  decide +kernel
def t208589 : CertTree := (.branch false t220712 [(2,t220713),(7,t220714)])
theorem t208589_ok : checkTreeNode 11 72 14 [1,5,0,2,9,4,8,0,7,3] [] [] t208589 = true := by
  dsimp only [t208589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220712_ok,t220713_ok,t220714_ok]
  decide +kernel
def t208588 : CertTree := (.advance 1 3 t220711)
theorem t208588_ok : checkTreeNode 11 72 14 [1,5,9,2,0,4,8,13,7,3] [] [] t208588 = true := by
  dsimp only [t208588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220711_ok]
  decide +kernel
def t208587 : CertTree := (.conflictDup 0 4 4 6)
theorem t208587_ok : checkTreeNode 11 72 14 [1,5,9,2,13,4,8,0,7,3] [] [] t208587 = true := by
  decide +kernel
def t208586 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208586_ok : checkTreeNode 11 72 14 [1,5,9,2,0,4,8,0,7,3] [13] [] t208586 = true := by
  decide +kernel
def t208585 : CertTree := (.conflictDup 6 8 8 10)
theorem t208585_ok : checkTreeNode 11 72 14 [1,5,0,2,8,4,7,9,13,3] [] [] t208585 = true := by
  decide +kernel
def t208584 : CertTree := (.conflictDup 1 4 5 8)
theorem t208584_ok : checkTreeNode 11 72 14 [1,5,13,2,8,4,7,9,0,3] [] [] t208584 = true := by
  decide +kernel
def t208583 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t208583_ok : checkTreeNode 11 72 14 [1,5,0,2,8,4,7,9,0,3] [13] [] t208583 = true := by
  decide +kernel
def t185689 : CertTree := (.branch false t208602 [(4,t208603),(8,t208604)])
theorem t185689_ok : checkTreeNode 11 72 13 [1,7,10,2,0,4,5,6,0,3] [] [] t185689 = true := by
  dsimp only [t185689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208602_ok,t208603_ok,t208604_ok]
  decide +kernel
def t185688 : CertTree := (.conflictDup 4 7 7 10)
theorem t185688_ok : checkTreeNode 11 72 13 [1,0,6,2,12,4,5,11,7,3] [] [] t185688 = true := by
  decide +kernel
def t185687 : CertTree := (.conflictDup 0 4 7 10)
theorem t185687_ok : checkTreeNode 11 72 13 [1,12,6,2,0,4,5,11,7,3] [] [] t185687 = true := by
  decide +kernel
def t185686 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t185686_ok : checkTreeNode 11 72 13 [1,0,6,2,0,4,5,11,7,3] [12] [] t185686 = true := by
  decide +kernel
def t185685 : CertTree := (.branch false t208599 [(4,t208600),(7,t208601)])
theorem t185685_ok : checkTreeNode 11 72 13 [1,11,6,2,0,4,5,0,7,3] [] [] t185685 = true := by
  dsimp only [t185685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208599_ok,t208600_ok,t208601_ok]
  decide +kernel
def t185684 : CertTree := (.conflictDup 4 7 7 10)
theorem t185684_ok : checkTreeNode 11 72 13 [1,6,0,2,12,4,5,10,8,3] [] [] t185684 = true := by
  decide +kernel
def t185683 : CertTree := (.conflictDup 0 4 7 10)
theorem t185683_ok : checkTreeNode 11 72 13 [1,6,12,2,0,4,5,10,8,3] [] [] t185683 = true := by
  decide +kernel
def t185682 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t185682_ok : checkTreeNode 11 72 13 [1,6,0,2,0,4,5,10,8,3] [12] [] t185682 = true := by
  decide +kernel
def t185681 : CertTree := (.branch false t208596 [(2,t208597),(7,t208598)])
theorem t185681_ok : checkTreeNode 11 72 13 [1,6,0,2,10,4,5,0,8,3] [] [] t185681 = true := by
  dsimp only [t185681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208596_ok,t208597_ok,t208598_ok]
  decide +kernel
def t185680 : CertTree := (.branch false t208593 [(4,t208594),(7,t208595)])
theorem t185680_ok : checkTreeNode 11 72 13 [1,6,10,2,0,4,5,0,8,3] [] [] t185680 = true := by
  dsimp only [t185680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208593_ok,t208594_ok,t208595_ok]
  decide +kernel
def t185679 : CertTree := (.branch false t208590 [(4,t208591),(7,t208592)])
theorem t185679_ok : checkTreeNode 11 72 13 [1,10,5,2,0,4,8,0,6,3] [] [] t185679 = true := by
  dsimp only [t185679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208590_ok,t208591_ok,t208592_ok]
  decide +kernel
def t185678 : CertTree := (.conflictDup 2 6 6 9)
theorem t185678_ok : checkTreeNode 11 72 13 [1,0,5,2,12,4,6,9,8,3] [] [] t185678 = true := by
  decide +kernel
def t185677 : CertTree := (.conflictDup 0 4 7 10)
theorem t185677_ok : checkTreeNode 11 72 13 [1,12,5,2,0,4,6,9,8,3] [] [] t185677 = true := by
  decide +kernel
def t185676 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t185676_ok : checkTreeNode 11 72 13 [1,0,5,2,0,4,6,9,8,3] [12] [] t185676 = true := by
  decide +kernel
def t185675 : CertTree := (.advance 4 6 t208589)
theorem t185675_ok : checkTreeNode 11 72 13 [1,5,0,2,9,4,8,0,7,3] [] [] t185675 = true := by
  dsimp only [t185675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208589_ok]
  decide +kernel
def t185674 : CertTree := (.branch false t208586 [(4,t208587),(7,t208588)])
theorem t185674_ok : checkTreeNode 11 72 13 [1,5,9,2,0,4,8,0,7,3] [] [] t185674 = true := by
  dsimp only [t185674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208586_ok,t208587_ok,t208588_ok]
  decide +kernel
def t185673 : CertTree := (.branch false t208583 [(2,t208584),(8,t208585)])
theorem t185673_ok : checkTreeNode 11 72 13 [1,5,0,2,8,4,7,9,0,3] [] [] t185673 = true := by
  dsimp only [t185673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208583_ok,t208584_ok,t208585_ok]
  decide +kernel
def t185672 : CertTree := (.conflictDup 3 7 7 10)
theorem t185672_ok : checkTreeNode 11 72 13 [1,5,0,2,7,4,10,8,12,3] [] [] t185672 = true := by
  decide +kernel
def t185671 : CertTree := (.conflictDup 0 3 6 8)
theorem t185671_ok : checkTreeNode 11 72 13 [1,5,12,2,7,4,10,8,0,3] [] [] t185671 = true := by
  decide +kernel
def t185670 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t185670_ok : checkTreeNode 11 72 13 [1,5,0,2,7,4,10,8,0,3] [12] [] t185670 = true := by
  decide +kernel
def t154075 : CertTree := (.advance 2 4 t185689)
theorem t154075_ok : checkTreeNode 11 72 12 [1,7,10,2,0,4,5,6,0,3] [] [] t154075 = true := by
  dsimp only [t154075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185689_ok]
  decide +kernel
def t154074 : CertTree := (.branch false t185686 [(1,t185687),(4,t185688)])
theorem t154074_ok : checkTreeNode 11 72 12 [1,0,6,2,0,4,5,11,7,3] [] [] t154074 = true := by
  dsimp only [t154074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185686_ok,t185687_ok,t185688_ok]
  decide +kernel
def t154073 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t154073_ok : checkTreeNode 11 72 12 [1,0,6,2,11,4,5,0,7,3] [] [] t154073 = true := by
  decide +kernel
def t154072 : CertTree := (.advance 0 2 t185685)
theorem t154072_ok : checkTreeNode 11 72 12 [1,11,6,2,0,4,5,0,7,3] [] [] t154072 = true := by
  dsimp only [t154072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185685_ok]
  decide +kernel
def t154071 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t154071_ok : checkTreeNode 11 72 12 [1,0,6,2,0,4,5,0,7,3] [11] [] t154071 = true := by
  decide +kernel
def t154070 : CertTree := (.branch false t185682 [(2,t185683),(4,t185684)])
theorem t154070_ok : checkTreeNode 11 72 12 [1,6,0,2,0,4,5,10,8,3] [] [] t154070 = true := by
  dsimp only [t154070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185682_ok,t185683_ok,t185684_ok]
  decide +kernel
def t154069 : CertTree := (.advance 3 5 t185681)
theorem t154069_ok : checkTreeNode 11 72 12 [1,6,0,2,10,4,5,0,8,3] [] [] t154069 = true := by
  dsimp only [t154069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185681_ok]
  decide +kernel
def t154068 : CertTree := (.advance 2 4 t185680)
theorem t154068_ok : checkTreeNode 11 72 12 [1,6,10,2,0,4,5,0,8,3] [] [] t154068 = true := by
  dsimp only [t154068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185680_ok]
  decide +kernel
def t154067 : CertTree := (.conflictDup 1 3 8 10)
theorem t154067_ok : checkTreeNode 11 72 12 [1,6,8,2,0,4,5,0,11,3] [] [] t154067 = true := by
  decide +kernel
def t154066 : CertTree := (.conflictDup 1 4 6 8)
theorem t154066_ok : checkTreeNode 11 72 12 [1,6,8,2,0,4,5,11,0,3] [] [] t154066 = true := by
  decide +kernel
def t154065 : CertTree := (.conflictDup 0 3 4 6)
theorem t154065_ok : checkTreeNode 11 72 12 [1,6,8,2,11,4,5,0,0,3] [] [] t154065 = true := by
  decide +kernel
def t154064 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t154064_ok : checkTreeNode 11 72 12 [1,6,8,2,0,4,5,0,0,3] [11] [] t154064 = true := by
  decide +kernel
def t154063 : CertTree := (.conflictDup 2 5 6 8)
theorem t154063_ok : checkTreeNode 11 72 12 [1,0,5,2,11,4,8,10,6,3] [] [] t154063 = true := by
  decide +kernel
def t154062 : CertTree := (.conflictDup 0 4 7 10)
theorem t154062_ok : checkTreeNode 11 72 12 [1,11,5,2,0,4,8,10,6,3] [] [] t154062 = true := by
  decide +kernel
def t154061 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t154061_ok : checkTreeNode 11 72 12 [1,0,5,2,0,4,8,10,6,3] [11] [] t154061 = true := by
  decide +kernel
def t154060 : CertTree := (.advance 5 7 t185679)
theorem t154060_ok : checkTreeNode 11 72 12 [1,10,5,2,0,4,8,0,6,3] [] [] t154060 = true := by
  dsimp only [t154060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185679_ok]
  decide +kernel
def t154059 : CertTree := (.branch false t185676 [(1,t185677),(4,t185678)])
theorem t154059_ok : checkTreeNode 11 72 12 [1,0,5,2,0,4,6,9,8,3] [] [] t154059 = true := by
  dsimp only [t154059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185676_ok,t185677_ok,t185678_ok]
  decide +kernel
def t154058 : CertTree := (.conflictDup 3 6 7 9)
theorem t154058_ok : checkTreeNode 11 72 12 [1,0,5,2,11,4,6,8,9,3] [] [] t154058 = true := by
  decide +kernel
def t154057 : CertTree := (.conflictDup 0 2 8 10)
theorem t154057_ok : checkTreeNode 11 72 12 [1,11,5,2,0,4,6,8,9,3] [] [] t154057 = true := by
  decide +kernel
def t154056 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t154056_ok : checkTreeNode 11 72 12 [1,0,5,2,0,4,6,8,9,3] [11] [] t154056 = true := by
  decide +kernel
def t154055 : CertTree := (.conflictDup 4 6 7 9)
theorem t154055_ok : checkTreeNode 11 72 12 [1,5,0,2,11,4,9,8,7,3] [] [] t154055 = true := by
  decide +kernel
def t154054 : CertTree := (.conflictDup 1 4 7 10)
theorem t154054_ok : checkTreeNode 11 72 12 [1,5,11,2,0,4,9,8,7,3] [] [] t154054 = true := by
  decide +kernel
def t154053 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t154053_ok : checkTreeNode 11 72 12 [1,5,0,2,0,4,9,8,7,3] [11] [] t154053 = true := by
  decide +kernel
def t154052 : CertTree := (.conflictDup 3 6 6 8)
theorem t154052_ok : checkTreeNode 11 72 12 [1,5,0,2,11,4,8,9,7,3] [] [] t154052 = true := by
  decide +kernel
def t154051 : CertTree := (.conflictDup 0 4 7 10)
theorem t154051_ok : checkTreeNode 11 72 12 [1,5,11,2,0,4,8,9,7,3] [] [] t154051 = true := by
  decide +kernel
def t154050 : CertTree := (.dual 10003 [(1429,p 0x1e31482c418820c2),(1428,p 0x294a)] [])
theorem t154050_ok : checkTreeNode 11 72 12 [1,5,0,2,0,4,8,9,7,3] [11] [] t154050 = true := by
  decide +kernel
def t154049 : CertTree := (.advance 5 7 t185675)
theorem t154049_ok : checkTreeNode 11 72 12 [1,5,0,2,9,4,8,0,7,3] [] [] t154049 = true := by
  dsimp only [t154049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185675_ok]
  decide +kernel
def t154048 : CertTree := (.advance 5 7 t185674)
theorem t154048_ok : checkTreeNode 11 72 12 [1,5,9,2,0,4,8,0,7,3] [] [] t154048 = true := by
  dsimp only [t154048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185674_ok]
  decide +kernel
def t154047 : CertTree := (.conflictDup 3 6 8 10)
theorem t154047_ok : checkTreeNode 11 72 12 [1,5,0,2,8,4,9,7,11,3] [] [] t154047 = true := by
  decide +kernel
def t154046 : CertTree := (.conflictDup 1 3 6 8)
theorem t154046_ok : checkTreeNode 11 72 12 [1,5,11,2,8,4,9,7,0,3] [] [] t154046 = true := by
  decide +kernel
def t154045 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t154045_ok : checkTreeNode 11 72 12 [1,5,0,2,8,4,9,7,0,3] [11] [] t154045 = true := by
  decide +kernel
def t154044 : CertTree := (.advance 4 6 t185673)
theorem t154044_ok : checkTreeNode 11 72 12 [1,5,0,2,8,4,7,9,0,3] [] [] t154044 = true := by
  dsimp only [t154044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185673_ok]
  decide +kernel
def t154043 : CertTree := (.branch false t185670 [(2,t185671),(8,t185672)])
theorem t154043_ok : checkTreeNode 11 72 12 [1,5,0,2,7,4,10,8,0,3] [] [] t154043 = true := by
  dsimp only [t154043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185670_ok,t185671_ok,t185672_ok]
  decide +kernel
def t116396 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t116396_ok : checkTreeNode 11 72 11 [1,7,0,2,0,4,5,6,10,3] [] [] t116396 = true := by
  decide +kernel
def t116395 : CertTree := (.dual 10 [(1,p 0x15292814938a4984a4a34518828c2)] [])
theorem t116395_ok : checkTreeNode 11 72 11 [1,7,0,2,10,4,5,6,0,3] [] [] t116395 = true := by
  decide +kernel
def t116394 : CertTree := (.advance 6 8 t154075)
theorem t116394_ok : checkTreeNode 11 72 11 [1,7,10,2,0,4,5,6,0,3] [] [] t116394 = true := by
  dsimp only [t116394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154075_ok]
  decide +kernel
def t116393 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t116393_ok : checkTreeNode 11 72 11 [1,7,0,2,0,4,5,6,0,3] [10] [] t116393 = true := by
  decide +kernel
def t116392 : CertTree := (.branch false t154071 [(1,t154072),(4,t154073),(7,t154074)])
theorem t116392_ok : checkTreeNode 11 72 11 [1,0,6,2,0,4,5,0,7,3] [] [] t116392 = true := by
  dsimp only [t116392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154071_ok,t154072_ok,t154073_ok,t154074_ok]
  decide +kernel
def t116391 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t116391_ok : checkTreeNode 11 72 11 [1,0,6,2,0,4,5,7,10,3] [] [] t116391 = true := by
  decide +kernel
def t116390 : CertTree := (.conflictDup 3 5 6 8)
theorem t116390_ok : checkTreeNode 11 72 11 [1,0,6,2,10,4,5,7,0,3] [] [] t116390 = true := by
  decide +kernel
def t116389 : CertTree := (.conflictDup 1 3 5 8)
theorem t116389_ok : checkTreeNode 11 72 11 [1,10,6,2,0,4,5,7,0,3] [] [] t116389 = true := by
  decide +kernel
def t116388 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t116388_ok : checkTreeNode 11 72 11 [1,0,6,2,0,4,5,7,0,3] [10] [] t116388 = true := by
  decide +kernel
def t116387 : CertTree := (.advance 8 10 t154070)
theorem t116387_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,5,10,8,3] [] [] t116387 = true := by
  dsimp only [t116387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154070_ok]
  decide +kernel
def t116386 : CertTree := (.advance 8 10 t154069)
theorem t116386_ok : checkTreeNode 11 72 11 [1,6,0,2,10,4,5,0,8,3] [] [] t116386 = true := by
  dsimp only [t116386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154069_ok]
  decide +kernel
def t116385 : CertTree := (.advance 8 10 t154068)
theorem t116385_ok : checkTreeNode 11 72 11 [1,6,10,2,0,4,5,0,8,3] [] [] t116385 = true := by
  dsimp only [t116385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154068_ok]
  decide +kernel
def t116384 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t116384_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,5,0,8,3] [10] [] t116384 = true := by
  decide +kernel
def t116383 : CertTree := (.conflictDup 6 8 8 10)
theorem t116383_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,5,8,10,3] [] [] t116383 = true := by
  decide +kernel
def t116382 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c34518828c2),(833,p 0xa94940a49c524c2c418820c2)] [])
theorem t116382_ok : checkTreeNode 11 72 11 [1,6,0,2,10,4,5,8,0,3] [] [] t116382 = true := by
  decide +kernel
def t116381 : CertTree := (.conflictDup 0 3 5 8)
theorem t116381_ok : checkTreeNode 11 72 11 [1,6,10,2,0,4,5,8,0,3] [] [] t116381 = true := by
  decide +kernel
def t116380 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t116380_ok : checkTreeNode 11 72 11 [1,6,0,2,0,4,5,8,0,3] [10] [] t116380 = true := by
  decide +kernel
def t116379 : CertTree := (.branch false t154064 [(4,t154065),(7,t154066),(8,t154067)])
theorem t116379_ok : checkTreeNode 11 72 11 [1,6,8,2,0,4,5,0,0,3] [] [] t116379 = true := by
  dsimp only [t116379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154064_ok,t154065_ok,t154066_ok,t154067_ok]
  decide +kernel
def t116378 : CertTree := (.conflictDup 5 7 7 9)
theorem t116378_ok : checkTreeNode 11 72 11 [1,0,5,2,0,4,10,8,6,3] [] [] t116378 = true := by
  decide +kernel
def t116377 : CertTree := (.conflictDup 2 5 7 10)
theorem t116377_ok : checkTreeNode 11 72 11 [1,0,5,2,10,4,0,8,6,3] [] [] t116377 = true := by
  decide +kernel
def t116376 : CertTree := (.conflictDup 1 4 7 10)
theorem t116376_ok : checkTreeNode 11 72 11 [1,10,5,2,0,4,0,8,6,3] [] [] t116376 = true := by
  decide +kernel
def t116375 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t116375_ok : checkTreeNode 11 72 11 [1,0,5,2,0,4,0,8,6,3] [10] [] t116375 = true := by
  decide +kernel
def t116374 : CertTree := (.branch false t154061 [(1,t154062),(4,t154063)])
theorem t116374_ok : checkTreeNode 11 72 11 [1,0,5,2,0,4,8,10,6,3] [] [] t116374 = true := by
  dsimp only [t116374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154061_ok,t154062_ok,t154063_ok]
  decide +kernel
def t116373 : CertTree := (.conflictDup 3 5 5 7)
theorem t116373_ok : checkTreeNode 11 72 11 [1,0,5,2,10,4,8,0,6,3] [] [] t116373 = true := by
  decide +kernel
def t116372 : CertTree := (.advance 0 2 t154060)
theorem t116372_ok : checkTreeNode 11 72 11 [1,10,5,2,0,4,8,0,6,3] [] [] t116372 = true := by
  dsimp only [t116372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154060_ok]
  decide +kernel
def t116371 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t116371_ok : checkTreeNode 11 72 11 [1,0,5,2,0,4,8,0,6,3] [10] [] t116371 = true := by
  decide +kernel
def t116370 : CertTree := (.advance 8 10 t154059)
theorem t116370_ok : checkTreeNode 11 72 11 [1,0,5,2,0,4,6,9,8,3] [] [] t116370 = true := by
  dsimp only [t116370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154059_ok]
  decide +kernel
def t116369 : CertTree := (.branch false t154056 [(1,t154057),(4,t154058)])
theorem t116369_ok : checkTreeNode 11 72 11 [1,0,5,2,0,4,6,8,9,3] [] [] t116369 = true := by
  dsimp only [t116369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154056_ok,t154057_ok,t154058_ok]
  decide +kernel
def t116368 : CertTree := (.branch false t154053 [(2,t154054),(4,t154055)])
theorem t116368_ok : checkTreeNode 11 72 11 [1,5,0,2,0,4,9,8,7,3] [] [] t116368 = true := by
  dsimp only [t116368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154053_ok,t154054_ok,t154055_ok]
  decide +kernel
def t116367 : CertTree := (.branch false t154050 [(2,t154051),(4,t154052)])
theorem t116367_ok : checkTreeNode 11 72 11 [1,5,0,2,0,4,8,9,7,3] [] [] t116367 = true := by
  dsimp only [t116367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154050_ok,t154051_ok,t154052_ok]
  decide +kernel
def t116366 : CertTree := (.advance 3 5 t154049)
theorem t116366_ok : checkTreeNode 11 72 11 [1,5,0,2,9,4,8,0,7,3] [] [] t116366 = true := by
  dsimp only [t116366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154049_ok]
  decide +kernel
def t116365 : CertTree := (.advance 2 4 t154048)
theorem t116365_ok : checkTreeNode 11 72 11 [1,5,9,2,0,4,8,0,7,3] [] [] t116365 = true := by
  dsimp only [t116365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154048_ok]
  decide +kernel
def t116364 : CertTree := (.conflictDup 3 6 6 8)
theorem t116364_ok : checkTreeNode 11 72 11 [1,5,0,2,10,4,9,7,8,3] [] [] t116364 = true := by
  decide +kernel
def t116363 : CertTree := (.conflictDup 0 4 7 10)
theorem t116363_ok : checkTreeNode 11 72 11 [1,5,10,2,0,4,9,7,8,3] [] [] t116363 = true := by
  decide +kernel
def t116362 : CertTree := (.dual 10001 [(435,p 0x1e39482c418820c2),(869,p 0x1a314824418820c2),(870,p 0x34629020c6)] [])
theorem t116362_ok : checkTreeNode 11 72 11 [1,5,0,2,0,4,9,7,8,3] [10] [] t116362 = true := by
  decide +kernel
def t116361 : CertTree := (.branch false t154045 [(2,t154046),(8,t154047)])
theorem t116361_ok : checkTreeNode 11 72 11 [1,5,0,2,8,4,9,7,0,3] [] [] t116361 = true := by
  dsimp only [t116361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154045_ok,t154046_ok,t154047_ok]
  decide +kernel
def t116360 : CertTree := (.conflictDup 3 5 8 10)
theorem t116360_ok : checkTreeNode 11 72 11 [1,5,0,2,10,4,7,8,9,3] [] [] t116360 = true := by
  decide +kernel
def t116359 : CertTree := (.conflictDup 2 4 8 10)
theorem t116359_ok : checkTreeNode 11 72 11 [1,5,10,2,0,4,7,8,9,3] [] [] t116359 = true := by
  decide +kernel
def t116358 : CertTree := (.dual 10001 [(435,p 0x1e39482c418820c2),(869,p 0x1a314824418820c2),(870,p 0x34629020c6)] [])
theorem t116358_ok : checkTreeNode 11 72 11 [1,5,0,2,0,4,7,8,9,3] [10] [] t116358 = true := by
  decide +kernel
def t116357 : CertTree := (.advance 5 7 t154044)
theorem t116357_ok : checkTreeNode 11 72 11 [1,5,0,2,8,4,7,9,0,3] [] [] t116357 = true := by
  dsimp only [t116357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154044_ok]
  decide +kernel
def t116356 : CertTree := (.conflictDup 3 6 8 10)
theorem t116356_ok : checkTreeNode 11 72 11 [1,5,0,2,7,4,0,8,10,3] [] [] t116356 = true := by
  decide +kernel
def t116355 : CertTree := (.advance 4 6 t154043)
theorem t116355_ok : checkTreeNode 11 72 11 [1,5,0,2,7,4,10,8,0,3] [] [] t116355 = true := by
  dsimp only [t116355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154043_ok]
  decide +kernel
def t116354 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t116354_ok : checkTreeNode 11 72 11 [1,5,10,2,7,4,0,8,0,3] [] [] t116354 = true := by
  decide +kernel
def t116353 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839441c834518828c2),(4,p 0x4a52)] [])
theorem t116353_ok : checkTreeNode 11 72 11 [1,5,0,2,7,4,0,8,0,3] [10] [] t116353 = true := by
  decide +kernel
def t116352 : CertTree := (.conflictDup 3 6 8 10)
theorem t116352_ok : checkTreeNode 11 72 11 [1,5,0,2,7,4,8,0,10,3] [] [] t116352 = true := by
  decide +kernel
def t116351 : CertTree := (.dual 10005 [(667,p 0x15292814938a498524a3c718838c2),(3333,p 0x4a52)] [])
theorem t116351_ok : checkTreeNode 11 72 11 [1,5,0,2,7,4,8,10,0,3] [] [] t116351 = true := by
  decide +kernel
def t116350 : CertTree := (.conflictDup 2 4 5 7)
theorem t116350_ok : checkTreeNode 11 72 11 [1,5,10,2,7,4,8,0,0,3] [] [] t116350 = true := by
  decide +kernel
def t116349 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t116349_ok : checkTreeNode 11 72 11 [1,5,0,2,7,4,8,0,0,3] [10] [] t116349 = true := by
  decide +kernel
def t77905 : CertTree := (.branch false t116393 [(2,t116394),(4,t116395),(8,t116396)])
theorem t77905_ok : checkTreeNode 11 72 10 [1,7,0,2,0,4,5,6,0,3] [] [] t77905 = true := by
  dsimp only [t77905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116393_ok,t116394_ok,t116395_ok,t116396_ok]
  decide +kernel
def t77904 : CertTree := (.advance 8 10 t116392)
theorem t77904_ok : checkTreeNode 11 72 10 [1,0,6,2,0,4,5,0,7,3] [] [] t77904 = true := by
  dsimp only [t77904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116392_ok]
  decide +kernel
def t77903 : CertTree := (.branch false t116388 [(1,t116389),(4,t116390),(8,t116391)])
theorem t77903_ok : checkTreeNode 11 72 10 [1,0,6,2,0,4,5,7,0,3] [] [] t77903 = true := by
  dsimp only [t77903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116388_ok,t116389_ok,t116390_ok,t116391_ok]
  decide +kernel
def t77902 : CertTree := (.branch false t116384 [(2,t116385),(4,t116386),(7,t116387)])
theorem t77902_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,5,0,8,3] [] [] t77902 = true := by
  dsimp only [t77902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116384_ok,t116385_ok,t116386_ok,t116387_ok]
  decide +kernel
def t77901 : CertTree := (.branch false t116380 [(2,t116381),(4,t116382),(8,t116383)])
theorem t77901_ok : checkTreeNode 11 72 10 [1,6,0,2,0,4,5,8,0,3] [] [] t77901 = true := by
  dsimp only [t77901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116380_ok,t116381_ok,t116382_ok,t116383_ok]
  decide +kernel
def t77900 : CertTree := (.advance 2 4 t116379)
theorem t77900_ok : checkTreeNode 11 72 10 [1,6,8,2,0,4,5,0,0,3] [] [] t77900 = true := by
  dsimp only [t77900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116379_ok]
  decide +kernel
def t77899 : CertTree := (.branch false t116375 [(1,t116376),(4,t116377),(6,t116378)])
theorem t77899_ok : checkTreeNode 11 72 10 [1,0,5,2,0,4,0,8,6,3] [] [] t77899 = true := by
  dsimp only [t77899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116375_ok,t116376_ok,t116377_ok,t116378_ok]
  decide +kernel
def t77898 : CertTree := (.branch false t116371 [(1,t116372),(4,t116373),(7,t116374)])
theorem t77898_ok : checkTreeNode 11 72 10 [1,0,5,2,0,4,8,0,6,3] [] [] t77898 = true := by
  dsimp only [t77898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116371_ok,t116372_ok,t116373_ok,t116374_ok]
  decide +kernel
def t77897 : CertTree := (.dual 6 [(1,p 0x1a314818a3122082)] [])
theorem t77897_ok : checkTreeNode 11 72 10 [1,0,5,2,0,4,9,6,8,3] [] [] t77897 = true := by
  decide +kernel
def t77896 : CertTree := (.conflictDup 3 5 8 10)
theorem t77896_ok : checkTreeNode 11 72 10 [1,0,5,2,9,4,0,6,8,3] [] [] t77896 = true := by
  decide +kernel
def t77895 : CertTree := (.conflictDup 0 4 7 10)
theorem t77895_ok : checkTreeNode 11 72 10 [1,9,5,2,0,4,0,6,8,3] [] [] t77895 = true := by
  decide +kernel
def t77894 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t77894_ok : checkTreeNode 11 72 10 [1,0,5,2,0,4,0,6,8,3] [9] [] t77894 = true := by
  decide +kernel
def t77893 : CertTree := (.conflictDup 5 7 8 10)
theorem t77893_ok : checkTreeNode 11 72 10 [1,0,5,2,0,4,8,6,9,3] [] [] t77893 = true := by
  decide +kernel
def t77892 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t77892_ok : checkTreeNode 11 72 10 [1,0,5,2,9,4,8,6,0,3] [] [] t77892 = true := by
  decide +kernel
def t77891 : CertTree := (.conflictDup 1 3 6 8)
theorem t77891_ok : checkTreeNode 11 72 10 [1,9,5,2,0,4,8,6,0,3] [] [] t77891 = true := by
  decide +kernel
def t77890 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t77890_ok : checkTreeNode 11 72 10 [1,0,5,2,0,4,8,6,0,3] [9] [] t77890 = true := by
  decide +kernel
def t77889 : CertTree := (.advance 5 7 t116370)
theorem t77889_ok : checkTreeNode 11 72 10 [1,0,5,2,0,4,6,9,8,3] [] [] t77889 = true := by
  dsimp only [t77889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116370_ok]
  decide +kernel
def t77888 : CertTree := (.conflictDup 3 5 8 10)
theorem t77888_ok : checkTreeNode 11 72 10 [1,0,5,2,9,4,6,0,8,3] [] [] t77888 = true := by
  decide +kernel
def t77887 : CertTree := (.conflictDup 0 2 5 7)
theorem t77887_ok : checkTreeNode 11 72 10 [1,9,5,2,0,4,6,0,8,3] [] [] t77887 = true := by
  decide +kernel
def t77886 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t77886_ok : checkTreeNode 11 72 10 [1,0,5,2,0,4,6,0,8,3] [9] [] t77886 = true := by
  decide +kernel
def t77885 : CertTree := (.advance 5 7 t116369)
theorem t77885_ok : checkTreeNode 11 72 10 [1,0,5,2,0,4,6,8,9,3] [] [] t77885 = true := by
  dsimp only [t77885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116369_ok]
  decide +kernel
def t77884 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t77884_ok : checkTreeNode 11 72 10 [1,0,5,2,9,4,6,8,0,3] [] [] t77884 = true := by
  decide +kernel
def t77883 : CertTree := (.conflictDup 1 3 6 8)
theorem t77883_ok : checkTreeNode 11 72 10 [1,9,5,2,0,4,6,8,0,3] [] [] t77883 = true := by
  decide +kernel
def t77882 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t77882_ok : checkTreeNode 11 72 10 [1,0,5,2,0,4,6,8,0,3] [9] [] t77882 = true := by
  decide +kernel
def t77881 : CertTree := (.advance 8 10 t116368)
theorem t77881_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,9,8,7,3] [] [] t77881 = true := by
  dsimp only [t77881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116368_ok]
  decide +kernel
def t77880 : CertTree := (.conflictDup 3 6 7 9)
theorem t77880_ok : checkTreeNode 11 72 10 [1,5,0,2,9,4,0,8,7,3] [] [] t77880 = true := by
  decide +kernel
def t77879 : CertTree := (.conflictDup 0 3 7 9)
theorem t77879_ok : checkTreeNode 11 72 10 [1,5,9,2,0,4,0,8,7,3] [] [] t77879 = true := by
  decide +kernel
def t77878 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t77878_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,0,8,7,3] [9] [] t77878 = true := by
  decide +kernel
def t77877 : CertTree := (.advance 8 10 t116367)
theorem t77877_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,8,9,7,3] [] [] t77877 = true := by
  dsimp only [t77877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116367_ok]
  decide +kernel
def t77876 : CertTree := (.advance 8 10 t116366)
theorem t77876_ok : checkTreeNode 11 72 10 [1,5,0,2,9,4,8,0,7,3] [] [] t77876 = true := by
  dsimp only [t77876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116366_ok]
  decide +kernel
def t77875 : CertTree := (.advance 8 10 t116365)
theorem t77875_ok : checkTreeNode 11 72 10 [1,5,9,2,0,4,8,0,7,3] [] [] t77875 = true := by
  dsimp only [t77875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116365_ok]
  decide +kernel
def t77874 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t77874_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,8,0,7,3] [9] [] t77874 = true := by
  decide +kernel
def t77873 : CertTree := (.branch false t116362 [(2,t116363),(4,t116364)])
theorem t77873_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,9,7,8,3] [] [] t77873 = true := by
  dsimp only [t77873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116362_ok,t116363_ok,t116364_ok]
  decide +kernel
def t77872 : CertTree := (.conflictDup 3 5 8 10)
theorem t77872_ok : checkTreeNode 11 72 10 [1,5,0,2,9,4,0,7,8,3] [] [] t77872 = true := by
  decide +kernel
def t77871 : CertTree := (.conflictDup 2 4 8 10)
theorem t77871_ok : checkTreeNode 11 72 10 [1,5,9,2,0,4,0,7,8,3] [] [] t77871 = true := by
  decide +kernel
def t77870 : CertTree := (.dual 16 [(1,p 0x1528e622414834518828c2),(1,p 0x1120e61a314824418820c2)] [])
theorem t77870_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,0,7,8,3] [9] [] t77870 = true := by
  decide +kernel
def t77869 : CertTree := (.conflictDup 5 7 8 10)
theorem t77869_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,8,7,9,3] [] [] t77869 = true := by
  decide +kernel
def t77868 : CertTree := (.conflictDup 3 6 6 8)
theorem t77868_ok : checkTreeNode 11 72 10 [1,5,0,2,9,4,8,7,0,3] [] [] t77868 = true := by
  decide +kernel
def t77867 : CertTree := (.conflictDup 0 3 6 8)
theorem t77867_ok : checkTreeNode 11 72 10 [1,5,9,2,0,4,8,7,0,3] [] [] t77867 = true := by
  decide +kernel
def t77866 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t77866_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,8,7,0,3] [9] [] t77866 = true := by
  decide +kernel
def t77865 : CertTree := (.conflictDup 4 6 8 10)
theorem t77865_ok : checkTreeNode 11 72 10 [1,5,0,2,8,4,0,7,9,3] [] [] t77865 = true := by
  decide +kernel
def t77864 : CertTree := (.advance 3 5 t116361)
theorem t77864_ok : checkTreeNode 11 72 10 [1,5,0,2,8,4,9,7,0,3] [] [] t77864 = true := by
  dsimp only [t77864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116361_ok]
  decide +kernel
def t77863 : CertTree := (.conflictDup 1 3 3 6)
theorem t77863_ok : checkTreeNode 11 72 10 [1,5,9,2,8,4,0,7,0,3] [] [] t77863 = true := by
  decide +kernel
def t77862 : CertTree := (.dual 9997 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t77862_ok : checkTreeNode 11 72 10 [1,5,0,2,8,4,0,7,0,3] [9] [] t77862 = true := by
  decide +kernel
def t77861 : CertTree := (.branch false t116358 [(2,t116359),(4,t116360)])
theorem t77861_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,7,8,9,3] [] [] t77861 = true := by
  dsimp only [t77861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116358_ok,t116359_ok,t116360_ok]
  decide +kernel
def t77860 : CertTree := (.conflictDup 3 6 6 8)
theorem t77860_ok : checkTreeNode 11 72 10 [1,5,0,2,9,4,7,8,0,3] [] [] t77860 = true := by
  decide +kernel
def t77859 : CertTree := (.conflictDup 0 3 6 8)
theorem t77859_ok : checkTreeNode 11 72 10 [1,5,9,2,0,4,7,8,0,3] [] [] t77859 = true := by
  decide +kernel
def t77858 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t77858_ok : checkTreeNode 11 72 10 [1,5,0,2,0,4,7,8,0,3] [9] [] t77858 = true := by
  decide +kernel
def t77857 : CertTree := (.conflictDup 4 6 8 10)
theorem t77857_ok : checkTreeNode 11 72 10 [1,5,0,2,8,4,7,0,9,3] [] [] t77857 = true := by
  decide +kernel
def t77856 : CertTree := (.advance 3 5 t116357)
theorem t77856_ok : checkTreeNode 11 72 10 [1,5,0,2,8,4,7,9,0,3] [] [] t77856 = true := by
  dsimp only [t77856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116357_ok]
  decide +kernel
def t77855 : CertTree := (.conflictDup 2 4 5 7)
theorem t77855_ok : checkTreeNode 11 72 10 [1,5,9,2,8,4,7,0,0,3] [] [] t77855 = true := by
  decide +kernel
def t77854 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t77854_ok : checkTreeNode 11 72 10 [1,5,0,2,8,4,7,0,0,3] [9] [] t77854 = true := by
  decide +kernel
def t77853 : CertTree := (.branch false t116353 [(2,t116354),(6,t116355),(8,t116356)])
theorem t77853_ok : checkTreeNode 11 72 10 [1,5,0,2,7,4,0,8,0,3] [] [] t77853 = true := by
  dsimp only [t77853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116353_ok,t116354_ok,t116355_ok,t116356_ok]
  decide +kernel
def t77852 : CertTree := (.branch false t116349 [(2,t116350),(7,t116351),(8,t116352)])
theorem t77852_ok : checkTreeNode 11 72 10 [1,5,0,2,7,4,8,0,0,3] [] [] t77852 = true := by
  dsimp only [t77852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116349_ok,t116350_ok,t116351_ok,t116352_ok]
  decide +kernel
def t44623 : CertTree := (.advance 5 7 t77905)
theorem t44623_ok : checkTreeNode 11 72 9 [1,7,0,2,0,4,5,6,0,3] [] [] t44623 = true := by
  dsimp only [t44623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77905_ok]
  decide +kernel
def t44622 : CertTree := (.advance 5 7 t77904)
theorem t44622_ok : checkTreeNode 11 72 9 [1,0,6,2,0,4,5,0,7,3] [] [] t44622 = true := by
  dsimp only [t44622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77904_ok]
  decide +kernel
def t44621 : CertTree := (.advance 5 7 t77903)
theorem t44621_ok : checkTreeNode 11 72 9 [1,0,6,2,0,4,5,7,0,3] [] [] t44621 = true := by
  dsimp only [t44621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77903_ok]
  decide +kernel
def t44620 : CertTree := (.advance 5 7 t77902)
theorem t44620_ok : checkTreeNode 11 72 9 [1,6,0,2,0,4,5,0,8,3] [] [] t44620 = true := by
  dsimp only [t44620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77902_ok]
  decide +kernel
def t44619 : CertTree := (.advance 5 7 t77901)
theorem t44619_ok : checkTreeNode 11 72 9 [1,6,0,2,0,4,5,8,0,3] [] [] t44619 = true := by
  dsimp only [t44619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77901_ok]
  decide +kernel
def t44618 : CertTree := (.dual 9999 [(769,p 0x555290714830841442083c618830c2),(1539,p 0x2a4210),(769,p 0x4a52)] [])
theorem t44618_ok : checkTreeNode 11 72 9 [1,6,0,2,8,4,5,0,0,3] [] [] t44618 = true := by
  decide +kernel
def t44617 : CertTree := (.advance 5 7 t77900)
theorem t44617_ok : checkTreeNode 11 72 9 [1,6,8,2,0,4,5,0,0,3] [] [] t44617 = true := by
  dsimp only [t44617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77900_ok]
  decide +kernel
def t44616 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t44616_ok : checkTreeNode 11 72 9 [1,6,0,2,0,4,5,0,0,3] [8] [] t44616 = true := by
  decide +kernel
def t44615 : CertTree := (.conflictDup 3 6 8 10)
theorem t44615_ok : checkTreeNode 11 72 9 [1,0,0,2,5,4,0,6,8,3] [] [] t44615 = true := by
  decide +kernel
def t44614 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t44614_ok : checkTreeNode 11 72 9 [1,0,0,2,5,4,8,6,0,3] [] [] t44614 = true := by
  decide +kernel
def t44613 : CertTree := (.dual 10000 [(714,p 0x54a4a0a92730839441c81ce31a3082),(1072,p 0x2a52501ce70a1082),(357,p 0x52521ce70a1082)] [])
theorem t44613_ok : checkTreeNode 11 72 9 [1,0,8,2,5,4,0,6,0,3] [] [] t44613 = true := by
  decide +kernel
def t44612 : CertTree := (.conflictDup 0 2 4 6)
theorem t44612_ok : checkTreeNode 11 72 9 [1,8,0,2,5,4,0,6,0,3] [] [] t44612 = true := by
  decide +kernel
def t44611 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t44611_ok : checkTreeNode 11 72 9 [1,0,0,2,5,4,0,6,0,3] [8] [] t44611 = true := by
  decide +kernel
def t44610 : CertTree := (.advance 8 10 t77899)
theorem t44610_ok : checkTreeNode 11 72 9 [1,0,5,2,0,4,0,8,6,3] [] [] t44610 = true := by
  dsimp only [t44610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77899_ok]
  decide +kernel
def t44609 : CertTree := (.advance 8 10 t77898)
theorem t44609_ok : checkTreeNode 11 72 9 [1,0,5,2,0,4,8,0,6,3] [] [] t44609 = true := by
  dsimp only [t44609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77898_ok]
  decide +kernel
def t44608 : CertTree := (.dual 10005 [(455,p 0x2aa94730839439c81ce31a3082),(909,p 0xaa241cc1ce5122082),(909,p 0x4210)] [])
theorem t44608_ok : checkTreeNode 11 72 9 [1,0,5,2,8,4,0,0,6,3] [] [] t44608 = true := by
  decide +kernel
def t44607 : CertTree := (.conflictDup 0 2 8 10)
theorem t44607_ok : checkTreeNode 11 72 9 [1,8,5,2,0,4,0,0,6,3] [] [] t44607 = true := by
  decide +kernel
def t44606 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t44606_ok : checkTreeNode 11 72 9 [1,0,5,2,0,4,0,0,6,3] [8] [] t44606 = true := by
  decide +kernel
def t44605 : CertTree := (.branch false t77894 [(1,t77895),(4,t77896),(6,t77897)])
theorem t44605_ok : checkTreeNode 11 72 9 [1,0,5,2,0,4,0,6,8,3] [] [] t44605 = true := by
  dsimp only [t44605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77894_ok,t77895_ok,t77896_ok,t77897_ok]
  decide +kernel
def t44604 : CertTree := (.branch false t77890 [(1,t77891),(4,t77892),(8,t77893)])
theorem t44604_ok : checkTreeNode 11 72 9 [1,0,5,2,0,4,8,6,0,3] [] [] t44604 = true := by
  dsimp only [t44604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77890_ok,t77891_ok,t77892_ok,t77893_ok]
  decide +kernel
def t44603 : CertTree := (.dual 10000 [(714,p 0x54a4a0a92730839441c81ce31a3082),(1072,p 0x2a52501ce70a1082),(357,p 0x52521ce70a1082)] [])
theorem t44603_ok : checkTreeNode 11 72 9 [1,0,5,2,8,4,0,6,0,3] [] [] t44603 = true := by
  decide +kernel
def t44602 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44602_ok : checkTreeNode 11 72 9 [1,8,5,2,0,4,0,6,0,3] [] [] t44602 = true := by
  decide +kernel
def t44601 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t44601_ok : checkTreeNode 11 72 9 [1,0,5,2,0,4,0,6,0,3] [8] [] t44601 = true := by
  decide +kernel
def t44600 : CertTree := (.branch false t77886 [(1,t77887),(4,t77888),(7,t77889)])
theorem t44600_ok : checkTreeNode 11 72 9 [1,0,5,2,0,4,6,0,8,3] [] [] t44600 = true := by
  dsimp only [t44600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77886_ok,t77887_ok,t77888_ok,t77889_ok]
  decide +kernel
def t44599 : CertTree := (.branch false t77882 [(1,t77883),(4,t77884),(8,t77885)])
theorem t44599_ok : checkTreeNode 11 72 9 [1,0,5,2,0,4,6,8,0,3] [] [] t44599 = true := by
  dsimp only [t44599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77882_ok,t77883_ok,t77884_ok,t77885_ok]
  decide +kernel
def t44598 : CertTree := (.conflictDup 3 5 5 7)
theorem t44598_ok : checkTreeNode 11 72 9 [1,0,5,2,8,4,6,0,0,3] [] [] t44598 = true := by
  decide +kernel
def t44597 : CertTree := (.dual 2 [(1,p 0x5512107162948)] [])
theorem t44597_ok : checkTreeNode 11 72 9 [1,8,5,2,0,4,6,0,0,3] [] [] t44597 = true := by
  decide +kernel
def t44596 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t44596_ok : checkTreeNode 11 72 9 [1,0,5,2,0,4,6,0,0,3] [8] [] t44596 = true := by
  decide +kernel
def t44595 : CertTree := (.branch false t77878 [(2,t77879),(4,t77880),(6,t77881)])
theorem t44595_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,0,8,7,3] [] [] t44595 = true := by
  dsimp only [t44595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77878_ok,t77879_ok,t77880_ok,t77881_ok]
  decide +kernel
def t44594 : CertTree := (.branch false t77874 [(2,t77875),(4,t77876),(7,t77877)])
theorem t44594_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,8,0,7,3] [] [] t44594 = true := by
  dsimp only [t44594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77874_ok,t77875_ok,t77876_ok,t77877_ok]
  decide +kernel
def t44593 : CertTree := (.conflictDup 3 5 8 10)
theorem t44593_ok : checkTreeNode 11 72 9 [1,5,0,2,8,4,0,0,7,3] [] [] t44593 = true := by
  decide +kernel
def t44592 : CertTree := (.conflictDup 2 4 8 10)
theorem t44592_ok : checkTreeNode 11 72 9 [1,5,8,2,0,4,0,0,7,3] [] [] t44592 = true := by
  decide +kernel
def t44591 : CertTree := (.dual 7 [(1,p 0x55320e61e39482c418820c2)] [])
theorem t44591_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,0,0,7,3] [8] [] t44591 = true := by
  decide +kernel
def t44590 : CertTree := (.branch false t77870 [(2,t77871),(4,t77872),(6,t77873)])
theorem t44590_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,0,7,8,3] [] [] t44590 = true := by
  dsimp only [t44590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77870_ok,t77871_ok,t77872_ok,t77873_ok]
  decide +kernel
def t44589 : CertTree := (.branch false t77866 [(2,t77867),(4,t77868),(8,t77869)])
theorem t44589_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,8,7,0,3] [] [] t44589 = true := by
  dsimp only [t44589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77866_ok,t77867_ok,t77868_ok,t77869_ok]
  decide +kernel
def t44588 : CertTree := (.branch false t77862 [(2,t77863),(6,t77864),(8,t77865)])
theorem t44588_ok : checkTreeNode 11 72 9 [1,5,0,2,8,4,0,7,0,3] [] [] t44588 = true := by
  dsimp only [t44588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77862_ok,t77863_ok,t77864_ok,t77865_ok]
  decide +kernel
def t44587 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44587_ok : checkTreeNode 11 72 9 [1,5,8,2,0,4,0,7,0,3] [] [] t44587 = true := by
  decide +kernel
def t44586 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t44586_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,0,7,0,3] [8] [] t44586 = true := by
  decide +kernel
def t44585 : CertTree := (.conflictDup 5 7 8 10)
theorem t44585_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,7,0,8,3] [] [] t44585 = true := by
  decide +kernel
def t44584 : CertTree := (.branch false t77858 [(2,t77859),(4,t77860),(8,t77861)])
theorem t44584_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,7,8,0,3] [] [] t44584 = true := by
  dsimp only [t44584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77858_ok,t77859_ok,t77860_ok,t77861_ok]
  decide +kernel
def t44583 : CertTree := (.branch false t77854 [(2,t77855),(7,t77856),(8,t77857)])
theorem t44583_ok : checkTreeNode 11 72 9 [1,5,0,2,8,4,7,0,0,3] [] [] t44583 = true := by
  dsimp only [t44583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77854_ok,t77855_ok,t77856_ok,t77857_ok]
  decide +kernel
def t44582 : CertTree := (.dual 2 [(1,p 0x5512107162948)] [])
theorem t44582_ok : checkTreeNode 11 72 9 [1,5,8,2,0,4,7,0,0,3] [] [] t44582 = true := by
  decide +kernel
def t44581 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t44581_ok : checkTreeNode 11 72 9 [1,5,0,2,0,4,7,0,0,3] [8] [] t44581 = true := by
  decide +kernel
def t44580 : CertTree := (.conflictDup 4 6 8 10)
theorem t44580_ok : checkTreeNode 11 72 9 [1,5,0,2,7,4,0,0,8,3] [] [] t44580 = true := by
  decide +kernel
def t44579 : CertTree := (.advance 3 5 t77853)
theorem t44579_ok : checkTreeNode 11 72 9 [1,5,0,2,7,4,0,8,0,3] [] [] t44579 = true := by
  dsimp only [t44579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77853_ok]
  decide +kernel
def t44578 : CertTree := (.advance 3 5 t77852)
theorem t44578_ok : checkTreeNode 11 72 9 [1,5,0,2,7,4,8,0,0,3] [] [] t44578 = true := by
  dsimp only [t44578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77852_ok]
  decide +kernel
def t44577 : CertTree := (.conflictDup 1 3 3 6)
theorem t44577_ok : checkTreeNode 11 72 9 [1,5,8,2,7,4,0,0,0,3] [] [] t44577 = true := by
  decide +kernel
def t44576 : CertTree := (.dual 9997 [(833,p 0xaaaa90730839441c834618830c2),(1667,p 0xaa239ce),(833,p 0x264210)] [])
theorem t44576_ok : checkTreeNode 11 72 9 [1,5,0,2,7,4,0,0,0,3] [8] [] t44576 = true := by
  decide +kernel
def t21859 : CertTree := (.dual 20 [(1,p 0x4482905922082),(1,p 0x3c62905922082),(1,p 0x3c62904922082),(1,p 0xa1082)] [])
theorem t21859_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,5,6,7,3] [] [] t21859 = true := by
  decide +kernel
def t21858 : CertTree := (.conflictDup 4 6 6 8)
theorem t21858_ok : checkTreeNode 11 72 8 [1,0,0,2,7,4,5,6,0,3] [] [] t21858 = true := by
  decide +kernel
def t21857 : CertTree := (.conflictDup 2 4 5 7)
theorem t21857_ok : checkTreeNode 11 72 8 [1,0,7,2,0,4,5,6,0,3] [] [] t21857 = true := by
  decide +kernel
def t21856 : CertTree := (.advance 0 2 t44623)
theorem t21856_ok : checkTreeNode 11 72 8 [1,7,0,2,0,4,5,6,0,3] [] [] t21856 = true := by
  dsimp only [t21856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44623_ok]
  decide +kernel
def t21855 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t21855_ok : checkTreeNode 11 72 8 [1,0,0,2,0,4,5,6,0,3] [7] [] t21855 = true := by
  decide +kernel
def t21854 : CertTree := (.advance 2 4 t44622)
theorem t21854_ok : checkTreeNode 11 72 8 [1,0,6,2,0,4,5,0,7,3] [] [] t21854 = true := by
  dsimp only [t21854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44622_ok]
  decide +kernel
def t21853 : CertTree := (.advance 2 4 t44621)
theorem t21853_ok : checkTreeNode 11 72 8 [1,0,6,2,0,4,5,7,0,3] [] [] t21853 = true := by
  dsimp only [t21853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44621_ok]
  decide +kernel
def t21852 : CertTree := (.conflictDup 3 5 5 7)
theorem t21852_ok : checkTreeNode 11 72 8 [1,0,6,2,7,4,5,0,0,3] [] [] t21852 = true := by
  decide +kernel
def t21851 : CertTree := (.conflictDup 0 2 2 4)
theorem t21851_ok : checkTreeNode 11 72 8 [1,7,6,2,0,4,5,0,0,3] [] [] t21851 = true := by
  decide +kernel
def t21850 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t21850_ok : checkTreeNode 11 72 8 [1,0,6,2,0,4,5,0,0,3] [7] [] t21850 = true := by
  decide +kernel
def t21849 : CertTree := (.branch false t44616 [(2,t44617),(4,t44618),(7,t44619),(8,t44620)])
theorem t21849_ok : checkTreeNode 11 72 8 [1,6,0,2,0,4,5,0,0,3] [] [] t21849 = true := by
  dsimp only [t21849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44616_ok,t44617_ok,t44618_ok,t44619_ok,t44620_ok]
  decide +kernel
def t21848 : CertTree := (.branch false t44611 [(1,t44612),(2,t44613),(6,t44614),(8,t44615)])
theorem t21848_ok : checkTreeNode 11 72 8 [1,0,0,2,5,4,0,6,0,3] [] [] t21848 = true := by
  dsimp only [t21848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44611_ok,t44612_ok,t44613_ok,t44614_ok,t44615_ok]
  decide +kernel
def t21847 : CertTree := (.branch false t44606 [(1,t44607),(4,t44608),(6,t44609),(7,t44610)])
theorem t21847_ok : checkTreeNode 11 72 8 [1,0,5,2,0,4,0,0,6,3] [] [] t21847 = true := by
  dsimp only [t21847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44606_ok,t44607_ok,t44608_ok,t44609_ok,t44610_ok]
  decide +kernel
def t21846 : CertTree := (.branch false t44601 [(1,t44602),(4,t44603),(6,t44604),(8,t44605)])
theorem t21846_ok : checkTreeNode 11 72 8 [1,0,5,2,0,4,0,6,0,3] [] [] t21846 = true := by
  dsimp only [t21846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44601_ok,t44602_ok,t44603_ok,t44604_ok,t44605_ok]
  decide +kernel
def t21845 : CertTree := (.branch false t44596 [(1,t44597),(4,t44598),(7,t44599),(8,t44600)])
theorem t21845_ok : checkTreeNode 11 72 8 [1,0,5,2,0,4,6,0,0,3] [] [] t21845 = true := by
  dsimp only [t21845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44596_ok,t44597_ok,t44598_ok,t44599_ok,t44600_ok]
  decide +kernel
def t21844 : CertTree := (.branch false t44591 [(2,t44592),(4,t44593),(6,t44594),(7,t44595)])
theorem t21844_ok : checkTreeNode 11 72 8 [1,5,0,2,0,4,0,0,7,3] [] [] t21844 = true := by
  dsimp only [t21844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44591_ok,t44592_ok,t44593_ok,t44594_ok,t44595_ok]
  decide +kernel
def t21843 : CertTree := (.branch false t44586 [(2,t44587),(4,t44588),(6,t44589),(8,t44590)])
theorem t21843_ok : checkTreeNode 11 72 8 [1,5,0,2,0,4,0,7,0,3] [] [] t21843 = true := by
  dsimp only [t21843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44586_ok,t44587_ok,t44588_ok,t44589_ok,t44590_ok]
  decide +kernel
def t21842 : CertTree := (.branch false t44581 [(2,t44582),(4,t44583),(7,t44584),(8,t44585)])
theorem t21842_ok : checkTreeNode 11 72 8 [1,5,0,2,0,4,7,0,0,3] [] [] t21842 = true := by
  dsimp only [t21842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44581_ok,t44582_ok,t44583_ok,t44584_ok,t44585_ok]
  decide +kernel
def t21841 : CertTree := (.branch false t44576 [(2,t44577),(6,t44578),(7,t44579),(8,t44580)])
theorem t21841_ok : checkTreeNode 11 72 8 [1,5,0,2,7,4,0,0,0,3] [] [] t21841 = true := by
  dsimp only [t21841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44576_ok,t44577_ok,t44578_ok,t44579_ok,t44580_ok]
  decide +kernel
def t21840 : CertTree := (.dual 3 [(1,p 0x154d11ce61a2948)] [])
theorem t21840_ok : checkTreeNode 11 72 8 [1,5,7,2,0,4,0,0,0,3] [] [] t21840 = true := by
  decide +kernel
def t21839 : CertTree := (.dual 10000 [(526,p 0x1555528e622394834518828c2),(527,p 0x1555520e61e31482c418820c2),(175,p 0x155511ce61a314824418820c2),(351,p 0x4c8420294a)] [])
theorem t21839_ok : checkTreeNode 11 72 8 [1,5,0,2,0,4,0,0,0,3] [7] [] t21839 = true := by
  decide +kernel
def t8264 : CertTree := (.conflictDup 5 7 8 10)
theorem t8264_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,5,0,6,3] [] [] t8264 = true := by
  decide +kernel
def t8263 : CertTree := (.branch false t21855 [(1,t21856),(2,t21857),(4,t21858),(8,t21859)])
theorem t8263_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,5,6,0,3] [] [] t8263 = true := by
  dsimp only [t8263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21855_ok,t21856_ok,t21857_ok,t21858_ok,t21859_ok]
  decide +kernel
def t8262 : CertTree := (.dual 10001 [(171,p 0xaaa520e290614828a41079a3082),(641,p 0xaaa520e250610828841069a3082),(43,p 0x54a42048a1082),(897,p 0x1521080a1082)] [])
theorem t8262_ok : checkTreeNode 11 72 7 [1,0,0,2,6,4,5,0,0,3] [] [] t8262 = true := by
  decide +kernel
def t8261 : CertTree := (.branch false t21850 [(1,t21851),(4,t21852),(7,t21853),(8,t21854)])
theorem t8261_ok : checkTreeNode 11 72 7 [1,0,6,2,0,4,5,0,0,3] [] [] t8261 = true := by
  dsimp only [t8261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21850_ok,t21851_ok,t21852_ok,t21853_ok,t21854_ok]
  decide +kernel
def t8260 : CertTree := (.advance 0 2 t21849)
theorem t8260_ok : checkTreeNode 11 72 7 [1,6,0,2,0,4,5,0,0,3] [] [] t8260 = true := by
  dsimp only [t8260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21849_ok]
  decide +kernel
def t8259 : CertTree := (.dual 9997 [(588,p 0x1554a41c520c3c72907962082),(588,p 0x1554a41c4a0c3c72905922082),(1177,p 0x94a41084)] [])
theorem t8259_ok : checkTreeNode 11 72 7 [1,0,0,2,0,4,5,0,0,3] [6] [] t8259 = true := by
  decide +kernel
def t8258 : CertTree := (.conflictDup 4 6 8 10)
theorem t8258_ok : checkTreeNode 11 72 7 [1,0,0,2,5,4,0,0,6,3] [] [] t8258 = true := by
  decide +kernel
def t8257 : CertTree := (.advance 3 5 t21848)
theorem t8257_ok : checkTreeNode 11 72 7 [1,0,0,2,5,4,0,6,0,3] [] [] t8257 = true := by
  dsimp only [t8257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21848_ok]
  decide +kernel
def t8256 : CertTree := (.dual 10001 [(171,p 0xaaa520e290614828a41079a3082),(641,p 0xaaa520e250610828841069a3082),(43,p 0x54a42048a1082),(897,p 0x1521080a1082)] [])
theorem t8256_ok : checkTreeNode 11 72 7 [1,0,0,2,5,4,6,0,0,3] [] [] t8256 = true := by
  decide +kernel
def t8255 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t8255_ok : checkTreeNode 11 72 7 [1,0,6,2,5,4,0,0,0,3] [] [] t8255 = true := by
  decide +kernel
def t8254 : CertTree := (.conflictDup 0 2 3 5)
theorem t8254_ok : checkTreeNode 11 72 7 [1,6,0,2,5,4,0,0,0,3] [] [] t8254 = true := by
  decide +kernel
def t8253 : CertTree := (.dual 30 [(1,p 0x1555528e61072873906962882),(2,p 0xaaaa9073073945922082),(2,p 0x5553c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t8253_ok : checkTreeNode 11 72 7 [1,0,0,2,5,4,0,0,0,3] [6] [] t8253 = true := by
  decide +kernel
def t8252 : CertTree := (.advance 2 4 t21847)
theorem t8252_ok : checkTreeNode 11 72 7 [1,0,5,2,0,4,0,0,6,3] [] [] t8252 = true := by
  dsimp only [t8252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21847_ok]
  decide +kernel
def t8251 : CertTree := (.advance 2 4 t21846)
theorem t8251_ok : checkTreeNode 11 72 7 [1,0,5,2,0,4,0,6,0,3] [] [] t8251 = true := by
  dsimp only [t8251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21846_ok]
  decide +kernel
def t8250 : CertTree := (.advance 2 4 t21845)
theorem t8250_ok : checkTreeNode 11 72 7 [1,0,5,2,0,4,6,0,0,3] [] [] t8250 = true := by
  dsimp only [t8250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21845_ok]
  decide +kernel
def t8249 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t8249_ok : checkTreeNode 11 72 7 [1,0,5,2,6,4,0,0,0,3] [] [] t8249 = true := by
  decide +kernel
def t8248 : CertTree := (.conflictDup 0 2 2 4)
theorem t8248_ok : checkTreeNode 11 72 7 [1,6,5,2,0,4,0,0,0,3] [] [] t8248 = true := by
  decide +kernel
def t8247 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t8247_ok : checkTreeNode 11 72 7 [1,0,5,2,0,4,0,0,0,3] [6] [] t8247 = true := by
  decide +kernel
def t8246 : CertTree := (.branch false t21839 [(2,t21840),(4,t21841),(6,t21842),(7,t21843),(8,t21844)])
theorem t8246_ok : checkTreeNode 11 72 7 [1,5,0,2,0,4,0,0,0,3] [] [] t8246 = true := by
  dsimp only [t8246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21839_ok,t21840_ok,t21841_ok,t21842_ok,t21843_ok,t21844_ok]
  decide +kernel
def t2445 : CertTree := (.branch false t8259 [(1,t8260),(2,t8261),(4,t8262),(7,t8263),(8,t8264)])
theorem t2445_ok : checkTreeNode 11 72 6 [1,0,0,2,0,4,5,0,0,3] [] [] t2445 = true := by
  dsimp only [t2445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8259_ok,t8260_ok,t8261_ok,t8262_ok,t8263_ok,t8264_ok]
  decide +kernel
def t2444 : CertTree := (.branch false t8253 [(1,t8254),(2,t8255),(6,t8256),(7,t8257),(8,t8258)])
theorem t2444_ok : checkTreeNode 11 72 6 [1,0,0,2,5,4,0,0,0,3] [] [] t2444 = true := by
  dsimp only [t2444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8253_ok,t8254_ok,t8255_ok,t8256_ok,t8257_ok,t8258_ok]
  decide +kernel
def t2443 : CertTree := (.branch false t8247 [(1,t8248),(4,t8249),(6,t8250),(7,t8251),(8,t8252)])
theorem t2443_ok : checkTreeNode 11 72 6 [1,0,5,2,0,4,0,0,0,3] [] [] t2443 = true := by
  dsimp only [t2443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8247_ok,t8248_ok,t8249_ok,t8250_ok,t8251_ok,t8252_ok]
  decide +kernel
def t2442 : CertTree := (.advance 0 2 t8246)
theorem t2442_ok : checkTreeNode 11 72 6 [1,5,0,2,0,4,0,0,0,3] [] [] t2442 = true := by
  dsimp only [t2442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8246_ok]
  decide +kernel
end Pure11L72
