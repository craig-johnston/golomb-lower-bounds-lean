import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209976 : CertTree := (.conflictDup 4 7 7 9)
theorem t209976_ok : checkTreeNode 12 85 16 [3,1,0,9,12,2,8,15,7,6,5] [] [] t209976 = true := by
  decide +kernel
def t209975 : CertTree := (.dual 4 [(1,p 0x4c841c420c)] [])
theorem t209975_ok : checkTreeNode 12 85 16 [3,1,15,9,12,2,8,0,7,6,5] [] [] t209975 = true := by
  decide +kernel
def t209974 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209974_ok : checkTreeNode 12 85 16 [3,1,0,9,12,2,8,0,7,6,5] [15] [] t209974 = true := by
  decide +kernel
def t207129 : CertTree := (.branch false t209974 [(2,t209975),(7,t209976)])
theorem t207129_ok : checkTreeNode 12 85 15 [3,1,0,9,12,2,8,0,7,6,5] [] [] t207129 = true := by
  dsimp only [t207129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209974_ok,t209975_ok,t209976_ok]
  decide +kernel
def t199103 : CertTree := (.advance 4 6 t207129)
theorem t199103_ok : checkTreeNode 12 85 14 [3,1,0,9,12,2,8,0,7,6,5] [] [] t199103 = true := by
  dsimp only [t199103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207129_ok]
  decide +kernel
def t181079 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181079_ok : checkTreeNode 12 85 13 [3,1,0,9,0,2,8,12,7,6,5] [] [] t181079 = true := by
  decide +kernel
def t181078 : CertTree := (.advance 8 10 t199103)
theorem t181078_ok : checkTreeNode 12 85 13 [3,1,0,9,12,2,8,0,7,6,5] [] [] t181078 = true := by
  dsimp only [t181078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199103_ok]
  decide +kernel
def t181077 : CertTree := (.conflictDup 1 3 8 10)
theorem t181077_ok : checkTreeNode 12 85 13 [3,1,12,9,0,2,8,0,7,6,5] [] [] t181077 = true := by
  decide +kernel
def t181076 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181076_ok : checkTreeNode 12 85 13 [3,1,0,9,0,2,8,0,7,6,5] [12] [] t181076 = true := by
  decide +kernel
def t181075 : CertTree := (.conflictDup 4 7 8 11)
theorem t181075_ok : checkTreeNode 12 85 13 [3,1,0,0,7,2,12,8,10,6,5] [] [] t181075 = true := by
  decide +kernel
def t181074 : CertTree := (.conflictDup 3 6 8 11)
theorem t181074_ok : checkTreeNode 12 85 13 [3,1,0,12,7,2,0,8,10,6,5] [] [] t181074 = true := by
  decide +kernel
def t181073 : CertTree := (.conflictDup 0 3 8 10)
theorem t181073_ok : checkTreeNode 12 85 13 [3,1,12,0,7,2,0,8,10,6,5] [] [] t181073 = true := by
  decide +kernel
def t181072 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t181072_ok : checkTreeNode 12 85 13 [3,1,0,0,7,2,0,8,10,6,5] [12] [] t181072 = true := by
  decide +kernel
def t150064 : CertTree := (.branch false t181076 [(2,t181077),(4,t181078),(7,t181079)])
theorem t150064_ok : checkTreeNode 12 85 12 [3,1,0,9,0,2,8,0,7,6,5] [] [] t150064 = true := by
  dsimp only [t150064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181076_ok,t181077_ok,t181078_ok,t181079_ok]
  decide +kernel
def t150063 : CertTree := (.branch false t181072 [(2,t181073),(3,t181074),(6,t181075)])
theorem t150063_ok : checkTreeNode 12 85 12 [3,1,0,0,7,2,0,8,10,6,5] [] [] t150063 = true := by
  dsimp only [t150063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181072_ok,t181073_ok,t181074_ok,t181075_ok]
  decide +kernel
def t110658 : CertTree := (.advance 9 11 t150064)
theorem t110658_ok : checkTreeNode 12 85 11 [3,1,0,9,0,2,8,0,7,6,5] [] [] t110658 = true := by
  dsimp only [t110658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150064_ok]
  decide +kernel
def t110657 : CertTree := (.advance 9 11 t150063)
theorem t110657_ok : checkTreeNode 12 85 11 [3,1,0,0,7,2,0,8,10,6,5] [] [] t110657 = true := by
  dsimp only [t110657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150063_ok]
  decide +kernel
def t110656 : CertTree := (.dual 10006 [(270,p 0x5cb4a05a4e2d261692913c618830c2),(271,p 0x5cb4a05a4e2d2614929134618830c2),(1081,p 0x992940b1c318818c2)] [])
theorem t110656_ok : checkTreeNode 12 85 11 [3,1,0,0,7,2,10,8,0,6,5] [] [] t110656 = true := by
  decide +kernel
def t110655 : CertTree := (.dual 9997 [(476,p 0x5cb4a0b96730939441c834618830c2),(357,p 0x5cb4a0990730839439c834618830c2),(1310,p 0x4a52)] [])
theorem t110655_ok : checkTreeNode 12 85 11 [3,1,0,10,7,2,0,8,0,6,5] [] [] t110655 = true := by
  decide +kernel
def t110654 : CertTree := (.conflictDup 1 3 9 11)
theorem t110654_ok : checkTreeNode 12 85 11 [3,1,10,0,7,2,0,8,0,6,5] [] [] t110654 = true := by
  decide +kernel
def t110653 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110653_ok : checkTreeNode 12 85 11 [3,1,0,0,7,2,0,8,0,6,5] [10] [] t110653 = true := by
  decide +kernel
def t72600 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t72600_ok : checkTreeNode 12 85 10 [3,1,0,0,0,2,8,9,7,6,5] [] [] t72600 = true := by
  decide +kernel
def t72599 : CertTree := (.conflictDup 4 6 9 11)
theorem t72599_ok : checkTreeNode 12 85 10 [3,1,0,0,9,2,8,0,7,6,5] [] [] t72599 = true := by
  decide +kernel
def t72598 : CertTree := (.advance 5 7 t110658)
theorem t72598_ok : checkTreeNode 12 85 10 [3,1,0,9,0,2,8,0,7,6,5] [] [] t72598 = true := by
  dsimp only [t72598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110658_ok]
  decide +kernel
def t72597 : CertTree := (.conflictDup 0 3 8 10)
theorem t72597_ok : checkTreeNode 12 85 10 [3,1,9,0,0,2,8,0,7,6,5] [] [] t72597 = true := by
  decide +kernel
def t72596 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t72596_ok : checkTreeNode 12 85 10 [3,1,0,0,0,2,8,0,7,6,5] [9] [] t72596 = true := by
  decide +kernel
def t72595 : CertTree := (.dual 10002 [(333,p 0x1524e622394824418820c2),(1334,p 0x1120e61e314824418820c2)] [])
theorem t72595_ok : checkTreeNode 12 85 10 [3,1,0,8,0,2,0,9,7,6,5] [] [] t72595 = true := by
  decide +kernel
def t72594 : CertTree := (.conflictDup 5 7 9 11)
theorem t72594_ok : checkTreeNode 12 85 10 [3,1,0,8,0,2,9,0,7,6,5] [] [] t72594 = true := by
  decide +kernel
def t72593 : CertTree := (.conflictDup 4 6 9 11)
theorem t72593_ok : checkTreeNode 12 85 10 [3,1,0,8,9,2,0,0,7,6,5] [] [] t72593 = true := by
  decide +kernel
def t72592 : CertTree := (.conflictDup 1 4 8 11)
theorem t72592_ok : checkTreeNode 12 85 10 [3,1,9,8,0,2,0,0,7,6,5] [] [] t72592 = true := by
  decide +kernel
def t72591 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72591_ok : checkTreeNode 12 85 10 [3,1,0,8,0,2,0,0,7,6,5] [9] [] t72591 = true := by
  decide +kernel
def t72590 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t72590_ok : checkTreeNode 12 85 10 [3,1,0,0,8,2,0,7,9,6,5] [] [] t72590 = true := by
  decide +kernel
def t72589 : CertTree := (.conflictDup 5 7 9 11)
theorem t72589_ok : checkTreeNode 12 85 10 [3,1,0,0,8,2,9,7,0,6,5] [] [] t72589 = true := by
  decide +kernel
def t72588 : CertTree := (.dual 9999 [(108,p 0x5cb4a0b94730939441c834618830c2),(215,p 0x5cb4a0b94730939441c834618828c2),(107,p 0x5cb4a0a92730839441c834618828c2),(860,p 0x2e5a5044839839ca24418820c2)] [])
theorem t72588_ok : checkTreeNode 12 85 10 [3,1,0,9,8,2,0,7,0,6,5] [] [] t72588 = true := by
  decide +kernel
def t72587 : CertTree := (.conflictDup 1 3 4 6)
theorem t72587_ok : checkTreeNode 12 85 10 [3,1,9,0,8,2,0,7,0,6,5] [] [] t72587 = true := by
  decide +kernel
def t72586 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72586_ok : checkTreeNode 12 85 10 [3,1,0,0,8,2,0,7,0,6,5] [9] [] t72586 = true := by
  decide +kernel
def t72585 : CertTree := (.branch false t110653 [(2,t110654),(3,t110655),(6,t110656),(8,t110657)])
theorem t72585_ok : checkTreeNode 12 85 10 [3,1,0,0,7,2,0,8,0,6,5] [] [] t72585 = true := by
  dsimp only [t72585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110653_ok,t110654_ok,t110655_ok,t110656_ok,t110657_ok]
  decide +kernel
def t39156 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t39156_ok : checkTreeNode 12 85 9 [3,1,0,0,0,2,0,8,7,6,5] [] [] t39156 = true := by
  decide +kernel
def t39155 : CertTree := (.branch false t72596 [(2,t72597),(3,t72598),(4,t72599),(7,t72600)])
theorem t39155_ok : checkTreeNode 12 85 9 [3,1,0,0,0,2,8,0,7,6,5] [] [] t39155 = true := by
  dsimp only [t39155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72596_ok,t72597_ok,t72598_ok,t72599_ok,t72600_ok]
  decide +kernel
def t39154 : CertTree := (.dual 9 [(1,p 0x55120e60e728d1c318818c2),(2,p 0x2678e730d1c318818c2)] [])
theorem t39154_ok : checkTreeNode 12 85 9 [3,1,0,0,8,2,0,0,7,6,5] [] [] t39154 = true := by
  decide +kernel
def t39153 : CertTree := (.branch false t72591 [(2,t72592),(4,t72593),(6,t72594),(7,t72595)])
theorem t39153_ok : checkTreeNode 12 85 9 [3,1,0,8,0,2,0,0,7,6,5] [] [] t39153 = true := by
  dsimp only [t39153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72591_ok,t72592_ok,t72593_ok,t72594_ok,t72595_ok]
  decide +kernel
def t39152 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t39152_ok : checkTreeNode 12 85 9 [3,1,8,0,0,2,0,0,7,6,5] [] [] t39152 = true := by
  decide +kernel
def t39151 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t39151_ok : checkTreeNode 12 85 9 [3,1,0,0,0,2,0,0,7,6,5] [8] [] t39151 = true := by
  decide +kernel
def t39150 : CertTree := (.dual 6 [(1,p 0x2641cc3cd24418820c2)] [])
theorem t39150_ok : checkTreeNode 12 85 9 [3,1,0,0,0,2,0,7,8,6,5] [] [] t39150 = true := by
  decide +kernel
def t39149 : CertTree := (.dual 10001 [(333,p 0xb96940b49c5a4c4d134618830c2),(334,p 0xb96940a49c4a4c44f24418820c2),(1333,p 0x52523491c318818c2)] [])
theorem t39149_ok : checkTreeNode 12 85 9 [3,1,0,0,0,2,8,7,0,6,5] [] [] t39149 = true := by
  decide +kernel
def t39148 : CertTree := (.branch false t72586 [(2,t72587),(3,t72588),(6,t72589),(8,t72590)])
theorem t39148_ok : checkTreeNode 12 85 9 [3,1,0,0,8,2,0,7,0,6,5] [] [] t39148 = true := by
  dsimp only [t39148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72586_ok,t72587_ok,t72588_ok,t72589_ok,t72590_ok]
  decide +kernel
def t39147 : CertTree := (.dual 10003 [(278,p 0xb9694172ce62a414834618830c2),(555,p 0xb96941120e61e314824418820c2),(556,p 0xb94941120e61e314824418820c2)] [])
theorem t39147_ok : checkTreeNode 12 85 9 [3,1,0,8,0,2,0,7,0,6,5] [] [] t39147 = true := by
  decide +kernel
def t39146 : CertTree := (.dual 10002 [(476,p 0xb96941120e61e68841842082102),(953,p 0xb94941120e61e68841842082102),(476,p 0xa92941120e61a2108),(952,p 0x4a521ce71a2108)] [])
theorem t39146_ok : checkTreeNode 12 85 9 [3,1,8,0,0,2,0,7,0,6,5] [] [] t39146 = true := by
  decide +kernel
def t39145 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t39145_ok : checkTreeNode 12 85 9 [3,1,0,0,0,2,0,7,0,6,5] [8] [] t39145 = true := by
  decide +kernel
def t39144 : CertTree := (.dual 8 [(1,p 0x54941c4a0c3cf24418820c2),(1,p 0x21081a48e18c4)] [])
theorem t39144_ok : checkTreeNode 12 85 9 [3,1,0,0,0,2,7,0,8,6,5] [] [] t39144 = true := by
  decide +kernel
def t39143 : CertTree := (.dual 10001 [(333,p 0xb96940b49c5a4c4d134618830c2),(334,p 0xb96940a49c4a4c44f24418820c2),(1333,p 0x52523491c318818c2)] [])
theorem t39143_ok : checkTreeNode 12 85 9 [3,1,0,0,0,2,7,8,0,6,5] [] [] t39143 = true := by
  decide +kernel
def t39142 : CertTree := (.dual 10005 [(417,p 0xbae5a0e2d061482913c718838c2),(416,p 0x5d3210710830d1c318818c2),(834,p 0x2e890838b1c318818c2)] [])
theorem t39142_ok : checkTreeNode 12 85 9 [3,1,0,0,8,2,7,0,0,6,5] [] [] t39142 = true := by
  decide +kernel
def t39141 : CertTree := (.dual 10002 [(1111,p 0xbaa4a0e25061e394824418820c2),(556,p 0xba6420e21061e394824418820c2)] [])
theorem t39141_ok : checkTreeNode 12 85 9 [3,1,0,8,0,2,7,0,0,6,5] [] [] t39141 = true := by
  decide +kernel
def t39140 : CertTree := (.conflictDup 1 3 5 7)
theorem t39140_ok : checkTreeNode 12 85 9 [3,1,8,0,0,2,7,0,0,6,5] [] [] t39140 = true := by
  decide +kernel
def t39139 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t39139_ok : checkTreeNode 12 85 9 [3,1,0,0,0,2,7,0,0,6,5] [8] [] t39139 = true := by
  decide +kernel
def t39138 : CertTree := (.dual 9 [(1,p 0x55120e60e728d1c318818c2),(2,p 0x2678e730d1c318818c2)] [])
theorem t39138_ok : checkTreeNode 12 85 9 [3,1,0,0,7,2,0,0,8,6,5] [] [] t39138 = true := by
  decide +kernel
def t39137 : CertTree := (.advance 4 6 t72585)
theorem t39137_ok : checkTreeNode 12 85 9 [3,1,0,0,7,2,0,8,0,6,5] [] [] t39137 = true := by
  dsimp only [t39137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72585_ok]
  decide +kernel
def t39136 : CertTree := (.dual 10005 [(417,p 0xbae5a0e2d061482913c718838c2),(416,p 0x5d3210710830d1c318818c2),(834,p 0x2e890838b1c318818c2)] [])
theorem t39136_ok : checkTreeNode 12 85 9 [3,1,0,0,7,2,8,0,0,6,5] [] [] t39136 = true := by
  decide +kernel
def t39135 : CertTree := (.dual 9997 [(500,p 0xbaeb94730939441c834618830c2),(333,p 0xbae992730839439c834618830c2)] [])
theorem t39135_ok : checkTreeNode 12 85 9 [3,1,0,8,7,2,0,0,0,6,5] [] [] t39135 = true := by
  decide +kernel
def t39134 : CertTree := (.conflictDup 1 3 4 6)
theorem t39134_ok : checkTreeNode 12 85 9 [3,1,8,0,7,2,0,0,0,6,5] [] [] t39134 = true := by
  decide +kernel
def t39133 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t39133_ok : checkTreeNode 12 85 9 [3,1,0,0,7,2,0,0,0,6,5] [8] [] t39133 = true := by
  decide +kernel
def t39132 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t39132_ok : checkTreeNode 12 85 9 [3,1,0,0,0,2,0,8,6,7,5] [] [] t39132 = true := by
  decide +kernel
def t39131 : CertTree := (.dual 10003 [(244,p 0x5cb41c5a0c4cf34618830c2),(732,p 0x54941c4a0c3cf24418820c2),(244,p 0x4c841c420c3cd24418818c2),(487,p 0x42103491c318818c2)] [])
theorem t39131_ok : checkTreeNode 12 85 9 [3,1,0,0,0,2,8,0,6,7,5] [] [] t39131 = true := by
  decide +kernel
def t39130 : CertTree := (.dual 9999 [(370,p 0x5d72ce612728f34618830c2),(556,p 0x5d120e60e728d24418820c2),(555,p 0x4cf1ce60e728d1c318818c2),(186,p 0x2678e73091c318818c2)] [])
theorem t39130_ok : checkTreeNode 12 85 9 [3,1,0,0,8,2,0,0,6,7,5] [] [] t39130 = true := by
  decide +kernel
def t39129 : CertTree := (.dual 9996 [(333,p 0x5d72ce626414834618830c2),(1000,p 0x55120e61e314824418820c2)] [])
theorem t39129_ok : checkTreeNode 12 85 9 [3,1,0,8,0,2,0,0,6,7,5] [] [] t39129 = true := by
  decide +kernel
def t39128 : CertTree := (.conflictDup 0 3 9 11)
theorem t39128_ok : checkTreeNode 12 85 9 [3,1,8,0,0,2,0,0,6,7,5] [] [] t39128 = true := by
  decide +kernel
def t39127 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t39127_ok : checkTreeNode 12 85 9 [3,1,0,0,0,2,0,0,6,7,5] [8] [] t39127 = true := by
  decide +kernel
def t19422 : CertTree := (.branch false t39151 [(2,t39152),(3,t39153),(4,t39154),(6,t39155),(7,t39156)])
theorem t19422_ok : checkTreeNode 12 85 8 [3,1,0,0,0,2,0,0,7,6,5] [] [] t19422 = true := by
  dsimp only [t19422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39151_ok,t39152_ok,t39153_ok,t39154_ok,t39155_ok,t39156_ok]
  decide +kernel
def t19421 : CertTree := (.branch false t39145 [(2,t39146),(3,t39147),(4,t39148),(6,t39149),(8,t39150)])
theorem t19421_ok : checkTreeNode 12 85 8 [3,1,0,0,0,2,0,7,0,6,5] [] [] t19421 = true := by
  dsimp only [t19421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39145_ok,t39146_ok,t39147_ok,t39148_ok,t39149_ok,t39150_ok]
  decide +kernel
def t19420 : CertTree := (.branch false t39139 [(2,t39140),(3,t39141),(4,t39142),(7,t39143),(8,t39144)])
theorem t19420_ok : checkTreeNode 12 85 8 [3,1,0,0,0,2,7,0,0,6,5] [] [] t19420 = true := by
  dsimp only [t19420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39139_ok,t39140_ok,t39141_ok,t39142_ok,t39143_ok,t39144_ok]
  decide +kernel
def t19419 : CertTree := (.branch false t39133 [(2,t39134),(3,t39135),(6,t39136),(7,t39137),(8,t39138)])
theorem t19419_ok : checkTreeNode 12 85 8 [3,1,0,0,7,2,0,0,0,6,5] [] [] t19419 = true := by
  dsimp only [t19419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39133_ok,t39134_ok,t39135_ok,t39136_ok,t39137_ok,t39138_ok]
  decide +kernel
def t19418 : CertTree := (.dual 9996 [(333,p 0x175d72ce626414834618830c2),(1000,p 0x1755120e61e314824418820c2)] [])
theorem t19418_ok : checkTreeNode 12 85 8 [3,1,0,7,0,2,0,0,0,6,5] [] [] t19418 = true := by
  decide +kernel
def t19417 : CertTree := (.conflictDup 0 3 9 11)
theorem t19417_ok : checkTreeNode 12 85 8 [3,1,7,0,0,2,0,0,0,6,5] [] [] t19417 = true := by
  decide +kernel
def t19416 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t19416_ok : checkTreeNode 12 85 8 [3,1,0,0,0,2,0,0,0,6,5] [7] [] t19416 = true := by
  decide +kernel
def t19415 : CertTree := (.branch false t39127 [(2,t39128),(3,t39129),(4,t39130),(6,t39131),(7,t39132)])
theorem t19415_ok : checkTreeNode 12 85 8 [3,1,0,0,0,2,0,0,6,7,5] [] [] t19415 = true := by
  dsimp only [t19415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39127_ok,t39128_ok,t39129_ok,t39130_ok,t39131_ok,t39132_ok]
  decide +kernel
def t19414 : CertTree := (.dual 10001 [(526,p 0x2e5a922d482649cc3cd2c418820c2),(527,p 0x2e5a922d482641cc3cd2c418820c2),(526,p 0x2e5a922d482641cc3cd24418818c2),(526,p 0xa528294a)] [])
theorem t19414_ok : checkTreeNode 12 85 8 [3,1,0,0,0,2,0,7,6,0,5] [] [] t19414 = true := by
  decide +kernel
def t19413 : CertTree := (.dual 10000 [(667,p 0x2e5a9254941c420c3cf24418820c2),(666,p 0x2e5a9254941c420c3cd24418820c2),(667,p 0x172d4926420e3cb1c318818c2)] [])
theorem t19413_ok : checkTreeNode 12 85 8 [3,1,0,0,0,2,7,0,6,0,5] [] [] t19413 = true := by
  decide +kernel
def t19412 : CertTree := (.dual 10002 [(513,p 0x2e5a925d724e612728f34618830c2),(513,p 0x2e5a925511ce60e728d1c318818c2),(256,p 0x2e5a924cf1ce60e728d1c318818c2),(513,p 0x172d492678e730b1c318818c2),(256,p 0xa5284210)] [])
theorem t19412_ok : checkTreeNode 12 85 8 [3,1,0,0,7,2,0,0,6,0,5] [] [] t19412 = true := by
  decide +kernel
def t19411 : CertTree := (.dual 84 [(1,p 0x2e5a925d72ce626414834618830c2),(3,p 0x2e5a925d528e622394834618830c2),(6,p 0x2e5a9255320e61e314824418820c2)] [])
theorem t19411_ok : checkTreeNode 12 85 8 [3,1,0,7,0,2,0,0,6,0,5] [] [] t19411 = true := by
  decide +kernel
def t19410 : CertTree := (.dual 9999 [(236,p 0x2e5a925d324e62268c41862082902),(236,p 0x2e5a925d324e61e68a41852082902),(473,p 0x2e5a924d320e61e58841842082102),(315,p 0x2e5a924d11ce61a58841842082102),(1338,p 0x2e52924cf1ce61a2108)] [])
theorem t19410_ok : checkTreeNode 12 85 8 [3,1,7,0,0,2,0,0,6,0,5] [] [] t19410 = true := by
  decide +kernel
def t19409 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t19409_ok : checkTreeNode 12 85 8 [3,1,0,0,0,2,0,0,6,0,5] [7] [] t19409 = true := by
  decide +kernel
def t8933 : CertTree := (.branch false t19416 [(2,t19417),(3,t19418),(4,t19419),(6,t19420),(7,t19421),(8,t19422)])
theorem t8933_ok : checkTreeNode 12 85 7 [3,1,0,0,0,2,0,0,0,6,5] [] [] t8933 = true := by
  dsimp only [t8933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19416_ok,t19417_ok,t19418_ok,t19419_ok,t19420_ok,t19421_ok,t19422_ok]
  decide +kernel
def t8932 : CertTree := (.branch false t19409 [(2,t19410),(3,t19411),(4,t19412),(6,t19413),(7,t19414),(9,t19415)])
theorem t8932_ok : checkTreeNode 12 85 7 [3,1,0,0,0,2,0,0,6,0,5] [] [] t8932 = true := by
  dsimp only [t8932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19409_ok,t19410_ok,t19411_ok,t19412_ok,t19413_ok,t19414_ok,t19415_ok]
  decide +kernel
def t8931 : CertTree := (.dual 10000 [(290,p 0x5d72d282e51cc4cf34618830c2),(290,p 0x5d72d282641cc44d24418820c2),(290,p 0x5d72d282241cc44d24418820c2),(144,p 0x5d72d282241cc3cd24418820c2),(290,p 0x5d729282241cc3cd24418820c2),(145,p 0x5d525281e39cc3491c318818c2)] [])
theorem t8931_ok : checkTreeNode 12 85 7 [3,1,0,0,0,2,0,6,0,0,5] [] [] t8931 = true := by
  decide +kernel
def t8930 : CertTree := (.dual 9998 [(333,p 0x5d75cb41c5a0c4d13c718838c2),(667,p 0x5d754941c4a0c3cd24418820c2),(333,p 0xbaa42103491c318818c2),(334,p 0x2a4a52)] [])
theorem t8930_ok : checkTreeNode 12 85 7 [3,1,0,0,0,2,6,0,0,0,5] [] [] t8930 = true := by
  decide +kernel
def t8929 : CertTree := (.dual 9999 [(85,p 0x5d75d72ce614728f34618830c2),(684,p 0x5d75d528e612728f34618830c2),(257,p 0xbaa99e39cc1c318818c2),(512,p 0x2a4a52)] [])
theorem t8929_ok : checkTreeNode 12 85 7 [3,1,0,0,6,2,0,0,0,0,5] [] [] t8929 = true := by
  decide +kernel
def t8928 : CertTree := (.dual 9999 [(370,p 0x5d75d528e622394834618830c2),(371,p 0x5d75d324e61e394824418820c2),(185,p 0x5d75d120e61e394824418820c2),(185,p 0x5d75d120e61e314824418820c2),(185,p 0x5d74d120e61e314824418820c2),(371,p 0x2a4a52)] [])
theorem t8928_ok : checkTreeNode 12 85 7 [3,1,0,6,0,2,0,0,0,0,5] [] [] t8928 = true := by
  decide +kernel
def t8927 : CertTree := (.dual 10000 [(333,p 0x5d75d324e62268c41862082902),(334,p 0x5d74d11ce61a48841842082102),(666,p 0x5d54d11ce61a48841842082102),(334,p 0x5d344f1ce61a2108),(2000,p 0x174d11ce7162108),(1666,p 0x1344739c294a)] [])
theorem t8927_ok : checkTreeNode 12 85 7 [3,1,6,0,0,2,0,0,0,0,5] [] [] t8927 = true := by
  decide +kernel
def t8926 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t8926_ok : checkTreeNode 12 85 7 [3,1,0,0,0,2,0,0,0,0,5] [6] [] t8926 = true := by
  decide +kernel
def t3352 : CertTree := (.branch false t8926 [(2,t8927),(3,t8928),(4,t8929),(6,t8930),(7,t8931),(8,t8932),(9,t8933)])
theorem t3352_ok : checkTreeNode 12 85 6 [3,1,0,0,0,2,0,0,0,0,5] [] [] t3352 = true := by
  dsimp only [t3352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8926_ok,t8927_ok,t8928_ok,t8929_ok,t8930_ok,t8931_ok,t8932_ok,t8933_ok]
  decide +kernel
def t3351 : CertTree := (.dual 5 [(1,p 0x172d6a2eaa241cc3cd24418818c2),(2,p 0x5ad6)] [])
theorem t3351_ok : checkTreeNode 12 85 6 [3,1,0,0,0,2,0,0,0,5,0] [] [] t3351 = true := by
  decide +kernel
def t3350 : CertTree := (.dual 10002 [(164,p 0x175cb524bae59cc5513c718830c2),(219,p 0x175cb524ba649cc3cf24418820c2),(819,p 0x175cb524ba241cc3cd24418820c2),(219,p 0x175cb52499e39cc3cd1c318818c2),(273,p 0x175cb52489e39cc3491c318818c2)] [])
theorem t3350_ok : checkTreeNode 12 85 6 [3,1,0,0,0,2,0,0,5,0,0] [] [] t3350 = true := by
  decide +kernel
def t3349 : CertTree := (.dual 9999 [(435,p 0x175d72d282a49cc44d34618828c2),(869,p 0x175d72d282641cc44d24418820c2),(1739,p 0x2e5294)] [])
theorem t3349_ok : checkTreeNode 12 85 6 [3,1,0,0,0,2,0,5,0,0,0] [] [] t3349 = true := by
  decide +kernel
def t3348 : CertTree := (.dual 10000 [(294,p 0x175d75cb41c5a0c4d13c718838c2),(784,p 0x175d754941c420c3cd24418820c2),(197,p 0x175d74c841c420c3c91c318818c2),(98,p 0x2ebaa42103491c318818c2),(490,p 0xbaa4a52),(1568,p 0x2e5294)] [])
theorem t3348_ok : checkTreeNode 12 85 6 [3,1,0,0,0,2,5,0,0,0,0] [] [] t3348 = true := by
  decide +kernel
def t3347 : CertTree := (.dual 10003 [(667,p 0x175d75d728e612728f34618830c2),(666,p 0xbaeaa678e730b1c318818c2),(2000,p 0x2e5294)] [])
theorem t3347_ok : checkTreeNode 12 85 6 [3,1,0,0,5,2,0,0,0,0,0] [] [] t3347 = true := by
  decide +kernel
def t3346 : CertTree := (.dual 10003 [(417,p 0x175d75d72ce622414834618830c2),(833,p 0x175d755120e61e314824418820c2),(833,p 0xbaa4a52),(834,p 0x2e5294)] [])
theorem t3346_ok : checkTreeNode 12 85 6 [3,1,0,5,0,2,0,0,0,0,0] [] [] t3346 = true := by
  decide +kernel
def t3345 : CertTree := (.dual 10000 [(64,p 0x175d75d320e61e68c41852082902),(1019,p 0x175d75d320e61e68a41842082102),(63,p 0x175d74d320e61e68a41842082102),(128,p 0x175d74d120e61e58841842082102),(382,p 0x175d74511ce61a2908),(382,p 0x5d74d11ce71a2108),(64,p 0x1755344739c314a),(382,p 0x2e529444739c294a),(2739,p 0x5ad6)] [])
theorem t3345_ok : checkTreeNode 12 85 6 [3,1,5,0,0,2,0,0,0,0,0] [] [] t3345 = true := by
  decide +kernel
def t3344 : CertTree := (.dual 48 [(2,p 0x2ebaebae49cc44f34518828c2),(1,p 0x2ebaeba641cc3cd2c418820c2),(2,p 0x2ebaeba241cc3cd24418820c2),(3,p 0x2ebae8a239cc34b1c318818c2),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t3344_ok : checkTreeNode 12 85 6 [3,1,0,0,0,2,0,0,0,0,0] [5] [] t3344 = true := by
  decide +kernel
def t967 : CertTree := (.branch false t3344 [(2,t3345),(3,t3346),(4,t3347),(6,t3348),(7,t3349),(8,t3350),(9,t3351),(10,t3352)])
theorem t967_ok : checkTreeNode 12 85 5 [3,1,0,0,0,2,0,0,0,0,0] [] [] t967 = true := by
  dsimp only [t967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3344_ok,t3345_ok,t3346_ok,t3347_ok,t3348_ok,t3349_ok,t3350_ok,t3351_ok,t3352_ok]
  decide +kernel
def t191 : CertTree := (.dual 48 [(2,p 0x5d75d72d072689e68a310b),(1,p 0x5d75d725072279a5883109),(2,p 0x5d75d721072279a4883109),(3,p 0x5d75d121071e6963863107),(1,p 0x2e5a9421081a5884205),(15,p 0x16b583)] [])
theorem t191_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,2,0,0,0,0] [3] [] t191 = true := by
  decide +kernel
def t189 : CertTree := (.dual 5 [(1,p 0x2e5ad45d544839879a4883107),(2,p 0x16b583)] [])
theorem t189_ok : checkTreeNode 12 85 4 [0,1,0,0,0,2,0,0,0,3,0] [] [] t189 = true := by
  decide +kernel
def t188 : CertTree := (.dual 10001 [(127,p 0x2eb96a4975cb398aa678e310f),(126,p 0x2eb96a4975cb39899e68c310d),(253,p 0x2eb96a4974c839879a5883109),(633,p 0x2eb96a49744839879a4883109),(507,p 0x2eb96a4913c73986923863105),(3417,p 0x16b583)] [])
theorem t188_ok : checkTreeNode 12 85 4 [0,1,0,0,0,2,0,0,3,0,0] [] [] t188 = true := by
  decide +kernel
def t187 : CertTree := (.dual 10000 [(30,p 0x2ebae5a505cb398ba28903111),(149,p 0x2ebae5a505cb398ba268c310d),(29,p 0x2ebae5a505cb398aa268c310d),(1151,p 0x2ebae5a5044839879a4883109),(139,p 0x5cb52889073062943863107),(139,p 0x172d4a0c5285),(3393,p 0x16b583)] [])
theorem t187_ok : checkTreeNode 12 85 4 [0,1,0,0,0,2,0,3,0,0,0] [] [] t187 = true := by
  decide +kernel
def t186 : CertTree := (.dual 10006 [(148,p 0x2ebaeb96838b418aa678e310f),(25,p 0x2ebaeb96838b4188a278e310f),(378,p 0x2ebaeb96838b41889e68c3109),(238,p 0x2ebae89083884187964883107),(345,p 0x2ebaa89083884187924883107),(238,p 0x175d544841c6923863107),(534,p 0x5d72929084205),(3747,p 0x16b583)] [])
theorem t186_ok : checkTreeNode 12 85 4 [0,1,0,0,0,2,3,0,0,0,0] [] [] t186 = true := by
  decide +kernel
def t185 : CertTree := (.dual 10003 [(349,p 0x2ebaebae59cc2ce52268c310d),(297,p 0x2ebaeba241cc20e51a68c310d),(78,p 0x2ebaeba239cc1ce51a3863107),(658,p 0x175d74511ce6163863107),(13,p 0x5d75484203863107),(259,p 0xbaea908405),(13,p 0x172d4a108405),(3333,p 0x16b583)] [])
theorem t185_ok : checkTreeNode 12 85 4 [0,1,0,0,3,2,0,0,0,0,0] [] [] t185 = true := by
  decide +kernel
def t184 : CertTree := (.dual 10000 [(306,p 0x2ebaebae59cc44829078c310d),(102,p 0x2ebaeba641cc3c729068a3109),(816,p 0x2ebaeba241cc3c62904883109),(103,p 0xbaeba278e730d18a4083185),(408,p 0x5d725290e7385),(153,p 0xb94a505),(51,p 0xb94a503),(3112,p 0x16b583)] [])
theorem t184_ok : checkTreeNode 12 85 4 [0,1,0,3,0,2,0,0,0,0,0] [] [] t184 = true := by
  decide +kernel
def t183 : CertTree := (.dual 48 [(2,p 0x2ebaebae49cc44f18830a410b),(1,p 0x2ebaeba641cc3cd1483084109),(2,p 0x2ebaeba241cc3cd1083084109),(3,p 0x5d75d144739868a4207),(1,p 0x2e5a9444739c5884205),(15,p 0x16b583)] [])
theorem t183_ok : checkTreeNode 12 85 4 [0,1,3,0,0,2,0,0,0,0,0] [] [] t183 = true := by
  decide +kernel
def t182 : CertTree := (.advance 0 2 t967)
theorem t182_ok : checkTreeNode 12 85 4 [3,1,0,0,0,2,0,0,0,0,0] [] [] t182 = true := by
  dsimp only [t182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t967_ok]
  decide +kernel
end Pure12L85
