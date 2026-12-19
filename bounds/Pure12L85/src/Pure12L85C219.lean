import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t189833 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t189833_ok : checkTreeNode 12 85 14 [1,6,0,0,5,4,13,2,10,8,3] [] [] t189833 = true := by
  decide +kernel
def t189832 : CertTree := (.conflictDup 3 5 8 10)
theorem t189832_ok : checkTreeNode 12 85 14 [1,6,0,13,5,4,0,2,10,8,3] [] [] t189832 = true := by
  decide +kernel
def t189831 : CertTree := (.conflictDup 0 3 7 10)
theorem t189831_ok : checkTreeNode 12 85 14 [1,6,13,0,5,4,0,2,10,8,3] [] [] t189831 = true := by
  decide +kernel
def t189830 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t189830_ok : checkTreeNode 12 85 14 [1,6,0,0,5,4,0,2,10,8,3] [13] [] t189830 = true := by
  decide +kernel
def t189829 : CertTree := (.conflictDup 4 7 7 10)
theorem t189829_ok : checkTreeNode 12 85 14 [1,6,10,0,5,4,13,2,12,8,3] [] [] t189829 = true := by
  decide +kernel
def t189828 : CertTree := (.conflictDup 2 4 8 11)
theorem t189828_ok : checkTreeNode 12 85 14 [1,6,10,13,5,4,0,2,12,8,3] [] [] t189828 = true := by
  decide +kernel
def t189827 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t189827_ok : checkTreeNode 12 85 14 [1,6,10,0,5,4,0,2,12,8,3] [13] [] t189827 = true := by
  decide +kernel
def t163654 : CertTree := (.branch false t189830 [(2,t189831),(3,t189832),(6,t189833)])
theorem t163654_ok : checkTreeNode 12 85 13 [1,6,0,0,5,4,0,2,10,8,3] [] [] t163654 = true := by
  dsimp only [t163654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189830_ok,t189831_ok,t189832_ok,t189833_ok]
  decide +kernel
def t163653 : CertTree := (.branch false t189827 [(3,t189828),(6,t189829)])
theorem t163653_ok : checkTreeNode 12 85 13 [1,6,10,0,5,4,0,2,12,8,3] [] [] t163653 = true := by
  dsimp only [t163653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189827_ok,t189828_ok,t189829_ok]
  decide +kernel
def t163652 : CertTree := (.conflictDup 1 3 5 7)
theorem t163652_ok : checkTreeNode 12 85 13 [1,6,10,0,5,4,12,2,0,8,3] [] [] t163652 = true := by
  decide +kernel
def t163651 : CertTree := (.conflictDup 0 3 3 5)
theorem t163651_ok : checkTreeNode 12 85 13 [1,6,10,12,5,4,0,2,0,8,3] [] [] t163651 = true := by
  decide +kernel
def t163650 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163650_ok : checkTreeNode 12 85 13 [1,6,10,0,5,4,0,2,0,8,3] [12] [] t163650 = true := by
  decide +kernel
def t126108 : CertTree := (.advance 7 9 t163654)
theorem t126108_ok : checkTreeNode 12 85 12 [1,6,0,0,5,4,0,2,10,8,3] [] [] t126108 = true := by
  dsimp only [t126108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163654_ok]
  decide +kernel
def t126107 : CertTree := (.branch false t163650 [(3,t163651),(6,t163652),(8,t163653)])
theorem t126107_ok : checkTreeNode 12 85 12 [1,6,10,0,5,4,0,2,0,8,3] [] [] t126107 = true := by
  dsimp only [t126107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163650_ok,t163651_ok,t163652_ok,t163653_ok]
  decide +kernel
def t126106 : CertTree := (.conflictDup 7 9 9 11)
theorem t126106_ok : checkTreeNode 12 85 12 [1,6,8,0,5,4,0,2,11,10,3] [] [] t126106 = true := by
  decide +kernel
def t126105 : CertTree := (.conflictDup 6 8 9 11)
theorem t126105_ok : checkTreeNode 12 85 12 [1,6,8,0,5,4,11,2,0,10,3] [] [] t126105 = true := by
  decide +kernel
def t126104 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t126104_ok : checkTreeNode 12 85 12 [1,6,8,11,5,4,0,2,0,10,3] [] [] t126104 = true := by
  decide +kernel
def t126103 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126103_ok : checkTreeNode 12 85 12 [1,6,8,0,5,4,0,2,0,10,3] [11] [] t126103 = true := by
  decide +kernel
def t126102 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t126102_ok : checkTreeNode 12 85 12 [1,7,0,5,0,4,10,2,11,6,3] [] [] t126102 = true := by
  decide +kernel
def t126101 : CertTree := (.conflictDup 3 5 5 8)
theorem t126101_ok : checkTreeNode 12 85 12 [1,7,0,5,11,4,10,2,0,6,3] [] [] t126101 = true := by
  decide +kernel
def t126100 : CertTree := (.conflictDup 2 4 5 8)
theorem t126100_ok : checkTreeNode 12 85 12 [1,7,11,5,0,4,10,2,0,6,3] [] [] t126100 = true := by
  decide +kernel
def t126099 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t126099_ok : checkTreeNode 12 85 12 [1,7,0,5,0,4,10,2,0,6,3] [11] [] t126099 = true := by
  decide +kernel
def t126098 : CertTree := (.conflictDup 3 6 7 10)
theorem t126098_ok : checkTreeNode 12 85 12 [1,7,0,5,10,4,0,2,11,6,3] [] [] t126098 = true := by
  decide +kernel
def t126097 : CertTree := (.conflictDup 3 5 5 7)
theorem t126097_ok : checkTreeNode 12 85 12 [1,7,0,5,10,4,11,2,0,6,3] [] [] t126097 = true := by
  decide +kernel
def t126096 : CertTree := (.conflictDup 0 3 3 6)
theorem t126096_ok : checkTreeNode 12 85 12 [1,7,11,5,10,4,0,2,0,6,3] [] [] t126096 = true := by
  decide +kernel
def t126095 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126095_ok : checkTreeNode 12 85 12 [1,7,0,5,10,4,0,2,0,6,3] [11] [] t126095 = true := by
  decide +kernel
def t126094 : CertTree := (.conflictDup 1 3 8 10)
theorem t126094_ok : checkTreeNode 12 85 12 [1,7,10,5,0,4,0,2,11,6,3] [] [] t126094 = true := by
  decide +kernel
def t126093 : CertTree := (.conflictDup 1 3 5 8)
theorem t126093_ok : checkTreeNode 12 85 12 [1,7,10,5,0,4,11,2,0,6,3] [] [] t126093 = true := by
  decide +kernel
def t126092 : CertTree := (.conflictDup 2 4 4 6)
theorem t126092_ok : checkTreeNode 12 85 12 [1,7,10,5,11,4,0,2,0,6,3] [] [] t126092 = true := by
  decide +kernel
def t126091 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t126091_ok : checkTreeNode 12 85 12 [1,7,10,5,0,4,0,2,0,6,3] [11] [] t126091 = true := by
  decide +kernel
def t89119 : CertTree := (.advance 9 11 t126108)
theorem t89119_ok : checkTreeNode 12 85 11 [1,6,0,0,5,4,0,2,10,8,3] [] [] t89119 = true := by
  dsimp only [t89119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126108_ok]
  decide +kernel
def t89118 : CertTree := (.dual 9997 [(526,p 0x5cb4a05a4e2d2612929134518828c2),(1579,p 0x99294091c318818c2),(2106,p 0x2108)] [])
theorem t89118_ok : checkTreeNode 12 85 11 [1,6,0,0,5,4,10,2,0,8,3] [] [] t89118 = true := by
  decide +kernel
def t89117 : CertTree := (.dual 9997 [(833,p 0x5cb4a0a92730939441c834618830c2),(1667,p 0x4a52)] [])
theorem t89117_ok : checkTreeNode 12 85 11 [1,6,0,10,5,4,0,2,0,8,3] [] [] t89117 = true := by
  decide +kernel
def t89116 : CertTree := (.advance 9 11 t126107)
theorem t89116_ok : checkTreeNode 12 85 11 [1,6,10,0,5,4,0,2,0,8,3] [] [] t89116 = true := by
  dsimp only [t89116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126107_ok]
  decide +kernel
def t89115 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t89115_ok : checkTreeNode 12 85 11 [1,6,0,0,5,4,0,2,0,8,3] [10] [] t89115 = true := by
  decide +kernel
def t89114 : CertTree := (.branch false t126103 [(3,t126104),(6,t126105),(8,t126106)])
theorem t89114_ok : checkTreeNode 12 85 11 [1,6,8,0,5,4,0,2,0,10,3] [] [] t89114 = true := by
  dsimp only [t89114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126103_ok,t126104_ok,t126105_ok,t126106_ok]
  decide +kernel
def t89113 : CertTree := (.dual 10 [(1,p 0xb96a48b520a92730939468c41852082902)] [])
theorem t89113_ok : checkTreeNode 12 85 11 [1,6,8,0,5,4,0,2,10,0,3] [] [] t89113 = true := by
  decide +kernel
def t89112 : CertTree := (.conflictDup 1 3 5 7)
theorem t89112_ok : checkTreeNode 12 85 11 [1,6,8,0,5,4,10,2,0,0,3] [] [] t89112 = true := by
  decide +kernel
def t89111 : CertTree := (.conflictDup 0 3 3 5)
theorem t89111_ok : checkTreeNode 12 85 11 [1,6,8,10,5,4,0,2,0,0,3] [] [] t89111 = true := by
  decide +kernel
def t89110 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t89110_ok : checkTreeNode 12 85 11 [1,6,8,0,5,4,0,2,0,0,3] [10] [] t89110 = true := by
  decide +kernel
def t89109 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2)] [])
theorem t89109_ok : checkTreeNode 12 85 11 [1,7,0,5,0,4,0,2,10,6,3] [] [] t89109 = true := by
  decide +kernel
def t89108 : CertTree := (.branch false t126099 [(2,t126100),(4,t126101),(8,t126102)])
theorem t89108_ok : checkTreeNode 12 85 11 [1,7,0,5,0,4,10,2,0,6,3] [] [] t89108 = true := by
  dsimp only [t89108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126099_ok,t126100_ok,t126101_ok,t126102_ok]
  decide +kernel
def t89107 : CertTree := (.branch false t126095 [(2,t126096),(6,t126097),(8,t126098)])
theorem t89107_ok : checkTreeNode 12 85 11 [1,7,0,5,10,4,0,2,0,6,3] [] [] t89107 = true := by
  dsimp only [t89107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126095_ok,t126096_ok,t126097_ok,t126098_ok]
  decide +kernel
def t89106 : CertTree := (.branch false t126091 [(4,t126092),(6,t126093),(8,t126094)])
theorem t89106_ok : checkTreeNode 12 85 11 [1,7,10,5,0,4,0,2,0,6,3] [] [] t89106 = true := by
  dsimp only [t89106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126091_ok,t126092_ok,t126093_ok,t126094_ok]
  decide +kernel
def t89105 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t89105_ok : checkTreeNode 12 85 11 [1,7,0,5,0,4,0,2,0,6,3] [10] [] t89105 = true := by
  decide +kernel
def t89104 : CertTree := (.conflictDup 3 6 8 10)
theorem t89104_ok : checkTreeNode 12 85 11 [1,6,0,5,9,4,0,2,10,8,3] [] [] t89104 = true := by
  decide +kernel
def t89103 : CertTree := (.conflictDup 3 5 5 7)
theorem t89103_ok : checkTreeNode 12 85 11 [1,6,0,5,9,4,10,2,0,8,3] [] [] t89103 = true := by
  decide +kernel
def t89102 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t89102_ok : checkTreeNode 12 85 11 [1,6,10,5,9,4,0,2,0,8,3] [] [] t89102 = true := by
  decide +kernel
def t89101 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t89101_ok : checkTreeNode 12 85 11 [1,6,0,5,9,4,0,2,0,8,3] [10] [] t89101 = true := by
  decide +kernel
def t53071 : CertTree := (.branch false t89115 [(2,t89116),(3,t89117),(6,t89118),(8,t89119)])
theorem t53071_ok : checkTreeNode 12 85 10 [1,6,0,0,5,4,0,2,0,8,3] [] [] t53071 = true := by
  dsimp only [t53071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89115_ok,t89116_ok,t89117_ok,t89118_ok,t89119_ok]
  decide +kernel
def t53070 : CertTree := (.branch false t89110 [(3,t89111),(6,t89112),(8,t89113),(9,t89114)])
theorem t53070_ok : checkTreeNode 12 85 10 [1,6,8,0,5,4,0,2,0,0,3] [] [] t53070 = true := by
  dsimp only [t53070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89110_ok,t89111_ok,t89112_ok,t89113_ok,t89114_ok]
  decide +kernel
def t53069 : CertTree := (.branch false t89105 [(2,t89106),(4,t89107),(6,t89108),(8,t89109)])
theorem t53069_ok : checkTreeNode 12 85 10 [1,7,0,5,0,4,0,2,0,6,3] [] [] t53069 = true := by
  dsimp only [t53069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89105_ok,t89106_ok,t89107_ok,t89108_ok,t89109_ok]
  decide +kernel
def t53068 : CertTree := (.conflictDup 7 9 9 11)
theorem t53068_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,0,2,9,8,3] [] [] t53068 = true := by
  decide +kernel
def t53067 : CertTree := (.conflictDup 6 8 9 11)
theorem t53067_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,9,2,0,8,3] [] [] t53067 = true := by
  decide +kernel
def t53066 : CertTree := (.branch false t89101 [(2,t89102),(6,t89103),(8,t89104)])
theorem t53066_ok : checkTreeNode 12 85 10 [1,6,0,5,9,4,0,2,0,8,3] [] [] t53066 = true := by
  dsimp only [t53066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89101_ok,t89102_ok,t89103_ok,t89104_ok]
  decide +kernel
def t53065 : CertTree := (.dual 8 [(1,p 0x172d282241cc3462902946),(1,p 0x992941120e61a2948)] [])
theorem t53065_ok : checkTreeNode 12 85 10 [1,6,9,5,0,4,0,2,0,8,3] [] [] t53065 = true := by
  decide +kernel
def t53064 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t53064_ok : checkTreeNode 12 85 10 [1,6,0,5,0,4,0,2,0,8,3] [9] [] t53064 = true := by
  decide +kernel
def t28159 : CertTree := (.advance 4 6 t53071)
theorem t28159_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,0,2,0,8,3] [] [] t28159 = true := by
  dsimp only [t28159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53071_ok]
  decide +kernel
def t28158 : CertTree := (.dual 9999 [(649,p 0x172d4916a41728e612729134618830c2),(130,p 0x172d4916a41320e610728d24318818c2),(195,p 0x2d4a1618c6),(1494,p 0xb52818c6)] [])
theorem t28158_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,0,2,8,0,3] [] [] t28158 = true := by
  decide +kernel
def t28157 : CertTree := (.dual 10000 [(149,p 0x175cb4a05a4e2d261292913c618830c2),(299,p 0x175cb4a05a4e2d2612929134518828c2),(149,p 0x175cb4a05a4e292612929134518828c2),(1194,p 0x2e992940b1c318818c2)] [])
theorem t28157_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,8,2,0,0,3] [] [] t28157 = true := by
  decide +kernel
def t28156 : CertTree := (.dual 10001 [(645,p 0x175cb4a0b92730939441c834618830c2),(323,p 0x5d72d282641cc2c418820c2),(322,p 0xba64a50)] [])
theorem t28156_ok : checkTreeNode 12 85 9 [1,6,0,8,5,4,0,2,0,0,3] [] [] t28156 = true := by
  decide +kernel
def t28155 : CertTree := (.advance 4 6 t53070)
theorem t28155_ok : checkTreeNode 12 85 9 [1,6,8,0,5,4,0,2,0,0,3] [] [] t28155 = true := by
  dsimp only [t28155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53070_ok]
  decide +kernel
def t28154 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t28154_ok : checkTreeNode 12 85 9 [1,6,0,0,5,4,0,2,0,0,3] [8] [] t28154 = true := by
  decide +kernel
def t28153 : CertTree := (.advance 9 11 t53069)
theorem t28153_ok : checkTreeNode 12 85 9 [1,7,0,5,0,4,0,2,0,6,3] [] [] t28153 = true := by
  dsimp only [t28153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53069_ok]
  decide +kernel
def t28152 : CertTree := (.branch false t53064 [(2,t53065),(4,t53066),(6,t53067),(8,t53068)])
theorem t28152_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,0,2,0,8,3] [] [] t28152 = true := by
  dsimp only [t28152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53064_ok,t53065_ok,t53066_ok,t53067_ok,t53068_ok]
  decide +kernel
def t28151 : CertTree := (.dual 9997 [(333,p 0x172d4916a4172ce626414834618830c2),(1000,p 0x172d4916a41320e61a314824418820c2),(667,p 0xa528294a)] [])
theorem t28151_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,0,2,8,0,3] [] [] t28151 = true := by
  decide +kernel
def t28150 : CertTree := (.dual 10000 [(588,p 0x175cb4a05a4e292622414834518828c2),(294,p 0x175cb4a04a4e252622314824418820c2),(589,p 0x174c94a0314a24318818c2),(1764,p 0x5294)] [])
theorem t28150_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,8,2,0,0,3] [] [] t28150 = true := by
  decide +kernel
def t28149 : CertTree := (.dual 10001 [(645,p 0x175cb4a0b92730939441c834618830c2),(323,p 0x5d72d282641cc2c418820c2),(322,p 0xba64a50)] [])
theorem t28149_ok : checkTreeNode 12 85 9 [1,6,0,5,8,4,0,2,0,0,3] [] [] t28149 = true := by
  decide +kernel
def t28148 : CertTree := (.dual 10001 [(1667,p 0x5d729282241cc3462902946),(833,p 0xba64a50448398314a)] [])
theorem t28148_ok : checkTreeNode 12 85 9 [1,6,8,5,0,4,0,2,0,0,3] [] [] t28148 = true := by
  decide +kernel
def t28147 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t28147_ok : checkTreeNode 12 85 9 [1,6,0,5,0,4,0,2,0,0,3] [8] [] t28147 = true := by
  decide +kernel
def t14228 : CertTree := (.dual 9998 [(769,p 0xb96941320e610728d1883122082),(769,p 0xb96941120e610728d14830e1882),(1154,p 0xa1082)] [])
theorem t14228_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,0,2,0,7,3] [] [] t14228 = true := by
  decide +kernel
def t14227 : CertTree := (.conflictDup 4 6 7 9)
theorem t14227_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,0,2,7,0,3] [] [] t14227 = true := by
  decide +kernel
def t14226 : CertTree := (.conflictDup 4 6 6 8)
theorem t14226_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,7,2,0,0,3] [] [] t14226 = true := by
  decide +kernel
def t14225 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t14225_ok : checkTreeNode 12 85 8 [1,0,6,7,5,4,0,2,0,0,3] [] [] t14225 = true := by
  decide +kernel
def t14224 : CertTree := (.dual 8 [(1,p 0x175cb4a0992730839468c41842082102),(2,p 0x5294)] [])
theorem t14224_ok : checkTreeNode 12 85 8 [1,7,6,0,5,4,0,2,0,0,3] [] [] t14224 = true := by
  decide +kernel
def t14223 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t14223_ok : checkTreeNode 12 85 8 [1,0,6,0,5,4,0,2,0,0,3] [7] [] t14223 = true := by
  decide +kernel
def t14222 : CertTree := (.branch false t28154 [(2,t28155),(3,t28156),(6,t28157),(8,t28158),(9,t28159)])
theorem t14222_ok : checkTreeNode 12 85 8 [1,6,0,0,5,4,0,2,0,0,3] [] [] t14222 = true := by
  dsimp only [t14222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28154_ok,t28155_ok,t28156_ok,t28157_ok,t28158_ok,t28159_ok]
  decide +kernel
def t14221 : CertTree := (.conflictDup 7 9 9 11)
theorem t14221_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,0,2,7,6,3] [] [] t14221 = true := by
  decide +kernel
def t14220 : CertTree := (.conflictDup 6 8 9 11)
theorem t14220_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,7,2,0,6,3] [] [] t14220 = true := by
  decide +kernel
def t14219 : CertTree := (.dual 9998 [(833,p 0xb96941724e610728839069a3082),(834,p 0x1325280a1082)] [])
theorem t14219_ok : checkTreeNode 12 85 8 [1,0,0,5,7,4,0,2,0,6,3] [] [] t14219 = true := by
  decide +kernel
def t14218 : CertTree := (.dual 10002 [(294,p 0xb9694172ce622414820a31a3082),(294,p 0xb96941320e61e314814a3122082),(883,p 0x5ca4a0890730d18a4122082)] [])
theorem t14218_ok : checkTreeNode 12 85 8 [1,0,7,5,0,4,0,2,0,6,3] [] [] t14218 = true := by
  decide +kernel
def t14217 : CertTree := (.advance 0 2 t28153)
theorem t14217_ok : checkTreeNode 12 85 8 [1,7,0,5,0,4,0,2,0,6,3] [] [] t14217 = true := by
  dsimp only [t14217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28153_ok]
  decide +kernel
def t14216 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t14216_ok : checkTreeNode 12 85 8 [1,0,0,5,0,4,0,2,0,6,3] [7] [] t14216 = true := by
  decide +kernel
def t14215 : CertTree := (.branch false t28147 [(2,t28148),(4,t28149),(6,t28150),(8,t28151),(9,t28152)])
theorem t14215_ok : checkTreeNode 12 85 8 [1,6,0,5,0,4,0,2,0,0,3] [] [] t14215 = true := by
  dsimp only [t14215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28147_ok,t28148_ok,t28149_ok,t28150_ok,t28151_ok,t28152_ok]
  decide +kernel
def t6526 : CertTree := (.conflictDup 4 6 9 11)
theorem t6526_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,0,2,0,6,3] [] [] t6526 = true := by
  decide +kernel
def t6525 : CertTree := (.dual 8 [(1,p 0x2e5a922d482649cc20e51a6922082),(1,p 0x2d4a0a1082)] [])
theorem t6525_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,0,2,6,0,3] [] [] t6525 = true := by
  decide +kernel
def t6524 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e25261e6962882),(1,p 0xbae5a5025271a5922082),(2,p 0x5d72d281a4922082),(3,p 0x172d291638e1882),(1,p 0x5a9410840a1082)] [])
theorem t6524_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,6,2,0,0,3] [] [] t6524 = true := by
  decide +kernel
def t6523 : CertTree := (.dual 9998 [(446,p 0x2eb9694172ce614728939069a3082),(268,p 0x2eb96941320e610728839069a3082),(1429,p 0x5c94a438a1082)] [])
theorem t6523_ok : checkTreeNode 12 85 7 [1,0,0,6,5,4,0,2,0,0,3] [] [] t6523 = true := by
  decide +kernel
def t6522 : CertTree := (.branch false t14223 [(1,t14224),(3,t14225),(6,t14226),(8,t14227),(9,t14228)])
theorem t6522_ok : checkTreeNode 12 85 7 [1,0,6,0,5,4,0,2,0,0,3] [] [] t6522 = true := by
  dsimp only [t6522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14223_ok,t14224_ok,t14225_ok,t14226_ok,t14227_ok,t14228_ok]
  decide +kernel
def t6521 : CertTree := (.advance 0 2 t14222)
theorem t6521_ok : checkTreeNode 12 85 7 [1,6,0,0,5,4,0,2,0,0,3] [] [] t6521 = true := by
  dsimp only [t6521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14222_ok]
  decide +kernel
def t6520 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc20e51e6962882),(1,p 0x5d72d282641cc1ce51a5922082),(2,p 0x5d72d282241cc1ce51a4922082),(3,p 0xb9694911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t6520_ok : checkTreeNode 12 85 7 [1,0,0,0,5,4,0,2,0,0,3] [6] [] t6520 = true := by
  decide +kernel
def t6519 : CertTree := (.branch false t14216 [(1,t14217),(2,t14218),(4,t14219),(6,t14220),(8,t14221)])
theorem t6519_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,0,2,0,6,3] [] [] t6519 = true := by
  dsimp only [t6519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14216_ok,t14217_ok,t14218_ok,t14219_ok,t14220_ok,t14221_ok]
  decide +kernel
def t6518 : CertTree := (.dual 10003 [(357,p 0x2e5a922d482e49cc4462905922082),(1072,p 0x2e5a922d482641cc3c62905922082),(357,p 0x529418a50a1082),(357,p 0x529414a50a1082)] [])
theorem t6518_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,0,2,6,0,3] [] [] t6518 = true := by
  decide +kernel
def t6517 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t6517_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,6,2,0,0,3] [] [] t6517 = true := by
  decide +kernel
def t6516 : CertTree := (.dual 9998 [(446,p 0x2eb9694172ce614728939069a3082),(268,p 0x2eb96941320e610728839069a3082),(1429,p 0x5c94a438a1082)] [])
theorem t6516_ok : checkTreeNode 12 85 7 [1,0,0,5,6,4,0,2,0,0,3] [] [] t6516 = true := by
  decide +kernel
def t6515 : CertTree := (.dual 10002 [(556,p 0x2eb96941324e622314818a3122082),(555,p 0x2eb96941320e61e314818a3122082),(556,p 0x175494a0890730d14a4122082)] [])
theorem t6515_ok : checkTreeNode 12 85 7 [1,0,6,5,0,4,0,2,0,0,3] [] [] t6515 = true := by
  decide +kernel
def t6514 : CertTree := (.advance 0 2 t14215)
theorem t6514_ok : checkTreeNode 12 85 7 [1,6,0,5,0,4,0,2,0,0,3] [] [] t6514 = true := by
  dsimp only [t6514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14215_ok]
  decide +kernel
def t6513 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc4472906962882),(1,p 0x5d72d282641cc3c62905922082),(2,p 0x5d72d282241cc3c62904922082),(3,p 0x172d292239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t6513_ok : checkTreeNode 12 85 7 [1,0,0,5,0,4,0,2,0,0,3] [6] [] t6513 = true := by
  decide +kernel
def t2454 : CertTree := (.dual 10002 [(833,p 0x5cb5245a904c939889a6922082),(834,p 0x5cb5245a9044839869a48e1882)] [])
theorem t2454_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,2,5,0,3] [] [] t2454 = true := by
  decide +kernel
def t2453 : CertTree := (.dual 10002 [(174,p 0x5d72d2816938b4989a289e3882),(283,p 0x5d72d2816938b49889e6922082),(608,p 0x5d729281293894988964922082),(87,p 0x5c94a459248e1882),(1022,p 0x16a50b10840a1082),(87,p 0x5a9410840a1082)] [])
theorem t2453_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,5,2,0,0,3] [] [] t2453 = true := by
  decide +kernel
def t2452 : CertTree := (.branch false t6520 [(1,t6521),(2,t6522),(3,t6523),(6,t6524),(8,t6525),(9,t6526)])
theorem t2452_ok : checkTreeNode 12 85 6 [1,0,0,0,5,4,0,2,0,0,3] [] [] t2452 = true := by
  dsimp only [t2452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6520_ok,t6521_ok,t6522_ok,t6523_ok,t6524_ok,t6525_ok,t6526_ok]
  decide +kernel
def t2451 : CertTree := (.branch false t6513 [(1,t6514),(2,t6515),(4,t6516),(6,t6517),(8,t6518),(9,t6519)])
theorem t2451_ok : checkTreeNode 12 85 6 [1,0,0,5,0,4,0,2,0,0,3] [] [] t2451 = true := by
  dsimp only [t2451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6513_ok,t6514_ok,t6515_ok,t6516_ok,t6517_ok,t6518_ok,t6519_ok]
  decide +kernel
end Pure12L85
