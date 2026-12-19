import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208145 : CertTree := (.conflictDup 3 6 6 8)
theorem t208145_ok : checkTreeNode 12 85 16 [1,2,0,9,10,4,8,15,5,6,7] [] [] t208145 = true := by
  decide +kernel
def t208144 : CertTree := (.conflictDup 0 3 8 11)
theorem t208144_ok : checkTreeNode 12 85 16 [1,2,15,9,10,4,8,0,5,6,7] [] [] t208144 = true := by
  decide +kernel
def t208143 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208143_ok : checkTreeNode 12 85 16 [1,2,0,9,10,4,8,0,5,6,7] [15] [] t208143 = true := by
  decide +kernel
def t201640 : CertTree := (.branch false t208143 [(2,t208144),(7,t208145)])
theorem t201640_ok : checkTreeNode 12 85 15 [1,2,0,9,10,4,8,0,5,6,7] [] [] t201640 = true := by
  dsimp only [t201640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208143_ok,t208144_ok,t208145_ok]
  decide +kernel
def t186592 : CertTree := (.advance 4 6 t201640)
theorem t186592_ok : checkTreeNode 12 85 14 [1,2,0,9,10,4,8,0,5,6,7] [] [] t186592 = true := by
  dsimp only [t186592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201640_ok]
  decide +kernel
def t157786 : CertTree := (.conflictDup 6 8 8 10)
theorem t157786_ok : checkTreeNode 12 85 13 [1,2,8,0,5,0,4,12,9,7,6] [] [] t157786 = true := by
  decide +kernel
def t157785 : CertTree := (.conflictDup 5 7 8 10)
theorem t157785_ok : checkTreeNode 12 85 13 [1,2,8,0,5,12,4,0,9,7,6] [] [] t157785 = true := by
  decide +kernel
def t157784 : CertTree := (.conflictDup 1 4 8 11)
theorem t157784_ok : checkTreeNode 12 85 13 [1,2,8,12,5,0,4,0,9,7,6] [] [] t157784 = true := by
  decide +kernel
def t157783 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t157783_ok : checkTreeNode 12 85 13 [1,2,8,0,5,0,4,0,9,7,6] [12] [] t157783 = true := by
  decide +kernel
def t157756 : CertTree := (.advance 9 11 t186592)
theorem t157756_ok : checkTreeNode 12 85 13 [1,2,0,9,10,4,8,0,5,6,7] [] [] t157756 = true := by
  dsimp only [t157756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186592_ok]
  decide +kernel
def t117913 : CertTree := (.branch false t157783 [(3,t157784),(5,t157785),(7,t157786)])
theorem t117913_ok : checkTreeNode 12 85 12 [1,2,8,0,5,0,4,0,9,7,6] [] [] t117913 = true := by
  dsimp only [t117913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157783_ok,t157784_ok,t157785_ok,t157786_ok]
  decide +kernel
def t117826 : CertTree := (.advance 5 7 t157756)
theorem t117826_ok : checkTreeNode 12 85 12 [1,2,0,9,10,4,8,0,5,6,7] [] [] t117826 = true := by
  dsimp only [t117826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157756_ok]
  decide +kernel
def t79858 : CertTree := (.dual 16 [(1,p 0x3c731458a41852082902),(4,p 0x3c63142908)] [])
theorem t79858_ok : checkTreeNode 12 85 11 [1,2,9,0,5,0,4,10,8,7,6] [] [] t79858 = true := by
  decide +kernel
def t79857 : CertTree := (.conflictDup 4 6 8 10)
theorem t79857_ok : checkTreeNode 12 85 11 [1,2,9,0,5,10,4,0,8,7,6] [] [] t79857 = true := by
  decide +kernel
def t79856 : CertTree := (.conflictDup 1 4 8 11)
theorem t79856_ok : checkTreeNode 12 85 11 [1,2,9,10,5,0,4,0,8,7,6] [] [] t79856 = true := by
  decide +kernel
def t79855 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t79855_ok : checkTreeNode 12 85 11 [1,2,9,0,5,0,4,0,8,7,6] [10] [] t79855 = true := by
  decide +kernel
def t79854 : CertTree := (.advance 0 3 t117913)
theorem t79854_ok : checkTreeNode 12 85 11 [1,2,8,0,5,0,4,0,9,7,6] [] [] t79854 = true := by
  dsimp only [t79854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117913_ok]
  decide +kernel
def t79853 : CertTree := (.conflictDup 6 8 9 11)
theorem t79853_ok : checkTreeNode 12 85 11 [1,2,9,0,5,0,4,10,7,8,6] [] [] t79853 = true := by
  decide +kernel
def t79852 : CertTree := (.conflictDup 5 7 9 11)
theorem t79852_ok : checkTreeNode 12 85 11 [1,2,9,0,5,10,4,0,7,8,6] [] [] t79852 = true := by
  decide +kernel
def t79851 : CertTree := (.conflictDup 1 4 8 11)
theorem t79851_ok : checkTreeNode 12 85 11 [1,2,9,10,5,0,4,0,7,8,6] [] [] t79851 = true := by
  decide +kernel
def t79850 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t79850_ok : checkTreeNode 12 85 11 [1,2,9,0,5,0,4,0,7,8,6] [10] [] t79850 = true := by
  decide +kernel
def t79520 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t79520_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,7,10,5,8,6] [] [] t79520 = true := by
  decide +kernel
def t79519 : CertTree := (.conflictDup 4 6 9 11)
theorem t79519_ok : checkTreeNode 12 85 11 [1,2,0,9,10,4,7,0,5,8,6] [] [] t79519 = true := by
  decide +kernel
def t79518 : CertTree := (.conflictDup 2 4 8 11)
theorem t79518_ok : checkTreeNode 12 85 11 [1,2,10,9,0,4,7,0,5,8,6] [] [] t79518 = true := by
  decide +kernel
def t79517 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79517_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,7,0,5,8,6] [10] [] t79517 = true := by
  decide +kernel
def t79516 : CertTree := (.conflictDup 6 8 8 11)
theorem t79516_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,8,10,5,6,7] [] [] t79516 = true := by
  decide +kernel
def t79515 : CertTree := (.advance 8 10 t117826)
theorem t79515_ok : checkTreeNode 12 85 11 [1,2,0,9,10,4,8,0,5,6,7] [] [] t79515 = true := by
  dsimp only [t79515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117826_ok]
  decide +kernel
def t79514 : CertTree := (.conflictDup 0 3 9 11)
theorem t79514_ok : checkTreeNode 12 85 11 [1,2,10,9,0,4,8,0,5,6,7] [] [] t79514 = true := by
  decide +kernel
def t79513 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79513_ok : checkTreeNode 12 85 11 [1,2,0,9,0,4,8,0,5,6,7] [10] [] t79513 = true := by
  decide +kernel
def t43979 : CertTree := (.conflictDup 6 8 9 11)
theorem t43979_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,4,9,8,7,6] [] [] t43979 = true := by
  decide +kernel
def t43978 : CertTree := (.conflictDup 5 7 9 11)
theorem t43978_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,4,0,8,7,6] [] [] t43978 = true := by
  decide +kernel
def t43977 : CertTree := (.dual 9 [(1,p 0x2e520e44831439882c518828c2)] [])
theorem t43977_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,4,0,8,7,6] [] [] t43977 = true := by
  decide +kernel
def t43976 : CertTree := (.branch false t79855 [(3,t79856),(5,t79857),(7,t79858)])
theorem t43976_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,4,0,8,7,6] [] [] t43976 = true := by
  dsimp only [t43976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79855_ok,t79856_ok,t79857_ok,t79858_ok]
  decide +kernel
def t43975 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43975_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,4,0,8,7,6] [9] [] t43975 = true := by
  decide +kernel
def t43974 : CertTree := (.advance 1 3 t79854)
theorem t43974_ok : checkTreeNode 12 85 10 [1,2,8,0,5,0,4,0,9,7,6] [] [] t43974 = true := by
  dsimp only [t43974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79854_ok]
  decide +kernel
def t43973 : CertTree := (.conflictDup 6 8 9 11)
theorem t43973_ok : checkTreeNode 12 85 10 [1,2,8,0,5,0,4,9,0,7,6] [] [] t43973 = true := by
  decide +kernel
def t43972 : CertTree := (.conflictDup 5 7 9 11)
theorem t43972_ok : checkTreeNode 12 85 10 [1,2,8,0,5,9,4,0,0,7,6] [] [] t43972 = true := by
  decide +kernel
def t43971 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t43971_ok : checkTreeNode 12 85 10 [1,2,8,9,5,0,4,0,0,7,6] [] [] t43971 = true := by
  decide +kernel
def t43970 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t43970_ok : checkTreeNode 12 85 10 [1,2,8,0,5,0,4,0,0,7,6] [9] [] t43970 = true := by
  decide +kernel
def t43969 : CertTree := (.dual 9999 [(333,p 0x992628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x78e628b1c318818c2)] [])
theorem t43969_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,4,9,7,8,6] [] [] t43969 = true := by
  decide +kernel
def t43968 : CertTree := (.conflictDup 4 6 9 11)
theorem t43968_ok : checkTreeNode 12 85 10 [1,2,0,0,5,9,4,0,7,8,6] [] [] t43968 = true := by
  decide +kernel
def t43967 : CertTree := (.conflictDup 3 5 9 11)
theorem t43967_ok : checkTreeNode 12 85 10 [1,2,0,9,5,0,4,0,7,8,6] [] [] t43967 = true := by
  decide +kernel
def t43966 : CertTree := (.branch false t79850 [(3,t79851),(5,t79852),(7,t79853)])
theorem t43966_ok : checkTreeNode 12 85 10 [1,2,9,0,5,0,4,0,7,8,6] [] [] t43966 = true := by
  dsimp only [t43966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79850_ok,t79851_ok,t79852_ok,t79853_ok]
  decide +kernel
def t43965 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43965_ok : checkTreeNode 12 85 10 [1,2,0,0,5,0,4,0,7,8,6] [9] [] t43965 = true := by
  decide +kernel
def t43629 : CertTree := (.dual 10002 [(833,p 0x1324e61e314824418820c2),(834,p 0x1120e61e314824418820c2)] [])
theorem t43629_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,9,5,7,6] [] [] t43629 = true := by
  decide +kernel
def t43628 : CertTree := (.conflictDup 5 7 9 11)
theorem t43628_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,9,0,5,7,6] [] [] t43628 = true := by
  decide +kernel
def t43627 : CertTree := (.conflictDup 4 6 9 11)
theorem t43627_ok : checkTreeNode 12 85 10 [1,2,0,8,9,4,0,0,5,7,6] [] [] t43627 = true := by
  decide +kernel
def t43626 : CertTree := (.conflictDup 0 3 8 10)
theorem t43626_ok : checkTreeNode 12 85 10 [1,2,9,8,0,4,0,0,5,7,6] [] [] t43626 = true := by
  decide +kernel
def t43625 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43625_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,0,5,7,6] [9] [] t43625 = true := by
  decide +kernel
def t43624 : CertTree := (.conflictDup 7 9 9 11)
theorem t43624_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,7,9,5,8,6] [] [] t43624 = true := by
  decide +kernel
def t43623 : CertTree := (.conflictDup 4 6 8 10)
theorem t43623_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,7,0,5,8,6] [] [] t43623 = true := by
  decide +kernel
def t43622 : CertTree := (.branch false t79517 [(2,t79518),(4,t79519),(7,t79520)])
theorem t43622_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,7,0,5,8,6] [] [] t43622 = true := by
  dsimp only [t43622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79517_ok,t79518_ok,t79519_ok,t79520_ok]
  decide +kernel
def t43621 : CertTree := (.conflictDup 1 3 5 7)
theorem t43621_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,7,0,5,8,6] [] [] t43621 = true := by
  decide +kernel
def t43620 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t43620_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,7,0,5,8,6] [9] [] t43620 = true := by
  decide +kernel
def t43619 : CertTree := (.conflictDup 7 9 9 11)
theorem t43619_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,0,9,5,8,6] [] [] t43619 = true := by
  decide +kernel
def t43618 : CertTree := (.conflictDup 5 7 8 10)
theorem t43618_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,9,0,5,8,6] [] [] t43618 = true := by
  decide +kernel
def t43617 : CertTree := (.dual 10002 [(741,p 0x2ea94730939439c834618830c2),(370,p 0x133c739839ca1c318818c2)] [])
theorem t43617_ok : checkTreeNode 12 85 10 [1,2,0,9,7,4,0,0,5,8,6] [] [] t43617 = true := by
  decide +kernel
def t43616 : CertTree := (.conflictDup 1 3 4 6)
theorem t43616_ok : checkTreeNode 12 85 10 [1,2,9,0,7,4,0,0,5,8,6] [] [] t43616 = true := by
  decide +kernel
def t43615 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t43615_ok : checkTreeNode 12 85 10 [1,2,0,0,7,4,0,0,5,8,6] [9] [] t43615 = true := by
  decide +kernel
def t43614 : CertTree := (.conflictDup 7 9 9 11)
theorem t43614_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,9,5,8,6] [] [] t43614 = true := by
  decide +kernel
def t43613 : CertTree := (.conflictDup 5 7 8 10)
theorem t43613_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,9,0,5,8,6] [] [] t43613 = true := by
  decide +kernel
def t43612 : CertTree := (.conflictDup 4 6 8 10)
theorem t43612_ok : checkTreeNode 12 85 10 [1,2,0,7,9,4,0,0,5,8,6] [] [] t43612 = true := by
  decide +kernel
def t43611 : CertTree := (.conflictDup 0 4 8 11)
theorem t43611_ok : checkTreeNode 12 85 10 [1,2,9,7,0,4,0,0,5,8,6] [] [] t43611 = true := by
  decide +kernel
def t43610 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43610_ok : checkTreeNode 12 85 10 [1,2,0,7,0,4,0,0,5,8,6] [9] [] t43610 = true := by
  decide +kernel
def t43609 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t43609_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,8,9,5,6,7] [] [] t43609 = true := by
  decide +kernel
def t43608 : CertTree := (.conflictDup 4 6 9 11)
theorem t43608_ok : checkTreeNode 12 85 10 [1,2,0,0,9,4,8,0,5,6,7] [] [] t43608 = true := by
  decide +kernel
def t43607 : CertTree := (.branch false t79513 [(2,t79514),(4,t79515),(7,t79516)])
theorem t43607_ok : checkTreeNode 12 85 10 [1,2,0,9,0,4,8,0,5,6,7] [] [] t43607 = true := by
  dsimp only [t43607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79513_ok,t79514_ok,t79515_ok,t79516_ok]
  decide +kernel
def t43606 : CertTree := (.conflictDup 1 3 8 10)
theorem t43606_ok : checkTreeNode 12 85 10 [1,2,9,0,0,4,8,0,5,6,7] [] [] t43606 = true := by
  decide +kernel
def t43605 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t43605_ok : checkTreeNode 12 85 10 [1,2,0,0,0,4,8,0,5,6,7] [9] [] t43605 = true := by
  decide +kernel
def t43604 : CertTree := (.dual 42 [(2,p 0x1728e622414834618830c2),(2,p 0x1320e61e314824418820c2),(1,p 0x1120e61a314824418820c2)] [])
theorem t43604_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,9,5,6,7] [] [] t43604 = true := by
  decide +kernel
def t43603 : CertTree := (.conflictDup 5 7 9 11)
theorem t43603_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,9,0,5,6,7] [] [] t43603 = true := by
  decide +kernel
def t43602 : CertTree := (.conflictDup 4 6 9 11)
theorem t43602_ok : checkTreeNode 12 85 10 [1,2,0,8,9,4,0,0,5,6,7] [] [] t43602 = true := by
  decide +kernel
def t43601 : CertTree := (.conflictDup 1 3 8 10)
theorem t43601_ok : checkTreeNode 12 85 10 [1,2,9,8,0,4,0,0,5,6,7] [] [] t43601 = true := by
  decide +kernel
def t43600 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43600_ok : checkTreeNode 12 85 10 [1,2,0,8,0,4,0,0,5,6,7] [9] [] t43600 = true := by
  decide +kernel
def t22208 : CertTree := (.branch false t43975 [(2,t43976),(3,t43977),(5,t43978),(7,t43979)])
theorem t22208_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,4,0,8,7,6] [] [] t22208 = true := by
  dsimp only [t22208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43975_ok,t43976_ok,t43977_ok,t43978_ok,t43979_ok]
  decide +kernel
def t22207 : CertTree := (.dual 10003 [(323,p 0xb96940b49c990628f34518828c2),(645,p 0xb96940b49c990628f2c518828c2),(322,p 0x25291e318a1c318818c2)] [])
theorem t22207_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,4,8,0,7,6] [] [] t22207 = true := by
  decide +kernel
def t22206 : CertTree := (.conflictDup 4 6 9 11)
theorem t22206_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,4,0,0,7,6] [] [] t22206 = true := by
  decide +kernel
def t22205 : CertTree := (.conflictDup 3 5 9 11)
theorem t22205_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,4,0,0,7,6] [] [] t22205 = true := by
  decide +kernel
def t22204 : CertTree := (.branch false t43970 [(3,t43971),(5,t43972),(7,t43973),(8,t43974)])
theorem t22204_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,4,0,0,7,6] [] [] t22204 = true := by
  dsimp only [t22204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43970_ok,t43971_ok,t43972_ok,t43973_ok,t43974_ok]
  decide +kernel
def t22203 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t22203_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,4,0,0,7,6] [8] [] t22203 = true := by
  decide +kernel
def t22202 : CertTree := (.branch false t43965 [(2,t43966),(3,t43967),(5,t43968),(7,t43969)])
theorem t22202_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,4,0,7,8,6] [] [] t22202 = true := by
  dsimp only [t22202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43965_ok,t43966_ok,t43967_ok,t43968_ok,t43969_ok]
  decide +kernel
def t22201 : CertTree := (.dual 33 [(2,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0x172d4916a40b51c890628d2c518828c2),(2,p 0x5cb52478c628b1c318818c2)] [])
theorem t22201_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,4,8,7,0,6] [] [] t22201 = true := by
  decide +kernel
def t22200 : CertTree := (.dual 9999 [(476,p 0x172d492e5a0e2d061482913c718838c2),(476,p 0x5cb524990838b1c318818c2),(477,p 0x5cb524890838b1c318818c2)] [])
theorem t22200_ok : checkTreeNode 12 85 9 [1,2,0,0,5,8,4,0,7,0,6] [] [] t22200 = true := by
  decide +kernel
def t22199 : CertTree := (.dual 9999 [(833,p 0x172d492e520e4c831439882c518828c2),(278,p 0x172d492a4a0e44731439882c518828c2),(556,p 0xa528318c)] [])
theorem t22199_ok : checkTreeNode 12 85 9 [1,2,0,8,5,0,4,0,7,0,6] [] [] t22199 = true := by
  decide +kernel
def t22198 : CertTree := (.dual 10000 [(833,p 0x172d49264a0e3c731458a41842082102),(1667,p 0x5cb524992838f1cc5162106)] [])
theorem t22198_ok : checkTreeNode 12 85 9 [1,2,8,0,5,0,4,0,7,0,6] [] [] t22198 = true := by
  decide +kernel
def t22197 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t22197_ok : checkTreeNode 12 85 9 [1,2,0,0,5,0,4,0,7,0,6] [8] [] t22197 = true := by
  decide +kernel
def t22010 : CertTree := (.conflictDup 7 9 9 11)
theorem t22010_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,8,5,7,6] [] [] t22010 = true := by
  decide +kernel
def t22009 : CertTree := (.conflictDup 5 7 8 10)
theorem t22009_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,8,0,5,7,6] [] [] t22009 = true := by
  decide +kernel
def t22008 : CertTree := (.conflictDup 4 6 8 10)
theorem t22008_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,0,0,5,7,6] [] [] t22008 = true := by
  decide +kernel
def t22007 : CertTree := (.branch false t43625 [(2,t43626),(4,t43627),(6,t43628),(7,t43629)])
theorem t22007_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,0,0,5,7,6] [] [] t22007 = true := by
  dsimp only [t22007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43625_ok,t43626_ok,t43627_ok,t43628_ok,t43629_ok]
  decide +kernel
def t22006 : CertTree := (.dual 10002 [(1429,p 0x5d120e61e68841842082102),(1428,p 0x44f1ce61a2108)] [])
theorem t22006_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,0,0,5,7,6] [] [] t22006 = true := by
  decide +kernel
def t22005 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t22005_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,0,5,7,6] [8] [] t22005 = true := by
  decide +kernel
def t22004 : CertTree := (.branch false t43620 [(2,t43621),(3,t43622),(4,t43623),(7,t43624)])
theorem t22004_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,7,0,5,8,6] [] [] t22004 = true := by
  dsimp only [t22004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43620_ok,t43621_ok,t43622_ok,t43623_ok,t43624_ok]
  decide +kernel
def t22003 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t22003_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,7,8,5,0,6] [] [] t22003 = true := by
  decide +kernel
def t22002 : CertTree := (.dual 10003 [(208,p 0x172d492e5a0e290612828f34618830c2),(209,p 0x172d492e520e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t22002_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,7,0,5,0,6] [] [] t22002 = true := by
  decide +kernel
def t22001 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t22001_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,7,0,5,0,6] [] [] t22001 = true := by
  decide +kernel
def t22000 : CertTree := (.conflictDup 0 3 5 7)
theorem t22000_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,7,0,5,0,6] [] [] t22000 = true := by
  decide +kernel
def t21999 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t21999_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,7,0,5,0,6] [8] [] t21999 = true := by
  decide +kernel
def t21998 : CertTree := (.branch false t43615 [(2,t43616),(3,t43617),(6,t43618),(7,t43619)])
theorem t21998_ok : checkTreeNode 12 85 9 [1,2,0,0,7,4,0,0,5,8,6] [] [] t21998 = true := by
  dsimp only [t21998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43615_ok,t43616_ok,t43617_ok,t43618_ok,t43619_ok]
  decide +kernel
def t21997 : CertTree := (.dual 10003 [(667,p 0x172d4916a41728e612728f34618830c2),(333,p 0xb96a48a52088e730b1c318818c2),(333,p 0x1729490e738b1c318818c2)] [])
theorem t21997_ok : checkTreeNode 12 85 9 [1,2,0,0,7,4,0,8,5,0,6] [] [] t21997 = true := by
  decide +kernel
def t21996 : CertTree := (.dual 10003 [(208,p 0x172d492e5a0e290612828f34618830c2),(209,p 0x172d492e520e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t21996_ok : checkTreeNode 12 85 9 [1,2,0,0,7,4,8,0,5,0,6] [] [] t21996 = true := by
  decide +kernel
def t21995 : CertTree := (.dual 9997 [(833,p 0x172d492ea92730939439c834618830c2),(834,p 0x2d4a2239ce)] [])
theorem t21995_ok : checkTreeNode 12 85 9 [1,2,0,8,7,4,0,0,5,0,6] [] [] t21995 = true := by
  decide +kernel
def t21994 : CertTree := (.conflictDup 0 3 4 6)
theorem t21994_ok : checkTreeNode 12 85 9 [1,2,8,0,7,4,0,0,5,0,6] [] [] t21994 = true := by
  decide +kernel
def t21993 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t21993_ok : checkTreeNode 12 85 9 [1,2,0,0,7,4,0,0,5,0,6] [8] [] t21993 = true := by
  decide +kernel
def t21992 : CertTree := (.branch false t43610 [(2,t43611),(4,t43612),(6,t43613),(7,t43614)])
theorem t21992_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,0,5,8,6] [] [] t21992 = true := by
  dsimp only [t21992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43610_ok,t43611_ok,t43612_ok,t43613_ok,t43614_ok]
  decide +kernel
def t21991 : CertTree := (.dual 40 [(1,p 0x172d4916a4172ce626494834618830c2),(4,p 0x172d4916a41320e61e31482c418820c2)] [])
theorem t21991_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,8,5,0,6] [] [] t21991 = true := by
  decide +kernel
def t21990 : CertTree := (.dual 6 [(1,p 0x172d492a4a0e21061e394824418820c2)] [])
theorem t21990_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,8,0,5,0,6] [] [] t21990 = true := by
  decide +kernel
def t21989 : CertTree := (.dual 21 [(1,p 0x172d492eb94730939441c834618830c2),(1,p 0x172d492e990730739439c82c518828c2)] [])
theorem t21989_ok : checkTreeNode 12 85 9 [1,2,0,7,8,4,0,0,5,0,6] [] [] t21989 = true := by
  decide +kernel
def t21988 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t21988_ok : checkTreeNode 12 85 9 [1,2,8,7,0,4,0,0,5,0,6] [] [] t21988 = true := by
  decide +kernel
def t21987 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t21987_ok : checkTreeNode 12 85 9 [1,2,0,7,0,4,0,0,5,0,6] [8] [] t21987 = true := by
  decide +kernel
def t21986 : CertTree := (.conflictDup 7 9 9 11)
theorem t21986_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,8,5,6,7] [] [] t21986 = true := by
  decide +kernel
def t21985 : CertTree := (.branch false t43605 [(2,t43606),(3,t43607),(4,t43608),(7,t43609)])
theorem t21985_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,8,0,5,6,7] [] [] t21985 = true := by
  dsimp only [t21985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43605_ok,t43606_ok,t43607_ok,t43608_ok,t43609_ok]
  decide +kernel
def t21984 : CertTree := (.dual 10003 [(667,p 0x5d728e612728f34618830c2),(666,p 0x2678e730b1c318818c2)] [])
theorem t21984_ok : checkTreeNode 12 85 9 [1,2,0,0,8,4,0,0,5,6,7] [] [] t21984 = true := by
  decide +kernel
def t21983 : CertTree := (.branch false t43600 [(2,t43601),(4,t43602),(6,t43603),(7,t43604)])
theorem t21983_ok : checkTreeNode 12 85 9 [1,2,0,8,0,4,0,0,5,6,7] [] [] t21983 = true := by
  dsimp only [t21983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43600_ok,t43601_ok,t43602_ok,t43603_ok,t43604_ok]
  decide +kernel
def t21982 : CertTree := (.conflictDup 0 3 8 10)
theorem t21982_ok : checkTreeNode 12 85 9 [1,2,8,0,0,4,0,0,5,6,7] [] [] t21982 = true := by
  decide +kernel
def t21981 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t21981_ok : checkTreeNode 12 85 9 [1,2,0,0,0,4,0,0,5,6,7] [8] [] t21981 = true := by
  decide +kernel
def t10734 : CertTree := (.branch false t22203 [(2,t22204),(3,t22205),(5,t22206),(7,t22207),(8,t22208)])
theorem t10734_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,4,0,0,7,6] [] [] t10734 = true := by
  dsimp only [t10734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22203_ok,t22204_ok,t22205_ok,t22206_ok,t22207_ok,t22208_ok]
  decide +kernel
def t10733 : CertTree := (.branch false t22197 [(2,t22198),(3,t22199),(5,t22200),(7,t22201),(9,t22202)])
theorem t10733_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,4,0,7,0,6] [] [] t10733 = true := by
  dsimp only [t10733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22197_ok,t22198_ok,t22199_ok,t22200_ok,t22201_ok,t22202_ok]
  decide +kernel
def t10732 : CertTree := (.dual 33 [(3,p 0x2eb96940b49c990628f34518828c2),(1,p 0x5d525281e318a1c318818c2)] [])
theorem t10732_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,4,7,0,0,6] [] [] t10732 = true := by
  decide +kernel
def t10731 : CertTree := (.dual 9999 [(476,p 0x2ebae5a0e2d061482913c718838c2),(476,p 0xbae990838b1c318818c2),(477,p 0xbae890838b1c318818c2)] [])
theorem t10731_ok : checkTreeNode 12 85 8 [1,2,0,0,5,7,4,0,0,0,6] [] [] t10731 = true := by
  decide +kernel
def t10730 : CertTree := (.dual 9 [(1,p 0x2ebae520e44831439882c518828c2),(1,p 0x5494a4318c)] [])
theorem t10730_ok : checkTreeNode 12 85 8 [1,2,0,7,5,0,4,0,0,0,6] [] [] t10730 = true := by
  decide +kernel
def t10729 : CertTree := (.dual 9 [(1,p 0x2ebaa4a0e44831468a41852082902),(1,p 0x174c8420318c),(1,p 0x154c8420318c),(1,p 0x2a4a52)] [])
theorem t10729_ok : checkTreeNode 12 85 8 [1,2,7,0,5,0,4,0,0,0,6] [] [] t10729 = true := by
  decide +kernel
def t10728 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t10728_ok : checkTreeNode 12 85 8 [1,2,0,0,5,0,4,0,0,0,6] [7] [] t10728 = true := by
  decide +kernel
def t10643 : CertTree := (.branch false t22005 [(2,t22006),(3,t22007),(4,t22008),(6,t22009),(7,t22010)])
theorem t10643_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,0,5,7,6] [] [] t10643 = true := by
  dsimp only [t10643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22005_ok,t22006_ok,t22007_ok,t22008_ok,t22009_ok,t22010_ok]
  decide +kernel
def t10642 : CertTree := (.dual 20 [(1,p 0x2e5a922d482649cc44d2c418820c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(1,p 0x2e5a922d482641cc3cd24418820c2),(2,p 0xa528294a)] [])
theorem t10642_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,7,5,0,6] [] [] t10642 = true := by
  decide +kernel
def t10641 : CertTree := (.branch false t21999 [(2,t22000),(3,t22001),(4,t22002),(7,t22003),(9,t22004)])
theorem t10641_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,7,0,5,0,6] [] [] t10641 = true := by
  dsimp only [t10641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21999_ok,t22000_ok,t22001_ok,t22002_ok,t22003_ok,t22004_ok]
  decide +kernel
def t10640 : CertTree := (.branch false t21993 [(2,t21994),(3,t21995),(6,t21996),(7,t21997),(9,t21998)])
theorem t10640_ok : checkTreeNode 12 85 8 [1,2,0,0,7,4,0,0,5,0,6] [] [] t10640 = true := by
  dsimp only [t10640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21993_ok,t21994_ok,t21995_ok,t21996_ok,t21997_ok,t21998_ok]
  decide +kernel
def t10639 : CertTree := (.branch false t21987 [(2,t21988),(4,t21989),(6,t21990),(7,t21991),(9,t21992)])
theorem t10639_ok : checkTreeNode 12 85 8 [1,2,0,7,0,4,0,0,5,0,6] [] [] t10639 = true := by
  dsimp only [t10639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21987_ok,t21988_ok,t21989_ok,t21990_ok,t21991_ok,t21992_ok]
  decide +kernel
def t10638 : CertTree := (.dual 10002 [(146,p 0x2e5a925d324e62678e41862083102),(391,p 0x2e5a925d324e61e68a41842082102),(146,p 0x2e5a9255324e61e68841842082102),(390,p 0x2e5a9255320e61e68841842082102),(244,p 0x172d492678e730f34420c2104),(781,p 0x2e5a924cf1ce61a2108)] [])
theorem t10638_ok : checkTreeNode 12 85 8 [1,2,7,0,0,4,0,0,5,0,6] [] [] t10638 = true := by
  decide +kernel
def t10637 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t10637_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,0,5,0,6] [7] [] t10637 = true := by
  decide +kernel
def t10636 : CertTree := (.branch false t21981 [(2,t21982),(3,t21983),(4,t21984),(6,t21985),(7,t21986)])
theorem t10636_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,0,5,6,7] [] [] t10636 = true := by
  dsimp only [t10636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21981_ok,t21982_ok,t21983_ok,t21984_ok,t21985_ok,t21986_ok]
  decide +kernel
def t10635 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e49cc44f34518828c2),(1,p 0x5cb5a85ad22d682641cc3cd2c418820c2),(2,p 0x5cb5a85ad22d682241cc3cd24418820c2),(3,p 0x2e5ad42d692239cc34b1c318818c2),(1,p 0x2e5ad41ce7162108),(15,p 0x5ad6)] [])
theorem t10635_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,7,5,6,0] [] [] t10635 = true := by
  decide +kernel
def t10634 : CertTree := (.conflictDup 5 7 8 10)
theorem t10634_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,7,0,5,6,0] [] [] t10634 = true := by
  decide +kernel
def t10633 : CertTree := (.conflictDup 4 6 8 10)
theorem t10633_ok : checkTreeNode 12 85 8 [1,2,0,0,7,4,0,0,5,6,0] [] [] t10633 = true := by
  decide +kernel
def t10632 : CertTree := (.dual 9999 [(217,p 0x5cb5a85ad25d728e622394834618830c2),(218,p 0x5cb5a85ad25d524e622394834518828c2),(435,p 0x5cb5a85ad25d320e61e394824418820c2),(434,p 0x5cb5a85ad255120e61e314824418820c2)] [])
theorem t10632_ok : checkTreeNode 12 85 8 [1,2,0,7,0,4,0,0,5,6,0] [] [] t10632 = true := by
  decide +kernel
def t10631 : CertTree := (.dual 10001 [(127,p 0x5cb5a85ad25d72ce62a98e41872083902),(126,p 0x5cb5a85ad25d72ce62678c41862083102),(253,p 0x5cb5a85ad25d320e61e68a41842082102),(633,p 0x5cb5a85ad25d120e61e68841842082102),(507,p 0x5cb5a85ad244f1ce61a2108),(3417,p 0x5ad6)] [])
theorem t10631_ok : checkTreeNode 12 85 8 [1,2,7,0,0,4,0,0,5,6,0] [] [] t10631 = true := by
  decide +kernel
def t10630 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4bae49cc44f34518828c2),(1,p 0xb96b50b5a4ba641cc3cd2c418820c2),(2,p 0xb96b50b5a4ba241cc3cd24418820c2),(3,p 0xb96b50b5a48a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t10630_ok : checkTreeNode 12 85 8 [1,2,0,0,0,4,0,0,5,6,0] [7] [] t10630 = true := by
  decide +kernel
def t4387 : CertTree := (.branch false t10728 [(2,t10729),(3,t10730),(5,t10731),(7,t10732),(8,t10733),(9,t10734)])
theorem t4387_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,4,0,0,0,6] [] [] t4387 = true := by
  dsimp only [t4387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10728_ok,t10729_ok,t10730_ok,t10731_ok,t10732_ok,t10733_ok,t10734_ok]
  decide +kernel
def t4386 : CertTree := (.dual 10000 [(833,p 0xb96b5175ca41c890628f2c518828c2),(834,p 0xb96b5174c841c78e628b1c318818c2)] [])
theorem t4386_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,4,0,0,6,0] [] [] t4386 = true := by
  decide +kernel
def t4385 : CertTree := (.dual 10000 [(714,p 0xbae5a925cb41c990628f34518828c2),(715,p 0xbae5a924c841c78e628b24318818c2),(1428,p 0x2e5294)] [])
theorem t4385_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,4,0,6,0,0] [] [] t4385 = true := by
  decide +kernel
def t4384 : CertTree := (.dual 10000 [(833,p 0xbaeb96940a49c890628d2c518828c2),(417,p 0xbaeb96940a49c890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t4384_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,4,6,0,0,0] [] [] t4384 = true := by
  decide +kernel
def t4383 : CertTree := (.dual 10000 [(294,p 0xbaebae5a0e2d061282913c718838c2),(784,p 0x5d75d5250710830d24418820c2),(197,p 0x5d75d321071083091c318818c2),(98,p 0xbaea9084091c318818c2),(490,p 0xbaa4a52),(1568,p 0x2e5294)] [])
theorem t4383_ok : checkTreeNode 12 85 7 [1,2,0,0,5,6,4,0,0,0,0] [] [] t4383 = true := by
  decide +kernel
def t4382 : CertTree := (.dual 8 [(1,p 0xbaebae520e44731439882c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t4382_ok : checkTreeNode 12 85 7 [1,2,0,6,5,0,4,0,0,0,0] [] [] t4382 = true := by
  decide +kernel
def t4381 : CertTree := (.dual 9999 [(588,p 0xbaebae5a0e4c831478c41852082902),(294,p 0xbaebaa4a0e3c731458a41852082902),(883,p 0xbaeaa2420e3c63142108),(294,p 0xbae99084063182108),(294,p 0xbaa4a52),(294,p 0x2e5294)] [])
theorem t4381_ok : checkTreeNode 12 85 7 [1,2,6,0,5,0,4,0,0,0,0] [] [] t4381 = true := by
  decide +kernel
def t4380 : CertTree := (.dual 48 [(2,p 0x175d75cb41c990628f34518828c2),(1,p 0x175d75c941c88e628d2c418820c2),(2,p 0x175d75c841c88e628d24418820c2),(3,p 0x175d744841c78c628b1c318818c2),(1,p 0x172d4a1084063182108),(15,p 0x5ad6)] [])
theorem t4380_ok : checkTreeNode 12 85 7 [1,2,0,0,5,0,4,0,0,0,0] [6] [] t4380 = true := by
  decide +kernel
def t4363 : CertTree := (.branch false t10637 [(2,t10638),(3,t10639),(4,t10640),(6,t10641),(7,t10642),(9,t10643)])
theorem t4363_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,0,5,0,6] [] [] t4363 = true := by
  dsimp only [t4363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10637_ok,t10638_ok,t10639_ok,t10640_ok,t10641_ok,t10642_ok,t10643_ok]
  decide +kernel
def t4362 : CertTree := (.branch false t10630 [(2,t10631),(3,t10632),(4,t10633),(6,t10634),(7,t10635),(10,t10636)])
theorem t4362_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,0,5,6,0] [] [] t4362 = true := by
  dsimp only [t4362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10630_ok,t10631_ok,t10632_ok,t10633_ok,t10634_ok,t10635_ok,t10636_ok]
  decide +kernel
def t4361 : CertTree := (.dual 9999 [(435,p 0xbae5a922d482a49cc44d34618828c2),(869,p 0xbae5a922d482641cc44d24418820c2),(1739,p 0x2e5294)] [])
theorem t4361_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,6,5,0,0] [] [] t4361 = true := by
  decide +kernel
def t4360 : CertTree := (.dual 10000 [(294,p 0xbae5a925cb41c5a0c4d13c718838c2),(784,p 0xbae5a9254941c420c3cd24418820c2),(197,p 0xbae5a924c841c420c3c91c318818c2),(98,p 0x175ca52442103491c318818c2),(2058,p 0x2e5294)] [])
theorem t4360_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,6,0,5,0,0] [] [] t4360 = true := by
  decide +kernel
def t4359 : CertTree := (.dual 10003 [(667,p 0xbae5a925d728e612728f34618830c2),(666,p 0x5d729492678e730b1c318818c2),(2000,p 0x2e5294)] [])
theorem t4359_ok : checkTreeNode 12 85 7 [1,2,0,0,6,4,0,0,5,0,0] [] [] t4359 = true := by
  decide +kernel
def t4358 : CertTree := (.dual 9997 [(169,p 0xbae5a925d728e626414834618830c2),(113,p 0xbae5a925d524e61e394834618830c2),(509,p 0xbae5a925d320e61e39482c418820c2),(508,p 0xbae5a9255320e61e314824418820c2),(2091,p 0x2e5294)] [])
theorem t4358_ok : checkTreeNode 12 85 7 [1,2,0,6,0,4,0,0,5,0,0] [] [] t4358 = true := by
  decide +kernel
def t4357 : CertTree := (.dual 10002 [(286,p 0xbae5a925d724e62278c41852082902),(857,p 0xbae5a925d320e61e68a41842082102),(857,p 0xbae529244f1ce61a2108)] [])
theorem t4357_ok : checkTreeNode 12 85 7 [1,2,6,0,0,4,0,0,5,0,0] [] [] t4357 = true := by
  decide +kernel
def t4356 : CertTree := (.dual 48 [(2,p 0x175cb524bae49cc44f34518828c2),(1,p 0x175cb524ba641cc3cd2c418820c2),(2,p 0x175cb524ba241cc3cd24418820c2),(3,p 0x175cb5248a239cc34b1c318818c2),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t4356_ok : checkTreeNode 12 85 7 [1,2,0,0,0,4,0,0,5,0,0] [6] [] t4356 = true := by
  decide +kernel
def t1532 : CertTree := (.branch false t4380 [(2,t4381),(3,t4382),(5,t4383),(7,t4384),(8,t4385),(9,t4386),(10,t4387)])
theorem t1532_ok : checkTreeNode 12 85 6 [1,2,0,0,5,0,4,0,0,0,0] [] [] t1532 = true := by
  dsimp only [t1532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4380_ok,t4381_ok,t4382_ok,t4383_ok,t4384_ok,t4385_ok,t4386_ok,t4387_ok]
  decide +kernel
def t1531 : CertTree := (.dual 9999 [(667,p 0x175d75ca41c99e39482c518828c2),(666,p 0x175d754941c89e394824418820c2),(2000,p 0x2e5294)] [])
theorem t1531_ok : checkTreeNode 12 85 6 [1,2,0,5,0,0,4,0,0,0,0] [] [] t1531 = true := by
  decide +kernel
def t1530 : CertTree := (.dual 40 [(2,p 0x175d75c941c89e68a41852082902),(1,p 0x175d75c941c89e68a41842082102),(3,p 0x175d74c841c89e58841842082102),(1,p 0x5d74d321071e314a),(4,p 0x175d321081a294a)] [])
theorem t1530_ok : checkTreeNode 12 85 6 [1,2,5,0,0,0,4,0,0,0,0] [] [] t1530 = true := by
  decide +kernel
def t1529 : CertTree := (.dual 48 [(2,p 0x2ebaeb96839344f34518828c2),(1,p 0x2ebaeb9283913cd2c418820c2),(2,p 0x2ebaeb9083913cd24418820c2),(3,p 0x2ebae890838f34b1c318818c2),(1,p 0xb96a5084206962108),(15,p 0x5ad6)] [])
theorem t1529_ok : checkTreeNode 12 85 6 [1,2,0,0,0,0,4,0,0,0,0] [5] [] t1529 = true := by
  decide +kernel
def t1526 : CertTree := (.branch false t4356 [(2,t4357),(3,t4358),(4,t4359),(6,t4360),(7,t4361),(9,t4362),(10,t4363)])
theorem t1526_ok : checkTreeNode 12 85 6 [1,2,0,0,0,4,0,0,5,0,0] [] [] t1526 = true := by
  dsimp only [t1526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4356_ok,t4357_ok,t4358_ok,t4359_ok,t4360_ok,t4361_ok,t4362_ok,t4363_ok]
  decide +kernel
end Pure12L85
