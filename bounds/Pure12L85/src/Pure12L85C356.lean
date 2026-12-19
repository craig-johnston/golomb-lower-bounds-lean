import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t196312 : CertTree := (.conflictDup 3 6 7 9)
theorem t196312_ok : checkTreeNode 12 85 14 [1,9,0,4,7,5,0,3,13,6,2] [] [] t196312 = true := by
  decide +kernel
def t196311 : CertTree := (.conflictDup 3 6 6 8)
theorem t196311_ok : checkTreeNode 12 85 14 [1,9,0,4,7,5,13,3,0,6,2] [] [] t196311 = true := by
  decide +kernel
def t196310 : CertTree := (.dual 7 [(1,p 0x5cb4a0890730839439c8)] [])
theorem t196310_ok : checkTreeNode 12 85 14 [1,9,13,4,7,5,0,3,0,6,2] [] [] t196310 = true := by
  decide +kernel
def t196309 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t196309_ok : checkTreeNode 12 85 14 [1,9,0,4,7,5,0,3,0,6,2] [13] [] t196309 = true := by
  decide +kernel
def t176101 : CertTree := (.branch false t196309 [(2,t196310),(6,t196311),(8,t196312)])
theorem t176101_ok : checkTreeNode 12 85 13 [1,9,0,4,7,5,0,3,0,6,2] [] [] t176101 = true := by
  dsimp only [t176101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196309_ok,t196310_ok,t196311_ok,t196312_ok]
  decide +kernel
def t176100 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t176100_ok : checkTreeNode 12 85 13 [1,6,0,4,5,0,12,3,11,8,2] [] [] t176100 = true := by
  decide +kernel
def t176099 : CertTree := (.conflictDup 3 6 8 11)
theorem t176099_ok : checkTreeNode 12 85 13 [1,6,0,4,5,12,0,3,11,8,2] [] [] t176099 = true := by
  decide +kernel
def t176098 : CertTree := (.conflictDup 2 5 8 11)
theorem t176098_ok : checkTreeNode 12 85 13 [1,6,12,4,5,0,0,3,11,8,2] [] [] t176098 = true := by
  decide +kernel
def t176097 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t176097_ok : checkTreeNode 12 85 13 [1,6,0,4,5,0,0,3,11,8,2] [12] [] t176097 = true := by
  decide +kernel
def t176096 : CertTree := (.conflictDup 3 6 8 10)
theorem t176096_ok : checkTreeNode 12 85 13 [1,6,0,4,5,11,0,3,12,8,2] [] [] t176096 = true := by
  decide +kernel
def t176095 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t176095_ok : checkTreeNode 12 85 13 [1,6,0,4,5,11,12,3,0,8,2] [] [] t176095 = true := by
  decide +kernel
def t176094 : CertTree := (.conflictDup 2 4 4 6)
theorem t176094_ok : checkTreeNode 12 85 13 [1,6,12,4,5,11,0,3,0,8,2] [] [] t176094 = true := by
  decide +kernel
def t176093 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176093_ok : checkTreeNode 12 85 13 [1,6,0,4,5,11,0,3,0,8,2] [12] [] t176093 = true := by
  decide +kernel
def t142614 : CertTree := (.advance 4 6 t176101)
theorem t142614_ok : checkTreeNode 12 85 12 [1,9,0,4,7,5,0,3,0,6,2] [] [] t142614 = true := by
  dsimp only [t142614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176101_ok]
  decide +kernel
def t142613 : CertTree := (.conflictDup 5 8 8 11)
theorem t142613_ok : checkTreeNode 12 85 12 [1,6,0,4,0,5,11,3,9,8,2] [] [] t142613 = true := by
  decide +kernel
def t142612 : CertTree := (.conflictDup 3 6 7 10)
theorem t142612_ok : checkTreeNode 12 85 12 [1,6,0,4,11,5,0,3,9,8,2] [] [] t142612 = true := by
  decide +kernel
def t142611 : CertTree := (.conflictDup 1 3 8 10)
theorem t142611_ok : checkTreeNode 12 85 12 [1,6,11,4,0,5,0,3,9,8,2] [] [] t142611 = true := by
  decide +kernel
def t142610 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142610_ok : checkTreeNode 12 85 12 [1,6,0,4,0,5,0,3,9,8,2] [11] [] t142610 = true := by
  decide +kernel
def t142609 : CertTree := (.conflictDup 5 7 7 9)
theorem t142609_ok : checkTreeNode 12 85 12 [1,6,0,4,0,5,9,3,11,8,2] [] [] t142609 = true := by
  decide +kernel
def t142608 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t142608_ok : checkTreeNode 12 85 12 [1,6,0,4,11,5,9,3,0,8,2] [] [] t142608 = true := by
  decide +kernel
def t142607 : CertTree := (.conflictDup 1 3 5 8)
theorem t142607_ok : checkTreeNode 12 85 12 [1,6,11,4,0,5,9,3,0,8,2] [] [] t142607 = true := by
  decide +kernel
def t142606 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142606_ok : checkTreeNode 12 85 12 [1,6,0,4,0,5,9,3,0,8,2] [11] [] t142606 = true := by
  decide +kernel
def t142605 : CertTree := (.conflictDup 4 6 7 9)
theorem t142605_ok : checkTreeNode 12 85 12 [1,6,0,4,9,5,0,3,11,8,2] [] [] t142605 = true := by
  decide +kernel
def t142604 : CertTree := (.conflictDup 4 6 6 8)
theorem t142604_ok : checkTreeNode 12 85 12 [1,6,0,4,9,5,11,3,0,8,2] [] [] t142604 = true := by
  decide +kernel
def t142603 : CertTree := (.conflictDup 0 3 3 6)
theorem t142603_ok : checkTreeNode 12 85 12 [1,6,11,4,9,5,0,3,0,8,2] [] [] t142603 = true := by
  decide +kernel
def t142602 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142602_ok : checkTreeNode 12 85 12 [1,6,0,4,9,5,0,3,0,8,2] [11] [] t142602 = true := by
  decide +kernel
def t142601 : CertTree := (.branch false t176097 [(2,t176098),(5,t176099),(6,t176100)])
theorem t142601_ok : checkTreeNode 12 85 12 [1,6,0,4,5,0,0,3,11,8,2] [] [] t142601 = true := by
  dsimp only [t142601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176097_ok,t176098_ok,t176099_ok,t176100_ok]
  decide +kernel
def t142600 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t142600_ok : checkTreeNode 12 85 12 [1,6,0,4,5,0,11,3,0,8,2] [] [] t142600 = true := by
  decide +kernel
def t142599 : CertTree := (.branch false t176093 [(2,t176094),(6,t176095),(8,t176096)])
theorem t142599_ok : checkTreeNode 12 85 12 [1,6,0,4,5,11,0,3,0,8,2] [] [] t142599 = true := by
  dsimp only [t142599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176093_ok,t176094_ok,t176095_ok,t176096_ok]
  decide +kernel
def t142598 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t142598_ok : checkTreeNode 12 85 12 [1,6,11,4,5,0,0,3,0,8,2] [] [] t142598 = true := by
  decide +kernel
def t142597 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t142597_ok : checkTreeNode 12 85 12 [1,6,0,4,5,0,0,3,0,8,2] [11] [] t142597 = true := by
  decide +kernel
def t103523 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t103523_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,5,3,10,9,2] [] [] t103523 = true := by
  decide +kernel
def t103522 : CertTree := (.dual 10001 [(667,p 0x5cb4a05a4e25262241482c518828c2),(333,p 0x5cb4a05a4e25262239482c418820c2),(1667,p 0x18c6)] [])
theorem t103522_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,5,3,0,9,2] [] [] t103522 = true := by
  decide +kernel
def t103521 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c831441882c518828c2)] [])
theorem t103521_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,5,3,0,9,2] [] [] t103521 = true := by
  decide +kernel
def t103520 : CertTree := (.dual 9999 [(769,p 0x5cb4a05a4e4d120a40a51852882942),(257,p 0xb92940949c8962948),(512,p 0x4c94a08962948)] [])
theorem t103520_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,5,3,0,9,2] [] [] t103520 = true := by
  decide +kernel
def t103519 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t103519_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,5,3,0,9,2] [10] [] t103519 = true := by
  decide +kernel
def t103518 : CertTree := (.advance 3 5 t142614)
theorem t103518_ok : checkTreeNode 12 85 11 [1,9,0,4,7,5,0,3,0,6,2] [] [] t103518 = true := by
  dsimp only [t103518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142614_ok]
  decide +kernel
def t103517 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103517_ok : checkTreeNode 12 85 11 [1,0,7,4,0,5,9,3,10,6,2] [] [] t103517 = true := by
  decide +kernel
def t103516 : CertTree := (.conflictDup 3 5 5 7)
theorem t103516_ok : checkTreeNode 12 85 11 [1,0,7,4,10,5,9,3,0,6,2] [] [] t103516 = true := by
  decide +kernel
def t103515 : CertTree := (.conflictDup 1 3 5 8)
theorem t103515_ok : checkTreeNode 12 85 11 [1,10,7,4,0,5,9,3,0,6,2] [] [] t103515 = true := by
  decide +kernel
def t103514 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103514_ok : checkTreeNode 12 85 11 [1,0,7,4,0,5,9,3,0,6,2] [10] [] t103514 = true := by
  decide +kernel
def t103513 : CertTree := (.branch false t142610 [(2,t142611),(4,t142612),(6,t142613)])
theorem t103513_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,0,3,9,8,2] [] [] t103513 = true := by
  dsimp only [t103513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142610_ok,t142611_ok,t142612_ok,t142613_ok]
  decide +kernel
def t103512 : CertTree := (.branch false t142606 [(2,t142607),(4,t142608),(8,t142609)])
theorem t103512_ok : checkTreeNode 12 85 11 [1,6,0,4,0,5,9,3,0,8,2] [] [] t103512 = true := by
  dsimp only [t103512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142606_ok,t142607_ok,t142608_ok,t142609_ok]
  decide +kernel
def t103511 : CertTree := (.branch false t142602 [(2,t142603),(6,t142604),(8,t142605)])
theorem t103511_ok : checkTreeNode 12 85 11 [1,6,0,4,9,5,0,3,0,8,2] [] [] t103511 = true := by
  dsimp only [t103511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142602_ok,t142603_ok,t142604_ok,t142605_ok]
  decide +kernel
def t103510 : CertTree := (.conflictDup 3 6 8 10)
theorem t103510_ok : checkTreeNode 12 85 11 [1,6,0,4,9,5,0,3,8,10,2] [] [] t103510 = true := by
  decide +kernel
def t103509 : CertTree := (.conflictDup 3 5 6 8)
theorem t103509_ok : checkTreeNode 12 85 11 [1,6,0,4,9,5,10,3,8,0,2] [] [] t103509 = true := by
  decide +kernel
def t103508 : CertTree := (.conflictDup 2 4 4 6)
theorem t103508_ok : checkTreeNode 12 85 11 [1,6,10,4,9,5,0,3,8,0,2] [] [] t103508 = true := by
  decide +kernel
def t103507 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103507_ok : checkTreeNode 12 85 11 [1,6,0,4,9,5,0,3,8,0,2] [10] [] t103507 = true := by
  decide +kernel
def t103506 : CertTree := (.conflictDup 4 6 7 9)
theorem t103506_ok : checkTreeNode 12 85 11 [1,6,0,4,8,5,0,3,10,9,2] [] [] t103506 = true := by
  decide +kernel
def t103505 : CertTree := (.conflictDup 4 6 6 8)
theorem t103505_ok : checkTreeNode 12 85 11 [1,6,0,4,8,5,10,3,0,9,2] [] [] t103505 = true := by
  decide +kernel
def t103504 : CertTree := (.conflictDup 0 3 3 6)
theorem t103504_ok : checkTreeNode 12 85 11 [1,6,10,4,8,5,0,3,0,9,2] [] [] t103504 = true := by
  decide +kernel
def t103503 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t103503_ok : checkTreeNode 12 85 11 [1,6,0,4,8,5,0,3,0,9,2] [10] [] t103503 = true := by
  decide +kernel
def t103502 : CertTree := (.branch false t142597 [(2,t142598),(5,t142599),(6,t142600),(8,t142601)])
theorem t103502_ok : checkTreeNode 12 85 11 [1,6,0,4,5,0,0,3,0,8,2] [] [] t103502 = true := by
  dsimp only [t103502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142597_ok,t142598_ok,t142599_ok,t142600_ok,t142601_ok]
  decide +kernel
def t65544 : CertTree := (.branch false t103519 [(2,t103520),(4,t103521),(5,t103522),(8,t103523)])
theorem t65544_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,5,3,0,9,2] [] [] t65544 = true := by
  dsimp only [t65544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103519_ok,t103520_ok,t103521_ok,t103522_ok,t103523_ok]
  decide +kernel
def t65543 : CertTree := (.dual 10002 [(680,p 0x172d4916a40b51c9a2394834518828c2),(194,p 0x172d4916a40b51c9a239482c418820c2),(97,p 0x172d4916a40b51c99a29482c418820c2),(194,p 0x172d4916a40b51c99a294824418820c2)] [])
theorem t65543_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,5,3,9,0,2] [] [] t65543 = true := by
  decide +kernel
def t65542 : CertTree := (.dual 9998 [(714,p 0x175cb4a05a4e25262241482c518828c2),(238,p 0x175cb4a05a4e25262239482c418820c2),(238,p 0x174c94a0294a24318818c2),(953,p 0xb52818c6)] [])
theorem t65542_ok : checkTreeNode 12 85 10 [1,6,0,4,0,9,5,3,0,0,2] [] [] t65542 = true := by
  decide +kernel
def t65541 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t65541_ok : checkTreeNode 12 85 10 [1,6,0,4,9,0,5,3,0,0,2] [] [] t65541 = true := by
  decide +kernel
def t65540 : CertTree := (.dual 9998 [(833,p 0x175cb4a05a4e4d11ca40c51852882942),(417,p 0x2ea92940949c8962948),(417,p 0xa528318c)] [])
theorem t65540_ok : checkTreeNode 12 85 10 [1,6,9,4,0,0,5,3,0,0,2] [] [] t65540 = true := by
  decide +kernel
def t65539 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t65539_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,5,3,0,0,2] [9] [] t65539 = true := by
  decide +kernel
def t65538 : CertTree := (.conflictDup 4 6 7 9)
theorem t65538_ok : checkTreeNode 12 85 10 [1,0,0,4,7,5,0,3,9,6,2] [] [] t65538 = true := by
  decide +kernel
def t65537 : CertTree := (.conflictDup 4 6 6 8)
theorem t65537_ok : checkTreeNode 12 85 10 [1,0,0,4,7,5,9,3,0,6,2] [] [] t65537 = true := by
  decide +kernel
def t65536 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65536_ok : checkTreeNode 12 85 10 [1,0,9,4,7,5,0,3,0,6,2] [] [] t65536 = true := by
  decide +kernel
def t65535 : CertTree := (.advance 0 2 t103518)
theorem t65535_ok : checkTreeNode 12 85 10 [1,9,0,4,7,5,0,3,0,6,2] [] [] t65535 = true := by
  dsimp only [t65535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103518_ok]
  decide +kernel
def t65534 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t65534_ok : checkTreeNode 12 85 10 [1,0,0,4,7,5,0,3,0,6,2] [9] [] t65534 = true := by
  decide +kernel
def t65533 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t65533_ok : checkTreeNode 12 85 10 [1,0,7,4,0,5,0,3,9,6,2] [] [] t65533 = true := by
  decide +kernel
def t65532 : CertTree := (.branch false t103514 [(1,t103515),(4,t103516),(8,t103517)])
theorem t65532_ok : checkTreeNode 12 85 10 [1,0,7,4,0,5,9,3,0,6,2] [] [] t65532 = true := by
  dsimp only [t65532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103514_ok,t103515_ok,t103516_ok,t103517_ok]
  decide +kernel
def t65531 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65531_ok : checkTreeNode 12 85 10 [1,0,7,4,9,5,0,3,0,6,2] [] [] t65531 = true := by
  decide +kernel
def t65530 : CertTree := (.dual 10000 [(1333,p 0x172d282241cc3462902946),(667,p 0x1525282241cc3462902946),(2000,p 0x39ce)] [])
theorem t65530_ok : checkTreeNode 12 85 10 [1,9,7,4,0,5,0,3,0,6,2] [] [] t65530 = true := by
  decide +kernel
def t65529 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65529_ok : checkTreeNode 12 85 10 [1,0,7,4,0,5,0,3,0,6,2] [9] [] t65529 = true := by
  decide +kernel
def t65528 : CertTree := (.advance 9 11 t103513)
theorem t65528_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,0,3,9,8,2] [] [] t65528 = true := by
  dsimp only [t65528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103513_ok]
  decide +kernel
def t65527 : CertTree := (.advance 9 11 t103512)
theorem t65527_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,9,3,0,8,2] [] [] t65527 = true := by
  dsimp only [t65527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103512_ok]
  decide +kernel
def t65526 : CertTree := (.advance 9 11 t103511)
theorem t65526_ok : checkTreeNode 12 85 10 [1,6,0,4,9,5,0,3,0,8,2] [] [] t65526 = true := by
  dsimp only [t65526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103511_ok]
  decide +kernel
def t65525 : CertTree := (.dual 10001 [(476,p 0x172d282641cc3462902946),(953,p 0x1729282241cc3462902946),(952,p 0x992941120e61a2948)] [])
theorem t65525_ok : checkTreeNode 12 85 10 [1,6,9,4,0,5,0,3,0,8,2] [] [] t65525 = true := by
  decide +kernel
def t65524 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t65524_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,0,3,0,8,2] [9] [] t65524 = true := by
  decide +kernel
def t65523 : CertTree := (.conflictDup 7 9 9 11)
theorem t65523_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,0,3,8,9,2] [] [] t65523 = true := by
  decide +kernel
def t65522 : CertTree := (.dual 16 [(1,p 0xb96a48b5205a8e2d4626414834418820c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t65522_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,9,3,8,0,2] [] [] t65522 = true := by
  decide +kernel
def t65521 : CertTree := (.branch false t103507 [(2,t103508),(6,t103509),(9,t103510)])
theorem t65521_ok : checkTreeNode 12 85 10 [1,6,0,4,9,5,0,3,8,0,2] [] [] t65521 = true := by
  dsimp only [t65521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103507_ok,t103508_ok,t103509_ok,t103510_ok]
  decide +kernel
def t65520 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t65520_ok : checkTreeNode 12 85 10 [1,6,9,4,0,5,0,3,8,0,2] [] [] t65520 = true := by
  decide +kernel
def t65519 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t65519_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,0,3,8,0,2] [9] [] t65519 = true := by
  decide +kernel
def t65518 : CertTree := (.conflictDup 6 8 9 11)
theorem t65518_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,8,3,0,9,2] [] [] t65518 = true := by
  decide +kernel
def t65517 : CertTree := (.dual 10002 [(680,p 0x5cb5245a902d4722394834518828c2),(194,p 0x5cb5245a902d472239482c418820c2),(97,p 0x5cb5245a902d471a29482c418820c2),(194,p 0x5cb5245a902d471a294824418820c2)] [])
theorem t65517_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,8,3,9,0,2] [] [] t65517 = true := by
  decide +kernel
def t65516 : CertTree := (.conflictDup 3 5 5 7)
theorem t65516_ok : checkTreeNode 12 85 10 [1,6,0,4,9,5,8,3,0,0,2] [] [] t65516 = true := by
  decide +kernel
def t65515 : CertTree := (.conflictDup 0 3 5 8)
theorem t65515_ok : checkTreeNode 12 85 10 [1,6,9,4,0,5,8,3,0,0,2] [] [] t65515 = true := by
  decide +kernel
def t65514 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t65514_ok : checkTreeNode 12 85 10 [1,6,0,4,0,5,8,3,0,0,2] [9] [] t65514 = true := by
  decide +kernel
def t65513 : CertTree := (.branch false t103503 [(2,t103504),(6,t103505),(8,t103506)])
theorem t65513_ok : checkTreeNode 12 85 10 [1,6,0,4,8,5,0,3,0,9,2] [] [] t65513 = true := by
  dsimp only [t65513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103503_ok,t103504_ok,t103505_ok,t103506_ok]
  decide +kernel
def t65512 : CertTree := (.conflictDup 3 5 7 9)
theorem t65512_ok : checkTreeNode 12 85 10 [1,6,0,4,8,5,0,3,9,0,2] [] [] t65512 = true := by
  decide +kernel
def t65511 : CertTree := (.conflictDup 3 5 6 8)
theorem t65511_ok : checkTreeNode 12 85 10 [1,6,0,4,8,5,9,3,0,0,2] [] [] t65511 = true := by
  decide +kernel
def t65510 : CertTree := (.conflictDup 2 4 4 6)
theorem t65510_ok : checkTreeNode 12 85 10 [1,6,9,4,8,5,0,3,0,0,2] [] [] t65510 = true := by
  decide +kernel
def t65509 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t65509_ok : checkTreeNode 12 85 10 [1,6,0,4,8,5,0,3,0,0,2] [9] [] t65509 = true := by
  decide +kernel
def t65508 : CertTree := (.advance 9 11 t103502)
theorem t65508_ok : checkTreeNode 12 85 10 [1,6,0,4,5,0,0,3,0,8,2] [] [] t65508 = true := by
  dsimp only [t65508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103502_ok]
  decide +kernel
def t35168 : CertTree := (.branch false t65539 [(2,t65540),(4,t65541),(5,t65542),(8,t65543),(9,t65544)])
theorem t35168_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,5,3,0,0,2] [] [] t35168 = true := by
  dsimp only [t35168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65539_ok,t65540_ok,t65541_ok,t65542_ok,t65543_ok,t65544_ok]
  decide +kernel
def t35167 : CertTree := (.branch false t65534 [(1,t65535),(2,t65536),(6,t65537),(8,t65538)])
theorem t35167_ok : checkTreeNode 12 85 9 [1,0,0,4,7,5,0,3,0,6,2] [] [] t35167 = true := by
  dsimp only [t35167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65534_ok,t65535_ok,t65536_ok,t65537_ok,t65538_ok]
  decide +kernel
def t35166 : CertTree := (.branch false t65529 [(1,t65530),(4,t65531),(6,t65532),(8,t65533)])
theorem t35166_ok : checkTreeNode 12 85 9 [1,0,7,4,0,5,0,3,0,6,2] [] [] t35166 = true := by
  dsimp only [t35166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65529_ok,t65530_ok,t65531_ok,t65532_ok,t65533_ok]
  decide +kernel
def t35165 : CertTree := (.dual 10001 [(213,p 0x1728e622314818a3122082),(319,p 0x1320e61e314818a3122082),(319,p 0x1120e61e314814a30e1882),(1383,p 0x88e730d14a40e1882)] [])
theorem t35165_ok : checkTreeNode 12 85 9 [1,0,6,4,0,5,0,3,8,7,2] [] [] t35165 = true := by
  decide +kernel
def t35164 : CertTree := (.dual 40 [(1,p 0x5cb4a05a4e2d2622414820a31a3082),(4,p 0x2e5a5025271e314814a3122082),(3,p 0xa1082)] [])
theorem t35164_ok : checkTreeNode 12 85 9 [1,0,6,4,0,5,8,3,0,7,2] [] [] t35164 = true := by
  decide +kernel
def t35163 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t35163_ok : checkTreeNode 12 85 9 [1,0,6,4,8,5,0,3,0,7,2] [] [] t35163 = true := by
  decide +kernel
def t35162 : CertTree := (.conflictDup 0 2 9 11)
theorem t35162_ok : checkTreeNode 12 85 9 [1,8,6,4,0,5,0,3,0,7,2] [] [] t35162 = true := by
  decide +kernel
def t35161 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35161_ok : checkTreeNode 12 85 9 [1,0,6,4,0,5,0,3,0,7,2] [8] [] t35161 = true := by
  decide +kernel
def t35160 : CertTree := (.branch false t65524 [(2,t65525),(4,t65526),(6,t65527),(8,t65528)])
theorem t35160_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,0,3,0,8,2] [] [] t35160 = true := by
  dsimp only [t35160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65524_ok,t65525_ok,t65526_ok,t65527_ok,t65528_ok]
  decide +kernel
def t35159 : CertTree := (.branch false t65519 [(2,t65520),(4,t65521),(6,t65522),(9,t65523)])
theorem t35159_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,0,3,8,0,2] [] [] t35159 = true := by
  dsimp only [t35159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65519_ok,t65520_ok,t65521_ok,t65522_ok,t65523_ok]
  decide +kernel
def t35158 : CertTree := (.branch false t65514 [(2,t65515),(4,t65516),(8,t65517),(9,t65518)])
theorem t35158_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,8,3,0,0,2] [] [] t35158 = true := by
  dsimp only [t35158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65514_ok,t65515_ok,t65516_ok,t65517_ok,t65518_ok]
  decide +kernel
def t35157 : CertTree := (.branch false t65509 [(2,t65510),(6,t65511),(8,t65512),(9,t65513)])
theorem t35157_ok : checkTreeNode 12 85 9 [1,6,0,4,8,5,0,3,0,0,2] [] [] t35157 = true := by
  dsimp only [t35157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65509_ok,t65510_ok,t65511_ok,t65512_ok,t65513_ok]
  decide +kernel
def t35156 : CertTree := (.dual 8 [(1,p 0x5d72d282241cc3462902946),(1,p 0x2e992941120e61a2948)] [])
theorem t35156_ok : checkTreeNode 12 85 9 [1,6,8,4,0,5,0,3,0,0,2] [] [] t35156 = true := by
  decide +kernel
def t35155 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t35155_ok : checkTreeNode 12 85 9 [1,6,0,4,0,5,0,3,0,0,2] [8] [] t35155 = true := by
  decide +kernel
def t35154 : CertTree := (.advance 3 5 t65508)
theorem t35154_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,0,3,0,8,2] [] [] t35154 = true := by
  dsimp only [t35154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65508_ok]
  decide +kernel
def t35153 : CertTree := (.dual 10003 [(625,p 0x172d4916a4174c8314418834518828c2),(417,p 0x172d4916a41344731431882c518828c2),(625,p 0xb528318c),(625,p 0x5a94)] [])
theorem t35153_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,0,3,8,0,2] [] [] t35153 = true := by
  decide +kernel
def t35152 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t35152_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,8,3,0,0,2] [] [] t35152 = true := by
  decide +kernel
def t35151 : CertTree := (.dual 9998 [(714,p 0x175cb4a0a92730939441c834618830c2),(119,p 0x175cb4a0992730839441c834618830c2),(238,p 0x5c94a439ce),(1667,p 0x2e4a52),(238,p 0x5a94)] [])
theorem t35151_ok : checkTreeNode 12 85 9 [1,6,0,4,5,8,0,3,0,0,2] [] [] t35151 = true := by
  decide +kernel
def t35150 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t35150_ok : checkTreeNode 12 85 9 [1,6,8,4,5,0,0,3,0,0,2] [] [] t35150 = true := by
  decide +kernel
def t35149 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t35149_ok : checkTreeNode 12 85 9 [1,6,0,4,5,0,0,3,0,0,2] [8] [] t35149 = true := by
  decide +kernel
def t17799 : CertTree := (.advance 6 8 t35168)
theorem t17799_ok : checkTreeNode 12 85 8 [1,6,0,4,0,0,5,3,0,0,2] [] [] t17799 = true := by
  dsimp only [t17799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35168_ok]
  decide +kernel
def t17798 : CertTree := (.dual 10001 [(1667,p 0x2641cc34629048e1882),(833,p 0x1e39cc34629048e1882)] [])
theorem t17798_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,0,3,7,6,2] [] [] t17798 = true := by
  decide +kernel
def t17797 : CertTree := (.dual 9998 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(834,p 0x48a1082),(1000,p 0xa1082)] [])
theorem t17797_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,7,3,0,6,2] [] [] t17797 = true := by
  decide +kernel
def t17796 : CertTree := (.advance 9 11 t35167)
theorem t17796_ok : checkTreeNode 12 85 8 [1,0,0,4,7,5,0,3,0,6,2] [] [] t17796 = true := by
  dsimp only [t17796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35167_ok]
  decide +kernel
def t17795 : CertTree := (.advance 9 11 t35166)
theorem t17795_ok : checkTreeNode 12 85 8 [1,0,7,4,0,5,0,3,0,6,2] [] [] t17795 = true := by
  dsimp only [t17795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35166_ok]
  decide +kernel
def t17794 : CertTree := (.conflictDup 0 2 9 11)
theorem t17794_ok : checkTreeNode 12 85 8 [1,7,0,4,0,5,0,3,0,6,2] [] [] t17794 = true := by
  decide +kernel
def t17793 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t17793_ok : checkTreeNode 12 85 8 [1,0,0,4,0,5,0,3,0,6,2] [7] [] t17793 = true := by
  decide +kernel
def t17792 : CertTree := (.branch false t35161 [(1,t35162),(4,t35163),(6,t35164),(8,t35165)])
theorem t17792_ok : checkTreeNode 12 85 8 [1,0,6,4,0,5,0,3,0,7,2] [] [] t17792 = true := by
  dsimp only [t17792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35161_ok,t35162_ok,t35163_ok,t35164_ok,t35165_ok]
  decide +kernel
def t17791 : CertTree := (.conflictDup 2 4 7 9)
theorem t17791_ok : checkTreeNode 12 85 8 [1,0,6,4,0,5,0,3,7,0,2] [] [] t17791 = true := by
  decide +kernel
def t17790 : CertTree := (.conflictDup 2 4 6 8)
theorem t17790_ok : checkTreeNode 12 85 8 [1,0,6,4,0,5,7,3,0,0,2] [] [] t17790 = true := by
  decide +kernel
def t17789 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t17789_ok : checkTreeNode 12 85 8 [1,0,6,4,7,5,0,3,0,0,2] [] [] t17789 = true := by
  decide +kernel
def t17788 : CertTree := (.dual 10001 [(1667,p 0x5d725282241cc3462902946),(833,p 0xbae4a50448398314a)] [])
theorem t17788_ok : checkTreeNode 12 85 8 [1,7,6,4,0,5,0,3,0,0,2] [] [] t17788 = true := by
  decide +kernel
def t17787 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394818a3162882),(1,p 0x2eb96941320e61e314814a3122082),(2,p 0x175cb4a0890730f18a4122082),(3,p 0x5cb4a488e730d14a40e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t17787_ok : checkTreeNode 12 85 8 [1,0,6,4,0,5,0,3,0,0,2] [7] [] t17787 = true := by
  decide +kernel
def t17786 : CertTree := (.branch false t35155 [(2,t35156),(4,t35157),(6,t35158),(8,t35159),(9,t35160)])
theorem t17786_ok : checkTreeNode 12 85 8 [1,6,0,4,0,5,0,3,0,0,2] [] [] t17786 = true := by
  dsimp only [t17786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35155_ok,t35156_ok,t35157_ok,t35158_ok,t35159_ok,t35160_ok]
  decide +kernel
def t17785 : CertTree := (.dual 2 [(1,p 0x1134631438a1082)] [])
theorem t17785_ok : checkTreeNode 12 85 8 [1,0,0,4,5,0,0,3,7,6,2] [] [] t17785 = true := by
  decide +kernel
def t17784 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t17784_ok : checkTreeNode 12 85 8 [1,0,0,4,5,0,7,3,0,6,2] [] [] t17784 = true := by
  decide +kernel
def t17783 : CertTree := (.dual 3333 [(22,p 0xb9694172ce612728939069a3082),(241,p 0xb96941724e610728839069a3082),(88,p 0xb92940739c48a1082),(263,p 0x25290a1082)] [])
theorem t17783_ok : checkTreeNode 12 85 8 [1,0,0,4,5,7,0,3,0,6,2] [] [] t17783 = true := by
  decide +kernel
def t17782 : CertTree := (.dual 10001 [(156,p 0xb96941744831439881cc3162882),(313,p 0xb96941744731439881cc3162882),(312,p 0xb969415447314398818c3162882),(157,p 0xb969415447314318818c3162882),(156,p 0xb969413447314318818c3162882),(156,p 0xb9694113c7314318818c3162882)] [])
theorem t17782_ok : checkTreeNode 12 85 8 [1,0,7,4,5,0,0,3,0,6,2] [] [] t17782 = true := by
  decide +kernel
def t17781 : CertTree := (.conflictDup 0 2 9 11)
theorem t17781_ok : checkTreeNode 12 85 8 [1,7,0,4,5,0,0,3,0,6,2] [] [] t17781 = true := by
  decide +kernel
def t17780 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t17780_ok : checkTreeNode 12 85 8 [1,0,0,4,5,0,0,3,0,6,2] [7] [] t17780 = true := by
  decide +kernel
def t17779 : CertTree := (.branch false t35149 [(2,t35150),(5,t35151),(6,t35152),(8,t35153),(9,t35154)])
theorem t17779_ok : checkTreeNode 12 85 8 [1,6,0,4,5,0,0,3,0,0,2] [] [] t17779 = true := by
  dsimp only [t17779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35149_ok,t35150_ok,t35151_ok,t35152_ok,t35153_ok,t35154_ok]
  decide +kernel
def t8309 : CertTree := (.conflictDup 6 8 9 11)
theorem t8309_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,5,3,0,6,2] [] [] t8309 = true := by
  decide +kernel
def t8308 : CertTree := (.dual 10001 [(625,p 0x2e5a922d4816a3934472906962882),(156,p 0x2e5a922d4816a3913c62904922082),(313,p 0x172d4916a4113c62904922082),(156,p 0x172d4916a4112c52904922082),(469,p 0x16a50d14a50a1082)] [])
theorem t8308_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,5,3,6,0,2] [] [] t8308 = true := by
  decide +kernel
def t8307 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t8307_ok : checkTreeNode 12 85 7 [1,0,0,4,0,6,5,3,0,0,2] [] [] t8307 = true := by
  decide +kernel
def t8306 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c99062873106962882)] [])
theorem t8306_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,5,3,0,0,2] [] [] t8306 = true := by
  decide +kernel
def t8305 : CertTree := (.dual 9998 [(735,p 0x2eb96940b49c9a2394818a3162882),(441,p 0x175ca4a04a4e44d14a4122082),(148,p 0x16a50f14a50a1082),(441,p 0x16a50d14a50a1082),(147,p 0x5a9418c60a1082)] [])
theorem t8305_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,5,3,0,0,2] [] [] t8305 = true := by
  decide +kernel
def t8304 : CertTree := (.advance 0 2 t17799)
theorem t8304_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,5,3,0,0,2] [] [] t8304 = true := by
  dsimp only [t8304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17799_ok]
  decide +kernel
def t8303 : CertTree := (.dual 48 [(2,p 0x5d72d281693934472906962882),(1,p 0x5d72d281293913c62905922082),(2,p 0x2eb9694113c62904922082),(3,p 0xb96948f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t8303_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,5,3,0,0,2] [6] [] t8303 = true := by
  decide +kernel
def t8302 : CertTree := (.branch false t17793 [(1,t17794),(2,t17795),(4,t17796),(6,t17797),(8,t17798)])
theorem t8302_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,0,3,0,6,2] [] [] t8302 = true := by
  dsimp only [t8302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17793_ok,t17794_ok,t17795_ok,t17796_ok,t17797_ok,t17798_ok]
  decide +kernel
def t8301 : CertTree := (.dual 9998 [(122,p 0x2e5a922d482e59cc4c929069a3082),(732,p 0x2e5a922d482649cc3c62905922082),(487,p 0x2e5a922d482641cc3c62905922082),(732,p 0x5a9414a50a1082)] [])
theorem t8301_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,0,3,6,0,2] [] [] t8301 = true := by
  decide +kernel
def t8300 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t8300_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,6,3,0,0,2] [] [] t8300 = true := by
  decide +kernel
def t8299 : CertTree := (.dual 10000 [(833,p 0x2eb96941724e610728839069a3082),(209,p 0x5d729280a1082),(625,p 0x1725290a1082)] [])
theorem t8299_ok : checkTreeNode 12 85 7 [1,0,0,4,6,5,0,3,0,0,2] [] [] t8299 = true := by
  decide +kernel
def t8298 : CertTree := (.branch false t17787 [(1,t17788),(4,t17789),(6,t17790),(8,t17791),(9,t17792)])
theorem t8298_ok : checkTreeNode 12 85 7 [1,0,6,4,0,5,0,3,0,0,2] [] [] t8298 = true := by
  dsimp only [t8298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17787_ok,t17788_ok,t17789_ok,t17790_ok,t17791_ok,t17792_ok]
  decide +kernel
def t8297 : CertTree := (.advance 0 2 t17786)
theorem t8297_ok : checkTreeNode 12 85 7 [1,6,0,4,0,5,0,3,0,0,2] [] [] t8297 = true := by
  dsimp only [t8297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17786_ok]
  decide +kernel
def t8296 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc4472906962882),(1,p 0x5d72d282641cc3c62905922082),(2,p 0x5d72d282241cc3c62904922082),(3,p 0x172d292239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t8296_ok : checkTreeNode 12 85 7 [1,0,0,4,0,5,0,3,0,0,2] [6] [] t8296 = true := by
  decide +kernel
def t8295 : CertTree := (.branch false t17780 [(1,t17781),(2,t17782),(5,t17783),(6,t17784),(8,t17785)])
theorem t8295_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,0,3,0,6,2] [] [] t8295 = true := by
  dsimp only [t8295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17780_ok,t17781_ok,t17782_ok,t17783_ok,t17784_ok,t17785_ok]
  decide +kernel
def t8294 : CertTree := (.conflictDup 3 5 7 9)
theorem t8294_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,0,3,6,0,2] [] [] t8294 = true := by
  decide +kernel
def t8293 : CertTree := (.conflictDup 3 5 6 8)
theorem t8293_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,6,3,0,0,2] [] [] t8293 = true := by
  decide +kernel
def t8292 : CertTree := (.dual 10000 [(278,p 0x2eb96941324e610728839069a3082),(555,p 0x2eb96941324e61072873906922082),(278,p 0x2eb96941320e61072873906922082),(93,p 0x5d725280a1082),(1018,p 0x1725290a1082)] [])
theorem t8292_ok : checkTreeNode 12 85 7 [1,0,0,4,5,6,0,3,0,0,2] [] [] t8292 = true := by
  decide +kernel
def t8291 : CertTree := (.dual 10001 [(625,p 0x2eb9694174c8314398818c3162882),(208,p 0x175cb4a08a2398a18c4162882),(209,p 0x175cb4a08a2398a18c4122082),(208,p 0x175cb4a089e318a18c4122082),(417,p 0x16a50f18c60a1082)] [])
theorem t8291_ok : checkTreeNode 12 85 7 [1,0,6,4,5,0,0,3,0,0,2] [] [] t8291 = true := by
  decide +kernel
def t8290 : CertTree := (.advance 0 2 t17779)
theorem t8290_ok : checkTreeNode 12 85 7 [1,6,0,4,5,0,0,3,0,0,2] [] [] t8290 = true := by
  dsimp only [t8290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17779_ok]
  decide +kernel
def t8289 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873106962882),(1,p 0x5d72d282688e62863105922082),(2,p 0x5d72d282288e62863104922082),(3,p 0xb9694913c631438e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t8289_ok : checkTreeNode 12 85 7 [1,0,0,4,5,0,0,3,0,0,2] [6] [] t8289 = true := by
  decide +kernel
def t3139 : CertTree := (.dual 9998 [(270,p 0x5cb5245a905d34c82906962882),(135,p 0x5cb5245a905533c62905922082),(676,p 0x5cb5245a904d13462905922082),(405,p 0x5cb5245a904d134629048e1882),(406,p 0x14a50d14a50a1082),(270,p 0x14a50a1082)] [])
theorem t3139_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,3,5,0,2] [] [] t3139 = true := by
  decide +kernel
def t3138 : CertTree := (.branch false t8303 [(1,t8304),(2,t8305),(4,t8306),(5,t8307),(8,t8308),(9,t8309)])
theorem t3138_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,5,3,0,0,2] [] [] t3138 = true := by
  dsimp only [t3138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8303_ok,t8304_ok,t8305_ok,t8306_ok,t8307_ok,t8308_ok,t8309_ok]
  decide +kernel
def t3137 : CertTree := (.branch false t8296 [(1,t8297),(2,t8298),(4,t8299),(6,t8300),(8,t8301),(9,t8302)])
theorem t3137_ok : checkTreeNode 12 85 6 [1,0,0,4,0,5,0,3,0,0,2] [] [] t3137 = true := by
  dsimp only [t3137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8296_ok,t8297_ok,t8298_ok,t8299_ok,t8300_ok,t8301_ok,t8302_ok]
  decide +kernel
def t3136 : CertTree := (.branch false t8289 [(1,t8290),(2,t8291),(5,t8292),(6,t8293),(8,t8294),(9,t8295)])
theorem t3136_ok : checkTreeNode 12 85 6 [1,0,0,4,5,0,0,3,0,0,2] [] [] t3136 = true := by
  dsimp only [t3136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8289_ok,t8290_ok,t8291_ok,t8292_ok,t8293_ok,t8294_ok,t8295_ok]
  decide +kernel
end Pure12L85
