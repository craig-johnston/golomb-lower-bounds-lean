import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t184234 : CertTree := (.conflictDup 4 7 7 11)
theorem t184234_ok : checkTreeNode 12 85 13 [5,1,0,0,3,8,12,4,10,7,2] [] [] t184234 = true := by
  decide +kernel
def t184233 : CertTree := (.conflictDup 3 6 7 11)
theorem t184233_ok : checkTreeNode 12 85 13 [5,1,0,12,3,8,0,4,10,7,2] [] [] t184233 = true := by
  decide +kernel
def t184232 : CertTree := (.dual 4 [(1,p 0x4473982908),(1,p 0x739c2908)] [])
theorem t184232_ok : checkTreeNode 12 85 13 [5,1,12,0,3,8,0,4,10,7,2] [] [] t184232 = true := by
  decide +kernel
def t184231 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t184231_ok : checkTreeNode 12 85 13 [5,1,0,0,3,8,0,4,10,7,2] [12] [] t184231 = true := by
  decide +kernel
def t184230 : CertTree := (.conflictDup 4 7 8 11)
theorem t184230_ok : checkTreeNode 12 85 13 [5,1,0,0,3,8,10,4,12,7,2] [] [] t184230 = true := by
  decide +kernel
def t184229 : CertTree := (.dual 16 [(1,p 0x172d2816938b4985a4a3c718830c2),(1,p 0x25290e18c4)] [])
theorem t184229_ok : checkTreeNode 12 85 13 [5,1,0,12,3,8,10,4,0,7,2] [] [] t184229 = true := by
  decide +kernel
def t184228 : CertTree := (.conflictDup 0 3 5 7)
theorem t184228_ok : checkTreeNode 12 85 13 [5,1,12,0,3,8,10,4,0,7,2] [] [] t184228 = true := by
  decide +kernel
def t184227 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184227_ok : checkTreeNode 12 85 13 [5,1,0,0,3,8,10,4,0,7,2] [12] [] t184227 = true := by
  decide +kernel
def t184226 : CertTree := (.conflictDup 0 3 6 8)
theorem t184226_ok : checkTreeNode 12 85 13 [5,1,10,0,3,0,4,12,8,7,2] [] [] t184226 = true := by
  decide +kernel
def t184225 : CertTree := (.conflictDup 4 6 8 10)
theorem t184225_ok : checkTreeNode 12 85 13 [5,1,10,0,3,12,4,0,8,7,2] [] [] t184225 = true := by
  decide +kernel
def t184224 : CertTree := (.conflictDup 3 5 8 10)
theorem t184224_ok : checkTreeNode 12 85 13 [5,1,10,12,3,0,4,0,8,7,2] [] [] t184224 = true := by
  decide +kernel
def t184223 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t184223_ok : checkTreeNode 12 85 13 [5,1,10,0,3,0,4,0,8,7,2] [12] [] t184223 = true := by
  decide +kernel
def t154667 : CertTree := (.branch false t184231 [(2,t184232),(3,t184233),(6,t184234)])
theorem t154667_ok : checkTreeNode 12 85 12 [5,1,0,0,3,8,0,4,10,7,2] [] [] t154667 = true := by
  dsimp only [t154667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184231_ok,t184232_ok,t184233_ok,t184234_ok]
  decide +kernel
def t154666 : CertTree := (.branch false t184227 [(2,t184228),(3,t184229),(8,t184230)])
theorem t154666_ok : checkTreeNode 12 85 12 [5,1,0,0,3,8,10,4,0,7,2] [] [] t154666 = true := by
  dsimp only [t154666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184227_ok,t184228_ok,t184229_ok,t184230_ok]
  decide +kernel
def t154665 : CertTree := (.conflictDup 6 8 8 10)
theorem t154665_ok : checkTreeNode 12 85 12 [5,1,0,10,3,0,4,11,8,7,2] [] [] t154665 = true := by
  decide +kernel
def t154664 : CertTree := (.conflictDup 5 7 8 10)
theorem t154664_ok : checkTreeNode 12 85 12 [5,1,0,10,3,11,4,0,8,7,2] [] [] t154664 = true := by
  decide +kernel
def t154663 : CertTree := (.conflictDup 0 3 8 11)
theorem t154663_ok : checkTreeNode 12 85 12 [5,1,11,10,3,0,4,0,8,7,2] [] [] t154663 = true := by
  decide +kernel
def t154662 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154662_ok : checkTreeNode 12 85 12 [5,1,0,10,3,0,4,0,8,7,2] [11] [] t154662 = true := by
  decide +kernel
def t154661 : CertTree := (.branch false t184223 [(3,t184224),(5,t184225),(7,t184226)])
theorem t154661_ok : checkTreeNode 12 85 12 [5,1,10,0,3,0,4,0,8,7,2] [] [] t154661 = true := by
  dsimp only [t154661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184223_ok,t184224_ok,t184225_ok,t184226_ok]
  decide +kernel
def t114704 : CertTree := (.advance 4 6 t154667)
theorem t114704_ok : checkTreeNode 12 85 11 [5,1,0,0,3,8,0,4,10,7,2] [] [] t114704 = true := by
  dsimp only [t114704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154667_ok]
  decide +kernel
def t114703 : CertTree := (.advance 4 6 t154666)
theorem t114703_ok : checkTreeNode 12 85 11 [5,1,0,0,3,8,10,4,0,7,2] [] [] t114703 = true := by
  dsimp only [t114703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154666_ok]
  decide +kernel
def t114702 : CertTree := (.dual 33 [(2,p 0x5cb4a0b92730939441c834618830c2),(1,p 0x2e5a504c839841ca2c518828c2),(4,p 0x4a52)] [])
theorem t114702_ok : checkTreeNode 12 85 11 [5,1,0,10,3,8,0,4,0,7,2] [] [] t114702 = true := by
  decide +kernel
def t114701 : CertTree := (.conflictDup 1 3 4 6)
theorem t114701_ok : checkTreeNode 12 85 11 [5,1,10,0,3,8,0,4,0,7,2] [] [] t114701 = true := by
  decide +kernel
def t114700 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t114700_ok : checkTreeNode 12 85 11 [5,1,0,0,3,8,0,4,0,7,2] [10] [] t114700 = true := by
  decide +kernel
def t114699 : CertTree := (.dual 10000 [(417,p 0x992628f2c518828c2),(416,p 0x890628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t114699_ok : checkTreeNode 12 85 11 [5,1,0,0,3,0,4,10,8,7,2] [] [] t114699 = true := by
  decide +kernel
def t114698 : CertTree := (.conflictDup 4 7 8 11)
theorem t114698_ok : checkTreeNode 12 85 11 [5,1,0,0,3,10,4,0,8,7,2] [] [] t114698 = true := by
  decide +kernel
def t114697 : CertTree := (.branch false t154662 [(2,t154663),(5,t154664),(7,t154665)])
theorem t114697_ok : checkTreeNode 12 85 11 [5,1,0,10,3,0,4,0,8,7,2] [] [] t114697 = true := by
  dsimp only [t114697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154662_ok,t154663_ok,t154664_ok,t154665_ok]
  decide +kernel
def t114696 : CertTree := (.advance 1 3 t154661)
theorem t114696_ok : checkTreeNode 12 85 11 [5,1,10,0,3,0,4,0,8,7,2] [] [] t114696 = true := by
  dsimp only [t114696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154661_ok]
  decide +kernel
def t114695 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t114695_ok : checkTreeNode 12 85 11 [5,1,0,0,3,0,4,0,8,7,2] [10] [] t114695 = true := by
  decide +kernel
def t114694 : CertTree := (.dual 10000 [(588,p 0x2e520e44831468a41852082902),(1177,p 0x1321071e398a2c420c2104),(1176,p 0x8420318c)] [])
theorem t114694_ok : checkTreeNode 12 85 11 [5,1,7,0,3,0,4,0,10,9,2] [] [] t114694 = true := by
  decide +kernel
def t114693 : CertTree := (.dual 9 [(1,p 0x5cb4a04a4e44831468a41852082902),(2,p 0x94a4318c)] [])
theorem t114693_ok : checkTreeNode 12 85 11 [5,1,7,0,3,0,4,10,0,9,2] [] [] t114693 = true := by
  decide +kernel
def t114692 : CertTree := (.conflictDup 0 3 4 6)
theorem t114692_ok : checkTreeNode 12 85 11 [5,1,7,0,3,10,4,0,0,9,2] [] [] t114692 = true := by
  decide +kernel
def t114691 : CertTree := (.conflictDup 0 3 3 5)
theorem t114691_ok : checkTreeNode 12 85 11 [5,1,7,10,3,0,4,0,0,9,2] [] [] t114691 = true := by
  decide +kernel
def t114690 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t114690_ok : checkTreeNode 12 85 11 [5,1,7,0,3,0,4,0,0,9,2] [10] [] t114690 = true := by
  decide +kernel
def t75512 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75512_ok : checkTreeNode 12 85 10 [5,1,0,0,3,0,7,9,4,8,2] [] [] t75512 = true := by
  decide +kernel
def t75511 : CertTree := (.conflictDup 4 6 8 10)
theorem t75511_ok : checkTreeNode 12 85 10 [5,1,0,0,3,9,7,0,4,8,2] [] [] t75511 = true := by
  decide +kernel
def t75510 : CertTree := (.conflictDup 3 5 8 10)
theorem t75510_ok : checkTreeNode 12 85 10 [5,1,0,9,3,0,7,0,4,8,2] [] [] t75510 = true := by
  decide +kernel
def t75509 : CertTree := (.conflictDup 1 3 9 11)
theorem t75509_ok : checkTreeNode 12 85 10 [5,1,9,0,3,0,7,0,4,8,2] [] [] t75509 = true := by
  decide +kernel
def t75508 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t75508_ok : checkTreeNode 12 85 10 [5,1,0,0,3,0,7,0,4,8,2] [9] [] t75508 = true := by
  decide +kernel
def t75507 : CertTree := (.branch false t114700 [(2,t114701),(3,t114702),(6,t114703),(8,t114704)])
theorem t75507_ok : checkTreeNode 12 85 10 [5,1,0,0,3,8,0,4,0,7,2] [] [] t75507 = true := by
  dsimp only [t75507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114700_ok,t114701_ok,t114702_ok,t114703_ok,t114704_ok]
  decide +kernel
def t75506 : CertTree := (.branch false t114695 [(2,t114696),(3,t114697),(5,t114698),(7,t114699)])
theorem t75506_ok : checkTreeNode 12 85 10 [5,1,0,0,3,0,4,0,8,7,2] [] [] t75506 = true := by
  dsimp only [t75506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114695_ok,t114696_ok,t114697_ok,t114698_ok,t114699_ok]
  decide +kernel
def t75505 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t75505_ok : checkTreeNode 12 85 10 [5,1,0,0,3,0,4,9,7,8,2] [] [] t75505 = true := by
  decide +kernel
def t75504 : CertTree := (.dual 9999 [(769,p 0x172d0710830f2c518820c2),(769,p 0x890838b1c318818c2),(770,p 0x44841c58e18c4)] [])
theorem t75504_ok : checkTreeNode 12 85 10 [5,1,0,0,3,9,4,0,7,8,2] [] [] t75504 = true := by
  decide +kernel
def t75503 : CertTree := (.dual 9999 [(333,p 0x2e5a0e4c8314398834518828c2),(667,p 0x2e520e44831439882c518828c2),(333,p 0x10840f1cc50e18c4)] [])
theorem t75503_ok : checkTreeNode 12 85 10 [5,1,0,9,3,0,4,0,7,8,2] [] [] t75503 = true := by
  decide +kernel
def t75502 : CertTree := (.conflictDup 1 3 9 11)
theorem t75502_ok : checkTreeNode 12 85 10 [5,1,9,0,3,0,4,0,7,8,2] [] [] t75502 = true := by
  decide +kernel
def t75501 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t75501_ok : checkTreeNode 12 85 10 [5,1,0,0,3,0,4,0,7,8,2] [9] [] t75501 = true := by
  decide +kernel
def t75500 : CertTree := (.branch false t114690 [(3,t114691),(5,t114692),(7,t114693),(8,t114694)])
theorem t75500_ok : checkTreeNode 12 85 10 [5,1,7,0,3,0,4,0,0,9,2] [] [] t75500 = true := by
  dsimp only [t75500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114690_ok,t114691_ok,t114692_ok,t114693_ok,t114694_ok]
  decide +kernel
def t75499 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t75499_ok : checkTreeNode 12 85 10 [5,1,7,0,3,0,4,0,9,0,2] [] [] t75499 = true := by
  decide +kernel
def t75498 : CertTree := (.conflictDup 0 3 6 8)
theorem t75498_ok : checkTreeNode 12 85 10 [5,1,7,0,3,0,4,9,0,0,2] [] [] t75498 = true := by
  decide +kernel
def t75497 : CertTree := (.conflictDup 0 3 5 7)
theorem t75497_ok : checkTreeNode 12 85 10 [5,1,7,0,3,9,4,0,0,0,2] [] [] t75497 = true := by
  decide +kernel
def t75496 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t75496_ok : checkTreeNode 12 85 10 [5,1,7,9,3,0,4,0,0,0,2] [] [] t75496 = true := by
  decide +kernel
def t75495 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t75495_ok : checkTreeNode 12 85 10 [5,1,7,0,3,0,4,0,0,0,2] [9] [] t75495 = true := by
  decide +kernel
def t40643 : CertTree := (.branch false t75508 [(2,t75509),(3,t75510),(5,t75511),(7,t75512)])
theorem t40643_ok : checkTreeNode 12 85 9 [5,1,0,0,3,0,7,0,4,8,2] [] [] t40643 = true := by
  dsimp only [t40643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75508_ok,t75509_ok,t75510_ok,t75511_ok,t75512_ok]
  decide +kernel
def t40642 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t40642_ok : checkTreeNode 12 85 9 [5,1,0,0,3,0,7,8,4,0,2] [] [] t40642 = true := by
  decide +kernel
def t40641 : CertTree := (.dual 10000 [(588,p 0x172d492e5a0e290612828f34618828c2),(588,p 0x172d4912840d1c318818c2),(589,p 0x172d4912840b1c318818c2)] [])
theorem t40641_ok : checkTreeNode 12 85 9 [5,1,0,0,3,8,7,0,4,0,2] [] [] t40641 = true := by
  decide +kernel
def t40640 : CertTree := (.dual 25 [(1,p 0x172d492e5a0e4c831439882c518828c2),(2,p 0x172d492e4a0e44731439882c518820c2),(2,p 0xb528318c)] [])
theorem t40640_ok : checkTreeNode 12 85 9 [5,1,0,8,3,0,7,0,4,0,2] [] [] t40640 = true := by
  decide +kernel
def t40639 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t40639_ok : checkTreeNode 12 85 9 [5,1,8,0,3,0,7,0,4,0,2] [] [] t40639 = true := by
  decide +kernel
def t40638 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t40638_ok : checkTreeNode 12 85 9 [5,1,0,0,3,0,7,0,4,0,2] [8] [] t40638 = true := by
  decide +kernel
def t40637 : CertTree := (.dual 4 [(1,p 0x1134631458e18c4),(1,p 0xf34631458e18c4)] [])
theorem t40637_ok : checkTreeNode 12 85 9 [5,1,0,0,3,0,0,4,8,7,2] [] [] t40637 = true := by
  decide +kernel
def t40636 : CertTree := (.dual 20 [(2,p 0xb96940b49c990628f2c518828c2),(1,p 0xd18c50e18c4)] [])
theorem t40636_ok : checkTreeNode 12 85 9 [5,1,0,0,3,0,8,4,0,7,2] [] [] t40636 = true := by
  decide +kernel
def t40635 : CertTree := (.advance 9 11 t75507)
theorem t40635_ok : checkTreeNode 12 85 9 [5,1,0,0,3,8,0,4,0,7,2] [] [] t40635 = true := by
  dsimp only [t40635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75507_ok]
  decide +kernel
def t40634 : CertTree := (.dual 10001 [(556,p 0xb9694174c8314398834518828c2),(555,p 0xb96941344831431882c518820c2),(278,p 0x1325281a318a)] [])
theorem t40634_ok : checkTreeNode 12 85 9 [5,1,0,8,3,0,0,4,0,7,2] [] [] t40634 = true := by
  decide +kernel
def t40633 : CertTree := (.conflictDup 1 3 9 11)
theorem t40633_ok : checkTreeNode 12 85 9 [5,1,8,0,3,0,0,4,0,7,2] [] [] t40633 = true := by
  decide +kernel
def t40632 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t40632_ok : checkTreeNode 12 85 9 [5,1,0,0,3,0,0,4,0,7,2] [8] [] t40632 = true := by
  decide +kernel
def t40631 : CertTree := (.advance 9 11 t75506)
theorem t40631_ok : checkTreeNode 12 85 9 [5,1,0,0,3,0,4,0,8,7,2] [] [] t40631 = true := by
  dsimp only [t40631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75506_ok]
  decide +kernel
def t40630 : CertTree := (.dual 9999 [(476,p 0xb96940b49c992628f2c518828c2),(476,p 0xb96940b49c890628f2c518828c2),(477,p 0x94a478c62891c318818c2)] [])
theorem t40630_ok : checkTreeNode 12 85 9 [5,1,0,0,3,0,4,8,0,7,2] [] [] t40630 = true := by
  decide +kernel
def t40629 : CertTree := (.dual 10000 [(106,p 0xbae5a0e2d0616829144718838c2),(639,p 0xbae5a0e210610828f2c518828c2),(851,p 0x2e890838b1c318818c2),(106,p 0x4a52)] [])
theorem t40629_ok : checkTreeNode 12 85 9 [5,1,0,0,3,8,4,0,0,7,2] [] [] t40629 = true := by
  decide +kernel
def t40628 : CertTree := (.dual 10000 [(1111,p 0xbae520e44831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t40628_ok : checkTreeNode 12 85 9 [5,1,0,8,3,0,4,0,0,7,2] [] [] t40628 = true := by
  decide +kernel
def t40627 : CertTree := (.conflictDup 1 3 9 11)
theorem t40627_ok : checkTreeNode 12 85 9 [5,1,8,0,3,0,4,0,0,7,2] [] [] t40627 = true := by
  decide +kernel
def t40626 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t40626_ok : checkTreeNode 12 85 9 [5,1,0,0,3,0,4,0,0,7,2] [8] [] t40626 = true := by
  decide +kernel
def t40625 : CertTree := (.branch false t75501 [(2,t75502),(3,t75503),(5,t75504),(7,t75505)])
theorem t40625_ok : checkTreeNode 12 85 9 [5,1,0,0,3,0,4,0,7,8,2] [] [] t40625 = true := by
  dsimp only [t40625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75501_ok,t75502_ok,t75503_ok,t75504_ok,t75505_ok]
  decide +kernel
def t40624 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40624_ok : checkTreeNode 12 85 9 [5,1,0,0,3,0,4,8,7,0,2] [] [] t40624 = true := by
  decide +kernel
def t40623 : CertTree := (.dual 10000 [(588,p 0x172d492e5a0e290612828f34618828c2),(588,p 0x172d4912840d1c318818c2),(589,p 0x172d4912840b1c318818c2)] [])
theorem t40623_ok : checkTreeNode 12 85 9 [5,1,0,0,3,8,4,0,7,0,2] [] [] t40623 = true := by
  decide +kernel
def t40622 : CertTree := (.dual 25 [(1,p 0x172d492e5a0e4c831439882c518828c2),(2,p 0x172d492e4a0e44731439882c518820c2),(2,p 0xb528318c)] [])
theorem t40622_ok : checkTreeNode 12 85 9 [5,1,0,8,3,0,4,0,7,0,2] [] [] t40622 = true := by
  decide +kernel
def t40621 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t40621_ok : checkTreeNode 12 85 9 [5,1,8,0,3,0,4,0,7,0,2] [] [] t40621 = true := by
  decide +kernel
def t40620 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t40620_ok : checkTreeNode 12 85 9 [5,1,0,0,3,0,4,0,7,0,2] [8] [] t40620 = true := by
  decide +kernel
def t40619 : CertTree := (.branch false t75495 [(3,t75496),(5,t75497),(7,t75498),(8,t75499),(9,t75500)])
theorem t40619_ok : checkTreeNode 12 85 9 [5,1,7,0,3,0,4,0,0,0,2] [] [] t40619 = true := by
  dsimp only [t40619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75495_ok,t75496_ok,t75497_ok,t75498_ok,t75499_ok,t75500_ok]
  decide +kernel
def t19977 : CertTree := (.dual 2 [(1,p 0x4cf34631458e18c4)] [])
theorem t19977_ok : checkTreeNode 12 85 8 [5,1,0,0,3,0,0,0,4,7,2] [] [] t19977 = true := by
  decide +kernel
def t19976 : CertTree := (.dual 9999 [(714,p 0x2e5a922d482e992628f34618828c2),(715,p 0x2e5a9229482268c628b1c318818c2)] [])
theorem t19976_ok : checkTreeNode 12 85 8 [5,1,0,0,3,0,0,7,4,0,2] [] [] t19976 = true := by
  decide +kernel
def t19975 : CertTree := (.branch false t40638 [(2,t40639),(3,t40640),(5,t40641),(7,t40642),(9,t40643)])
theorem t19975_ok : checkTreeNode 12 85 8 [5,1,0,0,3,0,7,0,4,0,2] [] [] t19975 = true := by
  dsimp only [t19975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40638_ok,t40639_ok,t40640_ok,t40641_ok,t40642_ok,t40643_ok]
  decide +kernel
def t19974 : CertTree := (.dual 16 [(1,p 0x2e5a925d724e612728f34618828c2),(1,p 0x172d492678e730b1c318818c2),(1,p 0xb96a4933c739858e18c4)] [])
theorem t19974_ok : checkTreeNode 12 85 8 [5,1,0,0,3,7,0,0,4,0,2] [] [] t19974 = true := by
  decide +kernel
def t19973 : CertTree := (.dual 10000 [(536,p 0x2e5a925d74c8314398834518828c2),(535,p 0x2e5a925d33c731439882c518820c2),(179,p 0x172d492679a318a18c40e18c4),(179,p 0x172d492279a318a),(357,p 0xb52889e318c),(178,p 0x2d4a1e318c)] [])
theorem t19973_ok : checkTreeNode 12 85 8 [5,1,0,7,3,0,0,0,4,0,2] [] [] t19973 = true := by
  decide +kernel
def t19972 : CertTree := (.dual 10002 [(156,p 0x2e5a925d74c931478c41862083102),(290,p 0x2e5a925d74c931468a41852082902),(358,p 0x2e5a925d344731468a41852082902),(1071,p 0x2e5a924cf3c63142908)] [])
theorem t19972_ok : checkTreeNode 12 85 8 [5,1,7,0,3,0,0,0,4,0,2] [] [] t19972 = true := by
  decide +kernel
def t19971 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t19971_ok : checkTreeNode 12 85 8 [5,1,0,0,3,0,0,0,4,0,2] [7] [] t19971 = true := by
  decide +kernel
def t19970 : CertTree := (.branch false t40632 [(2,t40633),(3,t40634),(5,t40635),(6,t40636),(8,t40637)])
theorem t19970_ok : checkTreeNode 12 85 8 [5,1,0,0,3,0,0,4,0,7,2] [] [] t19970 = true := by
  dsimp only [t19970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40632_ok,t40633_ok,t40634_ok,t40635_ok,t40636_ok,t40637_ok]
  decide +kernel
def t19969 : CertTree := (.dual 9999 [(714,p 0x2e5a922d482e992628f34618828c2),(715,p 0x2e5a9229482268c628b1c318818c2)] [])
theorem t19969_ok : checkTreeNode 12 85 8 [5,1,0,0,3,0,0,4,7,0,2] [] [] t19969 = true := by
  decide +kernel
def t19968 : CertTree := (.dual 10000 [(185,p 0x2eb96940b49c992628f2c518828c2),(371,p 0x2eb96940a49c990628f2c518828c2),(370,p 0x2eb96940a49c890628d2c518828c2),(555,p 0x175494a078e628b1c318818c2)] [])
theorem t19968_ok : checkTreeNode 12 85 8 [5,1,0,0,3,0,7,4,0,0,2] [] [] t19968 = true := by
  decide +kernel
def t19967 : CertTree := (.dual 10003 [(952,p 0x2eb96941320e610728d2c518820c2),(477,p 0x2eb96941320e610728d24418818c2)] [])
theorem t19967_ok : checkTreeNode 12 85 8 [5,1,0,0,3,7,0,4,0,0,2] [] [] t19967 = true := by
  decide +kernel
def t19966 : CertTree := (.dual 10000 [(833,p 0x2eb96941344831439882c518828c2),(278,p 0x2eb96941344731431882c518828c2),(1667,p 0x1725291e318c)] [])
theorem t19966_ok : checkTreeNode 12 85 8 [5,1,0,7,3,0,0,4,0,0,2] [] [] t19966 = true := by
  decide +kernel
def t19965 : CertTree := (.dual 10000 [(1111,p 0x2eb96941344831468a41852082902),(556,p 0x174c94a089a318a),(1111,p 0x1725291e318c)] [])
theorem t19965_ok : checkTreeNode 12 85 8 [5,1,7,0,3,0,0,4,0,0,2] [] [] t19965 = true := by
  decide +kernel
def t19964 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t19964_ok : checkTreeNode 12 85 8 [5,1,0,0,3,0,0,4,0,0,2] [7] [] t19964 = true := by
  decide +kernel
def t19963 : CertTree := (.branch false t40626 [(2,t40627),(3,t40628),(5,t40629),(7,t40630),(8,t40631)])
theorem t19963_ok : checkTreeNode 12 85 8 [5,1,0,0,3,0,4,0,0,7,2] [] [] t19963 = true := by
  dsimp only [t19963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40626_ok,t40627_ok,t40628_ok,t40629_ok,t40630_ok,t40631_ok]
  decide +kernel
def t19962 : CertTree := (.branch false t40620 [(2,t40621),(3,t40622),(5,t40623),(7,t40624),(9,t40625)])
theorem t19962_ok : checkTreeNode 12 85 8 [5,1,0,0,3,0,4,0,7,0,2] [] [] t19962 = true := by
  dsimp only [t19962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40620_ok,t40621_ok,t40622_ok,t40623_ok,t40624_ok,t40625_ok]
  decide +kernel
def t19961 : CertTree := (.dual 10000 [(185,p 0x2eb96940b49c992628f2c518828c2),(371,p 0x2eb96940a49c990628f2c518828c2),(370,p 0x2eb96940a49c890628d2c518828c2),(555,p 0x175494a078e628b1c318818c2)] [])
theorem t19961_ok : checkTreeNode 12 85 8 [5,1,0,0,3,0,4,7,0,0,2] [] [] t19961 = true := by
  decide +kernel
def t19960 : CertTree := (.dual 10003 [(388,p 0x2ebae5a0e2d061682933c718838c2),(33,p 0x2ebae5a0e25061282913c718838c2),(129,p 0x175d1210710830b1c318818c2),(971,p 0xbae890838b1c318818c2),(129,p 0xba6890838b1c318818c2)] [])
theorem t19960_ok : checkTreeNode 12 85 8 [5,1,0,0,3,7,4,0,0,0,2] [] [] t19960 = true := by
  decide +kernel
def t19959 : CertTree := (.dual 9 [(1,p 0x2ebae520e44831439882c518828c2),(1,p 0x5c94a4318c)] [])
theorem t19959_ok : checkTreeNode 12 85 8 [5,1,0,7,3,0,4,0,0,0,2] [] [] t19959 = true := by
  decide +kernel
def t19958 : CertTree := (.advance 1 3 t40619)
theorem t19958_ok : checkTreeNode 12 85 8 [5,1,7,0,3,0,4,0,0,0,2] [] [] t19958 = true := by
  dsimp only [t19958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40619_ok]
  decide +kernel
def t19957 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t19957_ok : checkTreeNode 12 85 8 [5,1,0,0,3,0,4,0,0,0,2] [7] [] t19957 = true := by
  decide +kernel
def t9126 : CertTree := (.branch false t19971 [(2,t19972),(3,t19973),(5,t19974),(6,t19975),(7,t19976),(9,t19977)])
theorem t9126_ok : checkTreeNode 12 85 7 [5,1,0,0,3,0,0,0,4,0,2] [] [] t9126 = true := by
  dsimp only [t9126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19971_ok,t19972_ok,t19973_ok,t19974_ok,t19975_ok,t19976_ok,t19977_ok]
  decide +kernel
def t9125 : CertTree := (.branch false t19964 [(2,t19965),(3,t19966),(5,t19967),(6,t19968),(8,t19969),(9,t19970)])
theorem t9125_ok : checkTreeNode 12 85 7 [5,1,0,0,3,0,0,4,0,0,2] [] [] t9125 = true := by
  dsimp only [t9125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19964_ok,t19965_ok,t19966_ok,t19967_ok,t19968_ok,t19969_ok,t19970_ok]
  decide +kernel
def t9124 : CertTree := (.branch false t19957 [(2,t19958),(3,t19959),(5,t19960),(7,t19961),(8,t19962),(9,t19963)])
theorem t9124_ok : checkTreeNode 12 85 7 [5,1,0,0,3,0,4,0,0,0,2] [] [] t9124 = true := by
  dsimp only [t9124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19957_ok,t19958_ok,t19959_ok,t19960_ok,t19961_ok,t19962_ok,t19963_ok]
  decide +kernel
def t3492 : CertTree := (.dual 10002 [(488,p 0x175d320c51e68a310b),(488,p 0x1344f18c5163863107),(731,p 0x133cd18c5163863107),(488,p 0x113cd18c5163863107),(1220,p 0x44f18c6084205)] [])
theorem t3492_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,0,0,5,4,2] [] [] t3492 = true := by
  decide +kernel
def t3491 : CertTree := (.dual 10003 [(455,p 0x2e5a5055120c51a58a3109),(454,p 0x2e5a504d120c51a58a3109),(455,p 0x2e5a504d120c51a4883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t3491_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,0,5,0,4,2] [] [] t3491 = true := by
  decide +kernel
def t3490 : CertTree := (.dual 10000 [(286,p 0x2eb96839320c51e58a310b),(285,p 0x2eb94839120c51e58a310b),(286,p 0x2eb94839120c51e58a3109),(286,p 0x2e890838f1cc5163863107),(571,p 0x2e890838f18c5163863107),(1715,p 0x5)] [])
theorem t3490_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,5,0,0,4,2] [] [] t3490 = true := by
  decide +kernel
def t3489 : CertTree := (.dual 9998 [(68,p 0x2ebae59cc2ce52278e310d),(206,p 0x2ebae59cc2ce52268c310d),(68,p 0x2ebae59cc28e52268c310d),(480,p 0x2eba241cc1ce51a58a3107),(342,p 0x2e99e39cc1ce51a3863107),(685,p 0x4d11ce7123863105),(2055,p 0x5)] [])
theorem t3489_ok : checkTreeNode 12 85 6 [0,1,0,0,3,5,0,0,0,4,2] [] [] t3489 = true := by
  decide +kernel
def t3488 : CertTree := (.dual 10003 [(81,p 0x2ebae990628731068c310d),(651,p 0x2ebae990628731068a310b),(81,p 0x2eba688e628731068a310b),(163,p 0x2eba688e62863105883109),(81,p 0x2ea9e78e62863105883109),(163,p 0x5a523cd18c50c6205),(4552,p 0x3)] [])
theorem t3488_ok : checkTreeNode 12 85 6 [0,1,0,5,3,0,0,0,0,4,2] [] [] t3488 = true := by
  decide +kernel
def t3487 : CertTree := (.conflictDup 1 3 9 11)
theorem t3487_ok : checkTreeNode 12 85 6 [0,1,5,0,3,0,0,0,0,4,2] [] [] t3487 = true := by
  decide +kernel
def t3486 : CertTree := (.conflictDup 0 2 9 11)
theorem t3486_ok : checkTreeNode 12 85 6 [5,1,0,0,3,0,0,0,0,4,2] [] [] t3486 = true := by
  decide +kernel
def t3485 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e68a310b),(1,p 0x5d74d11cc51a5883109),(2,p 0x5d74511cc51a4883109),(3,p 0x5d144f18c5163863107),(1,p 0x44f18c6084205),(15,p 0x3)] [])
theorem t3485_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,0,0,0,4,2] [5] [] t3485 = true := by
  decide +kernel
def t3484 : CertTree := (.dual 10002 [(488,p 0x175d320c51e68a310b),(488,p 0x1344f18c5163863107),(731,p 0x133cd18c5163863107),(488,p 0x113cd18c5163863107),(1220,p 0x44f18c6084205)] [])
theorem t3484_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,0,0,4,5,2] [] [] t3484 = true := by
  decide +kernel
def t3483 : CertTree := (.dual 10003 [(93,p 0x5cb5245a905d324c51e68a310b),(561,p 0x5cb5245a905d320c51e68a310b),(94,p 0x5cb5245a905d320c51e58a310b),(327,p 0x2e5a923cf1cc5163863107),(514,p 0x2e5a923cd18c5163863107),(93,p 0xb96a48f3463145863185),(94,p 0x1729490e7385),(3271,p 0x3)] [])
theorem t3483_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,0,5,4,0,2] [] [] t3483 = true := by
  decide +kernel
def t3482 : CertTree := (.dual 10003 [(252,p 0x5cb524b96839320c51e68a310b),(503,p 0x5cb524b9683911cc51e58a310b),(31,p 0x5cb524b92838f1cc51e58a310b),(786,p 0x5cb524990838f1cc5163863107),(158,p 0x172d4910840f1cc5163863105)] [])
theorem t3482_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,5,0,4,0,2] [] [] t3482 = true := by
  decide +kernel
def t3481 : CertTree := (.dual 10000 [(570,p 0x5cb524bae49cc24e51e68c310d),(302,p 0x5cb524ba239cc1ce51a3863107),(168,p 0x5cb52499e39cc1ce51a3863107),(269,p 0x5cb52499e39cc1ce5163863107),(168,p 0x2e5a924cf1ce6163863105),(134,p 0xb96a4931ce7123863105),(168,p 0xb96a4911ce7123863105)] [])
theorem t3481_ok : checkTreeNode 12 85 6 [0,1,0,0,3,5,0,0,4,0,2] [] [] t3481 = true := by
  decide +kernel
def t3480 : CertTree := (.dual 10003 [(81,p 0x5cb524bae990628731068c310d),(651,p 0x5cb524bae990628731068a310b),(81,p 0x5cb524ba688e628731068a310b),(163,p 0x5cb524ba688e62863105883109),(81,p 0x5cb524a9e78e62863105883109),(163,p 0x2e5a923cd18c50c6205),(4552,p 0x3)] [])
theorem t3480_ok : checkTreeNode 12 85 6 [0,1,0,5,3,0,0,0,4,0,2] [] [] t3480 = true := by
  decide +kernel
def t3479 : CertTree := (.dual 10003 [(93,p 0x5cb524bae992628f18830a410b),(561,p 0x5cb524bae990628f18830a410b),(94,p 0x5cb524bae990628f14830a410b),(327,p 0xb96a4933cf1cc50a4207),(514,p 0xb96a4933cd18c50a4207),(93,p 0x2e5a923cd18c50a4205),(94,p 0x1729490e7385),(3271,p 0x3)] [])
theorem t3479_ok : checkTreeNode 12 85 6 [0,1,5,0,3,0,0,0,4,0,2] [] [] t3479 = true := by
  decide +kernel
def t3478 : CertTree := (.advance 0 2 t9126)
theorem t3478_ok : checkTreeNode 12 85 6 [5,1,0,0,3,0,0,0,4,0,2] [] [] t3478 = true := by
  dsimp only [t3478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9126_ok]
  decide +kernel
def t3477 : CertTree := (.dual 48 [(2,p 0xb96a4975d320c51e68a310b),(1,p 0xb96a4974d11cc51a5883109),(2,p 0xb96a4974511cc51a4883109),(3,p 0xb96a49144f18c5163863107),(1,p 0x5a9444f18c6084205),(15,p 0x3)] [])
theorem t3477_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,0,0,4,0,2] [5] [] t3477 = true := by
  decide +kernel
def t3476 : CertTree := (.dual 7 [(1,p 0x2e5a504d120c51a58a3107)] [])
theorem t3476_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,0,4,0,5,2] [] [] t3476 = true := by
  decide +kernel
def t3475 : CertTree := (.dual 10003 [(93,p 0x5cb5245a905d324c51e68a310b),(561,p 0x5cb5245a905d320c51e68a310b),(94,p 0x5cb5245a905d320c51e58a310b),(327,p 0x2e5a923cf1cc5163863107),(514,p 0x2e5a923cd18c5163863107),(93,p 0xb96a48f3463145863185),(94,p 0x1729490e7385),(3271,p 0x3)] [])
theorem t3475_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,0,4,5,0,2] [] [] t3475 = true := by
  decide +kernel
def t3474 : CertTree := (.dual 10001 [(789,p 0x5d72d2816939320c51e68a310b),(220,p 0x5d72d2816939120c51658a3107),(131,p 0x2e4a524483143863107)] [])
theorem t3474_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,5,4,0,0,2] [] [] t3474 = true := by
  decide +kernel
def t3473 : CertTree := (.dual 7 [(1,p 0x5d72d282641cc20e51a58a3107)] [])
theorem t3473_ok : checkTreeNode 12 85 6 [0,1,0,0,3,5,0,4,0,0,2] [] [] t3473 = true := by
  decide +kernel
def t3472 : CertTree := (.dual 9999 [(333,p 0x5d72d282e990628731068a310b),(667,p 0x5d72d282688e62863105883109),(333,p 0x5d72d282288e62863104883109),(667,p 0xb52878c6305),(3000,p 0x3)] [])
theorem t3472_ok : checkTreeNode 12 85 6 [0,1,0,5,3,0,0,4,0,0,2] [] [] t3472 = true := by
  decide +kernel
def t3471 : CertTree := (.dual 10000 [(345,p 0x5d72d282e890628d18830a410b),(345,p 0x5d72d282a890628d14830a410b),(689,p 0x2eb96941144831468a4187),(690,p 0x14a503),(3448,p 0x3)] [])
theorem t3471_ok : checkTreeNode 12 85 6 [0,1,5,0,3,0,0,4,0,0,2] [] [] t3471 = true := by
  decide +kernel
def t3470 : CertTree := (.advance 0 2 t9125)
theorem t3470_ok : checkTreeNode 12 85 6 [5,1,0,0,3,0,0,4,0,0,2] [] [] t3470 = true := by
  dsimp only [t3470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9125_ok]
  decide +kernel
def t3469 : CertTree := (.dual 48 [(2,p 0xbae5a505d320c51e68a310b),(1,p 0xbae5a504d11cc51a5883109),(2,p 0xbae5a504511cc51a4883109),(3,p 0x2e5a5244f18c5163863107),(1,p 0x16a50f18c6084205),(15,p 0x3)] [])
theorem t3469_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,0,4,0,0,2] [5] [] t3469 = true := by
  decide +kernel
def t3468 : CertTree := (.dual 10000 [(286,p 0x2eb96839320c51e58a310b),(285,p 0x2eb94839120c51e58a310b),(286,p 0x2eb94839120c51e58a3109),(286,p 0x2e890838f1cc5163863107),(571,p 0x2e890838f18c5163863107),(1715,p 0x5)] [])
theorem t3468_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,4,0,0,5,2] [] [] t3468 = true := by
  decide +kernel
def t3467 : CertTree := (.dual 9998 [(769,p 0x5cb524b96839320c51e68a310b),(769,p 0x5cb524890838f18c5163863107),(385,p 0x16a505)] [])
theorem t3467_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,4,0,5,0,2] [] [] t3467 = true := by
  decide +kernel
def t3466 : CertTree := (.dual 10001 [(789,p 0x5d72d2816939320c51e68a310b),(220,p 0x5d72d2816939120c51658a3107),(131,p 0x2e4a524483143863107)] [])
theorem t3466_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,4,5,0,0,2] [] [] t3466 = true := by
  decide +kernel
def t3465 : CertTree := (.dual 10006 [(148,p 0x5d75cb41c5a0c29052678e310f),(25,p 0x5d75cb41c5a0c21052278e310f),(378,p 0x5d75cb41c5a0c21051e68c3109),(238,p 0x2eba2420e2106164883107),(345,p 0x2eaa2420e2106124883107),(238,p 0x175512107123863107),(534,p 0x172929084205),(3747,p 0x3)] [])
theorem t3465_ok : checkTreeNode 12 85 6 [0,1,0,0,3,5,4,0,0,0,2] [] [] t3465 = true := by
  decide +kernel
def t3464 : CertTree := (.dual 10002 [(213,p 0x5d75cb41c98e628731058a310b),(425,p 0x5d75cb41c88e628731058a310b),(213,p 0x5d75cb41c88e628731058a3109),(426,p 0x5d74c941c88e62873104883109),(425,p 0x2d4a0e6305),(3404,p 0x3)] [])
theorem t3464_ok : checkTreeNode 12 85 6 [0,1,0,5,3,0,4,0,0,0,2] [] [] t3464 = true := by
  decide +kernel
def t3463 : CertTree := (.dual 10000 [(106,p 0x5d75cb41cb96629120830e410f),(639,p 0x5d75cb41c890628f14830a410b),(851,p 0xbae890838f18c50a4207),(106,p 0xb929485),(3298,p 0x3)] [])
theorem t3463_ok : checkTreeNode 12 85 6 [0,1,5,0,3,0,4,0,0,0,2] [] [] t3463 = true := by
  decide +kernel
def t3462 : CertTree := (.advance 0 2 t9124)
theorem t3462_ok : checkTreeNode 12 85 6 [5,1,0,0,3,0,4,0,0,0,2] [] [] t3462 = true := by
  dsimp only [t3462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9124_ok]
  decide +kernel
def t3461 : CertTree := (.dual 48 [(2,p 0xbaeb96839320c51e68a310b),(1,p 0xbaeb9283911cc51a5883109),(2,p 0xbaeb9083911cc51a4883109),(3,p 0xbae890838f18c5163863107),(1,p 0xb528421018c6084205),(15,p 0x3)] [])
theorem t3461_ok : checkTreeNode 12 85 6 [0,1,0,0,3,0,4,0,0,0,2] [5] [] t3461 = true := by
  decide +kernel
def t1063 : CertTree := (.dual 10002 [(357,p 0xbaeba641cc3cd14830a4109),(357,p 0xbaeba641cc3cd1483084109),(357,p 0xbae9a641cc3cb1483084109),(358,p 0xbae9a641cc3c91083084109),(1071,p 0x5d344739c6884207),(357,p 0x174d11ce70a5287)] [])
theorem t1063_ok : checkTreeNode 12 85 5 [0,1,4,0,0,3,0,0,0,0,2] [] [] t1063 = true := by
  decide +kernel
def t1061 : CertTree := (.dual 48 [(2,p 0x175d75c939889e68a310b),(1,p 0x175d74c839879a5883109),(2,p 0x175d744839879a4883109),(3,p 0x175d14473986963863107),(1,p 0x5a9444739c5884205),(15,p 0x3)] [])
theorem t1061_ok : checkTreeNode 12 85 5 [0,1,0,0,0,3,0,0,0,0,2] [4] [] t1061 = true := by
  decide +kernel
def t1060 : CertTree := (.branch false t3485 [(0,t3486),(2,t3487),(3,t3488),(5,t3489),(6,t3490),(7,t3491),(8,t3492)])
theorem t1060_ok : checkTreeNode 12 85 5 [0,1,0,0,3,0,0,0,0,4,2] [] [] t1060 = true := by
  dsimp only [t1060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3485_ok,t3486_ok,t3487_ok,t3488_ok,t3489_ok,t3490_ok,t3491_ok,t3492_ok]
  decide +kernel
def t1059 : CertTree := (.branch false t3477 [(0,t3478),(2,t3479),(3,t3480),(5,t3481),(6,t3482),(7,t3483),(9,t3484)])
theorem t1059_ok : checkTreeNode 12 85 5 [0,1,0,0,3,0,0,0,4,0,2] [] [] t1059 = true := by
  dsimp only [t1059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3477_ok,t3478_ok,t3479_ok,t3480_ok,t3481_ok,t3482_ok,t3483_ok,t3484_ok]
  decide +kernel
def t1058 : CertTree := (.branch false t3469 [(0,t3470),(2,t3471),(3,t3472),(5,t3473),(6,t3474),(8,t3475),(9,t3476)])
theorem t1058_ok : checkTreeNode 12 85 5 [0,1,0,0,3,0,0,4,0,0,2] [] [] t1058 = true := by
  dsimp only [t1058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3469_ok,t3470_ok,t3471_ok,t3472_ok,t3473_ok,t3474_ok,t3475_ok,t3476_ok]
  decide +kernel
def t1057 : CertTree := (.branch false t3461 [(0,t3462),(2,t3463),(3,t3464),(5,t3465),(7,t3466),(8,t3467),(9,t3468)])
theorem t1057_ok : checkTreeNode 12 85 5 [0,1,0,0,3,0,4,0,0,0,2] [] [] t1057 = true := by
  dsimp only [t1057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3461_ok,t3462_ok,t3463_ok,t3464_ok,t3465_ok,t3466_ok,t3467_ok,t3468_ok]
  decide +kernel
end Pure12L85
