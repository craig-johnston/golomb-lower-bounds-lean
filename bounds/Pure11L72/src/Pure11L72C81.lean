import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229886 : CertTree := (.conflictDup 3 5 7 9)
theorem t229886_ok : checkTreeNode 11 72 18 [1,6,3,17,2,12,4,11,8,5] [] [] t229886 = true := by
  decide +kernel
def t229885 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t229885_ok : checkTreeNode 11 72 18 [1,6,3,0,2,12,4,11,8,5] [17] [] t229885 = true := by
  decide +kernel
def t228612 : CertTree := (.branch false t229885 [(3,t229886)])
theorem t228612_ok : checkTreeNode 11 72 17 [1,6,3,0,2,12,4,11,8,5] [] [] t228612 = true := by
  dsimp only [t228612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229885_ok,t229886_ok]
  decide +kernel
def t228611 : CertTree := (.conflictDup 2 4 8 10)
theorem t228611_ok : checkTreeNode 11 72 17 [1,6,3,16,2,11,4,8,14,5] [] [] t228611 = true := by
  decide +kernel
def t228610 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228610_ok : checkTreeNode 11 72 17 [1,6,3,0,2,11,4,8,14,5] [16] [] t228610 = true := by
  decide +kernel
def t226067 : CertTree := (.advance 5 7 t228612)
theorem t226067_ok : checkTreeNode 11 72 16 [1,6,3,0,2,12,4,11,8,5] [] [] t226067 = true := by
  dsimp only [t226067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228612_ok]
  decide +kernel
def t226066 : CertTree := (.branch false t228610 [(3,t228611)])
theorem t226066_ok : checkTreeNode 11 72 16 [1,6,3,0,2,11,4,8,14,5] [] [] t226066 = true := by
  dsimp only [t226066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228610_ok,t228611_ok]
  decide +kernel
def t220822 : CertTree := (.advance 6 8 t226067)
theorem t220822_ok : checkTreeNode 11 72 15 [1,6,3,0,2,12,4,11,8,5] [] [] t220822 = true := by
  dsimp only [t220822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226067_ok]
  decide +kernel
def t220821 : CertTree := (.advance 5 7 t226066)
theorem t220821_ok : checkTreeNode 11 72 15 [1,6,3,0,2,11,4,8,14,5] [] [] t220821 = true := by
  dsimp only [t220821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226066_ok]
  decide +kernel
def t220820 : CertTree := (.conflictDup 1 4 5 8)
theorem t220820_ok : checkTreeNode 11 72 15 [1,6,3,14,2,11,4,8,0,5] [] [] t220820 = true := by
  decide +kernel
def t220819 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t220819_ok : checkTreeNode 11 72 15 [1,6,3,0,2,11,4,8,0,5] [14] [] t220819 = true := by
  decide +kernel
def t208872 : CertTree := (.advance 4 6 t220822)
theorem t208872_ok : checkTreeNode 11 72 14 [1,6,3,0,2,12,4,11,8,5] [] [] t208872 = true := by
  dsimp only [t208872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220822_ok]
  decide +kernel
def t208871 : CertTree := (.conflictDup 4 7 7 9)
theorem t208871_ok : checkTreeNode 11 72 14 [1,6,3,0,2,13,4,8,11,5] [] [] t208871 = true := by
  decide +kernel
def t208870 : CertTree := (.conflictDup 2 4 8 10)
theorem t208870_ok : checkTreeNode 11 72 14 [1,6,3,13,2,0,4,8,11,5] [] [] t208870 = true := by
  decide +kernel
def t208869 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208869_ok : checkTreeNode 11 72 14 [1,6,3,0,2,0,4,8,11,5] [13] [] t208869 = true := by
  decide +kernel
def t208868 : CertTree := (.branch false t220819 [(3,t220820),(8,t220821)])
theorem t208868_ok : checkTreeNode 11 72 14 [1,6,3,0,2,11,4,8,0,5] [] [] t208868 = true := by
  dsimp only [t208868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220819_ok,t220820_ok,t220821_ok]
  decide +kernel
def t208867 : CertTree := (.conflictDup 5 7 7 9)
theorem t208867_ok : checkTreeNode 11 72 14 [1,8,3,0,2,4,13,7,10,5] [] [] t208867 = true := by
  decide +kernel
def t208866 : CertTree := (.conflictDup 3 5 8 10)
theorem t208866_ok : checkTreeNode 11 72 14 [1,8,3,13,2,4,0,7,10,5] [] [] t208866 = true := by
  decide +kernel
def t208865 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t208865_ok : checkTreeNode 11 72 14 [1,8,3,0,2,4,0,7,10,5] [13] [] t208865 = true := by
  decide +kernel
def t186109 : CertTree := (.advance 8 10 t208872)
theorem t186109_ok : checkTreeNode 11 72 13 [1,6,3,0,2,12,4,11,8,5] [] [] t186109 = true := by
  dsimp only [t186109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208872_ok]
  decide +kernel
def t186108 : CertTree := (.conflictDup 0 5 7 10)
theorem t186108_ok : checkTreeNode 11 72 13 [1,6,3,12,2,0,4,11,8,5] [] [] t186108 = true := by
  decide +kernel
def t186107 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186107_ok : checkTreeNode 11 72 13 [1,6,3,0,2,0,4,11,8,5] [12] [] t186107 = true := by
  decide +kernel
def t186106 : CertTree := (.branch false t208869 [(3,t208870),(5,t208871)])
theorem t186106_ok : checkTreeNode 11 72 13 [1,6,3,0,2,0,4,8,11,5] [] [] t186106 = true := by
  dsimp only [t186106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208869_ok,t208870_ok,t208871_ok]
  decide +kernel
def t186105 : CertTree := (.advance 4 6 t208868)
theorem t186105_ok : checkTreeNode 11 72 13 [1,6,3,0,2,11,4,8,0,5] [] [] t186105 = true := by
  dsimp only [t186105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208868_ok]
  decide +kernel
def t186104 : CertTree := (.conflictDup 5 7 7 9)
theorem t186104_ok : checkTreeNode 11 72 13 [1,6,3,0,2,12,4,11,5,8] [] [] t186104 = true := by
  decide +kernel
def t186103 : CertTree := (.conflictDup 0 5 7 10)
theorem t186103_ok : checkTreeNode 11 72 13 [1,6,3,12,2,0,4,11,5,8] [] [] t186103 = true := by
  decide +kernel
def t186102 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186102_ok : checkTreeNode 11 72 13 [1,6,3,0,2,0,4,11,5,8] [12] [] t186102 = true := by
  decide +kernel
def t186101 : CertTree := (.branch false t208865 [(3,t208866),(6,t208867)])
theorem t186101_ok : checkTreeNode 11 72 13 [1,8,3,0,2,4,0,7,10,5] [] [] t186101 = true := by
  dsimp only [t186101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208865_ok,t208866_ok,t208867_ok]
  decide +kernel
def t154722 : CertTree := (.branch false t186107 [(3,t186108),(5,t186109)])
theorem t154722_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,4,11,8,5] [] [] t154722 = true := by
  dsimp only [t154722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186107_ok,t186108_ok,t186109_ok]
  decide +kernel
def t154721 : CertTree := (.conflictDup 4 6 8 10)
theorem t154721_ok : checkTreeNode 11 72 12 [1,6,3,0,2,11,4,0,8,5] [] [] t154721 = true := by
  decide +kernel
def t154720 : CertTree := (.conflictDup 3 5 8 10)
theorem t154720_ok : checkTreeNode 11 72 12 [1,6,3,11,2,0,4,0,8,5] [] [] t154720 = true := by
  decide +kernel
def t154719 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t154719_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,4,0,8,5] [11] [] t154719 = true := by
  decide +kernel
def t154718 : CertTree := (.advance 6 8 t186106)
theorem t154718_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,4,8,11,5] [] [] t154718 = true := by
  dsimp only [t154718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186106_ok]
  decide +kernel
def t154717 : CertTree := (.advance 6 8 t186105)
theorem t154717_ok : checkTreeNode 11 72 12 [1,6,3,0,2,11,4,8,0,5] [] [] t154717 = true := by
  dsimp only [t154717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186105_ok]
  decide +kernel
def t154716 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t154716_ok : checkTreeNode 11 72 12 [1,6,3,11,2,0,4,8,0,5] [] [] t154716 = true := by
  decide +kernel
def t154715 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t154715_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,4,8,0,5] [11] [] t154715 = true := by
  decide +kernel
def t154714 : CertTree := (.branch false t186102 [(3,t186103),(5,t186104)])
theorem t154714_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,4,11,5,8] [] [] t154714 = true := by
  dsimp only [t154714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186102_ok,t186103_ok,t186104_ok]
  decide +kernel
def t154713 : CertTree := (.conflictDup 4 6 8 10)
theorem t154713_ok : checkTreeNode 11 72 12 [1,6,3,0,2,11,4,0,5,8] [] [] t154713 = true := by
  decide +kernel
def t154712 : CertTree := (.conflictDup 3 5 8 10)
theorem t154712_ok : checkTreeNode 11 72 12 [1,6,3,11,2,0,4,0,5,8] [] [] t154712 = true := by
  decide +kernel
def t154711 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t154711_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,4,0,5,8] [11] [] t154711 = true := by
  decide +kernel
def t154710 : CertTree := (.advance 0 3 t186101)
theorem t154710_ok : checkTreeNode 11 72 12 [1,8,3,0,2,4,0,7,10,5] [] [] t154710 = true := by
  dsimp only [t154710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186101_ok]
  decide +kernel
def t117105 : CertTree := (.branch false t154719 [(3,t154720),(5,t154721),(7,t154722)])
theorem t117105_ok : checkTreeNode 11 72 11 [1,6,3,0,2,0,4,0,8,5] [] [] t117105 = true := by
  dsimp only [t117105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154719_ok,t154720_ok,t154721_ok,t154722_ok]
  decide +kernel
def t117104 : CertTree := (.branch false t154715 [(3,t154716),(5,t154717),(8,t154718)])
theorem t117104_ok : checkTreeNode 11 72 11 [1,6,3,0,2,0,4,8,0,5] [] [] t117104 = true := by
  dsimp only [t117104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154715_ok,t154716_ok,t154717_ok,t154718_ok]
  decide +kernel
def t117103 : CertTree := (.branch false t154711 [(3,t154712),(5,t154713),(7,t154714)])
theorem t117103_ok : checkTreeNode 11 72 11 [1,6,3,0,2,0,4,0,5,8] [] [] t117103 = true := by
  dsimp only [t117103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154711_ok,t154712_ok,t154713_ok,t154714_ok]
  decide +kernel
def t117102 : CertTree := (.advance 1 3 t154710)
theorem t117102_ok : checkTreeNode 11 72 11 [1,8,3,0,2,4,0,7,10,5] [] [] t117102 = true := by
  dsimp only [t117102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154710_ok]
  decide +kernel
def t117101 : CertTree := (.dual 9998 [(769,p 0x2a5250292712930949478c41862083102),(3846,p 0x4a52)] [])
theorem t117101_ok : checkTreeNode 11 72 11 [1,8,3,0,2,4,10,7,0,5] [] [] t117101 = true := by
  decide +kernel
def t117100 : CertTree := (.conflictDup 0 3 3 5)
theorem t117100_ok : checkTreeNode 11 72 11 [1,8,3,10,2,4,0,7,0,5] [] [] t117100 = true := by
  decide +kernel
def t117099 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t117099_ok : checkTreeNode 11 72 11 [1,8,3,0,2,4,0,7,0,5] [10] [] t117099 = true := by
  decide +kernel
def t78589 : CertTree := (.advance 0 3 t117105)
theorem t78589_ok : checkTreeNode 11 72 10 [1,6,3,0,2,0,4,0,8,5] [] [] t78589 = true := by
  dsimp only [t78589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117105_ok]
  decide +kernel
def t78588 : CertTree := (.advance 0 3 t117104)
theorem t78588_ok : checkTreeNode 11 72 10 [1,6,3,0,2,0,4,8,0,5] [] [] t78588 = true := by
  dsimp only [t78588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117104_ok]
  decide +kernel
def t78587 : CertTree := (.advance 0 3 t117103)
theorem t78587_ok : checkTreeNode 11 72 10 [1,6,3,0,2,0,4,0,5,8] [] [] t78587 = true := by
  dsimp only [t78587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117103_ok]
  decide +kernel
def t78586 : CertTree := (.conflictDup 4 7 7 9)
theorem t78586_ok : checkTreeNode 11 72 10 [1,0,3,0,2,4,9,8,7,5] [] [] t78586 = true := by
  decide +kernel
def t78585 : CertTree := (.conflictDup 2 4 8 10)
theorem t78585_ok : checkTreeNode 11 72 10 [1,0,3,9,2,4,0,8,7,5] [] [] t78585 = true := by
  decide +kernel
def t78584 : CertTree := (.conflictDup 1 3 8 10)
theorem t78584_ok : checkTreeNode 11 72 10 [1,9,3,0,2,4,0,8,7,5] [] [] t78584 = true := by
  decide +kernel
def t78583 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78583_ok : checkTreeNode 11 72 10 [1,0,3,0,2,4,0,8,7,5] [9] [] t78583 = true := by
  decide +kernel
def t78582 : CertTree := (.conflictDup 5 7 8 10)
theorem t78582_ok : checkTreeNode 11 72 10 [1,0,3,0,2,4,9,7,8,5] [] [] t78582 = true := by
  decide +kernel
def t78581 : CertTree := (.conflictDup 3 6 7 9)
theorem t78581_ok : checkTreeNode 11 72 10 [1,0,3,9,2,4,0,7,8,5] [] [] t78581 = true := by
  decide +kernel
def t78580 : CertTree := (.conflictDup 0 3 8 10)
theorem t78580_ok : checkTreeNode 11 72 10 [1,9,3,0,2,4,0,7,8,5] [] [] t78580 = true := by
  decide +kernel
def t78579 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78579_ok : checkTreeNode 11 72 10 [1,0,3,0,2,4,0,7,8,5] [9] [] t78579 = true := by
  decide +kernel
def t78578 : CertTree := (.branch false t117099 [(3,t117100),(6,t117101),(8,t117102)])
theorem t78578_ok : checkTreeNode 11 72 10 [1,8,3,0,2,4,0,7,0,5] [] [] t78578 = true := by
  dsimp only [t78578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117099_ok,t117100_ok,t117101_ok,t117102_ok]
  decide +kernel
def t78577 : CertTree := (.conflictDup 5 7 7 9)
theorem t78577_ok : checkTreeNode 11 72 10 [1,0,3,0,2,4,9,8,5,7] [] [] t78577 = true := by
  decide +kernel
def t78576 : CertTree := (.conflictDup 2 4 8 10)
theorem t78576_ok : checkTreeNode 11 72 10 [1,0,3,9,2,4,0,8,5,7] [] [] t78576 = true := by
  decide +kernel
def t78575 : CertTree := (.conflictDup 1 3 8 10)
theorem t78575_ok : checkTreeNode 11 72 10 [1,9,3,0,2,4,0,8,5,7] [] [] t78575 = true := by
  decide +kernel
def t78574 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78574_ok : checkTreeNode 11 72 10 [1,0,3,0,2,4,0,8,5,7] [9] [] t78574 = true := by
  decide +kernel
def t78573 : CertTree := (.conflictDup 4 7 8 10)
theorem t78573_ok : checkTreeNode 11 72 10 [1,0,3,0,2,4,9,5,8,7] [] [] t78573 = true := by
  decide +kernel
def t78572 : CertTree := (.conflictDup 3 6 8 10)
theorem t78572_ok : checkTreeNode 11 72 10 [1,0,3,9,2,4,0,5,8,7] [] [] t78572 = true := by
  decide +kernel
def t78571 : CertTree := (.conflictDup 0 3 7 9)
theorem t78571_ok : checkTreeNode 11 72 10 [1,9,3,0,2,4,0,5,8,7] [] [] t78571 = true := by
  decide +kernel
def t78570 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78570_ok : checkTreeNode 11 72 10 [1,0,3,0,2,4,0,5,8,7] [9] [] t78570 = true := by
  decide +kernel
def t45159 : CertTree := (.advance 1 3 t78589)
theorem t45159_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,4,0,8,5] [] [] t45159 = true := by
  dsimp only [t45159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78589_ok]
  decide +kernel
def t45158 : CertTree := (.advance 1 3 t78588)
theorem t45158_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,4,8,0,5] [] [] t45158 = true := by
  dsimp only [t45158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78588_ok]
  decide +kernel
def t45157 : CertTree := (.conflictDup 0 3 4 6)
theorem t45157_ok : checkTreeNode 11 72 9 [1,6,3,0,2,8,4,0,0,5] [] [] t45157 = true := by
  decide +kernel
def t45156 : CertTree := (.conflictDup 0 3 3 5)
theorem t45156_ok : checkTreeNode 11 72 9 [1,6,3,8,2,0,4,0,0,5] [] [] t45156 = true := by
  decide +kernel
def t45155 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t45155_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,4,0,0,5] [8] [] t45155 = true := by
  decide +kernel
def t45154 : CertTree := (.advance 1 3 t78587)
theorem t45154_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,4,0,5,8] [] [] t45154 = true := by
  dsimp only [t45154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78587_ok]
  decide +kernel
def t45153 : CertTree := (.dual 10000 [(909,p 0xa94a48a520528e54831478c41852082902),(5455,p 0x5294)] [])
theorem t45153_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,4,8,5,0] [] [] t45153 = true := by
  decide +kernel
def t45152 : CertTree := (.conflictDup 0 3 4 6)
theorem t45152_ok : checkTreeNode 11 72 9 [1,6,3,0,2,8,4,0,5,0] [] [] t45152 = true := by
  decide +kernel
def t45151 : CertTree := (.conflictDup 0 3 3 5)
theorem t45151_ok : checkTreeNode 11 72 9 [1,6,3,8,2,0,4,0,5,0] [] [] t45151 = true := by
  decide +kernel
def t45150 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t45150_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,4,0,5,0] [8] [] t45150 = true := by
  decide +kernel
def t45149 : CertTree := (.branch false t78583 [(1,t78584),(3,t78585),(6,t78586)])
theorem t45149_ok : checkTreeNode 11 72 9 [1,0,3,0,2,4,0,8,7,5] [] [] t45149 = true := by
  dsimp only [t45149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78583_ok,t78584_ok,t78585_ok,t78586_ok]
  decide +kernel
def t45148 : CertTree := (.conflictDup 5 7 8 10)
theorem t45148_ok : checkTreeNode 11 72 9 [1,0,3,0,2,4,8,0,7,5] [] [] t45148 = true := by
  decide +kernel
def t45147 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t45147_ok : checkTreeNode 11 72 9 [1,0,3,8,2,4,0,0,7,5] [] [] t45147 = true := by
  decide +kernel
def t45146 : CertTree := (.conflictDup 0 3 8 10)
theorem t45146_ok : checkTreeNode 11 72 9 [1,8,3,0,2,4,0,0,7,5] [] [] t45146 = true := by
  decide +kernel
def t45145 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t45145_ok : checkTreeNode 11 72 9 [1,0,3,0,2,4,0,0,7,5] [8] [] t45145 = true := by
  decide +kernel
def t45144 : CertTree := (.branch false t78579 [(1,t78580),(3,t78581),(6,t78582)])
theorem t45144_ok : checkTreeNode 11 72 9 [1,0,3,0,2,4,0,7,8,5] [] [] t45144 = true := by
  dsimp only [t45144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78579_ok,t78580_ok,t78581_ok,t78582_ok]
  decide +kernel
def t45143 : CertTree := (.dual 10000 [(714,p 0x54a4a0524e292614928f1c831a3082),(715,p 0x1525280e1882)] [])
theorem t45143_ok : checkTreeNode 11 72 9 [1,0,3,0,2,4,8,7,0,5] [] [] t45143 = true := by
  decide +kernel
def t45142 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t45142_ok : checkTreeNode 11 72 9 [1,0,3,8,2,4,0,7,0,5] [] [] t45142 = true := by
  decide +kernel
def t45141 : CertTree := (.advance 0 2 t78578)
theorem t45141_ok : checkTreeNode 11 72 9 [1,8,3,0,2,4,0,7,0,5] [] [] t45141 = true := by
  dsimp only [t45141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78578_ok]
  decide +kernel
def t45140 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t45140_ok : checkTreeNode 11 72 9 [1,0,3,0,2,4,0,7,0,5] [8] [] t45140 = true := by
  decide +kernel
def t45139 : CertTree := (.branch false t78574 [(1,t78575),(3,t78576),(6,t78577)])
theorem t45139_ok : checkTreeNode 11 72 9 [1,0,3,0,2,4,0,8,5,7] [] [] t45139 = true := by
  dsimp only [t45139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78574_ok,t78575_ok,t78576_ok,t78577_ok]
  decide +kernel
def t45138 : CertTree := (.conflictDup 5 7 8 10)
theorem t45138_ok : checkTreeNode 11 72 9 [1,0,3,0,2,4,8,0,5,7] [] [] t45138 = true := by
  decide +kernel
def t45137 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t45137_ok : checkTreeNode 11 72 9 [1,0,3,8,2,4,0,0,5,7] [] [] t45137 = true := by
  decide +kernel
def t45136 : CertTree := (.conflictDup 0 3 8 10)
theorem t45136_ok : checkTreeNode 11 72 9 [1,8,3,0,2,4,0,0,5,7] [] [] t45136 = true := by
  decide +kernel
def t45135 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t45135_ok : checkTreeNode 11 72 9 [1,0,3,0,2,4,0,0,5,7] [8] [] t45135 = true := by
  decide +kernel
def t45134 : CertTree := (.branch false t78570 [(1,t78571),(3,t78572),(6,t78573)])
theorem t45134_ok : checkTreeNode 11 72 9 [1,0,3,0,2,4,0,5,8,7] [] [] t45134 = true := by
  dsimp only [t45134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78570_ok,t78571_ok,t78572_ok,t78573_ok]
  decide +kernel
def t45133 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t45133_ok : checkTreeNode 11 72 9 [1,0,3,0,2,4,8,5,0,7] [] [] t45133 = true := by
  decide +kernel
def t45132 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t45132_ok : checkTreeNode 11 72 9 [1,0,3,8,2,4,0,5,0,7] [] [] t45132 = true := by
  decide +kernel
def t45131 : CertTree := (.dual 9998 [(769,p 0x54a4a0a92730939478c41862083102),(1539,p 0x94a439ce)] [])
theorem t45131_ok : checkTreeNode 11 72 9 [1,8,3,0,2,4,0,5,0,7] [] [] t45131 = true := by
  decide +kernel
def t45130 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t45130_ok : checkTreeNode 11 72 9 [1,0,3,0,2,4,0,5,0,7] [8] [] t45130 = true := by
  decide +kernel
def t22172 : CertTree := (.conflictDup 6 8 8 10)
theorem t22172_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,4,7,6,5] [] [] t22172 = true := by
  decide +kernel
def t22171 : CertTree := (.conflictDup 5 7 8 10)
theorem t22171_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,4,0,6,5] [] [] t22171 = true := by
  decide +kernel
def t22170 : CertTree := (.dual 5000 [(156,p 0x2a520e548314398818c3162882),(469,p 0x2a520e3c7314398818c3162882)] [])
theorem t22170_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,4,0,6,5] [] [] t22170 = true := by
  decide +kernel
def t22169 : CertTree := (.conflictDup 0 3 8 10)
theorem t22169_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,4,0,6,5] [] [] t22169 = true := by
  decide +kernel
def t22168 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t22168_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,4,0,6,5] [7] [] t22168 = true := by
  decide +kernel
def t22167 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22167_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,4,6,7,5] [] [] t22167 = true := by
  decide +kernel
def t22166 : CertTree := (.dual 10004 [(455,p 0x2a5250292714930f1c83122082),(909,p 0x15292812938b14830e1882),(909,p 0x14948910830e1882)] [])
theorem t22166_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,4,6,0,5] [] [] t22166 = true := by
  decide +kernel
def t22165 : CertTree := (.conflictDup 2 4 6 8)
theorem t22165_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,4,6,0,5] [] [] t22165 = true := by
  decide +kernel
def t22164 : CertTree := (.conflictDup 1 3 6 8)
theorem t22164_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,4,6,0,5] [] [] t22164 = true := by
  decide +kernel
def t22163 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22163_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,4,6,0,5] [7] [] t22163 = true := by
  decide +kernel
def t22162 : CertTree := (.branch false t45155 [(3,t45156),(5,t45157),(7,t45158),(8,t45159)])
theorem t22162_ok : checkTreeNode 11 72 8 [1,6,3,0,2,0,4,0,0,5] [] [] t22162 = true := by
  dsimp only [t22162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45155_ok,t45156_ok,t45157_ok,t45158_ok,t45159_ok]
  decide +kernel
def t22161 : CertTree := (.conflictDup 6 8 8 10)
theorem t22161_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,4,7,5,6] [] [] t22161 = true := by
  decide +kernel
def t22160 : CertTree := (.conflictDup 5 7 8 10)
theorem t22160_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,4,0,5,6] [] [] t22160 = true := by
  decide +kernel
def t22159 : CertTree := (.dual 5000 [(156,p 0x2a520e548314398818c3162882),(469,p 0x2a520e3c7314398818c3162882)] [])
theorem t22159_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,4,0,5,6] [] [] t22159 = true := by
  decide +kernel
def t22158 : CertTree := (.conflictDup 0 3 8 10)
theorem t22158_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,4,0,5,6] [] [] t22158 = true := by
  decide +kernel
def t22157 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t22157_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,4,0,5,6] [7] [] t22157 = true := by
  decide +kernel
def t22156 : CertTree := (.branch false t45150 [(3,t45151),(5,t45152),(7,t45153),(9,t45154)])
theorem t22156_ok : checkTreeNode 11 72 8 [1,6,3,0,2,0,4,0,5,0] [] [] t22156 = true := by
  dsimp only [t22156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45150_ok,t45151_ok,t45152_ok,t45153_ok,t45154_ok]
  decide +kernel
def t22155 : CertTree := (.branch false t45145 [(1,t45146),(3,t45147),(6,t45148),(7,t45149)])
theorem t22155_ok : checkTreeNode 11 72 8 [1,0,3,0,2,4,0,0,7,5] [] [] t22155 = true := by
  dsimp only [t22155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45145_ok,t45146_ok,t45147_ok,t45148_ok,t45149_ok]
  decide +kernel
def t22154 : CertTree := (.branch false t45140 [(1,t45141),(3,t45142),(6,t45143),(8,t45144)])
theorem t22154_ok : checkTreeNode 11 72 8 [1,0,3,0,2,4,0,7,0,5] [] [] t22154 = true := by
  dsimp only [t22154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45140_ok,t45141_ok,t45142_ok,t45143_ok,t45144_ok]
  decide +kernel
def t22153 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x1525080e1882)] [])
theorem t22153_ok : checkTreeNode 11 72 8 [1,0,3,0,2,4,7,0,0,5] [] [] t22153 = true := by
  decide +kernel
def t22152 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t22152_ok : checkTreeNode 11 72 8 [1,0,3,7,2,4,0,0,0,5] [] [] t22152 = true := by
  decide +kernel
def t22151 : CertTree := (.dual 9998 [(714,p 0xaaaa92730939478e41862083102),(1429,p 0xaa239ce),(1428,p 0x264210)] [])
theorem t22151_ok : checkTreeNode 11 72 8 [1,7,3,0,2,4,0,0,0,5] [] [] t22151 = true := by
  decide +kernel
def t22150 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t22150_ok : checkTreeNode 11 72 8 [1,0,3,0,2,4,0,0,0,5] [7] [] t22150 = true := by
  decide +kernel
def t22149 : CertTree := (.branch false t45135 [(1,t45136),(3,t45137),(6,t45138),(7,t45139)])
theorem t22149_ok : checkTreeNode 11 72 8 [1,0,3,0,2,4,0,0,5,7] [] [] t22149 = true := by
  dsimp only [t22149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45135_ok,t45136_ok,t45137_ok,t45138_ok,t45139_ok]
  decide +kernel
def t22148 : CertTree := (.dual 5003 [(76,p 0x15294914a41528e614728f1c831a3082),(303,p 0x15294914a41528e612728f18831a3082),(303,p 0x2a52921ce70e1882)] [])
theorem t22148_ok : checkTreeNode 11 72 8 [1,0,3,0,2,4,0,7,5,0] [] [] t22148 = true := by
  decide +kernel
def t22147 : CertTree := (.dual 10003 [(270,p 0x1529492a520e290614828f18831a3082),(271,p 0x1529492a520e290614828f18831a2882),(270,p 0x1529492a520e250612828f18831a2882),(811,p 0x2a529221080a1082),(810,p 0xa5281084)] [])
theorem t22147_ok : checkTreeNode 11 72 8 [1,0,3,0,2,4,7,0,5,0] [] [] t22147 = true := by
  decide +kernel
def t22146 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t22146_ok : checkTreeNode 11 72 8 [1,0,3,7,2,4,0,0,5,0] [] [] t22146 = true := by
  decide +kernel
def t22145 : CertTree := (.dual 10003 [(667,p 0x1529492aa92730939478c41862083102),(666,p 0x2a52924c739c2908),(2000,p 0x294a2239ce),(4000,p 0x5294)] [])
theorem t22145_ok : checkTreeNode 11 72 8 [1,7,3,0,2,4,0,0,5,0] [] [] t22145 = true := by
  decide +kernel
def t22144 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t22144_ok : checkTreeNode 11 72 8 [1,0,3,0,2,4,0,0,5,0] [7] [] t22144 = true := by
  decide +kernel
def t22143 : CertTree := (.branch false t45130 [(1,t45131),(3,t45132),(6,t45133),(8,t45134)])
theorem t22143_ok : checkTreeNode 11 72 8 [1,0,3,0,2,4,0,5,0,7] [] [] t22143 = true := by
  dsimp only [t22143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45130_ok,t45131_ok,t45132_ok,t45133_ok,t45134_ok]
  decide +kernel
def t22142 : CertTree := (.dual 10000 [(714,p 0x15294914a41528e614728f1c831a3082),(715,p 0x1529490e1882),(3571,p 0x5294)] [])
theorem t22142_ok : checkTreeNode 11 72 8 [1,0,3,0,2,4,0,5,7,0] [] [] t22142 = true := by
  decide +kernel
def t22141 : CertTree := (.dual 30 [(1,p 0xaaa5250292714930f1883162882),(2,p 0x555292814938d1483122082),(2,p 0xaaa525014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t22141_ok : checkTreeNode 11 72 8 [1,0,3,0,2,4,7,5,0,0] [] [] t22141 = true := by
  decide +kernel
def t22140 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t22140_ok : checkTreeNode 11 72 8 [1,0,3,7,2,4,0,5,0,0] [] [] t22140 = true := by
  decide +kernel
def t22139 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839468c41862083102),(2500,p 0x5494a439ce),(1667,p 0x2a4a52)] [])
theorem t22139_ok : checkTreeNode 11 72 8 [1,7,3,0,2,4,0,5,0,0] [] [] t22139 = true := by
  decide +kernel
def t22138 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t22138_ok : checkTreeNode 11 72 8 [1,0,3,0,2,4,0,5,0,0] [7] [] t22138 = true := by
  decide +kernel
def t8414 : CertTree := (.branch false t22168 [(1,t22169),(3,t22170),(5,t22171),(7,t22172)])
theorem t8414_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,4,0,6,5] [] [] t8414 = true := by
  dsimp only [t8414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22168_ok,t22169_ok,t22170_ok,t22171_ok,t22172_ok]
  decide +kernel
def t8413 : CertTree := (.branch false t22163 [(1,t22164),(3,t22165),(5,t22166),(8,t22167)])
theorem t8413_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,4,6,0,5] [] [] t8413 = true := by
  dsimp only [t8413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22163_ok,t22164_ok,t22165_ok,t22166_ok,t22167_ok]
  decide +kernel
def t8412 : CertTree := (.dual 10000 [(714,p 0xaaa520e290614828f1c831a3082),(715,p 0x55121070e1882),(1428,p 0x4a52)] [])
theorem t8412_ok : checkTreeNode 11 72 7 [1,0,3,0,2,6,4,0,0,5] [] [] t8412 = true := by
  decide +kernel
def t8411 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t8411_ok : checkTreeNode 11 72 7 [1,0,3,6,2,0,4,0,0,5] [] [] t8411 = true := by
  decide +kernel
def t8410 : CertTree := (.advance 0 2 t22162)
theorem t8410_ok : checkTreeNode 11 72 7 [1,6,3,0,2,0,4,0,0,5] [] [] t8410 = true := by
  dsimp only [t8410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22162_ok]
  decide +kernel
def t8409 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t8409_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,4,0,0,5] [6] [] t8409 = true := by
  decide +kernel
def t8408 : CertTree := (.branch false t22157 [(1,t22158),(3,t22159),(5,t22160),(7,t22161)])
theorem t8408_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,4,0,5,6] [] [] t8408 = true := by
  dsimp only [t8408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22157_ok,t22158_ok,t22159_ok,t22160_ok,t22161_ok]
  decide +kernel
def t8407 : CertTree := (.dual 4 [(1,p 0x15294914a40a51c78e628b14830e1882)] [])
theorem t8407_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,4,6,5,0] [] [] t8407 = true := by
  decide +kernel
def t8406 : CertTree := (.dual 10000 [(833,p 0x1529492a520e290612828f1c83162882),(834,p 0x2a529221080e1882)] [])
theorem t8406_ok : checkTreeNode 11 72 7 [1,0,3,0,2,6,4,0,5,0] [] [] t8406 = true := by
  decide +kernel
def t8405 : CertTree := (.dual 9998 [(690,p 0x1529492a520e4c8314418818c3162882),(344,p 0xa94a495290722398a1cc4162882),(690,p 0x529421080a1082),(173,p 0x294a0a1082)] [])
theorem t8405_ok : checkTreeNode 11 72 7 [1,0,3,6,2,0,4,0,5,0] [] [] t8405 = true := by
  decide +kernel
def t8404 : CertTree := (.advance 0 2 t22156)
theorem t8404_ok : checkTreeNode 11 72 7 [1,6,3,0,2,0,4,0,5,0] [] [] t8404 = true := by
  dsimp only [t8404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22156_ok]
  decide +kernel
def t8403 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t8403_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,4,0,5,0] [6] [] t8403 = true := by
  decide +kernel
def t8402 : CertTree := (.branch false t22150 [(1,t22151),(3,t22152),(6,t22153),(7,t22154),(8,t22155)])
theorem t8402_ok : checkTreeNode 11 72 7 [1,0,3,0,2,4,0,0,0,5] [] [] t8402 = true := by
  dsimp only [t8402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22150_ok,t22151_ok,t22152_ok,t22153_ok,t22154_ok,t22155_ok]
  decide +kernel
def t8401 : CertTree := (.branch false t22144 [(1,t22145),(3,t22146),(6,t22147),(7,t22148),(9,t22149)])
theorem t8401_ok : checkTreeNode 11 72 7 [1,0,3,0,2,4,0,0,5,0] [] [] t8401 = true := by
  dsimp only [t8401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22144_ok,t22145_ok,t22146_ok,t22147_ok,t22148_ok,t22149_ok]
  decide +kernel
def t8400 : CertTree := (.branch false t22138 [(1,t22139),(3,t22140),(6,t22141),(8,t22142),(9,t22143)])
theorem t8400_ok : checkTreeNode 11 72 7 [1,0,3,0,2,4,0,5,0,0] [] [] t8400 = true := by
  dsimp only [t8400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22138_ok,t22139_ok,t22140_ok,t22141_ok,t22142_ok,t22143_ok]
  decide +kernel
def t2490 : CertTree := (.branch false t8409 [(1,t8410),(3,t8411),(5,t8412),(7,t8413),(8,t8414)])
theorem t2490_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,4,0,0,5] [] [] t2490 = true := by
  dsimp only [t2490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8409_ok,t8410_ok,t8411_ok,t8412_ok,t8413_ok,t8414_ok]
  decide +kernel
def t2489 : CertTree := (.branch false t8403 [(1,t8404),(3,t8405),(5,t8406),(7,t8407),(9,t8408)])
theorem t2489_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,4,0,5,0] [] [] t2489 = true := by
  dsimp only [t2489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8403_ok,t8404_ok,t8405_ok,t8406_ok,t8407_ok,t8408_ok]
  decide +kernel
def t2488 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t2488_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,4,5,0,0] [] [] t2488 = true := by
  decide +kernel
def t2487 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t2487_ok : checkTreeNode 11 72 6 [1,0,3,0,2,5,4,0,0,0] [] [] t2487 = true := by
  decide +kernel
def t2486 : CertTree := (.dual 8 [(1,p 0x2aaaa520e3c7314398818c3162882),(1,p 0xaaa4210)] [])
theorem t2486_ok : checkTreeNode 11 72 6 [1,0,3,5,2,0,4,0,0,0] [] [] t2486 = true := by
  decide +kernel
def t2485 : CertTree := (.dual 10000 [(1111,p 0x2aaaa520e44831468a41852082902),(1111,p 0x55321081a318a),(2222,p 0x2a4a52),(2223,p 0x5294)] [])
theorem t2485_ok : checkTreeNode 11 72 6 [1,5,3,0,2,0,4,0,0,0] [] [] t2485 = true := by
  decide +kernel
def t2484 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t2484_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,4,0,0,0] [5] [] t2484 = true := by
  decide +kernel
def t2483 : CertTree := (.advance 4 6 t8402)
theorem t2483_ok : checkTreeNode 11 72 6 [1,0,3,0,2,4,0,0,0,5] [] [] t2483 = true := by
  dsimp only [t2483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8402_ok]
  decide +kernel
def t2482 : CertTree := (.advance 4 6 t8401)
theorem t2482_ok : checkTreeNode 11 72 6 [1,0,3,0,2,4,0,0,5,0] [] [] t2482 = true := by
  dsimp only [t2482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8401_ok]
  decide +kernel
def t2481 : CertTree := (.advance 4 6 t8400)
theorem t2481_ok : checkTreeNode 11 72 6 [1,0,3,0,2,4,0,5,0,0] [] [] t2481 = true := by
  dsimp only [t2481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8400_ok]
  decide +kernel
def t2480 : CertTree := (.dual 9999 [(714,p 0x2aaaa520e290614828f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t2480_ok : checkTreeNode 11 72 6 [1,0,3,0,2,4,5,0,0,0] [] [] t2480 = true := by
  decide +kernel
def t2479 : CertTree := (.dual 30 [(1,p 0x1555554a39841ca1ce4162882),(2,p 0xaaaaaa41cc1ce5122082),(2,p 0x55554f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t2479_ok : checkTreeNode 11 72 6 [1,0,3,5,2,4,0,0,0,0] [] [] t2479 = true := by
  decide +kernel
def t2478 : CertTree := (.conflictDup 0 2 4 6)
theorem t2478_ok : checkTreeNode 11 72 6 [1,5,3,0,2,4,0,0,0,0] [] [] t2478 = true := by
  decide +kernel
def t2477 : CertTree := (.dual 30 [(1,p 0x55555528e610728f1883162882),(2,p 0x55555520e60e728d1483122082),(2,p 0xaaaa9e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t2477_ok : checkTreeNode 11 72 6 [1,0,3,0,2,4,0,0,0,0] [5] [] t2477 = true := by
  decide +kernel
def t510 : CertTree := (.branch false t2484 [(1,t2485),(3,t2486),(5,t2487),(7,t2488),(8,t2489),(9,t2490)])
theorem t510_ok : checkTreeNode 11 72 5 [1,0,3,0,2,0,4,0,0,0] [] [] t510 = true := by
  dsimp only [t510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2484_ok,t2485_ok,t2486_ok,t2487_ok,t2488_ok,t2489_ok,t2490_ok]
  decide +kernel
def t509 : CertTree := (.branch false t2477 [(1,t2478),(3,t2479),(6,t2480),(7,t2481),(8,t2482),(9,t2483)])
theorem t509_ok : checkTreeNode 11 72 5 [1,0,3,0,2,4,0,0,0,0] [] [] t509 = true := by
  dsimp only [t509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2477_ok,t2478_ok,t2479_ok,t2480_ok,t2481_ok,t2482_ok,t2483_ok]
  decide +kernel
end Pure11L72
