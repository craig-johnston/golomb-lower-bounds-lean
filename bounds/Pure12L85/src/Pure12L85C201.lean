import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208567 : CertTree := (.conflictDup 6 8 8 11)
theorem t208567_ok : checkTreeNode 12 85 16 [1,11,9,5,0,6,2,15,10,3,4] [] [] t208567 = true := by
  decide +kernel
def t208566 : CertTree := (.conflictDup 0 3 4 6)
theorem t208566_ok : checkTreeNode 12 85 16 [1,11,9,5,15,6,2,0,10,3,4] [] [] t208566 = true := by
  decide +kernel
def t208565 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208565_ok : checkTreeNode 12 85 16 [1,11,9,5,0,6,2,0,10,3,4] [15] [] t208565 = true := by
  decide +kernel
def t208564 : CertTree := (.conflictDup 6 8 8 11)
theorem t208564_ok : checkTreeNode 12 85 16 [1,8,0,5,6,12,2,15,10,3,4] [] [] t208564 = true := by
  decide +kernel
def t208563 : CertTree := (.conflictDup 2 4 4 7)
theorem t208563_ok : checkTreeNode 12 85 16 [1,8,15,5,6,12,2,0,10,3,4] [] [] t208563 = true := by
  decide +kernel
def t208562 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208562_ok : checkTreeNode 12 85 16 [1,8,0,5,6,12,2,0,10,3,4] [15] [] t208562 = true := by
  decide +kernel
def t202623 : CertTree := (.branch false t208565 [(4,t208566),(7,t208567)])
theorem t202623_ok : checkTreeNode 12 85 15 [1,11,9,5,0,6,2,0,10,3,4] [] [] t202623 = true := by
  dsimp only [t202623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208565_ok,t208566_ok,t208567_ok]
  decide +kernel
def t202622 : CertTree := (.branch false t208562 [(2,t208563),(7,t208564)])
theorem t202622_ok : checkTreeNode 12 85 15 [1,8,0,5,6,12,2,0,10,3,4] [] [] t202622 = true := by
  dsimp only [t202622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208562_ok,t208563_ok,t208564_ok]
  decide +kernel
def t189176 : CertTree := (.advance 2 4 t202623)
theorem t189176_ok : checkTreeNode 12 85 14 [1,11,9,5,0,6,2,0,10,3,4] [] [] t189176 = true := by
  dsimp only [t189176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202623_ok]
  decide +kernel
def t189175 : CertTree := (.conflictDup 0 4 7 10)
theorem t189175_ok : checkTreeNode 12 85 14 [1,9,12,5,0,6,2,13,11,3,4] [] [] t189175 = true := by
  decide +kernel
def t189174 : CertTree := (.conflictDup 3 5 8 11)
theorem t189174_ok : checkTreeNode 12 85 14 [1,9,12,5,13,6,2,0,11,3,4] [] [] t189174 = true := by
  decide +kernel
def t189173 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t189173_ok : checkTreeNode 12 85 14 [1,9,12,5,0,6,2,0,11,3,4] [13] [] t189173 = true := by
  decide +kernel
def t189172 : CertTree := (.conflictDup 6 8 8 10)
theorem t189172_ok : checkTreeNode 12 85 14 [1,9,11,5,0,6,2,13,12,3,4] [] [] t189172 = true := by
  decide +kernel
def t189171 : CertTree := (.conflictDup 4 6 8 11)
theorem t189171_ok : checkTreeNode 12 85 14 [1,9,11,5,13,6,2,0,12,3,4] [] [] t189171 = true := by
  decide +kernel
def t189170 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t189170_ok : checkTreeNode 12 85 14 [1,9,11,5,0,6,2,0,12,3,4] [13] [] t189170 = true := by
  decide +kernel
def t189169 : CertTree := (.advance 5 7 t202622)
theorem t189169_ok : checkTreeNode 12 85 14 [1,8,0,5,6,12,2,0,10,3,4] [] [] t189169 = true := by
  dsimp only [t189169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202622_ok]
  decide +kernel
def t162630 : CertTree := (.advance 8 10 t189176)
theorem t162630_ok : checkTreeNode 12 85 13 [1,11,9,5,0,6,2,0,10,3,4] [] [] t162630 = true := by
  dsimp only [t162630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189176_ok]
  decide +kernel
def t162629 : CertTree := (.conflictDup 1 3 8 11)
theorem t162629_ok : checkTreeNode 12 85 13 [1,10,9,5,0,6,2,0,12,3,4] [] [] t162629 = true := by
  decide +kernel
def t162628 : CertTree := (.conflictDup 2 4 6 8)
theorem t162628_ok : checkTreeNode 12 85 13 [1,10,9,5,0,6,2,12,0,3,4] [] [] t162628 = true := by
  decide +kernel
def t162627 : CertTree := (.conflictDup 0 3 4 7)
theorem t162627_ok : checkTreeNode 12 85 13 [1,10,9,5,12,6,2,0,0,3,4] [] [] t162627 = true := by
  decide +kernel
def t162626 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162626_ok : checkTreeNode 12 85 13 [1,10,9,5,0,6,2,0,0,3,4] [12] [] t162626 = true := by
  decide +kernel
def t162625 : CertTree := (.conflictDup 6 8 8 10)
theorem t162625_ok : checkTreeNode 12 85 13 [1,9,0,5,0,6,2,12,11,3,4] [] [] t162625 = true := by
  decide +kernel
def t162624 : CertTree := (.conflictDup 4 6 8 11)
theorem t162624_ok : checkTreeNode 12 85 13 [1,9,0,5,12,6,2,0,11,3,4] [] [] t162624 = true := by
  decide +kernel
def t162623 : CertTree := (.branch false t189173 [(4,t189174),(7,t189175)])
theorem t162623_ok : checkTreeNode 12 85 13 [1,9,12,5,0,6,2,0,11,3,4] [] [] t162623 = true := by
  dsimp only [t162623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189173_ok,t189174_ok,t189175_ok]
  decide +kernel
def t162622 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162622_ok : checkTreeNode 12 85 13 [1,9,0,5,0,6,2,0,11,3,4] [12] [] t162622 = true := by
  decide +kernel
def t162621 : CertTree := (.branch false t189170 [(4,t189171),(7,t189172)])
theorem t162621_ok : checkTreeNode 12 85 13 [1,9,11,5,0,6,2,0,12,3,4] [] [] t162621 = true := by
  dsimp only [t162621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189170_ok,t189171_ok,t189172_ok]
  decide +kernel
def t162620 : CertTree := (.conflictDup 1 3 5 8)
theorem t162620_ok : checkTreeNode 12 85 13 [1,9,11,5,0,6,2,12,0,3,4] [] [] t162620 = true := by
  decide +kernel
def t162619 : CertTree := (.conflictDup 1 3 4 7)
theorem t162619_ok : checkTreeNode 12 85 13 [1,9,11,5,12,6,2,0,0,3,4] [] [] t162619 = true := by
  decide +kernel
def t162618 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t162618_ok : checkTreeNode 12 85 13 [1,9,11,5,0,6,2,0,0,3,4] [12] [] t162618 = true := by
  decide +kernel
def t162617 : CertTree := (.dual 10 [(1,p 0x44831439882c518828c2),(1,p 0x34631418c6)] [])
theorem t162617_ok : checkTreeNode 12 85 13 [1,8,0,5,6,0,2,12,10,3,4] [] [] t162617 = true := by
  decide +kernel
def t162616 : CertTree := (.advance 8 10 t189169)
theorem t162616_ok : checkTreeNode 12 85 13 [1,8,0,5,6,12,2,0,10,3,4] [] [] t162616 = true := by
  dsimp only [t162616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189169_ok]
  decide +kernel
def t162615 : CertTree := (.conflictDup 2 4 8 11)
theorem t162615_ok : checkTreeNode 12 85 13 [1,8,12,5,6,0,2,0,10,3,4] [] [] t162615 = true := by
  decide +kernel
def t162614 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t162614_ok : checkTreeNode 12 85 13 [1,8,0,5,6,0,2,0,10,3,4] [12] [] t162614 = true := by
  decide +kernel
def t124654 : CertTree := (.conflictDup 6 8 8 10)
theorem t124654_ok : checkTreeNode 12 85 12 [1,0,9,5,0,6,2,11,10,3,4] [] [] t124654 = true := by
  decide +kernel
def t124653 : CertTree := (.conflictDup 4 6 8 11)
theorem t124653_ok : checkTreeNode 12 85 12 [1,0,9,5,11,6,2,0,10,3,4] [] [] t124653 = true := by
  decide +kernel
def t124652 : CertTree := (.advance 0 2 t162630)
theorem t124652_ok : checkTreeNode 12 85 12 [1,11,9,5,0,6,2,0,10,3,4] [] [] t124652 = true := by
  dsimp only [t124652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162630_ok]
  decide +kernel
def t124651 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t124651_ok : checkTreeNode 12 85 12 [1,0,9,5,0,6,2,0,10,3,4] [11] [] t124651 = true := by
  decide +kernel
def t124650 : CertTree := (.branch false t162626 [(4,t162627),(7,t162628),(8,t162629)])
theorem t124650_ok : checkTreeNode 12 85 12 [1,10,9,5,0,6,2,0,0,3,4] [] [] t124650 = true := by
  dsimp only [t124650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162626_ok,t162627_ok,t162628_ok,t162629_ok]
  decide +kernel
def t124649 : CertTree := (.branch false t162622 [(2,t162623),(4,t162624),(7,t162625)])
theorem t124649_ok : checkTreeNode 12 85 12 [1,9,0,5,0,6,2,0,11,3,4] [] [] t124649 = true := by
  dsimp only [t124649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162622_ok,t162623_ok,t162624_ok,t162625_ok]
  decide +kernel
def t124648 : CertTree := (.dual 9996 [(333,p 0x5cb4a05a4e2d262241483c618830c2),(500,p 0x5cb4a05a4e2d2622414834418820c2),(1667,p 0x18c6)] [])
theorem t124648_ok : checkTreeNode 12 85 12 [1,9,0,5,0,6,2,11,0,3,4] [] [] t124648 = true := by
  decide +kernel
def t124647 : CertTree := (.dual 9997 [(141,p 0x5d72d0716830941442083c718838c2),(422,p 0x5d72d0716830841442083c718838c2),(141,p 0x5d72d0716830841442083c518828c2)] [])
theorem t124647_ok : checkTreeNode 12 85 12 [1,9,0,5,11,6,2,0,0,3,4] [] [] t124647 = true := by
  decide +kernel
def t124646 : CertTree := (.branch false t162618 [(4,t162619),(7,t162620),(8,t162621)])
theorem t124646_ok : checkTreeNode 12 85 12 [1,9,11,5,0,6,2,0,0,3,4] [] [] t124646 = true := by
  dsimp only [t124646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162618_ok,t162619_ok,t162620_ok,t162621_ok]
  decide +kernel
def t124645 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124645_ok : checkTreeNode 12 85 12 [1,9,0,5,0,6,2,0,0,3,4] [11] [] t124645 = true := by
  decide +kernel
def t124644 : CertTree := (.branch false t162614 [(2,t162615),(5,t162616),(7,t162617)])
theorem t124644_ok : checkTreeNode 12 85 12 [1,8,0,5,6,0,2,0,10,3,4] [] [] t124644 = true := by
  dsimp only [t124644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162614_ok,t162615_ok,t162616_ok,t162617_ok]
  decide +kernel
def t124643 : CertTree := (.conflictDup 6 8 8 10)
theorem t124643_ok : checkTreeNode 12 85 12 [1,0,5,9,0,6,2,11,10,3,4] [] [] t124643 = true := by
  decide +kernel
def t124642 : CertTree := (.conflictDup 4 6 8 11)
theorem t124642_ok : checkTreeNode 12 85 12 [1,0,5,9,11,6,2,0,10,3,4] [] [] t124642 = true := by
  decide +kernel
def t124641 : CertTree := (.conflictDup 0 3 8 11)
theorem t124641_ok : checkTreeNode 12 85 12 [1,11,5,9,0,6,2,0,10,3,4] [] [] t124641 = true := by
  decide +kernel
def t124640 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t124640_ok : checkTreeNode 12 85 12 [1,0,5,9,0,6,2,0,10,3,4] [11] [] t124640 = true := by
  decide +kernel
def t124639 : CertTree := (.conflictDup 0 3 8 10)
theorem t124639_ok : checkTreeNode 12 85 12 [1,8,5,0,6,0,2,10,11,3,4] [] [] t124639 = true := by
  decide +kernel
def t124638 : CertTree := (.conflictDup 1 3 5 7)
theorem t124638_ok : checkTreeNode 12 85 12 [1,8,5,0,6,11,2,10,0,3,4] [] [] t124638 = true := by
  decide +kernel
def t124637 : CertTree := (.dual 33 [(1,p 0xb96940b49c89062873103186),(2,p 0x5cb4a05a4e4483143988),(1,p 0x5ca4a04a4e4483143988)] [])
theorem t124637_ok : checkTreeNode 12 85 12 [1,8,5,11,6,0,2,10,0,3,4] [] [] t124637 = true := by
  decide +kernel
def t124636 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t124636_ok : checkTreeNode 12 85 12 [1,8,5,0,6,0,2,10,0,3,4] [11] [] t124636 = true := by
  decide +kernel
def t87686 : CertTree := (.branch false t124651 [(1,t124652),(4,t124653),(7,t124654)])
theorem t87686_ok : checkTreeNode 12 85 11 [1,0,9,5,0,6,2,0,10,3,4] [] [] t87686 = true := by
  dsimp only [t87686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124651_ok,t124652_ok,t124653_ok,t124654_ok]
  decide +kernel
def t87685 : CertTree := (.dual 84 [(1,p 0x5cb4a05a4e2d2622414820a31e3882),(6,p 0x5cb4a05a4e2d262241481ca3122082)] [])
theorem t87685_ok : checkTreeNode 12 85 11 [1,0,9,5,0,6,2,10,0,3,4] [] [] t87685 = true := by
  decide +kernel
def t87684 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t87684_ok : checkTreeNode 12 85 11 [1,0,9,5,10,6,2,0,0,3,4] [] [] t87684 = true := by
  decide +kernel
def t87683 : CertTree := (.advance 0 2 t124650)
theorem t87683_ok : checkTreeNode 12 85 11 [1,10,9,5,0,6,2,0,0,3,4] [] [] t87683 = true := by
  dsimp only [t87683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124650_ok]
  decide +kernel
def t87682 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t87682_ok : checkTreeNode 12 85 11 [1,0,9,5,0,6,2,0,0,3,4] [10] [] t87682 = true := by
  decide +kernel
def t87681 : CertTree := (.branch false t124645 [(2,t124646),(4,t124647),(7,t124648),(8,t124649)])
theorem t87681_ok : checkTreeNode 12 85 11 [1,9,0,5,0,6,2,0,0,3,4] [] [] t87681 = true := by
  dsimp only [t87681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124645_ok,t124646_ok,t124647_ok,t124648_ok,t124649_ok]
  decide +kernel
def t87680 : CertTree := (.advance 3 5 t124644)
theorem t87680_ok : checkTreeNode 12 85 11 [1,8,0,5,6,0,2,0,10,3,4] [] [] t87680 = true := by
  dsimp only [t87680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124644_ok]
  decide +kernel
def t87679 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t87679_ok : checkTreeNode 12 85 11 [1,8,0,5,6,0,2,10,0,3,4] [] [] t87679 = true := by
  decide +kernel
def t87678 : CertTree := (.dual 9999 [(789,p 0x5d72d0712830841442083c518828c2),(264,p 0xba2420e2c318818c2),(1315,p 0x4a52)] [])
theorem t87678_ok : checkTreeNode 12 85 11 [1,8,0,5,6,10,2,0,0,3,4] [] [] t87678 = true := by
  decide +kernel
def t87677 : CertTree := (.dual 10002 [(714,p 0x175ca41c89062873103186),(715,p 0xbaa4a0e3c73143188)] [])
theorem t87677_ok : checkTreeNode 12 85 11 [1,8,10,5,6,0,2,0,0,3,4] [] [] t87677 = true := by
  decide +kernel
def t87676 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87676_ok : checkTreeNode 12 85 11 [1,8,0,5,6,0,2,0,0,3,4] [10] [] t87676 = true := by
  decide +kernel
def t87675 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t87675_ok : checkTreeNode 12 85 11 [1,0,5,0,8,0,2,10,6,3,4] [] [] t87675 = true := by
  decide +kernel
def t87674 : CertTree := (.dual 10000 [(357,p 0x2e5a0e2d0612828f1c83162882),(357,p 0x990838b14830e1882),(1072,p 0x990838b10830e1882),(357,p 0x890838b10830e1882)] [])
theorem t87674_ok : checkTreeNode 12 85 11 [1,0,5,0,8,10,2,0,6,3,4] [] [] t87674 = true := by
  decide +kernel
def t87673 : CertTree := (.dual 20 [(2,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f1cc50e1882)] [])
theorem t87673_ok : checkTreeNode 12 85 11 [1,0,5,10,8,0,2,0,6,3,4] [] [] t87673 = true := by
  decide +kernel
def t87672 : CertTree := (.dual 5000 [(263,p 0x2e5a0e44731458a41842082102),(1053,p 0x890838f18c5162106),(263,p 0x89083873182108)] [])
theorem t87672_ok : checkTreeNode 12 85 11 [1,10,5,0,8,0,2,0,6,3,4] [] [] t87672 = true := by
  decide +kernel
def t87671 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t87671_ok : checkTreeNode 12 85 11 [1,0,5,0,8,0,2,0,6,3,4] [10] [] t87671 = true := by
  decide +kernel
def t87670 : CertTree := (.branch false t124640 [(1,t124641),(4,t124642),(7,t124643)])
theorem t87670_ok : checkTreeNode 12 85 11 [1,0,5,9,0,6,2,0,10,3,4] [] [] t87670 = true := by
  dsimp only [t87670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124640_ok,t124641_ok,t124642_ok,t124643_ok]
  decide +kernel
def t87669 : CertTree := (.dual 84 [(1,p 0x5cb4a05a4e2d2622414820a31e3882),(6,p 0x5cb4a05a4e2d262241481ca3122082)] [])
theorem t87669_ok : checkTreeNode 12 85 11 [1,0,5,9,0,6,2,10,0,3,4] [] [] t87669 = true := by
  decide +kernel
def t87668 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t87668_ok : checkTreeNode 12 85 11 [1,0,5,9,10,6,2,0,0,3,4] [] [] t87668 = true := by
  decide +kernel
def t87667 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t87667_ok : checkTreeNode 12 85 11 [1,10,5,9,0,6,2,0,0,3,4] [] [] t87667 = true := by
  decide +kernel
def t87666 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t87666_ok : checkTreeNode 12 85 11 [1,0,5,9,0,6,2,0,0,3,4] [10] [] t87666 = true := by
  decide +kernel
def t87665 : CertTree := (.conflictDup 1 3 8 10)
theorem t87665_ok : checkTreeNode 12 85 11 [1,8,5,0,6,0,2,0,10,3,4] [] [] t87665 = true := by
  decide +kernel
def t87664 : CertTree := (.branch false t124636 [(3,t124637),(5,t124638),(8,t124639)])
theorem t87664_ok : checkTreeNode 12 85 11 [1,8,5,0,6,0,2,10,0,3,4] [] [] t87664 = true := by
  dsimp only [t87664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124636_ok,t124637_ok,t124638_ok,t124639_ok]
  decide +kernel
def t87663 : CertTree := (.dual 4 [(1,p 0x5d12107162106),(1,p 0x1344841c2108)] [])
theorem t87663_ok : checkTreeNode 12 85 11 [1,8,5,0,6,10,2,0,0,3,4] [] [] t87663 = true := by
  decide +kernel
def t87662 : CertTree := (.dual 9999 [(833,p 0x175cb41c89062873103186),(834,p 0x5d121071e318a)] [])
theorem t87662_ok : checkTreeNode 12 85 11 [1,8,5,10,6,0,2,0,0,3,4] [] [] t87662 = true := by
  decide +kernel
def t87661 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87661_ok : checkTreeNode 12 85 11 [1,8,5,0,6,0,2,0,0,3,4] [10] [] t87661 = true := by
  decide +kernel
def t51727 : CertTree := (.dual 10000 [(417,p 0x5cb41c5a0c4472907962882),(416,p 0x5cb41c520c3c72906922082),(1667,p 0x529438a1082),(417,p 0x38a1082)] [])
theorem t51727_ok : checkTreeNode 12 85 10 [1,0,0,5,0,6,2,0,9,3,4] [] [] t51727 = true := by
  decide +kernel
def t51726 : CertTree := (.dual 9996 [(208,p 0xb96940b49c5a4c44829089e3882),(625,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t51726_ok : checkTreeNode 12 85 10 [1,0,0,5,0,6,2,9,0,3,4] [] [] t51726 = true := by
  decide +kernel
def t51725 : CertTree := (.dual 33 [(1,p 0xbae5a0e2d0614828941079e3882),(2,p 0x2ea9283884185922082),(2,p 0x1744841c48a1082)] [])
theorem t51725_ok : checkTreeNode 12 85 10 [1,0,0,5,9,6,2,0,0,3,4] [] [] t51725 = true := by
  decide +kernel
def t51724 : CertTree := (.branch false t87682 [(1,t87683),(4,t87684),(7,t87685),(8,t87686)])
theorem t51724_ok : checkTreeNode 12 85 10 [1,0,9,5,0,6,2,0,0,3,4] [] [] t51724 = true := by
  dsimp only [t51724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87682_ok,t87683_ok,t87684_ok,t87685_ok,t87686_ok]
  decide +kernel
def t51723 : CertTree := (.advance 0 2 t87681)
theorem t51723_ok : checkTreeNode 12 85 10 [1,9,0,5,0,6,2,0,0,3,4] [] [] t51723 = true := by
  dsimp only [t51723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87681_ok]
  decide +kernel
def t51722 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t51722_ok : checkTreeNode 12 85 10 [1,0,0,5,0,6,2,0,0,3,4] [9] [] t51722 = true := by
  decide +kernel
def t51721 : CertTree := (.branch false t87676 [(2,t87677),(5,t87678),(7,t87679),(8,t87680)])
theorem t51721_ok : checkTreeNode 12 85 10 [1,8,0,5,6,0,2,0,0,3,4] [] [] t51721 = true := by
  dsimp only [t51721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87676_ok,t87677_ok,t87678_ok,t87679_ok,t87680_ok]
  decide +kernel
def t51720 : CertTree := (.dual 10000 [(909,p 0x2e5a0e29061e39481ca3162882),(1364,p 0xa1082)] [])
theorem t51720_ok : checkTreeNode 12 85 10 [1,0,6,5,0,8,2,0,9,3,4] [] [] t51720 = true := by
  decide +kernel
def t51719 : CertTree := (.conflictDup 2 4 6 8)
theorem t51719_ok : checkTreeNode 12 85 10 [1,0,6,5,0,8,2,9,0,3,4] [] [] t51719 = true := by
  decide +kernel
def t51718 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t51718_ok : checkTreeNode 12 85 10 [1,0,6,5,9,8,2,0,0,3,4] [] [] t51718 = true := by
  decide +kernel
def t51717 : CertTree := (.conflictDup 0 2 5 7)
theorem t51717_ok : checkTreeNode 12 85 10 [1,9,6,5,0,8,2,0,0,3,4] [] [] t51717 = true := by
  decide +kernel
def t51716 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t51716_ok : checkTreeNode 12 85 10 [1,0,6,5,0,8,2,0,0,3,4] [9] [] t51716 = true := by
  decide +kernel
def t51715 : CertTree := (.branch false t87671 [(1,t87672),(3,t87673),(5,t87674),(7,t87675)])
theorem t51715_ok : checkTreeNode 12 85 10 [1,0,5,0,8,0,2,0,6,3,4] [] [] t51715 = true := by
  dsimp only [t51715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87671_ok,t87672_ok,t87673_ok,t87674_ok,t87675_ok]
  decide +kernel
def t51714 : CertTree := (.dual 2501 [(139,p 0x5cb41c5a0c44f1c83162882),(243,p 0x22420e3c910830e1882),(104,p 0x22420e2c910830e1882)] [])
theorem t51714_ok : checkTreeNode 12 85 10 [1,0,5,0,0,6,2,0,9,3,4] [] [] t51714 = true := by
  decide +kernel
def t51713 : CertTree := (.dual 10002 [(244,p 0xb96940b49c5a4c4511c831a3082),(366,p 0xb96940b49c5a4c44f1c83122082),(1341,p 0x525234910830e1882)] [])
theorem t51713_ok : checkTreeNode 12 85 10 [1,0,5,0,0,6,2,9,0,3,4] [] [] t51713 = true := by
  decide +kernel
def t51712 : CertTree := (.dual 10002 [(217,p 0xbae5a0e2d061482911c831e3882),(218,p 0xbae5a0e2d061482911c831a3082),(435,p 0x5d1210710830b10830e1882),(434,p 0x5d1210710830910830e1882),(435,p 0xb90840910830e1882)] [])
theorem t51712_ok : checkTreeNode 12 85 10 [1,0,5,0,9,6,2,0,0,3,4] [] [] t51712 = true := by
  decide +kernel
def t51711 : CertTree := (.branch false t87666 [(1,t87667),(4,t87668),(7,t87669),(8,t87670)])
theorem t51711_ok : checkTreeNode 12 85 10 [1,0,5,9,0,6,2,0,0,3,4] [] [] t51711 = true := by
  dsimp only [t51711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87666_ok,t87667_ok,t87668_ok,t87669_ok,t87670_ok]
  decide +kernel
def t51710 : CertTree := (.dual 10000 [(3333,p 0x2e89083884187922106),(3334,p 0x2108)] [])
theorem t51710_ok : checkTreeNode 12 85 10 [1,9,5,0,0,6,2,0,0,3,4] [] [] t51710 = true := by
  decide +kernel
def t51709 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t51709_ok : checkTreeNode 12 85 10 [1,0,5,0,0,6,2,0,0,3,4] [9] [] t51709 = true := by
  decide +kernel
def t51708 : CertTree := (.conflictDup 6 8 8 10)
theorem t51708_ok : checkTreeNode 12 85 10 [1,0,5,0,6,0,2,9,8,3,4] [] [] t51708 = true := by
  decide +kernel
def t51707 : CertTree := (.conflictDup 4 6 8 11)
theorem t51707_ok : checkTreeNode 12 85 10 [1,0,5,0,6,9,2,0,8,3,4] [] [] t51707 = true := by
  decide +kernel
def t51706 : CertTree := (.conflictDup 3 5 8 11)
theorem t51706_ok : checkTreeNode 12 85 10 [1,0,5,9,6,0,2,0,8,3,4] [] [] t51706 = true := by
  decide +kernel
def t51705 : CertTree := (.conflictDup 0 3 8 11)
theorem t51705_ok : checkTreeNode 12 85 10 [1,9,5,0,6,0,2,0,8,3,4] [] [] t51705 = true := by
  decide +kernel
def t51704 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t51704_ok : checkTreeNode 12 85 10 [1,0,5,0,6,0,2,0,8,3,4] [9] [] t51704 = true := by
  decide +kernel
def t51703 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t51703_ok : checkTreeNode 12 85 10 [1,0,5,0,6,0,2,8,9,3,4] [] [] t51703 = true := by
  decide +kernel
def t51702 : CertTree := (.dual 10002 [(244,p 0x2e5a502d271693111c831a3082),(366,p 0x2e5a502d2716930f1c83122082),(1341,p 0x14948910830e1882)] [])
theorem t51702_ok : checkTreeNode 12 85 10 [1,0,5,0,6,9,2,8,0,3,4] [] [] t51702 = true := by
  decide +kernel
def t51701 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t51701_ok : checkTreeNode 12 85 10 [1,0,5,9,6,0,2,8,0,3,4] [] [] t51701 = true := by
  decide +kernel
def t51700 : CertTree := (.conflictDup 0 2 6 8)
theorem t51700_ok : checkTreeNode 12 85 10 [1,9,5,0,6,0,2,8,0,3,4] [] [] t51700 = true := by
  decide +kernel
def t51699 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t51699_ok : checkTreeNode 12 85 10 [1,0,5,0,6,0,2,8,0,3,4] [9] [] t51699 = true := by
  decide +kernel
def t51698 : CertTree := (.branch false t87661 [(3,t87662),(5,t87663),(7,t87664),(8,t87665)])
theorem t51698_ok : checkTreeNode 12 85 10 [1,8,5,0,6,0,2,0,0,3,4] [] [] t51698 = true := by
  dsimp only [t51698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87661_ok,t87662_ok,t87663_ok,t87664_ok,t87665_ok]
  decide +kernel
def t51697 : CertTree := (.dual 10000 [(909,p 0x2e5a0e29061e39481ca3162882),(1364,p 0xa1082)] [])
theorem t51697_ok : checkTreeNode 12 85 10 [1,0,5,6,0,8,2,0,9,3,4] [] [] t51697 = true := by
  decide +kernel
def t51696 : CertTree := (.conflictDup 2 4 6 8)
theorem t51696_ok : checkTreeNode 12 85 10 [1,0,5,6,0,8,2,9,0,3,4] [] [] t51696 = true := by
  decide +kernel
def t51695 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t51695_ok : checkTreeNode 12 85 10 [1,0,5,6,9,8,2,0,0,3,4] [] [] t51695 = true := by
  decide +kernel
def t51694 : CertTree := (.conflictDup 0 2 5 7)
theorem t51694_ok : checkTreeNode 12 85 10 [1,9,5,6,0,8,2,0,0,3,4] [] [] t51694 = true := by
  decide +kernel
def t51693 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t51693_ok : checkTreeNode 12 85 10 [1,0,5,6,0,8,2,0,0,3,4] [9] [] t51693 = true := by
  decide +kernel
def t27175 : CertTree := (.branch false t51722 [(1,t51723),(2,t51724),(4,t51725),(7,t51726),(8,t51727)])
theorem t27175_ok : checkTreeNode 12 85 9 [1,0,0,5,0,6,2,0,0,3,4] [] [] t27175 = true := by
  dsimp only [t27175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51722_ok,t51723_ok,t51724_ok,t51725_ok,t51726_ok,t51727_ok]
  decide +kernel
def t27174 : CertTree := (.conflictDup 3 5 8 10)
theorem t27174_ok : checkTreeNode 12 85 9 [1,0,0,5,6,0,2,0,8,3,4] [] [] t27174 = true := by
  decide +kernel
def t27173 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t27173_ok : checkTreeNode 12 85 9 [1,0,0,5,6,0,2,8,0,3,4] [] [] t27173 = true := by
  decide +kernel
def t27172 : CertTree := (.dual 13 [(1,p 0x5d72d071283084146962882),(1,p 0x1744841c38e1882)] [])
theorem t27172_ok : checkTreeNode 12 85 9 [1,0,0,5,6,8,2,0,0,3,4] [] [] t27172 = true := by
  decide +kernel
def t27171 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t27171_ok : checkTreeNode 12 85 9 [1,0,8,5,6,0,2,0,0,3,4] [] [] t27171 = true := by
  decide +kernel
def t27170 : CertTree := (.advance 0 2 t51721)
theorem t27170_ok : checkTreeNode 12 85 9 [1,8,0,5,6,0,2,0,0,3,4] [] [] t27170 = true := by
  dsimp only [t27170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51721_ok]
  decide +kernel
def t27169 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t27169_ok : checkTreeNode 12 85 9 [1,0,0,5,6,0,2,0,0,3,4] [8] [] t27169 = true := by
  decide +kernel
def t27168 : CertTree := (.conflictDup 2 4 8 10)
theorem t27168_ok : checkTreeNode 12 85 9 [1,0,6,5,0,0,2,0,8,3,4] [] [] t27168 = true := by
  decide +kernel
def t27167 : CertTree := (.dual 10000 [(682,p 0xb96940b49c9a2394818a3162882),(454,p 0xb94940a49c89e294814a3122082),(228,p 0xf14a50e1882),(113,p 0x1cc60e1882),(228,p 0x18c60a1082)] [])
theorem t27167_ok : checkTreeNode 12 85 9 [1,0,6,5,0,0,2,8,0,3,4] [] [] t27167 = true := by
  decide +kernel
def t27166 : CertTree := (.branch false t51716 [(1,t51717),(4,t51718),(7,t51719),(8,t51720)])
theorem t27166_ok : checkTreeNode 12 85 9 [1,0,6,5,0,8,2,0,0,3,4] [] [] t27166 = true := by
  dsimp only [t27166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51716_ok,t51717_ok,t51718_ok,t51719_ok,t51720_ok]
  decide +kernel
def t27165 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t27165_ok : checkTreeNode 12 85 9 [1,0,6,5,8,0,2,0,0,3,4] [] [] t27165 = true := by
  decide +kernel
def t27164 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t27164_ok : checkTreeNode 12 85 9 [1,8,6,5,0,0,2,0,0,3,4] [] [] t27164 = true := by
  decide +kernel
def t27163 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t27163_ok : checkTreeNode 12 85 9 [1,0,6,5,0,0,2,0,0,3,4] [8] [] t27163 = true := by
  decide +kernel
def t27162 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t27162_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,2,8,6,3,4] [] [] t27162 = true := by
  decide +kernel
def t27161 : CertTree := (.dual 10000 [(278,p 0x5cb41c5a0c4cf1c83162882),(555,p 0x5cb41c520c3cf1483122082),(2223,p 0xb10840a1082),(277,p 0x294a)] [])
theorem t27161_ok : checkTreeNode 12 85 9 [1,0,5,0,0,8,2,0,6,3,4] [] [] t27161 = true := by
  decide +kernel
def t27160 : CertTree := (.advance 8 10 t51715)
theorem t27160_ok : checkTreeNode 12 85 9 [1,0,5,0,8,0,2,0,6,3,4] [] [] t27160 = true := by
  dsimp only [t27160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51715_ok]
  decide +kernel
def t27159 : CertTree := (.conflictDup 2 4 8 11)
theorem t27159_ok : checkTreeNode 12 85 9 [1,0,5,8,0,0,2,0,6,3,4] [] [] t27159 = true := by
  decide +kernel
def t27158 : CertTree := (.conflictDup 1 3 8 11)
theorem t27158_ok : checkTreeNode 12 85 9 [1,8,5,0,0,0,2,0,6,3,4] [] [] t27158 = true := by
  decide +kernel
def t27157 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t27157_ok : checkTreeNode 12 85 9 [1,0,5,0,0,0,2,0,6,3,4] [8] [] t27157 = true := by
  decide +kernel
def t27156 : CertTree := (.branch false t51709 [(1,t51710),(3,t51711),(4,t51712),(7,t51713),(8,t51714)])
theorem t27156_ok : checkTreeNode 12 85 9 [1,0,5,0,0,6,2,0,0,3,4] [] [] t27156 = true := by
  dsimp only [t27156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51709_ok,t51710_ok,t51711_ok,t51712_ok,t51713_ok,t51714_ok]
  decide +kernel
def t27155 : CertTree := (.branch false t51704 [(1,t51705),(3,t51706),(5,t51707),(7,t51708)])
theorem t27155_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,2,0,8,3,4] [] [] t27155 = true := by
  dsimp only [t27155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51704_ok,t51705_ok,t51706_ok,t51707_ok,t51708_ok]
  decide +kernel
def t27154 : CertTree := (.branch false t51699 [(1,t51700),(3,t51701),(5,t51702),(8,t51703)])
theorem t27154_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,2,8,0,3,4] [] [] t27154 = true := by
  dsimp only [t27154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51699_ok,t51700_ok,t51701_ok,t51702_ok,t51703_ok]
  decide +kernel
def t27153 : CertTree := (.dual 10009 [(125,p 0xbae5a0e2d0616829120831e3882),(188,p 0xbae5a0e2d0614829120831e3882),(125,p 0xbae5a0e2d061482911c831a3082),(1250,p 0xba2420e14840e1882)] [])
theorem t27153_ok : checkTreeNode 12 85 9 [1,0,5,0,6,8,2,0,0,3,4] [] [] t27153 = true := by
  decide +kernel
def t27152 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t27152_ok : checkTreeNode 12 85 9 [1,0,5,8,6,0,2,0,0,3,4] [] [] t27152 = true := by
  decide +kernel
def t27151 : CertTree := (.advance 0 2 t51698)
theorem t27151_ok : checkTreeNode 12 85 9 [1,8,5,0,6,0,2,0,0,3,4] [] [] t27151 = true := by
  dsimp only [t27151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51698_ok]
  decide +kernel
def t27150 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t27150_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,2,0,0,3,4] [8] [] t27150 = true := by
  decide +kernel
def t27149 : CertTree := (.conflictDup 2 4 8 10)
theorem t27149_ok : checkTreeNode 12 85 9 [1,0,5,6,0,0,2,0,8,3,4] [] [] t27149 = true := by
  decide +kernel
def t27148 : CertTree := (.dual 10000 [(682,p 0xb96940b49c9a2394818a3162882),(454,p 0xb94940a49c89e294814a3122082),(228,p 0xf14a50e1882),(113,p 0x1cc60e1882),(228,p 0x18c60a1082)] [])
theorem t27148_ok : checkTreeNode 12 85 9 [1,0,5,6,0,0,2,8,0,3,4] [] [] t27148 = true := by
  decide +kernel
def t27147 : CertTree := (.branch false t51693 [(1,t51694),(4,t51695),(7,t51696),(8,t51697)])
theorem t27147_ok : checkTreeNode 12 85 9 [1,0,5,6,0,8,2,0,0,3,4] [] [] t27147 = true := by
  dsimp only [t27147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51693_ok,t51694_ok,t51695_ok,t51696_ok,t51697_ok]
  decide +kernel
def t27146 : CertTree := (.dual 10000 [(833,p 0xbae5a0e448314398818c3162882),(834,p 0x2e890838f18c50e1882)] [])
theorem t27146_ok : checkTreeNode 12 85 9 [1,0,5,6,8,0,2,0,0,3,4] [] [] t27146 = true := by
  decide +kernel
def t27145 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t27145_ok : checkTreeNode 12 85 9 [1,8,5,6,0,0,2,0,0,3,4] [] [] t27145 = true := by
  decide +kernel
def t27144 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t27144_ok : checkTreeNode 12 85 9 [1,0,5,6,0,0,2,0,0,3,4] [8] [] t27144 = true := by
  decide +kernel
def t13617 : CertTree := (.advance 5 7 t27175)
theorem t13617_ok : checkTreeNode 12 85 8 [1,0,0,5,0,6,2,0,0,3,4] [] [] t13617 = true := by
  dsimp only [t13617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27175_ok]
  decide +kernel
def t13616 : CertTree := (.branch false t27169 [(1,t27170),(2,t27171),(5,t27172),(7,t27173),(8,t27174)])
theorem t13616_ok : checkTreeNode 12 85 8 [1,0,0,5,6,0,2,0,0,3,4] [] [] t13616 = true := by
  dsimp only [t13616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27169_ok,t27170_ok,t27171_ok,t27172_ok,t27173_ok,t27174_ok]
  decide +kernel
def t13615 : CertTree := (.branch false t27163 [(1,t27164),(4,t27165),(5,t27166),(7,t27167),(8,t27168)])
theorem t13615_ok : checkTreeNode 12 85 8 [1,0,6,5,0,0,2,0,0,3,4] [] [] t13615 = true := by
  dsimp only [t13615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27163_ok,t27164_ok,t27165_ok,t27166_ok,t27167_ok,t27168_ok]
  decide +kernel
def t13614 : CertTree := (.branch false t27157 [(1,t27158),(3,t27159),(4,t27160),(5,t27161),(7,t27162)])
theorem t13614_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,2,0,6,3,4] [] [] t13614 = true := by
  dsimp only [t13614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27157_ok,t27158_ok,t27159_ok,t27160_ok,t27161_ok,t27162_ok]
  decide +kernel
def t13613 : CertTree := (.advance 5 7 t27156)
theorem t13613_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,2,0,0,3,4] [] [] t13613 = true := by
  dsimp only [t13613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27156_ok]
  decide +kernel
def t13612 : CertTree := (.branch false t27150 [(1,t27151),(3,t27152),(5,t27153),(7,t27154),(8,t27155)])
theorem t13612_ok : checkTreeNode 12 85 8 [1,0,5,0,6,0,2,0,0,3,4] [] [] t13612 = true := by
  dsimp only [t13612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27150_ok,t27151_ok,t27152_ok,t27153_ok,t27154_ok,t27155_ok]
  decide +kernel
def t13611 : CertTree := (.branch false t27144 [(1,t27145),(4,t27146),(5,t27147),(7,t27148),(8,t27149)])
theorem t13611_ok : checkTreeNode 12 85 8 [1,0,5,6,0,0,2,0,0,3,4] [] [] t13611 = true := by
  dsimp only [t13611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27144_ok,t27145_ok,t27146_ok,t27147_ok,t27148_ok,t27149_ok]
  decide +kernel
def t13575 : CertTree := (.conflictDup 6 8 9 11)
theorem t13575_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,2,7,3,5,4] [] [] t13575 = true := by
  decide +kernel
def t13574 : CertTree := (.conflictDup 5 7 9 11)
theorem t13574_ok : checkTreeNode 12 85 8 [1,0,0,0,6,7,2,0,3,5,4] [] [] t13574 = true := by
  decide +kernel
def t13573 : CertTree := (.dual 20 [(1,p 0x5cb41c99062873106962882),(1,p 0x5cb41c88e62873106962882),(2,p 0x18c60a1082)] [])
theorem t13573_ok : checkTreeNode 12 85 8 [1,0,0,7,6,0,2,0,3,5,4] [] [] t13573 = true := by
  decide +kernel
def t13572 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13572_ok : checkTreeNode 12 85 8 [1,0,7,0,6,0,2,0,3,5,4] [] [] t13572 = true := by
  decide +kernel
def t13571 : CertTree := (.conflictDup 0 2 8 10)
theorem t13571_ok : checkTreeNode 12 85 8 [1,7,0,0,6,0,2,0,3,5,4] [] [] t13571 = true := by
  decide +kernel
def t13570 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13570_ok : checkTreeNode 12 85 8 [1,0,0,0,6,0,2,0,3,5,4] [7] [] t13570 = true := by
  decide +kernel
def t13569 : CertTree := (.conflictDup 6 8 9 11)
theorem t13569_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,2,7,3,5,4] [] [] t13569 = true := by
  decide +kernel
def t13568 : CertTree := (.conflictDup 5 7 9 11)
theorem t13568_ok : checkTreeNode 12 85 8 [1,0,6,0,0,7,2,0,3,5,4] [] [] t13568 = true := by
  decide +kernel
def t13567 : CertTree := (.dual 10001 [(1667,p 0x54941c78e628b14830e1882),(833,p 0x44841c78e628b14830e1882)] [])
theorem t13567_ok : checkTreeNode 12 85 8 [1,0,6,0,7,0,2,0,3,5,4] [] [] t13567 = true := by
  decide +kernel
def t13566 : CertTree := (.dual 10000 [(667,p 0x5cb41c99e39481ca3162882),(266,p 0x5ca41c89e394814a3122082),(400,p 0x26420e3cb14a4122082),(334,p 0x1cc60a1082)] [])
theorem t13566_ok : checkTreeNode 12 85 8 [1,0,6,7,0,0,2,0,3,5,4] [] [] t13566 = true := by
  decide +kernel
def t13565 : CertTree := (.conflictDup 0 2 8 10)
theorem t13565_ok : checkTreeNode 12 85 8 [1,7,6,0,0,0,2,0,3,5,4] [] [] t13565 = true := by
  decide +kernel
def t13564 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t13564_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,2,0,3,5,4] [7] [] t13564 = true := by
  decide +kernel
def t6137 : CertTree := (.dual 10000 [(909,p 0xb9683913c72905922082),(1818,p 0x10840f2c529048a1082),(455,p 0xa1082)] [])
theorem t6137_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,2,0,6,3,4] [] [] t6137 = true := by
  decide +kernel
def t6136 : CertTree := (.dual 10005 [(280,p 0x172d281693974482907962882),(124,p 0x172d281693954472905962882),(403,p 0x172d281693934472905962882),(125,p 0x172d281693934472905922082),(93,p 0x34529438a1082),(1211,p 0x38a1082),(93,p 0xa1082)] [])
theorem t6136_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,2,6,0,3,4] [] [] t6136 = true := by
  decide +kernel
def t6135 : CertTree := (.advance 9 11 t13617)
theorem t6135_ok : checkTreeNode 12 85 7 [1,0,0,5,0,6,2,0,0,3,4] [] [] t6135 = true := by
  dsimp only [t6135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13617_ok]
  decide +kernel
def t6134 : CertTree := (.advance 9 11 t13616)
theorem t6134_ok : checkTreeNode 12 85 7 [1,0,0,5,6,0,2,0,0,3,4] [] [] t6134 = true := by
  dsimp only [t6134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13616_ok]
  decide +kernel
def t6133 : CertTree := (.advance 9 11 t13615)
theorem t6133_ok : checkTreeNode 12 85 7 [1,0,6,5,0,0,2,0,0,3,4] [] [] t6133 = true := by
  dsimp only [t6133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13615_ok]
  decide +kernel
def t6132 : CertTree := (.conflictDup 0 2 9 11)
theorem t6132_ok : checkTreeNode 12 85 7 [1,6,0,5,0,0,2,0,0,3,4] [] [] t6132 = true := by
  decide +kernel
def t6131 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t6131_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,2,0,0,3,4] [6] [] t6131 = true := by
  decide +kernel
def t6130 : CertTree := (.advance 9 11 t13614)
theorem t6130_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,2,0,6,3,4] [] [] t6130 = true := by
  dsimp only [t6130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13614_ok]
  decide +kernel
def t6129 : CertTree := (.dual 10000 [(357,p 0x172d2816939344f1883162882),(714,p 0x172d2816939144d1483122082),(358,p 0x3cb10840e1882),(714,p 0x34b10840a1082)] [])
theorem t6129_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,2,6,0,3,4] [] [] t6129 = true := by
  decide +kernel
def t6128 : CertTree := (.advance 9 11 t13613)
theorem t6128_ok : checkTreeNode 12 85 7 [1,0,5,0,0,6,2,0,0,3,4] [] [] t6128 = true := by
  dsimp only [t6128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13613_ok]
  decide +kernel
def t6127 : CertTree := (.advance 9 11 t13612)
theorem t6127_ok : checkTreeNode 12 85 7 [1,0,5,0,6,0,2,0,0,3,4] [] [] t6127 = true := by
  dsimp only [t6127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13612_ok]
  decide +kernel
def t6126 : CertTree := (.advance 9 11 t13611)
theorem t6126_ok : checkTreeNode 12 85 7 [1,0,5,6,0,0,2,0,0,3,4] [] [] t6126 = true := by
  dsimp only [t6126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13611_ok]
  decide +kernel
def t6125 : CertTree := (.conflictDup 0 2 9 11)
theorem t6125_ok : checkTreeNode 12 85 7 [1,6,5,0,0,0,2,0,0,3,4] [] [] t6125 = true := by
  decide +kernel
def t6124 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t6124_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,2,0,0,3,4] [6] [] t6124 = true := by
  decide +kernel
def t6093 : CertTree := (.conflictDup 7 9 9 11)
theorem t6093_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,2,6,3,5,4] [] [] t6093 = true := by
  decide +kernel
def t6092 : CertTree := (.conflictDup 5 7 8 10)
theorem t6092_ok : checkTreeNode 12 85 7 [1,0,0,0,0,6,2,0,3,5,4] [] [] t6092 = true := by
  decide +kernel
def t6091 : CertTree := (.branch false t13570 [(1,t13571),(2,t13572),(3,t13573),(5,t13574),(7,t13575)])
theorem t6091_ok : checkTreeNode 12 85 7 [1,0,0,0,6,0,2,0,3,5,4] [] [] t6091 = true := by
  dsimp only [t6091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13570_ok,t13571_ok,t13572_ok,t13573_ok,t13574_ok,t13575_ok]
  decide +kernel
def t6090 : CertTree := (.dual 20 [(1,p 0xb9683933c72905962882),(1,p 0xb9683933c72905922082),(1,p 0xf2c529048a1082),(2,p 0x34529438a1082)] [])
theorem t6090_ok : checkTreeNode 12 85 7 [1,0,0,6,0,0,2,0,3,5,4] [] [] t6090 = true := by
  decide +kernel
def t6089 : CertTree := (.branch false t13564 [(1,t13565),(3,t13566),(4,t13567),(5,t13568),(7,t13569)])
theorem t6089_ok : checkTreeNode 12 85 7 [1,0,6,0,0,0,2,0,3,5,4] [] [] t6089 = true := by
  dsimp only [t6089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13564_ok,t13565_ok,t13566_ok,t13567_ok,t13568_ok,t13569_ok]
  decide +kernel
def t6088 : CertTree := (.dual 9998 [(588,p 0xb9683933cf2c418820c2),(588,p 0xb94838f3cb24318818c2),(1471,p 0x1e59218c6),(2059,p 0x59218c6)] [])
theorem t6088_ok : checkTreeNode 12 85 7 [1,6,0,0,0,0,2,0,3,5,4] [] [] t6088 = true := by
  decide +kernel
def t6087 : CertTree := (.dual 48 [(2,p 0x172d072689e6962882),(1,p 0x1725072279a5922082),(2,p 0x1721072279a4922082),(3,p 0x1121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t6087_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,2,0,3,5,4] [6] [] t6087 = true := by
  decide +kernel
def t2279 : CertTree := (.branch false t6131 [(1,t6132),(2,t6133),(4,t6134),(5,t6135),(7,t6136),(8,t6137)])
theorem t2279_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,2,0,0,3,4] [] [] t2279 = true := by
  dsimp only [t2279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6131_ok,t6132_ok,t6133_ok,t6134_ok,t6135_ok,t6136_ok,t6137_ok]
  decide +kernel
def t2278 : CertTree := (.branch false t6124 [(1,t6125),(3,t6126),(4,t6127),(5,t6128),(7,t6129),(8,t6130)])
theorem t2278_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,2,0,0,3,4] [] [] t2278 = true := by
  dsimp only [t2278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6124_ok,t6125_ok,t6126_ok,t6127_ok,t6128_ok,t6129_ok,t6130_ok]
  decide +kernel
def t2276 : CertTree := (.dual 48 [(2,p 0x5d72d072689e6962882),(1,p 0x5d725072279a5922082),(2,p 0x5d721072279a4922082),(3,p 0x5d121071e69638e1882),(1,p 0x421034b10840a1082)] [])
theorem t2276_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,2,0,0,3,4] [5] [] t2276 = true := by
  decide +kernel
def t2250 : CertTree := (.branch false t6087 [(1,t6088),(2,t6089),(3,t6090),(4,t6091),(5,t6092),(7,t6093)])
theorem t2250_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,2,0,3,5,4] [] [] t2250 = true := by
  dsimp only [t2250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6087_ok,t6088_ok,t6089_ok,t6090_ok,t6091_ok,t6092_ok,t6093_ok]
  decide +kernel
end Pure12L85
