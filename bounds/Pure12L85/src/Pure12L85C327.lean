import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t140589 : CertTree := (.conflictDup 5 7 8 10)
theorem t140589_ok : checkTreeNode 12 85 12 [1,6,0,0,5,3,11,9,4,10,2] [] [] t140589 = true := by
  decide +kernel
def t140588 : CertTree := (.conflictDup 3 5 8 11)
theorem t140588_ok : checkTreeNode 12 85 12 [1,6,0,11,5,3,0,9,4,10,2] [] [] t140588 = true := by
  decide +kernel
def t140587 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t140587_ok : checkTreeNode 12 85 12 [1,6,11,0,5,3,0,9,4,10,2] [] [] t140587 = true := by
  decide +kernel
def t140586 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t140586_ok : checkTreeNode 12 85 12 [1,6,0,0,5,3,0,9,4,10,2] [11] [] t140586 = true := by
  decide +kernel
def t140585 : CertTree := (.conflictDup 7 9 9 11)
theorem t140585_ok : checkTreeNode 12 85 12 [1,6,0,10,5,3,0,9,4,11,2] [] [] t140585 = true := by
  decide +kernel
def t140584 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t140584_ok : checkTreeNode 12 85 12 [1,6,0,10,5,3,11,9,4,0,2] [] [] t140584 = true := by
  decide +kernel
def t140583 : CertTree := (.conflictDup 0 3 3 6)
theorem t140583_ok : checkTreeNode 12 85 12 [1,6,11,10,5,3,0,9,4,0,2] [] [] t140583 = true := by
  decide +kernel
def t140582 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t140582_ok : checkTreeNode 12 85 12 [1,6,0,10,5,3,0,9,4,0,2] [11] [] t140582 = true := by
  decide +kernel
def t140581 : CertTree := (.conflictDup 7 9 9 11)
theorem t140581_ok : checkTreeNode 12 85 12 [1,6,10,0,5,3,0,9,4,11,2] [] [] t140581 = true := by
  decide +kernel
def t140580 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t140580_ok : checkTreeNode 12 85 12 [1,6,10,0,5,3,11,9,4,0,2] [] [] t140580 = true := by
  decide +kernel
def t140579 : CertTree := (.conflictDup 1 3 3 5)
theorem t140579_ok : checkTreeNode 12 85 12 [1,6,10,11,5,3,0,9,4,0,2] [] [] t140579 = true := by
  decide +kernel
def t140578 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140578_ok : checkTreeNode 12 85 12 [1,6,10,0,5,3,0,9,4,0,2] [11] [] t140578 = true := by
  decide +kernel
def t140577 : CertTree := (.conflictDup 1 3 8 10)
theorem t140577_ok : checkTreeNode 12 85 12 [1,6,9,0,5,3,0,10,4,11,2] [] [] t140577 = true := by
  decide +kernel
def t140576 : CertTree := (.conflictDup 5 7 7 9)
theorem t140576_ok : checkTreeNode 12 85 12 [1,6,9,0,5,3,11,10,4,0,2] [] [] t140576 = true := by
  decide +kernel
def t140575 : CertTree := (.conflictDup 0 3 3 5)
theorem t140575_ok : checkTreeNode 12 85 12 [1,6,9,11,5,3,0,10,4,0,2] [] [] t140575 = true := by
  decide +kernel
def t140574 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140574_ok : checkTreeNode 12 85 12 [1,6,9,0,5,3,0,10,4,0,2] [11] [] t140574 = true := by
  decide +kernel
def t140573 : CertTree := (.conflictDup 5 7 9 11)
theorem t140573_ok : checkTreeNode 12 85 12 [1,6,9,0,5,3,10,0,4,11,2] [] [] t140573 = true := by
  decide +kernel
def t140572 : CertTree := (.conflictDup 1 3 7 9)
theorem t140572_ok : checkTreeNode 12 85 12 [1,6,9,0,5,3,10,11,4,0,2] [] [] t140572 = true := by
  decide +kernel
def t140571 : CertTree := (.conflictDup 0 3 3 5)
theorem t140571_ok : checkTreeNode 12 85 12 [1,6,9,11,5,3,10,0,4,0,2] [] [] t140571 = true := by
  decide +kernel
def t140570 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t140570_ok : checkTreeNode 12 85 12 [1,6,9,0,5,3,10,0,4,0,2] [11] [] t140570 = true := by
  decide +kernel
def t140569 : CertTree := (.conflictDup 3 6 8 11)
theorem t140569_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,0,6,4,11,2] [] [] t140569 = true := by
  decide +kernel
def t140568 : CertTree := (.conflictDup 3 6 6 8)
theorem t140568_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,11,6,4,0,2] [] [] t140568 = true := by
  decide +kernel
def t140567 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t140567_ok : checkTreeNode 12 85 12 [1,7,11,5,9,3,0,6,4,0,2] [] [] t140567 = true := by
  decide +kernel
def t140566 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t140566_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,0,6,4,0,2] [11] [] t140566 = true := by
  decide +kernel
def t140565 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t140565_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,6,11,4,10,2] [] [] t140565 = true := by
  decide +kernel
def t140564 : CertTree := (.conflictDup 3 5 8 11)
theorem t140564_ok : checkTreeNode 12 85 12 [1,7,0,5,11,3,6,0,4,10,2] [] [] t140564 = true := by
  decide +kernel
def t140563 : CertTree := (.conflictDup 2 4 8 11)
theorem t140563_ok : checkTreeNode 12 85 12 [1,7,11,5,0,3,6,0,4,10,2] [] [] t140563 = true := by
  decide +kernel
def t140562 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t140562_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,6,0,4,10,2] [11] [] t140562 = true := by
  decide +kernel
def t140561 : CertTree := (.conflictDup 1 3 8 11)
theorem t140561_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,6,0,4,11,2] [] [] t140561 = true := by
  decide +kernel
def t140560 : CertTree := (.conflictDup 2 4 7 9)
theorem t140560_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,6,11,4,0,2] [] [] t140560 = true := by
  decide +kernel
def t140559 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t140559_ok : checkTreeNode 12 85 12 [1,7,10,5,11,3,6,0,4,0,2] [] [] t140559 = true := by
  decide +kernel
def t140558 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t140558_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,6,0,4,0,2] [11] [] t140558 = true := by
  decide +kernel
def t140557 : CertTree := (.conflictDup 5 7 8 11)
theorem t140557_ok : checkTreeNode 12 85 12 [1,6,0,5,0,3,11,9,4,8,2] [] [] t140557 = true := by
  decide +kernel
def t140556 : CertTree := (.conflictDup 4 6 8 11)
theorem t140556_ok : checkTreeNode 12 85 12 [1,6,0,5,11,3,0,9,4,8,2] [] [] t140556 = true := by
  decide +kernel
def t140555 : CertTree := (.conflictDup 0 4 7 11)
theorem t140555_ok : checkTreeNode 12 85 12 [1,6,11,5,0,3,0,9,4,8,2] [] [] t140555 = true := by
  decide +kernel
def t140554 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t140554_ok : checkTreeNode 12 85 12 [1,6,0,5,0,3,0,9,4,8,2] [11] [] t140554 = true := by
  decide +kernel
def t140553 : CertTree := (.conflictDup 0 3 9 11)
theorem t140553_ok : checkTreeNode 12 85 12 [1,7,5,0,6,3,0,10,4,11,2] [] [] t140553 = true := by
  decide +kernel
def t140552 : CertTree := (.conflictDup 5 7 7 9)
theorem t140552_ok : checkTreeNode 12 85 12 [1,7,5,0,6,3,11,10,4,0,2] [] [] t140552 = true := by
  decide +kernel
def t140551 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t140551_ok : checkTreeNode 12 85 12 [1,7,5,11,6,3,0,10,4,0,2] [] [] t140551 = true := by
  decide +kernel
def t140550 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t140550_ok : checkTreeNode 12 85 12 [1,7,5,0,6,3,0,10,4,0,2] [11] [] t140550 = true := by
  decide +kernel
def t101735 : CertTree := (.dual 8 [(1,p 0x1320e60e728d18830e1882),(2,p 0x39ce10840a1082)] [])
theorem t101735_ok : checkTreeNode 12 85 11 [1,0,6,0,5,3,0,10,4,7,2] [] [] t101735 = true := by
  decide +kernel
def t101734 : CertTree := (.conflictDup 5 7 8 11)
theorem t101734_ok : checkTreeNode 12 85 11 [1,0,6,0,5,3,10,0,4,7,2] [] [] t101734 = true := by
  decide +kernel
def t101733 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(1666,p 0x44f1ce60a1082)] [])
theorem t101733_ok : checkTreeNode 12 85 11 [1,0,6,10,5,3,0,0,4,7,2] [] [] t101733 = true := by
  decide +kernel
def t101732 : CertTree := (.conflictDup 0 2 8 10)
theorem t101732_ok : checkTreeNode 12 85 11 [1,10,6,0,5,3,0,0,4,7,2] [] [] t101732 = true := by
  decide +kernel
def t101731 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t101731_ok : checkTreeNode 12 85 11 [1,0,6,0,5,3,0,0,4,7,2] [10] [] t101731 = true := by
  decide +kernel
def t101730 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t101730_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,0,10,4,9,2] [] [] t101730 = true := by
  decide +kernel
def t101729 : CertTree := (.conflictDup 5 7 8 10)
theorem t101729_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,10,0,4,9,2] [] [] t101729 = true := by
  decide +kernel
def t101728 : CertTree := (.conflictDup 3 5 8 11)
theorem t101728_ok : checkTreeNode 12 85 11 [1,6,0,10,5,3,0,0,4,9,2] [] [] t101728 = true := by
  decide +kernel
def t101727 : CertTree := (.dual 8 [(1,p 0x99e39cc1ce51a2106),(1,p 0x2678e73073942908),(1,p 0x133c73982908)] [])
theorem t101727_ok : checkTreeNode 12 85 11 [1,6,10,0,5,3,0,0,4,9,2] [] [] t101727 = true := by
  decide +kernel
def t101726 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t101726_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,0,0,4,9,2] [10] [] t101726 = true := by
  decide +kernel
def t101725 : CertTree := (.branch false t140586 [(2,t140587),(3,t140588),(6,t140589)])
theorem t101725_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,0,9,4,10,2] [] [] t101725 = true := by
  dsimp only [t101725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140586_ok,t140587_ok,t140588_ok,t140589_ok]
  decide +kernel
def t101724 : CertTree := (.conflictDup 5 7 7 9)
theorem t101724_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,10,9,4,0,2] [] [] t101724 = true := by
  decide +kernel
def t101723 : CertTree := (.branch false t140582 [(2,t140583),(6,t140584),(9,t140585)])
theorem t101723_ok : checkTreeNode 12 85 11 [1,6,0,10,5,3,0,9,4,0,2] [] [] t101723 = true := by
  dsimp only [t101723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140582_ok,t140583_ok,t140584_ok,t140585_ok]
  decide +kernel
def t101722 : CertTree := (.branch false t140578 [(3,t140579),(6,t140580),(9,t140581)])
theorem t101722_ok : checkTreeNode 12 85 11 [1,6,10,0,5,3,0,9,4,0,2] [] [] t101722 = true := by
  dsimp only [t101722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140578_ok,t140579_ok,t140580_ok,t140581_ok]
  decide +kernel
def t101721 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t101721_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,0,9,4,0,2] [10] [] t101721 = true := by
  decide +kernel
def t101720 : CertTree := (.conflictDup 5 7 9 11)
theorem t101720_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,9,0,4,10,2] [] [] t101720 = true := by
  decide +kernel
def t101719 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t101719_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,9,10,4,0,2] [] [] t101719 = true := by
  decide +kernel
def t101718 : CertTree := (.dual 3334 [(31,p 0xb96a4972d0716830b4144a083c718838c2),(185,p 0x5cb524b9283894184a0a3c618830c2),(463,p 0xb96a48942018c6)] [])
theorem t101718_ok : checkTreeNode 12 85 11 [1,6,0,10,5,3,9,0,4,0,2] [] [] t101718 = true := by
  decide +kernel
def t101717 : CertTree := (.conflictDup 0 3 4 7)
theorem t101717_ok : checkTreeNode 12 85 11 [1,6,10,0,5,3,9,0,4,0,2] [] [] t101717 = true := by
  decide +kernel
def t101716 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t101716_ok : checkTreeNode 12 85 11 [1,6,0,0,5,3,9,0,4,0,2] [10] [] t101716 = true := by
  decide +kernel
def t101715 : CertTree := (.conflictDup 3 5 8 10)
theorem t101715_ok : checkTreeNode 12 85 11 [1,6,0,9,5,3,0,0,4,10,2] [] [] t101715 = true := by
  decide +kernel
def t101714 : CertTree := (.conflictDup 3 5 7 9)
theorem t101714_ok : checkTreeNode 12 85 11 [1,6,0,9,5,3,0,10,4,0,2] [] [] t101714 = true := by
  decide +kernel
def t101713 : CertTree := (.dual 3334 [(31,p 0xb96a4972d0716830b4144a083c718838c2),(185,p 0x5cb524b9283894184a0a3c618830c2),(463,p 0xb96a48942018c6)] [])
theorem t101713_ok : checkTreeNode 12 85 11 [1,6,0,9,5,3,10,0,4,0,2] [] [] t101713 = true := by
  decide +kernel
def t101712 : CertTree := (.conflictDup 0 3 3 6)
theorem t101712_ok : checkTreeNode 12 85 11 [1,6,10,9,5,3,0,0,4,0,2] [] [] t101712 = true := by
  decide +kernel
def t101711 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t101711_ok : checkTreeNode 12 85 11 [1,6,0,9,5,3,0,0,4,0,2] [10] [] t101711 = true := by
  decide +kernel
def t101710 : CertTree := (.conflictDup 0 3 8 11)
theorem t101710_ok : checkTreeNode 12 85 11 [1,6,9,0,5,3,0,0,4,10,2] [] [] t101710 = true := by
  decide +kernel
def t101709 : CertTree := (.branch false t140574 [(3,t140575),(6,t140576),(9,t140577)])
theorem t101709_ok : checkTreeNode 12 85 11 [1,6,9,0,5,3,0,10,4,0,2] [] [] t101709 = true := by
  dsimp only [t101709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140574_ok,t140575_ok,t140576_ok,t140577_ok]
  decide +kernel
def t101708 : CertTree := (.branch false t140570 [(3,t140571),(7,t140572),(9,t140573)])
theorem t101708_ok : checkTreeNode 12 85 11 [1,6,9,0,5,3,10,0,4,0,2] [] [] t101708 = true := by
  dsimp only [t101708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140570_ok,t140571_ok,t140572_ok,t140573_ok]
  decide +kernel
def t101707 : CertTree := (.conflictDup 1 3 3 5)
theorem t101707_ok : checkTreeNode 12 85 11 [1,6,9,10,5,3,0,0,4,0,2] [] [] t101707 = true := by
  decide +kernel
def t101706 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t101706_ok : checkTreeNode 12 85 11 [1,6,9,0,5,3,0,0,4,0,2] [10] [] t101706 = true := by
  decide +kernel
def t101705 : CertTree := (.branch false t140566 [(2,t140567),(6,t140568),(9,t140569)])
theorem t101705_ok : checkTreeNode 12 85 11 [1,7,0,5,9,3,0,6,4,0,2] [] [] t101705 = true := by
  dsimp only [t101705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140566_ok,t140567_ok,t140568_ok,t140569_ok]
  decide +kernel
def t101704 : CertTree := (.branch false t140562 [(2,t140563),(4,t140564),(7,t140565)])
theorem t101704_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,6,0,4,10,2] [] [] t101704 = true := by
  dsimp only [t101704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140562_ok,t140563_ok,t140564_ok,t140565_ok]
  decide +kernel
def t101703 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t101703_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,6,10,4,0,2] [] [] t101703 = true := by
  decide +kernel
def t101702 : CertTree := (.dual 10006 [(167,p 0xb96a4972d0716830b4144a083c718838c2),(500,p 0xb96a4972d0714830941442083c718838c2),(3500,p 0x5294)] [])
theorem t101702_ok : checkTreeNode 12 85 11 [1,7,0,5,10,3,6,0,4,0,2] [] [] t101702 = true := by
  decide +kernel
def t101701 : CertTree := (.branch false t140558 [(4,t140559),(7,t140560),(9,t140561)])
theorem t101701_ok : checkTreeNode 12 85 11 [1,7,10,5,0,3,6,0,4,0,2] [] [] t101701 = true := by
  dsimp only [t101701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140558_ok,t140559_ok,t140560_ok,t140561_ok]
  decide +kernel
def t101700 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t101700_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,6,0,4,0,2] [10] [] t101700 = true := by
  decide +kernel
def t101699 : CertTree := (.branch false t140554 [(2,t140555),(4,t140556),(6,t140557)])
theorem t101699_ok : checkTreeNode 12 85 11 [1,6,0,5,0,3,0,9,4,8,2] [] [] t101699 = true := by
  dsimp only [t101699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140554_ok,t140555_ok,t140556_ok,t140557_ok]
  decide +kernel
def t101698 : CertTree := (.conflictDup 5 7 8 10)
theorem t101698_ok : checkTreeNode 12 85 11 [1,6,0,5,0,3,10,8,4,9,2] [] [] t101698 = true := by
  decide +kernel
def t101697 : CertTree := (.conflictDup 3 5 8 11)
theorem t101697_ok : checkTreeNode 12 85 11 [1,6,0,5,10,3,0,8,4,9,2] [] [] t101697 = true := by
  decide +kernel
def t101696 : CertTree := (.conflictDup 2 4 8 11)
theorem t101696_ok : checkTreeNode 12 85 11 [1,6,10,5,0,3,0,8,4,9,2] [] [] t101696 = true := by
  decide +kernel
def t101695 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101695_ok : checkTreeNode 12 85 11 [1,6,0,5,0,3,0,8,4,9,2] [10] [] t101695 = true := by
  decide +kernel
def t101694 : CertTree := (.conflictDup 1 3 9 11)
theorem t101694_ok : checkTreeNode 12 85 11 [1,7,5,0,0,3,6,0,4,10,2] [] [] t101694 = true := by
  decide +kernel
def t101693 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472278c41852082902),(1,p 0x2e5a922d481e68a41842082102),(2,p 0x2e5a922d481e68841842082102),(3,p 0x172d491a2908),(1,p 0x2d4a162108)] [])
theorem t101693_ok : checkTreeNode 12 85 11 [1,7,5,0,0,3,6,10,4,0,2] [] [] t101693 = true := by
  decide +kernel
def t101692 : CertTree := (.conflictDup 0 3 4 6)
theorem t101692_ok : checkTreeNode 12 85 11 [1,7,5,0,10,3,6,0,4,0,2] [] [] t101692 = true := by
  decide +kernel
def t101691 : CertTree := (.dual 4 [(1,p 0x172d4926420e21061e2948)] [])
theorem t101691_ok : checkTreeNode 12 85 11 [1,7,5,10,0,3,6,0,4,0,2] [] [] t101691 = true := by
  decide +kernel
def t101690 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t101690_ok : checkTreeNode 12 85 11 [1,7,5,0,0,3,6,0,4,0,2] [10] [] t101690 = true := by
  decide +kernel
def t101689 : CertTree := (.conflictDup 1 3 9 11)
theorem t101689_ok : checkTreeNode 12 85 11 [1,7,5,0,6,3,0,0,4,10,2] [] [] t101689 = true := by
  decide +kernel
def t101688 : CertTree := (.branch false t140550 [(3,t140551),(6,t140552),(9,t140553)])
theorem t101688_ok : checkTreeNode 12 85 11 [1,7,5,0,6,3,0,10,4,0,2] [] [] t101688 = true := by
  dsimp only [t101688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140550_ok,t140551_ok,t140552_ok,t140553_ok]
  decide +kernel
def t101687 : CertTree := (.conflictDup 0 3 5 7)
theorem t101687_ok : checkTreeNode 12 85 11 [1,7,5,0,6,3,10,0,4,0,2] [] [] t101687 = true := by
  decide +kernel
def t101686 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t101686_ok : checkTreeNode 12 85 11 [1,7,5,10,6,3,0,0,4,0,2] [] [] t101686 = true := by
  decide +kernel
def t101685 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t101685_ok : checkTreeNode 12 85 11 [1,7,5,0,6,3,0,0,4,0,2] [10] [] t101685 = true := by
  decide +kernel
def t63785 : CertTree := (.branch false t101731 [(1,t101732),(3,t101733),(6,t101734),(7,t101735)])
theorem t63785_ok : checkTreeNode 12 85 10 [1,0,6,0,5,3,0,0,4,7,2] [] [] t63785 = true := by
  dsimp only [t63785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101731_ok,t101732_ok,t101733_ok,t101734_ok,t101735_ok]
  decide +kernel
def t63784 : CertTree := (.branch false t101726 [(2,t101727),(3,t101728),(6,t101729),(7,t101730)])
theorem t63784_ok : checkTreeNode 12 85 10 [1,6,0,0,5,3,0,0,4,9,2] [] [] t63784 = true := by
  dsimp only [t63784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101726_ok,t101727_ok,t101728_ok,t101729_ok,t101730_ok]
  decide +kernel
def t63783 : CertTree := (.branch false t101721 [(2,t101722),(3,t101723),(6,t101724),(9,t101725)])
theorem t63783_ok : checkTreeNode 12 85 10 [1,6,0,0,5,3,0,9,4,0,2] [] [] t63783 = true := by
  dsimp only [t63783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101721_ok,t101722_ok,t101723_ok,t101724_ok,t101725_ok]
  decide +kernel
def t63782 : CertTree := (.branch false t101716 [(2,t101717),(3,t101718),(7,t101719),(9,t101720)])
theorem t63782_ok : checkTreeNode 12 85 10 [1,6,0,0,5,3,9,0,4,0,2] [] [] t63782 = true := by
  dsimp only [t63782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101716_ok,t101717_ok,t101718_ok,t101719_ok,t101720_ok]
  decide +kernel
def t63781 : CertTree := (.branch false t101711 [(2,t101712),(6,t101713),(7,t101714),(9,t101715)])
theorem t63781_ok : checkTreeNode 12 85 10 [1,6,0,9,5,3,0,0,4,0,2] [] [] t63781 = true := by
  dsimp only [t63781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101711_ok,t101712_ok,t101713_ok,t101714_ok,t101715_ok]
  decide +kernel
def t63780 : CertTree := (.branch false t101706 [(3,t101707),(6,t101708),(7,t101709),(9,t101710)])
theorem t63780_ok : checkTreeNode 12 85 10 [1,6,9,0,5,3,0,0,4,0,2] [] [] t63780 = true := by
  dsimp only [t63780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101706_ok,t101707_ok,t101708_ok,t101709_ok,t101710_ok]
  decide +kernel
def t63779 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t63779_ok : checkTreeNode 12 85 10 [1,6,0,0,5,3,0,0,4,0,2] [9] [] t63779 = true := by
  decide +kernel
def t63778 : CertTree := (.dual 20 [(3,p 0x1320e61a314824418820c2),(1,p 0x2641cc34629020c6),(4,p 0x294a)] [])
theorem t63778_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,0,6,4,9,2] [] [] t63778 = true := by
  decide +kernel
def t63777 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t63777_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,9,6,4,0,2] [] [] t63777 = true := by
  decide +kernel
def t63776 : CertTree := (.advance 7 9 t101705)
theorem t63776_ok : checkTreeNode 12 85 10 [1,7,0,5,9,3,0,6,4,0,2] [] [] t63776 = true := by
  dsimp only [t63776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101705_ok]
  decide +kernel
def t63775 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t63775_ok : checkTreeNode 12 85 10 [1,7,9,5,0,3,0,6,4,0,2] [] [] t63775 = true := by
  decide +kernel
def t63774 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63774_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,0,6,4,0,2] [9] [] t63774 = true := by
  decide +kernel
def t63773 : CertTree := (.branch false t101700 [(2,t101701),(4,t101702),(7,t101703),(9,t101704)])
theorem t63773_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,6,0,4,0,2] [] [] t63773 = true := by
  dsimp only [t63773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101700_ok,t101701_ok,t101702_ok,t101703_ok,t101704_ok]
  decide +kernel
def t63772 : CertTree := (.advance 9 11 t101699)
theorem t63772_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,0,9,4,8,2] [] [] t63772 = true := by
  dsimp only [t63772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101699_ok]
  decide +kernel
def t63771 : CertTree := (.conflictDup 5 7 8 10)
theorem t63771_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,9,0,4,8,2] [] [] t63771 = true := by
  decide +kernel
def t63770 : CertTree := (.conflictDup 3 5 8 11)
theorem t63770_ok : checkTreeNode 12 85 10 [1,6,0,5,9,3,0,0,4,8,2] [] [] t63770 = true := by
  decide +kernel
def t63769 : CertTree := (.conflictDup 2 4 8 11)
theorem t63769_ok : checkTreeNode 12 85 10 [1,6,9,5,0,3,0,0,4,8,2] [] [] t63769 = true := by
  decide +kernel
def t63768 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t63768_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,0,0,4,8,2] [9] [] t63768 = true := by
  decide +kernel
def t63767 : CertTree := (.branch false t101695 [(2,t101696),(4,t101697),(6,t101698)])
theorem t63767_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,0,8,4,9,2] [] [] t63767 = true := by
  dsimp only [t63767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101695_ok,t101696_ok,t101697_ok,t101698_ok]
  decide +kernel
def t63766 : CertTree := (.conflictDup 5 7 7 9)
theorem t63766_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,9,8,4,0,2] [] [] t63766 = true := by
  decide +kernel
def t63765 : CertTree := (.conflictDup 4 6 7 9)
theorem t63765_ok : checkTreeNode 12 85 10 [1,6,0,5,9,3,0,8,4,0,2] [] [] t63765 = true := by
  decide +kernel
def t63764 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t63764_ok : checkTreeNode 12 85 10 [1,6,9,5,0,3,0,8,4,0,2] [] [] t63764 = true := by
  decide +kernel
def t63763 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t63763_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,0,8,4,0,2] [9] [] t63763 = true := by
  decide +kernel
def t63762 : CertTree := (.conflictDup 5 7 9 11)
theorem t63762_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,8,0,4,9,2] [] [] t63762 = true := by
  decide +kernel
def t63761 : CertTree := (.dual 16 [(1,p 0xb96a48b5205a8e2d4626414834418820c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t63761_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,8,9,4,0,2] [] [] t63761 = true := by
  decide +kernel
def t63760 : CertTree := (.dual 2501 [(134,p 0xb96a4972d071683094144a083c718838c2),(67,p 0x5cb5244a1024318818c2),(223,p 0xb96a48842018c6)] [])
theorem t63760_ok : checkTreeNode 12 85 10 [1,6,0,5,9,3,8,0,4,0,2] [] [] t63760 = true := by
  decide +kernel
def t63759 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t63759_ok : checkTreeNode 12 85 10 [1,6,9,5,0,3,8,0,4,0,2] [] [] t63759 = true := by
  decide +kernel
def t63758 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t63758_ok : checkTreeNode 12 85 10 [1,6,0,5,0,3,8,0,4,0,2] [9] [] t63758 = true := by
  decide +kernel
def t63757 : CertTree := (.conflictDup 4 6 9 11)
theorem t63757_ok : checkTreeNode 12 85 10 [1,6,0,5,8,3,0,0,4,9,2] [] [] t63757 = true := by
  decide +kernel
def t63756 : CertTree := (.conflictDup 3 5 7 9)
theorem t63756_ok : checkTreeNode 12 85 10 [1,6,0,5,8,3,0,9,4,0,2] [] [] t63756 = true := by
  decide +kernel
def t63755 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t63755_ok : checkTreeNode 12 85 10 [1,6,0,5,8,3,9,0,4,0,2] [] [] t63755 = true := by
  decide +kernel
def t63754 : CertTree := (.conflictDup 0 3 3 6)
theorem t63754_ok : checkTreeNode 12 85 10 [1,6,9,5,8,3,0,0,4,0,2] [] [] t63754 = true := by
  decide +kernel
def t63753 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t63753_ok : checkTreeNode 12 85 10 [1,6,0,5,8,3,0,0,4,0,2] [9] [] t63753 = true := by
  decide +kernel
def t63752 : CertTree := (.branch false t101690 [(3,t101691),(4,t101692),(7,t101693),(9,t101694)])
theorem t63752_ok : checkTreeNode 12 85 10 [1,7,5,0,0,3,6,0,4,0,2] [] [] t63752 = true := by
  dsimp only [t63752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101690_ok,t101691_ok,t101692_ok,t101693_ok,t101694_ok]
  decide +kernel
def t63751 : CertTree := (.branch false t101685 [(3,t101686),(6,t101687),(7,t101688),(9,t101689)])
theorem t63751_ok : checkTreeNode 12 85 10 [1,7,5,0,6,3,0,0,4,0,2] [] [] t63751 = true := by
  dsimp only [t63751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101685_ok,t101686_ok,t101687_ok,t101688_ok,t101689_ok]
  decide +kernel
def t34044 : CertTree := (.advance 9 11 t63785)
theorem t34044_ok : checkTreeNode 12 85 9 [1,0,6,0,5,3,0,0,4,7,2] [] [] t34044 = true := by
  dsimp only [t34044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63785_ok]
  decide +kernel
def t34043 : CertTree := (.branch false t63779 [(2,t63780),(3,t63781),(6,t63782),(7,t63783),(9,t63784)])
theorem t34043_ok : checkTreeNode 12 85 9 [1,6,0,0,5,3,0,0,4,0,2] [] [] t34043 = true := by
  dsimp only [t34043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63779_ok,t63780_ok,t63781_ok,t63782_ok,t63783_ok,t63784_ok]
  decide +kernel
def t34042 : CertTree := (.branch false t63774 [(2,t63775),(4,t63776),(6,t63777),(9,t63778)])
theorem t34042_ok : checkTreeNode 12 85 9 [1,7,0,5,0,3,0,6,4,0,2] [] [] t34042 = true := by
  dsimp only [t34042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63774_ok,t63775_ok,t63776_ok,t63777_ok,t63778_ok]
  decide +kernel
def t34041 : CertTree := (.advance 5 7 t63773)
theorem t34041_ok : checkTreeNode 12 85 9 [1,7,0,5,0,3,6,0,4,0,2] [] [] t34041 = true := by
  dsimp only [t34041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63773_ok]
  decide +kernel
def t34040 : CertTree := (.branch false t63768 [(2,t63769),(4,t63770),(6,t63771),(7,t63772)])
theorem t34040_ok : checkTreeNode 12 85 9 [1,6,0,5,0,3,0,0,4,8,2] [] [] t34040 = true := by
  dsimp only [t34040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63768_ok,t63769_ok,t63770_ok,t63771_ok,t63772_ok]
  decide +kernel
def t34039 : CertTree := (.branch false t63763 [(2,t63764),(4,t63765),(6,t63766),(9,t63767)])
theorem t34039_ok : checkTreeNode 12 85 9 [1,6,0,5,0,3,0,8,4,0,2] [] [] t34039 = true := by
  dsimp only [t34039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63763_ok,t63764_ok,t63765_ok,t63766_ok,t63767_ok]
  decide +kernel
def t34038 : CertTree := (.branch false t63758 [(2,t63759),(4,t63760),(7,t63761),(9,t63762)])
theorem t34038_ok : checkTreeNode 12 85 9 [1,6,0,5,0,3,8,0,4,0,2] [] [] t34038 = true := by
  dsimp only [t34038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63758_ok,t63759_ok,t63760_ok,t63761_ok,t63762_ok]
  decide +kernel
def t34037 : CertTree := (.branch false t63753 [(2,t63754),(6,t63755),(7,t63756),(9,t63757)])
theorem t34037_ok : checkTreeNode 12 85 9 [1,6,0,5,8,3,0,0,4,0,2] [] [] t34037 = true := by
  dsimp only [t34037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63753_ok,t63754_ok,t63755_ok,t63756_ok,t63757_ok]
  decide +kernel
def t34036 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t34036_ok : checkTreeNode 12 85 9 [1,6,8,5,0,3,0,0,4,0,2] [] [] t34036 = true := by
  decide +kernel
def t34035 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t34035_ok : checkTreeNode 12 85 9 [1,6,0,5,0,3,0,0,4,0,2] [8] [] t34035 = true := by
  decide +kernel
def t34034 : CertTree := (.advance 5 7 t63752)
theorem t34034_ok : checkTreeNode 12 85 9 [1,7,5,0,0,3,6,0,4,0,2] [] [] t34034 = true := by
  dsimp only [t34034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63752_ok]
  decide +kernel
def t34033 : CertTree := (.advance 4 6 t63751)
theorem t34033_ok : checkTreeNode 12 85 9 [1,7,5,0,6,3,0,0,4,0,2] [] [] t34033 = true := by
  dsimp only [t34033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63751_ok]
  decide +kernel
def t34032 : CertTree := (.conflictDup 0 3 8 10)
theorem t34032_ok : checkTreeNode 12 85 9 [1,6,5,0,0,3,0,0,4,8,2] [] [] t34032 = true := by
  decide +kernel
def t34031 : CertTree := (.conflictDup 0 3 7 9)
theorem t34031_ok : checkTreeNode 12 85 9 [1,6,5,0,0,3,0,8,4,0,2] [] [] t34031 = true := by
  decide +kernel
def t34030 : CertTree := (.conflictDup 1 3 5 7)
theorem t34030_ok : checkTreeNode 12 85 9 [1,6,5,0,0,3,8,0,4,0,2] [] [] t34030 = true := by
  decide +kernel
def t34029 : CertTree := (.conflictDup 1 3 4 6)
theorem t34029_ok : checkTreeNode 12 85 9 [1,6,5,0,8,3,0,0,4,0,2] [] [] t34029 = true := by
  decide +kernel
def t34028 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t34028_ok : checkTreeNode 12 85 9 [1,6,5,8,0,3,0,0,4,0,2] [] [] t34028 = true := by
  decide +kernel
def t34027 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t34027_ok : checkTreeNode 12 85 9 [1,6,5,0,0,3,0,0,4,0,2] [8] [] t34027 = true := by
  decide +kernel
def t17183 : CertTree := (.dual 10007 [(132,p 0x2e59cc2ce52279a3082),(789,p 0x2239cc1ce51a48e1882),(1053,p 0x1e39cc1ce51a48e1882),(658,p 0xf1ce61238a1082)] [])
theorem t17183_ok : checkTreeNode 12 85 8 [1,0,0,0,5,3,0,6,4,7,2] [] [] t17183 = true := by
  decide +kernel
def t17182 : CertTree := (.conflictDup 5 7 7 9)
theorem t17182_ok : checkTreeNode 12 85 8 [1,0,0,0,5,3,7,6,4,0,2] [] [] t17182 = true := by
  decide +kernel
def t17181 : CertTree := (.dual 10004 [(108,p 0x172d4916a4172ce614728939069a3082),(1021,p 0xb96a48b52099273083946922082),(538,p 0xb96a48a52038a1082)] [])
theorem t17181_ok : checkTreeNode 12 85 8 [1,0,0,7,5,3,0,6,4,0,2] [] [] t17181 = true := by
  decide +kernel
def t17180 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d1883122082),(1,p 0x2d4a0a1082)] [])
theorem t17180_ok : checkTreeNode 12 85 8 [1,0,7,0,5,3,0,6,4,0,2] [] [] t17180 = true := by
  decide +kernel
def t17179 : CertTree := (.conflictDup 0 2 4 6)
theorem t17179_ok : checkTreeNode 12 85 8 [1,7,0,0,5,3,0,6,4,0,2] [] [] t17179 = true := by
  decide +kernel
def t17178 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc20e51e6962882),(1,p 0x2e5a922d482641cc1ce51a5922082),(2,p 0x2e5a922d482241cc1ce51a4922082),(3,p 0xb96a4911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t17178_ok : checkTreeNode 12 85 8 [1,0,0,0,5,3,0,6,4,0,2] [7] [] t17178 = true := by
  decide +kernel
def t17177 : CertTree := (.advance 4 6 t34044)
theorem t17177_ok : checkTreeNode 12 85 8 [1,0,6,0,5,3,0,0,4,7,2] [] [] t17177 = true := by
  dsimp only [t17177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34044_ok]
  decide +kernel
def t17176 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d1883122082),(1,p 0x2d4a0a1082)] [])
theorem t17176_ok : checkTreeNode 12 85 8 [1,0,6,0,5,3,0,7,4,0,2] [] [] t17176 = true := by
  decide +kernel
def t17175 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t17175_ok : checkTreeNode 12 85 8 [1,0,6,0,5,3,7,0,4,0,2] [] [] t17175 = true := by
  decide +kernel
def t17174 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t17174_ok : checkTreeNode 12 85 8 [1,0,6,7,5,3,0,0,4,0,2] [] [] t17174 = true := by
  decide +kernel
def t17173 : CertTree := (.conflictDup 0 2 4 6)
theorem t17173_ok : checkTreeNode 12 85 8 [1,7,6,0,5,3,0,0,4,0,2] [] [] t17173 = true := by
  decide +kernel
def t17172 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t17172_ok : checkTreeNode 12 85 8 [1,0,6,0,5,3,0,0,4,0,2] [7] [] t17172 = true := by
  decide +kernel
def t17171 : CertTree := (.advance 4 6 t34043)
theorem t17171_ok : checkTreeNode 12 85 8 [1,6,0,0,5,3,0,0,4,0,2] [] [] t17171 = true := by
  dsimp only [t17171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34043_ok]
  decide +kernel
def t17170 : CertTree := (.dual 25 [(1,p 0x2e41cc3c62905922082),(1,p 0x2641cc3c62905922082),(1,p 0x2641cc3462905922082),(2,p 0x2239cc34629048a1082)] [])
theorem t17170_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,7,4,6,2] [] [] t17170 = true := by
  decide +kernel
def t17169 : CertTree := (.conflictDup 5 7 8 10)
theorem t17169_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,7,0,4,6,2] [] [] t17169 = true := by
  decide +kernel
def t17168 : CertTree := (.conflictDup 3 5 8 11)
theorem t17168_ok : checkTreeNode 12 85 8 [1,0,0,5,7,3,0,0,4,6,2] [] [] t17168 = true := by
  decide +kernel
def t17167 : CertTree := (.conflictDup 2 4 8 11)
theorem t17167_ok : checkTreeNode 12 85 8 [1,0,7,5,0,3,0,0,4,6,2] [] [] t17167 = true := by
  decide +kernel
def t17166 : CertTree := (.conflictDup 0 2 9 11)
theorem t17166_ok : checkTreeNode 12 85 8 [1,7,0,5,0,3,0,0,4,6,2] [] [] t17166 = true := by
  decide +kernel
def t17165 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t17165_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,0,4,6,2] [7] [] t17165 = true := by
  decide +kernel
def t17164 : CertTree := (.dual 25 [(1,p 0x2e41cc3c62905922082),(1,p 0x2641cc3c62905922082),(1,p 0x2641cc3462905922082),(2,p 0x2239cc34629048a1082)] [])
theorem t17164_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,6,4,7,2] [] [] t17164 = true := by
  decide +kernel
def t17163 : CertTree := (.conflictDup 5 7 7 9)
theorem t17163_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,7,6,4,0,2] [] [] t17163 = true := by
  decide +kernel
def t17162 : CertTree := (.conflictDup 4 6 7 9)
theorem t17162_ok : checkTreeNode 12 85 8 [1,0,0,5,7,3,0,6,4,0,2] [] [] t17162 = true := by
  decide +kernel
def t17161 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314814a3122082)] [])
theorem t17161_ok : checkTreeNode 12 85 8 [1,0,7,5,0,3,0,6,4,0,2] [] [] t17161 = true := by
  decide +kernel
def t17160 : CertTree := (.advance 0 2 t34042)
theorem t17160_ok : checkTreeNode 12 85 8 [1,7,0,5,0,3,0,6,4,0,2] [] [] t17160 = true := by
  dsimp only [t17160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34042_ok]
  decide +kernel
def t17159 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc4472906962882),(1,p 0x2e5a922d482641cc3c62905922082),(2,p 0x2e5a922d482241cc3c62904922082),(3,p 0x172d492239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t17159_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,6,4,0,2] [7] [] t17159 = true := by
  decide +kernel
def t17158 : CertTree := (.conflictDup 5 7 9 11)
theorem t17158_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,6,0,4,7,2] [] [] t17158 = true := by
  decide +kernel
def t17157 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t17157_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,6,7,4,0,2] [] [] t17157 = true := by
  decide +kernel
def t17156 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t17156_ok : checkTreeNode 12 85 8 [1,0,0,5,7,3,6,0,4,0,2] [] [] t17156 = true := by
  decide +kernel
def t17155 : CertTree := (.dual 8 [(1,p 0x172d492e4a0e25061e394818a3122082),(1,p 0x2d4a0a1082)] [])
theorem t17155_ok : checkTreeNode 12 85 8 [1,0,7,5,0,3,6,0,4,0,2] [] [] t17155 = true := by
  decide +kernel
def t17154 : CertTree := (.advance 0 2 t34041)
theorem t17154_ok : checkTreeNode 12 85 8 [1,7,0,5,0,3,6,0,4,0,2] [] [] t17154 = true := by
  dsimp only [t17154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34041_ok]
  decide +kernel
def t17153 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t17153_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,6,0,4,0,2] [7] [] t17153 = true := by
  decide +kernel
def t17152 : CertTree := (.conflictDup 2 4 8 10)
theorem t17152_ok : checkTreeNode 12 85 8 [1,0,6,5,0,3,0,0,4,7,2] [] [] t17152 = true := by
  decide +kernel
def t17151 : CertTree := (.conflictDup 2 4 7 9)
theorem t17151_ok : checkTreeNode 12 85 8 [1,0,6,5,0,3,0,7,4,0,2] [] [] t17151 = true := by
  decide +kernel
def t17150 : CertTree := (.dual 10002 [(1087,p 0x172d492e4a0e25061e394818a3122082),(435,p 0x5cb524990838d14a4122082),(435,p 0x172d490a1082)] [])
theorem t17150_ok : checkTreeNode 12 85 8 [1,0,6,5,0,3,7,0,4,0,2] [] [] t17150 = true := by
  decide +kernel
def t17149 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t17149_ok : checkTreeNode 12 85 8 [1,0,6,5,7,3,0,0,4,0,2] [] [] t17149 = true := by
  decide +kernel
def t17148 : CertTree := (.dual 10001 [(1667,p 0x5cb5249a241cc3462902946),(833,p 0xb96a493448398314a)] [])
theorem t17148_ok : checkTreeNode 12 85 8 [1,7,6,5,0,3,0,0,4,0,2] [] [] t17148 = true := by
  decide +kernel
def t17147 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394818a3162882),(1,p 0x2e5a925d320e61e314814a3122082),(2,p 0x172d492e890730f18a4122082),(3,p 0x172d492288e730d14a40e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t17147_ok : checkTreeNode 12 85 8 [1,0,6,5,0,3,0,0,4,0,2] [7] [] t17147 = true := by
  decide +kernel
def t17146 : CertTree := (.branch false t34035 [(2,t34036),(4,t34037),(6,t34038),(7,t34039),(9,t34040)])
theorem t17146_ok : checkTreeNode 12 85 8 [1,6,0,5,0,3,0,0,4,0,2] [] [] t17146 = true := by
  dsimp only [t17146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34035_ok,t34036_ok,t34037_ok,t34038_ok,t34039_ok,t34040_ok]
  decide +kernel
def t17145 : CertTree := (.dual 10000 [(111,p 0x2e59cc44d1883122082),(1111,p 0x2641cc3cd1483122082),(667,p 0x88e730d14840e1882),(111,p 0x294a)] [])
theorem t17145_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,0,7,4,6,2] [] [] t17145 = true := by
  decide +kernel
def t17144 : CertTree := (.conflictDup 5 7 8 10)
theorem t17144_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,7,0,4,6,2] [] [] t17144 = true := by
  decide +kernel
def t17143 : CertTree := (.conflictDup 4 6 8 10)
theorem t17143_ok : checkTreeNode 12 85 8 [1,0,5,0,7,3,0,0,4,6,2] [] [] t17143 = true := by
  decide +kernel
def t17142 : CertTree := (.conflictDup 2 4 8 11)
theorem t17142_ok : checkTreeNode 12 85 8 [1,0,5,7,0,3,0,0,4,6,2] [] [] t17142 = true := by
  decide +kernel
def t17141 : CertTree := (.conflictDup 0 2 9 11)
theorem t17141_ok : checkTreeNode 12 85 8 [1,7,5,0,0,3,0,0,4,6,2] [] [] t17141 = true := by
  decide +kernel
def t17140 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t17140_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,0,0,4,6,2] [7] [] t17140 = true := by
  decide +kernel
def t17139 : CertTree := (.conflictDup 5 7 9 11)
theorem t17139_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,6,0,4,7,2] [] [] t17139 = true := by
  decide +kernel
def t17138 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t17138_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,6,7,4,0,2] [] [] t17138 = true := by
  decide +kernel
def t17137 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t17137_ok : checkTreeNode 12 85 8 [1,0,5,0,7,3,6,0,4,0,2] [] [] t17137 = true := by
  decide +kernel
def t17136 : CertTree := (.dual 10001 [(1154,p 0x172d492e4a0e25061e394818a3122082),(769,p 0x5cb524421014a50e1882)] [])
theorem t17136_ok : checkTreeNode 12 85 8 [1,0,5,7,0,3,6,0,4,0,2] [] [] t17136 = true := by
  decide +kernel
def t17135 : CertTree := (.advance 0 2 t34034)
theorem t17135_ok : checkTreeNode 12 85 8 [1,7,5,0,0,3,6,0,4,0,2] [] [] t17135 = true := by
  dsimp only [t17135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34034_ok]
  decide +kernel
def t17134 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t17134_ok : checkTreeNode 12 85 8 [1,0,5,0,0,3,6,0,4,0,2] [7] [] t17134 = true := by
  decide +kernel
def t17133 : CertTree := (.conflictDup 4 6 9 11)
theorem t17133_ok : checkTreeNode 12 85 8 [1,0,5,0,6,3,0,0,4,7,2] [] [] t17133 = true := by
  decide +kernel
def t17132 : CertTree := (.dual 10001 [(1154,p 0x172d4916a41324e610728d1883122082),(769,p 0x5cb52439ce10840e1882)] [])
theorem t17132_ok : checkTreeNode 12 85 8 [1,0,5,0,6,3,0,7,4,0,2] [] [] t17132 = true := by
  decide +kernel
def t17131 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t17131_ok : checkTreeNode 12 85 8 [1,0,5,0,6,3,7,0,4,0,2] [] [] t17131 = true := by
  decide +kernel
def t17130 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t17130_ok : checkTreeNode 12 85 8 [1,0,5,7,6,3,0,0,4,0,2] [] [] t17130 = true := by
  decide +kernel
def t17129 : CertTree := (.advance 0 2 t34033)
theorem t17129_ok : checkTreeNode 12 85 8 [1,7,5,0,6,3,0,0,4,0,2] [] [] t17129 = true := by
  dsimp only [t17129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34033_ok]
  decide +kernel
def t17128 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t17128_ok : checkTreeNode 12 85 8 [1,0,5,0,6,3,0,0,4,0,2] [7] [] t17128 = true := by
  decide +kernel
def t17127 : CertTree := (.branch false t34027 [(3,t34028),(4,t34029),(6,t34030),(7,t34031),(9,t34032)])
theorem t17127_ok : checkTreeNode 12 85 8 [1,6,5,0,0,3,0,0,4,0,2] [] [] t17127 = true := by
  dsimp only [t17127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34027_ok,t34028_ok,t34029_ok,t34030_ok,t34031_ok,t34032_ok]
  decide +kernel
def t8007 : CertTree := (.conflictDup 4 6 9 11)
theorem t8007_ok : checkTreeNode 12 85 7 [1,0,0,0,5,3,0,0,4,6,2] [] [] t8007 = true := by
  decide +kernel
def t8006 : CertTree := (.branch false t17178 [(1,t17179),(2,t17180),(3,t17181),(6,t17182),(9,t17183)])
theorem t8006_ok : checkTreeNode 12 85 7 [1,0,0,0,5,3,0,6,4,0,2] [] [] t8006 = true := by
  dsimp only [t8006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17178_ok,t17179_ok,t17180_ok,t17181_ok,t17182_ok,t17183_ok]
  decide +kernel
def t8005 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t8005_ok : checkTreeNode 12 85 7 [1,0,0,0,5,3,6,0,4,0,2] [] [] t8005 = true := by
  decide +kernel
def t8004 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t8004_ok : checkTreeNode 12 85 7 [1,0,0,6,5,3,0,0,4,0,2] [] [] t8004 = true := by
  decide +kernel
def t8003 : CertTree := (.branch false t17172 [(1,t17173),(3,t17174),(6,t17175),(7,t17176),(9,t17177)])
theorem t8003_ok : checkTreeNode 12 85 7 [1,0,6,0,5,3,0,0,4,0,2] [] [] t8003 = true := by
  dsimp only [t8003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17172_ok,t17173_ok,t17174_ok,t17175_ok,t17176_ok,t17177_ok]
  decide +kernel
def t8002 : CertTree := (.advance 0 2 t17171)
theorem t8002_ok : checkTreeNode 12 85 7 [1,6,0,0,5,3,0,0,4,0,2] [] [] t8002 = true := by
  dsimp only [t8002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17171_ok]
  decide +kernel
def t8001 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc20e51e6962882),(1,p 0x5cb524ba641cc1ce51a5922082),(2,p 0x5cb524ba241cc1ce51a4922082),(3,p 0x2e5a924511ce61638e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t8001_ok : checkTreeNode 12 85 7 [1,0,0,0,5,3,0,0,4,0,2] [6] [] t8001 = true := by
  decide +kernel
def t8000 : CertTree := (.branch false t17165 [(1,t17166),(2,t17167),(4,t17168),(6,t17169),(7,t17170)])
theorem t8000_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,0,0,4,6,2] [] [] t8000 = true := by
  dsimp only [t8000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17165_ok,t17166_ok,t17167_ok,t17168_ok,t17169_ok,t17170_ok]
  decide +kernel
def t7999 : CertTree := (.branch false t17159 [(1,t17160),(2,t17161),(4,t17162),(6,t17163),(9,t17164)])
theorem t7999_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,0,6,4,0,2] [] [] t7999 = true := by
  dsimp only [t7999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17159_ok,t17160_ok,t17161_ok,t17162_ok,t17163_ok,t17164_ok]
  decide +kernel
def t7998 : CertTree := (.branch false t17153 [(1,t17154),(2,t17155),(4,t17156),(7,t17157),(9,t17158)])
theorem t7998_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,6,0,4,0,2] [] [] t7998 = true := by
  dsimp only [t7998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17153_ok,t17154_ok,t17155_ok,t17156_ok,t17157_ok,t17158_ok]
  decide +kernel
def t7997 : CertTree := (.dual 9998 [(485,p 0x2e5a925d724e612728839069a3082),(243,p 0x2e5a925d324e60e72873906962882),(583,p 0xb96a4933c739848a1082),(582,p 0x2e5a9244739c38a1082)] [])
theorem t7997_ok : checkTreeNode 12 85 7 [1,0,0,5,6,3,0,0,4,0,2] [] [] t7997 = true := by
  decide +kernel
def t7996 : CertTree := (.branch false t17147 [(1,t17148),(4,t17149),(6,t17150),(7,t17151),(9,t17152)])
theorem t7996_ok : checkTreeNode 12 85 7 [1,0,6,5,0,3,0,0,4,0,2] [] [] t7996 = true := by
  dsimp only [t7996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17147_ok,t17148_ok,t17149_ok,t17150_ok,t17151_ok,t17152_ok]
  decide +kernel
def t7995 : CertTree := (.advance 0 2 t17146)
theorem t7995_ok : checkTreeNode 12 85 7 [1,6,0,5,0,3,0,0,4,0,2] [] [] t7995 = true := by
  dsimp only [t7995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17146_ok]
  decide +kernel
def t7994 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t7994_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,0,0,4,0,2] [6] [] t7994 = true := by
  decide +kernel
def t7993 : CertTree := (.branch false t17140 [(1,t17141),(3,t17142),(4,t17143),(6,t17144),(7,t17145)])
theorem t7993_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,0,0,4,6,2] [] [] t7993 = true := by
  dsimp only [t7993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17140_ok,t17141_ok,t17142_ok,t17143_ok,t17144_ok,t17145_ok]
  decide +kernel
def t7992 : CertTree := (.dual 10001 [(385,p 0x2e5a922d482649cc44d1883122082),(769,p 0x2e5a922d482649cc3cd1883122082),(769,p 0x5cb52478e730d10840e1882)] [])
theorem t7992_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,0,6,4,0,2] [] [] t7992 = true := by
  decide +kernel
def t7991 : CertTree := (.branch false t17134 [(1,t17135),(3,t17136),(4,t17137),(7,t17138),(9,t17139)])
theorem t7991_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,6,0,4,0,2] [] [] t7991 = true := by
  dsimp only [t7991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17134_ok,t17135_ok,t17136_ok,t17137_ok,t17138_ok,t17139_ok]
  decide +kernel
def t7990 : CertTree := (.branch false t17128 [(1,t17129),(3,t17130),(6,t17131),(7,t17132),(9,t17133)])
theorem t7990_ok : checkTreeNode 12 85 7 [1,0,5,0,6,3,0,0,4,0,2] [] [] t7990 = true := by
  dsimp only [t7990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17128_ok,t17129_ok,t17130_ok,t17131_ok,t17132_ok,t17133_ok]
  decide +kernel
def t7989 : CertTree := (.dual 10001 [(385,p 0x2e5a925d324e61e394818a3122082),(769,p 0x2e5a925d324e61e314818a3122082),(769,p 0x5cb52489e39cc18a50e1882)] [])
theorem t7989_ok : checkTreeNode 12 85 7 [1,0,5,6,0,3,0,0,4,0,2] [] [] t7989 = true := by
  decide +kernel
def t7988 : CertTree := (.advance 0 2 t17127)
theorem t7988_ok : checkTreeNode 12 85 7 [1,6,5,0,0,3,0,0,4,0,2] [] [] t7988 = true := by
  dsimp only [t7988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17127_ok]
  decide +kernel
def t7987 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f1883162882),(1,p 0x5cb524ba641cc3cd1483122082),(2,p 0x5cb524ba241cc3cd1083122082),(3,p 0x172d492288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t7987_ok : checkTreeNode 12 85 7 [1,0,5,0,0,3,0,0,4,0,2] [6] [] t7987 = true := by
  decide +kernel
def t3055 : CertTree := (.branch false t8001 [(1,t8002),(2,t8003),(3,t8004),(6,t8005),(7,t8006),(9,t8007)])
theorem t3055_ok : checkTreeNode 12 85 6 [1,0,0,0,5,3,0,0,4,0,2] [] [] t3055 = true := by
  dsimp only [t3055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8001_ok,t8002_ok,t8003_ok,t8004_ok,t8005_ok,t8006_ok,t8007_ok]
  decide +kernel
def t3054 : CertTree := (.branch false t7994 [(1,t7995),(2,t7996),(4,t7997),(6,t7998),(7,t7999),(9,t8000)])
theorem t3054_ok : checkTreeNode 12 85 6 [1,0,0,5,0,3,0,0,4,0,2] [] [] t3054 = true := by
  dsimp only [t3054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7994_ok,t7995_ok,t7996_ok,t7997_ok,t7998_ok,t7999_ok,t8000_ok]
  decide +kernel
def t3053 : CertTree := (.branch false t7987 [(1,t7988),(3,t7989),(4,t7990),(6,t7991),(7,t7992),(9,t7993)])
theorem t3053_ok : checkTreeNode 12 85 6 [1,0,5,0,0,3,0,0,4,0,2] [] [] t3053 = true := by
  dsimp only [t3053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7987_ok,t7988_ok,t7989_ok,t7990_ok,t7991_ok,t7992_ok,t7993_ok]
  decide +kernel
end Pure12L85
