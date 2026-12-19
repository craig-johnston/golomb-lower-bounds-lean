import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210277 : CertTree := (.conflictDup 0 3 8 11)
theorem t210277_ok : checkTreeNode 12 85 17 [1,4,16,9,6,2,12,13,11,7,3] [] [] t210277 = true := by
  decide +kernel
def t210276 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210276_ok : checkTreeNode 12 85 17 [1,4,0,9,6,2,12,13,11,7,3] [16] [] t210276 = true := by
  decide +kernel
def t208481 : CertTree := (.conflictDup 3 5 8 10)
theorem t208481_ok : checkTreeNode 12 85 16 [1,4,12,15,6,2,11,9,14,7,3] [] [] t208481 = true := by
  decide +kernel
def t208480 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t208480_ok : checkTreeNode 12 85 16 [1,4,12,0,6,2,11,9,14,7,3] [15] [] t208480 = true := by
  decide +kernel
def t208479 : CertTree := (.branch false t210276 [(2,t210277)])
theorem t208479_ok : checkTreeNode 12 85 16 [1,4,0,9,6,2,12,13,11,7,3] [] [] t208479 = true := by
  dsimp only [t208479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210276_ok,t210277_ok]
  decide +kernel
def t202403 : CertTree := (.branch false t208480 [(3,t208481)])
theorem t202403_ok : checkTreeNode 12 85 15 [1,4,12,0,6,2,11,9,14,7,3] [] [] t202403 = true := by
  dsimp only [t202403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208480_ok,t208481_ok]
  decide +kernel
def t202402 : CertTree := (.conflictDup 3 5 6 8)
theorem t202402_ok : checkTreeNode 12 85 15 [1,4,12,14,6,2,11,9,0,7,3] [] [] t202402 = true := by
  decide +kernel
def t202401 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202401_ok : checkTreeNode 12 85 15 [1,4,12,0,6,2,11,9,0,7,3] [14] [] t202401 = true := by
  decide +kernel
def t202400 : CertTree := (.advance 3 5 t208479)
theorem t202400_ok : checkTreeNode 12 85 15 [1,4,0,9,6,2,12,13,11,7,3] [] [] t202400 = true := by
  dsimp only [t202400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208479_ok]
  decide +kernel
def t188641 : CertTree := (.conflictDup 4 7 8 11)
theorem t188641_ok : checkTreeNode 12 85 14 [1,4,12,0,6,2,13,9,11,7,3] [] [] t188641 = true := by
  decide +kernel
def t188640 : CertTree := (.conflictDup 3 6 8 11)
theorem t188640_ok : checkTreeNode 12 85 14 [1,4,12,13,6,2,0,9,11,7,3] [] [] t188640 = true := by
  decide +kernel
def t188639 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188639_ok : checkTreeNode 12 85 14 [1,4,12,0,6,2,0,9,11,7,3] [13] [] t188639 = true := by
  decide +kernel
def t188638 : CertTree := (.branch false t202401 [(3,t202402),(8,t202403)])
theorem t188638_ok : checkTreeNode 12 85 14 [1,4,12,0,6,2,11,9,0,7,3] [] [] t188638 = true := by
  dsimp only [t188638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202401_ok,t202402_ok,t202403_ok]
  decide +kernel
def t188637 : CertTree := (.conflictDup 5 8 8 11)
theorem t188637_ok : checkTreeNode 12 85 14 [1,4,0,11,6,2,12,9,13,7,3] [] [] t188637 = true := by
  decide +kernel
def t188636 : CertTree := (.conflictDup 0 4 4 8)
theorem t188636_ok : checkTreeNode 12 85 14 [1,4,13,11,6,2,12,9,0,7,3] [] [] t188636 = true := by
  decide +kernel
def t188635 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188635_ok : checkTreeNode 12 85 14 [1,4,0,11,6,2,12,9,0,7,3] [13] [] t188635 = true := by
  decide +kernel
def t188634 : CertTree := (.conflictDup 6 8 8 11)
theorem t188634_ok : checkTreeNode 12 85 14 [1,4,11,0,6,2,13,9,12,7,3] [] [] t188634 = true := by
  decide +kernel
def t188633 : CertTree := (.conflictDup 3 5 8 10)
theorem t188633_ok : checkTreeNode 12 85 14 [1,4,11,13,6,2,0,9,12,7,3] [] [] t188633 = true := by
  decide +kernel
def t188632 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188632_ok : checkTreeNode 12 85 14 [1,4,11,0,6,2,0,9,12,7,3] [13] [] t188632 = true := by
  decide +kernel
def t188631 : CertTree := (.conflictDup 4 7 8 11)
theorem t188631_ok : checkTreeNode 12 85 14 [1,4,0,9,6,2,13,12,11,7,3] [] [] t188631 = true := by
  decide +kernel
def t188630 : CertTree := (.conflictDup 0 3 8 10)
theorem t188630_ok : checkTreeNode 12 85 14 [1,4,13,9,6,2,0,12,11,7,3] [] [] t188630 = true := by
  decide +kernel
def t188629 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188629_ok : checkTreeNode 12 85 14 [1,4,0,9,6,2,0,12,11,7,3] [13] [] t188629 = true := by
  decide +kernel
def t188628 : CertTree := (.advance 5 7 t202400)
theorem t188628_ok : checkTreeNode 12 85 14 [1,4,0,9,6,2,12,13,11,7,3] [] [] t188628 = true := by
  dsimp only [t188628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202400_ok]
  decide +kernel
def t188627 : CertTree := (.conflictDup 0 3 8 10)
theorem t188627_ok : checkTreeNode 12 85 14 [1,4,13,9,6,2,12,0,11,7,3] [] [] t188627 = true := by
  decide +kernel
def t188626 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t188626_ok : checkTreeNode 12 85 14 [1,4,0,9,6,2,12,0,11,7,3] [13] [] t188626 = true := by
  decide +kernel
def t188625 : CertTree := (.conflictDup 3 7 7 10)
theorem t188625_ok : checkTreeNode 12 85 14 [1,4,0,9,6,2,13,11,12,7,3] [] [] t188625 = true := by
  decide +kernel
def t188624 : CertTree := (.conflictDup 2 4 8 11)
theorem t188624_ok : checkTreeNode 12 85 14 [1,4,13,9,6,2,0,11,12,7,3] [] [] t188624 = true := by
  decide +kernel
def t188623 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188623_ok : checkTreeNode 12 85 14 [1,4,0,9,6,2,0,11,12,7,3] [13] [] t188623 = true := by
  decide +kernel
def t188622 : CertTree := (.conflictDup 6 8 8 11)
theorem t188622_ok : checkTreeNode 12 85 14 [1,4,0,9,6,2,12,11,13,7,3] [] [] t188622 = true := by
  decide +kernel
def t188621 : CertTree := (.conflictDup 1 3 3 6)
theorem t188621_ok : checkTreeNode 12 85 14 [1,4,13,9,6,2,12,11,0,7,3] [] [] t188621 = true := by
  decide +kernel
def t188620 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188620_ok : checkTreeNode 12 85 14 [1,4,0,9,6,2,12,11,0,7,3] [13] [] t188620 = true := by
  decide +kernel
def t188619 : CertTree := (.conflictDup 5 8 8 11)
theorem t188619_ok : checkTreeNode 12 85 14 [1,4,11,0,6,2,13,7,10,9,3] [] [] t188619 = true := by
  decide +kernel
def t188618 : CertTree := (.conflictDup 3 5 8 10)
theorem t188618_ok : checkTreeNode 12 85 14 [1,4,11,13,6,2,0,7,10,9,3] [] [] t188618 = true := by
  decide +kernel
def t188617 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188617_ok : checkTreeNode 12 85 14 [1,4,11,0,6,2,0,7,10,9,3] [13] [] t188617 = true := by
  decide +kernel
def t188616 : CertTree := (.conflictDup 6 8 8 10)
theorem t188616_ok : checkTreeNode 12 85 14 [1,4,10,0,6,2,13,7,11,9,3] [] [] t188616 = true := by
  decide +kernel
def t188615 : CertTree := (.conflictDup 2 4 8 11)
theorem t188615_ok : checkTreeNode 12 85 14 [1,4,10,13,6,2,0,7,11,9,3] [] [] t188615 = true := by
  decide +kernel
def t188614 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188614_ok : checkTreeNode 12 85 14 [1,4,10,0,6,2,0,7,11,9,3] [13] [] t188614 = true := by
  decide +kernel
def t161754 : CertTree := (.conflictDup 4 7 7 9)
theorem t161754_ok : checkTreeNode 12 85 13 [1,4,0,0,6,2,12,11,9,7,3] [] [] t161754 = true := by
  decide +kernel
def t161753 : CertTree := (.conflictDup 3 6 7 9)
theorem t161753_ok : checkTreeNode 12 85 13 [1,4,0,12,6,2,0,11,9,7,3] [] [] t161753 = true := by
  decide +kernel
def t161752 : CertTree := (.conflictDup 1 3 8 10)
theorem t161752_ok : checkTreeNode 12 85 13 [1,4,12,0,6,2,0,11,9,7,3] [] [] t161752 = true := by
  decide +kernel
def t161751 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161751_ok : checkTreeNode 12 85 13 [1,4,0,0,6,2,0,11,9,7,3] [12] [] t161751 = true := by
  decide +kernel
def t161750 : CertTree := (.conflictDup 6 8 8 11)
theorem t161750_ok : checkTreeNode 12 85 13 [1,4,0,0,6,2,12,9,11,7,3] [] [] t161750 = true := by
  decide +kernel
def t161749 : CertTree := (.conflictDup 3 5 8 10)
theorem t161749_ok : checkTreeNode 12 85 13 [1,4,0,12,6,2,0,9,11,7,3] [] [] t161749 = true := by
  decide +kernel
def t161748 : CertTree := (.branch false t188639 [(3,t188640),(6,t188641)])
theorem t161748_ok : checkTreeNode 12 85 13 [1,4,12,0,6,2,0,9,11,7,3] [] [] t161748 = true := by
  dsimp only [t161748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188639_ok,t188640_ok,t188641_ok]
  decide +kernel
def t161747 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161747_ok : checkTreeNode 12 85 13 [1,4,0,0,6,2,0,9,11,7,3] [12] [] t161747 = true := by
  decide +kernel
def t161746 : CertTree := (.conflictDup 5 8 8 11)
theorem t161746_ok : checkTreeNode 12 85 13 [1,4,0,0,6,2,11,9,12,7,3] [] [] t161746 = true := by
  decide +kernel
def t161745 : CertTree := (.conflictDup 3 6 6 8)
theorem t161745_ok : checkTreeNode 12 85 13 [1,4,0,12,6,2,11,9,0,7,3] [] [] t161745 = true := by
  decide +kernel
def t161744 : CertTree := (.advance 5 7 t188638)
theorem t161744_ok : checkTreeNode 12 85 13 [1,4,12,0,6,2,11,9,0,7,3] [] [] t161744 = true := by
  dsimp only [t161744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188638_ok]
  decide +kernel
def t161743 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t161743_ok : checkTreeNode 12 85 13 [1,4,0,0,6,2,11,9,0,7,3] [12] [] t161743 = true := by
  decide +kernel
def t161742 : CertTree := (.conflictDup 3 6 8 10)
theorem t161742_ok : checkTreeNode 12 85 13 [1,4,0,11,6,2,0,9,12,7,3] [] [] t161742 = true := by
  decide +kernel
def t161741 : CertTree := (.branch false t188635 [(2,t188636),(8,t188637)])
theorem t161741_ok : checkTreeNode 12 85 13 [1,4,0,11,6,2,12,9,0,7,3] [] [] t161741 = true := by
  dsimp only [t161741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188635_ok,t188636_ok,t188637_ok]
  decide +kernel
def t161740 : CertTree := (.conflictDup 0 3 3 5)
theorem t161740_ok : checkTreeNode 12 85 13 [1,4,12,11,6,2,0,9,0,7,3] [] [] t161740 = true := by
  decide +kernel
def t161739 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161739_ok : checkTreeNode 12 85 13 [1,4,0,11,6,2,0,9,0,7,3] [12] [] t161739 = true := by
  decide +kernel
def t161738 : CertTree := (.branch false t188632 [(3,t188633),(6,t188634)])
theorem t161738_ok : checkTreeNode 12 85 13 [1,4,11,0,6,2,0,9,12,7,3] [] [] t161738 = true := by
  dsimp only [t161738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188632_ok,t188633_ok,t188634_ok]
  decide +kernel
def t161737 : CertTree := (.dual 2 [(2,p 0x94a42108)] [])
theorem t161737_ok : checkTreeNode 12 85 13 [1,4,11,0,6,2,12,9,0,7,3] [] [] t161737 = true := by
  decide +kernel
def t161736 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t161736_ok : checkTreeNode 12 85 13 [1,4,11,12,6,2,0,9,0,7,3] [] [] t161736 = true := by
  decide +kernel
def t161735 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161735_ok : checkTreeNode 12 85 13 [1,4,11,0,6,2,0,9,0,7,3] [12] [] t161735 = true := by
  decide +kernel
def t161734 : CertTree := (.branch false t188629 [(2,t188630),(6,t188631)])
theorem t161734_ok : checkTreeNode 12 85 13 [1,4,0,9,6,2,0,12,11,7,3] [] [] t161734 = true := by
  dsimp only [t161734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188629_ok,t188630_ok,t188631_ok]
  decide +kernel
def t161733 : CertTree := (.branch false t188626 [(2,t188627),(7,t188628)])
theorem t161733_ok : checkTreeNode 12 85 13 [1,4,0,9,6,2,12,0,11,7,3] [] [] t161733 = true := by
  dsimp only [t161733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188626_ok,t188627_ok,t188628_ok]
  decide +kernel
def t161732 : CertTree := (.conflictDup 2 4 8 11)
theorem t161732_ok : checkTreeNode 12 85 13 [1,4,12,9,6,2,0,0,11,7,3] [] [] t161732 = true := by
  decide +kernel
def t161731 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t161731_ok : checkTreeNode 12 85 13 [1,4,0,9,6,2,0,0,11,7,3] [12] [] t161731 = true := by
  decide +kernel
def t161730 : CertTree := (.branch false t188623 [(2,t188624),(6,t188625)])
theorem t161730_ok : checkTreeNode 12 85 13 [1,4,0,9,6,2,0,11,12,7,3] [] [] t161730 = true := by
  dsimp only [t161730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188623_ok,t188624_ok,t188625_ok]
  decide +kernel
def t161729 : CertTree := (.branch false t188620 [(2,t188621),(8,t188622)])
theorem t161729_ok : checkTreeNode 12 85 13 [1,4,0,9,6,2,12,11,0,7,3] [] [] t161729 = true := by
  dsimp only [t161729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188620_ok,t188621_ok,t188622_ok]
  decide +kernel
def t161728 : CertTree := (.conflictDup 0 3 3 6)
theorem t161728_ok : checkTreeNode 12 85 13 [1,4,12,9,6,2,0,11,0,7,3] [] [] t161728 = true := by
  decide +kernel
def t161727 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161727_ok : checkTreeNode 12 85 13 [1,4,0,9,6,2,0,11,0,7,3] [12] [] t161727 = true := by
  decide +kernel
def t161726 : CertTree := (.branch false t188617 [(3,t188618),(6,t188619)])
theorem t161726_ok : checkTreeNode 12 85 13 [1,4,11,0,6,2,0,7,10,9,3] [] [] t161726 = true := by
  dsimp only [t161726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188617_ok,t188618_ok,t188619_ok]
  decide +kernel
def t161725 : CertTree := (.branch false t188614 [(3,t188615),(6,t188616)])
theorem t161725_ok : checkTreeNode 12 85 13 [1,4,10,0,6,2,0,7,11,9,3] [] [] t161725 = true := by
  dsimp only [t161725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188614_ok,t188615_ok,t188616_ok]
  decide +kernel
def t123649 : CertTree := (.branch false t161751 [(2,t161752),(3,t161753),(6,t161754)])
theorem t123649_ok : checkTreeNode 12 85 12 [1,4,0,0,6,2,0,11,9,7,3] [] [] t123649 = true := by
  dsimp only [t123649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161751_ok,t161752_ok,t161753_ok,t161754_ok]
  decide +kernel
def t123648 : CertTree := (.conflictDup 4 7 8 11)
theorem t123648_ok : checkTreeNode 12 85 12 [1,4,0,0,6,2,11,0,9,7,3] [] [] t123648 = true := by
  decide +kernel
def t123647 : CertTree := (.conflictDup 3 6 8 11)
theorem t123647_ok : checkTreeNode 12 85 12 [1,4,0,11,6,2,0,0,9,7,3] [] [] t123647 = true := by
  decide +kernel
def t123646 : CertTree := (.conflictDup 0 3 8 10)
theorem t123646_ok : checkTreeNode 12 85 12 [1,4,11,0,6,2,0,0,9,7,3] [] [] t123646 = true := by
  decide +kernel
def t123645 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t123645_ok : checkTreeNode 12 85 12 [1,4,0,0,6,2,0,0,9,7,3] [11] [] t123645 = true := by
  decide +kernel
def t123644 : CertTree := (.branch false t161747 [(2,t161748),(3,t161749),(6,t161750)])
theorem t123644_ok : checkTreeNode 12 85 12 [1,4,0,0,6,2,0,9,11,7,3] [] [] t123644 = true := by
  dsimp only [t123644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161747_ok,t161748_ok,t161749_ok,t161750_ok]
  decide +kernel
def t123643 : CertTree := (.branch false t161743 [(2,t161744),(3,t161745),(8,t161746)])
theorem t123643_ok : checkTreeNode 12 85 12 [1,4,0,0,6,2,11,9,0,7,3] [] [] t123643 = true := by
  dsimp only [t123643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161743_ok,t161744_ok,t161745_ok,t161746_ok]
  decide +kernel
def t123642 : CertTree := (.branch false t161739 [(2,t161740),(6,t161741),(8,t161742)])
theorem t123642_ok : checkTreeNode 12 85 12 [1,4,0,11,6,2,0,9,0,7,3] [] [] t123642 = true := by
  dsimp only [t123642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161739_ok,t161740_ok,t161741_ok,t161742_ok]
  decide +kernel
def t123641 : CertTree := (.branch false t161735 [(3,t161736),(6,t161737),(8,t161738)])
theorem t123641_ok : checkTreeNode 12 85 12 [1,4,11,0,6,2,0,9,0,7,3] [] [] t123641 = true := by
  dsimp only [t123641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161735_ok,t161736_ok,t161737_ok,t161738_ok]
  decide +kernel
def t123640 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123640_ok : checkTreeNode 12 85 12 [1,4,0,0,6,2,0,9,0,7,3] [11] [] t123640 = true := by
  decide +kernel
def t123639 : CertTree := (.branch false t161731 [(2,t161732),(6,t161733),(7,t161734)])
theorem t123639_ok : checkTreeNode 12 85 12 [1,4,0,9,6,2,0,0,11,7,3] [] [] t123639 = true := by
  dsimp only [t123639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161731_ok,t161732_ok,t161733_ok,t161734_ok]
  decide +kernel
def t123638 : CertTree := (.branch false t161727 [(2,t161728),(6,t161729),(8,t161730)])
theorem t123638_ok : checkTreeNode 12 85 12 [1,4,0,9,6,2,0,11,0,7,3] [] [] t123638 = true := by
  dsimp only [t123638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161727_ok,t161728_ok,t161729_ok,t161730_ok]
  decide +kernel
def t123637 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t123637_ok : checkTreeNode 12 85 12 [1,4,0,9,6,2,11,0,0,7,3] [] [] t123637 = true := by
  decide +kernel
def t123636 : CertTree := (.conflictDup 1 3 3 5)
theorem t123636_ok : checkTreeNode 12 85 12 [1,4,11,9,6,2,0,0,0,7,3] [] [] t123636 = true := by
  decide +kernel
def t123635 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t123635_ok : checkTreeNode 12 85 12 [1,4,0,9,6,2,0,0,0,7,3] [11] [] t123635 = true := by
  decide +kernel
def t123634 : CertTree := (.conflictDup 4 7 8 11)
theorem t123634_ok : checkTreeNode 12 85 12 [1,4,0,0,6,2,11,10,7,9,3] [] [] t123634 = true := by
  decide +kernel
def t123633 : CertTree := (.conflictDup 3 6 8 11)
theorem t123633_ok : checkTreeNode 12 85 12 [1,4,0,11,6,2,0,10,7,9,3] [] [] t123633 = true := by
  decide +kernel
def t123632 : CertTree := (.conflictDup 0 3 8 10)
theorem t123632_ok : checkTreeNode 12 85 12 [1,4,11,0,6,2,0,10,7,9,3] [] [] t123632 = true := by
  decide +kernel
def t123631 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123631_ok : checkTreeNode 12 85 12 [1,4,0,0,6,2,0,10,7,9,3] [11] [] t123631 = true := by
  decide +kernel
def t123630 : CertTree := (.conflictDup 5 7 9 11)
theorem t123630_ok : checkTreeNode 12 85 12 [1,4,0,0,6,2,11,9,7,10,3] [] [] t123630 = true := by
  decide +kernel
def t123629 : CertTree := (.conflictDup 3 5 8 10)
theorem t123629_ok : checkTreeNode 12 85 12 [1,4,0,11,6,2,0,9,7,10,3] [] [] t123629 = true := by
  decide +kernel
def t123628 : CertTree := (.conflictDup 0 3 7 9)
theorem t123628_ok : checkTreeNode 12 85 12 [1,4,11,0,6,2,0,9,7,10,3] [] [] t123628 = true := by
  decide +kernel
def t123627 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123627_ok : checkTreeNode 12 85 12 [1,4,0,0,6,2,0,9,7,10,3] [11] [] t123627 = true := by
  decide +kernel
def t123626 : CertTree := (.conflictDup 1 3 9 11)
theorem t123626_ok : checkTreeNode 12 85 12 [1,4,10,0,6,2,0,9,7,11,3] [] [] t123626 = true := by
  decide +kernel
def t123625 : CertTree := (.dual 2501 [(139,p 0x172d4916a40b51c78c41862083102),(347,p 0x5cb5242908)] [])
theorem t123625_ok : checkTreeNode 12 85 12 [1,4,10,0,6,2,11,9,7,0,3] [] [] t123625 = true := by
  decide +kernel
def t123624 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t123624_ok : checkTreeNode 12 85 12 [1,4,10,11,6,2,0,9,7,0,3] [] [] t123624 = true := by
  decide +kernel
def t123623 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t123623_ok : checkTreeNode 12 85 12 [1,4,10,0,6,2,0,9,7,0,3] [11] [] t123623 = true := by
  decide +kernel
def t123622 : CertTree := (.conflictDup 0 3 9 11)
theorem t123622_ok : checkTreeNode 12 85 12 [1,4,9,0,6,2,0,10,7,11,3] [] [] t123622 = true := by
  decide +kernel
def t123621 : CertTree := (.conflictDup 1 3 5 7)
theorem t123621_ok : checkTreeNode 12 85 12 [1,4,9,0,6,2,11,10,7,0,3] [] [] t123621 = true := by
  decide +kernel
def t123620 : CertTree := (.conflictDup 3 5 7 9)
theorem t123620_ok : checkTreeNode 12 85 12 [1,4,9,11,6,2,0,10,7,0,3] [] [] t123620 = true := by
  decide +kernel
def t123619 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t123619_ok : checkTreeNode 12 85 12 [1,4,9,0,6,2,0,10,7,0,3] [11] [] t123619 = true := by
  decide +kernel
def t123618 : CertTree := (.conflictDup 4 7 8 10)
theorem t123618_ok : checkTreeNode 12 85 12 [1,4,0,0,6,2,11,7,10,9,3] [] [] t123618 = true := by
  decide +kernel
def t123617 : CertTree := (.conflictDup 3 6 8 10)
theorem t123617_ok : checkTreeNode 12 85 12 [1,4,0,11,6,2,0,7,10,9,3] [] [] t123617 = true := by
  decide +kernel
def t123616 : CertTree := (.advance 9 11 t161726)
theorem t123616_ok : checkTreeNode 12 85 12 [1,4,11,0,6,2,0,7,10,9,3] [] [] t123616 = true := by
  dsimp only [t123616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161726_ok]
  decide +kernel
def t123615 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123615_ok : checkTreeNode 12 85 12 [1,4,0,0,6,2,0,7,10,9,3] [11] [] t123615 = true := by
  decide +kernel
def t123614 : CertTree := (.advance 9 11 t161725)
theorem t123614_ok : checkTreeNode 12 85 12 [1,4,10,0,6,2,0,7,11,9,3] [] [] t123614 = true := by
  dsimp only [t123614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161725_ok]
  decide +kernel
def t123613 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t123613_ok : checkTreeNode 12 85 12 [1,4,10,0,6,2,11,7,0,9,3] [] [] t123613 = true := by
  decide +kernel
def t123612 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123612_ok : checkTreeNode 12 85 12 [1,4,10,11,6,2,0,7,0,9,3] [] [] t123612 = true := by
  decide +kernel
def t123611 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t123611_ok : checkTreeNode 12 85 12 [1,4,10,0,6,2,0,7,0,9,3] [11] [] t123611 = true := by
  decide +kernel
def t123610 : CertTree := (.conflictDup 5 7 9 11)
theorem t123610_ok : checkTreeNode 12 85 12 [1,4,0,0,6,2,11,7,9,10,3] [] [] t123610 = true := by
  decide +kernel
def t123609 : CertTree := (.conflictDup 3 6 8 10)
theorem t123609_ok : checkTreeNode 12 85 12 [1,4,0,11,6,2,0,7,9,10,3] [] [] t123609 = true := by
  decide +kernel
def t123608 : CertTree := (.conflictDup 0 3 7 9)
theorem t123608_ok : checkTreeNode 12 85 12 [1,4,11,0,6,2,0,7,9,10,3] [] [] t123608 = true := by
  decide +kernel
def t123607 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123607_ok : checkTreeNode 12 85 12 [1,4,0,0,6,2,0,7,9,10,3] [11] [] t123607 = true := by
  decide +kernel
def t123606 : CertTree := (.conflictDup 1 3 9 11)
theorem t123606_ok : checkTreeNode 12 85 12 [1,4,10,0,6,2,0,7,9,11,3] [] [] t123606 = true := by
  decide +kernel
def t123605 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t123605_ok : checkTreeNode 12 85 12 [1,4,10,0,6,2,11,7,9,0,3] [] [] t123605 = true := by
  decide +kernel
def t123604 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t123604_ok : checkTreeNode 12 85 12 [1,4,10,11,6,2,0,7,9,0,3] [] [] t123604 = true := by
  decide +kernel
def t123603 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t123603_ok : checkTreeNode 12 85 12 [1,4,10,0,6,2,0,7,9,0,3] [11] [] t123603 = true := by
  decide +kernel
def t123602 : CertTree := (.conflictDup 0 3 9 11)
theorem t123602_ok : checkTreeNode 12 85 12 [1,4,9,0,6,2,0,7,10,11,3] [] [] t123602 = true := by
  decide +kernel
def t123601 : CertTree := (.conflictDup 1 3 5 7)
theorem t123601_ok : checkTreeNode 12 85 12 [1,4,9,0,6,2,11,7,10,0,3] [] [] t123601 = true := by
  decide +kernel
def t123600 : CertTree := (.conflictDup 3 5 7 9)
theorem t123600_ok : checkTreeNode 12 85 12 [1,4,9,11,6,2,0,7,10,0,3] [] [] t123600 = true := by
  decide +kernel
def t123599 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t123599_ok : checkTreeNode 12 85 12 [1,4,9,0,6,2,0,7,10,0,3] [11] [] t123599 = true := by
  decide +kernel
def t86583 : CertTree := (.branch false t123645 [(2,t123646),(3,t123647),(6,t123648),(7,t123649)])
theorem t86583_ok : checkTreeNode 12 85 11 [1,4,0,0,6,2,0,0,9,7,3] [] [] t86583 = true := by
  dsimp only [t86583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123645_ok,t123646_ok,t123647_ok,t123648_ok,t123649_ok]
  decide +kernel
def t86582 : CertTree := (.branch false t123640 [(2,t123641),(3,t123642),(6,t123643),(8,t123644)])
theorem t86582_ok : checkTreeNode 12 85 11 [1,4,0,0,6,2,0,9,0,7,3] [] [] t86582 = true := by
  dsimp only [t86582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123640_ok,t123641_ok,t123642_ok,t123643_ok,t123644_ok]
  decide +kernel
def t86581 : CertTree := (.branch false t123635 [(2,t123636),(6,t123637),(7,t123638),(8,t123639)])
theorem t86581_ok : checkTreeNode 12 85 11 [1,4,0,9,6,2,0,0,0,7,3] [] [] t86581 = true := by
  dsimp only [t86581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123635_ok,t123636_ok,t123637_ok,t123638_ok,t123639_ok]
  decide +kernel
def t86580 : CertTree := (.branch false t123631 [(2,t123632),(3,t123633),(6,t123634)])
theorem t86580_ok : checkTreeNode 12 85 11 [1,4,0,0,6,2,0,10,7,9,3] [] [] t86580 = true := by
  dsimp only [t86580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123631_ok,t123632_ok,t123633_ok,t123634_ok]
  decide +kernel
def t86579 : CertTree := (.conflictDup 5 7 9 11)
theorem t86579_ok : checkTreeNode 12 85 11 [1,4,0,0,6,2,10,0,7,9,3] [] [] t86579 = true := by
  decide +kernel
def t86578 : CertTree := (.conflictDup 3 5 8 10)
theorem t86578_ok : checkTreeNode 12 85 11 [1,4,0,10,6,2,0,0,7,9,3] [] [] t86578 = true := by
  decide +kernel
def t86577 : CertTree := (.dual 4 [(1,p 0x133c73983108),(1,p 0x133c73982108)] [])
theorem t86577_ok : checkTreeNode 12 85 11 [1,4,10,0,6,2,0,0,7,9,3] [] [] t86577 = true := by
  decide +kernel
def t86576 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t86576_ok : checkTreeNode 12 85 11 [1,4,0,0,6,2,0,0,7,9,3] [10] [] t86576 = true := by
  decide +kernel
def t86575 : CertTree := (.branch false t123627 [(2,t123628),(3,t123629),(6,t123630)])
theorem t86575_ok : checkTreeNode 12 85 11 [1,4,0,0,6,2,0,9,7,10,3] [] [] t86575 = true := by
  dsimp only [t86575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123627_ok,t123628_ok,t123629_ok,t123630_ok]
  decide +kernel
def t86574 : CertTree := (.dual 4 [(1,p 0xb96a48d24318818c2)] [])
theorem t86574_ok : checkTreeNode 12 85 11 [1,4,0,0,6,2,10,9,7,0,3] [] [] t86574 = true := by
  decide +kernel
def t86573 : CertTree := (.conflictDup 3 5 7 9)
theorem t86573_ok : checkTreeNode 12 85 11 [1,4,0,10,6,2,0,9,7,0,3] [] [] t86573 = true := by
  decide +kernel
def t86572 : CertTree := (.branch false t123623 [(3,t123624),(6,t123625),(9,t123626)])
theorem t86572_ok : checkTreeNode 12 85 11 [1,4,10,0,6,2,0,9,7,0,3] [] [] t86572 = true := by
  dsimp only [t86572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123623_ok,t123624_ok,t123625_ok,t123626_ok]
  decide +kernel
def t86571 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t86571_ok : checkTreeNode 12 85 11 [1,4,0,0,6,2,0,9,7,0,3] [10] [] t86571 = true := by
  decide +kernel
def t86570 : CertTree := (.conflictDup 3 6 8 10)
theorem t86570_ok : checkTreeNode 12 85 11 [1,4,0,9,6,2,0,0,7,10,3] [] [] t86570 = true := by
  decide +kernel
def t86569 : CertTree := (.conflictDup 3 6 7 9)
theorem t86569_ok : checkTreeNode 12 85 11 [1,4,0,9,6,2,0,10,7,0,3] [] [] t86569 = true := by
  decide +kernel
def t86568 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t86568_ok : checkTreeNode 12 85 11 [1,4,0,9,6,2,10,0,7,0,3] [] [] t86568 = true := by
  decide +kernel
def t86567 : CertTree := (.conflictDup 0 3 3 5)
theorem t86567_ok : checkTreeNode 12 85 11 [1,4,10,9,6,2,0,0,7,0,3] [] [] t86567 = true := by
  decide +kernel
def t86566 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t86566_ok : checkTreeNode 12 85 11 [1,4,0,9,6,2,0,0,7,0,3] [10] [] t86566 = true := by
  decide +kernel
def t86565 : CertTree := (.conflictDup 1 3 9 11)
theorem t86565_ok : checkTreeNode 12 85 11 [1,4,9,0,6,2,0,0,7,10,3] [] [] t86565 = true := by
  decide +kernel
def t86564 : CertTree := (.branch false t123619 [(3,t123620),(6,t123621),(9,t123622)])
theorem t86564_ok : checkTreeNode 12 85 11 [1,4,9,0,6,2,0,10,7,0,3] [] [] t86564 = true := by
  dsimp only [t86564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123619_ok,t123620_ok,t123621_ok,t123622_ok]
  decide +kernel
def t86563 : CertTree := (.dual 20 [(1,p 0xb96a497250712830941478c41862083102),(7,p 0x16a5084202108)] [])
theorem t86563_ok : checkTreeNode 12 85 11 [1,4,9,0,6,2,10,0,7,0,3] [] [] t86563 = true := by
  decide +kernel
def t86562 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t86562_ok : checkTreeNode 12 85 11 [1,4,9,10,6,2,0,0,7,0,3] [] [] t86562 = true := by
  decide +kernel
def t86561 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t86561_ok : checkTreeNode 12 85 11 [1,4,9,0,6,2,0,0,7,0,3] [10] [] t86561 = true := by
  decide +kernel
def t86560 : CertTree := (.branch false t123615 [(2,t123616),(3,t123617),(6,t123618)])
theorem t86560_ok : checkTreeNode 12 85 11 [1,4,0,0,6,2,0,7,10,9,3] [] [] t86560 = true := by
  dsimp only [t86560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123615_ok,t123616_ok,t123617_ok,t123618_ok]
  decide +kernel
def t86559 : CertTree := (.conflictDup 5 7 9 11)
theorem t86559_ok : checkTreeNode 12 85 11 [1,4,0,0,6,2,10,7,0,9,3] [] [] t86559 = true := by
  decide +kernel
def t86558 : CertTree := (.dual 12 [(1,p 0x5cb4a0a92730939441c834618830c2)] [])
theorem t86558_ok : checkTreeNode 12 85 11 [1,4,0,10,6,2,0,7,0,9,3] [] [] t86558 = true := by
  decide +kernel
def t86557 : CertTree := (.branch false t123611 [(3,t123612),(6,t123613),(8,t123614)])
theorem t86557_ok : checkTreeNode 12 85 11 [1,4,10,0,6,2,0,7,0,9,3] [] [] t86557 = true := by
  dsimp only [t86557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123611_ok,t123612_ok,t123613_ok,t123614_ok]
  decide +kernel
def t86556 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t86556_ok : checkTreeNode 12 85 11 [1,4,0,0,6,2,0,7,0,9,3] [10] [] t86556 = true := by
  decide +kernel
def t86555 : CertTree := (.branch false t123607 [(2,t123608),(3,t123609),(6,t123610)])
theorem t86555_ok : checkTreeNode 12 85 11 [1,4,0,0,6,2,0,7,9,10,3] [] [] t86555 = true := by
  dsimp only [t86555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123607_ok,t123608_ok,t123609_ok,t123610_ok]
  decide +kernel
def t86554 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t86554_ok : checkTreeNode 12 85 11 [1,4,0,0,6,2,10,7,9,0,3] [] [] t86554 = true := by
  decide +kernel
def t86553 : CertTree := (.conflictDup 3 5 7 9)
theorem t86553_ok : checkTreeNode 12 85 11 [1,4,0,10,6,2,0,7,9,0,3] [] [] t86553 = true := by
  decide +kernel
def t86552 : CertTree := (.branch false t123603 [(3,t123604),(6,t123605),(9,t123606)])
theorem t86552_ok : checkTreeNode 12 85 11 [1,4,10,0,6,2,0,7,9,0,3] [] [] t86552 = true := by
  dsimp only [t86552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123603_ok,t123604_ok,t123605_ok,t123606_ok]
  decide +kernel
def t86551 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t86551_ok : checkTreeNode 12 85 11 [1,4,0,0,6,2,0,7,9,0,3] [10] [] t86551 = true := by
  decide +kernel
def t86550 : CertTree := (.conflictDup 1 3 9 11)
theorem t86550_ok : checkTreeNode 12 85 11 [1,4,9,0,6,2,0,7,0,10,3] [] [] t86550 = true := by
  decide +kernel
def t86549 : CertTree := (.branch false t123599 [(3,t123600),(6,t123601),(9,t123602)])
theorem t86549_ok : checkTreeNode 12 85 11 [1,4,9,0,6,2,0,7,10,0,3] [] [] t86549 = true := by
  dsimp only [t86549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123599_ok,t123600_ok,t123601_ok,t123602_ok]
  decide +kernel
def t86548 : CertTree := (.dual 10004 [(667,p 0xbae5a502d2712930949478c41862083102),(1333,p 0x174c94a02108)] [])
theorem t86548_ok : checkTreeNode 12 85 11 [1,4,9,0,6,2,10,7,0,0,3] [] [] t86548 = true := by
  decide +kernel
def t86547 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t86547_ok : checkTreeNode 12 85 11 [1,4,9,10,6,2,0,7,0,0,3] [] [] t86547 = true := by
  decide +kernel
def t86546 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t86546_ok : checkTreeNode 12 85 11 [1,4,9,0,6,2,0,7,0,0,3] [10] [] t86546 = true := by
  decide +kernel
def t50700 : CertTree := (.advance 9 11 t86583)
theorem t50700_ok : checkTreeNode 12 85 10 [1,4,0,0,6,2,0,0,9,7,3] [] [] t50700 = true := by
  dsimp only [t50700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86583_ok]
  decide +kernel
def t50699 : CertTree := (.advance 9 11 t86582)
theorem t50699_ok : checkTreeNode 12 85 10 [1,4,0,0,6,2,0,9,0,7,3] [] [] t50699 = true := by
  dsimp only [t50699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86582_ok]
  decide +kernel
def t50698 : CertTree := (.dual 10000 [(1667,p 0x5d3210710830d1c318818c2),(1666,p 0x2a890838d1c318818c2)] [])
theorem t50698_ok : checkTreeNode 12 85 10 [1,4,0,0,6,2,9,0,0,7,3] [] [] t50698 = true := by
  decide +kernel
def t50697 : CertTree := (.advance 9 11 t86581)
theorem t50697_ok : checkTreeNode 12 85 10 [1,4,0,9,6,2,0,0,0,7,3] [] [] t50697 = true := by
  dsimp only [t50697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86581_ok]
  decide +kernel
def t50696 : CertTree := (.dual 10000 [(3333,p 0x5513c73982108),(3334,p 0x1344739c2108),(3333,p 0x84202108)] [])
theorem t50696_ok : checkTreeNode 12 85 10 [1,4,9,0,6,2,0,0,0,7,3] [] [] t50696 = true := by
  decide +kernel
def t50695 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t50695_ok : checkTreeNode 12 85 10 [1,4,0,0,6,2,0,0,0,7,3] [9] [] t50695 = true := by
  decide +kernel
def t50694 : CertTree := (.branch false t86576 [(2,t86577),(3,t86578),(6,t86579),(7,t86580)])
theorem t50694_ok : checkTreeNode 12 85 10 [1,4,0,0,6,2,0,0,7,9,3] [] [] t50694 = true := by
  dsimp only [t50694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86576_ok,t86577_ok,t86578_ok,t86579_ok,t86580_ok]
  decide +kernel
def t50693 : CertTree := (.branch false t86571 [(2,t86572),(3,t86573),(6,t86574),(9,t86575)])
theorem t50693_ok : checkTreeNode 12 85 10 [1,4,0,0,6,2,0,9,7,0,3] [] [] t50693 = true := by
  dsimp only [t50693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86571_ok,t86572_ok,t86573_ok,t86574_ok,t86575_ok]
  decide +kernel
def t50692 : CertTree := (.dual 33 [(1,p 0x172d492e5a0e2d061282913c718838c2),(2,p 0xb96a493210710830d1c318818c2),(3,p 0x5cb524990838d1c318818c2),(1,p 0x1729491084091c318818c2)] [])
theorem t50692_ok : checkTreeNode 12 85 10 [1,4,0,0,6,2,9,0,7,0,3] [] [] t50692 = true := by
  decide +kernel
def t50691 : CertTree := (.branch false t86566 [(2,t86567),(6,t86568),(7,t86569),(9,t86570)])
theorem t50691_ok : checkTreeNode 12 85 10 [1,4,0,9,6,2,0,0,7,0,3] [] [] t50691 = true := by
  dsimp only [t50691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86566_ok,t86567_ok,t86568_ok,t86569_ok,t86570_ok]
  decide +kernel
def t50690 : CertTree := (.branch false t86561 [(3,t86562),(6,t86563),(7,t86564),(9,t86565)])
theorem t50690_ok : checkTreeNode 12 85 10 [1,4,9,0,6,2,0,0,7,0,3] [] [] t50690 = true := by
  dsimp only [t50690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86561_ok,t86562_ok,t86563_ok,t86564_ok,t86565_ok]
  decide +kernel
def t50689 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t50689_ok : checkTreeNode 12 85 10 [1,4,0,0,6,2,0,0,7,0,3] [9] [] t50689 = true := by
  decide +kernel
def t50688 : CertTree := (.branch false t86556 [(2,t86557),(3,t86558),(6,t86559),(8,t86560)])
theorem t50688_ok : checkTreeNode 12 85 10 [1,4,0,0,6,2,0,7,0,9,3] [] [] t50688 = true := by
  dsimp only [t50688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86556_ok,t86557_ok,t86558_ok,t86559_ok,t86560_ok]
  decide +kernel
def t50687 : CertTree := (.branch false t86551 [(2,t86552),(3,t86553),(6,t86554),(9,t86555)])
theorem t50687_ok : checkTreeNode 12 85 10 [1,4,0,0,6,2,0,7,9,0,3] [] [] t50687 = true := by
  dsimp only [t50687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86551_ok,t86552_ok,t86553_ok,t86554_ok,t86555_ok]
  decide +kernel
def t50686 : CertTree := (.dual 9997 [(526,p 0x175cb4a05a4e2d261692913c618830c2),(351,p 0x2eb92940b1c318818c2),(702,p 0xb92948b1c318818c2)] [])
theorem t50686_ok : checkTreeNode 12 85 10 [1,4,0,0,6,2,9,7,0,0,3] [] [] t50686 = true := by
  decide +kernel
def t50685 : CertTree := (.dual 9999 [(667,p 0x175cb4a0b92730939441c834618830c2),(166,p 0x175cb4a0990730839439c834618830c2),(1500,p 0x2a4a52)] [])
theorem t50685_ok : checkTreeNode 12 85 10 [1,4,0,9,6,2,0,7,0,0,3] [] [] t50685 = true := by
  decide +kernel
def t50684 : CertTree := (.branch false t86546 [(3,t86547),(6,t86548),(8,t86549),(9,t86550)])
theorem t50684_ok : checkTreeNode 12 85 10 [1,4,9,0,6,2,0,7,0,0,3] [] [] t50684 = true := by
  dsimp only [t50684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86546_ok,t86547_ok,t86548_ok,t86549_ok,t86550_ok]
  decide +kernel
def t50683 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t50683_ok : checkTreeNode 12 85 10 [1,4,0,0,6,2,0,7,0,0,3] [9] [] t50683 = true := by
  decide +kernel
def t26450 : CertTree := (.branch false t50695 [(2,t50696),(3,t50697),(6,t50698),(7,t50699),(8,t50700)])
theorem t26450_ok : checkTreeNode 12 85 9 [1,4,0,0,6,2,0,0,0,7,3] [] [] t26450 = true := by
  dsimp only [t26450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50695_ok,t50696_ok,t50697_ok,t50698_ok,t50699_ok,t50700_ok]
  decide +kernel
def t26449 : CertTree := (.branch false t50689 [(2,t50690),(3,t50691),(6,t50692),(7,t50693),(9,t50694)])
theorem t26449_ok : checkTreeNode 12 85 9 [1,4,0,0,6,2,0,0,7,0,3] [] [] t26449 = true := by
  dsimp only [t26449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50689_ok,t50690_ok,t50691_ok,t50692_ok,t50693_ok,t50694_ok]
  decide +kernel
def t26448 : CertTree := (.branch false t50683 [(2,t50684),(3,t50685),(6,t50686),(8,t50687),(9,t50688)])
theorem t26448_ok : checkTreeNode 12 85 9 [1,4,0,0,6,2,0,7,0,0,3] [] [] t26448 = true := by
  dsimp only [t26448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50683_ok,t50684_ok,t50685_ok,t50686_ok,t50687_ok,t50688_ok]
  decide +kernel
def t13107 : CertTree := (.advance 4 6 t26450)
theorem t13107_ok : checkTreeNode 12 85 8 [1,4,0,0,6,2,0,0,0,7,3] [] [] t13107 = true := by
  dsimp only [t13107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26450_ok]
  decide +kernel
def t13106 : CertTree := (.advance 4 6 t26449)
theorem t13106_ok : checkTreeNode 12 85 8 [1,4,0,0,6,2,0,0,7,0,3] [] [] t13106 = true := by
  dsimp only [t13106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26449_ok]
  decide +kernel
def t13105 : CertTree := (.advance 4 6 t26448)
theorem t13105_ok : checkTreeNode 12 85 8 [1,4,0,0,6,2,0,7,0,0,3] [] [] t13105 = true := by
  dsimp only [t13105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26448_ok]
  decide +kernel
def t13104 : CertTree := (.dual 9997 [(370,p 0x2ebae5a0e2d061682913c718838c2),(371,p 0x175d3210710830d1c318818c2),(370,p 0xbae890838d1c318818c2),(370,p 0xbae890838b1c318818c2),(371,p 0xbaa890838b1c318818c2)] [])
theorem t13104_ok : checkTreeNode 12 85 8 [1,4,0,0,6,2,7,0,0,0,3] [] [] t13104 = true := by
  decide +kernel
def t13103 : CertTree := (.dual 9999 [(833,p 0x2ebae992730839441c834618830c2),(834,p 0xba689e39cc),(833,p 0xba64210),(1667,p 0x2a4a52)] [])
theorem t13103_ok : checkTreeNode 12 85 8 [1,4,0,7,6,2,0,0,0,0,3] [] [] t13103 = true := by
  decide +kernel
def t13102 : CertTree := (.dual 9998 [(714,p 0x2ebae992730839478e41862083102),(2857,p 0x2e9a239ce)] [])
theorem t13102_ok : checkTreeNode 12 85 8 [1,4,7,0,6,2,0,0,0,0,3] [] [] t13102 = true := by
  decide +kernel
def t13101 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t13101_ok : checkTreeNode 12 85 8 [1,4,0,0,6,2,0,0,0,0,3] [7] [] t13101 = true := by
  decide +kernel
def t5778 : CertTree := (.branch false t13101 [(2,t13102),(3,t13103),(6,t13104),(7,t13105),(8,t13106),(9,t13107)])
theorem t5778_ok : checkTreeNode 12 85 7 [1,4,0,0,6,2,0,0,0,0,3] [] [] t5778 = true := by
  dsimp only [t5778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13101_ok,t13102_ok,t13103_ok,t13104_ok,t13105_ok,t13106_ok,t13107_ok]
  decide +kernel
end Pure12L85
