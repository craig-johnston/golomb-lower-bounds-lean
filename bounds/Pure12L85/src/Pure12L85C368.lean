import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t196786 : CertTree := (.conflictDup 6 8 8 11)
theorem t196786_ok : checkTreeNode 12 85 14 [1,5,4,0,8,12,7,11,3,13,2] [] [] t196786 = true := by
  decide +kernel
def t196785 : CertTree := (.conflictDup 3 5 6 9)
theorem t196785_ok : checkTreeNode 12 85 14 [1,5,4,13,8,12,7,11,3,0,2] [] [] t196785 = true := by
  decide +kernel
def t196784 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t196784_ok : checkTreeNode 12 85 14 [1,5,4,0,8,12,7,11,3,0,2] [13] [] t196784 = true := by
  decide +kernel
def t196783 : CertTree := (.conflictDup 4 6 9 11)
theorem t196783_ok : checkTreeNode 12 85 14 [1,5,4,0,8,7,12,11,3,13,2] [] [] t196783 = true := by
  decide +kernel
def t196782 : CertTree := (.conflictDup 0 4 6 8)
theorem t196782_ok : checkTreeNode 12 85 14 [1,5,4,13,8,7,12,11,3,0,2] [] [] t196782 = true := by
  decide +kernel
def t196781 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t196781_ok : checkTreeNode 12 85 14 [1,5,4,0,8,7,12,11,3,0,2] [13] [] t196781 = true := by
  decide +kernel
def t196780 : CertTree := (.conflictDup 7 9 9 11)
theorem t196780_ok : checkTreeNode 12 85 14 [1,5,4,0,7,11,8,12,3,13,2] [] [] t196780 = true := by
  decide +kernel
def t196779 : CertTree := (.conflictDup 0 4 6 9)
theorem t196779_ok : checkTreeNode 12 85 14 [1,5,4,13,7,11,8,12,3,0,2] [] [] t196779 = true := by
  decide +kernel
def t196778 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t196778_ok : checkTreeNode 12 85 14 [1,5,4,0,7,11,8,12,3,0,2] [13] [] t196778 = true := by
  decide +kernel
def t196777 : CertTree := (.conflictDup 4 6 9 11)
theorem t196777_ok : checkTreeNode 12 85 14 [1,5,4,0,7,8,12,11,3,13,2] [] [] t196777 = true := by
  decide +kernel
def t196776 : CertTree := (.conflictDup 0 4 6 8)
theorem t196776_ok : checkTreeNode 12 85 14 [1,5,4,13,7,8,12,11,3,0,2] [] [] t196776 = true := by
  decide +kernel
def t196775 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t196775_ok : checkTreeNode 12 85 14 [1,5,4,0,7,8,12,11,3,0,2] [13] [] t196775 = true := by
  decide +kernel
def t196663 : CertTree := (.conflictDup 2 4 8 11)
theorem t196663_ok : checkTreeNode 12 85 14 [1,10,7,12,9,0,5,3,13,4,2] [] [] t196663 = true := by
  decide +kernel
def t196662 : CertTree := (.conflictDup 3 5 5 8)
theorem t196662_ok : checkTreeNode 12 85 14 [1,10,7,12,9,13,5,3,0,4,2] [] [] t196662 = true := by
  decide +kernel
def t196661 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196661_ok : checkTreeNode 12 85 14 [1,10,7,12,9,0,5,3,0,4,2] [13] [] t196661 = true := by
  decide +kernel
def t196660 : CertTree := (.conflictDup 1 3 8 10)
theorem t196660_ok : checkTreeNode 12 85 14 [1,10,7,9,12,0,5,3,13,4,2] [] [] t196660 = true := by
  decide +kernel
def t196659 : CertTree := (.conflictDup 3 5 5 8)
theorem t196659_ok : checkTreeNode 12 85 14 [1,10,7,9,12,13,5,3,0,4,2] [] [] t196659 = true := by
  decide +kernel
def t196658 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196658_ok : checkTreeNode 12 85 14 [1,10,7,9,12,0,5,3,0,4,2] [13] [] t196658 = true := by
  decide +kernel
def t176745 : CertTree := (.conflictDup 7 9 9 11)
theorem t176745_ok : checkTreeNode 12 85 13 [1,5,4,0,8,0,7,11,3,12,2] [] [] t176745 = true := by
  decide +kernel
def t176744 : CertTree := (.branch false t196784 [(3,t196785),(9,t196786)])
theorem t176744_ok : checkTreeNode 12 85 13 [1,5,4,0,8,12,7,11,3,0,2] [] [] t176744 = true := by
  dsimp only [t176744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196784_ok,t196785_ok,t196786_ok]
  decide +kernel
def t176743 : CertTree := (.conflictDup 1 4 6 9)
theorem t176743_ok : checkTreeNode 12 85 13 [1,5,4,12,8,0,7,11,3,0,2] [] [] t176743 = true := by
  decide +kernel
def t176742 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t176742_ok : checkTreeNode 12 85 13 [1,5,4,0,8,0,7,11,3,0,2] [12] [] t176742 = true := by
  decide +kernel
def t176741 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t176741_ok : checkTreeNode 12 85 13 [1,5,4,0,8,11,7,0,3,12,2] [] [] t176741 = true := by
  decide +kernel
def t176740 : CertTree := (.conflictDup 4 6 6 8)
theorem t176740_ok : checkTreeNode 12 85 13 [1,5,4,0,8,11,7,12,3,0,2] [] [] t176740 = true := by
  decide +kernel
def t176739 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c420c),(1666,p 0xb5284210)] [])
theorem t176739_ok : checkTreeNode 12 85 13 [1,5,4,12,8,11,7,0,3,0,2] [] [] t176739 = true := by
  decide +kernel
def t176738 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176738_ok : checkTreeNode 12 85 13 [1,5,4,0,8,11,7,0,3,0,2] [12] [] t176738 = true := by
  decide +kernel
def t176737 : CertTree := (.conflictDup 5 7 8 10)
theorem t176737_ok : checkTreeNode 12 85 13 [1,5,4,0,11,7,8,0,3,12,2] [] [] t176737 = true := by
  decide +kernel
def t176736 : CertTree := (.conflictDup 5 7 7 9)
theorem t176736_ok : checkTreeNode 12 85 13 [1,5,4,0,11,7,8,12,3,0,2] [] [] t176736 = true := by
  decide +kernel
def t176735 : CertTree := (.dual 4 [(1,p 0x172d49264a0e)] [])
theorem t176735_ok : checkTreeNode 12 85 13 [1,5,4,12,11,7,8,0,3,0,2] [] [] t176735 = true := by
  decide +kernel
def t176734 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176734_ok : checkTreeNode 12 85 13 [1,5,4,0,11,7,8,0,3,0,2] [12] [] t176734 = true := by
  decide +kernel
def t176733 : CertTree := (.conflictDup 7 9 9 11)
theorem t176733_ok : checkTreeNode 12 85 13 [1,5,4,0,8,7,0,11,3,12,2] [] [] t176733 = true := by
  decide +kernel
def t176732 : CertTree := (.branch false t196781 [(3,t196782),(9,t196783)])
theorem t176732_ok : checkTreeNode 12 85 13 [1,5,4,0,8,7,12,11,3,0,2] [] [] t176732 = true := by
  dsimp only [t176732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196781_ok,t196782_ok,t196783_ok]
  decide +kernel
def t176731 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t176731_ok : checkTreeNode 12 85 13 [1,5,4,12,8,7,0,11,3,0,2] [] [] t176731 = true := by
  decide +kernel
def t176730 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t176730_ok : checkTreeNode 12 85 13 [1,5,4,0,8,7,0,11,3,0,2] [12] [] t176730 = true := by
  decide +kernel
def t176729 : CertTree := (.conflictDup 4 6 8 10)
theorem t176729_ok : checkTreeNode 12 85 13 [1,5,4,0,8,7,11,0,3,12,2] [] [] t176729 = true := by
  decide +kernel
def t176728 : CertTree := (.conflictDup 4 6 7 9)
theorem t176728_ok : checkTreeNode 12 85 13 [1,5,4,0,8,7,11,12,3,0,2] [] [] t176728 = true := by
  decide +kernel
def t176727 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c420c),(1666,p 0xb5284210)] [])
theorem t176727_ok : checkTreeNode 12 85 13 [1,5,4,12,8,7,11,0,3,0,2] [] [] t176727 = true := by
  decide +kernel
def t176726 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176726_ok : checkTreeNode 12 85 13 [1,5,4,0,8,7,11,0,3,0,2] [12] [] t176726 = true := by
  decide +kernel
def t176725 : CertTree := (.conflictDup 7 9 9 11)
theorem t176725_ok : checkTreeNode 12 85 13 [1,5,4,0,7,0,8,11,3,12,2] [] [] t176725 = true := by
  decide +kernel
def t176724 : CertTree := (.conflictDup 4 6 6 8)
theorem t176724_ok : checkTreeNode 12 85 13 [1,5,4,0,7,12,8,11,3,0,2] [] [] t176724 = true := by
  decide +kernel
def t176723 : CertTree := (.conflictDup 0 4 6 9)
theorem t176723_ok : checkTreeNode 12 85 13 [1,5,4,12,7,0,8,11,3,0,2] [] [] t176723 = true := by
  decide +kernel
def t176722 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t176722_ok : checkTreeNode 12 85 13 [1,5,4,0,7,0,8,11,3,0,2] [12] [] t176722 = true := by
  decide +kernel
def t176721 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t176721_ok : checkTreeNode 12 85 13 [1,5,4,0,7,11,8,0,3,12,2] [] [] t176721 = true := by
  decide +kernel
def t176720 : CertTree := (.branch false t196778 [(3,t196779),(9,t196780)])
theorem t176720_ok : checkTreeNode 12 85 13 [1,5,4,0,7,11,8,12,3,0,2] [] [] t176720 = true := by
  dsimp only [t176720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196778_ok,t196779_ok,t196780_ok]
  decide +kernel
def t176719 : CertTree := (.conflictDup 3 5 5 7)
theorem t176719_ok : checkTreeNode 12 85 13 [1,5,4,12,7,11,8,0,3,0,2] [] [] t176719 = true := by
  decide +kernel
def t176718 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176718_ok : checkTreeNode 12 85 13 [1,5,4,0,7,11,8,0,3,0,2] [12] [] t176718 = true := by
  decide +kernel
def t176717 : CertTree := (.conflictDup 7 9 9 11)
theorem t176717_ok : checkTreeNode 12 85 13 [1,5,4,0,7,8,0,11,3,12,2] [] [] t176717 = true := by
  decide +kernel
def t176716 : CertTree := (.branch false t196775 [(3,t196776),(9,t196777)])
theorem t176716_ok : checkTreeNode 12 85 13 [1,5,4,0,7,8,12,11,3,0,2] [] [] t176716 = true := by
  dsimp only [t176716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196775_ok,t196776_ok,t196777_ok]
  decide +kernel
def t176715 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t176715_ok : checkTreeNode 12 85 13 [1,5,4,12,7,8,0,11,3,0,2] [] [] t176715 = true := by
  decide +kernel
def t176714 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t176714_ok : checkTreeNode 12 85 13 [1,5,4,0,7,8,0,11,3,0,2] [12] [] t176714 = true := by
  decide +kernel
def t176713 : CertTree := (.conflictDup 4 6 8 10)
theorem t176713_ok : checkTreeNode 12 85 13 [1,5,4,0,7,8,11,0,3,12,2] [] [] t176713 = true := by
  decide +kernel
def t176712 : CertTree := (.conflictDup 4 6 7 9)
theorem t176712_ok : checkTreeNode 12 85 13 [1,5,4,0,7,8,11,12,3,0,2] [] [] t176712 = true := by
  decide +kernel
def t176711 : CertTree := (.conflictDup 3 5 5 7)
theorem t176711_ok : checkTreeNode 12 85 13 [1,5,4,12,7,8,11,0,3,0,2] [] [] t176711 = true := by
  decide +kernel
def t176710 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t176710_ok : checkTreeNode 12 85 13 [1,5,4,0,7,8,11,0,3,0,2] [12] [] t176710 = true := by
  decide +kernel
def t176588 : CertTree := (.conflictDup 1 3 7 10)
theorem t176588_ok : checkTreeNode 12 85 13 [1,10,9,0,7,0,5,3,12,4,2] [] [] t176588 = true := by
  decide +kernel
def t176587 : CertTree := (.conflictDup 0 3 5 8)
theorem t176587_ok : checkTreeNode 12 85 13 [1,10,9,0,7,12,5,3,0,4,2] [] [] t176587 = true := by
  decide +kernel
def t176586 : CertTree := (.conflictDup 1 3 3 5)
theorem t176586_ok : checkTreeNode 12 85 13 [1,10,9,12,7,0,5,3,0,4,2] [] [] t176586 = true := by
  decide +kernel
def t176585 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176585_ok : checkTreeNode 12 85 13 [1,10,9,0,7,0,5,3,0,4,2] [12] [] t176585 = true := by
  decide +kernel
def t176584 : CertTree := (.conflictDup 2 4 8 10)
theorem t176584_ok : checkTreeNode 12 85 13 [1,10,9,7,0,0,5,3,12,4,2] [] [] t176584 = true := by
  decide +kernel
def t176583 : CertTree := (.conflictDup 0 3 5 8)
theorem t176583_ok : checkTreeNode 12 85 13 [1,10,9,7,0,12,5,3,0,4,2] [] [] t176583 = true := by
  decide +kernel
def t176582 : CertTree := (.conflictDup 1 3 3 5)
theorem t176582_ok : checkTreeNode 12 85 13 [1,10,9,7,12,0,5,3,0,4,2] [] [] t176582 = true := by
  decide +kernel
def t176581 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t176581_ok : checkTreeNode 12 85 13 [1,10,9,7,0,0,5,3,0,4,2] [12] [] t176581 = true := by
  decide +kernel
def t176580 : CertTree := (.conflictDup 0 3 8 11)
theorem t176580_ok : checkTreeNode 12 85 13 [1,10,7,0,9,0,5,3,12,4,2] [] [] t176580 = true := by
  decide +kernel
def t176579 : CertTree := (.conflictDup 1 3 5 7)
theorem t176579_ok : checkTreeNode 12 85 13 [1,10,7,0,9,12,5,3,0,4,2] [] [] t176579 = true := by
  decide +kernel
def t176578 : CertTree := (.branch false t196661 [(5,t196662),(8,t196663)])
theorem t176578_ok : checkTreeNode 12 85 13 [1,10,7,12,9,0,5,3,0,4,2] [] [] t176578 = true := by
  dsimp only [t176578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196661_ok,t196662_ok,t196663_ok]
  decide +kernel
def t176577 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176577_ok : checkTreeNode 12 85 13 [1,10,7,0,9,0,5,3,0,4,2] [12] [] t176577 = true := by
  decide +kernel
def t176576 : CertTree := (.conflictDup 0 3 8 11)
theorem t176576_ok : checkTreeNode 12 85 13 [1,10,7,9,0,0,5,3,12,4,2] [] [] t176576 = true := by
  decide +kernel
def t176575 : CertTree := (.conflictDup 1 3 5 7)
theorem t176575_ok : checkTreeNode 12 85 13 [1,10,7,9,0,12,5,3,0,4,2] [] [] t176575 = true := by
  decide +kernel
def t176574 : CertTree := (.branch false t196658 [(5,t196659),(8,t196660)])
theorem t176574_ok : checkTreeNode 12 85 13 [1,10,7,9,12,0,5,3,0,4,2] [] [] t176574 = true := by
  dsimp only [t176574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196658_ok,t196659_ok,t196660_ok]
  decide +kernel
def t176573 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t176573_ok : checkTreeNode 12 85 13 [1,10,7,9,0,0,5,3,0,4,2] [12] [] t176573 = true := by
  decide +kernel
def t143520 : CertTree := (.dual 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x990838f18c5122106)] [])
theorem t143520_ok : checkTreeNode 12 85 12 [1,5,4,0,8,0,7,0,3,11,2] [] [] t143520 = true := by
  decide +kernel
def t143519 : CertTree := (.branch false t176742 [(3,t176743),(5,t176744),(9,t176745)])
theorem t143519_ok : checkTreeNode 12 85 12 [1,5,4,0,8,0,7,11,3,0,2] [] [] t143519 = true := by
  dsimp only [t143519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176742_ok,t176743_ok,t176744_ok,t176745_ok]
  decide +kernel
def t143518 : CertTree := (.branch false t176738 [(3,t176739),(7,t176740),(9,t176741)])
theorem t143518_ok : checkTreeNode 12 85 12 [1,5,4,0,8,11,7,0,3,0,2] [] [] t143518 = true := by
  dsimp only [t143518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176738_ok,t176739_ok,t176740_ok,t176741_ok]
  decide +kernel
def t143517 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t143517_ok : checkTreeNode 12 85 12 [1,5,4,11,8,0,7,0,3,0,2] [] [] t143517 = true := by
  decide +kernel
def t143516 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t143516_ok : checkTreeNode 12 85 12 [1,5,4,0,8,0,7,0,3,0,2] [11] [] t143516 = true := by
  decide +kernel
def t143515 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t143515_ok : checkTreeNode 12 85 12 [1,5,4,0,0,7,8,0,3,11,2] [] [] t143515 = true := by
  decide +kernel
def t143514 : CertTree := (.dual 5 [(1,p 0x2e5a9229481e58841842082102)] [])
theorem t143514_ok : checkTreeNode 12 85 12 [1,5,4,0,0,7,8,11,3,0,2] [] [] t143514 = true := by
  decide +kernel
def t143513 : CertTree := (.branch false t176734 [(3,t176735),(7,t176736),(9,t176737)])
theorem t143513_ok : checkTreeNode 12 85 12 [1,5,4,0,11,7,8,0,3,0,2] [] [] t143513 = true := by
  dsimp only [t143513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176734_ok,t176735_ok,t176736_ok,t176737_ok]
  decide +kernel
def t143512 : CertTree := (.conflictDup 2 4 5 7)
theorem t143512_ok : checkTreeNode 12 85 12 [1,5,4,11,0,7,8,0,3,0,2] [] [] t143512 = true := by
  decide +kernel
def t143511 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t143511_ok : checkTreeNode 12 85 12 [1,5,4,0,0,7,8,0,3,0,2] [11] [] t143511 = true := by
  decide +kernel
def t143510 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t143510_ok : checkTreeNode 12 85 12 [1,5,4,0,8,7,0,0,3,11,2] [] [] t143510 = true := by
  decide +kernel
def t143509 : CertTree := (.branch false t176730 [(3,t176731),(6,t176732),(9,t176733)])
theorem t143509_ok : checkTreeNode 12 85 12 [1,5,4,0,8,7,0,11,3,0,2] [] [] t143509 = true := by
  dsimp only [t143509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176730_ok,t176731_ok,t176732_ok,t176733_ok]
  decide +kernel
def t143508 : CertTree := (.branch false t176726 [(3,t176727),(7,t176728),(9,t176729)])
theorem t143508_ok : checkTreeNode 12 85 12 [1,5,4,0,8,7,11,0,3,0,2] [] [] t143508 = true := by
  dsimp only [t143508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176726_ok,t176727_ok,t176728_ok,t176729_ok]
  decide +kernel
def t143507 : CertTree := (.conflictDup 2 4 4 6)
theorem t143507_ok : checkTreeNode 12 85 12 [1,5,4,11,8,7,0,0,3,0,2] [] [] t143507 = true := by
  decide +kernel
def t143506 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t143506_ok : checkTreeNode 12 85 12 [1,5,4,0,8,7,0,0,3,0,2] [11] [] t143506 = true := by
  decide +kernel
def t143505 : CertTree := (.dual 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x990838f18c5122106)] [])
theorem t143505_ok : checkTreeNode 12 85 12 [1,5,4,0,7,0,8,0,3,11,2] [] [] t143505 = true := by
  decide +kernel
def t143504 : CertTree := (.branch false t176722 [(3,t176723),(5,t176724),(9,t176725)])
theorem t143504_ok : checkTreeNode 12 85 12 [1,5,4,0,7,0,8,11,3,0,2] [] [] t143504 = true := by
  dsimp only [t143504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176722_ok,t176723_ok,t176724_ok,t176725_ok]
  decide +kernel
def t143503 : CertTree := (.branch false t176718 [(3,t176719),(7,t176720),(9,t176721)])
theorem t143503_ok : checkTreeNode 12 85 12 [1,5,4,0,7,11,8,0,3,0,2] [] [] t143503 = true := by
  dsimp only [t143503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176718_ok,t176719_ok,t176720_ok,t176721_ok]
  decide +kernel
def t143502 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t143502_ok : checkTreeNode 12 85 12 [1,5,4,11,7,0,8,0,3,0,2] [] [] t143502 = true := by
  decide +kernel
def t143501 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t143501_ok : checkTreeNode 12 85 12 [1,5,4,0,7,0,8,0,3,0,2] [11] [] t143501 = true := by
  decide +kernel
def t143500 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t143500_ok : checkTreeNode 12 85 12 [1,5,4,0,7,8,0,0,3,11,2] [] [] t143500 = true := by
  decide +kernel
def t143499 : CertTree := (.branch false t176714 [(3,t176715),(6,t176716),(9,t176717)])
theorem t143499_ok : checkTreeNode 12 85 12 [1,5,4,0,7,8,0,11,3,0,2] [] [] t143499 = true := by
  dsimp only [t143499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176714_ok,t176715_ok,t176716_ok,t176717_ok]
  decide +kernel
def t143498 : CertTree := (.branch false t176710 [(3,t176711),(7,t176712),(9,t176713)])
theorem t143498_ok : checkTreeNode 12 85 12 [1,5,4,0,7,8,11,0,3,0,2] [] [] t143498 = true := by
  dsimp only [t143498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176710_ok,t176711_ok,t176712_ok,t176713_ok]
  decide +kernel
def t143497 : CertTree := (.conflictDup 2 4 4 6)
theorem t143497_ok : checkTreeNode 12 85 12 [1,5,4,11,7,8,0,0,3,0,2] [] [] t143497 = true := by
  decide +kernel
def t143496 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t143496_ok : checkTreeNode 12 85 12 [1,5,4,0,7,8,0,0,3,0,2] [11] [] t143496 = true := by
  decide +kernel
def t143363 : CertTree := (.branch false t176585 [(3,t176586),(5,t176587),(8,t176588)])
theorem t143363_ok : checkTreeNode 12 85 12 [1,10,9,0,7,0,5,3,0,4,2] [] [] t143363 = true := by
  dsimp only [t143363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176585_ok,t176586_ok,t176587_ok,t176588_ok]
  decide +kernel
def t143362 : CertTree := (.branch false t176581 [(4,t176582),(5,t176583),(8,t176584)])
theorem t143362_ok : checkTreeNode 12 85 12 [1,10,9,7,0,0,5,3,0,4,2] [] [] t143362 = true := by
  dsimp only [t143362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176581_ok,t176582_ok,t176583_ok,t176584_ok]
  decide +kernel
def t143361 : CertTree := (.conflictDup 5 8 8 11)
theorem t143361_ok : checkTreeNode 12 85 12 [1,0,7,0,10,9,5,3,11,4,2] [] [] t143361 = true := by
  decide +kernel
def t143360 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t143360_ok : checkTreeNode 12 85 12 [1,0,7,11,10,9,5,3,0,4,2] [] [] t143360 = true := by
  decide +kernel
def t143359 : CertTree := (.conflictDup 0 3 4 6)
theorem t143359_ok : checkTreeNode 12 85 12 [1,11,7,0,10,9,5,3,0,4,2] [] [] t143359 = true := by
  decide +kernel
def t143358 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t143358_ok : checkTreeNode 12 85 12 [1,0,7,0,10,9,5,3,0,4,2] [11] [] t143358 = true := by
  decide +kernel
def t143357 : CertTree := (.conflictDup 5 7 8 10)
theorem t143357_ok : checkTreeNode 12 85 12 [1,0,7,0,9,10,5,3,11,4,2] [] [] t143357 = true := by
  decide +kernel
def t143356 : CertTree := (.conflictDup 2 4 5 8)
theorem t143356_ok : checkTreeNode 12 85 12 [1,0,7,11,9,10,5,3,0,4,2] [] [] t143356 = true := by
  decide +kernel
def t143355 : CertTree := (.conflictDup 1 3 5 8)
theorem t143355_ok : checkTreeNode 12 85 12 [1,11,7,0,9,10,5,3,0,4,2] [] [] t143355 = true := by
  decide +kernel
def t143354 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t143354_ok : checkTreeNode 12 85 12 [1,0,7,0,9,10,5,3,0,4,2] [11] [] t143354 = true := by
  decide +kernel
def t143353 : CertTree := (.conflictDup 2 4 8 11)
theorem t143353_ok : checkTreeNode 12 85 12 [1,0,7,10,9,0,5,3,11,4,2] [] [] t143353 = true := by
  decide +kernel
def t143352 : CertTree := (.conflictDup 3 5 5 8)
theorem t143352_ok : checkTreeNode 12 85 12 [1,0,7,10,9,11,5,3,0,4,2] [] [] t143352 = true := by
  decide +kernel
def t143351 : CertTree := (.conflictDup 0 3 3 5)
theorem t143351_ok : checkTreeNode 12 85 12 [1,11,7,10,9,0,5,3,0,4,2] [] [] t143351 = true := by
  decide +kernel
def t143350 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143350_ok : checkTreeNode 12 85 12 [1,0,7,10,9,0,5,3,0,4,2] [11] [] t143350 = true := by
  decide +kernel
def t143349 : CertTree := (.branch false t176577 [(3,t176578),(5,t176579),(8,t176580)])
theorem t143349_ok : checkTreeNode 12 85 12 [1,10,7,0,9,0,5,3,0,4,2] [] [] t143349 = true := by
  dsimp only [t143349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176577_ok,t176578_ok,t176579_ok,t176580_ok]
  decide +kernel
def t143348 : CertTree := (.conflictDup 5 7 8 10)
theorem t143348_ok : checkTreeNode 12 85 12 [1,0,7,9,0,10,5,3,11,4,2] [] [] t143348 = true := by
  decide +kernel
def t143347 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882)] [])
theorem t143347_ok : checkTreeNode 12 85 12 [1,0,7,9,11,10,5,3,0,4,2] [] [] t143347 = true := by
  decide +kernel
def t143346 : CertTree := (.conflictDup 1 3 5 8)
theorem t143346_ok : checkTreeNode 12 85 12 [1,11,7,9,0,10,5,3,0,4,2] [] [] t143346 = true := by
  decide +kernel
def t143345 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t143345_ok : checkTreeNode 12 85 12 [1,0,7,9,0,10,5,3,0,4,2] [11] [] t143345 = true := by
  decide +kernel
def t143344 : CertTree := (.conflictDup 3 5 6 9)
theorem t143344_ok : checkTreeNode 12 85 12 [1,0,7,9,10,0,5,3,11,4,2] [] [] t143344 = true := by
  decide +kernel
def t143343 : CertTree := (.conflictDup 3 5 5 8)
theorem t143343_ok : checkTreeNode 12 85 12 [1,0,7,9,10,11,5,3,0,4,2] [] [] t143343 = true := by
  decide +kernel
def t143342 : CertTree := (.conflictDup 0 3 3 5)
theorem t143342_ok : checkTreeNode 12 85 12 [1,11,7,9,10,0,5,3,0,4,2] [] [] t143342 = true := by
  decide +kernel
def t143341 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t143341_ok : checkTreeNode 12 85 12 [1,0,7,9,10,0,5,3,0,4,2] [11] [] t143341 = true := by
  decide +kernel
def t143340 : CertTree := (.branch false t176573 [(4,t176574),(5,t176575),(8,t176576)])
theorem t143340_ok : checkTreeNode 12 85 12 [1,10,7,9,0,0,5,3,0,4,2] [] [] t143340 = true := by
  dsimp only [t143340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176573_ok,t176574_ok,t176575_ok,t176576_ok]
  decide +kernel
def t104337 : CertTree := (.branch false t143516 [(3,t143517),(5,t143518),(7,t143519),(9,t143520)])
theorem t104337_ok : checkTreeNode 12 85 11 [1,5,4,0,8,0,7,0,3,0,2] [] [] t104337 = true := by
  dsimp only [t104337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143516_ok,t143517_ok,t143518_ok,t143519_ok,t143520_ok]
  decide +kernel
def t104336 : CertTree := (.branch false t143511 [(3,t143512),(4,t143513),(7,t143514),(9,t143515)])
theorem t104336_ok : checkTreeNode 12 85 11 [1,5,4,0,0,7,8,0,3,0,2] [] [] t104336 = true := by
  dsimp only [t104336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143511_ok,t143512_ok,t143513_ok,t143514_ok,t143515_ok]
  decide +kernel
def t104335 : CertTree := (.branch false t143506 [(3,t143507),(6,t143508),(7,t143509),(9,t143510)])
theorem t104335_ok : checkTreeNode 12 85 11 [1,5,4,0,8,7,0,0,3,0,2] [] [] t104335 = true := by
  dsimp only [t104335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143506_ok,t143507_ok,t143508_ok,t143509_ok,t143510_ok]
  decide +kernel
def t104334 : CertTree := (.branch false t143501 [(3,t143502),(5,t143503),(7,t143504),(9,t143505)])
theorem t104334_ok : checkTreeNode 12 85 11 [1,5,4,0,7,0,8,0,3,0,2] [] [] t104334 = true := by
  dsimp only [t104334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143501_ok,t143502_ok,t143503_ok,t143504_ok,t143505_ok]
  decide +kernel
def t104333 : CertTree := (.branch false t143496 [(3,t143497),(6,t143498),(7,t143499),(9,t143500)])
theorem t104333_ok : checkTreeNode 12 85 11 [1,5,4,0,7,8,0,0,3,0,2] [] [] t104333 = true := by
  dsimp only [t104333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143496_ok,t143497_ok,t143498_ok,t143499_ok,t143500_ok]
  decide +kernel
def t104061 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t104061_ok : checkTreeNode 12 85 11 [1,0,9,0,7,0,5,3,10,4,2] [] [] t104061 = true := by
  decide +kernel
def t104060 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d261292911c83162882)] [])
theorem t104060_ok : checkTreeNode 12 85 11 [1,0,9,0,7,10,5,3,0,4,2] [] [] t104060 = true := by
  decide +kernel
def t104059 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418818c3162882),(527,p 0x2e5a502d2722418a1cc4162082)] [])
theorem t104059_ok : checkTreeNode 12 85 11 [1,0,9,10,7,0,5,3,0,4,2] [] [] t104059 = true := by
  decide +kernel
def t104058 : CertTree := (.advance 0 2 t143363)
theorem t104058_ok : checkTreeNode 12 85 11 [1,10,9,0,7,0,5,3,0,4,2] [] [] t104058 = true := by
  dsimp only [t104058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143363_ok]
  decide +kernel
def t104057 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t104057_ok : checkTreeNode 12 85 11 [1,0,9,0,7,0,5,3,0,4,2] [10] [] t104057 = true := by
  decide +kernel
def t104056 : CertTree := (.conflictDup 2 4 8 11)
theorem t104056_ok : checkTreeNode 12 85 11 [1,0,9,7,0,0,5,3,10,4,2] [] [] t104056 = true := by
  decide +kernel
def t104055 : CertTree := (.dual 12 [(1,p 0x5cb4a05a4e2d2622414818a3162882)] [])
theorem t104055_ok : checkTreeNode 12 85 11 [1,0,9,7,0,10,5,3,0,4,2] [] [] t104055 = true := by
  decide +kernel
def t104054 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418818c3162882),(527,p 0x2e5a502d2722418a1cc4162082)] [])
theorem t104054_ok : checkTreeNode 12 85 11 [1,0,9,7,10,0,5,3,0,4,2] [] [] t104054 = true := by
  decide +kernel
def t104053 : CertTree := (.advance 0 2 t143362)
theorem t104053_ok : checkTreeNode 12 85 11 [1,10,9,7,0,0,5,3,0,4,2] [] [] t104053 = true := by
  dsimp only [t104053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143362_ok]
  decide +kernel
def t104052 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t104052_ok : checkTreeNode 12 85 11 [1,0,9,7,0,0,5,3,0,4,2] [10] [] t104052 = true := by
  decide +kernel
def t104051 : CertTree := (.conflictDup 5 7 8 10)
theorem t104051_ok : checkTreeNode 12 85 11 [1,0,7,0,0,9,5,3,10,4,2] [] [] t104051 = true := by
  decide +kernel
def t104050 : CertTree := (.branch false t143358 [(1,t143359),(3,t143360),(8,t143361)])
theorem t104050_ok : checkTreeNode 12 85 11 [1,0,7,0,10,9,5,3,0,4,2] [] [] t104050 = true := by
  dsimp only [t104050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143358_ok,t143359_ok,t143360_ok,t143361_ok]
  decide +kernel
def t104049 : CertTree := (.conflictDup 2 4 5 8)
theorem t104049_ok : checkTreeNode 12 85 11 [1,0,7,10,0,9,5,3,0,4,2] [] [] t104049 = true := by
  decide +kernel
def t104048 : CertTree := (.conflictDup 1 3 5 8)
theorem t104048_ok : checkTreeNode 12 85 11 [1,10,7,0,0,9,5,3,0,4,2] [] [] t104048 = true := by
  decide +kernel
def t104047 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t104047_ok : checkTreeNode 12 85 11 [1,0,7,0,0,9,5,3,0,4,2] [10] [] t104047 = true := by
  decide +kernel
def t104046 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t104046_ok : checkTreeNode 12 85 11 [1,0,7,0,9,0,5,3,10,4,2] [] [] t104046 = true := by
  decide +kernel
def t104045 : CertTree := (.branch false t143354 [(1,t143355),(3,t143356),(8,t143357)])
theorem t104045_ok : checkTreeNode 12 85 11 [1,0,7,0,9,10,5,3,0,4,2] [] [] t104045 = true := by
  dsimp only [t104045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143354_ok,t143355_ok,t143356_ok,t143357_ok]
  decide +kernel
def t104044 : CertTree := (.branch false t143350 [(1,t143351),(5,t143352),(8,t143353)])
theorem t104044_ok : checkTreeNode 12 85 11 [1,0,7,10,9,0,5,3,0,4,2] [] [] t104044 = true := by
  dsimp only [t104044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143350_ok,t143351_ok,t143352_ok,t143353_ok]
  decide +kernel
def t104043 : CertTree := (.advance 0 2 t143349)
theorem t104043_ok : checkTreeNode 12 85 11 [1,10,7,0,9,0,5,3,0,4,2] [] [] t104043 = true := by
  dsimp only [t104043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143349_ok]
  decide +kernel
def t104042 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t104042_ok : checkTreeNode 12 85 11 [1,0,7,0,9,0,5,3,0,4,2] [10] [] t104042 = true := by
  decide +kernel
def t104041 : CertTree := (.conflictDup 2 4 8 11)
theorem t104041_ok : checkTreeNode 12 85 11 [1,0,7,9,0,0,5,3,10,4,2] [] [] t104041 = true := by
  decide +kernel
def t104040 : CertTree := (.branch false t143345 [(1,t143346),(4,t143347),(8,t143348)])
theorem t104040_ok : checkTreeNode 12 85 11 [1,0,7,9,0,10,5,3,0,4,2] [] [] t104040 = true := by
  dsimp only [t104040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143345_ok,t143346_ok,t143347_ok,t143348_ok]
  decide +kernel
def t104039 : CertTree := (.branch false t143341 [(1,t143342),(5,t143343),(8,t143344)])
theorem t104039_ok : checkTreeNode 12 85 11 [1,0,7,9,10,0,5,3,0,4,2] [] [] t104039 = true := by
  dsimp only [t104039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143341_ok,t143342_ok,t143343_ok,t143344_ok]
  decide +kernel
def t104038 : CertTree := (.advance 0 2 t143340)
theorem t104038_ok : checkTreeNode 12 85 11 [1,10,7,9,0,0,5,3,0,4,2] [] [] t104038 = true := by
  dsimp only [t104038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143340_ok]
  decide +kernel
def t104037 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t104037_ok : checkTreeNode 12 85 11 [1,0,7,9,0,0,5,3,0,4,2] [10] [] t104037 = true := by
  decide +kernel
def t66441 : CertTree := (.advance 0 3 t104337)
theorem t66441_ok : checkTreeNode 12 85 10 [1,5,4,0,8,0,7,0,3,0,2] [] [] t66441 = true := by
  dsimp only [t66441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104337_ok]
  decide +kernel
def t66440 : CertTree := (.advance 0 3 t104336)
theorem t66440_ok : checkTreeNode 12 85 10 [1,5,4,0,0,7,8,0,3,0,2] [] [] t66440 = true := by
  dsimp only [t66440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104336_ok]
  decide +kernel
def t66439 : CertTree := (.advance 0 3 t104335)
theorem t66439_ok : checkTreeNode 12 85 10 [1,5,4,0,8,7,0,0,3,0,2] [] [] t66439 = true := by
  dsimp only [t66439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104335_ok]
  decide +kernel
def t66438 : CertTree := (.advance 0 3 t104334)
theorem t66438_ok : checkTreeNode 12 85 10 [1,5,4,0,7,0,8,0,3,0,2] [] [] t66438 = true := by
  dsimp only [t66438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104334_ok]
  decide +kernel
def t66437 : CertTree := (.advance 0 3 t104333)
theorem t66437_ok : checkTreeNode 12 85 10 [1,5,4,0,7,8,0,0,3,0,2] [] [] t66437 = true := by
  dsimp only [t66437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104333_ok]
  decide +kernel
def t66132 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t66132_ok : checkTreeNode 12 85 10 [1,0,0,0,7,0,5,3,9,4,2] [] [] t66132 = true := by
  decide +kernel
def t66131 : CertTree := (.dual 9998 [(769,p 0xb96940b49c5a4c2525226962882),(769,p 0x1238a1082),(385,p 0x38a1082),(769,p 0xa1082)] [])
theorem t66131_ok : checkTreeNode 12 85 10 [1,0,0,0,7,9,5,3,0,4,2] [] [] t66131 = true := by
  decide +kernel
def t66130 : CertTree := (.dual 10003 [(526,p 0xb96940b49c99062883106962882),(527,p 0xb96940b49c89062873105962882)] [])
theorem t66130_ok : checkTreeNode 12 85 10 [1,0,0,9,7,0,5,3,0,4,2] [] [] t66130 = true := by
  decide +kernel
def t66129 : CertTree := (.branch false t104057 [(1,t104058),(3,t104059),(5,t104060),(8,t104061)])
theorem t66129_ok : checkTreeNode 12 85 10 [1,0,9,0,7,0,5,3,0,4,2] [] [] t66129 = true := by
  dsimp only [t66129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104057_ok,t104058_ok,t104059_ok,t104060_ok,t104061_ok]
  decide +kernel
def t66128 : CertTree := (.dual 9 [(1,p 0xb96940b49c890628d2c418820c2),(2,p 0x18c61218c6)] [])
theorem t66128_ok : checkTreeNode 12 85 10 [1,9,0,0,7,0,5,3,0,4,2] [] [] t66128 = true := by
  decide +kernel
def t66127 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t66127_ok : checkTreeNode 12 85 10 [1,0,0,0,7,0,5,3,0,4,2] [9] [] t66127 = true := by
  decide +kernel
def t66126 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t66126_ok : checkTreeNode 12 85 10 [1,0,0,7,0,0,5,3,9,4,2] [] [] t66126 = true := by
  decide +kernel
def t66125 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t66125_ok : checkTreeNode 12 85 10 [1,0,0,7,0,9,5,3,0,4,2] [] [] t66125 = true := by
  decide +kernel
def t66124 : CertTree := (.dual 10003 [(526,p 0xb96940b49c99062883106962882),(527,p 0xb96940b49c89062873105962882)] [])
theorem t66124_ok : checkTreeNode 12 85 10 [1,0,0,7,9,0,5,3,0,4,2] [] [] t66124 = true := by
  decide +kernel
def t66123 : CertTree := (.branch false t104052 [(1,t104053),(4,t104054),(5,t104055),(8,t104056)])
theorem t66123_ok : checkTreeNode 12 85 10 [1,0,9,7,0,0,5,3,0,4,2] [] [] t66123 = true := by
  dsimp only [t66123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104052_ok,t104053_ok,t104054_ok,t104055_ok,t104056_ok]
  decide +kernel
def t66122 : CertTree := (.dual 9 [(1,p 0xb96940b49c8a231482c418820c2),(2,p 0x34529418c6)] [])
theorem t66122_ok : checkTreeNode 12 85 10 [1,9,0,7,0,0,5,3,0,4,2] [] [] t66122 = true := by
  decide +kernel
def t66121 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t66121_ok : checkTreeNode 12 85 10 [1,0,0,7,0,0,5,3,0,4,2] [9] [] t66121 = true := by
  decide +kernel
def t66120 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t66120_ok : checkTreeNode 12 85 10 [1,0,7,0,0,0,5,3,9,4,2] [] [] t66120 = true := by
  decide +kernel
def t66119 : CertTree := (.branch false t104047 [(1,t104048),(3,t104049),(4,t104050),(8,t104051)])
theorem t66119_ok : checkTreeNode 12 85 10 [1,0,7,0,0,9,5,3,0,4,2] [] [] t66119 = true := by
  dsimp only [t66119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104047_ok,t104048_ok,t104049_ok,t104050_ok,t104051_ok]
  decide +kernel
def t66118 : CertTree := (.branch false t104042 [(1,t104043),(3,t104044),(5,t104045),(8,t104046)])
theorem t66118_ok : checkTreeNode 12 85 10 [1,0,7,0,9,0,5,3,0,4,2] [] [] t66118 = true := by
  dsimp only [t66118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104042_ok,t104043_ok,t104044_ok,t104045_ok,t104046_ok]
  decide +kernel
def t66117 : CertTree := (.branch false t104037 [(1,t104038),(4,t104039),(5,t104040),(8,t104041)])
theorem t66117_ok : checkTreeNode 12 85 10 [1,0,7,9,0,0,5,3,0,4,2] [] [] t66117 = true := by
  dsimp only [t66117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104037_ok,t104038_ok,t104039_ok,t104040_ok,t104041_ok]
  decide +kernel
def t66116 : CertTree := (.dual 9 [(1,p 0xb96940b49c8a258a41842082102),(3,p 0x6962108)] [])
theorem t66116_ok : checkTreeNode 12 85 10 [1,9,7,0,0,0,5,3,0,4,2] [] [] t66116 = true := by
  decide +kernel
def t66115 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t66115_ok : checkTreeNode 12 85 10 [1,0,7,0,0,0,5,3,0,4,2] [9] [] t66115 = true := by
  decide +kernel
def t35687 : CertTree := (.conflictDup 0 3 9 11)
theorem t35687_ok : checkTreeNode 12 85 9 [1,5,4,0,0,0,7,0,3,8,2] [] [] t35687 = true := by
  decide +kernel
def t35686 : CertTree := (.dual 9998 [(588,p 0x172d4916a40a51c9a268a41852082902),(588,p 0xb96a48b52099e58a41842082102),(1177,p 0xb5286962108),(588,p 0x1a294a)] [])
theorem t35686_ok : checkTreeNode 12 85 9 [1,5,4,0,0,0,7,8,3,0,2] [] [] t35686 = true := by
  decide +kernel
def t35685 : CertTree := (.dual 10001 [(833,p 0x172d49264a0e21061e58841842082102),(834,p 0xb96a49325071e58841842082102),(833,p 0x2e5a924c841c6922106),(1667,p 0x294a)] [])
theorem t35685_ok : checkTreeNode 12 85 9 [1,5,4,0,0,8,7,0,3,0,2] [] [] t35685 = true := by
  decide +kernel
def t35684 : CertTree := (.advance 1 3 t66441)
theorem t35684_ok : checkTreeNode 12 85 9 [1,5,4,0,8,0,7,0,3,0,2] [] [] t35684 = true := by
  dsimp only [t35684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66441_ok]
  decide +kernel
def t35683 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t35683_ok : checkTreeNode 12 85 9 [1,5,4,8,0,0,7,0,3,0,2] [] [] t35683 = true := by
  decide +kernel
def t35682 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t35682_ok : checkTreeNode 12 85 9 [1,5,4,0,0,0,7,0,3,0,2] [8] [] t35682 = true := by
  decide +kernel
def t35681 : CertTree := (.conflictDup 0 3 9 11)
theorem t35681_ok : checkTreeNode 12 85 9 [1,5,4,0,0,7,0,0,3,8,2] [] [] t35681 = true := by
  decide +kernel
def t35680 : CertTree := (.dual 10002 [(833,p 0x172d4916a41324e61e68a41842082102),(834,p 0x172d4916a41320e61a58841842082102),(2500,p 0x294a)] [])
theorem t35680_ok : checkTreeNode 12 85 9 [1,5,4,0,0,7,0,8,3,0,2] [] [] t35680 = true := by
  decide +kernel
def t35679 : CertTree := (.advance 1 3 t66440)
theorem t35679_ok : checkTreeNode 12 85 9 [1,5,4,0,0,7,8,0,3,0,2] [] [] t35679 = true := by
  dsimp only [t35679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66440_ok]
  decide +kernel
def t35678 : CertTree := (.advance 1 3 t66439)
theorem t35678_ok : checkTreeNode 12 85 9 [1,5,4,0,8,7,0,0,3,0,2] [] [] t35678 = true := by
  dsimp only [t35678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66439_ok]
  decide +kernel
def t35677 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t35677_ok : checkTreeNode 12 85 9 [1,5,4,8,0,7,0,0,3,0,2] [] [] t35677 = true := by
  decide +kernel
def t35676 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t35676_ok : checkTreeNode 12 85 9 [1,5,4,0,0,7,0,0,3,0,2] [8] [] t35676 = true := by
  decide +kernel
def t35675 : CertTree := (.conflictDup 0 3 9 11)
theorem t35675_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,0,0,3,8,2] [] [] t35675 = true := by
  decide +kernel
def t35674 : CertTree := (.dual 9 [(1,p 0x172d4916a41344731468a41852082902),(3,p 0x294a1e318c)] [])
theorem t35674_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,0,8,3,0,2] [] [] t35674 = true := by
  decide +kernel
def t35673 : CertTree := (.advance 1 3 t66438)
theorem t35673_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,8,0,3,0,2] [] [] t35673 = true := by
  dsimp only [t35673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66438_ok]
  decide +kernel
def t35672 : CertTree := (.advance 1 3 t66437)
theorem t35672_ok : checkTreeNode 12 85 9 [1,5,4,0,7,8,0,0,3,0,2] [] [] t35672 = true := by
  dsimp only [t35672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66437_ok]
  decide +kernel
def t35671 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t35671_ok : checkTreeNode 12 85 9 [1,5,4,8,7,0,0,0,3,0,2] [] [] t35671 = true := by
  decide +kernel
def t35670 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t35670_ok : checkTreeNode 12 85 9 [1,5,4,0,7,0,0,0,3,0,2] [8] [] t35670 = true := by
  decide +kernel
def t35495 : CertTree := (.branch false t66127 [(1,t66128),(2,t66129),(3,t66130),(5,t66131),(8,t66132)])
theorem t35495_ok : checkTreeNode 12 85 9 [1,0,0,0,7,0,5,3,0,4,2] [] [] t35495 = true := by
  dsimp only [t35495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66127_ok,t66128_ok,t66129_ok,t66130_ok,t66131_ok,t66132_ok]
  decide +kernel
def t35494 : CertTree := (.branch false t66121 [(1,t66122),(2,t66123),(4,t66124),(5,t66125),(8,t66126)])
theorem t35494_ok : checkTreeNode 12 85 9 [1,0,0,7,0,0,5,3,0,4,2] [] [] t35494 = true := by
  dsimp only [t35494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66121_ok,t66122_ok,t66123_ok,t66124_ok,t66125_ok,t66126_ok]
  decide +kernel
def t35493 : CertTree := (.branch false t66115 [(1,t66116),(3,t66117),(4,t66118),(5,t66119),(8,t66120)])
theorem t35493_ok : checkTreeNode 12 85 9 [1,0,7,0,0,0,5,3,0,4,2] [] [] t35493 = true := by
  dsimp only [t35493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66115_ok,t66116_ok,t66117_ok,t66118_ok,t66119_ok,t66120_ok]
  decide +kernel
def t18009 : CertTree := (.conflictDup 1 3 9 11)
theorem t18009_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,0,0,3,7,2] [] [] t18009 = true := by
  decide +kernel
def t18008 : CertTree := (.conflictDup 0 3 7 9)
theorem t18008_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,0,7,3,0,2] [] [] t18008 = true := by
  decide +kernel
def t18007 : CertTree := (.branch false t35682 [(3,t35683),(4,t35684),(5,t35685),(7,t35686),(9,t35687)])
theorem t18007_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,7,0,3,0,2] [] [] t18007 = true := by
  dsimp only [t18007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35682_ok,t35683_ok,t35684_ok,t35685_ok,t35686_ok,t35687_ok]
  decide +kernel
def t18006 : CertTree := (.branch false t35676 [(3,t35677),(4,t35678),(6,t35679),(7,t35680),(9,t35681)])
theorem t18006_ok : checkTreeNode 12 85 8 [1,5,4,0,0,7,0,0,3,0,2] [] [] t18006 = true := by
  dsimp only [t18006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35676_ok,t35677_ok,t35678_ok,t35679_ok,t35680_ok,t35681_ok]
  decide +kernel
def t18005 : CertTree := (.branch false t35670 [(3,t35671),(5,t35672),(6,t35673),(7,t35674),(9,t35675)])
theorem t18005_ok : checkTreeNode 12 85 8 [1,5,4,0,7,0,0,0,3,0,2] [] [] t18005 = true := by
  dsimp only [t18005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35670_ok,t35671_ok,t35672_ok,t35673_ok,t35674_ok,t35675_ok]
  decide +kernel
def t18004 : CertTree := (.dual 10002 [(556,p 0x2e5a925d34cf18a40c51852882942),(1111,p 0x5cb5249a679a2948),(555,p 0x5cb5248a279a2948)] [])
theorem t18004_ok : checkTreeNode 12 85 8 [1,5,4,7,0,0,0,0,3,0,2] [] [] t18004 = true := by
  decide +kernel
def t18003 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a278c41852082902),(1,p 0x5cb524ba689e68a41842082102),(2,p 0x5cb524ba289e68841842082102),(3,p 0x5cb5248a279a2908),(1,p 0xb52889e6962108)] [])
theorem t18003_ok : checkTreeNode 12 85 8 [1,5,4,0,0,0,0,0,3,0,2] [7] [] t18003 = true := by
  decide +kernel
def t17960 : CertTree := (.dual 48 [(2,p 0x2689e6962882),(1,p 0x2279a5922082),(2,p 0x2279a4922082),(3,p 0x1e69638e1882),(1,p 0x34b10840a1082)] [])
theorem t17960_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,5,3,7,4,2] [] [] t17960 = true := by
  decide +kernel
def t17959 : CertTree := (.dual 10000 [(455,p 0x172d2816938a49889e6922082),(454,p 0x172d2816938a49889e5922082),(2273,p 0x59238a1082)] [])
theorem t17959_ok : checkTreeNode 12 85 8 [1,0,0,0,0,7,5,3,0,4,2] [] [] t17959 = true := by
  decide +kernel
def t17958 : CertTree := (.advance 6 8 t35495)
theorem t17958_ok : checkTreeNode 12 85 8 [1,0,0,0,7,0,5,3,0,4,2] [] [] t17958 = true := by
  dsimp only [t17958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35495_ok]
  decide +kernel
def t17957 : CertTree := (.advance 6 8 t35494)
theorem t17957_ok : checkTreeNode 12 85 8 [1,0,0,7,0,0,5,3,0,4,2] [] [] t17957 = true := by
  dsimp only [t17957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35494_ok]
  decide +kernel
def t17956 : CertTree := (.advance 6 8 t35493)
theorem t17956_ok : checkTreeNode 12 85 8 [1,0,7,0,0,0,5,3,0,4,2] [] [] t17956 = true := by
  dsimp only [t17956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35493_ok]
  decide +kernel
def t17955 : CertTree := (.conflictDup 0 2 6 8)
theorem t17955_ok : checkTreeNode 12 85 8 [1,7,0,0,0,0,5,3,0,4,2] [] [] t17955 = true := by
  decide +kernel
def t17954 : CertTree := (.dual 48 [(2,p 0x2e5a502d272689e6962882),(1,p 0x2e5a5025272279a5922082),(2,p 0x172d282279a4922082),(3,p 0x2d291e69638e1882),(1,p 0x34b10840a1082)] [])
theorem t17954_ok : checkTreeNode 12 85 8 [1,0,0,0,0,0,5,3,0,4,2] [7] [] t17954 = true := by
  decide +kernel
def t8424 : CertTree := (.branch false t18003 [(3,t18004),(4,t18005),(5,t18006),(6,t18007),(7,t18008),(9,t18009)])
theorem t8424_ok : checkTreeNode 12 85 7 [1,5,4,0,0,0,0,0,3,0,2] [] [] t8424 = true := by
  dsimp only [t8424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18003_ok,t18004_ok,t18005_ok,t18006_ok,t18007_ok,t18008_ok,t18009_ok]
  decide +kernel
def t8415 : CertTree := (.branch false t17954 [(1,t17955),(2,t17956),(3,t17957),(4,t17958),(5,t17959),(8,t17960)])
theorem t8415_ok : checkTreeNode 12 85 7 [1,0,0,0,0,0,5,3,0,4,2] [] [] t8415 = true := by
  dsimp only [t8415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17954_ok,t17955_ok,t17956_ok,t17957_ok,t17958_ok,t17959_ok,t17960_ok]
  decide +kernel
def t3184 : CertTree := (.dual 10003 [(352,p 0x5cb524bae99e39481ca3162882),(351,p 0x5cb524ba689e314818a3122082),(469,p 0x5cb524ba689e314814a3122082),(117,p 0x5cb5249a279a294814a3122082),(391,p 0xb96a4913cf14a50e1882),(78,p 0x1729491e318c)] [])
theorem t3184_ok : checkTreeNode 12 85 6 [1,0,4,5,0,0,0,0,3,0,2] [] [] t3184 = true := by
  decide +kernel
def t3183 : CertTree := (.advance 0 2 t8424)
theorem t3183_ok : checkTreeNode 12 85 6 [1,5,4,0,0,0,0,0,3,0,2] [] [] t3183 = true := by
  dsimp only [t3183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8424_ok]
  decide +kernel
def t3182 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f1883162882),(1,p 0xb96a4974d13cd1483122082),(2,p 0xb96a4974513cd1083122082),(3,p 0x2e5a924513cd14840e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t3182_ok : checkTreeNode 12 85 6 [1,0,4,0,0,0,0,0,3,0,2] [5] [] t3182 = true := by
  decide +kernel
def t3180 : CertTree := (.dual 48 [(2,p 0xba689e6962882),(1,p 0x9a279a5922082),(2,p 0x8a279a4922082),(3,p 0x89e69638e1882),(1,p 0xf34b10840a1082)] [])
theorem t3180_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,3,5,4,2] [] [] t3180 = true := by
  decide +kernel
def t3179 : CertTree := (.advance 9 11 t8415)
theorem t3179_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,5,3,0,4,2] [] [] t3179 = true := by
  dsimp only [t3179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8415_ok]
  decide +kernel
end Pure12L85
