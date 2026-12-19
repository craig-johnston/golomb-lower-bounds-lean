import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t180508 : CertTree := (.conflictDup 4 7 8 11)
theorem t180508_ok : checkTreeNode 12 85 13 [2,1,0,10,6,9,8,5,12,7,4] [] [] t180508 = true := by
  decide +kernel
def t180507 : CertTree := (.conflictDup 1 3 6 8)
theorem t180507_ok : checkTreeNode 12 85 13 [2,1,12,10,6,9,8,5,0,7,4] [] [] t180507 = true := by
  decide +kernel
def t180506 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180506_ok : checkTreeNode 12 85 13 [2,1,0,10,6,9,8,5,0,7,4] [12] [] t180506 = true := by
  decide +kernel
def t149062 : CertTree := (.branch false t180506 [(2,t180507),(8,t180508)])
theorem t149062_ok : checkTreeNode 12 85 12 [2,1,0,10,6,9,8,5,0,7,4] [] [] t149062 = true := by
  dsimp only [t149062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180506_ok,t180507_ok,t180508_ok]
  decide +kernel
def t149061 : CertTree := (.conflictDup 3 5 6 8)
theorem t149061_ok : checkTreeNode 12 85 12 [2,1,0,10,6,7,11,5,9,8,4] [] [] t149061 = true := by
  decide +kernel
def t149060 : CertTree := (.conflictDup 1 3 9 11)
theorem t149060_ok : checkTreeNode 12 85 12 [2,1,11,10,6,7,0,5,9,8,4] [] [] t149060 = true := by
  decide +kernel
def t149059 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149059_ok : checkTreeNode 12 85 12 [2,1,0,10,6,7,0,5,9,8,4] [11] [] t149059 = true := by
  decide +kernel
def t149058 : CertTree := (.conflictDup 5 7 8 11)
theorem t149058_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,11,5,9,8,4] [] [] t149058 = true := by
  decide +kernel
def t149057 : CertTree := (.conflictDup 1 3 9 11)
theorem t149057_ok : checkTreeNode 12 85 12 [2,1,11,7,6,10,0,5,9,8,4] [] [] t149057 = true := by
  decide +kernel
def t149056 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t149056_ok : checkTreeNode 12 85 12 [2,1,0,7,6,10,0,5,9,8,4] [11] [] t149056 = true := by
  decide +kernel
def t109699 : CertTree := (.conflictDup 5 7 8 10)
theorem t109699_ok : checkTreeNode 12 85 11 [2,1,0,0,6,9,8,5,10,7,4] [] [] t109699 = true := by
  decide +kernel
def t109698 : CertTree := (.advance 9 11 t149062)
theorem t109698_ok : checkTreeNode 12 85 11 [2,1,0,10,6,9,8,5,0,7,4] [] [] t109698 = true := by
  dsimp only [t109698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149062_ok]
  decide +kernel
def t109697 : CertTree := (.conflictDup 1 3 9 11)
theorem t109697_ok : checkTreeNode 12 85 11 [2,1,10,0,6,9,8,5,0,7,4] [] [] t109697 = true := by
  decide +kernel
def t109696 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t109696_ok : checkTreeNode 12 85 11 [2,1,0,0,6,9,8,5,0,7,4] [10] [] t109696 = true := by
  decide +kernel
def t109695 : CertTree := (.conflictDup 3 5 7 9)
theorem t109695_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,0,5,10,7,4] [] [] t109695 = true := by
  decide +kernel
def t109694 : CertTree := (.conflictDup 3 5 6 8)
theorem t109694_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,10,5,0,7,4] [] [] t109694 = true := by
  decide +kernel
def t109693 : CertTree := (.conflictDup 1 3 9 11)
theorem t109693_ok : checkTreeNode 12 85 11 [2,1,10,9,6,8,0,5,0,7,4] [] [] t109693 = true := by
  decide +kernel
def t109692 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109692_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,0,5,0,7,4] [10] [] t109692 = true := by
  decide +kernel
def t109691 : CertTree := (.conflictDup 4 6 7 9)
theorem t109691_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,0,5,10,7,4] [] [] t109691 = true := by
  decide +kernel
def t109690 : CertTree := (.conflictDup 4 6 6 8)
theorem t109690_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,10,5,0,7,4] [] [] t109690 = true := by
  decide +kernel
def t109689 : CertTree := (.conflictDup 1 3 9 11)
theorem t109689_ok : checkTreeNode 12 85 11 [2,1,10,8,6,9,0,5,0,7,4] [] [] t109689 = true := by
  decide +kernel
def t109688 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109688_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,0,5,0,7,4] [10] [] t109688 = true := by
  decide +kernel
def t109687 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t109687_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,10,5,7,9,4] [] [] t109687 = true := by
  decide +kernel
def t109686 : CertTree := (.conflictDup 3 5 8 10)
theorem t109686_ok : checkTreeNode 12 85 11 [2,1,0,10,6,8,0,5,7,9,4] [] [] t109686 = true := by
  decide +kernel
def t109685 : CertTree := (.conflictDup 0 3 9 11)
theorem t109685_ok : checkTreeNode 12 85 11 [2,1,10,0,6,8,0,5,7,9,4] [] [] t109685 = true := by
  decide +kernel
def t109684 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109684_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,0,5,7,9,4] [10] [] t109684 = true := by
  decide +kernel
def t109683 : CertTree := (.conflictDup 4 6 9 11)
theorem t109683_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,0,5,7,10,4] [] [] t109683 = true := by
  decide +kernel
def t109682 : CertTree := (.conflictDup 3 5 6 8)
theorem t109682_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,10,5,7,0,4] [] [] t109682 = true := by
  decide +kernel
def t109681 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t109681_ok : checkTreeNode 12 85 11 [2,1,10,9,6,8,0,5,7,0,4] [] [] t109681 = true := by
  decide +kernel
def t109680 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109680_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,0,5,7,0,4] [10] [] t109680 = true := by
  decide +kernel
def t109679 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t109679_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,10,5,7,9,4] [] [] t109679 = true := by
  decide +kernel
def t109678 : CertTree := (.conflictDup 4 6 8 10)
theorem t109678_ok : checkTreeNode 12 85 11 [2,1,0,8,6,10,0,5,7,9,4] [] [] t109678 = true := by
  decide +kernel
def t109677 : CertTree := (.conflictDup 0 3 9 11)
theorem t109677_ok : checkTreeNode 12 85 11 [2,1,10,8,6,0,0,5,7,9,4] [] [] t109677 = true := by
  decide +kernel
def t109676 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t109676_ok : checkTreeNode 12 85 11 [2,1,0,8,6,0,0,5,7,9,4] [10] [] t109676 = true := by
  decide +kernel
def t109675 : CertTree := (.conflictDup 3 5 9 11)
theorem t109675_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,0,5,7,10,4] [] [] t109675 = true := by
  decide +kernel
def t109674 : CertTree := (.conflictDup 4 6 6 8)
theorem t109674_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,10,5,7,0,4] [] [] t109674 = true := by
  decide +kernel
def t109673 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t109673_ok : checkTreeNode 12 85 11 [2,1,10,8,6,9,0,5,7,0,4] [] [] t109673 = true := by
  decide +kernel
def t109672 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t109672_ok : checkTreeNode 12 85 11 [2,1,0,8,6,9,0,5,7,0,4] [10] [] t109672 = true := by
  decide +kernel
def t109671 : CertTree := (.conflictDup 5 7 8 10)
theorem t109671_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,10,5,9,8,4] [] [] t109671 = true := by
  decide +kernel
def t109670 : CertTree := (.branch false t149059 [(2,t149060),(6,t149061)])
theorem t109670_ok : checkTreeNode 12 85 11 [2,1,0,10,6,7,0,5,9,8,4] [] [] t109670 = true := by
  dsimp only [t109670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149059_ok,t149060_ok,t149061_ok]
  decide +kernel
def t109669 : CertTree := (.conflictDup 0 3 4 6)
theorem t109669_ok : checkTreeNode 12 85 11 [2,1,10,0,6,7,0,5,9,8,4] [] [] t109669 = true := by
  decide +kernel
def t109668 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t109668_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,0,5,9,8,4] [10] [] t109668 = true := by
  decide +kernel
def t109667 : CertTree := (.conflictDup 4 7 8 11)
theorem t109667_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,9,5,10,8,4] [] [] t109667 = true := by
  decide +kernel
def t109666 : CertTree := (.conflictDup 3 5 5 7)
theorem t109666_ok : checkTreeNode 12 85 11 [2,1,0,10,6,7,9,5,0,8,4] [] [] t109666 = true := by
  decide +kernel
def t109665 : CertTree := (.conflictDup 0 3 4 6)
theorem t109665_ok : checkTreeNode 12 85 11 [2,1,10,0,6,7,9,5,0,8,4] [] [] t109665 = true := by
  decide +kernel
def t109664 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t109664_ok : checkTreeNode 12 85 11 [2,1,0,0,6,7,9,5,0,8,4] [10] [] t109664 = true := by
  decide +kernel
def t109663 : CertTree := (.conflictDup 3 6 8 11)
theorem t109663_ok : checkTreeNode 12 85 11 [2,1,0,9,6,7,0,5,10,8,4] [] [] t109663 = true := by
  decide +kernel
def t109662 : CertTree := (.conflictDup 3 5 6 8)
theorem t109662_ok : checkTreeNode 12 85 11 [2,1,0,9,6,7,10,5,0,8,4] [] [] t109662 = true := by
  decide +kernel
def t109661 : CertTree := (.conflictDup 0 3 4 6)
theorem t109661_ok : checkTreeNode 12 85 11 [2,1,10,9,6,7,0,5,0,8,4] [] [] t109661 = true := by
  decide +kernel
def t109660 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109660_ok : checkTreeNode 12 85 11 [2,1,0,9,6,7,0,5,0,8,4] [10] [] t109660 = true := by
  decide +kernel
def t109659 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t109659_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,10,5,9,8,4] [] [] t109659 = true := by
  decide +kernel
def t109658 : CertTree := (.branch false t149056 [(2,t149057),(6,t149058)])
theorem t109658_ok : checkTreeNode 12 85 11 [2,1,0,7,6,10,0,5,9,8,4] [] [] t109658 = true := by
  dsimp only [t109658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149056_ok,t149057_ok,t149058_ok]
  decide +kernel
def t109657 : CertTree := (.conflictDup 2 4 8 10)
theorem t109657_ok : checkTreeNode 12 85 11 [2,1,10,7,6,0,0,5,9,8,4] [] [] t109657 = true := by
  decide +kernel
def t109656 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t109656_ok : checkTreeNode 12 85 11 [2,1,0,7,6,0,0,5,9,8,4] [10] [] t109656 = true := by
  decide +kernel
def t109655 : CertTree := (.conflictDup 3 6 8 11)
theorem t109655_ok : checkTreeNode 12 85 11 [2,1,0,7,6,9,0,5,10,8,4] [] [] t109655 = true := by
  decide +kernel
def t109654 : CertTree := (.conflictDup 4 6 6 8)
theorem t109654_ok : checkTreeNode 12 85 11 [2,1,0,7,6,9,10,5,0,8,4] [] [] t109654 = true := by
  decide +kernel
def t109653 : CertTree := (.conflictDup 0 3 3 5)
theorem t109653_ok : checkTreeNode 12 85 11 [2,1,10,7,6,9,0,5,0,8,4] [] [] t109653 = true := by
  decide +kernel
def t109652 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t109652_ok : checkTreeNode 12 85 11 [2,1,0,7,6,9,0,5,0,8,4] [10] [] t109652 = true := by
  decide +kernel
def t71944 : CertTree := (.dual 9999 [(333,p 0x990628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x88e628b1c318818c2)] [])
theorem t71944_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,9,5,8,7,4] [] [] t71944 = true := by
  decide +kernel
def t71943 : CertTree := (.conflictDup 4 6 8 10)
theorem t71943_ok : checkTreeNode 12 85 10 [2,1,0,0,6,9,0,5,8,7,4] [] [] t71943 = true := by
  decide +kernel
def t71942 : CertTree := (.conflictDup 3 5 8 10)
theorem t71942_ok : checkTreeNode 12 85 10 [2,1,0,9,6,0,0,5,8,7,4] [] [] t71942 = true := by
  decide +kernel
def t71941 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t71941_ok : checkTreeNode 12 85 10 [2,1,9,0,6,0,0,5,8,7,4] [] [] t71941 = true := by
  decide +kernel
def t71940 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t71940_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,0,5,8,7,4] [9] [] t71940 = true := by
  decide +kernel
def t71939 : CertTree := (.dual 9999 [(333,p 0x990628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x88e628b1c318818c2)] [])
theorem t71939_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,8,5,9,7,4] [] [] t71939 = true := by
  decide +kernel
def t71938 : CertTree := (.branch false t109696 [(2,t109697),(3,t109698),(8,t109699)])
theorem t71938_ok : checkTreeNode 12 85 10 [2,1,0,0,6,9,8,5,0,7,4] [] [] t71938 = true := by
  dsimp only [t71938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109696_ok,t109697_ok,t109698_ok,t109699_ok]
  decide +kernel
def t71937 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t71937_ok : checkTreeNode 12 85 10 [2,1,0,9,6,0,8,5,0,7,4] [] [] t71937 = true := by
  decide +kernel
def t71936 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e44831468a41852082902),(1,p 0x4a523463142108),(1,p 0x94a4318c)] [])
theorem t71936_ok : checkTreeNode 12 85 10 [2,1,9,0,6,0,8,5,0,7,4] [] [] t71936 = true := by
  decide +kernel
def t71935 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t71935_ok : checkTreeNode 12 85 10 [2,1,0,0,6,0,8,5,0,7,4] [9] [] t71935 = true := by
  decide +kernel
def t71934 : CertTree := (.conflictDup 4 6 7 9)
theorem t71934_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,5,9,7,4] [] [] t71934 = true := by
  decide +kernel
def t71933 : CertTree := (.conflictDup 4 6 6 8)
theorem t71933_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,9,5,0,7,4] [] [] t71933 = true := by
  decide +kernel
def t71932 : CertTree := (.branch false t109692 [(2,t109693),(6,t109694),(8,t109695)])
theorem t71932_ok : checkTreeNode 12 85 10 [2,1,0,9,6,8,0,5,0,7,4] [] [] t71932 = true := by
  dsimp only [t71932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109692_ok,t109693_ok,t109694_ok,t109695_ok]
  decide +kernel
def t71931 : CertTree := (.dual 9 [(1,p 0x5cb4a0990730839468a41852082902),(2,p 0x94a439ce)] [])
theorem t71931_ok : checkTreeNode 12 85 10 [2,1,9,0,6,8,0,5,0,7,4] [] [] t71931 = true := by
  decide +kernel
def t71930 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t71930_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,5,0,7,4] [9] [] t71930 = true := by
  decide +kernel
def t71929 : CertTree := (.conflictDup 3 5 7 9)
theorem t71929_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,0,5,9,7,4] [] [] t71929 = true := by
  decide +kernel
def t71928 : CertTree := (.conflictDup 3 5 6 8)
theorem t71928_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,9,5,0,7,4] [] [] t71928 = true := by
  decide +kernel
def t71927 : CertTree := (.branch false t109688 [(2,t109689),(6,t109690),(8,t109691)])
theorem t71927_ok : checkTreeNode 12 85 10 [2,1,0,8,6,9,0,5,0,7,4] [] [] t71927 = true := by
  dsimp only [t71927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109688_ok,t109689_ok,t109690_ok,t109691_ok]
  decide +kernel
def t71926 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t71926_ok : checkTreeNode 12 85 10 [2,1,9,8,6,0,0,5,0,7,4] [] [] t71926 = true := by
  decide +kernel
def t71925 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t71925_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,0,5,0,7,4] [9] [] t71925 = true := by
  decide +kernel
def t71924 : CertTree := (.branch false t109684 [(2,t109685),(3,t109686),(6,t109687)])
theorem t71924_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,5,7,9,4] [] [] t71924 = true := by
  dsimp only [t71924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109684_ok,t109685_ok,t109686_ok,t109687_ok]
  decide +kernel
def t71923 : CertTree := (.conflictDup 4 6 6 8)
theorem t71923_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,9,5,7,0,4] [] [] t71923 = true := by
  decide +kernel
def t71922 : CertTree := (.branch false t109680 [(2,t109681),(6,t109682),(9,t109683)])
theorem t71922_ok : checkTreeNode 12 85 10 [2,1,0,9,6,8,0,5,7,0,4] [] [] t71922 = true := by
  dsimp only [t71922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109680_ok,t109681_ok,t109682_ok,t109683_ok]
  decide +kernel
def t71921 : CertTree := (.conflictDup 0 3 7 9)
theorem t71921_ok : checkTreeNode 12 85 10 [2,1,9,0,6,8,0,5,7,0,4] [] [] t71921 = true := by
  decide +kernel
def t71920 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t71920_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,5,7,0,4] [9] [] t71920 = true := by
  decide +kernel
def t71919 : CertTree := (.branch false t109676 [(2,t109677),(5,t109678),(6,t109679)])
theorem t71919_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,0,5,7,9,4] [] [] t71919 = true := by
  dsimp only [t71919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109676_ok,t109677_ok,t109678_ok,t109679_ok]
  decide +kernel
def t71918 : CertTree := (.conflictDup 3 5 6 8)
theorem t71918_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,9,5,7,0,4] [] [] t71918 = true := by
  decide +kernel
def t71917 : CertTree := (.branch false t109672 [(2,t109673),(6,t109674),(9,t109675)])
theorem t71917_ok : checkTreeNode 12 85 10 [2,1,0,8,6,9,0,5,7,0,4] [] [] t71917 = true := by
  dsimp only [t71917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109672_ok,t109673_ok,t109674_ok,t109675_ok]
  decide +kernel
def t71916 : CertTree := (.conflictDup 0 3 7 9)
theorem t71916_ok : checkTreeNode 12 85 10 [2,1,9,8,6,0,0,5,7,0,4] [] [] t71916 = true := by
  decide +kernel
def t71915 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t71915_ok : checkTreeNode 12 85 10 [2,1,0,8,6,0,0,5,7,0,4] [9] [] t71915 = true := by
  decide +kernel
def t71914 : CertTree := (.branch false t109668 [(2,t109669),(3,t109670),(6,t109671)])
theorem t71914_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,0,5,9,8,4] [] [] t71914 = true := by
  dsimp only [t71914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109668_ok,t109669_ok,t109670_ok,t109671_ok]
  decide +kernel
def t71913 : CertTree := (.branch false t109664 [(2,t109665),(3,t109666),(8,t109667)])
theorem t71913_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,9,5,0,8,4] [] [] t71913 = true := by
  dsimp only [t71913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109664_ok,t109665_ok,t109666_ok,t109667_ok]
  decide +kernel
def t71912 : CertTree := (.branch false t109660 [(2,t109661),(6,t109662),(8,t109663)])
theorem t71912_ok : checkTreeNode 12 85 10 [2,1,0,9,6,7,0,5,0,8,4] [] [] t71912 = true := by
  dsimp only [t71912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109660_ok,t109661_ok,t109662_ok,t109663_ok]
  decide +kernel
def t71911 : CertTree := (.conflictDup 0 3 9 11)
theorem t71911_ok : checkTreeNode 12 85 10 [2,1,9,0,6,7,0,5,0,8,4] [] [] t71911 = true := by
  decide +kernel
def t71910 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t71910_ok : checkTreeNode 12 85 10 [2,1,0,0,6,7,0,5,0,8,4] [9] [] t71910 = true := by
  decide +kernel
def t71909 : CertTree := (.branch false t109656 [(2,t109657),(5,t109658),(6,t109659)])
theorem t71909_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,0,5,9,8,4] [] [] t71909 = true := by
  dsimp only [t71909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109656_ok,t109657_ok,t109658_ok,t109659_ok]
  decide +kernel
def t71908 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t71908_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,9,5,0,8,4] [] [] t71908 = true := by
  decide +kernel
def t71907 : CertTree := (.branch false t109652 [(2,t109653),(6,t109654),(8,t109655)])
theorem t71907_ok : checkTreeNode 12 85 10 [2,1,0,7,6,9,0,5,0,8,4] [] [] t71907 = true := by
  dsimp only [t71907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109652_ok,t109653_ok,t109654_ok,t109655_ok]
  decide +kernel
def t71906 : CertTree := (.conflictDup 0 3 9 11)
theorem t71906_ok : checkTreeNode 12 85 10 [2,1,9,7,6,0,0,5,0,8,4] [] [] t71906 = true := by
  decide +kernel
def t71905 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t71905_ok : checkTreeNode 12 85 10 [2,1,0,7,6,0,0,5,0,8,4] [9] [] t71905 = true := by
  decide +kernel
def t38613 : CertTree := (.branch false t71940 [(2,t71941),(3,t71942),(5,t71943),(6,t71944)])
theorem t38613_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,5,8,7,4] [] [] t38613 = true := by
  dsimp only [t38613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71940_ok,t71941_ok,t71942_ok,t71943_ok,t71944_ok]
  decide +kernel
def t38612 : CertTree := (.branch false t71935 [(2,t71936),(3,t71937),(5,t71938),(8,t71939)])
theorem t38612_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,8,5,0,7,4] [] [] t38612 = true := by
  dsimp only [t38612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71935_ok,t71936_ok,t71937_ok,t71938_ok,t71939_ok]
  decide +kernel
def t38611 : CertTree := (.branch false t71930 [(2,t71931),(3,t71932),(6,t71933),(8,t71934)])
theorem t38611_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,0,5,0,7,4] [] [] t38611 = true := by
  dsimp only [t38611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71930_ok,t71931_ok,t71932_ok,t71933_ok,t71934_ok]
  decide +kernel
def t38610 : CertTree := (.branch false t71925 [(2,t71926),(5,t71927),(6,t71928),(8,t71929)])
theorem t38610_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,0,5,0,7,4] [] [] t38610 = true := by
  dsimp only [t38610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71925_ok,t71926_ok,t71927_ok,t71928_ok,t71929_ok]
  decide +kernel
def t38609 : CertTree := (.conflictDup 0 3 9 11)
theorem t38609_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,0,5,0,7,4] [] [] t38609 = true := by
  decide +kernel
def t38608 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t38608_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,5,0,7,4] [8] [] t38608 = true := by
  decide +kernel
def t38607 : CertTree := (.conflictDup 7 9 9 11)
theorem t38607_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,5,7,8,4] [] [] t38607 = true := by
  decide +kernel
def t38606 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38606_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,8,5,7,0,4] [] [] t38606 = true := by
  decide +kernel
def t38605 : CertTree := (.branch false t71920 [(2,t71921),(3,t71922),(6,t71923),(9,t71924)])
theorem t38605_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,0,5,7,0,4] [] [] t38605 = true := by
  dsimp only [t38605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71920_ok,t71921_ok,t71922_ok,t71923_ok,t71924_ok]
  decide +kernel
def t38604 : CertTree := (.branch false t71915 [(2,t71916),(5,t71917),(6,t71918),(9,t71919)])
theorem t38604_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,0,5,7,0,4] [] [] t38604 = true := by
  dsimp only [t38604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71915_ok,t71916_ok,t71917_ok,t71918_ok,t71919_ok]
  decide +kernel
def t38603 : CertTree := (.dual 10003 [(870,p 0x172d4916a4134c831468a41852082902),(434,p 0x16a50f3463142108),(1739,p 0x5a943c63182108),(435,p 0x294a1e318c)] [])
theorem t38603_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,0,5,7,0,4] [] [] t38603 = true := by
  decide +kernel
def t38602 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t38602_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,5,7,0,4] [8] [] t38602 = true := by
  decide +kernel
def t38601 : CertTree := (.conflictDup 6 8 9 11)
theorem t38601_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,5,0,8,4] [] [] t38601 = true := by
  decide +kernel
def t38600 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t38600_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,5,8,0,4] [] [] t38600 = true := by
  decide +kernel
def t38599 : CertTree := (.dual 9999 [(588,p 0x175cb4a05a4e292612929134618828c2),(588,p 0x2ea92940b1c318818c2),(589,p 0x2e992940b1c318818c2)] [])
theorem t38599_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,7,5,0,0,4] [] [] t38599 = true := by
  decide +kernel
def t38598 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t38598_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,7,5,0,0,4] [] [] t38598 = true := by
  decide +kernel
def t38597 : CertTree := (.dual 10003 [(263,p 0x175cb4a0524e4c831468a41852082902),(790,p 0x175cb4a0524e44831468a41852082902),(526,p 0x2e4a523c63142108),(789,p 0x5c94a4318c)] [])
theorem t38597_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,7,5,0,0,4] [] [] t38597 = true := by
  decide +kernel
def t38596 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t38596_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,7,5,0,0,4] [8] [] t38596 = true := by
  decide +kernel
def t38595 : CertTree := (.branch false t71910 [(2,t71911),(3,t71912),(6,t71913),(8,t71914)])
theorem t38595_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,5,0,8,4] [] [] t38595 = true := by
  dsimp only [t38595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71910_ok,t71911_ok,t71912_ok,t71913_ok,t71914_ok]
  decide +kernel
def t38594 : CertTree := (.conflictDup 4 6 7 9)
theorem t38594_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,5,8,0,4] [] [] t38594 = true := by
  decide +kernel
def t38593 : CertTree := (.conflictDup 4 6 6 8)
theorem t38593_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,8,5,0,0,4] [] [] t38593 = true := by
  decide +kernel
def t38592 : CertTree := (.dual 9998 [(278,p 0x175cb4a0b94730939441c834618830c2),(555,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t38592_ok : checkTreeNode 12 85 9 [2,1,0,8,6,7,0,5,0,0,4] [] [] t38592 = true := by
  decide +kernel
def t38591 : CertTree := (.dual 10000 [(769,p 0x175cb4a0990730839468c41852082902),(2308,p 0x2e992940839c2108),(385,p 0x5a94)] [])
theorem t38591_ok : checkTreeNode 12 85 9 [2,1,8,0,6,7,0,5,0,0,4] [] [] t38591 = true := by
  decide +kernel
def t38590 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t38590_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,5,0,0,4] [8] [] t38590 = true := by
  decide +kernel
def t38589 : CertTree := (.branch false t71905 [(2,t71906),(5,t71907),(6,t71908),(8,t71909)])
theorem t38589_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,5,0,8,4] [] [] t38589 = true := by
  dsimp only [t38589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71905_ok,t71906_ok,t71907_ok,t71908_ok,t71909_ok]
  decide +kernel
def t38588 : CertTree := (.conflictDup 3 5 7 9)
theorem t38588_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,5,8,0,4] [] [] t38588 = true := by
  decide +kernel
def t38587 : CertTree := (.conflictDup 3 5 6 8)
theorem t38587_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,8,5,0,0,4] [] [] t38587 = true := by
  decide +kernel
def t38586 : CertTree := (.dual 9998 [(278,p 0x175cb4a0b94730939441c834618830c2),(555,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t38586_ok : checkTreeNode 12 85 9 [2,1,0,7,6,8,0,5,0,0,4] [] [] t38586 = true := by
  decide +kernel
def t38585 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t38585_ok : checkTreeNode 12 85 9 [2,1,8,7,6,0,0,5,0,0,4] [] [] t38585 = true := by
  decide +kernel
def t38584 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t38584_ok : checkTreeNode 12 85 9 [2,1,0,7,6,0,0,5,0,0,4] [8] [] t38584 = true := by
  decide +kernel
def t19224 : CertTree := (.branch false t38608 [(2,t38609),(3,t38610),(5,t38611),(6,t38612),(8,t38613)])
theorem t19224_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,5,0,7,4] [] [] t19224 = true := by
  dsimp only [t19224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38608_ok,t38609_ok,t38610_ok,t38611_ok,t38612_ok,t38613_ok]
  decide +kernel
def t19223 : CertTree := (.branch false t38602 [(2,t38603),(3,t38604),(5,t38605),(6,t38606),(9,t38607)])
theorem t19223_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,5,7,0,4] [] [] t19223 = true := by
  dsimp only [t19223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38602_ok,t38603_ok,t38604_ok,t38605_ok,t38606_ok,t38607_ok]
  decide +kernel
def t19222 : CertTree := (.branch false t38596 [(2,t38597),(3,t38598),(5,t38599),(8,t38600),(9,t38601)])
theorem t19222_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,7,5,0,0,4] [] [] t19222 = true := by
  dsimp only [t19222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38596_ok,t38597_ok,t38598_ok,t38599_ok,t38600_ok,t38601_ok]
  decide +kernel
def t19221 : CertTree := (.branch false t38590 [(2,t38591),(3,t38592),(6,t38593),(8,t38594),(9,t38595)])
theorem t19221_ok : checkTreeNode 12 85 8 [2,1,0,0,6,7,0,5,0,0,4] [] [] t19221 = true := by
  dsimp only [t19221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38590_ok,t38591_ok,t38592_ok,t38593_ok,t38594_ok,t38595_ok]
  decide +kernel
def t19220 : CertTree := (.branch false t38584 [(2,t38585),(5,t38586),(6,t38587),(8,t38588),(9,t38589)])
theorem t19220_ok : checkTreeNode 12 85 8 [2,1,0,7,6,0,0,5,0,0,4] [] [] t19220 = true := by
  dsimp only [t19220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38584_ok,t38585_ok,t38586_ok,t38587_ok,t38588_ok,t38589_ok]
  decide +kernel
def t19219 : CertTree := (.dual 10000 [(1111,p 0x2eb96941344831468a41852082902),(556,p 0x174c94a089a318a),(1111,p 0x1725291e318c)] [])
theorem t19219_ok : checkTreeNode 12 85 8 [2,1,7,0,6,0,0,5,0,0,4] [] [] t19219 = true := by
  decide +kernel
def t19218 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t19218_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,5,0,0,4] [7] [] t19218 = true := by
  decide +kernel
def t8879 : CertTree := (.branch false t19218 [(2,t19219),(3,t19220),(5,t19221),(6,t19222),(8,t19223),(9,t19224)])
theorem t8879_ok : checkTreeNode 12 85 7 [2,1,0,0,6,0,0,5,0,0,4] [] [] t8879 = true := by
  dsimp only [t8879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19218_ok,t19219_ok,t19220_ok,t19221_ok,t19222_ok,t19223_ok,t19224_ok]
  decide +kernel
end Pure12L85
