import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199298 : CertTree := (.conflictDup 0 3 8 10)
theorem t199298_ok : checkTreeNode 12 85 14 [3,1,11,10,9,0,6,8,13,2,5] [] [] t199298 = true := by
  decide +kernel
def t199297 : CertTree := (.conflictDup 3 5 5 7)
theorem t199297_ok : checkTreeNode 12 85 14 [3,1,11,10,9,13,6,8,0,2,5] [] [] t199297 = true := by
  decide +kernel
def t199296 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t199296_ok : checkTreeNode 12 85 14 [3,1,11,10,9,0,6,8,0,2,5] [13] [] t199296 = true := by
  decide +kernel
def t199295 : CertTree := (.conflictDup 4 7 7 10)
theorem t199295_ok : checkTreeNode 12 85 14 [3,1,0,9,11,8,6,13,10,2,5] [] [] t199295 = true := by
  decide +kernel
def t199294 : CertTree := (.conflictDup 0 3 8 11)
theorem t199294_ok : checkTreeNode 12 85 14 [3,1,13,9,11,8,6,0,10,2,5] [] [] t199294 = true := by
  decide +kernel
def t199293 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199293_ok : checkTreeNode 12 85 14 [3,1,0,9,11,8,6,0,10,2,5] [13] [] t199293 = true := by
  decide +kernel
def t181681 : CertTree := (.conflictDup 4 6 8 11)
theorem t181681_ok : checkTreeNode 12 85 13 [3,1,0,11,10,9,6,8,12,2,5] [] [] t181681 = true := by
  decide +kernel
def t181680 : CertTree := (.conflictDup 2 4 5 8)
theorem t181680_ok : checkTreeNode 12 85 13 [3,1,12,11,10,9,6,8,0,2,5] [] [] t181680 = true := by
  decide +kernel
def t181679 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181679_ok : checkTreeNode 12 85 13 [3,1,0,11,10,9,6,8,0,2,5] [12] [] t181679 = true := by
  decide +kernel
def t181678 : CertTree := (.conflictDup 6 8 8 10)
theorem t181678_ok : checkTreeNode 12 85 13 [3,1,0,10,11,9,6,8,12,2,5] [] [] t181678 = true := by
  decide +kernel
def t181677 : CertTree := (.conflictDup 1 4 5 8)
theorem t181677_ok : checkTreeNode 12 85 13 [3,1,12,10,11,9,6,8,0,2,5] [] [] t181677 = true := by
  decide +kernel
def t181676 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181676_ok : checkTreeNode 12 85 13 [3,1,0,10,11,9,6,8,0,2,5] [12] [] t181676 = true := by
  decide +kernel
def t181675 : CertTree := (.conflictDup 4 6 8 11)
theorem t181675_ok : checkTreeNode 12 85 13 [3,1,0,11,9,10,6,8,12,2,5] [] [] t181675 = true := by
  decide +kernel
def t181674 : CertTree := (.conflictDup 1 4 5 8)
theorem t181674_ok : checkTreeNode 12 85 13 [3,1,12,11,9,10,6,8,0,2,5] [] [] t181674 = true := by
  decide +kernel
def t181673 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181673_ok : checkTreeNode 12 85 13 [3,1,0,11,9,10,6,8,0,2,5] [12] [] t181673 = true := by
  decide +kernel
def t181672 : CertTree := (.conflictDup 3 5 8 11)
theorem t181672_ok : checkTreeNode 12 85 13 [3,1,0,10,9,11,6,8,12,2,5] [] [] t181672 = true := by
  decide +kernel
def t181671 : CertTree := (.conflictDup 0 4 4 7)
theorem t181671_ok : checkTreeNode 12 85 13 [3,1,12,10,9,11,6,8,0,2,5] [] [] t181671 = true := by
  decide +kernel
def t181670 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181670_ok : checkTreeNode 12 85 13 [3,1,0,10,9,11,6,8,0,2,5] [12] [] t181670 = true := by
  decide +kernel
def t181669 : CertTree := (.branch false t199296 [(5,t199297),(8,t199298)])
theorem t181669_ok : checkTreeNode 12 85 13 [3,1,11,10,9,0,6,8,0,2,5] [] [] t181669 = true := by
  dsimp only [t181669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199296_ok,t199297_ok,t199298_ok]
  decide +kernel
def t181668 : CertTree := (.conflictDup 6 8 8 10)
theorem t181668_ok : checkTreeNode 12 85 13 [3,1,0,9,11,10,6,8,12,2,5] [] [] t181668 = true := by
  decide +kernel
def t181667 : CertTree := (.conflictDup 0 3 5 7)
theorem t181667_ok : checkTreeNode 12 85 13 [3,1,12,9,11,10,6,8,0,2,5] [] [] t181667 = true := by
  decide +kernel
def t181666 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181666_ok : checkTreeNode 12 85 13 [3,1,0,9,11,10,6,8,0,2,5] [12] [] t181666 = true := by
  decide +kernel
def t181665 : CertTree := (.conflictDup 3 5 8 11)
theorem t181665_ok : checkTreeNode 12 85 13 [3,1,0,9,10,11,6,8,12,2,5] [] [] t181665 = true := by
  decide +kernel
def t181664 : CertTree := (.conflictDup 0 4 5 8)
theorem t181664_ok : checkTreeNode 12 85 13 [3,1,12,9,10,11,6,8,0,2,5] [] [] t181664 = true := by
  decide +kernel
def t181663 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181663_ok : checkTreeNode 12 85 13 [3,1,0,9,10,11,6,8,0,2,5] [12] [] t181663 = true := by
  decide +kernel
def t181662 : CertTree := (.conflictDup 5 7 8 10)
theorem t181662_ok : checkTreeNode 12 85 13 [3,1,0,11,10,8,6,9,12,2,5] [] [] t181662 = true := by
  decide +kernel
def t181661 : CertTree := (.conflictDup 2 4 5 8)
theorem t181661_ok : checkTreeNode 12 85 13 [3,1,12,11,10,8,6,9,0,2,5] [] [] t181661 = true := by
  decide +kernel
def t181660 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181660_ok : checkTreeNode 12 85 13 [3,1,0,11,10,8,6,9,0,2,5] [12] [] t181660 = true := by
  decide +kernel
def t181659 : CertTree := (.conflictDup 4 6 8 11)
theorem t181659_ok : checkTreeNode 12 85 13 [3,1,0,10,11,8,6,9,12,2,5] [] [] t181659 = true := by
  decide +kernel
def t181658 : CertTree := (.conflictDup 1 4 5 8)
theorem t181658_ok : checkTreeNode 12 85 13 [3,1,12,10,11,8,6,9,0,2,5] [] [] t181658 = true := by
  decide +kernel
def t181657 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181657_ok : checkTreeNode 12 85 13 [3,1,0,10,11,8,6,9,0,2,5] [12] [] t181657 = true := by
  decide +kernel
def t181656 : CertTree := (.conflictDup 5 7 8 10)
theorem t181656_ok : checkTreeNode 12 85 13 [3,1,0,11,9,8,6,10,12,2,5] [] [] t181656 = true := by
  decide +kernel
def t181655 : CertTree := (.conflictDup 0 3 6 8)
theorem t181655_ok : checkTreeNode 12 85 13 [3,1,12,11,9,8,6,10,0,2,5] [] [] t181655 = true := by
  decide +kernel
def t181654 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181654_ok : checkTreeNode 12 85 13 [3,1,0,11,9,8,6,10,0,2,5] [12] [] t181654 = true := by
  decide +kernel
def t181653 : CertTree := (.conflictDup 6 8 8 11)
theorem t181653_ok : checkTreeNode 12 85 13 [3,1,0,10,9,8,6,12,11,2,5] [] [] t181653 = true := by
  decide +kernel
def t181652 : CertTree := (.conflictDup 1 3 8 10)
theorem t181652_ok : checkTreeNode 12 85 13 [3,1,12,10,9,8,6,0,11,2,5] [] [] t181652 = true := by
  decide +kernel
def t181651 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181651_ok : checkTreeNode 12 85 13 [3,1,0,10,9,8,6,0,11,2,5] [12] [] t181651 = true := by
  decide +kernel
def t181650 : CertTree := (.branch false t199293 [(2,t199294),(7,t199295)])
theorem t181650_ok : checkTreeNode 12 85 13 [3,1,0,9,11,8,6,0,10,2,5] [] [] t181650 = true := by
  dsimp only [t181650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199293_ok,t199294_ok,t199295_ok]
  decide +kernel
def t181649 : CertTree := (.conflictDup 4 6 8 11)
theorem t181649_ok : checkTreeNode 12 85 13 [3,1,0,9,11,8,6,10,12,2,5] [] [] t181649 = true := by
  decide +kernel
def t181648 : CertTree := (.conflictDup 0 3 6 8)
theorem t181648_ok : checkTreeNode 12 85 13 [3,1,12,9,11,8,6,10,0,2,5] [] [] t181648 = true := by
  decide +kernel
def t181647 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181647_ok : checkTreeNode 12 85 13 [3,1,0,9,11,8,6,10,0,2,5] [12] [] t181647 = true := by
  decide +kernel
def t181646 : CertTree := (.conflictDup 3 5 8 11)
theorem t181646_ok : checkTreeNode 12 85 13 [3,1,0,9,10,8,6,11,12,2,5] [] [] t181646 = true := by
  decide +kernel
def t181645 : CertTree := (.conflictDup 0 4 5 8)
theorem t181645_ok : checkTreeNode 12 85 13 [3,1,12,9,10,8,6,11,0,2,5] [] [] t181645 = true := by
  decide +kernel
def t181644 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181644_ok : checkTreeNode 12 85 13 [3,1,0,9,10,8,6,11,0,2,5] [12] [] t181644 = true := by
  decide +kernel
def t181643 : CertTree := (.conflictDup 3 5 6 8)
theorem t181643_ok : checkTreeNode 12 85 13 [3,1,0,10,8,0,6,12,9,2,5] [] [] t181643 = true := by
  decide +kernel
def t181642 : CertTree := (.conflictDup 3 5 5 7)
theorem t181642_ok : checkTreeNode 12 85 13 [3,1,0,10,8,12,6,0,9,2,5] [] [] t181642 = true := by
  decide +kernel
def t181641 : CertTree := (.conflictDup 0 3 8 11)
theorem t181641_ok : checkTreeNode 12 85 13 [3,1,12,10,8,0,6,0,9,2,5] [] [] t181641 = true := by
  decide +kernel
def t181640 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t181640_ok : checkTreeNode 12 85 13 [3,1,0,10,8,0,6,0,9,2,5] [12] [] t181640 = true := by
  decide +kernel
def t181639 : CertTree := (.conflictDup 3 5 8 11)
theorem t181639_ok : checkTreeNode 12 85 13 [3,1,0,11,8,10,6,9,12,2,5] [] [] t181639 = true := by
  decide +kernel
def t181638 : CertTree := (.conflictDup 0 3 5 7)
theorem t181638_ok : checkTreeNode 12 85 13 [3,1,12,11,8,10,6,9,0,2,5] [] [] t181638 = true := by
  decide +kernel
def t181637 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181637_ok : checkTreeNode 12 85 13 [3,1,0,11,8,10,6,9,0,2,5] [12] [] t181637 = true := by
  decide +kernel
def t181636 : CertTree := (.conflictDup 4 6 8 11)
theorem t181636_ok : checkTreeNode 12 85 13 [3,1,0,10,8,11,6,9,12,2,5] [] [] t181636 = true := by
  decide +kernel
def t181635 : CertTree := (.conflictDup 0 4 5 8)
theorem t181635_ok : checkTreeNode 12 85 13 [3,1,12,10,8,11,6,9,0,2,5] [] [] t181635 = true := by
  decide +kernel
def t181634 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181634_ok : checkTreeNode 12 85 13 [3,1,0,10,8,11,6,9,0,2,5] [12] [] t181634 = true := by
  decide +kernel
def t181633 : CertTree := (.conflictDup 3 5 8 11)
theorem t181633_ok : checkTreeNode 12 85 13 [3,1,0,11,8,9,6,10,12,2,5] [] [] t181633 = true := by
  decide +kernel
def t181632 : CertTree := (.conflictDup 0 3 6 8)
theorem t181632_ok : checkTreeNode 12 85 13 [3,1,12,11,8,9,6,10,0,2,5] [] [] t181632 = true := by
  decide +kernel
def t181631 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181631_ok : checkTreeNode 12 85 13 [3,1,0,11,8,9,6,10,0,2,5] [12] [] t181631 = true := by
  decide +kernel
def t181630 : CertTree := (.conflictDup 5 7 8 11)
theorem t181630_ok : checkTreeNode 12 85 13 [3,1,0,9,8,12,6,10,11,2,5] [] [] t181630 = true := by
  decide +kernel
def t181629 : CertTree := (.conflictDup 1 3 8 10)
theorem t181629_ok : checkTreeNode 12 85 13 [3,1,12,9,8,0,6,10,11,2,5] [] [] t181629 = true := by
  decide +kernel
def t181628 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181628_ok : checkTreeNode 12 85 13 [3,1,0,9,8,0,6,10,11,2,5] [12] [] t181628 = true := by
  decide +kernel
def t151030 : CertTree := (.conflictDup 4 6 7 9)
theorem t151030_ok : checkTreeNode 12 85 12 [3,1,0,0,10,9,6,8,11,2,5] [] [] t151030 = true := by
  decide +kernel
def t151029 : CertTree := (.branch false t181679 [(2,t181680),(8,t181681)])
theorem t151029_ok : checkTreeNode 12 85 12 [3,1,0,11,10,9,6,8,0,2,5] [] [] t151029 = true := by
  dsimp only [t151029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181679_ok,t181680_ok,t181681_ok]
  decide +kernel
def t151028 : CertTree := (.conflictDup 0 3 5 7)
theorem t151028_ok : checkTreeNode 12 85 12 [3,1,11,0,10,9,6,8,0,2,5] [] [] t151028 = true := by
  decide +kernel
def t151027 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151027_ok : checkTreeNode 12 85 12 [3,1,0,0,10,9,6,8,0,2,5] [11] [] t151027 = true := by
  decide +kernel
def t151026 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151026_ok : checkTreeNode 12 85 12 [3,1,0,10,0,9,6,8,11,2,5] [] [] t151026 = true := by
  decide +kernel
def t151025 : CertTree := (.branch false t181676 [(2,t181677),(8,t181678)])
theorem t151025_ok : checkTreeNode 12 85 12 [3,1,0,10,11,9,6,8,0,2,5] [] [] t151025 = true := by
  dsimp only [t151025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181676_ok,t181677_ok,t181678_ok]
  decide +kernel
def t151024 : CertTree := (.conflictDup 0 3 5 7)
theorem t151024_ok : checkTreeNode 12 85 12 [3,1,11,10,0,9,6,8,0,2,5] [] [] t151024 = true := by
  decide +kernel
def t151023 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151023_ok : checkTreeNode 12 85 12 [3,1,0,10,0,9,6,8,0,2,5] [11] [] t151023 = true := by
  decide +kernel
def t151022 : CertTree := (.conflictDup 4 6 7 9)
theorem t151022_ok : checkTreeNode 12 85 12 [3,1,0,0,9,10,6,8,11,2,5] [] [] t151022 = true := by
  decide +kernel
def t151021 : CertTree := (.branch false t181673 [(2,t181674),(8,t181675)])
theorem t151021_ok : checkTreeNode 12 85 12 [3,1,0,11,9,10,6,8,0,2,5] [] [] t151021 = true := by
  dsimp only [t151021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181673_ok,t181674_ok,t181675_ok]
  decide +kernel
def t151020 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t151020_ok : checkTreeNode 12 85 12 [3,1,11,0,9,10,6,8,0,2,5] [] [] t151020 = true := by
  decide +kernel
def t151019 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151019_ok : checkTreeNode 12 85 12 [3,1,0,0,9,10,6,8,0,2,5] [11] [] t151019 = true := by
  decide +kernel
def t151018 : CertTree := (.conflictDup 3 5 7 9)
theorem t151018_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,6,8,11,2,5] [] [] t151018 = true := by
  decide +kernel
def t151017 : CertTree := (.branch false t181670 [(2,t181671),(8,t181672)])
theorem t151017_ok : checkTreeNode 12 85 12 [3,1,0,10,9,11,6,8,0,2,5] [] [] t151017 = true := by
  dsimp only [t151017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181670_ok,t181671_ok,t181672_ok]
  decide +kernel
def t151016 : CertTree := (.advance 1 3 t181669)
theorem t151016_ok : checkTreeNode 12 85 12 [3,1,11,10,9,0,6,8,0,2,5] [] [] t151016 = true := by
  dsimp only [t151016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181669_ok]
  decide +kernel
def t151015 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151015_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,6,8,0,2,5] [11] [] t151015 = true := by
  decide +kernel
def t151014 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t151014_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,6,8,11,2,5] [] [] t151014 = true := by
  decide +kernel
def t151013 : CertTree := (.branch false t181666 [(2,t181667),(8,t181668)])
theorem t151013_ok : checkTreeNode 12 85 12 [3,1,0,9,11,10,6,8,0,2,5] [] [] t151013 = true := by
  dsimp only [t151013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181666_ok,t181667_ok,t181668_ok]
  decide +kernel
def t151012 : CertTree := (.conflictDup 0 4 5 8)
theorem t151012_ok : checkTreeNode 12 85 12 [3,1,11,9,0,10,6,8,0,2,5] [] [] t151012 = true := by
  decide +kernel
def t151011 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151011_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,6,8,0,2,5] [11] [] t151011 = true := by
  decide +kernel
def t151010 : CertTree := (.conflictDup 3 5 7 9)
theorem t151010_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,6,8,11,2,5] [] [] t151010 = true := by
  decide +kernel
def t151009 : CertTree := (.branch false t181663 [(2,t181664),(8,t181665)])
theorem t151009_ok : checkTreeNode 12 85 12 [3,1,0,9,10,11,6,8,0,2,5] [] [] t151009 = true := by
  dsimp only [t151009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181663_ok,t181664_ok,t181665_ok]
  decide +kernel
def t151008 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e4473143188),(2,p 0x318c)] [])
theorem t151008_ok : checkTreeNode 12 85 12 [3,1,11,9,10,0,6,8,0,2,5] [] [] t151008 = true := by
  decide +kernel
def t151007 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151007_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,6,8,0,2,5] [11] [] t151007 = true := by
  decide +kernel
def t151006 : CertTree := (.conflictDup 4 6 8 11)
theorem t151006_ok : checkTreeNode 12 85 12 [3,1,0,0,10,8,6,9,11,2,5] [] [] t151006 = true := by
  decide +kernel
def t151005 : CertTree := (.branch false t181660 [(2,t181661),(8,t181662)])
theorem t151005_ok : checkTreeNode 12 85 12 [3,1,0,11,10,8,6,9,0,2,5] [] [] t151005 = true := by
  dsimp only [t151005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181660_ok,t181661_ok,t181662_ok]
  decide +kernel
def t151004 : CertTree := (.conflictDup 0 3 6 8)
theorem t151004_ok : checkTreeNode 12 85 12 [3,1,11,0,10,8,6,9,0,2,5] [] [] t151004 = true := by
  decide +kernel
def t151003 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t151003_ok : checkTreeNode 12 85 12 [3,1,0,0,10,8,6,9,0,2,5] [11] [] t151003 = true := by
  decide +kernel
def t151002 : CertTree := (.dual 10 [(1,p 0x2239482c518820c2),(1,p 0x14a50e18c4)] [])
theorem t151002_ok : checkTreeNode 12 85 12 [3,1,0,10,0,8,6,9,11,2,5] [] [] t151002 = true := by
  decide +kernel
def t151001 : CertTree := (.branch false t181657 [(2,t181658),(8,t181659)])
theorem t151001_ok : checkTreeNode 12 85 12 [3,1,0,10,11,8,6,9,0,2,5] [] [] t151001 = true := by
  dsimp only [t151001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181657_ok,t181658_ok,t181659_ok]
  decide +kernel
def t151000 : CertTree := (.conflictDup 0 3 6 8)
theorem t151000_ok : checkTreeNode 12 85 12 [3,1,11,10,0,8,6,9,0,2,5] [] [] t151000 = true := by
  decide +kernel
def t150999 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150999_ok : checkTreeNode 12 85 12 [3,1,0,10,0,8,6,9,0,2,5] [11] [] t150999 = true := by
  decide +kernel
def t150998 : CertTree := (.conflictDup 4 7 7 10)
theorem t150998_ok : checkTreeNode 12 85 12 [3,1,0,0,9,8,6,10,11,2,5] [] [] t150998 = true := by
  decide +kernel
def t150997 : CertTree := (.branch false t181654 [(2,t181655),(8,t181656)])
theorem t150997_ok : checkTreeNode 12 85 12 [3,1,0,11,9,8,6,10,0,2,5] [] [] t150997 = true := by
  dsimp only [t150997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181654_ok,t181655_ok,t181656_ok]
  decide +kernel
def t150996 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t150996_ok : checkTreeNode 12 85 12 [3,1,11,0,9,8,6,10,0,2,5] [] [] t150996 = true := by
  decide +kernel
def t150995 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150995_ok : checkTreeNode 12 85 12 [3,1,0,0,9,8,6,10,0,2,5] [11] [] t150995 = true := by
  decide +kernel
def t150994 : CertTree := (.branch false t181651 [(2,t181652),(7,t181653)])
theorem t150994_ok : checkTreeNode 12 85 12 [3,1,0,10,9,8,6,0,11,2,5] [] [] t150994 = true := by
  dsimp only [t150994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181651_ok,t181652_ok,t181653_ok]
  decide +kernel
def t150993 : CertTree := (.conflictDup 4 6 6 8)
theorem t150993_ok : checkTreeNode 12 85 12 [3,1,0,10,9,8,6,11,0,2,5] [] [] t150993 = true := by
  decide +kernel
def t150992 : CertTree := (.dual 3 [(1,p 0x1744841c420c)] [])
theorem t150992_ok : checkTreeNode 12 85 12 [3,1,11,10,9,8,6,0,0,2,5] [] [] t150992 = true := by
  decide +kernel
def t150991 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150991_ok : checkTreeNode 12 85 12 [3,1,0,10,9,8,6,0,0,2,5] [11] [] t150991 = true := by
  decide +kernel
def t150990 : CertTree := (.conflictDup 6 8 8 11)
theorem t150990_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,6,11,10,2,5] [] [] t150990 = true := by
  decide +kernel
def t150989 : CertTree := (.advance 8 10 t181650)
theorem t150989_ok : checkTreeNode 12 85 12 [3,1,0,9,11,8,6,0,10,2,5] [] [] t150989 = true := by
  dsimp only [t150989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181650_ok]
  decide +kernel
def t150988 : CertTree := (.conflictDup 1 3 8 10)
theorem t150988_ok : checkTreeNode 12 85 12 [3,1,11,9,0,8,6,0,10,2,5] [] [] t150988 = true := by
  decide +kernel
def t150987 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150987_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,6,0,10,2,5] [11] [] t150987 = true := by
  decide +kernel
def t150986 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t150986_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,6,10,11,2,5] [] [] t150986 = true := by
  decide +kernel
def t150985 : CertTree := (.branch false t181647 [(2,t181648),(8,t181649)])
theorem t150985_ok : checkTreeNode 12 85 12 [3,1,0,9,11,8,6,10,0,2,5] [] [] t150985 = true := by
  dsimp only [t150985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181647_ok,t181648_ok,t181649_ok]
  decide +kernel
def t150984 : CertTree := (.conflictDup 0 4 5 8)
theorem t150984_ok : checkTreeNode 12 85 12 [3,1,11,9,0,8,6,10,0,2,5] [] [] t150984 = true := by
  decide +kernel
def t150983 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150983_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,6,10,0,2,5] [11] [] t150983 = true := by
  decide +kernel
def t150982 : CertTree := (.conflictDup 4 6 8 11)
theorem t150982_ok : checkTreeNode 12 85 12 [3,1,0,9,10,8,6,0,11,2,5] [] [] t150982 = true := by
  decide +kernel
def t150981 : CertTree := (.branch false t181644 [(2,t181645),(8,t181646)])
theorem t150981_ok : checkTreeNode 12 85 12 [3,1,0,9,10,8,6,11,0,2,5] [] [] t150981 = true := by
  dsimp only [t150981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181644_ok,t181645_ok,t181646_ok]
  decide +kernel
def t150980 : CertTree := (.conflictDup 0 4 4 7)
theorem t150980_ok : checkTreeNode 12 85 12 [3,1,11,9,10,8,6,0,0,2,5] [] [] t150980 = true := by
  decide +kernel
def t150979 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150979_ok : checkTreeNode 12 85 12 [3,1,0,9,10,8,6,0,0,2,5] [11] [] t150979 = true := by
  decide +kernel
def t150978 : CertTree := (.branch false t181640 [(2,t181641),(5,t181642),(7,t181643)])
theorem t150978_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,6,0,9,2,5] [] [] t150978 = true := by
  dsimp only [t150978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181640_ok,t181641_ok,t181642_ok,t181643_ok]
  decide +kernel
def t150977 : CertTree := (.conflictDup 4 6 8 11)
theorem t150977_ok : checkTreeNode 12 85 12 [3,1,0,0,8,10,6,9,11,2,5] [] [] t150977 = true := by
  decide +kernel
def t150976 : CertTree := (.branch false t181637 [(2,t181638),(8,t181639)])
theorem t150976_ok : checkTreeNode 12 85 12 [3,1,0,11,8,10,6,9,0,2,5] [] [] t150976 = true := by
  dsimp only [t150976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181637_ok,t181638_ok,t181639_ok]
  decide +kernel
def t150975 : CertTree := (.conflictDup 0 3 6 8)
theorem t150975_ok : checkTreeNode 12 85 12 [3,1,11,0,8,10,6,9,0,2,5] [] [] t150975 = true := by
  decide +kernel
def t150974 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150974_ok : checkTreeNode 12 85 12 [3,1,0,0,8,10,6,9,0,2,5] [11] [] t150974 = true := by
  decide +kernel
def t150973 : CertTree := (.conflictDup 3 5 8 11)
theorem t150973_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,6,9,11,2,5] [] [] t150973 = true := by
  decide +kernel
def t150972 : CertTree := (.branch false t181634 [(2,t181635),(8,t181636)])
theorem t150972_ok : checkTreeNode 12 85 12 [3,1,0,10,8,11,6,9,0,2,5] [] [] t150972 = true := by
  dsimp only [t150972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181634_ok,t181635_ok,t181636_ok]
  decide +kernel
def t150971 : CertTree := (.conflictDup 0 3 6 8)
theorem t150971_ok : checkTreeNode 12 85 12 [3,1,11,10,8,0,6,9,0,2,5] [] [] t150971 = true := by
  decide +kernel
def t150970 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150970_ok : checkTreeNode 12 85 12 [3,1,0,10,8,0,6,9,0,2,5] [11] [] t150970 = true := by
  decide +kernel
def t150969 : CertTree := (.conflictDup 4 7 7 10)
theorem t150969_ok : checkTreeNode 12 85 12 [3,1,0,0,8,9,6,10,11,2,5] [] [] t150969 = true := by
  decide +kernel
def t150968 : CertTree := (.branch false t181631 [(2,t181632),(8,t181633)])
theorem t150968_ok : checkTreeNode 12 85 12 [3,1,0,11,8,9,6,10,0,2,5] [] [] t150968 = true := by
  dsimp only [t150968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181631_ok,t181632_ok,t181633_ok]
  decide +kernel
def t150967 : CertTree := (.conflictDup 0 3 5 7)
theorem t150967_ok : checkTreeNode 12 85 12 [3,1,11,0,8,9,6,10,0,2,5] [] [] t150967 = true := by
  decide +kernel
def t150966 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150966_ok : checkTreeNode 12 85 12 [3,1,0,0,8,9,6,10,0,2,5] [11] [] t150966 = true := by
  decide +kernel
def t150965 : CertTree := (.conflictDup 3 5 8 11)
theorem t150965_ok : checkTreeNode 12 85 12 [3,1,0,10,8,9,6,0,11,2,5] [] [] t150965 = true := by
  decide +kernel
def t150964 : CertTree := (.conflictDup 4 6 6 8)
theorem t150964_ok : checkTreeNode 12 85 12 [3,1,0,10,8,9,6,11,0,2,5] [] [] t150964 = true := by
  decide +kernel
def t150963 : CertTree := (.conflictDup 0 3 5 7)
theorem t150963_ok : checkTreeNode 12 85 12 [3,1,11,10,8,9,6,0,0,2,5] [] [] t150963 = true := by
  decide +kernel
def t150962 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150962_ok : checkTreeNode 12 85 12 [3,1,0,10,8,9,6,0,0,2,5] [11] [] t150962 = true := by
  decide +kernel
def t150961 : CertTree := (.branch false t181628 [(2,t181629),(5,t181630)])
theorem t150961_ok : checkTreeNode 12 85 12 [3,1,0,9,8,0,6,10,11,2,5] [] [] t150961 = true := by
  dsimp only [t150961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181628_ok,t181629_ok,t181630_ok]
  decide +kernel
def t150960 : CertTree := (.conflictDup 3 5 5 7)
theorem t150960_ok : checkTreeNode 12 85 12 [3,1,0,9,8,11,6,10,0,2,5] [] [] t150960 = true := by
  decide +kernel
def t150959 : CertTree := (.dual 8 [(1,p 0x5cb4a0524e4473143988),(1,p 0x318c)] [])
theorem t150959_ok : checkTreeNode 12 85 12 [3,1,11,9,8,0,6,10,0,2,5] [] [] t150959 = true := by
  decide +kernel
def t150958 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t150958_ok : checkTreeNode 12 85 12 [3,1,0,9,8,0,6,10,0,2,5] [11] [] t150958 = true := by
  decide +kernel
def t150957 : CertTree := (.conflictDup 4 6 8 11)
theorem t150957_ok : checkTreeNode 12 85 12 [3,1,0,9,8,10,6,0,11,2,5] [] [] t150957 = true := by
  decide +kernel
def t150956 : CertTree := (.conflictDup 3 5 6 8)
theorem t150956_ok : checkTreeNode 12 85 12 [3,1,0,9,8,10,6,11,0,2,5] [] [] t150956 = true := by
  decide +kernel
def t150955 : CertTree := (.conflictDup 0 4 4 7)
theorem t150955_ok : checkTreeNode 12 85 12 [3,1,11,9,8,10,6,0,0,2,5] [] [] t150955 = true := by
  decide +kernel
def t150954 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150954_ok : checkTreeNode 12 85 12 [3,1,0,9,8,10,6,0,0,2,5] [11] [] t150954 = true := by
  decide +kernel
def t111373 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t111373_ok : checkTreeNode 12 85 11 [3,1,0,0,0,9,6,8,10,2,5] [] [] t111373 = true := by
  decide +kernel
def t111372 : CertTree := (.branch false t151027 [(2,t151028),(3,t151029),(8,t151030)])
theorem t111372_ok : checkTreeNode 12 85 11 [3,1,0,0,10,9,6,8,0,2,5] [] [] t111372 = true := by
  dsimp only [t111372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151027_ok,t151028_ok,t151029_ok,t151030_ok]
  decide +kernel
def t111371 : CertTree := (.branch false t151023 [(2,t151024),(4,t151025),(8,t151026)])
theorem t111371_ok : checkTreeNode 12 85 11 [3,1,0,10,0,9,6,8,0,2,5] [] [] t111371 = true := by
  dsimp only [t111371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151023_ok,t151024_ok,t151025_ok,t151026_ok]
  decide +kernel
def t111370 : CertTree := (.conflictDup 0 3 6 8)
theorem t111370_ok : checkTreeNode 12 85 11 [3,1,10,0,0,9,6,8,0,2,5] [] [] t111370 = true := by
  decide +kernel
def t111369 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t111369_ok : checkTreeNode 12 85 11 [3,1,0,0,0,9,6,8,0,2,5] [10] [] t111369 = true := by
  decide +kernel
def t111368 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111368_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,6,8,10,2,5] [] [] t111368 = true := by
  decide +kernel
def t111367 : CertTree := (.branch false t151019 [(2,t151020),(3,t151021),(8,t151022)])
theorem t111367_ok : checkTreeNode 12 85 11 [3,1,0,0,9,10,6,8,0,2,5] [] [] t111367 = true := by
  dsimp only [t111367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151019_ok,t151020_ok,t151021_ok,t151022_ok]
  decide +kernel
def t111366 : CertTree := (.branch false t151015 [(2,t151016),(5,t151017),(8,t151018)])
theorem t111366_ok : checkTreeNode 12 85 11 [3,1,0,10,9,0,6,8,0,2,5] [] [] t111366 = true := by
  dsimp only [t111366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151015_ok,t151016_ok,t151017_ok,t151018_ok]
  decide +kernel
def t111365 : CertTree := (.conflictDup 0 3 6 8)
theorem t111365_ok : checkTreeNode 12 85 11 [3,1,10,0,9,0,6,8,0,2,5] [] [] t111365 = true := by
  decide +kernel
def t111364 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111364_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,6,8,0,2,5] [10] [] t111364 = true := by
  decide +kernel
def t111363 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111363_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,6,8,10,2,5] [] [] t111363 = true := by
  decide +kernel
def t111362 : CertTree := (.branch false t151011 [(2,t151012),(4,t151013),(8,t151014)])
theorem t111362_ok : checkTreeNode 12 85 11 [3,1,0,9,0,10,6,8,0,2,5] [] [] t111362 = true := by
  dsimp only [t111362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151011_ok,t151012_ok,t151013_ok,t151014_ok]
  decide +kernel
def t111361 : CertTree := (.branch false t151007 [(2,t151008),(5,t151009),(8,t151010)])
theorem t111361_ok : checkTreeNode 12 85 11 [3,1,0,9,10,0,6,8,0,2,5] [] [] t111361 = true := by
  dsimp only [t111361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151007_ok,t151008_ok,t151009_ok,t151010_ok]
  decide +kernel
def t111360 : CertTree := (.conflictDup 0 3 6 8)
theorem t111360_ok : checkTreeNode 12 85 11 [3,1,10,9,0,0,6,8,0,2,5] [] [] t111360 = true := by
  decide +kernel
def t111359 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111359_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,6,8,0,2,5] [10] [] t111359 = true := by
  decide +kernel
def t111358 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t111358_ok : checkTreeNode 12 85 11 [3,1,0,0,0,8,6,9,10,2,5] [] [] t111358 = true := by
  decide +kernel
def t111357 : CertTree := (.branch false t151003 [(2,t151004),(3,t151005),(8,t151006)])
theorem t111357_ok : checkTreeNode 12 85 11 [3,1,0,0,10,8,6,9,0,2,5] [] [] t111357 = true := by
  dsimp only [t111357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151003_ok,t151004_ok,t151005_ok,t151006_ok]
  decide +kernel
def t111356 : CertTree := (.branch false t150999 [(2,t151000),(4,t151001),(8,t151002)])
theorem t111356_ok : checkTreeNode 12 85 11 [3,1,0,10,0,8,6,9,0,2,5] [] [] t111356 = true := by
  dsimp only [t111356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150999_ok,t151000_ok,t151001_ok,t151002_ok]
  decide +kernel
def t111355 : CertTree := (.conflictDup 0 3 5 7)
theorem t111355_ok : checkTreeNode 12 85 11 [3,1,10,0,0,8,6,9,0,2,5] [] [] t111355 = true := by
  decide +kernel
def t111354 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t111354_ok : checkTreeNode 12 85 11 [3,1,0,0,0,8,6,9,0,2,5] [10] [] t111354 = true := by
  decide +kernel
def t111353 : CertTree := (.conflictDup 4 6 8 11)
theorem t111353_ok : checkTreeNode 12 85 11 [3,1,0,0,9,8,6,0,10,2,5] [] [] t111353 = true := by
  decide +kernel
def t111352 : CertTree := (.branch false t150995 [(2,t150996),(3,t150997),(8,t150998)])
theorem t111352_ok : checkTreeNode 12 85 11 [3,1,0,0,9,8,6,10,0,2,5] [] [] t111352 = true := by
  dsimp only [t111352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150995_ok,t150996_ok,t150997_ok,t150998_ok]
  decide +kernel
def t111351 : CertTree := (.branch false t150991 [(2,t150992),(7,t150993),(8,t150994)])
theorem t111351_ok : checkTreeNode 12 85 11 [3,1,0,10,9,8,6,0,0,2,5] [] [] t111351 = true := by
  dsimp only [t111351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150991_ok,t150992_ok,t150993_ok,t150994_ok]
  decide +kernel
def t111350 : CertTree := (.conflictDup 0 3 5 7)
theorem t111350_ok : checkTreeNode 12 85 11 [3,1,10,0,9,8,6,0,0,2,5] [] [] t111350 = true := by
  decide +kernel
def t111349 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111349_ok : checkTreeNode 12 85 11 [3,1,0,0,9,8,6,0,0,2,5] [10] [] t111349 = true := by
  decide +kernel
def t111348 : CertTree := (.branch false t150987 [(2,t150988),(4,t150989),(7,t150990)])
theorem t111348_ok : checkTreeNode 12 85 11 [3,1,0,9,0,8,6,0,10,2,5] [] [] t111348 = true := by
  dsimp only [t111348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150987_ok,t150988_ok,t150989_ok,t150990_ok]
  decide +kernel
def t111347 : CertTree := (.branch false t150983 [(2,t150984),(4,t150985),(8,t150986)])
theorem t111347_ok : checkTreeNode 12 85 11 [3,1,0,9,0,8,6,10,0,2,5] [] [] t111347 = true := by
  dsimp only [t111347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150983_ok,t150984_ok,t150985_ok,t150986_ok]
  decide +kernel
def t111346 : CertTree := (.branch false t150979 [(2,t150980),(7,t150981),(8,t150982)])
theorem t111346_ok : checkTreeNode 12 85 11 [3,1,0,9,10,8,6,0,0,2,5] [] [] t111346 = true := by
  dsimp only [t111346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150979_ok,t150980_ok,t150981_ok,t150982_ok]
  decide +kernel
def t111345 : CertTree := (.conflictDup 0 3 5 7)
theorem t111345_ok : checkTreeNode 12 85 11 [3,1,10,9,0,8,6,0,0,2,5] [] [] t111345 = true := by
  decide +kernel
def t111344 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111344_ok : checkTreeNode 12 85 11 [3,1,0,9,0,8,6,0,0,2,5] [10] [] t111344 = true := by
  decide +kernel
def t111343 : CertTree := (.conflictDup 6 8 8 11)
theorem t111343_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,6,10,9,2,5] [] [] t111343 = true := by
  decide +kernel
def t111342 : CertTree := (.conflictDup 5 7 8 11)
theorem t111342_ok : checkTreeNode 12 85 11 [3,1,0,0,8,10,6,0,9,2,5] [] [] t111342 = true := by
  decide +kernel
def t111341 : CertTree := (.advance 8 10 t150978)
theorem t111341_ok : checkTreeNode 12 85 11 [3,1,0,10,8,0,6,0,9,2,5] [] [] t111341 = true := by
  dsimp only [t111341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150978_ok]
  decide +kernel
def t111340 : CertTree := (.conflictDup 1 3 8 10)
theorem t111340_ok : checkTreeNode 12 85 11 [3,1,10,0,8,0,6,0,9,2,5] [] [] t111340 = true := by
  decide +kernel
def t111339 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t111339_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,6,0,9,2,5] [10] [] t111339 = true := by
  decide +kernel
def t111338 : CertTree := (.dual 10002 [(909,p 0x890628d2c518820c2),(455,p 0x890628d24418820c2),(454,p 0x318c)] [])
theorem t111338_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,6,9,10,2,5] [] [] t111338 = true := by
  decide +kernel
def t111337 : CertTree := (.branch false t150974 [(2,t150975),(3,t150976),(8,t150977)])
theorem t111337_ok : checkTreeNode 12 85 11 [3,1,0,0,8,10,6,9,0,2,5] [] [] t111337 = true := by
  dsimp only [t111337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150974_ok,t150975_ok,t150976_ok,t150977_ok]
  decide +kernel
def t111336 : CertTree := (.branch false t150970 [(2,t150971),(5,t150972),(8,t150973)])
theorem t111336_ok : checkTreeNode 12 85 11 [3,1,0,10,8,0,6,9,0,2,5] [] [] t111336 = true := by
  dsimp only [t111336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150970_ok,t150971_ok,t150972_ok,t150973_ok]
  decide +kernel
def t111335 : CertTree := (.dual 2 [(1,p 0x1494863182108),(1,p 0x63182108)] [])
theorem t111335_ok : checkTreeNode 12 85 11 [3,1,10,0,8,0,6,9,0,2,5] [] [] t111335 = true := by
  decide +kernel
def t111334 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111334_ok : checkTreeNode 12 85 11 [3,1,0,0,8,0,6,9,0,2,5] [10] [] t111334 = true := by
  decide +kernel
def t111333 : CertTree := (.conflictDup 4 6 8 11)
theorem t111333_ok : checkTreeNode 12 85 11 [3,1,0,0,8,9,6,0,10,2,5] [] [] t111333 = true := by
  decide +kernel
def t111332 : CertTree := (.branch false t150966 [(2,t150967),(3,t150968),(8,t150969)])
theorem t111332_ok : checkTreeNode 12 85 11 [3,1,0,0,8,9,6,10,0,2,5] [] [] t111332 = true := by
  dsimp only [t111332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150966_ok,t150967_ok,t150968_ok,t150969_ok]
  decide +kernel
def t111331 : CertTree := (.branch false t150962 [(2,t150963),(7,t150964),(8,t150965)])
theorem t111331_ok : checkTreeNode 12 85 11 [3,1,0,10,8,9,6,0,0,2,5] [] [] t111331 = true := by
  dsimp only [t111331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150962_ok,t150963_ok,t150964_ok,t150965_ok]
  decide +kernel
def t111330 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t111330_ok : checkTreeNode 12 85 11 [3,1,10,0,8,9,6,0,0,2,5] [] [] t111330 = true := by
  decide +kernel
def t111329 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111329_ok : checkTreeNode 12 85 11 [3,1,0,0,8,9,6,0,0,2,5] [10] [] t111329 = true := by
  decide +kernel
def t111328 : CertTree := (.conflictDup 3 5 8 11)
theorem t111328_ok : checkTreeNode 12 85 11 [3,1,0,9,8,0,6,0,10,2,5] [] [] t111328 = true := by
  decide +kernel
def t111327 : CertTree := (.branch false t150958 [(2,t150959),(5,t150960),(8,t150961)])
theorem t111327_ok : checkTreeNode 12 85 11 [3,1,0,9,8,0,6,10,0,2,5] [] [] t111327 = true := by
  dsimp only [t111327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150958_ok,t150959_ok,t150960_ok,t150961_ok]
  decide +kernel
def t111326 : CertTree := (.branch false t150954 [(2,t150955),(7,t150956),(8,t150957)])
theorem t111326_ok : checkTreeNode 12 85 11 [3,1,0,9,8,10,6,0,0,2,5] [] [] t111326 = true := by
  dsimp only [t111326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150954_ok,t150955_ok,t150956_ok,t150957_ok]
  decide +kernel
def t111325 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t111325_ok : checkTreeNode 12 85 11 [3,1,10,9,8,0,6,0,0,2,5] [] [] t111325 = true := by
  decide +kernel
def t111324 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111324_ok : checkTreeNode 12 85 11 [3,1,0,9,8,0,6,0,0,2,5] [10] [] t111324 = true := by
  decide +kernel
def t73076 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t73076_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,6,8,9,2,5] [] [] t73076 = true := by
  decide +kernel
def t73075 : CertTree := (.branch false t111369 [(2,t111370),(3,t111371),(4,t111372),(8,t111373)])
theorem t73075_ok : checkTreeNode 12 85 10 [3,1,0,0,0,9,6,8,0,2,5] [] [] t73075 = true := by
  dsimp only [t73075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111369_ok,t111370_ok,t111371_ok,t111372_ok,t111373_ok]
  decide +kernel
def t73074 : CertTree := (.branch false t111364 [(2,t111365),(3,t111366),(5,t111367),(8,t111368)])
theorem t73074_ok : checkTreeNode 12 85 10 [3,1,0,0,9,0,6,8,0,2,5] [] [] t73074 = true := by
  dsimp only [t73074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111364_ok,t111365_ok,t111366_ok,t111367_ok,t111368_ok]
  decide +kernel
def t73073 : CertTree := (.branch false t111359 [(2,t111360),(4,t111361),(5,t111362),(8,t111363)])
theorem t73073_ok : checkTreeNode 12 85 10 [3,1,0,9,0,0,6,8,0,2,5] [] [] t73073 = true := by
  dsimp only [t73073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111359_ok,t111360_ok,t111361_ok,t111362_ok,t111363_ok]
  decide +kernel
def t73072 : CertTree := (.dual 2 [(1,p 0xa4a46962108),(1,p 0x6962108)] [])
theorem t73072_ok : checkTreeNode 12 85 10 [3,1,9,0,0,0,6,8,0,2,5] [] [] t73072 = true := by
  decide +kernel
def t73071 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t73071_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,6,8,0,2,5] [9] [] t73071 = true := by
  decide +kernel
def t73070 : CertTree := (.dual 2 [(1,p 0x21081648e18c4),(1,p 0x2108162108)] [])
theorem t73070_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,6,0,9,2,5] [] [] t73070 = true := by
  decide +kernel
def t73069 : CertTree := (.branch false t111354 [(2,t111355),(3,t111356),(4,t111357),(8,t111358)])
theorem t73069_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,6,9,0,2,5] [] [] t73069 = true := by
  dsimp only [t73069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111354_ok,t111355_ok,t111356_ok,t111357_ok,t111358_ok]
  decide +kernel
def t73068 : CertTree := (.branch false t111349 [(2,t111350),(3,t111351),(7,t111352),(8,t111353)])
theorem t73068_ok : checkTreeNode 12 85 10 [3,1,0,0,9,8,6,0,0,2,5] [] [] t73068 = true := by
  dsimp only [t73068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111349_ok,t111350_ok,t111351_ok,t111352_ok,t111353_ok]
  decide +kernel
def t73067 : CertTree := (.branch false t111344 [(2,t111345),(4,t111346),(7,t111347),(8,t111348)])
theorem t73067_ok : checkTreeNode 12 85 10 [3,1,0,9,0,8,6,0,0,2,5] [] [] t73067 = true := by
  dsimp only [t73067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111344_ok,t111345_ok,t111346_ok,t111347_ok,t111348_ok]
  decide +kernel
def t73066 : CertTree := (.dual 2 [(1,p 0x152108162108),(1,p 0x2108162108)] [])
theorem t73066_ok : checkTreeNode 12 85 10 [3,1,9,0,0,8,6,0,0,2,5] [] [] t73066 = true := by
  decide +kernel
def t73065 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t73065_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,6,0,0,2,5] [9] [] t73065 = true := by
  decide +kernel
def t73064 : CertTree := (.branch false t111339 [(2,t111340),(3,t111341),(5,t111342),(7,t111343)])
theorem t73064_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,6,0,9,2,5] [] [] t73064 = true := by
  dsimp only [t73064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111339_ok,t111340_ok,t111341_ok,t111342_ok,t111343_ok]
  decide +kernel
def t73063 : CertTree := (.branch false t111334 [(2,t111335),(3,t111336),(5,t111337),(8,t111338)])
theorem t73063_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,6,9,0,2,5] [] [] t73063 = true := by
  dsimp only [t73063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111334_ok,t111335_ok,t111336_ok,t111337_ok,t111338_ok]
  decide +kernel
def t73062 : CertTree := (.branch false t111329 [(2,t111330),(3,t111331),(7,t111332),(8,t111333)])
theorem t73062_ok : checkTreeNode 12 85 10 [3,1,0,0,8,9,6,0,0,2,5] [] [] t73062 = true := by
  dsimp only [t73062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111329_ok,t111330_ok,t111331_ok,t111332_ok,t111333_ok]
  decide +kernel
def t73061 : CertTree := (.branch false t111324 [(2,t111325),(5,t111326),(7,t111327),(8,t111328)])
theorem t73061_ok : checkTreeNode 12 85 10 [3,1,0,9,8,0,6,0,0,2,5] [] [] t73061 = true := by
  dsimp only [t73061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111324_ok,t111325_ok,t111326_ok,t111327_ok,t111328_ok]
  decide +kernel
def t73060 : CertTree := (.dual 2 [(1,p 0xa9084063182108),(1,p 0x1084063182108)] [])
theorem t73060_ok : checkTreeNode 12 85 10 [3,1,9,0,8,0,6,0,0,2,5] [] [] t73060 = true := by
  decide +kernel
def t73059 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t73059_ok : checkTreeNode 12 85 10 [3,1,0,0,8,0,6,0,0,2,5] [9] [] t73059 = true := by
  decide +kernel
def t40378 : CertTree := (.dual 10000 [(64,p 0x175d344f18a40c51852882942),(1019,p 0x5d74d13c62902946),(63,p 0x5d34d13c62902946),(128,p 0x2e9a289e2948),(382,p 0x2e8a279a2948),(446,p 0x9a279a314a),(382,p 0x2279a294a)] [])
theorem t40378_ok : checkTreeNode 12 85 9 [3,1,8,6,0,0,0,0,0,5,2] [] [] t40378 = true := by
  decide +kernel
def t40377 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t40377_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,0,0,0,5,2] [8] [] t40377 = true := by
  decide +kernel
def t39466 : CertTree := (.dual 2 [(1,p 0x842069648e18c4),(1,p 0x84206962108)] [])
theorem t39466_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,6,0,8,2,5] [] [] t39466 = true := by
  decide +kernel
def t39465 : CertTree := (.branch false t73071 [(2,t73072),(3,t73073),(4,t73074),(5,t73075),(8,t73076)])
theorem t39465_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,6,8,0,2,5] [] [] t39465 = true := by
  dsimp only [t39465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73071_ok,t73072_ok,t73073_ok,t73074_ok,t73075_ok,t73076_ok]
  decide +kernel
def t39464 : CertTree := (.branch false t73065 [(2,t73066),(3,t73067),(4,t73068),(7,t73069),(8,t73070)])
theorem t39464_ok : checkTreeNode 12 85 9 [3,1,0,0,0,8,6,0,0,2,5] [] [] t39464 = true := by
  dsimp only [t39464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73065_ok,t73066_ok,t73067_ok,t73068_ok,t73069_ok,t73070_ok]
  decide +kernel
def t39463 : CertTree := (.branch false t73059 [(2,t73060),(3,t73061),(5,t73062),(7,t73063),(8,t73064)])
theorem t39463_ok : checkTreeNode 12 85 9 [3,1,0,0,8,0,6,0,0,2,5] [] [] t39463 = true := by
  dsimp only [t39463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73059_ok,t73060_ok,t73061_ok,t73062_ok,t73063_ok,t73064_ok]
  decide +kernel
end Pure12L85
