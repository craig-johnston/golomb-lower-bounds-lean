import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228795 : CertTree := (.conflictDup 0 4 7 10)
theorem t228795_ok : checkTreeNode 11 72 17 [1,4,9,12,11,6,2,16,7,3] [15] [] t228795 = true := by
  decide +kernel
def t228794 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228794_ok : checkTreeNode 11 72 17 [1,4,9,12,11,6,2,0,7,3] [16,15] [] t228794 = true := by
  decide +kernel
def t226366 : CertTree := (.conflictDup 1 4 7 10)
theorem t226366_ok : checkTreeNode 11 72 16 [1,4,9,12,11,6,2,15,7,3] [] [] t226366 = true := by
  decide +kernel
def t226365 : CertTree := (.branch false t228794 [(7,t228795)])
theorem t226365_ok : checkTreeNode 11 72 16 [1,4,9,12,11,6,2,0,7,3] [15] [] t226365 = true := by
  dsimp only [t226365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228794_ok,t228795_ok]
  decide +kernel
def t221515 : CertTree := (.conflictDup 5 7 7 9)
theorem t221515_ok : checkTreeNode 11 72 15 [1,4,7,0,9,14,2,6,10,3] [] [] t221515 = true := by
  decide +kernel
def t221514 : CertTree := (.conflictDup 2 4 6 10)
theorem t221514_ok : checkTreeNode 11 72 15 [1,4,7,14,9,0,2,6,10,3] [] [] t221514 = true := by
  decide +kernel
def t221513 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t221513_ok : checkTreeNode 11 72 15 [1,4,7,0,9,0,2,6,10,3] [14] [] t221513 = true := by
  decide +kernel
def t221512 : CertTree := (.branch false t226365 [(7,t226366)])
theorem t221512_ok : checkTreeNode 11 72 15 [1,4,9,12,11,6,2,0,7,3] [] [] t221512 = true := by
  dsimp only [t221512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226365_ok,t226366_ok]
  decide +kernel
def t221511 : CertTree := (.conflictDup 2 4 6 8)
theorem t221511_ok : checkTreeNode 11 72 15 [1,4,7,9,0,6,2,14,10,3] [] [] t221511 = true := by
  decide +kernel
def t221510 : CertTree := (.conflictDup 1 4 4 6)
theorem t221510_ok : checkTreeNode 11 72 15 [1,4,7,9,14,6,2,0,10,3] [] [] t221510 = true := by
  decide +kernel
def t221509 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t221509_ok : checkTreeNode 11 72 15 [1,4,7,9,0,6,2,0,10,3] [14] [] t221509 = true := by
  decide +kernel
def t210341 : CertTree := (.conflictDup 4 6 8 10)
theorem t210341_ok : checkTreeNode 11 72 14 [1,4,10,12,7,9,2,6,13,3] [] [] t210341 = true := by
  decide +kernel
def t210340 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t210340_ok : checkTreeNode 11 72 14 [1,4,10,12,7,9,2,6,0,3] [13] [] t210340 = true := by
  decide +kernel
def t210339 : CertTree := (.branch false t221513 [(3,t221514),(5,t221515)])
theorem t210339_ok : checkTreeNode 11 72 14 [1,4,7,0,9,0,2,6,10,3] [] [] t210339 = true := by
  dsimp only [t210339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221513_ok,t221514_ok,t221515_ok]
  decide +kernel
def t210338 : CertTree := (.conflictDup 0 4 7 10)
theorem t210338_ok : checkTreeNode 11 72 14 [1,4,7,10,9,0,2,6,13,3] [] [] t210338 = true := by
  decide +kernel
def t210337 : CertTree := (.conflictDup 1 4 5 8)
theorem t210337_ok : checkTreeNode 11 72 14 [1,4,7,10,9,13,2,6,0,3] [] [] t210337 = true := by
  decide +kernel
def t210336 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t210336_ok : checkTreeNode 11 72 14 [1,4,7,10,9,0,2,6,0,3] [13] [] t210336 = true := by
  decide +kernel
def t210335 : CertTree := (.conflictDup 2 4 8 10)
theorem t210335_ok : checkTreeNode 11 72 14 [1,4,7,9,10,0,2,6,13,3] [] [] t210335 = true := by
  decide +kernel
def t210334 : CertTree := (.conflictDup 0 4 5 8)
theorem t210334_ok : checkTreeNode 11 72 14 [1,4,7,9,10,13,2,6,0,3] [] [] t210334 = true := by
  decide +kernel
def t210333 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t210333_ok : checkTreeNode 11 72 14 [1,4,7,9,10,0,2,6,0,3] [13] [] t210333 = true := by
  decide +kernel
def t210332 : CertTree := (.advance 0 3 t221512)
theorem t210332_ok : checkTreeNode 11 72 14 [1,4,9,12,11,6,2,0,7,3] [] [] t210332 = true := by
  dsimp only [t210332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221512_ok]
  decide +kernel
def t210331 : CertTree := (.branch false t221509 [(4,t221510),(7,t221511)])
theorem t210331_ok : checkTreeNode 11 72 14 [1,4,7,9,0,6,2,0,10,3] [] [] t210331 = true := by
  dsimp only [t210331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221509_ok,t221510_ok,t221511_ok]
  decide +kernel
def t188656 : CertTree := (.conflictDup 5 8 8 10)
theorem t188656_ok : checkTreeNode 11 72 13 [1,4,0,11,10,7,2,6,12,3] [] [] t188656 = true := by
  decide +kernel
def t188655 : CertTree := (.conflictDup 0 3 4 6)
theorem t188655_ok : checkTreeNode 11 72 13 [1,4,12,11,10,7,2,6,0,3] [] [] t188655 = true := by
  decide +kernel
def t188654 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188654_ok : checkTreeNode 11 72 13 [1,4,0,11,10,7,2,6,0,3] [12] [] t188654 = true := by
  decide +kernel
def t188653 : CertTree := (.conflictDup 3 5 6 10)
theorem t188653_ok : checkTreeNode 11 72 13 [1,4,0,10,12,7,2,6,11,3] [] [] t188653 = true := by
  decide +kernel
def t188652 : CertTree := (.conflictDup 0 3 7 9)
theorem t188652_ok : checkTreeNode 11 72 13 [1,4,12,10,0,7,2,6,11,3] [] [] t188652 = true := by
  decide +kernel
def t188651 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188651_ok : checkTreeNode 11 72 13 [1,4,0,10,0,7,2,6,11,3] [12] [] t188651 = true := by
  decide +kernel
def t188650 : CertTree := (.conflictDup 5 8 8 10)
theorem t188650_ok : checkTreeNode 11 72 13 [1,4,0,10,11,7,2,6,12,3] [] [] t188650 = true := by
  decide +kernel
def t188649 : CertTree := (.conflictDup 1 4 4 8)
theorem t188649_ok : checkTreeNode 11 72 13 [1,4,12,10,11,7,2,6,0,3] [] [] t188649 = true := by
  decide +kernel
def t188648 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188648_ok : checkTreeNode 11 72 13 [1,4,0,10,11,7,2,6,0,3] [12] [] t188648 = true := by
  decide +kernel
def t188647 : CertTree := (.conflictDup 0 3 8 10)
theorem t188647_ok : checkTreeNode 11 72 13 [1,4,10,0,7,9,2,6,12,3] [] [] t188647 = true := by
  decide +kernel
def t188646 : CertTree := (.branch false t210340 [(8,t210341)])
theorem t188646_ok : checkTreeNode 11 72 13 [1,4,10,12,7,9,2,6,0,3] [] [] t188646 = true := by
  dsimp only [t188646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210340_ok,t210341_ok]
  decide +kernel
def t188645 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t188645_ok : checkTreeNode 11 72 13 [1,4,10,0,7,9,2,6,0,3] [12] [] t188645 = true := by
  decide +kernel
def t188644 : CertTree := (.conflictDup 3 5 7 10)
theorem t188644_ok : checkTreeNode 11 72 13 [1,4,0,7,12,9,2,6,10,3] [] [] t188644 = true := by
  decide +kernel
def t188643 : CertTree := (.conflictDup 2 4 7 10)
theorem t188643_ok : checkTreeNode 11 72 13 [1,4,12,7,0,9,2,6,10,3] [] [] t188643 = true := by
  decide +kernel
def t188642 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188642_ok : checkTreeNode 11 72 13 [1,4,0,7,0,9,2,6,10,3] [12] [] t188642 = true := by
  decide +kernel
def t188641 : CertTree := (.advance 8 10 t210339)
theorem t188641_ok : checkTreeNode 11 72 13 [1,4,7,0,9,0,2,6,10,3] [] [] t188641 = true := by
  dsimp only [t188641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210339_ok]
  decide +kernel
def t188640 : CertTree := (.branch false t210336 [(5,t210337),(8,t210338)])
theorem t188640_ok : checkTreeNode 11 72 13 [1,4,7,10,9,0,2,6,0,3] [] [] t188640 = true := by
  dsimp only [t188640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210336_ok,t210337_ok,t210338_ok]
  decide +kernel
def t188639 : CertTree := (.branch false t210333 [(5,t210334),(8,t210335)])
theorem t188639_ok : checkTreeNode 11 72 13 [1,4,7,9,10,0,2,6,0,3] [] [] t188639 = true := by
  dsimp only [t188639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210333_ok,t210334_ok,t210335_ok]
  decide +kernel
def t188638 : CertTree := (.conflictDup 3 5 7 10)
theorem t188638_ok : checkTreeNode 11 72 13 [1,4,0,12,9,6,2,11,7,3] [] [] t188638 = true := by
  decide +kernel
def t188637 : CertTree := (.conflictDup 0 3 4 7)
theorem t188637_ok : checkTreeNode 11 72 13 [1,4,12,0,9,6,2,11,7,3] [] [] t188637 = true := by
  decide +kernel
def t188636 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t188636_ok : checkTreeNode 11 72 13 [1,4,0,0,9,6,2,11,7,3] [12] [] t188636 = true := by
  decide +kernel
def t188635 : CertTree := (.conflictDup 3 5 5 8)
theorem t188635_ok : checkTreeNode 11 72 13 [1,4,0,11,9,6,2,12,7,3] [] [] t188635 = true := by
  decide +kernel
def t188634 : CertTree := (.conflictDup 0 3 4 7)
theorem t188634_ok : checkTreeNode 11 72 13 [1,4,12,11,9,6,2,0,7,3] [] [] t188634 = true := by
  decide +kernel
def t188633 : CertTree := (.dual 10 [(1,p 0xa94838a418420a2c418820c2)] [])
theorem t188633_ok : checkTreeNode 11 72 13 [1,4,0,11,9,6,2,0,7,3] [12] [] t188633 = true := by
  decide +kernel
def t188632 : CertTree := (.conflictDup 3 5 7 10)
theorem t188632_ok : checkTreeNode 11 72 13 [1,4,0,9,12,6,2,11,7,3] [] [] t188632 = true := by
  decide +kernel
def t188631 : CertTree := (.conflictDup 2 4 7 10)
theorem t188631_ok : checkTreeNode 11 72 13 [1,4,12,9,0,6,2,11,7,3] [] [] t188631 = true := by
  decide +kernel
def t188630 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188630_ok : checkTreeNode 11 72 13 [1,4,0,9,0,6,2,11,7,3] [12] [] t188630 = true := by
  decide +kernel
def t188629 : CertTree := (.conflictDup 4 7 7 9)
theorem t188629_ok : checkTreeNode 11 72 13 [1,4,0,9,11,6,2,12,7,3] [] [] t188629 = true := by
  decide +kernel
def t188628 : CertTree := (.conflictDup 0 3 4 6)
theorem t188628_ok : checkTreeNode 11 72 13 [1,4,12,9,11,6,2,0,7,3] [] [] t188628 = true := by
  decide +kernel
def t188627 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2)] [])
theorem t188627_ok : checkTreeNode 11 72 13 [1,4,0,9,11,6,2,0,7,3] [12] [] t188627 = true := by
  decide +kernel
def t188626 : CertTree := (.conflictDup 1 4 6 10)
theorem t188626_ok : checkTreeNode 11 72 13 [1,4,11,9,0,6,2,12,7,3] [] [] t188626 = true := by
  decide +kernel
def t188625 : CertTree := (.conflictDup 2 4 4 7)
theorem t188625_ok : checkTreeNode 11 72 13 [1,4,11,9,12,6,2,0,7,3] [] [] t188625 = true := by
  decide +kernel
def t188624 : CertTree := (.dual 8 [(1,p 0x2a520e25061e3948),(2,p 0x294a)] [])
theorem t188624_ok : checkTreeNode 11 72 13 [1,4,11,9,0,6,2,0,7,3] [12] [] t188624 = true := by
  decide +kernel
def t188623 : CertTree := (.conflictDup 4 7 7 9)
theorem t188623_ok : checkTreeNode 11 72 13 [1,4,9,0,11,6,2,12,7,3] [] [] t188623 = true := by
  decide +kernel
def t188622 : CertTree := (.advance 1 3 t210332)
theorem t188622_ok : checkTreeNode 11 72 13 [1,4,9,12,11,6,2,0,7,3] [] [] t188622 = true := by
  dsimp only [t188622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210332_ok]
  decide +kernel
def t188621 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e2106122106),(6666,p 0x2108)] [])
theorem t188621_ok : checkTreeNode 11 72 13 [1,4,9,0,11,6,2,0,7,3] [12] [] t188621 = true := by
  decide +kernel
def t188620 : CertTree := (.conflictDup 1 4 6 10)
theorem t188620_ok : checkTreeNode 11 72 13 [1,4,9,11,0,6,2,12,7,3] [] [] t188620 = true := by
  decide +kernel
def t188619 : CertTree := (.conflictDup 2 4 4 7)
theorem t188619_ok : checkTreeNode 11 72 13 [1,4,9,11,12,6,2,0,7,3] [] [] t188619 = true := by
  decide +kernel
def t188618 : CertTree := (.dual 10 [(1,p 0x2a520e25061e3948),(2,p 0x8420314a)] [])
theorem t188618_ok : checkTreeNode 11 72 13 [1,4,9,11,0,6,2,0,7,3] [12] [] t188618 = true := by
  decide +kernel
def t188617 : CertTree := (.conflictDup 5 8 8 10)
theorem t188617_ok : checkTreeNode 11 72 13 [1,4,0,11,10,6,2,7,12,3] [] [] t188617 = true := by
  decide +kernel
def t188616 : CertTree := (.conflictDup 1 3 4 6)
theorem t188616_ok : checkTreeNode 11 72 13 [1,4,12,11,10,6,2,7,0,3] [] [] t188616 = true := by
  decide +kernel
def t188615 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188615_ok : checkTreeNode 11 72 13 [1,4,0,11,10,6,2,7,0,3] [12] [] t188615 = true := by
  decide +kernel
def t188614 : CertTree := (.conflictDup 4 6 7 9)
theorem t188614_ok : checkTreeNode 11 72 13 [1,4,0,10,12,6,2,7,11,3] [] [] t188614 = true := by
  decide +kernel
def t188613 : CertTree := (.conflictDup 1 4 5 9)
theorem t188613_ok : checkTreeNode 11 72 13 [1,4,12,10,0,6,2,7,11,3] [] [] t188613 = true := by
  decide +kernel
def t188612 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188612_ok : checkTreeNode 11 72 13 [1,4,0,10,0,6,2,7,11,3] [12] [] t188612 = true := by
  decide +kernel
def t188611 : CertTree := (.conflictDup 5 8 8 10)
theorem t188611_ok : checkTreeNode 11 72 13 [1,4,0,10,11,6,2,7,12,3] [] [] t188611 = true := by
  decide +kernel
def t188610 : CertTree := (.conflictDup 1 4 4 8)
theorem t188610_ok : checkTreeNode 11 72 13 [1,4,12,10,11,6,2,7,0,3] [] [] t188610 = true := by
  decide +kernel
def t188609 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t188609_ok : checkTreeNode 11 72 13 [1,4,0,10,11,6,2,7,0,3] [12] [] t188609 = true := by
  decide +kernel
def t188608 : CertTree := (.conflictDup 3 5 7 9)
theorem t188608_ok : checkTreeNode 11 72 13 [1,4,0,7,12,6,2,9,10,3] [] [] t188608 = true := by
  decide +kernel
def t188607 : CertTree := (.conflictDup 2 4 7 9)
theorem t188607_ok : checkTreeNode 11 72 13 [1,4,12,7,0,6,2,9,10,3] [] [] t188607 = true := by
  decide +kernel
def t188606 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188606_ok : checkTreeNode 11 72 13 [1,4,0,7,0,6,2,9,10,3] [12] [] t188606 = true := by
  decide +kernel
def t188605 : CertTree := (.advance 8 10 t210331)
theorem t188605_ok : checkTreeNode 11 72 13 [1,4,7,9,0,6,2,0,10,3] [] [] t188605 = true := by
  dsimp only [t188605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210331_ok]
  decide +kernel
def t158231 : CertTree := (.conflictDup 4 6 7 9)
theorem t158231_ok : checkTreeNode 11 72 12 [1,4,0,0,10,7,2,6,11,3] [] [] t158231 = true := by
  decide +kernel
def t158230 : CertTree := (.branch false t188654 [(2,t188655),(8,t188656)])
theorem t158230_ok : checkTreeNode 11 72 12 [1,4,0,11,10,7,2,6,0,3] [] [] t158230 = true := by
  dsimp only [t158230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188654_ok,t188655_ok,t188656_ok]
  decide +kernel
def t158229 : CertTree := (.conflictDup 1 3 5 8)
theorem t158229_ok : checkTreeNode 11 72 12 [1,4,11,0,10,7,2,6,0,3] [] [] t158229 = true := by
  decide +kernel
def t158228 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t158228_ok : checkTreeNode 11 72 12 [1,4,0,0,10,7,2,6,0,3] [11] [] t158228 = true := by
  decide +kernel
def t158227 : CertTree := (.branch false t188651 [(2,t188652),(4,t188653)])
theorem t158227_ok : checkTreeNode 11 72 12 [1,4,0,10,0,7,2,6,11,3] [] [] t158227 = true := by
  dsimp only [t158227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188651_ok,t188652_ok,t188653_ok]
  decide +kernel
def t158226 : CertTree := (.branch false t188648 [(2,t188649),(8,t188650)])
theorem t158226_ok : checkTreeNode 11 72 12 [1,4,0,10,11,7,2,6,0,3] [] [] t158226 = true := by
  dsimp only [t158226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188648_ok,t188649_ok,t188650_ok]
  decide +kernel
def t158225 : CertTree := (.conflictDup 1 3 5 8)
theorem t158225_ok : checkTreeNode 11 72 12 [1,4,11,10,0,7,2,6,0,3] [] [] t158225 = true := by
  decide +kernel
def t158224 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t158224_ok : checkTreeNode 11 72 12 [1,4,0,10,0,7,2,6,0,3] [11] [] t158224 = true := by
  decide +kernel
def t158223 : CertTree := (.branch false t188645 [(3,t188646),(8,t188647)])
theorem t158223_ok : checkTreeNode 11 72 12 [1,4,10,0,7,9,2,6,0,3] [] [] t158223 = true := by
  dsimp only [t158223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188645_ok,t188646_ok,t188647_ok]
  decide +kernel
def t158222 : CertTree := (.conflictDup 4 6 7 9)
theorem t158222_ok : checkTreeNode 11 72 12 [1,4,0,9,7,10,2,6,11,3] [] [] t158222 = true := by
  decide +kernel
def t158221 : CertTree := (.conflictDup 0 4 4 8)
theorem t158221_ok : checkTreeNode 11 72 12 [1,4,11,9,7,10,2,6,0,3] [] [] t158221 = true := by
  decide +kernel
def t158220 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158220_ok : checkTreeNode 11 72 12 [1,4,0,9,7,10,2,6,0,3] [11] [] t158220 = true := by
  decide +kernel
def t158219 : CertTree := (.conflictDup 1 3 8 10)
theorem t158219_ok : checkTreeNode 11 72 12 [1,4,10,9,7,0,2,6,11,3] [] [] t158219 = true := by
  decide +kernel
def t158218 : CertTree := (.conflictDup 2 4 5 8)
theorem t158218_ok : checkTreeNode 11 72 12 [1,4,10,9,7,11,2,6,0,3] [] [] t158218 = true := by
  decide +kernel
def t158217 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158217_ok : checkTreeNode 11 72 12 [1,4,10,9,7,0,2,6,0,3] [11] [] t158217 = true := by
  decide +kernel
def t158216 : CertTree := (.conflictDup 0 3 8 10)
theorem t158216_ok : checkTreeNode 11 72 12 [1,4,9,0,7,10,2,6,11,3] [] [] t158216 = true := by
  decide +kernel
def t158215 : CertTree := (.conflictDup 3 5 5 8)
theorem t158215_ok : checkTreeNode 11 72 12 [1,4,9,11,7,10,2,6,0,3] [] [] t158215 = true := by
  decide +kernel
def t158214 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t158214_ok : checkTreeNode 11 72 12 [1,4,9,0,7,10,2,6,0,3] [11] [] t158214 = true := by
  decide +kernel
def t158213 : CertTree := (.conflictDup 0 3 8 10)
theorem t158213_ok : checkTreeNode 11 72 12 [1,4,9,10,7,0,2,6,11,3] [] [] t158213 = true := by
  decide +kernel
def t158212 : CertTree := (.conflictDup 2 4 5 8)
theorem t158212_ok : checkTreeNode 11 72 12 [1,4,9,10,7,11,2,6,0,3] [] [] t158212 = true := by
  decide +kernel
def t158211 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158211_ok : checkTreeNode 11 72 12 [1,4,9,10,7,0,2,6,0,3] [11] [] t158211 = true := by
  decide +kernel
def t158210 : CertTree := (.branch false t188642 [(2,t188643),(4,t188644)])
theorem t158210_ok : checkTreeNode 11 72 12 [1,4,0,7,0,9,2,6,10,3] [] [] t158210 = true := by
  dsimp only [t158210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188642_ok,t188643_ok,t188644_ok]
  decide +kernel
def t158209 : CertTree := (.conflictDup 4 6 6 9)
theorem t158209_ok : checkTreeNode 11 72 12 [1,4,0,7,9,10,2,6,11,3] [] [] t158209 = true := by
  decide +kernel
def t158208 : CertTree := (.conflictDup 2 4 5 8)
theorem t158208_ok : checkTreeNode 11 72 12 [1,4,11,7,9,10,2,6,0,3] [] [] t158208 = true := by
  decide +kernel
def t158207 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158207_ok : checkTreeNode 11 72 12 [1,4,0,7,9,10,2,6,0,3] [11] [] t158207 = true := by
  decide +kernel
def t158206 : CertTree := (.conflictDup 1 3 8 10)
theorem t158206_ok : checkTreeNode 11 72 12 [1,4,10,7,9,0,2,6,11,3] [] [] t158206 = true := by
  decide +kernel
def t158205 : CertTree := (.conflictDup 0 4 4 7)
theorem t158205_ok : checkTreeNode 11 72 12 [1,4,10,7,9,11,2,6,0,3] [] [] t158205 = true := by
  decide +kernel
def t158204 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158204_ok : checkTreeNode 11 72 12 [1,4,10,7,9,0,2,6,0,3] [11] [] t158204 = true := by
  decide +kernel
def t158203 : CertTree := (.conflictDup 0 3 8 10)
theorem t158203_ok : checkTreeNode 11 72 12 [1,4,9,7,0,10,2,6,11,3] [] [] t158203 = true := by
  decide +kernel
def t158202 : CertTree := (.conflictDup 3 5 5 8)
theorem t158202_ok : checkTreeNode 11 72 12 [1,4,9,7,11,10,2,6,0,3] [] [] t158202 = true := by
  decide +kernel
def t158201 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t158201_ok : checkTreeNode 11 72 12 [1,4,9,7,0,10,2,6,0,3] [11] [] t158201 = true := by
  decide +kernel
def t158200 : CertTree := (.conflictDup 0 3 8 10)
theorem t158200_ok : checkTreeNode 11 72 12 [1,4,9,7,10,0,2,6,11,3] [] [] t158200 = true := by
  decide +kernel
def t158199 : CertTree := (.conflictDup 1 3 5 7)
theorem t158199_ok : checkTreeNode 11 72 12 [1,4,9,7,10,11,2,6,0,3] [] [] t158199 = true := by
  decide +kernel
def t158198 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t158198_ok : checkTreeNode 11 72 12 [1,4,9,7,10,0,2,6,0,3] [11] [] t158198 = true := by
  decide +kernel
def t158197 : CertTree := (.advance 0 3 t188641)
theorem t158197_ok : checkTreeNode 11 72 12 [1,4,7,0,9,0,2,6,10,3] [] [] t158197 = true := by
  dsimp only [t158197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188641_ok]
  decide +kernel
def t158196 : CertTree := (.advance 0 3 t188640)
theorem t158196_ok : checkTreeNode 11 72 12 [1,4,7,10,9,0,2,6,0,3] [] [] t158196 = true := by
  dsimp only [t158196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188640_ok]
  decide +kernel
def t158195 : CertTree := (.advance 0 3 t188639)
theorem t158195_ok : checkTreeNode 11 72 12 [1,4,7,9,10,0,2,6,0,3] [] [] t158195 = true := by
  dsimp only [t158195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188639_ok]
  decide +kernel
def t158194 : CertTree := (.branch false t188636 [(2,t188637),(3,t188638)])
theorem t158194_ok : checkTreeNode 11 72 12 [1,4,0,0,9,6,2,11,7,3] [] [] t158194 = true := by
  dsimp only [t158194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188636_ok,t188637_ok,t188638_ok]
  decide +kernel
def t158193 : CertTree := (.branch false t188633 [(2,t188634),(7,t188635)])
theorem t158193_ok : checkTreeNode 11 72 12 [1,4,0,11,9,6,2,0,7,3] [] [] t158193 = true := by
  dsimp only [t158193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188633_ok,t188634_ok,t188635_ok]
  decide +kernel
def t158192 : CertTree := (.conflictDup 1 3 4 6)
theorem t158192_ok : checkTreeNode 11 72 12 [1,4,11,0,9,6,2,0,7,3] [] [] t158192 = true := by
  decide +kernel
def t158191 : CertTree := (.dual 5002 [(278,p 0x2a520e290610828f24418820c2),(1111,p 0x89083891c318818c2)] [])
theorem t158191_ok : checkTreeNode 11 72 12 [1,4,0,0,9,6,2,0,7,3] [11] [] t158191 = true := by
  decide +kernel
def t158190 : CertTree := (.branch false t188630 [(2,t188631),(4,t188632)])
theorem t158190_ok : checkTreeNode 11 72 12 [1,4,0,9,0,6,2,11,7,3] [] [] t158190 = true := by
  dsimp only [t158190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188630_ok,t188631_ok,t188632_ok]
  decide +kernel
def t158189 : CertTree := (.branch false t188627 [(2,t188628),(7,t188629)])
theorem t158189_ok : checkTreeNode 11 72 12 [1,4,0,9,11,6,2,0,7,3] [] [] t158189 = true := by
  dsimp only [t158189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188627_ok,t188628_ok,t188629_ok]
  decide +kernel
def t158188 : CertTree := (.branch false t188624 [(4,t188625),(7,t188626)])
theorem t158188_ok : checkTreeNode 11 72 12 [1,4,11,9,0,6,2,0,7,3] [] [] t158188 = true := by
  dsimp only [t158188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188624_ok,t188625_ok,t188626_ok]
  decide +kernel
def t158187 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394824418820c2),(3,p 0x529418c6)] [])
theorem t158187_ok : checkTreeNode 11 72 12 [1,4,0,9,0,6,2,0,7,3] [11] [] t158187 = true := by
  decide +kernel
def t158186 : CertTree := (.conflictDup 1 3 6 8)
theorem t158186_ok : checkTreeNode 11 72 12 [1,4,9,0,0,6,2,11,7,3] [] [] t158186 = true := by
  decide +kernel
def t158185 : CertTree := (.branch false t188621 [(3,t188622),(7,t188623)])
theorem t158185_ok : checkTreeNode 11 72 12 [1,4,9,0,11,6,2,0,7,3] [] [] t158185 = true := by
  dsimp only [t158185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188621_ok,t188622_ok,t188623_ok]
  decide +kernel
def t158184 : CertTree := (.branch false t188618 [(4,t188619),(7,t188620)])
theorem t158184_ok : checkTreeNode 11 72 12 [1,4,9,11,0,6,2,0,7,3] [] [] t158184 = true := by
  dsimp only [t158184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188618_ok,t188619_ok,t188620_ok]
  decide +kernel
def t158183 : CertTree := (.dual 8 [(1,p 0x2a520e21061e68a41842082102),(1,p 0x21081a2108)] [])
theorem t158183_ok : checkTreeNode 11 72 12 [1,4,9,0,0,6,2,0,7,3] [11] [] t158183 = true := by
  decide +kernel
def t158182 : CertTree := (.conflictDup 4 7 7 9)
theorem t158182_ok : checkTreeNode 11 72 12 [1,4,0,0,10,6,2,7,11,3] [] [] t158182 = true := by
  decide +kernel
def t158181 : CertTree := (.branch false t188615 [(2,t188616),(8,t188617)])
theorem t158181_ok : checkTreeNode 11 72 12 [1,4,0,11,10,6,2,7,0,3] [] [] t158181 = true := by
  dsimp only [t158181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188615_ok,t188616_ok,t188617_ok]
  decide +kernel
def t158180 : CertTree := (.conflictDup 1 3 5 8)
theorem t158180_ok : checkTreeNode 11 72 12 [1,4,11,0,10,6,2,7,0,3] [] [] t158180 = true := by
  decide +kernel
def t158179 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t158179_ok : checkTreeNode 11 72 12 [1,4,0,0,10,6,2,7,0,3] [11] [] t158179 = true := by
  decide +kernel
def t158178 : CertTree := (.branch false t188612 [(2,t188613),(4,t188614)])
theorem t158178_ok : checkTreeNode 11 72 12 [1,4,0,10,0,6,2,7,11,3] [] [] t158178 = true := by
  dsimp only [t158178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188612_ok,t188613_ok,t188614_ok]
  decide +kernel
def t158177 : CertTree := (.branch false t188609 [(2,t188610),(8,t188611)])
theorem t158177_ok : checkTreeNode 11 72 12 [1,4,0,10,11,6,2,7,0,3] [] [] t158177 = true := by
  dsimp only [t158177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188609_ok,t188610_ok,t188611_ok]
  decide +kernel
def t158176 : CertTree := (.conflictDup 1 3 5 8)
theorem t158176_ok : checkTreeNode 11 72 12 [1,4,11,10,0,6,2,7,0,3] [] [] t158176 = true := by
  decide +kernel
def t158175 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t158175_ok : checkTreeNode 11 72 12 [1,4,0,10,0,6,2,7,0,3] [11] [] t158175 = true := by
  decide +kernel
def t158174 : CertTree := (.conflictDup 3 6 7 10)
theorem t158174_ok : checkTreeNode 11 72 12 [1,4,0,10,7,6,2,11,9,3] [] [] t158174 = true := by
  decide +kernel
def t158173 : CertTree := (.conflictDup 1 3 4 7)
theorem t158173_ok : checkTreeNode 11 72 12 [1,4,11,10,7,6,2,0,9,3] [] [] t158173 = true := by
  decide +kernel
def t158172 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t158172_ok : checkTreeNode 11 72 12 [1,4,0,10,7,6,2,0,9,3] [11] [] t158172 = true := by
  decide +kernel
def t158171 : CertTree := (.conflictDup 3 7 7 10)
theorem t158171_ok : checkTreeNode 11 72 12 [1,4,0,9,7,6,2,10,11,3] [] [] t158171 = true := by
  decide +kernel
def t158170 : CertTree := (.conflictDup 0 4 4 8)
theorem t158170_ok : checkTreeNode 11 72 12 [1,4,11,9,7,6,2,10,0,3] [] [] t158170 = true := by
  decide +kernel
def t158169 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158169_ok : checkTreeNode 11 72 12 [1,4,0,9,7,6,2,10,0,3] [11] [] t158169 = true := by
  decide +kernel
def t158168 : CertTree := (.conflictDup 3 6 7 10)
theorem t158168_ok : checkTreeNode 11 72 12 [1,4,0,7,10,6,2,11,9,3] [] [] t158168 = true := by
  decide +kernel
def t158167 : CertTree := (.conflictDup 2 4 4 7)
theorem t158167_ok : checkTreeNode 11 72 12 [1,4,11,7,10,6,2,0,9,3] [] [] t158167 = true := by
  decide +kernel
def t158166 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t158166_ok : checkTreeNode 11 72 12 [1,4,0,7,10,6,2,0,9,3] [11] [] t158166 = true := by
  decide +kernel
def t158165 : CertTree := (.conflictDup 0 4 6 9)
theorem t158165_ok : checkTreeNode 11 72 12 [1,4,10,7,0,6,2,11,9,3] [] [] t158165 = true := by
  decide +kernel
def t158164 : CertTree := (.conflictDup 2 4 4 6)
theorem t158164_ok : checkTreeNode 11 72 12 [1,4,10,7,11,6,2,0,9,3] [] [] t158164 = true := by
  decide +kernel
def t158163 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c3c62902946),(1428,p 0x294a)] [])
theorem t158163_ok : checkTreeNode 11 72 12 [1,4,10,7,0,6,2,0,9,3] [11] [] t158163 = true := by
  decide +kernel
def t158162 : CertTree := (.branch false t188606 [(2,t188607),(4,t188608)])
theorem t158162_ok : checkTreeNode 11 72 12 [1,4,0,7,0,6,2,9,10,3] [] [] t158162 = true := by
  dsimp only [t158162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188606_ok,t188607_ok,t188608_ok]
  decide +kernel
def t158161 : CertTree := (.conflictDup 6 8 8 10)
theorem t158161_ok : checkTreeNode 11 72 12 [1,4,0,7,9,6,2,11,10,3] [] [] t158161 = true := by
  decide +kernel
def t158160 : CertTree := (.conflictDup 1 3 4 6)
theorem t158160_ok : checkTreeNode 11 72 12 [1,4,11,7,9,6,2,0,10,3] [] [] t158160 = true := by
  decide +kernel
def t158159 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t158159_ok : checkTreeNode 11 72 12 [1,4,0,7,9,6,2,0,10,3] [11] [] t158159 = true := by
  decide +kernel
def t158158 : CertTree := (.conflictDup 3 7 7 10)
theorem t158158_ok : checkTreeNode 11 72 12 [1,4,0,7,9,6,2,10,11,3] [] [] t158158 = true := by
  decide +kernel
def t158157 : CertTree := (.conflictDup 2 4 5 8)
theorem t158157_ok : checkTreeNode 11 72 12 [1,4,11,7,9,6,2,10,0,3] [] [] t158157 = true := by
  decide +kernel
def t158156 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t158156_ok : checkTreeNode 11 72 12 [1,4,0,7,9,6,2,10,0,3] [11] [] t158156 = true := by
  decide +kernel
def t158155 : CertTree := (.conflictDup 0 3 8 10)
theorem t158155_ok : checkTreeNode 11 72 12 [1,4,9,7,0,6,2,10,11,3] [] [] t158155 = true := by
  decide +kernel
def t158154 : CertTree := (.conflictDup 3 5 5 8)
theorem t158154_ok : checkTreeNode 11 72 12 [1,4,9,7,11,6,2,10,0,3] [] [] t158154 = true := by
  decide +kernel
def t158153 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t158153_ok : checkTreeNode 11 72 12 [1,4,9,7,0,6,2,10,0,3] [11] [] t158153 = true := by
  decide +kernel
def t158152 : CertTree := (.advance 0 3 t188605)
theorem t158152_ok : checkTreeNode 11 72 12 [1,4,7,9,0,6,2,0,10,3] [] [] t158152 = true := by
  dsimp only [t158152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188605_ok]
  decide +kernel
def t121289 : CertTree := (.dual 4 [(1,p 0x3cb24318818c2)] [])
theorem t121289_ok : checkTreeNode 11 72 11 [1,4,0,0,0,7,2,6,10,3] [] [] t121289 = true := by
  decide +kernel
def t121288 : CertTree := (.branch false t158228 [(2,t158229),(3,t158230),(8,t158231)])
theorem t121288_ok : checkTreeNode 11 72 11 [1,4,0,0,10,7,2,6,0,3] [] [] t121288 = true := by
  dsimp only [t121288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158228_ok,t158229_ok,t158230_ok,t158231_ok]
  decide +kernel
def t121287 : CertTree := (.branch false t158224 [(2,t158225),(4,t158226),(8,t158227)])
theorem t121287_ok : checkTreeNode 11 72 11 [1,4,0,10,0,7,2,6,0,3] [] [] t121287 = true := by
  dsimp only [t121287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158224_ok,t158225_ok,t158226_ok,t158227_ok]
  decide +kernel
def t121286 : CertTree := (.conflictDup 0 3 5 8)
theorem t121286_ok : checkTreeNode 11 72 11 [1,4,10,0,0,7,2,6,0,3] [] [] t121286 = true := by
  decide +kernel
def t121285 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t121285_ok : checkTreeNode 11 72 11 [1,4,0,0,0,7,2,6,0,3] [10] [] t121285 = true := by
  decide +kernel
def t121284 : CertTree := (.conflictDup 5 7 8 10)
theorem t121284_ok : checkTreeNode 11 72 11 [1,4,0,0,7,10,2,6,9,3] [] [] t121284 = true := by
  decide +kernel
def t121283 : CertTree := (.conflictDup 3 5 6 9)
theorem t121283_ok : checkTreeNode 11 72 11 [1,4,0,10,7,0,2,6,9,3] [] [] t121283 = true := by
  decide +kernel
def t121282 : CertTree := (.conflictDup 0 3 7 9)
theorem t121282_ok : checkTreeNode 11 72 11 [1,4,10,0,7,0,2,6,9,3] [] [] t121282 = true := by
  decide +kernel
def t121281 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121281_ok : checkTreeNode 11 72 11 [1,4,0,0,7,0,2,6,9,3] [10] [] t121281 = true := by
  decide +kernel
def t121280 : CertTree := (.conflictDup 4 6 7 9)
theorem t121280_ok : checkTreeNode 11 72 11 [1,4,0,0,7,9,2,6,10,3] [] [] t121280 = true := by
  decide +kernel
def t121279 : CertTree := (.conflictDup 3 5 5 8)
theorem t121279_ok : checkTreeNode 11 72 11 [1,4,0,10,7,9,2,6,0,3] [] [] t121279 = true := by
  decide +kernel
def t121278 : CertTree := (.advance 5 7 t158223)
theorem t121278_ok : checkTreeNode 11 72 11 [1,4,10,0,7,9,2,6,0,3] [] [] t121278 = true := by
  dsimp only [t121278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158223_ok]
  decide +kernel
def t121277 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t121277_ok : checkTreeNode 11 72 11 [1,4,0,0,7,9,2,6,0,3] [10] [] t121277 = true := by
  decide +kernel
def t121276 : CertTree := (.conflictDup 3 5 7 9)
theorem t121276_ok : checkTreeNode 11 72 11 [1,4,0,9,7,0,2,6,10,3] [] [] t121276 = true := by
  decide +kernel
def t121275 : CertTree := (.branch false t158220 [(2,t158221),(8,t158222)])
theorem t121275_ok : checkTreeNode 11 72 11 [1,4,0,9,7,10,2,6,0,3] [] [] t121275 = true := by
  dsimp only [t121275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158220_ok,t158221_ok,t158222_ok]
  decide +kernel
def t121274 : CertTree := (.branch false t158217 [(5,t158218),(8,t158219)])
theorem t121274_ok : checkTreeNode 11 72 11 [1,4,10,9,7,0,2,6,0,3] [] [] t121274 = true := by
  dsimp only [t121274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158217_ok,t158218_ok,t158219_ok]
  decide +kernel
def t121273 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t121273_ok : checkTreeNode 11 72 11 [1,4,0,9,7,0,2,6,0,3] [10] [] t121273 = true := by
  decide +kernel
def t121272 : CertTree := (.conflictDup 1 3 8 10)
theorem t121272_ok : checkTreeNode 11 72 11 [1,4,9,0,7,0,2,6,10,3] [] [] t121272 = true := by
  decide +kernel
def t121271 : CertTree := (.branch false t158214 [(3,t158215),(8,t158216)])
theorem t121271_ok : checkTreeNode 11 72 11 [1,4,9,0,7,10,2,6,0,3] [] [] t121271 = true := by
  dsimp only [t121271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158214_ok,t158215_ok,t158216_ok]
  decide +kernel
def t121270 : CertTree := (.branch false t158211 [(5,t158212),(8,t158213)])
theorem t121270_ok : checkTreeNode 11 72 11 [1,4,9,10,7,0,2,6,0,3] [] [] t121270 = true := by
  dsimp only [t121270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158211_ok,t158212_ok,t158213_ok]
  decide +kernel
def t121269 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t121269_ok : checkTreeNode 11 72 11 [1,4,9,0,7,0,2,6,0,3] [10] [] t121269 = true := by
  decide +kernel
def t121268 : CertTree := (.conflictDup 5 7 8 10)
theorem t121268_ok : checkTreeNode 11 72 11 [1,4,0,7,0,10,2,6,9,3] [] [] t121268 = true := by
  decide +kernel
def t121267 : CertTree := (.conflictDup 3 5 6 9)
theorem t121267_ok : checkTreeNode 11 72 11 [1,4,0,7,10,0,2,6,9,3] [] [] t121267 = true := by
  decide +kernel
def t121266 : CertTree := (.conflictDup 0 3 7 9)
theorem t121266_ok : checkTreeNode 11 72 11 [1,4,10,7,0,0,2,6,9,3] [] [] t121266 = true := by
  decide +kernel
def t121265 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121265_ok : checkTreeNode 11 72 11 [1,4,0,7,0,0,2,6,9,3] [10] [] t121265 = true := by
  decide +kernel
def t121264 : CertTree := (.advance 5 7 t158210)
theorem t121264_ok : checkTreeNode 11 72 11 [1,4,0,7,0,9,2,6,10,3] [] [] t121264 = true := by
  dsimp only [t121264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158210_ok]
  decide +kernel
def t121263 : CertTree := (.conflictDup 3 5 5 8)
theorem t121263_ok : checkTreeNode 11 72 11 [1,4,0,7,10,9,2,6,0,3] [] [] t121263 = true := by
  decide +kernel
def t121262 : CertTree := (.conflictDup 2 4 5 8)
theorem t121262_ok : checkTreeNode 11 72 11 [1,4,10,7,0,9,2,6,0,3] [] [] t121262 = true := by
  decide +kernel
def t121261 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t121261_ok : checkTreeNode 11 72 11 [1,4,0,7,0,9,2,6,0,3] [10] [] t121261 = true := by
  decide +kernel
def t121260 : CertTree := (.conflictDup 3 5 7 9)
theorem t121260_ok : checkTreeNode 11 72 11 [1,4,0,7,9,0,2,6,10,3] [] [] t121260 = true := by
  decide +kernel
def t121259 : CertTree := (.branch false t158207 [(2,t158208),(8,t158209)])
theorem t121259_ok : checkTreeNode 11 72 11 [1,4,0,7,9,10,2,6,0,3] [] [] t121259 = true := by
  dsimp only [t121259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158207_ok,t158208_ok,t158209_ok]
  decide +kernel
def t121258 : CertTree := (.branch false t158204 [(5,t158205),(8,t158206)])
theorem t121258_ok : checkTreeNode 11 72 11 [1,4,10,7,9,0,2,6,0,3] [] [] t121258 = true := by
  dsimp only [t121258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158204_ok,t158205_ok,t158206_ok]
  decide +kernel
def t121257 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t121257_ok : checkTreeNode 11 72 11 [1,4,0,7,9,0,2,6,0,3] [10] [] t121257 = true := by
  decide +kernel
def t121256 : CertTree := (.conflictDup 1 3 8 10)
theorem t121256_ok : checkTreeNode 11 72 11 [1,4,9,7,0,0,2,6,10,3] [] [] t121256 = true := by
  decide +kernel
def t121255 : CertTree := (.branch false t158201 [(4,t158202),(8,t158203)])
theorem t121255_ok : checkTreeNode 11 72 11 [1,4,9,7,0,10,2,6,0,3] [] [] t121255 = true := by
  dsimp only [t121255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158201_ok,t158202_ok,t158203_ok]
  decide +kernel
def t121254 : CertTree := (.branch false t158198 [(5,t158199),(8,t158200)])
theorem t121254_ok : checkTreeNode 11 72 11 [1,4,9,7,10,0,2,6,0,3] [] [] t121254 = true := by
  dsimp only [t121254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158198_ok,t158199_ok,t158200_ok]
  decide +kernel
def t121253 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t121253_ok : checkTreeNode 11 72 11 [1,4,9,7,0,0,2,6,0,3] [10] [] t121253 = true := by
  decide +kernel
def t121252 : CertTree := (.advance 1 3 t158197)
theorem t121252_ok : checkTreeNode 11 72 11 [1,4,7,0,9,0,2,6,10,3] [] [] t121252 = true := by
  dsimp only [t121252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158197_ok]
  decide +kernel
def t121251 : CertTree := (.conflictDup 0 3 5 7)
theorem t121251_ok : checkTreeNode 11 72 11 [1,4,7,0,9,10,2,6,0,3] [] [] t121251 = true := by
  decide +kernel
def t121250 : CertTree := (.advance 1 3 t158196)
theorem t121250_ok : checkTreeNode 11 72 11 [1,4,7,10,9,0,2,6,0,3] [] [] t121250 = true := by
  dsimp only [t121250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158196_ok]
  decide +kernel
def t121249 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t121249_ok : checkTreeNode 11 72 11 [1,4,7,0,9,0,2,6,0,3] [10] [] t121249 = true := by
  decide +kernel
def t121248 : CertTree := (.conflictDup 2 4 7 9)
theorem t121248_ok : checkTreeNode 11 72 11 [1,4,7,9,0,0,2,6,10,3] [] [] t121248 = true := by
  decide +kernel
def t121247 : CertTree := (.conflictDup 0 3 5 7)
theorem t121247_ok : checkTreeNode 11 72 11 [1,4,7,9,0,10,2,6,0,3] [] [] t121247 = true := by
  decide +kernel
def t121246 : CertTree := (.advance 1 3 t158195)
theorem t121246_ok : checkTreeNode 11 72 11 [1,4,7,9,10,0,2,6,0,3] [] [] t121246 = true := by
  dsimp only [t121246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158195_ok]
  decide +kernel
def t121245 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t121245_ok : checkTreeNode 11 72 11 [1,4,7,9,0,0,2,6,0,3] [10] [] t121245 = true := by
  decide +kernel
def t121244 : CertTree := (.branch false t158191 [(2,t158192),(3,t158193),(7,t158194)])
theorem t121244_ok : checkTreeNode 11 72 11 [1,4,0,0,9,6,2,0,7,3] [] [] t121244 = true := by
  dsimp only [t121244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158191_ok,t158192_ok,t158193_ok,t158194_ok]
  decide +kernel
def t121243 : CertTree := (.branch false t158187 [(2,t158188),(4,t158189),(7,t158190)])
theorem t121243_ok : checkTreeNode 11 72 11 [1,4,0,9,0,6,2,0,7,3] [] [] t121243 = true := by
  dsimp only [t121243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158187_ok,t158188_ok,t158189_ok,t158190_ok]
  decide +kernel
def t121242 : CertTree := (.branch false t158183 [(3,t158184),(4,t158185),(7,t158186)])
theorem t121242_ok : checkTreeNode 11 72 11 [1,4,9,0,0,6,2,0,7,3] [] [] t121242 = true := by
  dsimp only [t121242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158183_ok,t158184_ok,t158185_ok,t158186_ok]
  decide +kernel
def t121241 : CertTree := (.dual 4 [(1,p 0x3cb24318818c2)] [])
theorem t121241_ok : checkTreeNode 11 72 11 [1,4,0,0,0,6,2,7,10,3] [] [] t121241 = true := by
  decide +kernel
def t121240 : CertTree := (.branch false t158179 [(2,t158180),(3,t158181),(8,t158182)])
theorem t121240_ok : checkTreeNode 11 72 11 [1,4,0,0,10,6,2,7,0,3] [] [] t121240 = true := by
  dsimp only [t121240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158179_ok,t158180_ok,t158181_ok,t158182_ok]
  decide +kernel
def t121239 : CertTree := (.branch false t158175 [(2,t158176),(4,t158177),(8,t158178)])
theorem t121239_ok : checkTreeNode 11 72 11 [1,4,0,10,0,6,2,7,0,3] [] [] t121239 = true := by
  dsimp only [t121239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158175_ok,t158176_ok,t158177_ok,t158178_ok]
  decide +kernel
def t121238 : CertTree := (.conflictDup 0 3 5 8)
theorem t121238_ok : checkTreeNode 11 72 11 [1,4,10,0,0,6,2,7,0,3] [] [] t121238 = true := by
  decide +kernel
def t121237 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t121237_ok : checkTreeNode 11 72 11 [1,4,0,0,0,6,2,7,0,3] [10] [] t121237 = true := by
  decide +kernel
def t121236 : CertTree := (.conflictDup 6 8 8 10)
theorem t121236_ok : checkTreeNode 11 72 11 [1,4,0,0,7,6,2,10,9,3] [] [] t121236 = true := by
  decide +kernel
def t121235 : CertTree := (.branch false t158172 [(2,t158173),(7,t158174)])
theorem t121235_ok : checkTreeNode 11 72 11 [1,4,0,10,7,6,2,0,9,3] [] [] t121235 = true := by
  dsimp only [t121235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158172_ok,t158173_ok,t158174_ok]
  decide +kernel
def t121234 : CertTree := (.conflictDup 0 3 4 7)
theorem t121234_ok : checkTreeNode 11 72 11 [1,4,10,0,7,6,2,0,9,3] [] [] t121234 = true := by
  decide +kernel
def t121233 : CertTree := (.dual 10000 [(1667,p 0x992838b1c318818c2),(1666,p 0x89083891c318818c2),(5000,p 0x2108)] [])
theorem t121233_ok : checkTreeNode 11 72 11 [1,4,0,0,7,6,2,0,9,3] [10] [] t121233 = true := by
  decide +kernel
def t121232 : CertTree := (.conflictDup 4 6 8 10)
theorem t121232_ok : checkTreeNode 11 72 11 [1,4,0,0,7,6,2,9,10,3] [] [] t121232 = true := by
  decide +kernel
def t121231 : CertTree := (.conflictDup 3 5 5 8)
theorem t121231_ok : checkTreeNode 11 72 11 [1,4,0,10,7,6,2,9,0,3] [] [] t121231 = true := by
  decide +kernel
def t121230 : CertTree := (.conflictDup 0 3 4 7)
theorem t121230_ok : checkTreeNode 11 72 11 [1,4,10,0,7,6,2,9,0,3] [] [] t121230 = true := by
  decide +kernel
def t121229 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t121229_ok : checkTreeNode 11 72 11 [1,4,0,0,7,6,2,9,0,3] [10] [] t121229 = true := by
  decide +kernel
def t121228 : CertTree := (.conflictDup 4 6 8 10)
theorem t121228_ok : checkTreeNode 11 72 11 [1,4,0,9,7,6,2,0,10,3] [] [] t121228 = true := by
  decide +kernel
def t121227 : CertTree := (.branch false t158169 [(2,t158170),(8,t158171)])
theorem t121227_ok : checkTreeNode 11 72 11 [1,4,0,9,7,6,2,10,0,3] [] [] t121227 = true := by
  dsimp only [t121227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158169_ok,t158170_ok,t158171_ok]
  decide +kernel
def t121226 : CertTree := (.conflictDup 0 3 4 7)
theorem t121226_ok : checkTreeNode 11 72 11 [1,4,10,9,7,6,2,0,0,3] [] [] t121226 = true := by
  decide +kernel
def t121225 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t121225_ok : checkTreeNode 11 72 11 [1,4,0,9,7,6,2,0,0,3] [10] [] t121225 = true := by
  decide +kernel
def t121224 : CertTree := (.conflictDup 6 8 8 10)
theorem t121224_ok : checkTreeNode 11 72 11 [1,4,0,7,0,6,2,10,9,3] [] [] t121224 = true := by
  decide +kernel
def t121223 : CertTree := (.branch false t158166 [(2,t158167),(7,t158168)])
theorem t121223_ok : checkTreeNode 11 72 11 [1,4,0,7,10,6,2,0,9,3] [] [] t121223 = true := by
  dsimp only [t121223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158166_ok,t158167_ok,t158168_ok]
  decide +kernel
def t121222 : CertTree := (.branch false t158163 [(4,t158164),(7,t158165)])
theorem t121222_ok : checkTreeNode 11 72 11 [1,4,10,7,0,6,2,0,9,3] [] [] t121222 = true := by
  dsimp only [t121222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158163_ok,t158164_ok,t158165_ok]
  decide +kernel
def t121221 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t121221_ok : checkTreeNode 11 72 11 [1,4,0,7,0,6,2,0,9,3] [10] [] t121221 = true := by
  decide +kernel
def t121220 : CertTree := (.advance 6 8 t158162)
theorem t121220_ok : checkTreeNode 11 72 11 [1,4,0,7,0,6,2,9,10,3] [] [] t121220 = true := by
  dsimp only [t121220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158162_ok]
  decide +kernel
def t121219 : CertTree := (.conflictDup 3 5 5 8)
theorem t121219_ok : checkTreeNode 11 72 11 [1,4,0,7,10,6,2,9,0,3] [] [] t121219 = true := by
  decide +kernel
def t121218 : CertTree := (.conflictDup 2 4 5 8)
theorem t121218_ok : checkTreeNode 11 72 11 [1,4,10,7,0,6,2,9,0,3] [] [] t121218 = true := by
  decide +kernel
def t121217 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t121217_ok : checkTreeNode 11 72 11 [1,4,0,7,0,6,2,9,0,3] [10] [] t121217 = true := by
  decide +kernel
def t121216 : CertTree := (.branch false t158159 [(2,t158160),(7,t158161)])
theorem t121216_ok : checkTreeNode 11 72 11 [1,4,0,7,9,6,2,0,10,3] [] [] t121216 = true := by
  dsimp only [t121216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158159_ok,t158160_ok,t158161_ok]
  decide +kernel
def t121215 : CertTree := (.branch false t158156 [(2,t158157),(8,t158158)])
theorem t121215_ok : checkTreeNode 11 72 11 [1,4,0,7,9,6,2,10,0,3] [] [] t121215 = true := by
  dsimp only [t121215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158156_ok,t158157_ok,t158158_ok]
  decide +kernel
def t121214 : CertTree := (.conflictDup 2 4 4 7)
theorem t121214_ok : checkTreeNode 11 72 11 [1,4,10,7,9,6,2,0,0,3] [] [] t121214 = true := by
  decide +kernel
def t121213 : CertTree := (.dual 9999 [(667,p 0x1554a41c4a0c2c518820c2),(666,p 0x1554a41c420c2c418820c2),(1334,p 0x4a52)] [])
theorem t121213_ok : checkTreeNode 11 72 11 [1,4,0,7,9,6,2,0,0,3] [10] [] t121213 = true := by
  decide +kernel
def t121212 : CertTree := (.conflictDup 1 3 8 10)
theorem t121212_ok : checkTreeNode 11 72 11 [1,4,9,7,0,6,2,0,10,3] [] [] t121212 = true := by
  decide +kernel
def t121211 : CertTree := (.branch false t158153 [(4,t158154),(8,t158155)])
theorem t121211_ok : checkTreeNode 11 72 11 [1,4,9,7,0,6,2,10,0,3] [] [] t121211 = true := by
  dsimp only [t121211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158153_ok,t158154_ok,t158155_ok]
  decide +kernel
def t121210 : CertTree := (.conflictDup 2 4 4 6)
theorem t121210_ok : checkTreeNode 11 72 11 [1,4,9,7,10,6,2,0,0,3] [] [] t121210 = true := by
  decide +kernel
def t121209 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t121209_ok : checkTreeNode 11 72 11 [1,4,9,7,0,6,2,0,0,3] [10] [] t121209 = true := by
  decide +kernel
def t121208 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t121208_ok : checkTreeNode 11 72 11 [1,4,7,0,9,6,2,0,10,3] [] [] t121208 = true := by
  decide +kernel
def t121207 : CertTree := (.conflictDup 0 3 6 8)
theorem t121207_ok : checkTreeNode 11 72 11 [1,4,7,0,9,6,2,10,0,3] [] [] t121207 = true := by
  decide +kernel
def t121206 : CertTree := (.conflictDup 2 4 4 7)
theorem t121206_ok : checkTreeNode 11 72 11 [1,4,7,10,9,6,2,0,0,3] [] [] t121206 = true := by
  decide +kernel
def t121205 : CertTree := (.dual 2 [(1,p 0x1344841c2108),(1,p 0x94a42108)] [])
theorem t121205_ok : checkTreeNode 11 72 11 [1,4,7,0,9,6,2,0,0,3] [10] [] t121205 = true := by
  decide +kernel
def t121204 : CertTree := (.advance 1 3 t158152)
theorem t121204_ok : checkTreeNode 11 72 11 [1,4,7,9,0,6,2,0,10,3] [] [] t121204 = true := by
  dsimp only [t121204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158152_ok]
  decide +kernel
def t121203 : CertTree := (.conflictDup 0 3 6 8)
theorem t121203_ok : checkTreeNode 11 72 11 [1,4,7,9,0,6,2,10,0,3] [] [] t121203 = true := by
  decide +kernel
def t121202 : CertTree := (.conflictDup 2 4 4 6)
theorem t121202_ok : checkTreeNode 11 72 11 [1,4,7,9,10,6,2,0,0,3] [] [] t121202 = true := by
  decide +kernel
def t121201 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t121201_ok : checkTreeNode 11 72 11 [1,4,7,9,0,6,2,0,0,3] [10] [] t121201 = true := by
  decide +kernel
def t82674 : CertTree := (.branch false t121285 [(2,t121286),(3,t121287),(4,t121288),(8,t121289)])
theorem t82674_ok : checkTreeNode 11 72 10 [1,4,0,0,0,7,2,6,0,3] [] [] t82674 = true := by
  dsimp only [t82674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121285_ok,t121286_ok,t121287_ok,t121288_ok,t121289_ok]
  decide +kernel
def t82673 : CertTree := (.branch false t121281 [(2,t121282),(3,t121283),(5,t121284)])
theorem t82673_ok : checkTreeNode 11 72 10 [1,4,0,0,7,0,2,6,9,3] [] [] t82673 = true := by
  dsimp only [t82673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121281_ok,t121282_ok,t121283_ok,t121284_ok]
  decide +kernel
def t82672 : CertTree := (.branch false t121277 [(2,t121278),(3,t121279),(8,t121280)])
theorem t82672_ok : checkTreeNode 11 72 10 [1,4,0,0,7,9,2,6,0,3] [] [] t82672 = true := by
  dsimp only [t82672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121277_ok,t121278_ok,t121279_ok,t121280_ok]
  decide +kernel
def t82671 : CertTree := (.branch false t121273 [(2,t121274),(5,t121275),(8,t121276)])
theorem t82671_ok : checkTreeNode 11 72 10 [1,4,0,9,7,0,2,6,0,3] [] [] t82671 = true := by
  dsimp only [t82671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121273_ok,t121274_ok,t121275_ok,t121276_ok]
  decide +kernel
def t82670 : CertTree := (.branch false t121269 [(3,t121270),(5,t121271),(8,t121272)])
theorem t82670_ok : checkTreeNode 11 72 10 [1,4,9,0,7,0,2,6,0,3] [] [] t82670 = true := by
  dsimp only [t82670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121269_ok,t121270_ok,t121271_ok,t121272_ok]
  decide +kernel
def t82669 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t82669_ok : checkTreeNode 11 72 10 [1,4,0,0,7,0,2,6,0,3] [9] [] t82669 = true := by
  decide +kernel
def t82668 : CertTree := (.branch false t121265 [(2,t121266),(4,t121267),(5,t121268)])
theorem t82668_ok : checkTreeNode 11 72 10 [1,4,0,7,0,0,2,6,9,3] [] [] t82668 = true := by
  dsimp only [t82668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121265_ok,t121266_ok,t121267_ok,t121268_ok]
  decide +kernel
def t82667 : CertTree := (.branch false t121261 [(2,t121262),(4,t121263),(8,t121264)])
theorem t82667_ok : checkTreeNode 11 72 10 [1,4,0,7,0,9,2,6,0,3] [] [] t82667 = true := by
  dsimp only [t82667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121261_ok,t121262_ok,t121263_ok,t121264_ok]
  decide +kernel
def t82666 : CertTree := (.branch false t121257 [(2,t121258),(5,t121259),(8,t121260)])
theorem t82666_ok : checkTreeNode 11 72 10 [1,4,0,7,9,0,2,6,0,3] [] [] t82666 = true := by
  dsimp only [t82666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121257_ok,t121258_ok,t121259_ok,t121260_ok]
  decide +kernel
def t82665 : CertTree := (.branch false t121253 [(4,t121254),(5,t121255),(8,t121256)])
theorem t82665_ok : checkTreeNode 11 72 10 [1,4,9,7,0,0,2,6,0,3] [] [] t82665 = true := by
  dsimp only [t82665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121253_ok,t121254_ok,t121255_ok,t121256_ok]
  decide +kernel
def t82664 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t82664_ok : checkTreeNode 11 72 10 [1,4,0,7,0,0,2,6,0,3] [9] [] t82664 = true := by
  decide +kernel
def t82663 : CertTree := (.conflictDup 0 3 8 10)
theorem t82663_ok : checkTreeNode 11 72 10 [1,4,7,0,0,0,2,6,9,3] [] [] t82663 = true := by
  decide +kernel
def t82662 : CertTree := (.conflictDup 1 3 5 7)
theorem t82662_ok : checkTreeNode 11 72 10 [1,4,7,0,0,9,2,6,0,3] [] [] t82662 = true := by
  decide +kernel
def t82661 : CertTree := (.branch false t121249 [(3,t121250),(5,t121251),(8,t121252)])
theorem t82661_ok : checkTreeNode 11 72 10 [1,4,7,0,9,0,2,6,0,3] [] [] t82661 = true := by
  dsimp only [t82661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121249_ok,t121250_ok,t121251_ok,t121252_ok]
  decide +kernel
def t82660 : CertTree := (.branch false t121245 [(4,t121246),(5,t121247),(8,t121248)])
theorem t82660_ok : checkTreeNode 11 72 10 [1,4,7,9,0,0,2,6,0,3] [] [] t82660 = true := by
  dsimp only [t82660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121245_ok,t121246_ok,t121247_ok,t121248_ok]
  decide +kernel
def t82659 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t82659_ok : checkTreeNode 11 72 10 [1,4,7,0,0,0,2,6,0,3] [9] [] t82659 = true := by
  decide +kernel
def t82658 : CertTree := (.dual 5 [(1,p 0x3c924318818c2),(1,p 0x59218c6),(1,p 0x162108),(1,p 0x2108)] [])
theorem t82658_ok : checkTreeNode 11 72 10 [1,4,0,0,0,6,2,9,7,3] [] [] t82658 = true := by
  decide +kernel
def t82657 : CertTree := (.advance 8 10 t121244)
theorem t82657_ok : checkTreeNode 11 72 10 [1,4,0,0,9,6,2,0,7,3] [] [] t82657 = true := by
  dsimp only [t82657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121244_ok]
  decide +kernel
def t82656 : CertTree := (.advance 8 10 t121243)
theorem t82656_ok : checkTreeNode 11 72 10 [1,4,0,9,0,6,2,0,7,3] [] [] t82656 = true := by
  dsimp only [t82656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121243_ok]
  decide +kernel
def t82655 : CertTree := (.advance 8 10 t121242)
theorem t82655_ok : checkTreeNode 11 72 10 [1,4,9,0,0,6,2,0,7,3] [] [] t82655 = true := by
  dsimp only [t82655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121242_ok]
  decide +kernel
def t82654 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t82654_ok : checkTreeNode 11 72 10 [1,4,0,0,0,6,2,0,7,3] [9] [] t82654 = true := by
  decide +kernel
def t82653 : CertTree := (.branch false t121237 [(2,t121238),(3,t121239),(4,t121240),(8,t121241)])
theorem t82653_ok : checkTreeNode 11 72 10 [1,4,0,0,0,6,2,7,0,3] [] [] t82653 = true := by
  dsimp only [t82653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121237_ok,t121238_ok,t121239_ok,t121240_ok,t121241_ok]
  decide +kernel
def t82652 : CertTree := (.branch false t121233 [(2,t121234),(3,t121235),(7,t121236)])
theorem t82652_ok : checkTreeNode 11 72 10 [1,4,0,0,7,6,2,0,9,3] [] [] t82652 = true := by
  dsimp only [t82652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121233_ok,t121234_ok,t121235_ok,t121236_ok]
  decide +kernel
def t82651 : CertTree := (.branch false t121229 [(2,t121230),(3,t121231),(8,t121232)])
theorem t82651_ok : checkTreeNode 11 72 10 [1,4,0,0,7,6,2,9,0,3] [] [] t82651 = true := by
  dsimp only [t82651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121229_ok,t121230_ok,t121231_ok,t121232_ok]
  decide +kernel
def t82650 : CertTree := (.branch false t121225 [(2,t121226),(7,t121227),(8,t121228)])
theorem t82650_ok : checkTreeNode 11 72 10 [1,4,0,9,7,6,2,0,0,3] [] [] t82650 = true := by
  dsimp only [t82650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121225_ok,t121226_ok,t121227_ok,t121228_ok]
  decide +kernel
def t82649 : CertTree := (.conflictDup 1 3 4 6)
theorem t82649_ok : checkTreeNode 11 72 10 [1,4,9,0,7,6,2,0,0,3] [] [] t82649 = true := by
  decide +kernel
def t82648 : CertTree := (.dual 34 [(3,p 0xaaa520e290610828f34518828c2),(1,p 0x55321071083091c318818c2)] [])
theorem t82648_ok : checkTreeNode 11 72 10 [1,4,0,0,7,6,2,0,0,3] [9] [] t82648 = true := by
  decide +kernel
def t82647 : CertTree := (.branch false t121221 [(2,t121222),(4,t121223),(7,t121224)])
theorem t82647_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,2,0,9,3] [] [] t82647 = true := by
  dsimp only [t82647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121221_ok,t121222_ok,t121223_ok,t121224_ok]
  decide +kernel
def t82646 : CertTree := (.branch false t121217 [(2,t121218),(4,t121219),(8,t121220)])
theorem t82646_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,2,9,0,3] [] [] t82646 = true := by
  dsimp only [t82646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121217_ok,t121218_ok,t121219_ok,t121220_ok]
  decide +kernel
def t82645 : CertTree := (.branch false t121213 [(2,t121214),(7,t121215),(8,t121216)])
theorem t82645_ok : checkTreeNode 11 72 10 [1,4,0,7,9,6,2,0,0,3] [] [] t82645 = true := by
  dsimp only [t82645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121213_ok,t121214_ok,t121215_ok,t121216_ok]
  decide +kernel
def t82644 : CertTree := (.branch false t121209 [(4,t121210),(7,t121211),(8,t121212)])
theorem t82644_ok : checkTreeNode 11 72 10 [1,4,9,7,0,6,2,0,0,3] [] [] t82644 = true := by
  dsimp only [t82644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121209_ok,t121210_ok,t121211_ok,t121212_ok]
  decide +kernel
def t82643 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t82643_ok : checkTreeNode 11 72 10 [1,4,0,7,0,6,2,0,0,3] [9] [] t82643 = true := by
  decide +kernel
def t82642 : CertTree := (.conflictDup 0 3 8 10)
theorem t82642_ok : checkTreeNode 11 72 10 [1,4,7,0,0,6,2,0,9,3] [] [] t82642 = true := by
  decide +kernel
def t82641 : CertTree := (.conflictDup 1 3 6 8)
theorem t82641_ok : checkTreeNode 11 72 10 [1,4,7,0,0,6,2,9,0,3] [] [] t82641 = true := by
  decide +kernel
def t82640 : CertTree := (.branch false t121205 [(3,t121206),(7,t121207),(8,t121208)])
theorem t82640_ok : checkTreeNode 11 72 10 [1,4,7,0,9,6,2,0,0,3] [] [] t82640 = true := by
  dsimp only [t82640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121205_ok,t121206_ok,t121207_ok,t121208_ok]
  decide +kernel
def t82639 : CertTree := (.branch false t121201 [(4,t121202),(7,t121203),(8,t121204)])
theorem t82639_ok : checkTreeNode 11 72 10 [1,4,7,9,0,6,2,0,0,3] [] [] t82639 = true := by
  dsimp only [t82639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121201_ok,t121202_ok,t121203_ok,t121204_ok]
  decide +kernel
def t82638 : CertTree := (.dual 10005 [(556,p 0xaaa520e29062278e41862082102),(1111,p 0x553210710830f24420c2104)] [])
theorem t82638_ok : checkTreeNode 11 72 10 [1,4,7,0,0,6,2,0,0,3] [9] [] t82638 = true := by
  decide +kernel
def t48740 : CertTree := (.advance 5 7 t82674)
theorem t48740_ok : checkTreeNode 11 72 9 [1,4,0,0,0,7,2,6,0,3] [] [] t48740 = true := by
  dsimp only [t48740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82674_ok]
  decide +kernel
def t48739 : CertTree := (.branch false t82669 [(2,t82670),(3,t82671),(5,t82672),(8,t82673)])
theorem t48739_ok : checkTreeNode 11 72 9 [1,4,0,0,7,0,2,6,0,3] [] [] t48739 = true := by
  dsimp only [t48739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82669_ok,t82670_ok,t82671_ok,t82672_ok,t82673_ok]
  decide +kernel
def t48738 : CertTree := (.branch false t82664 [(2,t82665),(4,t82666),(5,t82667),(8,t82668)])
theorem t48738_ok : checkTreeNode 11 72 9 [1,4,0,7,0,0,2,6,0,3] [] [] t48738 = true := by
  dsimp only [t48738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82664_ok,t82665_ok,t82666_ok,t82667_ok,t82668_ok]
  decide +kernel
def t48737 : CertTree := (.branch false t82659 [(3,t82660),(4,t82661),(5,t82662),(8,t82663)])
theorem t48737_ok : checkTreeNode 11 72 9 [1,4,7,0,0,0,2,6,0,3] [] [] t48737 = true := by
  dsimp only [t48737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82659_ok,t82660_ok,t82661_ok,t82662_ok,t82663_ok]
  decide +kernel
def t48736 : CertTree := (.branch false t82654 [(2,t82655),(3,t82656),(4,t82657),(7,t82658)])
theorem t48736_ok : checkTreeNode 11 72 9 [1,4,0,0,0,6,2,0,7,3] [] [] t48736 = true := by
  dsimp only [t48736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82654_ok,t82655_ok,t82656_ok,t82657_ok,t82658_ok]
  decide +kernel
def t48735 : CertTree := (.advance 6 8 t82653)
theorem t48735_ok : checkTreeNode 11 72 9 [1,4,0,0,0,6,2,7,0,3] [] [] t48735 = true := by
  dsimp only [t48735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82653_ok]
  decide +kernel
def t48734 : CertTree := (.branch false t82648 [(2,t82649),(3,t82650),(7,t82651),(8,t82652)])
theorem t48734_ok : checkTreeNode 11 72 9 [1,4,0,0,7,6,2,0,0,3] [] [] t48734 = true := by
  dsimp only [t48734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82648_ok,t82649_ok,t82650_ok,t82651_ok,t82652_ok]
  decide +kernel
def t48733 : CertTree := (.branch false t82643 [(2,t82644),(4,t82645),(7,t82646),(8,t82647)])
theorem t48733_ok : checkTreeNode 11 72 9 [1,4,0,7,0,6,2,0,0,3] [] [] t48733 = true := by
  dsimp only [t48733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82643_ok,t82644_ok,t82645_ok,t82646_ok,t82647_ok]
  decide +kernel
def t48732 : CertTree := (.branch false t82638 [(3,t82639),(4,t82640),(7,t82641),(8,t82642)])
theorem t48732_ok : checkTreeNode 11 72 9 [1,4,7,0,0,6,2,0,0,3] [] [] t48732 = true := by
  dsimp only [t48732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82638_ok,t82639_ok,t82640_ok,t82641_ok,t82642_ok]
  decide +kernel
def t24627 : CertTree := (.dual 10000 [(3333,p 0x112cb1c318818c2),(3334,p 0x162108)] [])
theorem t24627_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,2,6,7,3] [] [] t24627 = true := by
  decide +kernel
def t24626 : CertTree := (.advance 6 8 t48740)
theorem t24626_ok : checkTreeNode 11 72 8 [1,4,0,0,0,7,2,6,0,3] [] [] t24626 = true := by
  dsimp only [t24626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48740_ok]
  decide +kernel
def t24625 : CertTree := (.advance 6 8 t48739)
theorem t24625_ok : checkTreeNode 11 72 8 [1,4,0,0,7,0,2,6,0,3] [] [] t24625 = true := by
  dsimp only [t24625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48739_ok]
  decide +kernel
def t24624 : CertTree := (.advance 6 8 t48738)
theorem t24624_ok : checkTreeNode 11 72 8 [1,4,0,7,0,0,2,6,0,3] [] [] t24624 = true := by
  dsimp only [t24624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48738_ok]
  decide +kernel
def t24623 : CertTree := (.advance 6 8 t48737)
theorem t24623_ok : checkTreeNode 11 72 8 [1,4,7,0,0,0,2,6,0,3] [] [] t24623 = true := by
  dsimp only [t24623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48737_ok]
  decide +kernel
def t24622 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t24622_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,2,6,0,3] [7] [] t24622 = true := by
  decide +kernel
def t24621 : CertTree := (.advance 5 7 t48736)
theorem t24621_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,2,0,7,3] [] [] t24621 = true := by
  dsimp only [t24621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48736_ok]
  decide +kernel
def t24620 : CertTree := (.advance 5 7 t48735)
theorem t24620_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,2,7,0,3] [] [] t24620 = true := by
  dsimp only [t24620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48735_ok]
  decide +kernel
def t24619 : CertTree := (.advance 5 7 t48734)
theorem t24619_ok : checkTreeNode 11 72 8 [1,4,0,0,7,6,2,0,0,3] [] [] t24619 = true := by
  dsimp only [t24619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48734_ok]
  decide +kernel
def t24618 : CertTree := (.advance 5 7 t48733)
theorem t24618_ok : checkTreeNode 11 72 8 [1,4,0,7,0,6,2,0,0,3] [] [] t24618 = true := by
  dsimp only [t24618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48733_ok]
  decide +kernel
def t24617 : CertTree := (.advance 5 7 t48732)
theorem t24617_ok : checkTreeNode 11 72 8 [1,4,7,0,0,6,2,0,0,3] [] [] t24617 = true := by
  dsimp only [t24617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48732_ok]
  decide +kernel
def t24616 : CertTree := (.dual 8 [(1,p 0x1554a41c420c3cd2c418820c2),(1,p 0x54842069218c6)] [])
theorem t24616_ok : checkTreeNode 11 72 8 [1,4,0,0,0,6,2,0,0,3] [7] [] t24616 = true := by
  decide +kernel
def t9890 : CertTree := (.branch false t24622 [(2,t24623),(3,t24624),(4,t24625),(5,t24626),(8,t24627)])
theorem t9890_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,2,6,0,3] [] [] t9890 = true := by
  dsimp only [t9890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24622_ok,t24623_ok,t24624_ok,t24625_ok,t24626_ok,t24627_ok]
  decide +kernel
def t9889 : CertTree := (.branch false t24616 [(2,t24617),(3,t24618),(4,t24619),(7,t24620),(8,t24621)])
theorem t9889_ok : checkTreeNode 11 72 7 [1,4,0,0,0,6,2,0,0,3] [] [] t9889 = true := by
  dsimp only [t9889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24616_ok,t24617_ok,t24618_ok,t24619_ok,t24620_ok,t24621_ok]
  decide +kernel
end Pure11L72
