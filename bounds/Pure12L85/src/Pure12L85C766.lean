import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210967 : CertTree := (.conflictDup 4 6 8 10)
theorem t210967_ok : checkTreeNode 12 85 18 [1,3,11,13,10,9,7,5,17,2,6] [] [] t210967 = true := by
  decide +kernel
def t210966 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210966_ok : checkTreeNode 12 85 18 [1,3,11,13,10,9,7,5,0,2,6] [17] [] t210966 = true := by
  decide +kernel
def t210341 : CertTree := (.branch false t210966 [(8,t210967)])
theorem t210341_ok : checkTreeNode 12 85 17 [1,3,11,13,10,9,7,5,0,2,6] [] [] t210341 = true := by
  dsimp only [t210341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210966_ok,t210967_ok]
  decide +kernel
def t208794 : CertTree := (.conflictDup 1 5 6 10)
theorem t208794_ok : checkTreeNode 12 85 16 [1,4,12,14,7,3,15,9,11,2,6] [] [] t208794 = true := by
  decide +kernel
def t208793 : CertTree := (.dual 48 [(2,p 0xb92730839439c8),(1,p 0x4c839839ca),(2,p 0x44839839ca),(3,p 0x2239cc),(1,p 0x39ce)] [])
theorem t208793_ok : checkTreeNode 12 85 16 [1,4,12,14,7,3,0,9,11,2,6] [15] [] t208793 = true := by
  decide +kernel
def t208720 : CertTree := (.advance 5 7 t210341)
theorem t208720_ok : checkTreeNode 12 85 16 [1,3,11,13,10,9,7,5,0,2,6] [] [] t208720 = true := by
  dsimp only [t208720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210341_ok]
  decide +kernel
def t203382 : CertTree := (.conflictDup 4 7 8 11)
theorem t203382_ok : checkTreeNode 12 85 15 [1,4,13,11,12,3,7,9,14,2,6] [] [] t203382 = true := by
  decide +kernel
def t203381 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203381_ok : checkTreeNode 12 85 15 [1,4,13,11,12,3,7,9,0,2,6] [14] [] t203381 = true := by
  decide +kernel
def t203380 : CertTree := (.conflictDup 1 4 7 9)
theorem t203380_ok : checkTreeNode 12 85 15 [1,4,12,9,0,3,7,14,11,2,6] [] [] t203380 = true := by
  decide +kernel
def t203379 : CertTree := (.conflictDup 0 3 4 6)
theorem t203379_ok : checkTreeNode 12 85 15 [1,4,12,9,14,3,7,0,11,2,6] [] [] t203379 = true := by
  decide +kernel
def t203378 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203378_ok : checkTreeNode 12 85 15 [1,4,12,9,0,3,7,0,11,2,6] [14] [] t203378 = true := by
  decide +kernel
def t203377 : CertTree := (.conflictDup 0 3 5 7)
theorem t203377_ok : checkTreeNode 12 85 15 [1,4,12,0,7,3,14,9,11,2,6] [] [] t203377 = true := by
  decide +kernel
def t203376 : CertTree := (.branch false t208793 [(6,t208794)])
theorem t203376_ok : checkTreeNode 12 85 15 [1,4,12,14,7,3,0,9,11,2,6] [] [] t203376 = true := by
  dsimp only [t203376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208793_ok,t208794_ok]
  decide +kernel
def t203375 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t203375_ok : checkTreeNode 12 85 15 [1,4,12,0,7,3,0,9,11,2,6] [14] [] t203375 = true := by
  decide +kernel
def t203374 : CertTree := (.conflictDup 2 4 7 10)
theorem t203374_ok : checkTreeNode 12 85 15 [1,4,14,7,13,3,12,10,9,2,6] [] [] t203374 = true := by
  decide +kernel
def t203373 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t203373_ok : checkTreeNode 12 85 15 [1,4,0,7,13,3,12,10,9,2,6] [14] [] t203373 = true := by
  decide +kernel
def t203372 : CertTree := (.conflictDup 4 6 8 11)
theorem t203372_ok : checkTreeNode 12 85 15 [1,4,0,7,14,3,10,12,9,2,6] [] [] t203372 = true := by
  decide +kernel
def t203371 : CertTree := (.conflictDup 2 4 7 9)
theorem t203371_ok : checkTreeNode 12 85 15 [1,4,14,7,0,3,10,12,9,2,6] [] [] t203371 = true := by
  decide +kernel
def t203370 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t203370_ok : checkTreeNode 12 85 15 [1,4,0,7,0,3,10,12,9,2,6] [14] [] t203370 = true := by
  decide +kernel
def t203369 : CertTree := (.conflictDup 4 7 7 10)
theorem t203369_ok : checkTreeNode 12 85 15 [1,4,0,7,12,3,10,14,9,2,6] [] [] t203369 = true := by
  decide +kernel
def t203368 : CertTree := (.conflictDup 1 4 4 7)
theorem t203368_ok : checkTreeNode 12 85 15 [1,4,14,7,12,3,10,0,9,2,6] [] [] t203368 = true := by
  decide +kernel
def t203367 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203367_ok : checkTreeNode 12 85 15 [1,4,0,7,12,3,10,0,9,2,6] [14] [] t203367 = true := by
  decide +kernel
def t203366 : CertTree := (.conflictDup 4 7 8 11)
theorem t203366_ok : checkTreeNode 12 85 15 [1,4,0,7,9,3,10,11,14,2,6] [] [] t203366 = true := by
  decide +kernel
def t203365 : CertTree := (.conflictDup 2 4 6 8)
theorem t203365_ok : checkTreeNode 12 85 15 [1,4,14,7,9,3,10,11,0,2,6] [] [] t203365 = true := by
  decide +kernel
def t203364 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203364_ok : checkTreeNode 12 85 15 [1,4,0,7,9,3,10,11,0,2,6] [14] [] t203364 = true := by
  decide +kernel
def t203159 : CertTree := (.advance 0 3 t208720)
theorem t203159_ok : checkTreeNode 12 85 15 [1,3,11,13,10,9,7,5,0,2,6] [] [] t203159 = true := by
  dsimp only [t203159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208720_ok]
  decide +kernel
def t203158 : CertTree := (.conflictDup 2 4 8 11)
theorem t203158_ok : checkTreeNode 12 85 15 [1,3,13,9,10,11,7,5,14,2,6] [] [] t203158 = true := by
  decide +kernel
def t203157 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203157_ok : checkTreeNode 12 85 15 [1,3,13,9,10,11,7,5,0,2,6] [14] [] t203157 = true := by
  decide +kernel
def t190708 : CertTree := (.conflictDup 4 7 8 11)
theorem t190708_ok : checkTreeNode 12 85 14 [1,4,0,12,11,3,7,9,13,2,6] [] [] t190708 = true := by
  decide +kernel
def t190707 : CertTree := (.conflictDup 0 4 4 8)
theorem t190707_ok : checkTreeNode 12 85 14 [1,4,13,12,11,3,7,9,0,2,6] [] [] t190707 = true := by
  decide +kernel
def t190706 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190706_ok : checkTreeNode 12 85 14 [1,4,0,12,11,3,7,9,0,2,6] [13] [] t190706 = true := by
  decide +kernel
def t190705 : CertTree := (.conflictDup 4 6 8 10)
theorem t190705_ok : checkTreeNode 12 85 14 [1,4,0,11,12,3,7,9,13,2,6] [] [] t190705 = true := by
  decide +kernel
def t190704 : CertTree := (.branch false t203381 [(8,t203382)])
theorem t190704_ok : checkTreeNode 12 85 14 [1,4,13,11,12,3,7,9,0,2,6] [] [] t190704 = true := by
  dsimp only [t190704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203381_ok,t203382_ok]
  decide +kernel
def t190703 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190703_ok : checkTreeNode 12 85 14 [1,4,0,11,12,3,7,9,0,2,6] [13] [] t190703 = true := by
  decide +kernel
def t190702 : CertTree := (.branch false t203378 [(4,t203379),(7,t203380)])
theorem t190702_ok : checkTreeNode 12 85 14 [1,4,12,9,0,3,7,0,11,2,6] [] [] t190702 = true := by
  dsimp only [t190702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203378_ok,t203379_ok,t203380_ok]
  decide +kernel
def t190701 : CertTree := (.conflictDup 3 6 7 10)
theorem t190701_ok : checkTreeNode 12 85 14 [1,4,0,9,13,3,7,11,12,2,6] [] [] t190701 = true := by
  decide +kernel
def t190700 : CertTree := (.conflictDup 0 3 6 8)
theorem t190700_ok : checkTreeNode 12 85 14 [1,4,13,9,0,3,7,11,12,2,6] [] [] t190700 = true := by
  decide +kernel
def t190699 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190699_ok : checkTreeNode 12 85 14 [1,4,0,9,0,3,7,11,12,2,6] [13] [] t190699 = true := by
  decide +kernel
def t190698 : CertTree := (.conflictDup 4 7 8 11)
theorem t190698_ok : checkTreeNode 12 85 14 [1,4,0,9,11,3,7,12,13,2,6] [] [] t190698 = true := by
  decide +kernel
def t190697 : CertTree := (.conflictDup 2 4 5 8)
theorem t190697_ok : checkTreeNode 12 85 14 [1,4,13,9,11,3,7,12,0,2,6] [] [] t190697 = true := by
  decide +kernel
def t190696 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190696_ok : checkTreeNode 12 85 14 [1,4,0,9,11,3,7,12,0,2,6] [13] [] t190696 = true := by
  decide +kernel
def t190695 : CertTree := (.branch false t203375 [(3,t203376),(6,t203377)])
theorem t190695_ok : checkTreeNode 12 85 14 [1,4,12,0,7,3,0,9,11,2,6] [] [] t190695 = true := by
  dsimp only [t190695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203375_ok,t203376_ok,t203377_ok]
  decide +kernel
def t190694 : CertTree := (.conflictDup 4 7 8 11)
theorem t190694_ok : checkTreeNode 12 85 14 [1,4,0,12,7,3,11,9,13,2,6] [] [] t190694 = true := by
  decide +kernel
def t190693 : CertTree := (.conflictDup 0 4 4 8)
theorem t190693_ok : checkTreeNode 12 85 14 [1,4,13,12,7,3,11,9,0,2,6] [] [] t190693 = true := by
  decide +kernel
def t190692 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190692_ok : checkTreeNode 12 85 14 [1,4,0,12,7,3,11,9,0,2,6] [13] [] t190692 = true := by
  decide +kernel
def t190691 : CertTree := (.conflictDup 4 7 8 11)
theorem t190691_ok : checkTreeNode 12 85 14 [1,4,12,0,7,3,11,9,13,2,6] [] [] t190691 = true := by
  decide +kernel
def t190690 : CertTree := (.conflictDup 3 5 6 8)
theorem t190690_ok : checkTreeNode 12 85 14 [1,4,12,13,7,3,11,9,0,2,6] [] [] t190690 = true := by
  decide +kernel
def t190689 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190689_ok : checkTreeNode 12 85 14 [1,4,12,0,7,3,11,9,0,2,6] [13] [] t190689 = true := by
  decide +kernel
def t190688 : CertTree := (.conflictDup 3 6 8 11)
theorem t190688_ok : checkTreeNode 12 85 14 [1,4,12,11,7,3,0,9,13,2,6] [] [] t190688 = true := by
  decide +kernel
def t190687 : CertTree := (.conflictDup 1 3 5 7)
theorem t190687_ok : checkTreeNode 12 85 14 [1,4,12,11,7,3,13,9,0,2,6] [] [] t190687 = true := by
  decide +kernel
def t190686 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t190686_ok : checkTreeNode 12 85 14 [1,4,12,11,7,3,0,9,0,2,6] [13] [] t190686 = true := by
  decide +kernel
def t190685 : CertTree := (.conflictDup 1 3 8 10)
theorem t190685_ok : checkTreeNode 12 85 14 [1,4,11,12,7,3,0,9,13,2,6] [] [] t190685 = true := by
  decide +kernel
def t190684 : CertTree := (.conflictDup 3 6 6 8)
theorem t190684_ok : checkTreeNode 12 85 14 [1,4,11,12,7,3,13,9,0,2,6] [] [] t190684 = true := by
  decide +kernel
def t190683 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t190683_ok : checkTreeNode 12 85 14 [1,4,11,12,7,3,0,9,0,2,6] [13] [] t190683 = true := by
  decide +kernel
def t190682 : CertTree := (.conflictDup 4 7 7 9)
theorem t190682_ok : checkTreeNode 12 85 14 [1,4,0,9,7,3,13,11,12,2,6] [] [] t190682 = true := by
  decide +kernel
def t190681 : CertTree := (.dual 2 [(1,p 0x1e39cc)] [])
theorem t190681_ok : checkTreeNode 12 85 14 [1,4,13,9,7,3,0,11,12,2,6] [] [] t190681 = true := by
  decide +kernel
def t190680 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t190680_ok : checkTreeNode 12 85 14 [1,4,0,9,7,3,0,11,12,2,6] [13] [] t190680 = true := by
  decide +kernel
def t190679 : CertTree := (.conflictDup 5 7 8 10)
theorem t190679_ok : checkTreeNode 12 85 14 [1,4,0,9,7,3,12,11,13,2,6] [] [] t190679 = true := by
  decide +kernel
def t190678 : CertTree := (.conflictDup 1 4 5 8)
theorem t190678_ok : checkTreeNode 12 85 14 [1,4,13,9,7,3,12,11,0,2,6] [] [] t190678 = true := by
  decide +kernel
def t190677 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190677_ok : checkTreeNode 12 85 14 [1,4,0,9,7,3,12,11,0,2,6] [13] [] t190677 = true := by
  decide +kernel
def t190676 : CertTree := (.conflictDup 4 7 8 11)
theorem t190676_ok : checkTreeNode 12 85 14 [1,4,0,9,7,3,11,12,13,2,6] [] [] t190676 = true := by
  decide +kernel
def t190675 : CertTree := (.conflictDup 1 4 5 8)
theorem t190675_ok : checkTreeNode 12 85 14 [1,4,13,9,7,3,11,12,0,2,6] [] [] t190675 = true := by
  decide +kernel
def t190674 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190674_ok : checkTreeNode 12 85 14 [1,4,0,9,7,3,11,12,0,2,6] [13] [] t190674 = true := by
  decide +kernel
def t190673 : CertTree := (.branch false t203373 [(2,t203374)])
theorem t190673_ok : checkTreeNode 12 85 14 [1,4,0,7,13,3,12,10,9,2,6] [] [] t190673 = true := by
  dsimp only [t190673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203373_ok,t203374_ok]
  decide +kernel
def t190672 : CertTree := (.conflictDup 1 3 8 11)
theorem t190672_ok : checkTreeNode 12 85 14 [1,4,13,7,0,3,12,10,9,2,6] [] [] t190672 = true := by
  decide +kernel
def t190671 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190671_ok : checkTreeNode 12 85 14 [1,4,0,7,0,3,12,10,9,2,6] [13] [] t190671 = true := by
  decide +kernel
def t190670 : CertTree := (.branch false t203370 [(2,t203371),(4,t203372)])
theorem t190670_ok : checkTreeNode 12 85 14 [1,4,0,7,0,3,10,12,9,2,6] [] [] t190670 = true := by
  dsimp only [t190670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203370_ok,t203371_ok,t203372_ok]
  decide +kernel
def t190669 : CertTree := (.branch false t203367 [(2,t203368),(7,t203369)])
theorem t190669_ok : checkTreeNode 12 85 14 [1,4,0,7,12,3,10,0,9,2,6] [] [] t190669 = true := by
  dsimp only [t190669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203367_ok,t203368_ok,t203369_ok]
  decide +kernel
def t190668 : CertTree := (.conflictDup 4 7 7 11)
theorem t190668_ok : checkTreeNode 12 85 14 [1,4,0,7,13,3,11,9,10,2,6] [] [] t190668 = true := by
  decide +kernel
def t190667 : CertTree := (.conflictDup 0 3 8 11)
theorem t190667_ok : checkTreeNode 12 85 14 [1,4,13,7,0,3,11,9,10,2,6] [] [] t190667 = true := by
  decide +kernel
def t190666 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190666_ok : checkTreeNode 12 85 14 [1,4,0,7,0,3,11,9,10,2,6] [13] [] t190666 = true := by
  decide +kernel
def t190665 : CertTree := (.conflictDup 3 6 8 11)
theorem t190665_ok : checkTreeNode 12 85 14 [1,4,0,7,11,3,9,10,13,2,6] [] [] t190665 = true := by
  decide +kernel
def t190664 : CertTree := (.conflictDup 0 3 3 5)
theorem t190664_ok : checkTreeNode 12 85 14 [1,4,13,7,11,3,9,10,0,2,6] [] [] t190664 = true := by
  decide +kernel
def t190663 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190663_ok : checkTreeNode 12 85 14 [1,4,0,7,11,3,9,10,0,2,6] [13] [] t190663 = true := by
  decide +kernel
def t190662 : CertTree := (.conflictDup 6 8 8 11)
theorem t190662_ok : checkTreeNode 12 85 14 [1,4,0,7,9,3,11,10,13,2,6] [] [] t190662 = true := by
  decide +kernel
def t190661 : CertTree := (.conflictDup 1 4 5 8)
theorem t190661_ok : checkTreeNode 12 85 14 [1,4,13,7,9,3,11,10,0,2,6] [] [] t190661 = true := by
  decide +kernel
def t190660 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190660_ok : checkTreeNode 12 85 14 [1,4,0,7,9,3,11,10,0,2,6] [13] [] t190660 = true := by
  decide +kernel
def t190659 : CertTree := (.branch false t203364 [(2,t203365),(8,t203366)])
theorem t190659_ok : checkTreeNode 12 85 14 [1,4,0,7,9,3,10,11,0,2,6] [] [] t190659 = true := by
  dsimp only [t190659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203364_ok,t203365_ok,t203366_ok]
  decide +kernel
def t190285 : CertTree := (.conflictDup 5 8 8 11)
theorem t190285_ok : checkTreeNode 12 85 14 [1,3,11,0,10,9,7,5,13,2,6] [] [] t190285 = true := by
  decide +kernel
def t190284 : CertTree := (.advance 1 3 t203159)
theorem t190284_ok : checkTreeNode 12 85 14 [1,3,11,13,10,9,7,5,0,2,6] [] [] t190284 = true := by
  dsimp only [t190284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203159_ok]
  decide +kernel
def t190283 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190283_ok : checkTreeNode 12 85 14 [1,3,11,0,10,9,7,5,0,2,6] [13] [] t190283 = true := by
  decide +kernel
def t190282 : CertTree := (.conflictDup 4 7 7 11)
theorem t190282_ok : checkTreeNode 12 85 14 [1,3,0,11,9,10,7,5,13,2,6] [] [] t190282 = true := by
  decide +kernel
def t190281 : CertTree := (.conflictDup 0 3 5 7)
theorem t190281_ok : checkTreeNode 12 85 14 [1,3,13,11,9,10,7,5,0,2,6] [] [] t190281 = true := by
  decide +kernel
def t190280 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190280_ok : checkTreeNode 12 85 14 [1,3,0,11,9,10,7,5,0,2,6] [13] [] t190280 = true := by
  decide +kernel
def t190279 : CertTree := (.conflictDup 0 3 8 10)
theorem t190279_ok : checkTreeNode 12 85 14 [1,3,11,0,9,10,7,5,13,2,6] [] [] t190279 = true := by
  decide +kernel
def t190278 : CertTree := (.conflictDup 3 5 5 8)
theorem t190278_ok : checkTreeNode 12 85 14 [1,3,11,13,9,10,7,5,0,2,6] [] [] t190278 = true := by
  decide +kernel
def t190277 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190277_ok : checkTreeNode 12 85 14 [1,3,11,0,9,10,7,5,0,2,6] [13] [] t190277 = true := by
  decide +kernel
def t190276 : CertTree := (.conflictDup 4 6 7 10)
theorem t190276_ok : checkTreeNode 12 85 14 [1,3,0,10,9,11,7,5,13,2,6] [] [] t190276 = true := by
  decide +kernel
def t190275 : CertTree := (.conflictDup 2 4 5 8)
theorem t190275_ok : checkTreeNode 12 85 14 [1,3,13,10,9,11,7,5,0,2,6] [] [] t190275 = true := by
  decide +kernel
def t190274 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190274_ok : checkTreeNode 12 85 14 [1,3,0,10,9,11,7,5,0,2,6] [13] [] t190274 = true := by
  decide +kernel
def t190273 : CertTree := (.conflictDup 4 6 8 11)
theorem t190273_ok : checkTreeNode 12 85 14 [1,3,0,9,11,10,7,5,13,2,6] [] [] t190273 = true := by
  decide +kernel
def t190272 : CertTree := (.conflictDup 2 4 5 8)
theorem t190272_ok : checkTreeNode 12 85 14 [1,3,13,9,11,10,7,5,0,2,6] [] [] t190272 = true := by
  decide +kernel
def t190271 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190271_ok : checkTreeNode 12 85 14 [1,3,0,9,11,10,7,5,0,2,6] [13] [] t190271 = true := by
  decide +kernel
def t190270 : CertTree := (.conflictDup 0 3 8 10)
theorem t190270_ok : checkTreeNode 12 85 14 [1,3,11,9,0,10,7,5,13,2,6] [] [] t190270 = true := by
  decide +kernel
def t190269 : CertTree := (.conflictDup 3 5 5 8)
theorem t190269_ok : checkTreeNode 12 85 14 [1,3,11,9,13,10,7,5,0,2,6] [] [] t190269 = true := by
  decide +kernel
def t190268 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t190268_ok : checkTreeNode 12 85 14 [1,3,11,9,0,10,7,5,0,2,6] [13] [] t190268 = true := by
  decide +kernel
def t190267 : CertTree := (.conflictDup 4 6 8 11)
theorem t190267_ok : checkTreeNode 12 85 14 [1,3,0,9,10,11,7,5,13,2,6] [] [] t190267 = true := by
  decide +kernel
def t190266 : CertTree := (.branch false t203157 [(8,t203158)])
theorem t190266_ok : checkTreeNode 12 85 14 [1,3,13,9,10,11,7,5,0,2,6] [] [] t190266 = true := by
  dsimp only [t190266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203157_ok,t203158_ok]
  decide +kernel
def t190265 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190265_ok : checkTreeNode 12 85 14 [1,3,0,9,10,11,7,5,0,2,6] [13] [] t190265 = true := by
  decide +kernel
def t165529 : CertTree := (.conflictDup 4 6 8 10)
theorem t165529_ok : checkTreeNode 12 85 13 [1,4,0,0,11,3,7,9,12,2,6] [] [] t165529 = true := by
  decide +kernel
def t165528 : CertTree := (.branch false t190706 [(2,t190707),(8,t190708)])
theorem t165528_ok : checkTreeNode 12 85 13 [1,4,0,12,11,3,7,9,0,2,6] [] [] t165528 = true := by
  dsimp only [t165528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190706_ok,t190707_ok,t190708_ok]
  decide +kernel
def t165527 : CertTree := (.conflictDup 1 3 6 8)
theorem t165527_ok : checkTreeNode 12 85 13 [1,4,12,0,11,3,7,9,0,2,6] [] [] t165527 = true := by
  decide +kernel
def t165526 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t165526_ok : checkTreeNode 12 85 13 [1,4,0,0,11,3,7,9,0,2,6] [12] [] t165526 = true := by
  decide +kernel
def t165525 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t165525_ok : checkTreeNode 12 85 13 [1,4,0,11,0,3,7,9,12,2,6] [] [] t165525 = true := by
  decide +kernel
def t165524 : CertTree := (.branch false t190703 [(2,t190704),(8,t190705)])
theorem t165524_ok : checkTreeNode 12 85 13 [1,4,0,11,12,3,7,9,0,2,6] [] [] t165524 = true := by
  dsimp only [t165524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190703_ok,t190704_ok,t190705_ok]
  decide +kernel
def t165523 : CertTree := (.conflictDup 1 3 6 8)
theorem t165523_ok : checkTreeNode 12 85 13 [1,4,12,11,0,3,7,9,0,2,6] [] [] t165523 = true := by
  decide +kernel
def t165522 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t165522_ok : checkTreeNode 12 85 13 [1,4,0,11,0,3,7,9,0,2,6] [12] [] t165522 = true := by
  decide +kernel
def t165521 : CertTree := (.conflictDup 6 8 8 11)
theorem t165521_ok : checkTreeNode 12 85 13 [1,4,0,9,0,3,7,12,11,2,6] [] [] t165521 = true := by
  decide +kernel
def t165520 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t165520_ok : checkTreeNode 12 85 13 [1,4,0,9,12,3,7,0,11,2,6] [] [] t165520 = true := by
  decide +kernel
def t165519 : CertTree := (.advance 8 10 t190702)
theorem t165519_ok : checkTreeNode 12 85 13 [1,4,12,9,0,3,7,0,11,2,6] [] [] t165519 = true := by
  dsimp only [t165519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190702_ok]
  decide +kernel
def t165518 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165518_ok : checkTreeNode 12 85 13 [1,4,0,9,0,3,7,0,11,2,6] [12] [] t165518 = true := by
  decide +kernel
def t165517 : CertTree := (.branch false t190699 [(2,t190700),(4,t190701)])
theorem t165517_ok : checkTreeNode 12 85 13 [1,4,0,9,0,3,7,11,12,2,6] [] [] t165517 = true := by
  dsimp only [t165517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190699_ok,t190700_ok,t190701_ok]
  decide +kernel
def t165516 : CertTree := (.conflictDup 3 5 5 8)
theorem t165516_ok : checkTreeNode 12 85 13 [1,4,0,9,12,3,7,11,0,2,6] [] [] t165516 = true := by
  decide +kernel
def t165515 : CertTree := (.conflictDup 2 4 5 8)
theorem t165515_ok : checkTreeNode 12 85 13 [1,4,12,9,0,3,7,11,0,2,6] [] [] t165515 = true := by
  decide +kernel
def t165514 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t165514_ok : checkTreeNode 12 85 13 [1,4,0,9,0,3,7,11,0,2,6] [12] [] t165514 = true := by
  decide +kernel
def t165513 : CertTree := (.conflictDup 3 5 8 11)
theorem t165513_ok : checkTreeNode 12 85 13 [1,4,0,9,11,3,7,0,12,2,6] [] [] t165513 = true := by
  decide +kernel
def t165512 : CertTree := (.branch false t190696 [(2,t190697),(8,t190698)])
theorem t165512_ok : checkTreeNode 12 85 13 [1,4,0,9,11,3,7,12,0,2,6] [] [] t165512 = true := by
  dsimp only [t165512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190696_ok,t190697_ok,t190698_ok]
  decide +kernel
def t165511 : CertTree := (.conflictDup 2 4 4 7)
theorem t165511_ok : checkTreeNode 12 85 13 [1,4,12,9,11,3,7,0,0,2,6] [] [] t165511 = true := by
  decide +kernel
def t165510 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t165510_ok : checkTreeNode 12 85 13 [1,4,0,9,11,3,7,0,0,2,6] [12] [] t165510 = true := by
  decide +kernel
def t165509 : CertTree := (.conflictDup 4 7 7 10)
theorem t165509_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,12,9,11,2,6] [] [] t165509 = true := by
  decide +kernel
def t165508 : CertTree := (.conflictDup 3 5 8 11)
theorem t165508_ok : checkTreeNode 12 85 13 [1,4,0,12,7,3,0,9,11,2,6] [] [] t165508 = true := by
  decide +kernel
def t165507 : CertTree := (.advance 8 10 t190695)
theorem t165507_ok : checkTreeNode 12 85 13 [1,4,12,0,7,3,0,9,11,2,6] [] [] t165507 = true := by
  dsimp only [t165507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190695_ok]
  decide +kernel
def t165506 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t165506_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,0,9,11,2,6] [12] [] t165506 = true := by
  decide +kernel
def t165505 : CertTree := (.conflictDup 6 8 8 11)
theorem t165505_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,11,9,12,2,6] [] [] t165505 = true := by
  decide +kernel
def t165504 : CertTree := (.branch false t190692 [(2,t190693),(8,t190694)])
theorem t165504_ok : checkTreeNode 12 85 13 [1,4,0,12,7,3,11,9,0,2,6] [] [] t165504 = true := by
  dsimp only [t165504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190692_ok,t190693_ok,t190694_ok]
  decide +kernel
def t165503 : CertTree := (.branch false t190689 [(3,t190690),(8,t190691)])
theorem t165503_ok : checkTreeNode 12 85 13 [1,4,12,0,7,3,11,9,0,2,6] [] [] t165503 = true := by
  dsimp only [t165503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190689_ok,t190690_ok,t190691_ok]
  decide +kernel
def t165502 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t165502_ok : checkTreeNode 12 85 13 [1,4,0,0,7,3,11,9,0,2,6] [12] [] t165502 = true := by
  decide +kernel
def t165501 : CertTree := (.conflictDup 3 6 7 9)
theorem t165501_ok : checkTreeNode 12 85 13 [1,4,0,11,7,3,0,9,12,2,6] [] [] t165501 = true := by
  decide +kernel
def t165500 : CertTree := (.conflictDup 3 6 6 8)
theorem t165500_ok : checkTreeNode 12 85 13 [1,4,0,11,7,3,12,9,0,2,6] [] [] t165500 = true := by
  decide +kernel
def t165499 : CertTree := (.branch false t190686 [(6,t190687),(8,t190688)])
theorem t165499_ok : checkTreeNode 12 85 13 [1,4,12,11,7,3,0,9,0,2,6] [] [] t165499 = true := by
  dsimp only [t165499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190686_ok,t190687_ok,t190688_ok]
  decide +kernel
def t165498 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165498_ok : checkTreeNode 12 85 13 [1,4,0,11,7,3,0,9,0,2,6] [12] [] t165498 = true := by
  decide +kernel
def t165497 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t165497_ok : checkTreeNode 12 85 13 [1,4,11,0,7,3,0,9,12,2,6] [] [] t165497 = true := by
  decide +kernel
def t165496 : CertTree := (.conflictDup 1 3 5 7)
theorem t165496_ok : checkTreeNode 12 85 13 [1,4,11,0,7,3,12,9,0,2,6] [] [] t165496 = true := by
  decide +kernel
def t165495 : CertTree := (.branch false t190683 [(6,t190684),(8,t190685)])
theorem t165495_ok : checkTreeNode 12 85 13 [1,4,11,12,7,3,0,9,0,2,6] [] [] t165495 = true := by
  dsimp only [t165495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190683_ok,t190684_ok,t190685_ok]
  decide +kernel
def t165494 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t165494_ok : checkTreeNode 12 85 13 [1,4,11,0,7,3,0,9,0,2,6] [12] [] t165494 = true := by
  decide +kernel
def t165493 : CertTree := (.branch false t190680 [(2,t190681),(6,t190682)])
theorem t165493_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,0,11,12,2,6] [] [] t165493 = true := by
  dsimp only [t165493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190680_ok,t190681_ok,t190682_ok]
  decide +kernel
def t165492 : CertTree := (.branch false t190677 [(2,t190678),(8,t190679)])
theorem t165492_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,12,11,0,2,6] [] [] t165492 = true := by
  dsimp only [t165492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190677_ok,t190678_ok,t190679_ok]
  decide +kernel
def t165491 : CertTree := (.conflictDup 1 3 3 5)
theorem t165491_ok : checkTreeNode 12 85 13 [1,4,12,9,7,3,0,11,0,2,6] [] [] t165491 = true := by
  decide +kernel
def t165490 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165490_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,0,11,0,2,6] [12] [] t165490 = true := by
  decide +kernel
def t165489 : CertTree := (.conflictDup 5 7 8 10)
theorem t165489_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,11,0,12,2,6] [] [] t165489 = true := by
  decide +kernel
def t165488 : CertTree := (.branch false t190674 [(2,t190675),(8,t190676)])
theorem t165488_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,11,12,0,2,6] [] [] t165488 = true := by
  dsimp only [t165488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190674_ok,t190675_ok,t190676_ok]
  decide +kernel
def t165487 : CertTree := (.conflictDup 2 4 4 7)
theorem t165487_ok : checkTreeNode 12 85 13 [1,4,12,9,7,3,11,0,0,2,6] [] [] t165487 = true := by
  decide +kernel
def t165486 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t165486_ok : checkTreeNode 12 85 13 [1,4,0,9,7,3,11,0,0,2,6] [12] [] t165486 = true := by
  decide +kernel
def t165485 : CertTree := (.branch false t190671 [(2,t190672),(4,t190673)])
theorem t165485_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,12,10,9,2,6] [] [] t165485 = true := by
  dsimp only [t165485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190671_ok,t190672_ok,t190673_ok]
  decide +kernel
def t165484 : CertTree := (.conflictDup 3 5 7 9)
theorem t165484_ok : checkTreeNode 12 85 13 [1,4,0,7,12,3,0,10,9,2,6] [] [] t165484 = true := by
  decide +kernel
def t165483 : CertTree := (.conflictDup 0 3 8 11)
theorem t165483_ok : checkTreeNode 12 85 13 [1,4,12,7,0,3,0,10,9,2,6] [] [] t165483 = true := by
  decide +kernel
def t165482 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t165482_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,0,10,9,2,6] [12] [] t165482 = true := by
  decide +kernel
def t165481 : CertTree := (.advance 5 7 t190670)
theorem t165481_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,10,12,9,2,6] [] [] t165481 = true := by
  dsimp only [t165481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190670_ok]
  decide +kernel
def t165480 : CertTree := (.advance 5 7 t190669)
theorem t165480_ok : checkTreeNode 12 85 13 [1,4,0,7,12,3,10,0,9,2,6] [] [] t165480 = true := by
  dsimp only [t165480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190669_ok]
  decide +kernel
def t165479 : CertTree := (.conflictDup 0 3 8 11)
theorem t165479_ok : checkTreeNode 12 85 13 [1,4,12,7,0,3,10,0,9,2,6] [] [] t165479 = true := by
  decide +kernel
def t165478 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165478_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,10,0,9,2,6] [12] [] t165478 = true := by
  decide +kernel
def t165477 : CertTree := (.branch false t190666 [(2,t190667),(4,t190668)])
theorem t165477_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,11,9,10,2,6] [] [] t165477 = true := by
  dsimp only [t165477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190666_ok,t190667_ok,t190668_ok]
  decide +kernel
def t165476 : CertTree := (.conflictDup 4 6 8 10)
theorem t165476_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,10,9,12,2,6] [] [] t165476 = true := by
  decide +kernel
def t165475 : CertTree := (.conflictDup 2 4 6 8)
theorem t165475_ok : checkTreeNode 12 85 13 [1,4,12,7,11,3,10,9,0,2,6] [] [] t165475 = true := by
  decide +kernel
def t165474 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165474_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,10,9,0,2,6] [12] [] t165474 = true := by
  decide +kernel
def t165473 : CertTree := (.branch false t190663 [(2,t190664),(8,t190665)])
theorem t165473_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,9,10,0,2,6] [] [] t165473 = true := by
  dsimp only [t165473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190663_ok,t190664_ok,t190665_ok]
  decide +kernel
def t165472 : CertTree := (.branch false t190660 [(2,t190661),(8,t190662)])
theorem t165472_ok : checkTreeNode 12 85 13 [1,4,0,7,9,3,11,10,0,2,6] [] [] t165472 = true := by
  dsimp only [t165472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190660_ok,t190661_ok,t190662_ok]
  decide +kernel
def t165471 : CertTree := (.advance 5 7 t190659)
theorem t165471_ok : checkTreeNode 12 85 13 [1,4,0,7,9,3,10,11,0,2,6] [] [] t165471 = true := by
  dsimp only [t165471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190659_ok]
  decide +kernel
def t164565 : CertTree := (.branch false t190283 [(3,t190284),(8,t190285)])
theorem t164565_ok : checkTreeNode 12 85 13 [1,3,11,0,10,9,7,5,0,2,6] [] [] t164565 = true := by
  dsimp only [t164565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190283_ok,t190284_ok,t190285_ok]
  decide +kernel
def t164564 : CertTree := (.branch false t190280 [(2,t190281),(8,t190282)])
theorem t164564_ok : checkTreeNode 12 85 13 [1,3,0,11,9,10,7,5,0,2,6] [] [] t164564 = true := by
  dsimp only [t164564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190280_ok,t190281_ok,t190282_ok]
  decide +kernel
def t164563 : CertTree := (.branch false t190277 [(3,t190278),(8,t190279)])
theorem t164563_ok : checkTreeNode 12 85 13 [1,3,11,0,9,10,7,5,0,2,6] [] [] t164563 = true := by
  dsimp only [t164563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190277_ok,t190278_ok,t190279_ok]
  decide +kernel
def t164562 : CertTree := (.branch false t190274 [(2,t190275),(8,t190276)])
theorem t164562_ok : checkTreeNode 12 85 13 [1,3,0,10,9,11,7,5,0,2,6] [] [] t164562 = true := by
  dsimp only [t164562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190274_ok,t190275_ok,t190276_ok]
  decide +kernel
def t164561 : CertTree := (.branch false t190271 [(2,t190272),(8,t190273)])
theorem t164561_ok : checkTreeNode 12 85 13 [1,3,0,9,11,10,7,5,0,2,6] [] [] t164561 = true := by
  dsimp only [t164561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190271_ok,t190272_ok,t190273_ok]
  decide +kernel
def t164560 : CertTree := (.branch false t190268 [(4,t190269),(8,t190270)])
theorem t164560_ok : checkTreeNode 12 85 13 [1,3,11,9,0,10,7,5,0,2,6] [] [] t164560 = true := by
  dsimp only [t164560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190268_ok,t190269_ok,t190270_ok]
  decide +kernel
def t164559 : CertTree := (.branch false t190265 [(2,t190266),(8,t190267)])
theorem t164559_ok : checkTreeNode 12 85 13 [1,3,0,9,10,11,7,5,0,2,6] [] [] t164559 = true := by
  dsimp only [t164559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190265_ok,t190266_ok,t190267_ok]
  decide +kernel
def t129023 : CertTree := (.conflictDup 5 8 8 11)
theorem t129023_ok : checkTreeNode 12 85 12 [1,4,0,0,0,3,7,9,11,2,6] [] [] t129023 = true := by
  decide +kernel
def t129022 : CertTree := (.branch false t165526 [(2,t165527),(3,t165528),(8,t165529)])
theorem t129022_ok : checkTreeNode 12 85 12 [1,4,0,0,11,3,7,9,0,2,6] [] [] t129022 = true := by
  dsimp only [t129022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165526_ok,t165527_ok,t165528_ok,t165529_ok]
  decide +kernel
def t129021 : CertTree := (.branch false t165522 [(2,t165523),(4,t165524),(8,t165525)])
theorem t129021_ok : checkTreeNode 12 85 12 [1,4,0,11,0,3,7,9,0,2,6] [] [] t129021 = true := by
  dsimp only [t129021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165522_ok,t165523_ok,t165524_ok,t165525_ok]
  decide +kernel
def t129020 : CertTree := (.conflictDup 0 3 6 8)
theorem t129020_ok : checkTreeNode 12 85 12 [1,4,11,0,0,3,7,9,0,2,6] [] [] t129020 = true := by
  decide +kernel
def t129019 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t129019_ok : checkTreeNode 12 85 12 [1,4,0,0,0,3,7,9,0,2,6] [11] [] t129019 = true := by
  decide +kernel
def t129018 : CertTree := (.branch false t165518 [(2,t165519),(4,t165520),(7,t165521)])
theorem t129018_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,7,0,11,2,6] [] [] t129018 = true := by
  dsimp only [t129018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165518_ok,t165519_ok,t165520_ok,t165521_ok]
  decide +kernel
def t129017 : CertTree := (.branch false t165514 [(2,t165515),(4,t165516),(8,t165517)])
theorem t129017_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,7,11,0,2,6] [] [] t129017 = true := by
  dsimp only [t129017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165514_ok,t165515_ok,t165516_ok,t165517_ok]
  decide +kernel
def t129016 : CertTree := (.branch false t165510 [(2,t165511),(7,t165512),(8,t165513)])
theorem t129016_ok : checkTreeNode 12 85 12 [1,4,0,9,11,3,7,0,0,2,6] [] [] t129016 = true := by
  dsimp only [t129016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165510_ok,t165511_ok,t165512_ok,t165513_ok]
  decide +kernel
def t129015 : CertTree := (.dual 5 [(1,p 0xbaa420e21061e3148)] [])
theorem t129015_ok : checkTreeNode 12 85 12 [1,4,11,9,0,3,7,0,0,2,6] [] [] t129015 = true := by
  decide +kernel
def t129014 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t129014_ok : checkTreeNode 12 85 12 [1,4,0,9,0,3,7,0,0,2,6] [11] [] t129014 = true := by
  decide +kernel
def t129013 : CertTree := (.branch false t165506 [(2,t165507),(3,t165508),(6,t165509)])
theorem t129013_ok : checkTreeNode 12 85 12 [1,4,0,0,7,3,0,9,11,2,6] [] [] t129013 = true := by
  dsimp only [t129013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165506_ok,t165507_ok,t165508_ok,t165509_ok]
  decide +kernel
def t129012 : CertTree := (.branch false t165502 [(2,t165503),(3,t165504),(8,t165505)])
theorem t129012_ok : checkTreeNode 12 85 12 [1,4,0,0,7,3,11,9,0,2,6] [] [] t129012 = true := by
  dsimp only [t129012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165502_ok,t165503_ok,t165504_ok,t165505_ok]
  decide +kernel
def t129011 : CertTree := (.branch false t165498 [(2,t165499),(6,t165500),(8,t165501)])
theorem t129011_ok : checkTreeNode 12 85 12 [1,4,0,11,7,3,0,9,0,2,6] [] [] t129011 = true := by
  dsimp only [t129011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165498_ok,t165499_ok,t165500_ok,t165501_ok]
  decide +kernel
def t129010 : CertTree := (.branch false t165494 [(3,t165495),(6,t165496),(8,t165497)])
theorem t129010_ok : checkTreeNode 12 85 12 [1,4,11,0,7,3,0,9,0,2,6] [] [] t129010 = true := by
  dsimp only [t129010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165494_ok,t165495_ok,t165496_ok,t165497_ok]
  decide +kernel
def t129009 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t129009_ok : checkTreeNode 12 85 12 [1,4,0,0,7,3,0,9,0,2,6] [11] [] t129009 = true := by
  decide +kernel
def t129008 : CertTree := (.conflictDup 3 6 8 11)
theorem t129008_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,0,0,11,2,6] [] [] t129008 = true := by
  decide +kernel
def t129007 : CertTree := (.branch false t165490 [(2,t165491),(6,t165492),(8,t165493)])
theorem t129007_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,0,11,0,2,6] [] [] t129007 = true := by
  dsimp only [t129007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165490_ok,t165491_ok,t165492_ok,t165493_ok]
  decide +kernel
def t129006 : CertTree := (.branch false t165486 [(2,t165487),(7,t165488),(8,t165489)])
theorem t129006_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,11,0,0,2,6] [] [] t129006 = true := by
  dsimp only [t129006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165486_ok,t165487_ok,t165488_ok,t165489_ok]
  decide +kernel
def t129005 : CertTree := (.conflictDup 0 3 3 5)
theorem t129005_ok : checkTreeNode 12 85 12 [1,4,11,9,7,3,0,0,0,2,6] [] [] t129005 = true := by
  decide +kernel
def t129004 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t129004_ok : checkTreeNode 12 85 12 [1,4,0,9,7,3,0,0,0,2,6] [11] [] t129004 = true := by
  decide +kernel
def t129003 : CertTree := (.branch false t165482 [(2,t165483),(4,t165484),(6,t165485)])
theorem t129003_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,0,10,9,2,6] [] [] t129003 = true := by
  dsimp only [t129003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165482_ok,t165483_ok,t165484_ok,t165485_ok]
  decide +kernel
def t129002 : CertTree := (.branch false t165478 [(2,t165479),(4,t165480),(7,t165481)])
theorem t129002_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,10,0,9,2,6] [] [] t129002 = true := by
  dsimp only [t129002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165478_ok,t165479_ok,t165480_ok,t165481_ok]
  decide +kernel
def t129001 : CertTree := (.advance 8 10 t165477)
theorem t129001_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,11,9,10,2,6] [] [] t129001 = true := by
  dsimp only [t129001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165477_ok]
  decide +kernel
def t129000 : CertTree := (.conflictDup 3 5 8 11)
theorem t129000_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,0,9,10,2,6] [] [] t129000 = true := by
  decide +kernel
def t128999 : CertTree := (.conflictDup 2 4 8 11)
theorem t128999_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,0,9,10,2,6] [] [] t128999 = true := by
  decide +kernel
def t128998 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t128998_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,0,9,10,2,6] [11] [] t128998 = true := by
  decide +kernel
def t128997 : CertTree := (.conflictDup 6 8 8 11)
theorem t128997_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,10,9,11,2,6] [] [] t128997 = true := by
  decide +kernel
def t128996 : CertTree := (.branch false t165474 [(2,t165475),(8,t165476)])
theorem t128996_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,10,9,0,2,6] [] [] t128996 = true := by
  dsimp only [t128996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165474_ok,t165475_ok,t165476_ok]
  decide +kernel
def t128995 : CertTree := (.conflictDup 1 4 5 8)
theorem t128995_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,10,9,0,2,6] [] [] t128995 = true := by
  decide +kernel
def t128994 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128994_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,10,9,0,2,6] [11] [] t128994 = true := by
  decide +kernel
def t128993 : CertTree := (.conflictDup 4 6 8 10)
theorem t128993_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,0,9,11,2,6] [] [] t128993 = true := by
  decide +kernel
def t128992 : CertTree := (.conflictDup 3 6 6 8)
theorem t128992_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,11,9,0,2,6] [] [] t128992 = true := by
  decide +kernel
def t128991 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t128991_ok : checkTreeNode 12 85 12 [1,4,11,7,10,3,0,9,0,2,6] [] [] t128991 = true := by
  decide +kernel
def t128990 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128990_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,0,9,0,2,6] [11] [] t128990 = true := by
  decide +kernel
def t128989 : CertTree := (.conflictDup 6 8 8 11)
theorem t128989_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,9,10,11,2,6] [] [] t128989 = true := by
  decide +kernel
def t128988 : CertTree := (.advance 5 7 t165473)
theorem t128988_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,9,10,0,2,6] [] [] t128988 = true := by
  dsimp only [t128988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165473_ok]
  decide +kernel
def t128987 : CertTree := (.conflictDup 1 4 5 8)
theorem t128987_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,9,10,0,2,6] [] [] t128987 = true := by
  decide +kernel
def t128986 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128986_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,9,10,0,2,6] [11] [] t128986 = true := by
  decide +kernel
def t128985 : CertTree := (.conflictDup 4 6 8 10)
theorem t128985_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,9,0,11,2,6] [] [] t128985 = true := by
  decide +kernel
def t128984 : CertTree := (.conflictDup 3 6 6 8)
theorem t128984_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,9,11,0,2,6] [] [] t128984 = true := by
  decide +kernel
def t128983 : CertTree := (.conflictDup 1 4 4 7)
theorem t128983_ok : checkTreeNode 12 85 12 [1,4,11,7,10,3,9,0,0,2,6] [] [] t128983 = true := by
  decide +kernel
def t128982 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128982_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,9,0,0,2,6] [11] [] t128982 = true := by
  decide +kernel
def t128981 : CertTree := (.conflictDup 3 6 8 11)
theorem t128981_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,0,10,11,2,6] [] [] t128981 = true := by
  decide +kernel
def t128980 : CertTree := (.advance 4 6 t165472)
theorem t128980_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,11,10,0,2,6] [] [] t128980 = true := by
  dsimp only [t128980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165472_ok]
  decide +kernel
def t128979 : CertTree := (.conflictDup 0 3 3 5)
theorem t128979_ok : checkTreeNode 12 85 12 [1,4,11,7,9,3,0,10,0,2,6] [] [] t128979 = true := by
  decide +kernel
def t128978 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128978_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,0,10,0,2,6] [11] [] t128978 = true := by
  decide +kernel
def t128977 : CertTree := (.conflictDup 3 6 8 11)
theorem t128977_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,10,0,11,2,6] [] [] t128977 = true := by
  decide +kernel
def t128976 : CertTree := (.advance 4 6 t165471)
theorem t128976_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,10,11,0,2,6] [] [] t128976 = true := by
  dsimp only [t128976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165471_ok]
  decide +kernel
def t128975 : CertTree := (.conflictDup 1 4 4 7)
theorem t128975_ok : checkTreeNode 12 85 12 [1,4,11,7,9,3,10,0,0,2,6] [] [] t128975 = true := by
  decide +kernel
def t128974 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128974_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,10,0,0,2,6] [11] [] t128974 = true := by
  decide +kernel
def t127578 : CertTree := (.conflictDup 4 6 8 11)
theorem t127578_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,7,5,11,2,6] [] [] t127578 = true := by
  decide +kernel
def t127577 : CertTree := (.conflictDup 3 5 5 8)
theorem t127577_ok : checkTreeNode 12 85 12 [1,3,0,11,10,9,7,5,0,2,6] [] [] t127577 = true := by
  decide +kernel
def t127576 : CertTree := (.advance 6 8 t164565)
theorem t127576_ok : checkTreeNode 12 85 12 [1,3,11,0,10,9,7,5,0,2,6] [] [] t127576 = true := by
  dsimp only [t127576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164565_ok]
  decide +kernel
def t127575 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127575_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,7,5,0,2,6] [11] [] t127575 = true := by
  decide +kernel
def t127574 : CertTree := (.conflictDup 5 7 7 9)
theorem t127574_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,7,5,11,2,6] [] [] t127574 = true := by
  decide +kernel
def t127573 : CertTree := (.conflictDup 3 5 5 8)
theorem t127573_ok : checkTreeNode 12 85 12 [1,3,0,10,11,9,7,5,0,2,6] [] [] t127573 = true := by
  decide +kernel
def t127572 : CertTree := (.conflictDup 2 4 5 8)
theorem t127572_ok : checkTreeNode 12 85 12 [1,3,11,10,0,9,7,5,0,2,6] [] [] t127572 = true := by
  decide +kernel
def t127571 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127571_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,7,5,0,2,6] [11] [] t127571 = true := by
  decide +kernel
def t127570 : CertTree := (.conflictDup 4 6 8 11)
theorem t127570_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,7,5,11,2,6] [] [] t127570 = true := by
  decide +kernel
def t127569 : CertTree := (.advance 6 8 t164564)
theorem t127569_ok : checkTreeNode 12 85 12 [1,3,0,11,9,10,7,5,0,2,6] [] [] t127569 = true := by
  dsimp only [t127569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164564_ok]
  decide +kernel
def t127568 : CertTree := (.advance 6 8 t164563)
theorem t127568_ok : checkTreeNode 12 85 12 [1,3,11,0,9,10,7,5,0,2,6] [] [] t127568 = true := by
  dsimp only [t127568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164563_ok]
  decide +kernel
def t127567 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127567_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,7,5,0,2,6] [11] [] t127567 = true := by
  decide +kernel
def t127566 : CertTree := (.conflictDup 3 5 8 11)
theorem t127566_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,7,5,11,2,6] [] [] t127566 = true := by
  decide +kernel
def t127565 : CertTree := (.advance 6 8 t164562)
theorem t127565_ok : checkTreeNode 12 85 12 [1,3,0,10,9,11,7,5,0,2,6] [] [] t127565 = true := by
  dsimp only [t127565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164562_ok]
  decide +kernel
def t127564 : CertTree := (.dual 10000 [(1250,p 0x5cb4a0524e4483143188),(1250,p 0x318c)] [])
theorem t127564_ok : checkTreeNode 12 85 12 [1,3,11,10,9,0,7,5,0,2,6] [] [] t127564 = true := by
  decide +kernel
def t127563 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127563_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,7,5,0,2,6] [11] [] t127563 = true := by
  decide +kernel
def t127562 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t127562_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,7,5,11,2,6] [] [] t127562 = true := by
  decide +kernel
def t127561 : CertTree := (.advance 6 8 t164561)
theorem t127561_ok : checkTreeNode 12 85 12 [1,3,0,9,11,10,7,5,0,2,6] [] [] t127561 = true := by
  dsimp only [t127561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164561_ok]
  decide +kernel
def t127560 : CertTree := (.advance 6 8 t164560)
theorem t127560_ok : checkTreeNode 12 85 12 [1,3,11,9,0,10,7,5,0,2,6] [] [] t127560 = true := by
  dsimp only [t127560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164560_ok]
  decide +kernel
def t127559 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127559_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,7,5,0,2,6] [11] [] t127559 = true := by
  decide +kernel
def t127558 : CertTree := (.conflictDup 3 5 8 11)
theorem t127558_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,7,5,11,2,6] [] [] t127558 = true := by
  decide +kernel
def t127557 : CertTree := (.advance 6 8 t164559)
theorem t127557_ok : checkTreeNode 12 85 12 [1,3,0,9,10,11,7,5,0,2,6] [] [] t127557 = true := by
  dsimp only [t127557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164559_ok]
  decide +kernel
def t127556 : CertTree := (.dual 10000 [(1250,p 0x5cb4a0524e4483143188),(1250,p 0x318c)] [])
theorem t127556_ok : checkTreeNode 12 85 12 [1,3,11,9,10,0,7,5,0,2,6] [] [] t127556 = true := by
  decide +kernel
def t127555 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127555_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,7,5,0,2,6] [11] [] t127555 = true := by
  decide +kernel
def t91556 : CertTree := (.branch false t129019 [(2,t129020),(3,t129021),(4,t129022),(8,t129023)])
theorem t91556_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,7,9,0,2,6] [] [] t91556 = true := by
  dsimp only [t91556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129019_ok,t129020_ok,t129021_ok,t129022_ok,t129023_ok]
  decide +kernel
def t91555 : CertTree := (.branch false t129014 [(2,t129015),(4,t129016),(7,t129017),(8,t129018)])
theorem t91555_ok : checkTreeNode 12 85 11 [1,4,0,9,0,3,7,0,0,2,6] [] [] t91555 = true := by
  dsimp only [t91555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129014_ok,t129015_ok,t129016_ok,t129017_ok,t129018_ok]
  decide +kernel
def t91554 : CertTree := (.branch false t129009 [(2,t129010),(3,t129011),(6,t129012),(8,t129013)])
theorem t91554_ok : checkTreeNode 12 85 11 [1,4,0,0,7,3,0,9,0,2,6] [] [] t91554 = true := by
  dsimp only [t91554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129009_ok,t129010_ok,t129011_ok,t129012_ok,t129013_ok]
  decide +kernel
def t91553 : CertTree := (.branch false t129004 [(2,t129005),(6,t129006),(7,t129007),(8,t129008)])
theorem t91553_ok : checkTreeNode 12 85 11 [1,4,0,9,7,3,0,0,0,2,6] [] [] t91553 = true := by
  dsimp only [t91553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129004_ok,t129005_ok,t129006_ok,t129007_ok,t129008_ok]
  decide +kernel
def t91552 : CertTree := (.advance 8 10 t129003)
theorem t91552_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,0,10,9,2,6] [] [] t91552 = true := by
  dsimp only [t91552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129003_ok]
  decide +kernel
def t91551 : CertTree := (.advance 8 10 t129002)
theorem t91551_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,10,0,9,2,6] [] [] t91551 = true := by
  dsimp only [t91551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129002_ok]
  decide +kernel
def t91550 : CertTree := (.conflictDup 3 5 8 11)
theorem t91550_ok : checkTreeNode 12 85 11 [1,4,0,7,10,3,0,0,9,2,6] [] [] t91550 = true := by
  decide +kernel
def t91549 : CertTree := (.conflictDup 2 4 8 11)
theorem t91549_ok : checkTreeNode 12 85 11 [1,4,10,7,0,3,0,0,9,2,6] [] [] t91549 = true := by
  decide +kernel
def t91548 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t91548_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,0,0,9,2,6] [10] [] t91548 = true := by
  decide +kernel
def t91547 : CertTree := (.branch false t128998 [(2,t128999),(4,t129000),(6,t129001)])
theorem t91547_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,0,9,10,2,6] [] [] t91547 = true := by
  dsimp only [t91547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128998_ok,t128999_ok,t129000_ok,t129001_ok]
  decide +kernel
def t91546 : CertTree := (.branch false t128994 [(2,t128995),(4,t128996),(8,t128997)])
theorem t91546_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,10,9,0,2,6] [] [] t91546 = true := by
  dsimp only [t91546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128994_ok,t128995_ok,t128996_ok,t128997_ok]
  decide +kernel
def t91545 : CertTree := (.branch false t128990 [(2,t128991),(6,t128992),(8,t128993)])
theorem t91545_ok : checkTreeNode 12 85 11 [1,4,0,7,10,3,0,9,0,2,6] [] [] t91545 = true := by
  dsimp only [t91545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128990_ok,t128991_ok,t128992_ok,t128993_ok]
  decide +kernel
def t91544 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t91544_ok : checkTreeNode 12 85 11 [1,4,10,7,0,3,0,9,0,2,6] [] [] t91544 = true := by
  decide +kernel
def t91543 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91543_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,0,9,0,2,6] [10] [] t91543 = true := by
  decide +kernel
def t91542 : CertTree := (.conflictDup 5 7 8 10)
theorem t91542_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,9,0,10,2,6] [] [] t91542 = true := by
  decide +kernel
def t91541 : CertTree := (.branch false t128986 [(2,t128987),(4,t128988),(8,t128989)])
theorem t91541_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,9,10,0,2,6] [] [] t91541 = true := by
  dsimp only [t91541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128986_ok,t128987_ok,t128988_ok,t128989_ok]
  decide +kernel
def t91540 : CertTree := (.branch false t128982 [(2,t128983),(7,t128984),(8,t128985)])
theorem t91540_ok : checkTreeNode 12 85 11 [1,4,0,7,10,3,9,0,0,2,6] [] [] t91540 = true := by
  dsimp only [t91540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128982_ok,t128983_ok,t128984_ok,t128985_ok]
  decide +kernel
def t91539 : CertTree := (.dual 8 [(1,p 0xbaa420e21061a3148),(1,p 0xba2420e21061a3148)] [])
theorem t91539_ok : checkTreeNode 12 85 11 [1,4,10,7,0,3,9,0,0,2,6] [] [] t91539 = true := by
  decide +kernel
def t91538 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t91538_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,9,0,0,2,6] [10] [] t91538 = true := by
  decide +kernel
def t91537 : CertTree := (.conflictDup 4 6 8 10)
theorem t91537_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,0,0,10,2,6] [] [] t91537 = true := by
  decide +kernel
def t91536 : CertTree := (.branch false t128978 [(2,t128979),(6,t128980),(8,t128981)])
theorem t91536_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,0,10,0,2,6] [] [] t91536 = true := by
  dsimp only [t91536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128978_ok,t128979_ok,t128980_ok,t128981_ok]
  decide +kernel
def t91535 : CertTree := (.branch false t128974 [(2,t128975),(7,t128976),(8,t128977)])
theorem t91535_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,10,0,0,2,6] [] [] t91535 = true := by
  dsimp only [t91535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128974_ok,t128975_ok,t128976_ok,t128977_ok]
  decide +kernel
def t91534 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t91534_ok : checkTreeNode 12 85 11 [1,4,10,7,9,3,0,0,0,2,6] [] [] t91534 = true := by
  decide +kernel
def t91533 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t91533_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,0,0,0,2,6] [10] [] t91533 = true := by
  decide +kernel
def t90485 : CertTree := (.conflictDup 6 8 8 10)
theorem t90485_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,7,5,10,2,6] [] [] t90485 = true := by
  decide +kernel
def t90484 : CertTree := (.branch false t127575 [(2,t127576),(3,t127577),(8,t127578)])
theorem t90484_ok : checkTreeNode 12 85 11 [1,3,0,0,10,9,7,5,0,2,6] [] [] t90484 = true := by
  dsimp only [t90484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127575_ok,t127576_ok,t127577_ok,t127578_ok]
  decide +kernel
def t90483 : CertTree := (.branch false t127571 [(2,t127572),(4,t127573),(8,t127574)])
theorem t90483_ok : checkTreeNode 12 85 11 [1,3,0,10,0,9,7,5,0,2,6] [] [] t90483 = true := by
  dsimp only [t90483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127571_ok,t127572_ok,t127573_ok,t127574_ok]
  decide +kernel
def t90482 : CertTree := (.dual 2 [(1,p 0x2929162108),(1,p 0x162108)] [])
theorem t90482_ok : checkTreeNode 12 85 11 [1,3,10,0,0,9,7,5,0,2,6] [] [] t90482 = true := by
  decide +kernel
def t90481 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90481_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,7,5,0,2,6] [10] [] t90481 = true := by
  decide +kernel
def t90480 : CertTree := (.conflictDup 6 8 8 10)
theorem t90480_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,7,5,10,2,6] [] [] t90480 = true := by
  decide +kernel
def t90479 : CertTree := (.branch false t127567 [(2,t127568),(3,t127569),(8,t127570)])
theorem t90479_ok : checkTreeNode 12 85 11 [1,3,0,0,9,10,7,5,0,2,6] [] [] t90479 = true := by
  dsimp only [t90479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127567_ok,t127568_ok,t127569_ok,t127570_ok]
  decide +kernel
def t90478 : CertTree := (.branch false t127563 [(2,t127564),(5,t127565),(8,t127566)])
theorem t90478_ok : checkTreeNode 12 85 11 [1,3,0,10,9,0,7,5,0,2,6] [] [] t90478 = true := by
  dsimp only [t90478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127563_ok,t127564_ok,t127565_ok,t127566_ok]
  decide +kernel
def t90477 : CertTree := (.dual 2 [(1,p 0x1494863182108),(1,p 0x63182108)] [])
theorem t90477_ok : checkTreeNode 12 85 11 [1,3,10,0,9,0,7,5,0,2,6] [] [] t90477 = true := by
  decide +kernel
def t90476 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90476_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,7,5,0,2,6] [10] [] t90476 = true := by
  decide +kernel
def t90475 : CertTree := (.conflictDup 6 8 8 10)
theorem t90475_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,7,5,10,2,6] [] [] t90475 = true := by
  decide +kernel
def t90474 : CertTree := (.branch false t127559 [(2,t127560),(4,t127561),(8,t127562)])
theorem t90474_ok : checkTreeNode 12 85 11 [1,3,0,9,0,10,7,5,0,2,6] [] [] t90474 = true := by
  dsimp only [t90474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127559_ok,t127560_ok,t127561_ok,t127562_ok]
  decide +kernel
def t90473 : CertTree := (.branch false t127555 [(2,t127556),(5,t127557),(8,t127558)])
theorem t90473_ok : checkTreeNode 12 85 11 [1,3,0,9,10,0,7,5,0,2,6] [] [] t90473 = true := by
  dsimp only [t90473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127555_ok,t127556_ok,t127557_ok,t127558_ok]
  decide +kernel
def t90472 : CertTree := (.dual 8 [(1,p 0x172d281493913452902946),(4,p 0x1a294a)] [])
theorem t90472_ok : checkTreeNode 12 85 11 [1,3,10,9,0,0,7,5,0,2,6] [] [] t90472 = true := by
  decide +kernel
def t90471 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90471_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,7,5,0,2,6] [10] [] t90471 = true := by
  decide +kernel
def t55139 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t55139_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,7,0,9,2,6] [] [] t55139 = true := by
  decide +kernel
def t55138 : CertTree := (.advance 5 7 t91556)
theorem t55138_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,7,9,0,2,6] [] [] t55138 = true := by
  dsimp only [t55138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91556_ok]
  decide +kernel
def t55137 : CertTree := (.dual 3 [(1,p 0x5d1210710830d1c318818c2)] [])
theorem t55137_ok : checkTreeNode 12 85 10 [1,4,0,0,9,3,7,0,0,2,6] [] [] t55137 = true := by
  decide +kernel
def t55136 : CertTree := (.advance 5 7 t91555)
theorem t55136_ok : checkTreeNode 12 85 10 [1,4,0,9,0,3,7,0,0,2,6] [] [] t55136 = true := by
  dsimp only [t55136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91555_ok]
  decide +kernel
def t55135 : CertTree := (.dual 2 [(1,p 0x1521081a2108),(1,p 0x2108)] [])
theorem t55135_ok : checkTreeNode 12 85 10 [1,4,9,0,0,3,7,0,0,2,6] [] [] t55135 = true := by
  decide +kernel
def t55134 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t55134_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,7,0,0,2,6] [9] [] t55134 = true := by
  decide +kernel
def t55133 : CertTree := (.dual 4 [(1,p 0x88e738b1c318818c2),(1,p 0x111ce71218c6),(1,p 0x44739c2108),(1,p 0x2239ce)] [])
theorem t55133_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,0,0,9,2,6] [] [] t55133 = true := by
  decide +kernel
def t55132 : CertTree := (.advance 4 6 t91554)
theorem t55132_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,0,9,0,2,6] [] [] t55132 = true := by
  dsimp only [t55132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91554_ok]
  decide +kernel
def t55131 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t55131_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,9,0,0,2,6] [] [] t55131 = true := by
  decide +kernel
def t55130 : CertTree := (.advance 4 6 t91553)
theorem t55130_ok : checkTreeNode 12 85 10 [1,4,0,9,7,3,0,0,0,2,6] [] [] t55130 = true := by
  dsimp only [t55130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91553_ok]
  decide +kernel
def t55129 : CertTree := (.dual 20 [(1,p 0xbae890730739478c41862083102),(7,p 0x5513c73982108)] [])
theorem t55129_ok : checkTreeNode 12 85 10 [1,4,9,0,7,3,0,0,0,2,6] [] [] t55129 = true := by
  decide +kernel
def t55128 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t55128_ok : checkTreeNode 12 85 10 [1,4,0,0,7,3,0,0,0,2,6] [9] [] t55128 = true := by
  decide +kernel
def t55127 : CertTree := (.branch false t91548 [(2,t91549),(4,t91550),(6,t91551),(7,t91552)])
theorem t55127_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,0,0,9,2,6] [] [] t55127 = true := by
  dsimp only [t55127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91548_ok,t91549_ok,t91550_ok,t91551_ok,t91552_ok]
  decide +kernel
def t55126 : CertTree := (.branch false t91543 [(2,t91544),(4,t91545),(6,t91546),(8,t91547)])
theorem t55126_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,0,9,0,2,6] [] [] t55126 = true := by
  dsimp only [t55126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91543_ok,t91544_ok,t91545_ok,t91546_ok,t91547_ok]
  decide +kernel
def t55125 : CertTree := (.branch false t91538 [(2,t91539),(4,t91540),(7,t91541),(8,t91542)])
theorem t55125_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,9,0,0,2,6] [] [] t55125 = true := by
  dsimp only [t55125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91538_ok,t91539_ok,t91540_ok,t91541_ok,t91542_ok]
  decide +kernel
def t55124 : CertTree := (.branch false t91533 [(2,t91534),(6,t91535),(7,t91536),(8,t91537)])
theorem t55124_ok : checkTreeNode 12 85 10 [1,4,0,7,9,3,0,0,0,2,6] [] [] t55124 = true := by
  dsimp only [t55124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91533_ok,t91534_ok,t91535_ok,t91536_ok,t91537_ok]
  decide +kernel
def t55123 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t55123_ok : checkTreeNode 12 85 10 [1,4,9,7,0,3,0,0,0,2,6] [] [] t55123 = true := by
  decide +kernel
def t55122 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t55122_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,0,0,0,2,6] [9] [] t55122 = true := by
  decide +kernel
def t54431 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t54431_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,7,5,9,2,6] [] [] t54431 = true := by
  decide +kernel
def t54430 : CertTree := (.branch false t90481 [(2,t90482),(3,t90483),(4,t90484),(8,t90485)])
theorem t54430_ok : checkTreeNode 12 85 10 [1,3,0,0,0,9,7,5,0,2,6] [] [] t54430 = true := by
  dsimp only [t54430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90481_ok,t90482_ok,t90483_ok,t90484_ok,t90485_ok]
  decide +kernel
def t54429 : CertTree := (.branch false t90476 [(2,t90477),(3,t90478),(5,t90479),(8,t90480)])
theorem t54429_ok : checkTreeNode 12 85 10 [1,3,0,0,9,0,7,5,0,2,6] [] [] t54429 = true := by
  dsimp only [t54429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90476_ok,t90477_ok,t90478_ok,t90479_ok,t90480_ok]
  decide +kernel
def t54428 : CertTree := (.branch false t90471 [(2,t90472),(4,t90473),(5,t90474),(8,t90475)])
theorem t54428_ok : checkTreeNode 12 85 10 [1,3,0,9,0,0,7,5,0,2,6] [] [] t54428 = true := by
  dsimp only [t54428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90471_ok,t90472_ok,t90473_ok,t90474_ok,t90475_ok]
  decide +kernel
def t54427 : CertTree := (.conflictDup 1 3 6 8)
theorem t54427_ok : checkTreeNode 12 85 10 [1,3,9,0,0,0,7,5,0,2,6] [] [] t54427 = true := by
  decide +kernel
def t54426 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t54426_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,7,5,0,2,6] [9] [] t54426 = true := by
  decide +kernel
def t29454 : CertTree := (.branch false t55134 [(2,t55135),(3,t55136),(4,t55137),(7,t55138),(8,t55139)])
theorem t29454_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,7,0,0,2,6] [] [] t29454 = true := by
  dsimp only [t29454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55134_ok,t55135_ok,t55136_ok,t55137_ok,t55138_ok,t55139_ok]
  decide +kernel
def t29453 : CertTree := (.branch false t55128 [(2,t55129),(3,t55130),(6,t55131),(7,t55132),(8,t55133)])
theorem t29453_ok : checkTreeNode 12 85 9 [1,4,0,0,7,3,0,0,0,2,6] [] [] t29453 = true := by
  dsimp only [t29453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55128_ok,t55129_ok,t55130_ok,t55131_ok,t55132_ok,t55133_ok]
  decide +kernel
def t29452 : CertTree := (.branch false t55122 [(2,t55123),(4,t55124),(6,t55125),(7,t55126),(8,t55127)])
theorem t29452_ok : checkTreeNode 12 85 9 [1,4,0,7,0,3,0,0,0,2,6] [] [] t29452 = true := by
  dsimp only [t29452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55122_ok,t55123_ok,t55124_ok,t55125_ok,t55126_ok,t55127_ok]
  decide +kernel
def t29046 : CertTree := (.branch false t54426 [(2,t54427),(3,t54428),(4,t54429),(5,t54430),(8,t54431)])
theorem t29046_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,7,5,0,2,6] [] [] t29046 = true := by
  dsimp only [t29046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54426_ok,t54427_ok,t54428_ok,t54429_ok,t54430_ok,t54431_ok]
  decide +kernel
def t14999 : CertTree := (.advance 9 11 t29454)
theorem t14999_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,7,0,0,2,6] [] [] t14999 = true := by
  dsimp only [t14999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29454_ok]
  decide +kernel
def t14998 : CertTree := (.advance 9 11 t29453)
theorem t14998_ok : checkTreeNode 12 85 8 [1,4,0,0,7,3,0,0,0,2,6] [] [] t14998 = true := by
  dsimp only [t14998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29453_ok]
  decide +kernel
def t14997 : CertTree := (.advance 9 11 t29452)
theorem t14997_ok : checkTreeNode 12 85 8 [1,4,0,7,0,3,0,0,0,2,6] [] [] t14997 = true := by
  dsimp only [t14997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29452_ok]
  decide +kernel
def t14996 : CertTree := (.dual 8 [(1,p 0x175d120e61e68841842082102),(1,p 0x1544f1ce61a2108),(1,p 0x111ce7162108)] [])
theorem t14996_ok : checkTreeNode 12 85 8 [1,4,7,0,0,3,0,0,0,2,6] [] [] t14996 = true := by
  decide +kernel
def t14995 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t14995_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,0,0,2,6] [7] [] t14995 = true := by
  decide +kernel
def t14793 : CertTree := (.dual 48 [(2,p 0x5d344f34518828c2),(1,p 0x4d13cd2c418820c2),(2,p 0x4513cd24418820c2),(3,p 0x44f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t14793_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,5,7,2,6] [] [] t14793 = true := by
  decide +kernel
def t14792 : CertTree := (.advance 9 11 t29046)
theorem t14792_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,7,5,0,2,6] [] [] t14792 = true := by
  dsimp only [t14792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29046_ok]
  decide +kernel
end Pure12L85
