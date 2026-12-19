import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208801 : CertTree := (.conflictDup 5 7 8 11)
theorem t208801_ok : checkTreeNode 12 85 16 [1,9,0,5,8,3,15,7,12,2,4] [] [] t208801 = true := by
  decide +kernel
def t208800 : CertTree := (.conflictDup 0 3 7 11)
theorem t208800_ok : checkTreeNode 12 85 16 [1,9,15,5,8,3,0,7,12,2,4] [] [] t208800 = true := by
  decide +kernel
def t208799 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t208799_ok : checkTreeNode 12 85 16 [1,9,0,5,8,3,0,7,12,2,4] [15] [] t208799 = true := by
  decide +kernel
def t208798 : CertTree := (.conflictDup 6 8 8 11)
theorem t208798_ok : checkTreeNode 12 85 16 [1,7,0,5,9,3,10,11,15,2,4] [] [] t208798 = true := by
  decide +kernel
def t208797 : CertTree := (.conflictDup 1 3 4 7)
theorem t208797_ok : checkTreeNode 12 85 16 [1,7,15,5,9,3,10,11,0,2,4] [] [] t208797 = true := by
  decide +kernel
def t208796 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208796_ok : checkTreeNode 12 85 16 [1,7,0,5,9,3,10,11,0,2,4] [15] [] t208796 = true := by
  decide +kernel
def t203403 : CertTree := (.branch false t208799 [(2,t208800),(6,t208801)])
theorem t203403_ok : checkTreeNode 12 85 15 [1,9,0,5,8,3,0,7,12,2,4] [] [] t203403 = true := by
  dsimp only [t203403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208799_ok,t208800_ok,t208801_ok]
  decide +kernel
def t203402 : CertTree := (.conflictDup 4 6 8 11)
theorem t203402_ok : checkTreeNode 12 85 15 [1,8,0,5,14,3,7,12,11,2,4] [] [] t203402 = true := by
  decide +kernel
def t203401 : CertTree := (.conflictDup 0 3 7 9)
theorem t203401_ok : checkTreeNode 12 85 15 [1,8,14,5,0,3,7,12,11,2,4] [] [] t203401 = true := by
  decide +kernel
def t203400 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t203400_ok : checkTreeNode 12 85 15 [1,8,0,5,0,3,7,12,11,2,4] [14] [] t203400 = true := by
  decide +kernel
def t203399 : CertTree := (.conflictDup 4 7 7 11)
theorem t203399_ok : checkTreeNode 12 85 15 [1,7,0,5,14,3,10,12,9,2,4] [] [] t203399 = true := by
  decide +kernel
def t203398 : CertTree := (.conflictDup 0 4 7 11)
theorem t203398_ok : checkTreeNode 12 85 15 [1,7,14,5,0,3,10,12,9,2,4] [] [] t203398 = true := by
  decide +kernel
def t203397 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t203397_ok : checkTreeNode 12 85 15 [1,7,0,5,0,3,10,12,9,2,4] [14] [] t203397 = true := by
  decide +kernel
def t203396 : CertTree := (.conflictDup 0 4 7 10)
theorem t203396_ok : checkTreeNode 12 85 15 [1,7,12,5,0,3,10,14,9,2,4] [] [] t203396 = true := by
  decide +kernel
def t203395 : CertTree := (.conflictDup 2 4 4 6)
theorem t203395_ok : checkTreeNode 12 85 15 [1,7,12,5,14,3,10,0,9,2,4] [] [] t203395 = true := by
  decide +kernel
def t203394 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203394_ok : checkTreeNode 12 85 15 [1,7,12,5,0,3,10,0,9,2,4] [14] [] t203394 = true := by
  decide +kernel
def t203393 : CertTree := (.conflictDup 4 6 8 11)
theorem t203393_ok : checkTreeNode 12 85 15 [1,7,0,5,14,3,9,10,11,2,4] [] [] t203393 = true := by
  decide +kernel
def t203392 : CertTree := (.conflictDup 0 4 7 11)
theorem t203392_ok : checkTreeNode 12 85 15 [1,7,14,5,0,3,9,10,11,2,4] [] [] t203392 = true := by
  decide +kernel
def t203391 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t203391_ok : checkTreeNode 12 85 15 [1,7,0,5,0,3,9,10,11,2,4] [14] [] t203391 = true := by
  decide +kernel
def t203390 : CertTree := (.conflictDup 6 8 8 11)
theorem t203390_ok : checkTreeNode 12 85 15 [1,7,0,5,10,3,9,11,14,2,4] [] [] t203390 = true := by
  decide +kernel
def t203389 : CertTree := (.conflictDup 0 3 4 7)
theorem t203389_ok : checkTreeNode 12 85 15 [1,7,14,5,10,3,9,11,0,2,4] [] [] t203389 = true := by
  decide +kernel
def t203388 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203388_ok : checkTreeNode 12 85 15 [1,7,0,5,10,3,9,11,0,2,4] [14] [] t203388 = true := by
  decide +kernel
def t203387 : CertTree := (.branch false t208796 [(2,t208797),(8,t208798)])
theorem t203387_ok : checkTreeNode 12 85 15 [1,7,0,5,9,3,10,11,0,2,4] [] [] t203387 = true := by
  dsimp only [t203387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208796_ok,t208797_ok,t208798_ok]
  decide +kernel
def t190744 : CertTree := (.conflictDup 6 8 8 10)
theorem t190744_ok : checkTreeNode 12 85 14 [1,9,12,5,0,3,8,7,13,2,4] [] [] t190744 = true := by
  decide +kernel
def t190743 : CertTree := (.conflictDup 3 5 5 8)
theorem t190743_ok : checkTreeNode 12 85 14 [1,9,12,5,13,3,8,7,0,2,4] [] [] t190743 = true := by
  decide +kernel
def t190742 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t190742_ok : checkTreeNode 12 85 14 [1,9,12,5,0,3,8,7,0,2,4] [13] [] t190742 = true := by
  decide +kernel
def t190741 : CertTree := (.advance 8 10 t203403)
theorem t190741_ok : checkTreeNode 12 85 14 [1,9,0,5,8,3,0,7,12,2,4] [] [] t190741 = true := by
  dsimp only [t190741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203403_ok]
  decide +kernel
def t190740 : CertTree := (.branch false t203400 [(2,t203401),(4,t203402)])
theorem t190740_ok : checkTreeNode 12 85 14 [1,8,0,5,0,3,7,12,11,2,4] [] [] t190740 = true := by
  dsimp only [t190740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203400_ok,t203401_ok,t203402_ok]
  decide +kernel
def t190739 : CertTree := (.conflictDup 4 6 8 10)
theorem t190739_ok : checkTreeNode 12 85 14 [1,8,0,5,12,3,7,11,13,2,4] [] [] t190739 = true := by
  decide +kernel
def t190738 : CertTree := (.conflictDup 2 4 6 8)
theorem t190738_ok : checkTreeNode 12 85 14 [1,8,13,5,12,3,7,11,0,2,4] [] [] t190738 = true := by
  decide +kernel
def t190737 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190737_ok : checkTreeNode 12 85 14 [1,8,0,5,12,3,7,11,0,2,4] [13] [] t190737 = true := by
  decide +kernel
def t190736 : CertTree := (.conflictDup 0 4 7 9)
theorem t190736_ok : checkTreeNode 12 85 14 [1,8,11,5,0,3,7,13,12,2,4] [] [] t190736 = true := by
  decide +kernel
def t190735 : CertTree := (.conflictDup 3 5 8 11)
theorem t190735_ok : checkTreeNode 12 85 14 [1,8,11,5,13,3,7,0,12,2,4] [] [] t190735 = true := by
  decide +kernel
def t190734 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t190734_ok : checkTreeNode 12 85 14 [1,8,11,5,0,3,7,0,12,2,4] [13] [] t190734 = true := by
  decide +kernel
def t190733 : CertTree := (.branch false t203397 [(2,t203398),(4,t203399)])
theorem t190733_ok : checkTreeNode 12 85 14 [1,7,0,5,0,3,10,12,9,2,4] [] [] t190733 = true := by
  dsimp only [t190733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203397_ok,t203398_ok,t203399_ok]
  decide +kernel
def t190732 : CertTree := (.branch false t203394 [(4,t203395),(7,t203396)])
theorem t190732_ok : checkTreeNode 12 85 14 [1,7,12,5,0,3,10,0,9,2,4] [] [] t190732 = true := by
  dsimp only [t190732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203394_ok,t203395_ok,t203396_ok]
  decide +kernel
def t190731 : CertTree := (.conflictDup 4 6 8 11)
theorem t190731_ok : checkTreeNode 12 85 14 [1,7,0,5,13,3,11,9,10,2,4] [] [] t190731 = true := by
  decide +kernel
def t190730 : CertTree := (.conflictDup 1 4 7 11)
theorem t190730_ok : checkTreeNode 12 85 14 [1,7,13,5,0,3,11,9,10,2,4] [] [] t190730 = true := by
  decide +kernel
def t190729 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t190729_ok : checkTreeNode 12 85 14 [1,7,0,5,0,3,11,9,10,2,4] [13] [] t190729 = true := by
  decide +kernel
def t190728 : CertTree := (.branch false t203391 [(2,t203392),(4,t203393)])
theorem t190728_ok : checkTreeNode 12 85 14 [1,7,0,5,0,3,9,10,11,2,4] [] [] t190728 = true := by
  dsimp only [t190728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203391_ok,t203392_ok,t203393_ok]
  decide +kernel
def t190727 : CertTree := (.branch false t203388 [(2,t203389),(8,t203390)])
theorem t190727_ok : checkTreeNode 12 85 14 [1,7,0,5,10,3,9,11,0,2,4] [] [] t190727 = true := by
  dsimp only [t190727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203388_ok,t203389_ok,t203390_ok]
  decide +kernel
def t190726 : CertTree := (.advance 3 5 t203387)
theorem t190726_ok : checkTreeNode 12 85 14 [1,7,0,5,9,3,10,11,0,2,4] [] [] t190726 = true := by
  dsimp only [t190726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203387_ok]
  decide +kernel
def t165601 : CertTree := (.conflictDup 5 8 8 11)
theorem t165601_ok : checkTreeNode 12 85 13 [1,9,0,5,0,3,8,7,12,2,4] [] [] t165601 = true := by
  decide +kernel
def t165600 : CertTree := (.conflictDup 4 6 6 8)
theorem t165600_ok : checkTreeNode 12 85 13 [1,9,0,5,12,3,8,7,0,2,4] [] [] t165600 = true := by
  decide +kernel
def t165599 : CertTree := (.branch false t190742 [(4,t190743),(8,t190744)])
theorem t165599_ok : checkTreeNode 12 85 13 [1,9,12,5,0,3,8,7,0,2,4] [] [] t165599 = true := by
  dsimp only [t165599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190742_ok,t190743_ok,t190744_ok]
  decide +kernel
def t165598 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t165598_ok : checkTreeNode 12 85 13 [1,9,0,5,0,3,8,7,0,2,4] [12] [] t165598 = true := by
  decide +kernel
def t165597 : CertTree := (.advance 3 5 t190741)
theorem t165597_ok : checkTreeNode 12 85 13 [1,9,0,5,8,3,0,7,12,2,4] [] [] t165597 = true := by
  dsimp only [t165597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190741_ok]
  decide +kernel
def t165596 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t165596_ok : checkTreeNode 12 85 13 [1,9,0,5,8,3,12,7,0,2,4] [] [] t165596 = true := by
  decide +kernel
def t165595 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t165595_ok : checkTreeNode 12 85 13 [1,9,12,5,8,3,0,7,0,2,4] [] [] t165595 = true := by
  decide +kernel
def t165594 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t165594_ok : checkTreeNode 12 85 13 [1,9,0,5,8,3,0,7,0,2,4] [12] [] t165594 = true := by
  decide +kernel
def t165593 : CertTree := (.advance 8 10 t190740)
theorem t165593_ok : checkTreeNode 12 85 13 [1,8,0,5,0,3,7,12,11,2,4] [] [] t165593 = true := by
  dsimp only [t165593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190740_ok]
  decide +kernel
def t165592 : CertTree := (.conflictDup 3 5 8 11)
theorem t165592_ok : checkTreeNode 12 85 13 [1,8,0,5,12,3,7,0,11,2,4] [] [] t165592 = true := by
  decide +kernel
def t165591 : CertTree := (.conflictDup 2 4 8 11)
theorem t165591_ok : checkTreeNode 12 85 13 [1,8,12,5,0,3,7,0,11,2,4] [] [] t165591 = true := by
  decide +kernel
def t165590 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165590_ok : checkTreeNode 12 85 13 [1,8,0,5,0,3,7,0,11,2,4] [12] [] t165590 = true := by
  decide +kernel
def t165589 : CertTree := (.conflictDup 6 8 8 11)
theorem t165589_ok : checkTreeNode 12 85 13 [1,8,0,5,0,3,7,11,12,2,4] [] [] t165589 = true := by
  decide +kernel
def t165588 : CertTree := (.branch false t190737 [(2,t190738),(8,t190739)])
theorem t165588_ok : checkTreeNode 12 85 13 [1,8,0,5,12,3,7,11,0,2,4] [] [] t165588 = true := by
  dsimp only [t165588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190737_ok,t190738_ok,t190739_ok]
  decide +kernel
def t165587 : CertTree := (.conflictDup 0 3 5 8)
theorem t165587_ok : checkTreeNode 12 85 13 [1,8,12,5,0,3,7,11,0,2,4] [] [] t165587 = true := by
  decide +kernel
def t165586 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t165586_ok : checkTreeNode 12 85 13 [1,8,0,5,0,3,7,11,0,2,4] [12] [] t165586 = true := by
  decide +kernel
def t165585 : CertTree := (.conflictDup 4 6 8 10)
theorem t165585_ok : checkTreeNode 12 85 13 [1,8,0,5,11,3,7,0,12,2,4] [] [] t165585 = true := by
  decide +kernel
def t165584 : CertTree := (.conflictDup 3 6 6 8)
theorem t165584_ok : checkTreeNode 12 85 13 [1,8,0,5,11,3,7,12,0,2,4] [] [] t165584 = true := by
  decide +kernel
def t165583 : CertTree := (.conflictDup 0 3 4 7)
theorem t165583_ok : checkTreeNode 12 85 13 [1,8,12,5,11,3,7,0,0,2,4] [] [] t165583 = true := by
  decide +kernel
def t165582 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t165582_ok : checkTreeNode 12 85 13 [1,8,0,5,11,3,7,0,0,2,4] [12] [] t165582 = true := by
  decide +kernel
def t165581 : CertTree := (.branch false t190734 [(4,t190735),(7,t190736)])
theorem t165581_ok : checkTreeNode 12 85 13 [1,8,11,5,0,3,7,0,12,2,4] [] [] t165581 = true := by
  dsimp only [t165581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190734_ok,t190735_ok,t190736_ok]
  decide +kernel
def t165580 : CertTree := (.conflictDup 1 3 6 8)
theorem t165580_ok : checkTreeNode 12 85 13 [1,8,11,5,0,3,7,12,0,2,4] [] [] t165580 = true := by
  decide +kernel
def t165579 : CertTree := (.conflictDup 0 3 3 6)
theorem t165579_ok : checkTreeNode 12 85 13 [1,8,11,5,12,3,7,0,0,2,4] [] [] t165579 = true := by
  decide +kernel
def t165578 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t165578_ok : checkTreeNode 12 85 13 [1,8,11,5,0,3,7,0,0,2,4] [12] [] t165578 = true := by
  decide +kernel
def t165577 : CertTree := (.conflictDup 5 7 8 11)
theorem t165577_ok : checkTreeNode 12 85 13 [1,7,0,5,0,3,12,10,9,2,4] [] [] t165577 = true := by
  decide +kernel
def t165576 : CertTree := (.conflictDup 4 6 8 11)
theorem t165576_ok : checkTreeNode 12 85 13 [1,7,0,5,12,3,0,10,9,2,4] [] [] t165576 = true := by
  decide +kernel
def t165575 : CertTree := (.conflictDup 0 4 7 11)
theorem t165575_ok : checkTreeNode 12 85 13 [1,7,12,5,0,3,0,10,9,2,4] [] [] t165575 = true := by
  decide +kernel
def t165574 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t165574_ok : checkTreeNode 12 85 13 [1,7,0,5,0,3,0,10,9,2,4] [12] [] t165574 = true := by
  decide +kernel
def t165573 : CertTree := (.advance 5 7 t190733)
theorem t165573_ok : checkTreeNode 12 85 13 [1,7,0,5,0,3,10,12,9,2,4] [] [] t165573 = true := by
  dsimp only [t165573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190733_ok]
  decide +kernel
def t165572 : CertTree := (.conflictDup 4 6 8 11)
theorem t165572_ok : checkTreeNode 12 85 13 [1,7,0,5,12,3,10,0,9,2,4] [] [] t165572 = true := by
  decide +kernel
def t165571 : CertTree := (.advance 5 7 t190732)
theorem t165571_ok : checkTreeNode 12 85 13 [1,7,12,5,0,3,10,0,9,2,4] [] [] t165571 = true := by
  dsimp only [t165571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190732_ok]
  decide +kernel
def t165570 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165570_ok : checkTreeNode 12 85 13 [1,7,0,5,0,3,10,0,9,2,4] [12] [] t165570 = true := by
  decide +kernel
def t165569 : CertTree := (.branch false t190729 [(2,t190730),(4,t190731)])
theorem t165569_ok : checkTreeNode 12 85 13 [1,7,0,5,0,3,11,9,10,2,4] [] [] t165569 = true := by
  dsimp only [t165569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190729_ok,t190730_ok,t190731_ok]
  decide +kernel
def t165568 : CertTree := (.conflictDup 3 6 8 11)
theorem t165568_ok : checkTreeNode 12 85 13 [1,7,0,5,10,3,11,9,12,2,4] [] [] t165568 = true := by
  decide +kernel
def t165567 : CertTree := (.conflictDup 0 3 6 8)
theorem t165567_ok : checkTreeNode 12 85 13 [1,7,12,5,10,3,11,9,0,2,4] [] [] t165567 = true := by
  decide +kernel
def t165566 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165566_ok : checkTreeNode 12 85 13 [1,7,0,5,10,3,11,9,0,2,4] [12] [] t165566 = true := by
  decide +kernel
def t165565 : CertTree := (.advance 8 10 t190728)
theorem t165565_ok : checkTreeNode 12 85 13 [1,7,0,5,0,3,9,10,11,2,4] [] [] t165565 = true := by
  dsimp only [t165565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190728_ok]
  decide +kernel
def t165564 : CertTree := (.advance 4 6 t190727)
theorem t165564_ok : checkTreeNode 12 85 13 [1,7,0,5,10,3,9,11,0,2,4] [] [] t165564 = true := by
  dsimp only [t165564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190727_ok]
  decide +kernel
def t165563 : CertTree := (.advance 5 7 t190726)
theorem t165563_ok : checkTreeNode 12 85 13 [1,7,0,5,9,3,10,11,0,2,4] [] [] t165563 = true := by
  dsimp only [t165563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190726_ok]
  decide +kernel
def t129154 : CertTree := (.branch false t165598 [(2,t165599),(4,t165600),(8,t165601)])
theorem t129154_ok : checkTreeNode 12 85 12 [1,9,0,5,0,3,8,7,0,2,4] [] [] t129154 = true := by
  dsimp only [t129154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165598_ok,t165599_ok,t165600_ok,t165601_ok]
  decide +kernel
def t129153 : CertTree := (.branch false t165594 [(2,t165595),(6,t165596),(8,t165597)])
theorem t129153_ok : checkTreeNode 12 85 12 [1,9,0,5,8,3,0,7,0,2,4] [] [] t129153 = true := by
  dsimp only [t129153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165594_ok,t165595_ok,t165596_ok,t165597_ok]
  decide +kernel
def t129152 : CertTree := (.conflictDup 1 3 8 11)
theorem t129152_ok : checkTreeNode 12 85 12 [1,9,8,5,0,3,0,7,11,2,4] [] [] t129152 = true := by
  decide +kernel
def t129151 : CertTree := (.conflictDup 0 3 6 8)
theorem t129151_ok : checkTreeNode 12 85 12 [1,9,8,5,0,3,11,7,0,2,4] [] [] t129151 = true := by
  decide +kernel
def t129150 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t129150_ok : checkTreeNode 12 85 12 [1,9,8,5,11,3,0,7,0,2,4] [] [] t129150 = true := by
  decide +kernel
def t129149 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129149_ok : checkTreeNode 12 85 12 [1,9,8,5,0,3,0,7,0,2,4] [11] [] t129149 = true := by
  decide +kernel
def t129148 : CertTree := (.conflictDup 6 8 8 11)
theorem t129148_ok : checkTreeNode 12 85 12 [1,8,0,5,0,3,10,7,11,2,4] [] [] t129148 = true := by
  decide +kernel
def t129147 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t129147_ok : checkTreeNode 12 85 12 [1,8,0,5,11,3,10,7,0,2,4] [] [] t129147 = true := by
  decide +kernel
def t129146 : CertTree := (.conflictDup 0 3 5 8)
theorem t129146_ok : checkTreeNode 12 85 12 [1,8,11,5,0,3,10,7,0,2,4] [] [] t129146 = true := by
  decide +kernel
def t129145 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129145_ok : checkTreeNode 12 85 12 [1,8,0,5,0,3,10,7,0,2,4] [11] [] t129145 = true := by
  decide +kernel
def t129144 : CertTree := (.conflictDup 4 6 8 10)
theorem t129144_ok : checkTreeNode 12 85 12 [1,8,0,5,10,3,0,7,11,2,4] [] [] t129144 = true := by
  decide +kernel
def t129143 : CertTree := (.conflictDup 3 6 6 8)
theorem t129143_ok : checkTreeNode 12 85 12 [1,8,0,5,10,3,11,7,0,2,4] [] [] t129143 = true := by
  decide +kernel
def t129142 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t129142_ok : checkTreeNode 12 85 12 [1,8,11,5,10,3,0,7,0,2,4] [] [] t129142 = true := by
  decide +kernel
def t129141 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129141_ok : checkTreeNode 12 85 12 [1,8,0,5,10,3,0,7,0,2,4] [11] [] t129141 = true := by
  decide +kernel
def t129140 : CertTree := (.conflictDup 0 4 7 11)
theorem t129140_ok : checkTreeNode 12 85 12 [1,8,10,5,0,3,0,7,11,2,4] [] [] t129140 = true := by
  decide +kernel
def t129139 : CertTree := (.conflictDup 1 3 6 8)
theorem t129139_ok : checkTreeNode 12 85 12 [1,8,10,5,0,3,11,7,0,2,4] [] [] t129139 = true := by
  decide +kernel
def t129138 : CertTree := (.conflictDup 0 3 3 6)
theorem t129138_ok : checkTreeNode 12 85 12 [1,8,10,5,11,3,0,7,0,2,4] [] [] t129138 = true := by
  decide +kernel
def t129137 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129137_ok : checkTreeNode 12 85 12 [1,8,10,5,0,3,0,7,0,2,4] [11] [] t129137 = true := by
  decide +kernel
def t129136 : CertTree := (.branch false t165590 [(2,t165591),(4,t165592),(7,t165593)])
theorem t129136_ok : checkTreeNode 12 85 12 [1,8,0,5,0,3,7,0,11,2,4] [] [] t129136 = true := by
  dsimp only [t129136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165590_ok,t165591_ok,t165592_ok,t165593_ok]
  decide +kernel
def t129135 : CertTree := (.branch false t165586 [(2,t165587),(4,t165588),(8,t165589)])
theorem t129135_ok : checkTreeNode 12 85 12 [1,8,0,5,0,3,7,11,0,2,4] [] [] t129135 = true := by
  dsimp only [t129135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165586_ok,t165587_ok,t165588_ok,t165589_ok]
  decide +kernel
def t129134 : CertTree := (.branch false t165582 [(2,t165583),(7,t165584),(8,t165585)])
theorem t129134_ok : checkTreeNode 12 85 12 [1,8,0,5,11,3,7,0,0,2,4] [] [] t129134 = true := by
  dsimp only [t129134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165582_ok,t165583_ok,t165584_ok,t165585_ok]
  decide +kernel
def t129133 : CertTree := (.branch false t165578 [(4,t165579),(7,t165580),(8,t165581)])
theorem t129133_ok : checkTreeNode 12 85 12 [1,8,11,5,0,3,7,0,0,2,4] [] [] t129133 = true := by
  dsimp only [t129133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165578_ok,t165579_ok,t165580_ok,t165581_ok]
  decide +kernel
def t129132 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t129132_ok : checkTreeNode 12 85 12 [1,8,0,5,0,3,7,0,0,2,4] [11] [] t129132 = true := by
  decide +kernel
def t129131 : CertTree := (.branch false t165574 [(2,t165575),(4,t165576),(6,t165577)])
theorem t129131_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,0,10,9,2,4] [] [] t129131 = true := by
  dsimp only [t129131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165574_ok,t165575_ok,t165576_ok,t165577_ok]
  decide +kernel
def t129130 : CertTree := (.branch false t165570 [(2,t165571),(4,t165572),(7,t165573)])
theorem t129130_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,10,0,9,2,4] [] [] t129130 = true := by
  dsimp only [t129130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165570_ok,t165571_ok,t165572_ok,t165573_ok]
  decide +kernel
def t129129 : CertTree := (.advance 8 10 t165569)
theorem t129129_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,11,9,10,2,4] [] [] t129129 = true := by
  dsimp only [t129129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165569_ok]
  decide +kernel
def t129128 : CertTree := (.conflictDup 3 5 8 11)
theorem t129128_ok : checkTreeNode 12 85 12 [1,7,0,5,11,3,0,9,10,2,4] [] [] t129128 = true := by
  decide +kernel
def t129127 : CertTree := (.conflictDup 2 4 8 11)
theorem t129127_ok : checkTreeNode 12 85 12 [1,7,11,5,0,3,0,9,10,2,4] [] [] t129127 = true := by
  decide +kernel
def t129126 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t129126_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,0,9,10,2,4] [11] [] t129126 = true := by
  decide +kernel
def t129125 : CertTree := (.conflictDup 5 7 8 10)
theorem t129125_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,10,9,11,2,4] [] [] t129125 = true := by
  decide +kernel
def t129124 : CertTree := (.conflictDup 3 6 6 8)
theorem t129124_ok : checkTreeNode 12 85 12 [1,7,0,5,11,3,10,9,0,2,4] [] [] t129124 = true := by
  decide +kernel
def t129123 : CertTree := (.conflictDup 0 3 6 8)
theorem t129123_ok : checkTreeNode 12 85 12 [1,7,11,5,0,3,10,9,0,2,4] [] [] t129123 = true := by
  decide +kernel
def t129122 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129122_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,10,9,0,2,4] [11] [] t129122 = true := by
  decide +kernel
def t129121 : CertTree := (.conflictDup 4 6 8 10)
theorem t129121_ok : checkTreeNode 12 85 12 [1,7,0,5,10,3,0,9,11,2,4] [] [] t129121 = true := by
  decide +kernel
def t129120 : CertTree := (.branch false t165566 [(2,t165567),(8,t165568)])
theorem t129120_ok : checkTreeNode 12 85 12 [1,7,0,5,10,3,11,9,0,2,4] [] [] t129120 = true := by
  dsimp only [t129120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165566_ok,t165567_ok,t165568_ok]
  decide +kernel
def t129119 : CertTree := (.conflictDup 1 3 3 6)
theorem t129119_ok : checkTreeNode 12 85 12 [1,7,11,5,10,3,0,9,0,2,4] [] [] t129119 = true := by
  decide +kernel
def t129118 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129118_ok : checkTreeNode 12 85 12 [1,7,0,5,10,3,0,9,0,2,4] [11] [] t129118 = true := by
  decide +kernel
def t129117 : CertTree := (.conflictDup 1 3 8 11)
theorem t129117_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,0,9,11,2,4] [] [] t129117 = true := by
  decide +kernel
def t129116 : CertTree := (.conflictDup 0 4 5 8)
theorem t129116_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,11,9,0,2,4] [] [] t129116 = true := by
  decide +kernel
def t129115 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t129115_ok : checkTreeNode 12 85 12 [1,7,10,5,11,3,0,9,0,2,4] [] [] t129115 = true := by
  decide +kernel
def t129114 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t129114_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,0,9,0,2,4] [11] [] t129114 = true := by
  decide +kernel
def t129113 : CertTree := (.advance 5 7 t165565)
theorem t129113_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,9,10,11,2,4] [] [] t129113 = true := by
  dsimp only [t129113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165565_ok]
  decide +kernel
def t129112 : CertTree := (.conflictDup 3 6 6 8)
theorem t129112_ok : checkTreeNode 12 85 12 [1,7,0,5,11,3,9,10,0,2,4] [] [] t129112 = true := by
  decide +kernel
def t129111 : CertTree := (.conflictDup 0 3 6 8)
theorem t129111_ok : checkTreeNode 12 85 12 [1,7,11,5,0,3,9,10,0,2,4] [] [] t129111 = true := by
  decide +kernel
def t129110 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129110_ok : checkTreeNode 12 85 12 [1,7,0,5,0,3,9,10,0,2,4] [11] [] t129110 = true := by
  decide +kernel
def t129109 : CertTree := (.conflictDup 4 6 8 10)
theorem t129109_ok : checkTreeNode 12 85 12 [1,7,0,5,10,3,9,0,11,2,4] [] [] t129109 = true := by
  decide +kernel
def t129108 : CertTree := (.advance 5 7 t165564)
theorem t129108_ok : checkTreeNode 12 85 12 [1,7,0,5,10,3,9,11,0,2,4] [] [] t129108 = true := by
  dsimp only [t129108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165564_ok]
  decide +kernel
def t129107 : CertTree := (.conflictDup 1 3 3 6)
theorem t129107_ok : checkTreeNode 12 85 12 [1,7,11,5,10,3,9,0,0,2,4] [] [] t129107 = true := by
  decide +kernel
def t129106 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t129106_ok : checkTreeNode 12 85 12 [1,7,0,5,10,3,9,0,0,2,4] [11] [] t129106 = true := by
  decide +kernel
def t129105 : CertTree := (.conflictDup 1 3 8 11)
theorem t129105_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,9,0,11,2,4] [] [] t129105 = true := by
  decide +kernel
def t129104 : CertTree := (.conflictDup 0 4 5 8)
theorem t129104_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,9,11,0,2,4] [] [] t129104 = true := by
  decide +kernel
def t129103 : CertTree := (.conflictDup 0 4 4 7)
theorem t129103_ok : checkTreeNode 12 85 12 [1,7,10,5,11,3,9,0,0,2,4] [] [] t129103 = true := by
  decide +kernel
def t129102 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t129102_ok : checkTreeNode 12 85 12 [1,7,10,5,0,3,9,0,0,2,4] [11] [] t129102 = true := by
  decide +kernel
def t129101 : CertTree := (.conflictDup 3 6 8 11)
theorem t129101_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,0,10,11,2,4] [] [] t129101 = true := by
  decide +kernel
def t129100 : CertTree := (.conflictDup 3 5 5 7)
theorem t129100_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,11,10,0,2,4] [] [] t129100 = true := by
  decide +kernel
def t129099 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t129099_ok : checkTreeNode 12 85 12 [1,7,11,5,9,3,0,10,0,2,4] [] [] t129099 = true := by
  decide +kernel
def t129098 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t129098_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,0,10,0,2,4] [11] [] t129098 = true := by
  decide +kernel
def t129097 : CertTree := (.conflictDup 3 6 8 11)
theorem t129097_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,10,0,11,2,4] [] [] t129097 = true := by
  decide +kernel
def t129096 : CertTree := (.advance 4 6 t165563)
theorem t129096_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,10,11,0,2,4] [] [] t129096 = true := by
  dsimp only [t129096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165563_ok]
  decide +kernel
def t129095 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t129095_ok : checkTreeNode 12 85 12 [1,7,11,5,9,3,10,0,0,2,4] [] [] t129095 = true := by
  decide +kernel
def t129094 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t129094_ok : checkTreeNode 12 85 12 [1,7,0,5,9,3,10,0,0,2,4] [11] [] t129094 = true := by
  decide +kernel
def t91663 : CertTree := (.advance 5 7 t129154)
theorem t91663_ok : checkTreeNode 12 85 11 [1,9,0,5,0,3,8,7,0,2,4] [] [] t91663 = true := by
  dsimp only [t91663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129154_ok]
  decide +kernel
def t91662 : CertTree := (.advance 4 6 t129153)
theorem t91662_ok : checkTreeNode 12 85 11 [1,9,0,5,8,3,0,7,0,2,4] [] [] t91662 = true := by
  dsimp only [t91662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129153_ok]
  decide +kernel
def t91661 : CertTree := (.conflictDup 6 8 8 11)
theorem t91661_ok : checkTreeNode 12 85 11 [1,0,8,5,0,3,9,7,10,2,4] [] [] t91661 = true := by
  decide +kernel
def t91660 : CertTree := (.conflictDup 2 4 4 6)
theorem t91660_ok : checkTreeNode 12 85 11 [1,0,8,5,10,3,9,7,0,2,4] [] [] t91660 = true := by
  decide +kernel
def t91659 : CertTree := (.conflictDup 0 3 5 8)
theorem t91659_ok : checkTreeNode 12 85 11 [1,10,8,5,0,3,9,7,0,2,4] [] [] t91659 = true := by
  decide +kernel
def t91658 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91658_ok : checkTreeNode 12 85 11 [1,0,8,5,0,3,9,7,0,2,4] [10] [] t91658 = true := by
  decide +kernel
def t91657 : CertTree := (.branch false t129149 [(4,t129150),(6,t129151),(8,t129152)])
theorem t91657_ok : checkTreeNode 12 85 11 [1,9,8,5,0,3,0,7,0,2,4] [] [] t91657 = true := by
  dsimp only [t91657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129149_ok,t129150_ok,t129151_ok,t129152_ok]
  decide +kernel
def t91656 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t91656_ok : checkTreeNode 12 85 11 [1,8,0,5,0,3,0,7,10,2,4] [] [] t91656 = true := by
  decide +kernel
def t91655 : CertTree := (.branch false t129145 [(2,t129146),(4,t129147),(8,t129148)])
theorem t91655_ok : checkTreeNode 12 85 11 [1,8,0,5,0,3,10,7,0,2,4] [] [] t91655 = true := by
  dsimp only [t91655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129145_ok,t129146_ok,t129147_ok,t129148_ok]
  decide +kernel
def t91654 : CertTree := (.branch false t129141 [(2,t129142),(6,t129143),(8,t129144)])
theorem t91654_ok : checkTreeNode 12 85 11 [1,8,0,5,10,3,0,7,0,2,4] [] [] t91654 = true := by
  dsimp only [t91654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129141_ok,t129142_ok,t129143_ok,t129144_ok]
  decide +kernel
def t91653 : CertTree := (.branch false t129137 [(4,t129138),(6,t129139),(8,t129140)])
theorem t91653_ok : checkTreeNode 12 85 11 [1,8,10,5,0,3,0,7,0,2,4] [] [] t91653 = true := by
  dsimp only [t91653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129137_ok,t129138_ok,t129139_ok,t129140_ok]
  decide +kernel
def t91652 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91652_ok : checkTreeNode 12 85 11 [1,8,0,5,0,3,0,7,0,2,4] [10] [] t91652 = true := by
  decide +kernel
def t91651 : CertTree := (.branch false t129132 [(2,t129133),(4,t129134),(7,t129135),(8,t129136)])
theorem t91651_ok : checkTreeNode 12 85 11 [1,8,0,5,0,3,7,0,0,2,4] [] [] t91651 = true := by
  dsimp only [t91651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129132_ok,t129133_ok,t129134_ok,t129135_ok,t129136_ok]
  decide +kernel
def t91650 : CertTree := (.conflictDup 2 4 8 10)
theorem t91650_ok : checkTreeNode 12 85 11 [1,0,7,5,0,3,8,9,10,2,4] [] [] t91650 = true := by
  decide +kernel
def t91649 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t91649_ok : checkTreeNode 12 85 11 [1,0,7,5,10,3,8,9,0,2,4] [] [] t91649 = true := by
  decide +kernel
def t91648 : CertTree := (.conflictDup 1 3 6 8)
theorem t91648_ok : checkTreeNode 12 85 11 [1,10,7,5,0,3,8,9,0,2,4] [] [] t91648 = true := by
  decide +kernel
def t91647 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t91647_ok : checkTreeNode 12 85 11 [1,0,7,5,0,3,8,9,0,2,4] [10] [] t91647 = true := by
  decide +kernel
def t91646 : CertTree := (.advance 8 10 t129131)
theorem t91646_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,0,10,9,2,4] [] [] t91646 = true := by
  dsimp only [t91646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129131_ok]
  decide +kernel
def t91645 : CertTree := (.advance 8 10 t129130)
theorem t91645_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,10,0,9,2,4] [] [] t91645 = true := by
  dsimp only [t91645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129130_ok]
  decide +kernel
def t91644 : CertTree := (.conflictDup 3 5 8 11)
theorem t91644_ok : checkTreeNode 12 85 11 [1,7,0,5,10,3,0,0,9,2,4] [] [] t91644 = true := by
  decide +kernel
def t91643 : CertTree := (.conflictDup 2 4 8 11)
theorem t91643_ok : checkTreeNode 12 85 11 [1,7,10,5,0,3,0,0,9,2,4] [] [] t91643 = true := by
  decide +kernel
def t91642 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t91642_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,0,0,9,2,4] [10] [] t91642 = true := by
  decide +kernel
def t91641 : CertTree := (.branch false t129126 [(2,t129127),(4,t129128),(6,t129129)])
theorem t91641_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,0,9,10,2,4] [] [] t91641 = true := by
  dsimp only [t91641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129126_ok,t129127_ok,t129128_ok,t129129_ok]
  decide +kernel
def t91640 : CertTree := (.branch false t129122 [(2,t129123),(4,t129124),(8,t129125)])
theorem t91640_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,10,9,0,2,4] [] [] t91640 = true := by
  dsimp only [t91640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129122_ok,t129123_ok,t129124_ok,t129125_ok]
  decide +kernel
def t91639 : CertTree := (.branch false t129118 [(2,t129119),(6,t129120),(8,t129121)])
theorem t91639_ok : checkTreeNode 12 85 11 [1,7,0,5,10,3,0,9,0,2,4] [] [] t91639 = true := by
  dsimp only [t91639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129118_ok,t129119_ok,t129120_ok,t129121_ok]
  decide +kernel
def t91638 : CertTree := (.branch false t129114 [(4,t129115),(6,t129116),(8,t129117)])
theorem t91638_ok : checkTreeNode 12 85 11 [1,7,10,5,0,3,0,9,0,2,4] [] [] t91638 = true := by
  dsimp only [t91638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129114_ok,t129115_ok,t129116_ok,t129117_ok]
  decide +kernel
def t91637 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t91637_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,0,9,0,2,4] [10] [] t91637 = true := by
  decide +kernel
def t91636 : CertTree := (.conflictDup 5 7 8 10)
theorem t91636_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,9,0,10,2,4] [] [] t91636 = true := by
  decide +kernel
def t91635 : CertTree := (.branch false t129110 [(2,t129111),(4,t129112),(8,t129113)])
theorem t91635_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,9,10,0,2,4] [] [] t91635 = true := by
  dsimp only [t91635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129110_ok,t129111_ok,t129112_ok,t129113_ok]
  decide +kernel
def t91634 : CertTree := (.branch false t129106 [(2,t129107),(7,t129108),(8,t129109)])
theorem t91634_ok : checkTreeNode 12 85 11 [1,7,0,5,10,3,9,0,0,2,4] [] [] t91634 = true := by
  dsimp only [t91634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129106_ok,t129107_ok,t129108_ok,t129109_ok]
  decide +kernel
def t91633 : CertTree := (.branch false t129102 [(4,t129103),(7,t129104),(8,t129105)])
theorem t91633_ok : checkTreeNode 12 85 11 [1,7,10,5,0,3,9,0,0,2,4] [] [] t91633 = true := by
  dsimp only [t91633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129102_ok,t129103_ok,t129104_ok,t129105_ok]
  decide +kernel
def t91632 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t91632_ok : checkTreeNode 12 85 11 [1,7,0,5,0,3,9,0,0,2,4] [10] [] t91632 = true := by
  decide +kernel
def t91631 : CertTree := (.conflictDup 4 6 8 10)
theorem t91631_ok : checkTreeNode 12 85 11 [1,7,0,5,9,3,0,0,10,2,4] [] [] t91631 = true := by
  decide +kernel
def t91630 : CertTree := (.branch false t129098 [(2,t129099),(6,t129100),(8,t129101)])
theorem t91630_ok : checkTreeNode 12 85 11 [1,7,0,5,9,3,0,10,0,2,4] [] [] t91630 = true := by
  dsimp only [t91630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129098_ok,t129099_ok,t129100_ok,t129101_ok]
  decide +kernel
def t91629 : CertTree := (.branch false t129094 [(2,t129095),(7,t129096),(8,t129097)])
theorem t91629_ok : checkTreeNode 12 85 11 [1,7,0,5,9,3,10,0,0,2,4] [] [] t91629 = true := by
  dsimp only [t91629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129094_ok,t129095_ok,t129096_ok,t129097_ok]
  decide +kernel
def t91628 : CertTree := (.conflictDup 1 3 3 6)
theorem t91628_ok : checkTreeNode 12 85 11 [1,7,10,5,9,3,0,0,0,2,4] [] [] t91628 = true := by
  decide +kernel
def t91627 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t91627_ok : checkTreeNode 12 85 11 [1,7,0,5,9,3,0,0,0,2,4] [10] [] t91627 = true := by
  decide +kernel
def t55250 : CertTree := (.conflictDup 6 8 8 11)
theorem t55250_ok : checkTreeNode 12 85 10 [1,0,0,5,0,3,8,7,9,2,4] [] [] t55250 = true := by
  decide +kernel
def t55249 : CertTree := (.dual 48 [(2,p 0x172d281693894986962882),(1,p 0xb96940949c5922082),(2,p 0x5cb4a04922082),(3,p 0xb4a438e1882),(1,p 0xa1082)] [])
theorem t55249_ok : checkTreeNode 12 85 10 [1,0,0,5,9,3,8,7,0,2,4] [] [] t55249 = true := by
  decide +kernel
def t55248 : CertTree := (.dual 9998 [(571,p 0x5cb4a05a4e2d262241481ca3162882),(286,p 0x5cb4a05a4e292622394818a3122082),(1857,p 0xa1082)] [])
theorem t55248_ok : checkTreeNode 12 85 10 [1,0,9,5,0,3,8,7,0,2,4] [] [] t55248 = true := by
  decide +kernel
def t55247 : CertTree := (.advance 0 2 t91663)
theorem t55247_ok : checkTreeNode 12 85 10 [1,9,0,5,0,3,8,7,0,2,4] [] [] t55247 = true := by
  dsimp only [t55247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91663_ok]
  decide +kernel
def t55246 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t55246_ok : checkTreeNode 12 85 10 [1,0,0,5,0,3,8,7,0,2,4] [9] [] t55246 = true := by
  decide +kernel
def t55245 : CertTree := (.conflictDup 4 6 8 10)
theorem t55245_ok : checkTreeNode 12 85 10 [1,0,0,5,8,3,0,7,9,2,4] [] [] t55245 = true := by
  decide +kernel
def t55244 : CertTree := (.conflictDup 3 6 6 8)
theorem t55244_ok : checkTreeNode 12 85 10 [1,0,0,5,8,3,9,7,0,2,4] [] [] t55244 = true := by
  decide +kernel
def t55243 : CertTree := (.dual 80 [(1,p 0x5cb4a0b96730a39441c81ce31a3082),(4,p 0x2e5a5044839841ca1ce4122082),(7,p 0x172d282241cc1ce50e1882)] [])
theorem t55243_ok : checkTreeNode 12 85 10 [1,0,9,5,8,3,0,7,0,2,4] [] [] t55243 = true := by
  decide +kernel
def t55242 : CertTree := (.advance 0 2 t91662)
theorem t55242_ok : checkTreeNode 12 85 10 [1,9,0,5,8,3,0,7,0,2,4] [] [] t55242 = true := by
  dsimp only [t55242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91662_ok]
  decide +kernel
def t55241 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t55241_ok : checkTreeNode 12 85 10 [1,0,0,5,8,3,0,7,0,2,4] [9] [] t55241 = true := by
  decide +kernel
def t55240 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t55240_ok : checkTreeNode 12 85 10 [1,0,8,5,0,3,0,7,9,2,4] [] [] t55240 = true := by
  decide +kernel
def t55239 : CertTree := (.branch false t91658 [(1,t91659),(4,t91660),(8,t91661)])
theorem t55239_ok : checkTreeNode 12 85 10 [1,0,8,5,0,3,9,7,0,2,4] [] [] t55239 = true := by
  dsimp only [t55239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91658_ok,t91659_ok,t91660_ok,t91661_ok]
  decide +kernel
def t55238 : CertTree := (.dual 80 [(1,p 0x5cb4a0b96730a39441c81ce31a3082),(4,p 0x2e5a5044839841ca1ce4122082),(7,p 0x172d282241cc1ce50e1882)] [])
theorem t55238_ok : checkTreeNode 12 85 10 [1,0,8,5,9,3,0,7,0,2,4] [] [] t55238 = true := by
  decide +kernel
def t55237 : CertTree := (.advance 0 2 t91657)
theorem t55237_ok : checkTreeNode 12 85 10 [1,9,8,5,0,3,0,7,0,2,4] [] [] t55237 = true := by
  dsimp only [t55237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91657_ok]
  decide +kernel
def t55236 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55236_ok : checkTreeNode 12 85 10 [1,0,8,5,0,3,0,7,0,2,4] [9] [] t55236 = true := by
  decide +kernel
def t55235 : CertTree := (.branch false t91652 [(2,t91653),(4,t91654),(6,t91655),(8,t91656)])
theorem t55235_ok : checkTreeNode 12 85 10 [1,8,0,5,0,3,0,7,0,2,4] [] [] t55235 = true := by
  dsimp only [t55235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91652_ok,t91653_ok,t91654_ok,t91655_ok,t91656_ok]
  decide +kernel
def t55234 : CertTree := (.dual 10 [(1,p 0x2e520e21061e394818a3122082),(2,p 0x421014a50a1082)] [])
theorem t55234_ok : checkTreeNode 12 85 10 [1,0,8,5,0,3,7,0,9,2,4] [] [] t55234 = true := by
  decide +kernel
def t55233 : CertTree := (.dual 9998 [(571,p 0x5cb4a05a4e2d262241481ca3162882),(286,p 0x5cb4a05a4e292622394818a3122082),(1857,p 0xa1082)] [])
theorem t55233_ok : checkTreeNode 12 85 10 [1,0,8,5,0,3,7,9,0,2,4] [] [] t55233 = true := by
  decide +kernel
def t55232 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t55232_ok : checkTreeNode 12 85 10 [1,0,8,5,9,3,7,0,0,2,4] [] [] t55232 = true := by
  decide +kernel
def t55231 : CertTree := (.conflictDup 0 2 5 7)
theorem t55231_ok : checkTreeNode 12 85 10 [1,9,8,5,0,3,7,0,0,2,4] [] [] t55231 = true := by
  decide +kernel
def t55230 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t55230_ok : checkTreeNode 12 85 10 [1,0,8,5,0,3,7,0,0,2,4] [9] [] t55230 = true := by
  decide +kernel
def t55229 : CertTree := (.advance 5 7 t91651)
theorem t55229_ok : checkTreeNode 12 85 10 [1,8,0,5,0,3,7,0,0,2,4] [] [] t55229 = true := by
  dsimp only [t55229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91651_ok]
  decide +kernel
def t55228 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t55228_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,0,8,9,2,4] [] [] t55228 = true := by
  decide +kernel
def t55227 : CertTree := (.conflictDup 2 4 5 7)
theorem t55227_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,9,8,0,2,4] [] [] t55227 = true := by
  decide +kernel
def t55226 : CertTree := (.conflictDup 2 4 4 6)
theorem t55226_ok : checkTreeNode 12 85 10 [1,0,7,5,9,3,0,8,0,2,4] [] [] t55226 = true := by
  decide +kernel
def t55225 : CertTree := (.dual 10001 [(667,p 0x1729282241cc3c62903146),(1333,p 0xb94941120e61a3148),(1333,p 0x39ce)] [])
theorem t55225_ok : checkTreeNode 12 85 10 [1,9,7,5,0,3,0,8,0,2,4] [] [] t55225 = true := by
  decide +kernel
def t55224 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t55224_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,0,8,0,2,4] [9] [] t55224 = true := by
  decide +kernel
def t55223 : CertTree := (.conflictDup 5 7 8 10)
theorem t55223_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,8,0,9,2,4] [] [] t55223 = true := by
  decide +kernel
def t55222 : CertTree := (.branch false t91647 [(1,t91648),(4,t91649),(8,t91650)])
theorem t55222_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,8,9,0,2,4] [] [] t55222 = true := by
  dsimp only [t55222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91647_ok,t91648_ok,t91649_ok,t91650_ok]
  decide +kernel
def t55221 : CertTree := (.conflictDup 2 4 4 6)
theorem t55221_ok : checkTreeNode 12 85 10 [1,0,7,5,9,3,8,0,0,2,4] [] [] t55221 = true := by
  decide +kernel
def t55220 : CertTree := (.dual 3 [(1,p 0xba2420e21061a2948)] [])
theorem t55220_ok : checkTreeNode 12 85 10 [1,9,7,5,0,3,8,0,0,2,4] [] [] t55220 = true := by
  decide +kernel
def t55219 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t55219_ok : checkTreeNode 12 85 10 [1,0,7,5,0,3,8,0,0,2,4] [9] [] t55219 = true := by
  decide +kernel
def t55218 : CertTree := (.branch false t91642 [(2,t91643),(4,t91644),(6,t91645),(7,t91646)])
theorem t55218_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,0,0,9,2,4] [] [] t55218 = true := by
  dsimp only [t55218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91642_ok,t91643_ok,t91644_ok,t91645_ok,t91646_ok]
  decide +kernel
def t55217 : CertTree := (.branch false t91637 [(2,t91638),(4,t91639),(6,t91640),(8,t91641)])
theorem t55217_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,0,9,0,2,4] [] [] t55217 = true := by
  dsimp only [t55217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91637_ok,t91638_ok,t91639_ok,t91640_ok,t91641_ok]
  decide +kernel
def t55216 : CertTree := (.branch false t91632 [(2,t91633),(4,t91634),(7,t91635),(8,t91636)])
theorem t55216_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,9,0,0,2,4] [] [] t55216 = true := by
  dsimp only [t55216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91632_ok,t91633_ok,t91634_ok,t91635_ok,t91636_ok]
  decide +kernel
def t55215 : CertTree := (.branch false t91627 [(2,t91628),(6,t91629),(7,t91630),(8,t91631)])
theorem t55215_ok : checkTreeNode 12 85 10 [1,7,0,5,9,3,0,0,0,2,4] [] [] t55215 = true := by
  dsimp only [t55215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91627_ok,t91628_ok,t91629_ok,t91630_ok,t91631_ok]
  decide +kernel
def t55214 : CertTree := (.dual 4 [(1,p 0x174d120e61a3148)] [])
theorem t55214_ok : checkTreeNode 12 85 10 [1,7,9,5,0,3,0,0,0,2,4] [] [] t55214 = true := by
  decide +kernel
def t55213 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t55213_ok : checkTreeNode 12 85 10 [1,7,0,5,0,3,0,0,0,2,4] [9] [] t55213 = true := by
  decide +kernel
def t29547 : CertTree := (.dual 10000 [(161,p 0x2e51cc4482906922082),(1291,p 0x2241cc3c62904922082),(483,p 0x2239cc34629048a1082)] [])
theorem t29547_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,0,8,7,2,4] [] [] t29547 = true := by
  decide +kernel
def t29546 : CertTree := (.dual 9998 [(882,p 0x5cb41c520c3c72906922082),(294,p 0x421034529048a1082),(2059,p 0x529438a1082)] [])
theorem t29546_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,8,0,7,2,4] [] [] t29546 = true := by
  decide +kernel
def t29545 : CertTree := (.conflictDup 3 5 8 11)
theorem t29545_ok : checkTreeNode 12 85 9 [1,0,0,5,8,3,0,0,7,2,4] [] [] t29545 = true := by
  decide +kernel
def t29544 : CertTree := (.conflictDup 2 4 8 11)
theorem t29544_ok : checkTreeNode 12 85 9 [1,0,8,5,0,3,0,0,7,2,4] [] [] t29544 = true := by
  decide +kernel
def t29543 : CertTree := (.conflictDup 0 2 8 10)
theorem t29543_ok : checkTreeNode 12 85 9 [1,8,0,5,0,3,0,0,7,2,4] [] [] t29543 = true := by
  decide +kernel
def t29542 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t29542_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,0,0,7,2,4] [8] [] t29542 = true := by
  decide +kernel
def t29541 : CertTree := (.dual 10000 [(161,p 0x2e51cc4482906922082),(1291,p 0x2241cc3c62904922082),(483,p 0x2239cc34629048a1082)] [])
theorem t29541_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,0,7,8,2,4] [] [] t29541 = true := by
  decide +kernel
def t29540 : CertTree := (.branch false t55246 [(1,t55247),(2,t55248),(4,t55249),(8,t55250)])
theorem t29540_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,8,7,0,2,4] [] [] t29540 = true := by
  dsimp only [t29540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55246_ok,t55247_ok,t55248_ok,t55249_ok,t55250_ok]
  decide +kernel
def t29539 : CertTree := (.branch false t55241 [(1,t55242),(2,t55243),(6,t55244),(8,t55245)])
theorem t29539_ok : checkTreeNode 12 85 9 [1,0,0,5,8,3,0,7,0,2,4] [] [] t29539 = true := by
  dsimp only [t29539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55241_ok,t55242_ok,t55243_ok,t55244_ok,t55245_ok]
  decide +kernel
def t29538 : CertTree := (.branch false t55236 [(1,t55237),(4,t55238),(6,t55239),(8,t55240)])
theorem t29538_ok : checkTreeNode 12 85 9 [1,0,8,5,0,3,0,7,0,2,4] [] [] t29538 = true := by
  dsimp only [t29538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55236_ok,t55237_ok,t55238_ok,t55239_ok,t55240_ok]
  decide +kernel
def t29537 : CertTree := (.advance 0 2 t55235)
theorem t29537_ok : checkTreeNode 12 85 9 [1,8,0,5,0,3,0,7,0,2,4] [] [] t29537 = true := by
  dsimp only [t29537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55235_ok]
  decide +kernel
def t29536 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t29536_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,0,7,0,2,4] [8] [] t29536 = true := by
  decide +kernel
def t29535 : CertTree := (.conflictDup 5 7 8 10)
theorem t29535_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,7,0,8,2,4] [] [] t29535 = true := by
  decide +kernel
def t29534 : CertTree := (.dual 9999 [(556,p 0xb96940b49c5a4c4482907962882),(277,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t29534_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,7,8,0,2,4] [] [] t29534 = true := by
  decide +kernel
def t29533 : CertTree := (.dual 10003 [(244,p 0xbae5a0e290610828841079a3082),(244,p 0xbae5a0e29061082884107962882),(244,p 0xbae5a0e25061082884107962882),(731,p 0x5c842048a1082),(1098,p 0xa1082)] [])
theorem t29533_ok : checkTreeNode 12 85 9 [1,0,0,5,8,3,7,0,0,2,4] [] [] t29533 = true := by
  decide +kernel
def t29532 : CertTree := (.branch false t55230 [(1,t55231),(4,t55232),(7,t55233),(8,t55234)])
theorem t29532_ok : checkTreeNode 12 85 9 [1,0,8,5,0,3,7,0,0,2,4] [] [] t29532 = true := by
  dsimp only [t29532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55230_ok,t55231_ok,t55232_ok,t55233_ok,t55234_ok]
  decide +kernel
def t29531 : CertTree := (.advance 0 2 t55229)
theorem t29531_ok : checkTreeNode 12 85 9 [1,8,0,5,0,3,7,0,0,2,4] [] [] t29531 = true := by
  dsimp only [t29531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55229_ok]
  decide +kernel
def t29530 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t29530_ok : checkTreeNode 12 85 9 [1,0,0,5,0,3,7,0,0,2,4] [8] [] t29530 = true := by
  decide +kernel
def t29529 : CertTree := (.dual 8 [(1,p 0x5d320e61e314818a3122082),(1,p 0x89e39cc14a50a1082)] [])
theorem t29529_ok : checkTreeNode 12 85 9 [1,0,7,5,0,3,0,0,8,2,4] [] [] t29529 = true := by
  decide +kernel
def t29528 : CertTree := (.branch false t55224 [(1,t55225),(4,t55226),(6,t55227),(8,t55228)])
theorem t29528_ok : checkTreeNode 12 85 9 [1,0,7,5,0,3,0,8,0,2,4] [] [] t29528 = true := by
  dsimp only [t29528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55224_ok,t55225_ok,t55226_ok,t55227_ok,t55228_ok]
  decide +kernel
def t29527 : CertTree := (.branch false t55219 [(1,t55220),(4,t55221),(7,t55222),(8,t55223)])
theorem t29527_ok : checkTreeNode 12 85 9 [1,0,7,5,0,3,8,0,0,2,4] [] [] t29527 = true := by
  dsimp only [t29527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55219_ok,t55220_ok,t55221_ok,t55222_ok,t55223_ok]
  decide +kernel
def t29526 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t29526_ok : checkTreeNode 12 85 9 [1,0,7,5,8,3,0,0,0,2,4] [] [] t29526 = true := by
  decide +kernel
def t29525 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t29525_ok : checkTreeNode 12 85 9 [1,8,7,5,0,3,0,0,0,2,4] [] [] t29525 = true := by
  decide +kernel
def t29524 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t29524_ok : checkTreeNode 12 85 9 [1,0,7,5,0,3,0,0,0,2,4] [8] [] t29524 = true := by
  decide +kernel
def t29523 : CertTree := (.branch false t55213 [(2,t55214),(4,t55215),(6,t55216),(7,t55217),(8,t55218)])
theorem t29523_ok : checkTreeNode 12 85 9 [1,7,0,5,0,3,0,0,0,2,4] [] [] t29523 = true := by
  dsimp only [t29523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55213_ok,t55214_ok,t55215_ok,t55216_ok,t55217_ok,t55218_ok]
  decide +kernel
def t15028 : CertTree := (.branch false t29542 [(1,t29543),(2,t29544),(4,t29545),(6,t29546),(7,t29547)])
theorem t15028_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,0,7,2,4] [] [] t15028 = true := by
  dsimp only [t15028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29542_ok,t29543_ok,t29544_ok,t29545_ok,t29546_ok,t29547_ok]
  decide +kernel
def t15027 : CertTree := (.branch false t29536 [(1,t29537),(2,t29538),(4,t29539),(6,t29540),(8,t29541)])
theorem t15027_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,7,0,2,4] [] [] t15027 = true := by
  dsimp only [t15027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29536_ok,t29537_ok,t29538_ok,t29539_ok,t29540_ok,t29541_ok]
  decide +kernel
def t15026 : CertTree := (.branch false t29530 [(1,t29531),(2,t29532),(4,t29533),(7,t29534),(8,t29535)])
theorem t15026_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,7,0,0,2,4] [] [] t15026 = true := by
  dsimp only [t15026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29530_ok,t29531_ok,t29532_ok,t29533_ok,t29534_ok,t29535_ok]
  decide +kernel
def t15025 : CertTree := (.dual 10003 [(488,p 0x175d728e610728839069a3082),(366,p 0x175d120e60e72873906922082),(1219,p 0x1544739c38a1082),(244,p 0x111ce70a1082)] [])
theorem t15025_ok : checkTreeNode 12 85 8 [1,0,0,5,7,3,0,0,0,2,4] [] [] t15025 = true := by
  decide +kernel
def t15024 : CertTree := (.branch false t29524 [(1,t29525),(4,t29526),(6,t29527),(7,t29528),(8,t29529)])
theorem t15024_ok : checkTreeNode 12 85 8 [1,0,7,5,0,3,0,0,0,2,4] [] [] t15024 = true := by
  dsimp only [t15024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29524_ok,t29525_ok,t29526_ok,t29527_ok,t29528_ok,t29529_ok]
  decide +kernel
def t15023 : CertTree := (.advance 0 2 t29523)
theorem t15023_ok : checkTreeNode 12 85 8 [1,7,0,5,0,3,0,0,0,2,4] [] [] t15023 = true := by
  dsimp only [t15023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29523_ok]
  decide +kernel
def t15022 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t15022_ok : checkTreeNode 12 85 8 [1,0,0,5,0,3,0,0,0,2,4] [7] [] t15022 = true := by
  decide +kernel
def t7054 : CertTree := (.branch false t15022 [(1,t15023),(2,t15024),(4,t15025),(6,t15026),(7,t15027),(8,t15028)])
theorem t7054_ok : checkTreeNode 12 85 7 [1,0,0,5,0,3,0,0,0,2,4] [] [] t7054 = true := by
  dsimp only [t7054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15022_ok,t15023_ok,t15024_ok,t15025_ok,t15026_ok,t15027_ok,t15028_ok]
  decide +kernel
def t2738 : CertTree := (.advance 9 11 t7054)
theorem t2738_ok : checkTreeNode 12 85 6 [1,0,0,5,0,3,0,0,0,2,4] [] [] t2738 = true := by
  dsimp only [t2738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7054_ok]
  decide +kernel
end Pure12L85
