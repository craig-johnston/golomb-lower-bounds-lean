import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207049 : CertTree := (.conflictDup 4 7 7 10)
theorem t207049_ok : checkTreeNode 12 85 15 [2,1,0,9,12,8,5,14,7,4,6] [] [] t207049 = true := by
  decide +kernel
def t207048 : CertTree := (.conflictDup 0 3 8 11)
theorem t207048_ok : checkTreeNode 12 85 15 [2,1,14,9,12,8,5,0,7,4,6] [] [] t207048 = true := by
  decide +kernel
def t207047 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207047_ok : checkTreeNode 12 85 15 [2,1,0,9,12,8,5,0,7,4,6] [14] [] t207047 = true := by
  decide +kernel
def t198656 : CertTree := (.branch false t207047 [(2,t207048),(7,t207049)])
theorem t198656_ok : checkTreeNode 12 85 14 [2,1,0,9,12,8,5,0,7,4,6] [] [] t198656 = true := by
  dsimp only [t198656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207047_ok,t207048_ok,t207049_ok]
  decide +kernel
def t198655 : CertTree := (.conflictDup 3 5 7 9)
theorem t198655_ok : checkTreeNode 12 85 14 [2,1,0,8,12,9,5,13,7,4,6] [] [] t198655 = true := by
  decide +kernel
def t198654 : CertTree := (.conflictDup 1 3 5 7)
theorem t198654_ok : checkTreeNode 12 85 14 [2,1,13,8,12,9,5,0,7,4,6] [] [] t198654 = true := by
  decide +kernel
def t198653 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198653_ok : checkTreeNode 12 85 14 [2,1,0,8,12,9,5,0,7,4,6] [13] [] t198653 = true := by
  decide +kernel
def t198652 : CertTree := (.conflictDup 4 7 8 11)
theorem t198652_ok : checkTreeNode 12 85 14 [2,1,0,8,11,7,5,9,13,4,6] [] [] t198652 = true := by
  decide +kernel
def t198651 : CertTree := (.conflictDup 1 3 6 8)
theorem t198651_ok : checkTreeNode 12 85 14 [2,1,13,8,11,7,5,9,0,4,6] [] [] t198651 = true := by
  decide +kernel
def t198650 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198650_ok : checkTreeNode 12 85 14 [2,1,0,8,11,7,5,9,0,4,6] [13] [] t198650 = true := by
  decide +kernel
def t179737 : CertTree := (.conflictDup 6 8 8 11)
theorem t179737_ok : checkTreeNode 12 85 13 [2,1,0,9,0,8,5,12,7,4,6] [] [] t179737 = true := by
  decide +kernel
def t179736 : CertTree := (.advance 5 7 t198656)
theorem t179736_ok : checkTreeNode 12 85 13 [2,1,0,9,12,8,5,0,7,4,6] [] [] t179736 = true := by
  dsimp only [t179736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198656_ok]
  decide +kernel
def t179735 : CertTree := (.conflictDup 1 3 5 7)
theorem t179735_ok : checkTreeNode 12 85 13 [2,1,12,9,0,8,5,0,7,4,6] [] [] t179735 = true := by
  decide +kernel
def t179734 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t179734_ok : checkTreeNode 12 85 13 [2,1,0,9,0,8,5,0,7,4,6] [12] [] t179734 = true := by
  decide +kernel
def t179733 : CertTree := (.conflictDup 6 8 8 11)
theorem t179733_ok : checkTreeNode 12 85 13 [2,1,0,8,0,9,5,12,7,4,6] [] [] t179733 = true := by
  decide +kernel
def t179732 : CertTree := (.branch false t198653 [(2,t198654),(7,t198655)])
theorem t179732_ok : checkTreeNode 12 85 13 [2,1,0,8,12,9,5,0,7,4,6] [] [] t179732 = true := by
  dsimp only [t179732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198653_ok,t198654_ok,t198655_ok]
  decide +kernel
def t179731 : CertTree := (.dual 10001 [(1429,p 0x1525071a3148),(1428,p 0x25081a2948)] [])
theorem t179731_ok : checkTreeNode 12 85 13 [2,1,12,8,0,9,5,0,7,4,6] [] [] t179731 = true := by
  decide +kernel
def t179730 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t179730_ok : checkTreeNode 12 85 13 [2,1,0,8,0,9,5,0,7,4,6] [12] [] t179730 = true := by
  decide +kernel
def t179729 : CertTree := (.branch false t198650 [(2,t198651),(8,t198652)])
theorem t179729_ok : checkTreeNode 12 85 13 [2,1,0,8,11,7,5,9,0,4,6] [] [] t179729 = true := by
  dsimp only [t179729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198650_ok,t198651_ok,t198652_ok]
  decide +kernel
def t179728 : CertTree := (.conflictDup 5 8 8 11)
theorem t179728_ok : checkTreeNode 12 85 13 [2,1,0,11,7,8,5,9,12,4,6] [] [] t179728 = true := by
  decide +kernel
def t179727 : CertTree := (.conflictDup 1 3 5 7)
theorem t179727_ok : checkTreeNode 12 85 13 [2,1,12,11,7,8,5,9,0,4,6] [] [] t179727 = true := by
  decide +kernel
def t179726 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179726_ok : checkTreeNode 12 85 13 [2,1,0,11,7,8,5,9,0,4,6] [12] [] t179726 = true := by
  decide +kernel
def t179725 : CertTree := (.conflictDup 3 7 7 11)
theorem t179725_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,5,12,9,4,6] [] [] t179725 = true := by
  decide +kernel
def t179724 : CertTree := (.conflictDup 1 3 8 10)
theorem t179724_ok : checkTreeNode 12 85 13 [2,1,12,8,7,11,5,0,9,4,6] [] [] t179724 = true := by
  decide +kernel
def t179723 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179723_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,5,0,9,4,6] [12] [] t179723 = true := by
  decide +kernel
def t179722 : CertTree := (.conflictDup 5 8 8 11)
theorem t179722_ok : checkTreeNode 12 85 13 [2,1,0,7,11,8,5,9,12,4,6] [] [] t179722 = true := by
  decide +kernel
def t179721 : CertTree := (.conflictDup 0 4 5 8)
theorem t179721_ok : checkTreeNode 12 85 13 [2,1,12,7,11,8,5,9,0,4,6] [] [] t179721 = true := by
  decide +kernel
def t179720 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179720_ok : checkTreeNode 12 85 13 [2,1,0,7,11,8,5,9,0,4,6] [12] [] t179720 = true := by
  decide +kernel
def t179719 : CertTree := (.conflictDup 4 6 6 8)
theorem t179719_ok : checkTreeNode 12 85 13 [2,1,0,7,9,8,5,12,11,4,6] [] [] t179719 = true := by
  decide +kernel
def t179718 : CertTree := (.conflictDup 0 3 8 10)
theorem t179718_ok : checkTreeNode 12 85 13 [2,1,12,7,9,8,5,0,11,4,6] [] [] t179718 = true := by
  decide +kernel
def t179717 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179717_ok : checkTreeNode 12 85 13 [2,1,0,7,9,8,5,0,11,4,6] [12] [] t179717 = true := by
  decide +kernel
def t147612 : CertTree := (.branch false t179734 [(2,t179735),(4,t179736),(7,t179737)])
theorem t147612_ok : checkTreeNode 12 85 12 [2,1,0,9,0,8,5,0,7,4,6] [] [] t147612 = true := by
  dsimp only [t147612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179734_ok,t179735_ok,t179736_ok,t179737_ok]
  decide +kernel
def t147611 : CertTree := (.branch false t179730 [(2,t179731),(4,t179732),(7,t179733)])
theorem t147611_ok : checkTreeNode 12 85 12 [2,1,0,8,0,9,5,0,7,4,6] [] [] t147611 = true := by
  dsimp only [t147611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179730_ok,t179731_ok,t179732_ok,t179733_ok]
  decide +kernel
def t147610 : CertTree := (.conflictDup 4 7 7 10)
theorem t147610_ok : checkTreeNode 12 85 12 [2,1,0,0,9,8,5,7,11,4,6] [] [] t147610 = true := by
  decide +kernel
def t147609 : CertTree := (.conflictDup 3 5 5 8)
theorem t147609_ok : checkTreeNode 12 85 12 [2,1,0,11,9,8,5,7,0,4,6] [] [] t147609 = true := by
  decide +kernel
def t147608 : CertTree := (.conflictDup 1 3 6 8)
theorem t147608_ok : checkTreeNode 12 85 12 [2,1,11,0,9,8,5,7,0,4,6] [] [] t147608 = true := by
  decide +kernel
def t147607 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147607_ok : checkTreeNode 12 85 12 [2,1,0,0,9,8,5,7,0,4,6] [11] [] t147607 = true := by
  decide +kernel
def t147606 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t147606_ok : checkTreeNode 12 85 12 [2,1,0,9,0,8,5,7,11,4,6] [] [] t147606 = true := by
  decide +kernel
def t147605 : CertTree := (.conflictDup 3 5 5 8)
theorem t147605_ok : checkTreeNode 12 85 12 [2,1,0,9,11,8,5,7,0,4,6] [] [] t147605 = true := by
  decide +kernel
def t147604 : CertTree := (.conflictDup 1 3 6 8)
theorem t147604_ok : checkTreeNode 12 85 12 [2,1,11,9,0,8,5,7,0,4,6] [] [] t147604 = true := by
  decide +kernel
def t147603 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147603_ok : checkTreeNode 12 85 12 [2,1,0,9,0,8,5,7,0,4,6] [11] [] t147603 = true := by
  decide +kernel
def t147602 : CertTree := (.conflictDup 5 8 8 11)
theorem t147602_ok : checkTreeNode 12 85 12 [2,1,0,8,0,9,5,7,11,4,6] [] [] t147602 = true := by
  decide +kernel
def t147601 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t147601_ok : checkTreeNode 12 85 12 [2,1,0,8,11,9,5,7,0,4,6] [] [] t147601 = true := by
  decide +kernel
def t147600 : CertTree := (.conflictDup 1 3 6 8)
theorem t147600_ok : checkTreeNode 12 85 12 [2,1,11,8,0,9,5,7,0,4,6] [] [] t147600 = true := by
  decide +kernel
def t147599 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147599_ok : checkTreeNode 12 85 12 [2,1,0,8,0,9,5,7,0,4,6] [11] [] t147599 = true := by
  decide +kernel
def t147598 : CertTree := (.conflictDup 4 7 8 11)
theorem t147598_ok : checkTreeNode 12 85 12 [2,1,0,0,9,7,5,8,11,4,6] [] [] t147598 = true := by
  decide +kernel
def t147597 : CertTree := (.conflictDup 3 5 5 8)
theorem t147597_ok : checkTreeNode 12 85 12 [2,1,0,11,9,7,5,8,0,4,6] [] [] t147597 = true := by
  decide +kernel
def t147596 : CertTree := (.conflictDup 1 3 5 7)
theorem t147596_ok : checkTreeNode 12 85 12 [2,1,11,0,9,7,5,8,0,4,6] [] [] t147596 = true := by
  decide +kernel
def t147595 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147595_ok : checkTreeNode 12 85 12 [2,1,0,0,9,7,5,8,0,4,6] [11] [] t147595 = true := by
  decide +kernel
def t147594 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t147594_ok : checkTreeNode 12 85 12 [2,1,0,9,0,7,5,8,11,4,6] [] [] t147594 = true := by
  decide +kernel
def t147593 : CertTree := (.conflictDup 3 5 5 8)
theorem t147593_ok : checkTreeNode 12 85 12 [2,1,0,9,11,7,5,8,0,4,6] [] [] t147593 = true := by
  decide +kernel
def t147592 : CertTree := (.conflictDup 2 4 5 8)
theorem t147592_ok : checkTreeNode 12 85 12 [2,1,11,9,0,7,5,8,0,4,6] [] [] t147592 = true := by
  decide +kernel
def t147591 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147591_ok : checkTreeNode 12 85 12 [2,1,0,9,0,7,5,8,0,4,6] [11] [] t147591 = true := by
  decide +kernel
def t147590 : CertTree := (.conflictDup 5 8 8 11)
theorem t147590_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,5,9,11,4,6] [] [] t147590 = true := by
  decide +kernel
def t147589 : CertTree := (.dual 10006 [(303,p 0x172d2816938b498524a3c718838c2),(152,p 0x172d2816938b498524a34618830c2),(303,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t147589_ok : checkTreeNode 12 85 12 [2,1,0,11,8,7,5,9,0,4,6] [] [] t147589 = true := by
  decide +kernel
def t147588 : CertTree := (.conflictDup 0 3 6 8)
theorem t147588_ok : checkTreeNode 12 85 12 [2,1,11,0,8,7,5,9,0,4,6] [] [] t147588 = true := by
  decide +kernel
def t147587 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147587_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,5,9,0,4,6] [11] [] t147587 = true := by
  decide +kernel
def t147586 : CertTree := (.conflictDup 4 6 8 10)
theorem t147586_ok : checkTreeNode 12 85 12 [2,1,0,9,8,7,5,0,11,4,6] [] [] t147586 = true := by
  decide +kernel
def t147585 : CertTree := (.dual 10006 [(303,p 0x172d2816938b498524a3c718838c2),(152,p 0x172d2816938b498524a34618830c2),(303,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t147585_ok : checkTreeNode 12 85 12 [2,1,0,9,8,7,5,11,0,4,6] [] [] t147585 = true := by
  decide +kernel
def t147584 : CertTree := (.conflictDup 1 3 5 7)
theorem t147584_ok : checkTreeNode 12 85 12 [2,1,11,9,8,7,5,0,0,4,6] [] [] t147584 = true := by
  decide +kernel
def t147583 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147583_ok : checkTreeNode 12 85 12 [2,1,0,9,8,7,5,0,0,4,6] [11] [] t147583 = true := by
  decide +kernel
def t147582 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t147582_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,5,11,9,4,6] [] [] t147582 = true := by
  decide +kernel
def t147581 : CertTree := (.conflictDup 3 5 8 11)
theorem t147581_ok : checkTreeNode 12 85 12 [2,1,0,8,11,7,5,0,9,4,6] [] [] t147581 = true := by
  decide +kernel
def t147580 : CertTree := (.conflictDup 2 4 8 11)
theorem t147580_ok : checkTreeNode 12 85 12 [2,1,11,8,0,7,5,0,9,4,6] [] [] t147580 = true := by
  decide +kernel
def t147579 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147579_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,5,0,9,4,6] [11] [] t147579 = true := by
  decide +kernel
def t147578 : CertTree := (.conflictDup 5 8 8 11)
theorem t147578_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,5,9,11,4,6] [] [] t147578 = true := by
  decide +kernel
def t147577 : CertTree := (.advance 5 7 t179729)
theorem t147577_ok : checkTreeNode 12 85 12 [2,1,0,8,11,7,5,9,0,4,6] [] [] t147577 = true := by
  dsimp only [t147577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179729_ok]
  decide +kernel
def t147576 : CertTree := (.conflictDup 0 3 6 8)
theorem t147576_ok : checkTreeNode 12 85 12 [2,1,11,8,0,7,5,9,0,4,6] [] [] t147576 = true := by
  decide +kernel
def t147575 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147575_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,5,9,0,4,6] [11] [] t147575 = true := by
  decide +kernel
def t147574 : CertTree := (.conflictDup 4 7 8 11)
theorem t147574_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,5,0,11,4,6] [] [] t147574 = true := by
  decide +kernel
def t147573 : CertTree := (.conflictDup 4 6 6 8)
theorem t147573_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,5,11,0,4,6] [] [] t147573 = true := by
  decide +kernel
def t147572 : CertTree := (.conflictDup 1 3 5 7)
theorem t147572_ok : checkTreeNode 12 85 12 [2,1,11,8,9,7,5,0,0,4,6] [] [] t147572 = true := by
  decide +kernel
def t147571 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147571_ok : checkTreeNode 12 85 12 [2,1,0,8,9,7,5,0,0,4,6] [11] [] t147571 = true := by
  decide +kernel
def t147570 : CertTree := (.conflictDup 3 5 6 8)
theorem t147570_ok : checkTreeNode 12 85 12 [2,1,0,9,7,0,5,11,8,4,6] [] [] t147570 = true := by
  decide +kernel
def t147569 : CertTree := (.conflictDup 4 6 8 11)
theorem t147569_ok : checkTreeNode 12 85 12 [2,1,0,9,7,11,5,0,8,4,6] [] [] t147569 = true := by
  decide +kernel
def t147568 : CertTree := (.conflictDup 1 3 8 10)
theorem t147568_ok : checkTreeNode 12 85 12 [2,1,11,9,7,0,5,0,8,4,6] [] [] t147568 = true := by
  decide +kernel
def t147567 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t147567_ok : checkTreeNode 12 85 12 [2,1,0,9,7,0,5,0,8,4,6] [11] [] t147567 = true := by
  decide +kernel
def t147566 : CertTree := (.conflictDup 4 7 8 11)
theorem t147566_ok : checkTreeNode 12 85 12 [2,1,0,0,7,9,5,8,11,4,6] [] [] t147566 = true := by
  decide +kernel
def t147565 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t147565_ok : checkTreeNode 12 85 12 [2,1,0,11,7,9,5,8,0,4,6] [] [] t147565 = true := by
  decide +kernel
def t147564 : CertTree := (.conflictDup 0 3 5 7)
theorem t147564_ok : checkTreeNode 12 85 12 [2,1,11,0,7,9,5,8,0,4,6] [] [] t147564 = true := by
  decide +kernel
def t147563 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147563_ok : checkTreeNode 12 85 12 [2,1,0,0,7,9,5,8,0,4,6] [11] [] t147563 = true := by
  decide +kernel
def t147562 : CertTree := (.conflictDup 4 6 8 10)
theorem t147562_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,5,9,11,4,6] [] [] t147562 = true := by
  decide +kernel
def t147561 : CertTree := (.branch false t179726 [(2,t179727),(8,t179728)])
theorem t147561_ok : checkTreeNode 12 85 12 [2,1,0,11,7,8,5,9,0,4,6] [] [] t147561 = true := by
  dsimp only [t147561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179726_ok,t179727_ok,t179728_ok]
  decide +kernel
def t147560 : CertTree := (.conflictDup 0 3 6 8)
theorem t147560_ok : checkTreeNode 12 85 12 [2,1,11,0,7,8,5,9,0,4,6] [] [] t147560 = true := by
  decide +kernel
def t147559 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t147559_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,5,9,0,4,6] [11] [] t147559 = true := by
  decide +kernel
def t147558 : CertTree := (.conflictDup 4 6 8 10)
theorem t147558_ok : checkTreeNode 12 85 12 [2,1,0,9,7,8,5,0,11,4,6] [] [] t147558 = true := by
  decide +kernel
def t147557 : CertTree := (.conflictDup 3 5 6 8)
theorem t147557_ok : checkTreeNode 12 85 12 [2,1,0,9,7,8,5,11,0,4,6] [] [] t147557 = true := by
  decide +kernel
def t147556 : CertTree := (.conflictDup 2 4 4 7)
theorem t147556_ok : checkTreeNode 12 85 12 [2,1,11,9,7,8,5,0,0,4,6] [] [] t147556 = true := by
  decide +kernel
def t147555 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147555_ok : checkTreeNode 12 85 12 [2,1,0,9,7,8,5,0,0,4,6] [11] [] t147555 = true := by
  decide +kernel
def t147554 : CertTree := (.dual 16 [(1,p 0x44831439882c518828c2),(1,p 0x44831439882c418820c2)] [])
theorem t147554_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,5,11,9,4,6] [] [] t147554 = true := by
  decide +kernel
def t147553 : CertTree := (.branch false t179723 [(2,t179724),(7,t179725)])
theorem t147553_ok : checkTreeNode 12 85 12 [2,1,0,8,7,11,5,0,9,4,6] [] [] t147553 = true := by
  dsimp only [t147553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179723_ok,t179724_ok,t179725_ok]
  decide +kernel
def t147552 : CertTree := (.conflictDup 2 4 8 11)
theorem t147552_ok : checkTreeNode 12 85 12 [2,1,11,8,7,0,5,0,9,4,6] [] [] t147552 = true := by
  decide +kernel
def t147551 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t147551_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,5,0,9,4,6] [11] [] t147551 = true := by
  decide +kernel
def t147550 : CertTree := (.conflictDup 4 7 8 11)
theorem t147550_ok : checkTreeNode 12 85 12 [2,1,0,8,7,9,5,0,11,4,6] [] [] t147550 = true := by
  decide +kernel
def t147549 : CertTree := (.conflictDup 4 6 6 8)
theorem t147549_ok : checkTreeNode 12 85 12 [2,1,0,8,7,9,5,11,0,4,6] [] [] t147549 = true := by
  decide +kernel
def t147548 : CertTree := (.conflictDup 0 3 5 7)
theorem t147548_ok : checkTreeNode 12 85 12 [2,1,11,8,7,9,5,0,0,4,6] [] [] t147548 = true := by
  decide +kernel
def t147547 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147547_ok : checkTreeNode 12 85 12 [2,1,0,8,7,9,5,0,0,4,6] [11] [] t147547 = true := by
  decide +kernel
def t147546 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t147546_ok : checkTreeNode 12 85 12 [2,1,0,7,0,9,5,11,8,4,6] [] [] t147546 = true := by
  decide +kernel
def t147545 : CertTree := (.conflictDup 3 5 8 11)
theorem t147545_ok : checkTreeNode 12 85 12 [2,1,0,7,11,9,5,0,8,4,6] [] [] t147545 = true := by
  decide +kernel
def t147544 : CertTree := (.conflictDup 2 4 8 11)
theorem t147544_ok : checkTreeNode 12 85 12 [2,1,11,7,0,9,5,0,8,4,6] [] [] t147544 = true := by
  decide +kernel
def t147543 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t147543_ok : checkTreeNode 12 85 12 [2,1,0,7,0,9,5,0,8,4,6] [11] [] t147543 = true := by
  decide +kernel
def t147542 : CertTree := (.conflictDup 3 5 6 8)
theorem t147542_ok : checkTreeNode 12 85 12 [2,1,0,7,9,0,5,11,8,4,6] [] [] t147542 = true := by
  decide +kernel
def t147541 : CertTree := (.conflictDup 3 5 5 7)
theorem t147541_ok : checkTreeNode 12 85 12 [2,1,0,7,9,11,5,0,8,4,6] [] [] t147541 = true := by
  decide +kernel
def t147540 : CertTree := (.conflictDup 2 4 8 11)
theorem t147540_ok : checkTreeNode 12 85 12 [2,1,11,7,9,0,5,0,8,4,6] [] [] t147540 = true := by
  decide +kernel
def t147539 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t147539_ok : checkTreeNode 12 85 12 [2,1,0,7,9,0,5,0,8,4,6] [11] [] t147539 = true := by
  decide +kernel
def t147538 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t147538_ok : checkTreeNode 12 85 12 [2,1,0,7,0,9,5,8,11,4,6] [] [] t147538 = true := by
  decide +kernel
def t147537 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t147537_ok : checkTreeNode 12 85 12 [2,1,0,7,11,9,5,8,0,4,6] [] [] t147537 = true := by
  decide +kernel
def t147536 : CertTree := (.conflictDup 0 3 5 7)
theorem t147536_ok : checkTreeNode 12 85 12 [2,1,11,7,0,9,5,8,0,4,6] [] [] t147536 = true := by
  decide +kernel
def t147535 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147535_ok : checkTreeNode 12 85 12 [2,1,0,7,0,9,5,8,0,4,6] [11] [] t147535 = true := by
  decide +kernel
def t147534 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t147534_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,5,9,11,4,6] [] [] t147534 = true := by
  decide +kernel
def t147533 : CertTree := (.branch false t179720 [(2,t179721),(8,t179722)])
theorem t147533_ok : checkTreeNode 12 85 12 [2,1,0,7,11,8,5,9,0,4,6] [] [] t147533 = true := by
  dsimp only [t147533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179720_ok,t179721_ok,t179722_ok]
  decide +kernel
def t147532 : CertTree := (.conflictDup 0 3 6 8)
theorem t147532_ok : checkTreeNode 12 85 12 [2,1,11,7,0,8,5,9,0,4,6] [] [] t147532 = true := by
  decide +kernel
def t147531 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t147531_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,5,9,0,4,6] [11] [] t147531 = true := by
  decide +kernel
def t147530 : CertTree := (.branch false t179717 [(2,t179718),(7,t179719)])
theorem t147530_ok : checkTreeNode 12 85 12 [2,1,0,7,9,8,5,0,11,4,6] [] [] t147530 = true := by
  dsimp only [t147530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179717_ok,t179718_ok,t179719_ok]
  decide +kernel
def t147529 : CertTree := (.conflictDup 3 5 6 8)
theorem t147529_ok : checkTreeNode 12 85 12 [2,1,0,7,9,8,5,11,0,4,6] [] [] t147529 = true := by
  decide +kernel
def t147528 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t147528_ok : checkTreeNode 12 85 12 [2,1,11,7,9,8,5,0,0,4,6] [] [] t147528 = true := by
  decide +kernel
def t147527 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147527_ok : checkTreeNode 12 85 12 [2,1,0,7,9,8,5,0,0,4,6] [11] [] t147527 = true := by
  decide +kernel
def t147526 : CertTree := (.dual 16 [(1,p 0x44831439882c518828c2),(1,p 0x44831439882c418820c2)] [])
theorem t147526_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,5,11,9,4,6] [] [] t147526 = true := by
  decide +kernel
def t147525 : CertTree := (.conflictDup 4 6 8 11)
theorem t147525_ok : checkTreeNode 12 85 12 [2,1,0,7,8,11,5,0,9,4,6] [] [] t147525 = true := by
  decide +kernel
def t147524 : CertTree := (.conflictDup 1 4 8 11)
theorem t147524_ok : checkTreeNode 12 85 12 [2,1,11,7,8,0,5,0,9,4,6] [] [] t147524 = true := by
  decide +kernel
def t147523 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t147523_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,5,0,9,4,6] [11] [] t147523 = true := by
  decide +kernel
def t147522 : CertTree := (.conflictDup 3 5 8 10)
theorem t147522_ok : checkTreeNode 12 85 12 [2,1,0,7,8,9,5,0,11,4,6] [] [] t147522 = true := by
  decide +kernel
def t147521 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t147521_ok : checkTreeNode 12 85 12 [2,1,0,7,8,9,5,11,0,4,6] [] [] t147521 = true := by
  decide +kernel
def t147520 : CertTree := (.conflictDup 0 3 5 7)
theorem t147520_ok : checkTreeNode 12 85 12 [2,1,11,7,8,9,5,0,0,4,6] [] [] t147520 = true := by
  decide +kernel
def t147519 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t147519_ok : checkTreeNode 12 85 12 [2,1,0,7,8,9,5,0,0,4,6] [11] [] t147519 = true := by
  decide +kernel
def t108166 : CertTree := (.advance 8 10 t147612)
theorem t108166_ok : checkTreeNode 12 85 11 [2,1,0,9,0,8,5,0,7,4,6] [] [] t108166 = true := by
  dsimp only [t108166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147612_ok]
  decide +kernel
def t108165 : CertTree := (.advance 8 10 t147611)
theorem t108165_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,5,0,7,4,6] [] [] t108165 = true := by
  dsimp only [t108165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147611_ok]
  decide +kernel
def t108164 : CertTree := (.branch false t147607 [(2,t147608),(3,t147609),(8,t147610)])
theorem t108164_ok : checkTreeNode 12 85 11 [2,1,0,0,9,8,5,7,0,4,6] [] [] t108164 = true := by
  dsimp only [t108164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147607_ok,t147608_ok,t147609_ok,t147610_ok]
  decide +kernel
def t108163 : CertTree := (.branch false t147603 [(2,t147604),(4,t147605),(8,t147606)])
theorem t108163_ok : checkTreeNode 12 85 11 [2,1,0,9,0,8,5,7,0,4,6] [] [] t108163 = true := by
  dsimp only [t108163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147603_ok,t147604_ok,t147605_ok,t147606_ok]
  decide +kernel
def t108162 : CertTree := (.branch false t147599 [(2,t147600),(4,t147601),(8,t147602)])
theorem t108162_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,5,7,0,4,6] [] [] t108162 = true := by
  dsimp only [t108162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147599_ok,t147600_ok,t147601_ok,t147602_ok]
  decide +kernel
def t108161 : CertTree := (.branch false t147595 [(2,t147596),(3,t147597),(8,t147598)])
theorem t108161_ok : checkTreeNode 12 85 11 [2,1,0,0,9,7,5,8,0,4,6] [] [] t108161 = true := by
  dsimp only [t108161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147595_ok,t147596_ok,t147597_ok,t147598_ok]
  decide +kernel
def t108160 : CertTree := (.branch false t147591 [(2,t147592),(4,t147593),(8,t147594)])
theorem t108160_ok : checkTreeNode 12 85 11 [2,1,0,9,0,7,5,8,0,4,6] [] [] t108160 = true := by
  dsimp only [t108160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147591_ok,t147592_ok,t147593_ok,t147594_ok]
  decide +kernel
def t108159 : CertTree := (.branch false t147587 [(2,t147588),(3,t147589),(8,t147590)])
theorem t108159_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,5,9,0,4,6] [] [] t108159 = true := by
  dsimp only [t108159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147587_ok,t147588_ok,t147589_ok,t147590_ok]
  decide +kernel
def t108158 : CertTree := (.branch false t147583 [(2,t147584),(7,t147585),(8,t147586)])
theorem t108158_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,5,0,0,4,6] [] [] t108158 = true := by
  dsimp only [t108158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147583_ok,t147584_ok,t147585_ok,t147586_ok]
  decide +kernel
def t108157 : CertTree := (.branch false t147579 [(2,t147580),(4,t147581),(7,t147582)])
theorem t108157_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,5,0,9,4,6] [] [] t108157 = true := by
  dsimp only [t108157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147579_ok,t147580_ok,t147581_ok,t147582_ok]
  decide +kernel
def t108156 : CertTree := (.branch false t147575 [(2,t147576),(4,t147577),(8,t147578)])
theorem t108156_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,5,9,0,4,6] [] [] t108156 = true := by
  dsimp only [t108156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147575_ok,t147576_ok,t147577_ok,t147578_ok]
  decide +kernel
def t108155 : CertTree := (.branch false t147571 [(2,t147572),(7,t147573),(8,t147574)])
theorem t108155_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,5,0,0,4,6] [] [] t108155 = true := by
  dsimp only [t108155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147571_ok,t147572_ok,t147573_ok,t147574_ok]
  decide +kernel
def t108154 : CertTree := (.branch false t147567 [(2,t147568),(5,t147569),(7,t147570)])
theorem t108154_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,5,0,8,4,6] [] [] t108154 = true := by
  dsimp only [t108154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147567_ok,t147568_ok,t147569_ok,t147570_ok]
  decide +kernel
def t108153 : CertTree := (.branch false t147563 [(2,t147564),(3,t147565),(8,t147566)])
theorem t108153_ok : checkTreeNode 12 85 11 [2,1,0,0,7,9,5,8,0,4,6] [] [] t108153 = true := by
  dsimp only [t108153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147563_ok,t147564_ok,t147565_ok,t147566_ok]
  decide +kernel
def t108152 : CertTree := (.branch false t147559 [(2,t147560),(3,t147561),(8,t147562)])
theorem t108152_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,5,9,0,4,6] [] [] t108152 = true := by
  dsimp only [t108152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147559_ok,t147560_ok,t147561_ok,t147562_ok]
  decide +kernel
def t108151 : CertTree := (.branch false t147555 [(2,t147556),(7,t147557),(8,t147558)])
theorem t108151_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,5,0,0,4,6] [] [] t108151 = true := by
  dsimp only [t108151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147555_ok,t147556_ok,t147557_ok,t147558_ok]
  decide +kernel
def t108150 : CertTree := (.branch false t147551 [(2,t147552),(5,t147553),(7,t147554)])
theorem t108150_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,5,0,9,4,6] [] [] t108150 = true := by
  dsimp only [t108150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147551_ok,t147552_ok,t147553_ok,t147554_ok]
  decide +kernel
def t108149 : CertTree := (.branch false t147547 [(2,t147548),(7,t147549),(8,t147550)])
theorem t108149_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,5,0,0,4,6] [] [] t108149 = true := by
  dsimp only [t108149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147547_ok,t147548_ok,t147549_ok,t147550_ok]
  decide +kernel
def t108148 : CertTree := (.branch false t147543 [(2,t147544),(4,t147545),(7,t147546)])
theorem t108148_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,5,0,8,4,6] [] [] t108148 = true := by
  dsimp only [t108148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147543_ok,t147544_ok,t147545_ok,t147546_ok]
  decide +kernel
def t108147 : CertTree := (.branch false t147539 [(2,t147540),(5,t147541),(7,t147542)])
theorem t108147_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,5,0,8,4,6] [] [] t108147 = true := by
  dsimp only [t108147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147539_ok,t147540_ok,t147541_ok,t147542_ok]
  decide +kernel
def t108146 : CertTree := (.branch false t147535 [(2,t147536),(4,t147537),(8,t147538)])
theorem t108146_ok : checkTreeNode 12 85 11 [2,1,0,7,0,9,5,8,0,4,6] [] [] t108146 = true := by
  dsimp only [t108146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147535_ok,t147536_ok,t147537_ok,t147538_ok]
  decide +kernel
def t108145 : CertTree := (.branch false t147531 [(2,t147532),(4,t147533),(8,t147534)])
theorem t108145_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,5,9,0,4,6] [] [] t108145 = true := by
  dsimp only [t108145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147531_ok,t147532_ok,t147533_ok,t147534_ok]
  decide +kernel
def t108144 : CertTree := (.branch false t147527 [(2,t147528),(7,t147529),(8,t147530)])
theorem t108144_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,5,0,0,4,6] [] [] t108144 = true := by
  dsimp only [t108144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147527_ok,t147528_ok,t147529_ok,t147530_ok]
  decide +kernel
def t108143 : CertTree := (.branch false t147523 [(2,t147524),(5,t147525),(7,t147526)])
theorem t108143_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,5,0,9,4,6] [] [] t108143 = true := by
  dsimp only [t108143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147523_ok,t147524_ok,t147525_ok,t147526_ok]
  decide +kernel
def t108142 : CertTree := (.branch false t147519 [(2,t147520),(7,t147521),(8,t147522)])
theorem t108142_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,5,0,0,4,6] [] [] t108142 = true := by
  dsimp only [t108142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147519_ok,t147520_ok,t147521_ok,t147522_ok]
  decide +kernel
def t70375 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t70375_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,5,9,7,4,6] [] [] t70375 = true := by
  decide +kernel
def t70374 : CertTree := (.conflictDup 4 6 8 11)
theorem t70374_ok : checkTreeNode 12 85 10 [2,1,0,0,9,8,5,0,7,4,6] [] [] t70374 = true := by
  decide +kernel
def t70373 : CertTree := (.advance 9 11 t108166)
theorem t70373_ok : checkTreeNode 12 85 10 [2,1,0,9,0,8,5,0,7,4,6] [] [] t70373 = true := by
  dsimp only [t70373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108166_ok]
  decide +kernel
def t70372 : CertTree := (.conflictDup 1 3 9 11)
theorem t70372_ok : checkTreeNode 12 85 10 [2,1,9,0,0,8,5,0,7,4,6] [] [] t70372 = true := by
  decide +kernel
def t70371 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t70371_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,5,0,7,4,6] [9] [] t70371 = true := by
  decide +kernel
def t70370 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70370_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,5,9,7,4,6] [] [] t70370 = true := by
  decide +kernel
def t70369 : CertTree := (.conflictDup 4 6 8 11)
theorem t70369_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,5,0,7,4,6] [] [] t70369 = true := by
  decide +kernel
def t70368 : CertTree := (.conflictDup 3 5 8 11)
theorem t70368_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,5,0,7,4,6] [] [] t70368 = true := by
  decide +kernel
def t70367 : CertTree := (.conflictDup 1 3 9 11)
theorem t70367_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,5,0,7,4,6] [] [] t70367 = true := by
  decide +kernel
def t70366 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t70366_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,5,0,7,4,6] [9] [] t70366 = true := by
  decide +kernel
def t70365 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70365_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,5,9,7,4,6] [] [] t70365 = true := by
  decide +kernel
def t70364 : CertTree := (.advance 9 11 t108165)
theorem t70364_ok : checkTreeNode 12 85 10 [2,1,0,8,0,9,5,0,7,4,6] [] [] t70364 = true := by
  dsimp only [t70364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108165_ok]
  decide +kernel
def t70363 : CertTree := (.conflictDup 3 5 8 11)
theorem t70363_ok : checkTreeNode 12 85 10 [2,1,0,8,9,0,5,0,7,4,6] [] [] t70363 = true := by
  decide +kernel
def t70362 : CertTree := (.conflictDup 1 3 9 11)
theorem t70362_ok : checkTreeNode 12 85 10 [2,1,9,8,0,0,5,0,7,4,6] [] [] t70362 = true := by
  decide +kernel
def t70361 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t70361_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,5,0,7,4,6] [9] [] t70361 = true := by
  decide +kernel
def t70360 : CertTree := (.conflictDup 5 7 8 10)
theorem t70360_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,5,7,9,4,6] [] [] t70360 = true := by
  decide +kernel
def t70359 : CertTree := (.advance 9 11 t108164)
theorem t70359_ok : checkTreeNode 12 85 10 [2,1,0,0,9,8,5,7,0,4,6] [] [] t70359 = true := by
  dsimp only [t70359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108164_ok]
  decide +kernel
def t70358 : CertTree := (.advance 9 11 t108163)
theorem t70358_ok : checkTreeNode 12 85 10 [2,1,0,9,0,8,5,7,0,4,6] [] [] t70358 = true := by
  dsimp only [t70358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108163_ok]
  decide +kernel
def t70357 : CertTree := (.conflictDup 1 3 9 11)
theorem t70357_ok : checkTreeNode 12 85 10 [2,1,9,0,0,8,5,7,0,4,6] [] [] t70357 = true := by
  decide +kernel
def t70356 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t70356_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,5,7,0,4,6] [9] [] t70356 = true := by
  decide +kernel
def t70355 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70355_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,5,7,9,4,6] [] [] t70355 = true := by
  decide +kernel
def t70354 : CertTree := (.advance 9 11 t108162)
theorem t70354_ok : checkTreeNode 12 85 10 [2,1,0,8,0,9,5,7,0,4,6] [] [] t70354 = true := by
  dsimp only [t70354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108162_ok]
  decide +kernel
def t70353 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t70353_ok : checkTreeNode 12 85 10 [2,1,0,8,9,0,5,7,0,4,6] [] [] t70353 = true := by
  decide +kernel
def t70352 : CertTree := (.conflictDup 1 3 9 11)
theorem t70352_ok : checkTreeNode 12 85 10 [2,1,9,8,0,0,5,7,0,4,6] [] [] t70352 = true := by
  decide +kernel
def t70351 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70351_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,5,7,0,4,6] [9] [] t70351 = true := by
  decide +kernel
def t70350 : CertTree := (.conflictDup 6 8 8 10)
theorem t70350_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,5,8,9,4,6] [] [] t70350 = true := by
  decide +kernel
def t70349 : CertTree := (.advance 9 11 t108161)
theorem t70349_ok : checkTreeNode 12 85 10 [2,1,0,0,9,7,5,8,0,4,6] [] [] t70349 = true := by
  dsimp only [t70349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108161_ok]
  decide +kernel
def t70348 : CertTree := (.advance 9 11 t108160)
theorem t70348_ok : checkTreeNode 12 85 10 [2,1,0,9,0,7,5,8,0,4,6] [] [] t70348 = true := by
  dsimp only [t70348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108160_ok]
  decide +kernel
def t70347 : CertTree := (.conflictDup 1 3 9 11)
theorem t70347_ok : checkTreeNode 12 85 10 [2,1,9,0,0,7,5,8,0,4,6] [] [] t70347 = true := by
  decide +kernel
def t70346 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t70346_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,5,8,0,4,6] [9] [] t70346 = true := by
  decide +kernel
def t70345 : CertTree := (.dual 10000 [(3333,p 0x890838b1c318818c2),(3334,p 0x84202108)] [])
theorem t70345_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,5,0,9,4,6] [] [] t70345 = true := by
  decide +kernel
def t70344 : CertTree := (.advance 9 11 t108159)
theorem t70344_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,5,9,0,4,6] [] [] t70344 = true := by
  dsimp only [t70344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108159_ok]
  decide +kernel
def t70343 : CertTree := (.advance 9 11 t108158)
theorem t70343_ok : checkTreeNode 12 85 10 [2,1,0,9,8,7,5,0,0,4,6] [] [] t70343 = true := by
  dsimp only [t70343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108158_ok]
  decide +kernel
def t70342 : CertTree := (.conflictDup 1 3 9 11)
theorem t70342_ok : checkTreeNode 12 85 10 [2,1,9,0,8,7,5,0,0,4,6] [] [] t70342 = true := by
  decide +kernel
def t70341 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t70341_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,5,0,0,4,6] [9] [] t70341 = true := by
  decide +kernel
def t70340 : CertTree := (.advance 9 11 t108157)
theorem t70340_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,5,0,9,4,6] [] [] t70340 = true := by
  dsimp only [t70340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108157_ok]
  decide +kernel
def t70339 : CertTree := (.advance 9 11 t108156)
theorem t70339_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,5,9,0,4,6] [] [] t70339 = true := by
  dsimp only [t70339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108156_ok]
  decide +kernel
def t70338 : CertTree := (.advance 9 11 t108155)
theorem t70338_ok : checkTreeNode 12 85 10 [2,1,0,8,9,7,5,0,0,4,6] [] [] t70338 = true := by
  dsimp only [t70338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108155_ok]
  decide +kernel
def t70337 : CertTree := (.conflictDup 1 3 9 11)
theorem t70337_ok : checkTreeNode 12 85 10 [2,1,9,8,0,7,5,0,0,4,6] [] [] t70337 = true := by
  decide +kernel
def t70336 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t70336_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,5,0,0,4,6] [9] [] t70336 = true := by
  decide +kernel
def t70335 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70335_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,5,9,8,4,6] [] [] t70335 = true := by
  decide +kernel
def t70334 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t70334_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,5,0,8,4,6] [] [] t70334 = true := by
  decide +kernel
def t70333 : CertTree := (.advance 9 11 t108154)
theorem t70333_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,5,0,8,4,6] [] [] t70333 = true := by
  dsimp only [t70333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108154_ok]
  decide +kernel
def t70332 : CertTree := (.conflictDup 1 3 9 11)
theorem t70332_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,5,0,8,4,6] [] [] t70332 = true := by
  decide +kernel
def t70331 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t70331_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,5,0,8,4,6] [9] [] t70331 = true := by
  decide +kernel
def t70330 : CertTree := (.conflictDup 6 8 8 10)
theorem t70330_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,5,8,9,4,6] [] [] t70330 = true := by
  decide +kernel
def t70329 : CertTree := (.advance 9 11 t108153)
theorem t70329_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,5,8,0,4,6] [] [] t70329 = true := by
  dsimp only [t70329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108153_ok]
  decide +kernel
def t70328 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t70328_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,5,8,0,4,6] [] [] t70328 = true := by
  decide +kernel
def t70327 : CertTree := (.conflictDup 1 3 9 11)
theorem t70327_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,5,8,0,4,6] [] [] t70327 = true := by
  decide +kernel
def t70326 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70326_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,5,8,0,4,6] [9] [] t70326 = true := by
  decide +kernel
def t70325 : CertTree := (.conflictDup 5 7 8 10)
theorem t70325_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,5,0,9,4,6] [] [] t70325 = true := by
  decide +kernel
def t70324 : CertTree := (.advance 9 11 t108152)
theorem t70324_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,5,9,0,4,6] [] [] t70324 = true := by
  dsimp only [t70324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108152_ok]
  decide +kernel
def t70323 : CertTree := (.advance 9 11 t108151)
theorem t70323_ok : checkTreeNode 12 85 10 [2,1,0,9,7,8,5,0,0,4,6] [] [] t70323 = true := by
  dsimp only [t70323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108151_ok]
  decide +kernel
def t70322 : CertTree := (.conflictDup 1 3 9 11)
theorem t70322_ok : checkTreeNode 12 85 10 [2,1,9,0,7,8,5,0,0,4,6] [] [] t70322 = true := by
  decide +kernel
def t70321 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t70321_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,5,0,0,4,6] [9] [] t70321 = true := by
  decide +kernel
def t70320 : CertTree := (.advance 9 11 t108150)
theorem t70320_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,5,0,9,4,6] [] [] t70320 = true := by
  dsimp only [t70320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108150_ok]
  decide +kernel
def t70319 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t70319_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,5,9,0,4,6] [] [] t70319 = true := by
  decide +kernel
def t70318 : CertTree := (.advance 9 11 t108149)
theorem t70318_ok : checkTreeNode 12 85 10 [2,1,0,8,7,9,5,0,0,4,6] [] [] t70318 = true := by
  dsimp only [t70318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108149_ok]
  decide +kernel
def t70317 : CertTree := (.conflictDup 1 3 9 11)
theorem t70317_ok : checkTreeNode 12 85 10 [2,1,9,8,7,0,5,0,0,4,6] [] [] t70317 = true := by
  decide +kernel
def t70316 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t70316_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,5,0,0,4,6] [9] [] t70316 = true := by
  decide +kernel
def t70315 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70315_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,5,9,8,4,6] [] [] t70315 = true := by
  decide +kernel
def t70314 : CertTree := (.advance 9 11 t108148)
theorem t70314_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,5,0,8,4,6] [] [] t70314 = true := by
  dsimp only [t70314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108148_ok]
  decide +kernel
def t70313 : CertTree := (.advance 9 11 t108147)
theorem t70313_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,5,0,8,4,6] [] [] t70313 = true := by
  dsimp only [t70313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108147_ok]
  decide +kernel
def t70312 : CertTree := (.conflictDup 1 3 9 11)
theorem t70312_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,5,0,8,4,6] [] [] t70312 = true := by
  decide +kernel
def t70311 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t70311_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,5,0,8,4,6] [9] [] t70311 = true := by
  decide +kernel
def t70310 : CertTree := (.conflictDup 6 8 8 10)
theorem t70310_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,5,8,9,4,6] [] [] t70310 = true := by
  decide +kernel
def t70309 : CertTree := (.advance 9 11 t108146)
theorem t70309_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,5,8,0,4,6] [] [] t70309 = true := by
  dsimp only [t70309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108146_ok]
  decide +kernel
def t70308 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t70308_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,5,8,0,4,6] [] [] t70308 = true := by
  decide +kernel
def t70307 : CertTree := (.conflictDup 1 3 9 11)
theorem t70307_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,5,8,0,4,6] [] [] t70307 = true := by
  decide +kernel
def t70306 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70306_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,5,8,0,4,6] [9] [] t70306 = true := by
  decide +kernel
def t70305 : CertTree := (.conflictDup 5 7 8 10)
theorem t70305_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,5,0,9,4,6] [] [] t70305 = true := by
  decide +kernel
def t70304 : CertTree := (.advance 9 11 t108145)
theorem t70304_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,5,9,0,4,6] [] [] t70304 = true := by
  dsimp only [t70304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108145_ok]
  decide +kernel
def t70303 : CertTree := (.advance 9 11 t108144)
theorem t70303_ok : checkTreeNode 12 85 10 [2,1,0,7,9,8,5,0,0,4,6] [] [] t70303 = true := by
  dsimp only [t70303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108144_ok]
  decide +kernel
def t70302 : CertTree := (.conflictDup 1 3 9 11)
theorem t70302_ok : checkTreeNode 12 85 10 [2,1,9,7,0,8,5,0,0,4,6] [] [] t70302 = true := by
  decide +kernel
def t70301 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t70301_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,5,0,0,4,6] [9] [] t70301 = true := by
  decide +kernel
def t70300 : CertTree := (.advance 9 11 t108143)
theorem t70300_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,5,0,9,4,6] [] [] t70300 = true := by
  dsimp only [t70300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108143_ok]
  decide +kernel
def t70299 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t70299_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,5,9,0,4,6] [] [] t70299 = true := by
  decide +kernel
def t70298 : CertTree := (.advance 9 11 t108142)
theorem t70298_ok : checkTreeNode 12 85 10 [2,1,0,7,8,9,5,0,0,4,6] [] [] t70298 = true := by
  dsimp only [t70298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108142_ok]
  decide +kernel
def t70297 : CertTree := (.conflictDup 1 3 9 11)
theorem t70297_ok : checkTreeNode 12 85 10 [2,1,9,7,8,0,5,0,0,4,6] [] [] t70297 = true := by
  decide +kernel
def t70296 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t70296_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,5,0,0,4,6] [9] [] t70296 = true := by
  decide +kernel
def t37731 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t37731_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,5,8,7,4,6] [] [] t37731 = true := by
  decide +kernel
def t37730 : CertTree := (.branch false t70371 [(2,t70372),(3,t70373),(4,t70374),(7,t70375)])
theorem t37730_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,5,0,7,4,6] [] [] t37730 = true := by
  dsimp only [t37730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70371_ok,t70372_ok,t70373_ok,t70374_ok,t70375_ok]
  decide +kernel
def t37729 : CertTree := (.branch false t70366 [(2,t70367),(3,t70368),(5,t70369),(7,t70370)])
theorem t37729_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,5,0,7,4,6] [] [] t37729 = true := by
  dsimp only [t37729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70366_ok,t70367_ok,t70368_ok,t70369_ok,t70370_ok]
  decide +kernel
def t37728 : CertTree := (.branch false t70361 [(2,t70362),(4,t70363),(5,t70364),(7,t70365)])
theorem t37728_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,5,0,7,4,6] [] [] t37728 = true := by
  dsimp only [t37728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70361_ok,t70362_ok,t70363_ok,t70364_ok,t70365_ok]
  decide +kernel
def t37727 : CertTree := (.conflictDup 0 3 8 10)
theorem t37727_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,5,0,7,4,6] [] [] t37727 = true := by
  decide +kernel
def t37726 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t37726_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,5,0,7,4,6] [8] [] t37726 = true := by
  decide +kernel
def t37725 : CertTree := (.conflictDup 6 8 8 10)
theorem t37725_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,5,7,8,4,6] [] [] t37725 = true := by
  decide +kernel
def t37724 : CertTree := (.branch false t70356 [(2,t70357),(3,t70358),(4,t70359),(8,t70360)])
theorem t37724_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,5,7,0,4,6] [] [] t37724 = true := by
  dsimp only [t37724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70356_ok,t70357_ok,t70358_ok,t70359_ok,t70360_ok]
  decide +kernel
def t37723 : CertTree := (.dual 9999 [(952,p 0xb96940b49c990628f2c518828c2),(477,p 0x94a478c62891c318818c2)] [])
theorem t37723_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,5,7,0,4,6] [] [] t37723 = true := by
  decide +kernel
def t37722 : CertTree := (.branch false t70351 [(2,t70352),(4,t70353),(5,t70354),(8,t70355)])
theorem t37722_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,5,7,0,4,6] [] [] t37722 = true := by
  dsimp only [t37722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70351_ok,t70352_ok,t70353_ok,t70354_ok,t70355_ok]
  decide +kernel
def t37721 : CertTree := (.dual 10002 [(667,p 0xb96940b49c89e58a41842082102),(333,p 0xb96940a49c89e2108),(667,p 0x4c94a06962108),(4333,p 0x6962108),(667,p 0x162108)] [])
theorem t37721_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,5,7,0,4,6] [] [] t37721 = true := by
  decide +kernel
def t37720 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t37720_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,5,7,0,4,6] [8] [] t37720 = true := by
  decide +kernel
def t37719 : CertTree := (.conflictDup 5 7 8 10)
theorem t37719_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,0,8,4,6] [] [] t37719 = true := by
  decide +kernel
def t37718 : CertTree := (.branch false t70346 [(2,t70347),(3,t70348),(4,t70349),(8,t70350)])
theorem t37718_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,8,0,4,6] [] [] t37718 = true := by
  dsimp only [t37718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70346_ok,t70347_ok,t70348_ok,t70349_ok,t70350_ok]
  decide +kernel
def t37717 : CertTree := (.branch false t70341 [(2,t70342),(3,t70343),(7,t70344),(8,t70345)])
theorem t37717_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,5,0,0,4,6] [] [] t37717 = true := by
  dsimp only [t37717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70341_ok,t70342_ok,t70343_ok,t70344_ok,t70345_ok]
  decide +kernel
def t37716 : CertTree := (.branch false t70336 [(2,t70337),(4,t70338),(7,t70339),(8,t70340)])
theorem t37716_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,5,0,0,4,6] [] [] t37716 = true := by
  dsimp only [t37716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70336_ok,t70337_ok,t70338_ok,t70339_ok,t70340_ok]
  decide +kernel
def t37715 : CertTree := (.dual 10001 [(1667,p 0xaa6420e2106162108),(3333,p 0x132108162108),(1667,p 0x2529162108),(3333,p 0x162108)] [])
theorem t37715_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,5,0,0,4,6] [] [] t37715 = true := by
  decide +kernel
def t37714 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t37714_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,0,0,4,6] [8] [] t37714 = true := by
  decide +kernel
def t37713 : CertTree := (.branch false t70331 [(2,t70332),(3,t70333),(5,t70334),(7,t70335)])
theorem t37713_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,5,0,8,4,6] [] [] t37713 = true := by
  dsimp only [t37713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70331_ok,t70332_ok,t70333_ok,t70334_ok,t70335_ok]
  decide +kernel
def t37712 : CertTree := (.branch false t70326 [(2,t70327),(3,t70328),(5,t70329),(8,t70330)])
theorem t37712_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,5,8,0,4,6] [] [] t37712 = true := by
  dsimp only [t37712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70326_ok,t70327_ok,t70328_ok,t70329_ok,t70330_ok]
  decide +kernel
def t37711 : CertTree := (.branch false t70321 [(2,t70322),(3,t70323),(7,t70324),(8,t70325)])
theorem t37711_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,5,0,0,4,6] [] [] t37711 = true := by
  dsimp only [t37711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70321_ok,t70322_ok,t70323_ok,t70324_ok,t70325_ok]
  decide +kernel
def t37710 : CertTree := (.branch false t70316 [(2,t70317),(5,t70318),(7,t70319),(8,t70320)])
theorem t37710_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,5,0,0,4,6] [] [] t37710 = true := by
  dsimp only [t37710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70316_ok,t70317_ok,t70318_ok,t70319_ok,t70320_ok]
  decide +kernel
def t37709 : CertTree := (.dual 10003 [(455,p 0xbaa420e3c731468a41852082902),(1818,p 0xba2420e3c63142908),(2272,p 0x99084063182108),(2273,p 0x4210)] [])
theorem t37709_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,5,0,0,4,6] [] [] t37709 = true := by
  decide +kernel
def t37708 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t37708_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,5,0,0,4,6] [8] [] t37708 = true := by
  decide +kernel
def t37707 : CertTree := (.branch false t70311 [(2,t70312),(4,t70313),(5,t70314),(7,t70315)])
theorem t37707_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,5,0,8,4,6] [] [] t37707 = true := by
  dsimp only [t37707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70311_ok,t70312_ok,t70313_ok,t70314_ok,t70315_ok]
  decide +kernel
def t37706 : CertTree := (.branch false t70306 [(2,t70307),(4,t70308),(5,t70309),(8,t70310)])
theorem t37706_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,5,8,0,4,6] [] [] t37706 = true := by
  dsimp only [t37706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70306_ok,t70307_ok,t70308_ok,t70309_ok,t70310_ok]
  decide +kernel
def t37705 : CertTree := (.branch false t70301 [(2,t70302),(4,t70303),(7,t70304),(8,t70305)])
theorem t37705_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,5,0,0,4,6] [] [] t37705 = true := by
  dsimp only [t37705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70301_ok,t70302_ok,t70303_ok,t70304_ok,t70305_ok]
  decide +kernel
def t37704 : CertTree := (.branch false t70296 [(2,t70297),(5,t70298),(7,t70299),(8,t70300)])
theorem t37704_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,5,0,0,4,6] [] [] t37704 = true := by
  dsimp only [t37704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70296_ok,t70297_ok,t70298_ok,t70299_ok,t70300_ok]
  decide +kernel
def t37703 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t37703_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,5,0,0,4,6] [] [] t37703 = true := by
  decide +kernel
def t37702 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t37702_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,5,0,0,4,6] [8] [] t37702 = true := by
  decide +kernel
def t37701 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t37701_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,5,8,6,4,7] [] [] t37701 = true := by
  decide +kernel
def t37700 : CertTree := (.dual 9 [(1,p 0x54a41c420c3cd24418820c2),(1,p 0x22420e34b1c318818c2),(1,p 0x162108)] [])
theorem t37700_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,5,0,6,4,7] [] [] t37700 = true := by
  decide +kernel
def t37699 : CertTree := (.dual 10000 [(208,p 0x5cb41c990628f2c518828c2),(417,p 0x5ca41c88e628f2c518828c2),(1458,p 0x4c841c78c628b1c318818c2),(834,p 0x63182108)] [])
theorem t37699_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,5,0,6,4,7] [] [] t37699 = true := by
  decide +kernel
def t37698 : CertTree := (.dual 9999 [(385,p 0x5ca41c89e39482c518820c2),(384,p 0x5ca41c89e314824418820c2),(769,p 0x54941c79e314824418820c2),(1154,p 0x1a294a)] [])
theorem t37698_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,5,0,6,4,7] [] [] t37698 = true := by
  decide +kernel
def t37697 : CertTree := (.conflictDup 0 3 9 11)
theorem t37697_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,5,0,6,4,7] [] [] t37697 = true := by
  decide +kernel
def t37696 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t37696_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,5,0,6,4,7] [8] [] t37696 = true := by
  decide +kernel
def t18986 : CertTree := (.branch false t37726 [(2,t37727),(3,t37728),(4,t37729),(5,t37730),(7,t37731)])
theorem t18986_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,0,7,4,6] [] [] t18986 = true := by
  dsimp only [t18986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37726_ok,t37727_ok,t37728_ok,t37729_ok,t37730_ok,t37731_ok]
  decide +kernel
def t18985 : CertTree := (.branch false t37720 [(2,t37721),(3,t37722),(4,t37723),(5,t37724),(8,t37725)])
theorem t18985_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,7,0,4,6] [] [] t18985 = true := by
  dsimp only [t18985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37720_ok,t37721_ok,t37722_ok,t37723_ok,t37724_ok,t37725_ok]
  decide +kernel
def t18984 : CertTree := (.branch false t37714 [(2,t37715),(3,t37716),(4,t37717),(7,t37718),(8,t37719)])
theorem t18984_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,5,0,0,4,6] [] [] t18984 = true := by
  dsimp only [t18984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37714_ok,t37715_ok,t37716_ok,t37717_ok,t37718_ok,t37719_ok]
  decide +kernel
def t18983 : CertTree := (.branch false t37708 [(2,t37709),(3,t37710),(5,t37711),(7,t37712),(8,t37713)])
theorem t18983_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,5,0,0,4,6] [] [] t18983 = true := by
  dsimp only [t18983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37708_ok,t37709_ok,t37710_ok,t37711_ok,t37712_ok,t37713_ok]
  decide +kernel
def t18982 : CertTree := (.branch false t37702 [(2,t37703),(4,t37704),(5,t37705),(7,t37706),(8,t37707)])
theorem t18982_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,5,0,0,4,6] [] [] t18982 = true := by
  dsimp only [t18982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37702_ok,t37703_ok,t37704_ok,t37705_ok,t37706_ok,t37707_ok]
  decide +kernel
def t18981 : CertTree := (.conflictDup 0 3 9 11)
theorem t18981_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,5,0,0,4,6] [] [] t18981 = true := by
  decide +kernel
def t18980 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t18980_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,0,0,4,6] [7] [] t18980 = true := by
  decide +kernel
def t18979 : CertTree := (.branch false t37696 [(2,t37697),(3,t37698),(4,t37699),(5,t37700),(7,t37701)])
theorem t18979_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,0,6,4,7] [] [] t18979 = true := by
  dsimp only [t18979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37696_ok,t37697_ok,t37698_ok,t37699_ok,t37700_ok,t37701_ok]
  decide +kernel
def t18978 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d6816b39344f34518828c2),(1,p 0x2e5ad42d6916b4113cd2c418820c2),(2,p 0x2e5ad42d6916b4113cd24418820c2),(3,p 0x172d6a16b48f34b1c318818c2),(1,p 0x5cb5a86962108),(15,p 0x5ad6)] [])
theorem t18978_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,7,6,4,0] [] [] t18978 = true := by
  decide +kernel
def t18977 : CertTree := (.dual 9 [(1,p 0x5cb5a85ad254941c420c3cd24418820c2),(1,p 0x2e5ad42d6922420e34b1c318818c2),(1,p 0x2e5ad42108162108)] [])
theorem t18977_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,5,0,6,4,0] [] [] t18977 = true := by
  decide +kernel
def t18976 : CertTree := (.dual 13 [(1,p 0x5cb5a85ad25cb41c990628f34518828c2),(1,p 0x5cb5a85ad244841c78c628b1c318818c2)] [])
theorem t18976_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,5,0,6,4,0] [] [] t18976 = true := by
  decide +kernel
def t18975 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t18975_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,5,0,6,4,0] [] [] t18975 = true := by
  decide +kernel
def t18974 : CertTree := (.conflictDup 0 3 8 10)
theorem t18974_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,5,0,6,4,0] [] [] t18974 = true := by
  decide +kernel
def t18973 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4b96839344f34518828c2),(1,p 0xb96b50b5a4b9283913cd2c418820c2),(2,p 0xb96b50b5a4b9083913cd24418820c2),(3,p 0xb96b50b5a4890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t18973_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,0,6,4,0] [7] [] t18973 = true := by
  decide +kernel
def t8837 : CertTree := (.conflictDup 0 3 9 11)
theorem t8837_ok : checkTreeNode 12 85 7 [2,1,6,0,0,0,0,0,0,4,5] [] [] t8837 = true := by
  decide +kernel
def t8836 : CertTree := (.dual 48 [(2,p 0x5d75d344f34518828c2),(1,p 0x5d74d13cd2c418820c2),(2,p 0x5d74513cd24418820c2),(3,p 0x5d144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t8836_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,0,0,4,5] [6] [] t8836 = true := by
  decide +kernel
def t8827 : CertTree := (.branch false t18980 [(2,t18981),(3,t18982),(4,t18983),(5,t18984),(7,t18985),(8,t18986)])
theorem t8827_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,5,0,0,4,6] [] [] t8827 = true := by
  dsimp only [t8827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18980_ok,t18981_ok,t18982_ok,t18983_ok,t18984_ok,t18985_ok,t18986_ok]
  decide +kernel
def t8826 : CertTree := (.branch false t18973 [(2,t18974),(3,t18975),(4,t18976),(5,t18977),(7,t18978),(10,t18979)])
theorem t8826_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,5,0,6,4,0] [] [] t8826 = true := by
  dsimp only [t8826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18973_ok,t18974_ok,t18975_ok,t18976_ok,t18977_ok,t18978_ok,t18979_ok]
  decide +kernel
end Pure12L85
