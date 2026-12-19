import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210279 : CertTree := (.conflictDup 3 6 8 11)
theorem t210279_ok : checkTreeNode 12 85 17 [1,4,14,12,11,2,8,7,16,6,3] [] [] t210279 = true := by
  decide +kernel
def t210278 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210278_ok : checkTreeNode 12 85 17 [1,4,14,12,11,2,8,7,0,6,3] [16] [] t210278 = true := by
  decide +kernel
def t208495 : CertTree := (.branch false t210278 [(8,t210279)])
theorem t208495_ok : checkTreeNode 12 85 16 [1,4,14,12,11,2,8,7,0,6,3] [] [] t208495 = true := by
  dsimp only [t208495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210278_ok,t210279_ok]
  decide +kernel
def t208494 : CertTree := (.conflictDup 3 6 8 11)
theorem t208494_ok : checkTreeNode 12 85 16 [1,4,12,14,8,2,11,7,15,6,3] [] [] t208494 = true := by
  decide +kernel
def t208493 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208493_ok : checkTreeNode 12 85 16 [1,4,12,14,8,2,11,7,0,6,3] [15] [] t208493 = true := by
  decide +kernel
def t208492 : CertTree := (.conflictDup 4 7 7 9)
theorem t208492_ok : checkTreeNode 12 85 16 [1,4,0,7,11,2,10,15,8,6,3] [] [] t208492 = true := by
  decide +kernel
def t208491 : CertTree := (.conflictDup 0 3 3 6)
theorem t208491_ok : checkTreeNode 12 85 16 [1,4,15,7,11,2,10,0,8,6,3] [] [] t208491 = true := by
  decide +kernel
def t208490 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208490_ok : checkTreeNode 12 85 16 [1,4,0,7,11,2,10,0,8,6,3] [15] [] t208490 = true := by
  decide +kernel
def t202434 : CertTree := (.conflictDup 4 6 8 11)
theorem t202434_ok : checkTreeNode 12 85 15 [1,4,0,11,14,2,8,12,7,6,3] [] [] t202434 = true := by
  decide +kernel
def t202433 : CertTree := (.conflictDup 2 4 7 10)
theorem t202433_ok : checkTreeNode 12 85 15 [1,4,14,11,0,2,8,12,7,6,3] [] [] t202433 = true := by
  decide +kernel
def t202432 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202432_ok : checkTreeNode 12 85 15 [1,4,0,11,0,2,8,12,7,6,3] [14] [] t202432 = true := by
  decide +kernel
def t202431 : CertTree := (.conflictDup 5 7 8 11)
theorem t202431_ok : checkTreeNode 12 85 15 [1,4,0,12,8,2,14,11,7,6,3] [] [] t202431 = true := by
  decide +kernel
def t202430 : CertTree := (.conflictDup 1 3 7 9)
theorem t202430_ok : checkTreeNode 12 85 15 [1,4,14,12,8,2,0,11,7,6,3] [] [] t202430 = true := by
  decide +kernel
def t202429 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202429_ok : checkTreeNode 12 85 15 [1,4,0,12,8,2,0,11,7,6,3] [14] [] t202429 = true := by
  decide +kernel
def t202428 : CertTree := (.conflictDup 4 6 8 11)
theorem t202428_ok : checkTreeNode 12 85 15 [1,4,0,8,14,2,10,11,7,6,3] [] [] t202428 = true := by
  decide +kernel
def t202427 : CertTree := (.conflictDup 0 4 7 11)
theorem t202427_ok : checkTreeNode 12 85 15 [1,4,14,8,0,2,10,11,7,6,3] [] [] t202427 = true := by
  decide +kernel
def t202426 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202426_ok : checkTreeNode 12 85 15 [1,4,0,8,0,2,10,11,7,6,3] [14] [] t202426 = true := by
  decide +kernel
def t202425 : CertTree := (.conflictDup 3 5 8 11)
theorem t202425_ok : checkTreeNode 12 85 15 [1,4,0,12,11,2,8,7,14,6,3] [] [] t202425 = true := by
  decide +kernel
def t202424 : CertTree := (.advance 6 8 t208495)
theorem t202424_ok : checkTreeNode 12 85 15 [1,4,14,12,11,2,8,7,0,6,3] [] [] t202424 = true := by
  dsimp only [t202424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208495_ok]
  decide +kernel
def t202423 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202423_ok : checkTreeNode 12 85 15 [1,4,0,12,11,2,8,7,0,6,3] [14] [] t202423 = true := by
  decide +kernel
def t202422 : CertTree := (.conflictDup 5 8 8 10)
theorem t202422_ok : checkTreeNode 12 85 15 [1,4,12,0,8,2,11,7,14,6,3] [] [] t202422 = true := by
  decide +kernel
def t202421 : CertTree := (.branch false t208493 [(8,t208494)])
theorem t202421_ok : checkTreeNode 12 85 15 [1,4,12,14,8,2,11,7,0,6,3] [] [] t202421 = true := by
  dsimp only [t202421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208493_ok,t208494_ok]
  decide +kernel
def t202420 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t202420_ok : checkTreeNode 12 85 15 [1,4,12,0,8,2,11,7,0,6,3] [14] [] t202420 = true := by
  decide +kernel
def t202419 : CertTree := (.branch false t208490 [(2,t208491),(7,t208492)])
theorem t202419_ok : checkTreeNode 12 85 15 [1,4,0,7,11,2,10,0,8,6,3] [] [] t202419 = true := by
  dsimp only [t202419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208490_ok,t208491_ok,t208492_ok]
  decide +kernel
def t202418 : CertTree := (.conflictDup 6 8 8 11)
theorem t202418_ok : checkTreeNode 12 85 15 [1,4,0,7,8,2,11,12,14,6,3] [] [] t202418 = true := by
  decide +kernel
def t202417 : CertTree := (.conflictDup 1 4 5 8)
theorem t202417_ok : checkTreeNode 12 85 15 [1,4,14,7,8,2,11,12,0,6,3] [] [] t202417 = true := by
  decide +kernel
def t202416 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202416_ok : checkTreeNode 12 85 15 [1,4,0,7,8,2,11,12,0,6,3] [14] [] t202416 = true := by
  decide +kernel
def t188728 : CertTree := (.branch false t202432 [(2,t202433),(4,t202434)])
theorem t188728_ok : checkTreeNode 12 85 14 [1,4,0,11,0,2,8,12,7,6,3] [] [] t188728 = true := by
  dsimp only [t188728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202432_ok,t202433_ok,t202434_ok]
  decide +kernel
def t188727 : CertTree := (.branch false t202429 [(2,t202430),(6,t202431)])
theorem t188727_ok : checkTreeNode 12 85 14 [1,4,0,12,8,2,0,11,7,6,3] [] [] t188727 = true := by
  dsimp only [t188727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202429_ok,t202430_ok,t202431_ok]
  decide +kernel
def t188726 : CertTree := (.branch false t202426 [(2,t202427),(4,t202428)])
theorem t188726_ok : checkTreeNode 12 85 14 [1,4,0,8,0,2,10,11,7,6,3] [] [] t188726 = true := by
  dsimp only [t188726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202426_ok,t202427_ok,t202428_ok]
  decide +kernel
def t188725 : CertTree := (.branch false t202423 [(2,t202424),(8,t202425)])
theorem t188725_ok : checkTreeNode 12 85 14 [1,4,0,12,11,2,8,7,0,6,3] [] [] t188725 = true := by
  dsimp only [t188725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202423_ok,t202424_ok,t202425_ok]
  decide +kernel
def t188724 : CertTree := (.conflictDup 4 7 8 11)
theorem t188724_ok : checkTreeNode 12 85 14 [1,4,0,11,12,2,8,7,13,6,3] [] [] t188724 = true := by
  decide +kernel
def t188723 : CertTree := (.conflictDup 1 3 5 8)
theorem t188723_ok : checkTreeNode 12 85 14 [1,4,13,11,12,2,8,7,0,6,3] [] [] t188723 = true := by
  decide +kernel
def t188722 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188722_ok : checkTreeNode 12 85 14 [1,4,0,11,12,2,8,7,0,6,3] [13] [] t188722 = true := by
  decide +kernel
def t188721 : CertTree := (.branch false t202420 [(3,t202421),(8,t202422)])
theorem t188721_ok : checkTreeNode 12 85 14 [1,4,12,0,8,2,11,7,0,6,3] [] [] t188721 = true := by
  dsimp only [t188721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202420_ok,t202421_ok,t202422_ok]
  decide +kernel
def t188720 : CertTree := (.conflictDup 3 5 8 10)
theorem t188720_ok : checkTreeNode 12 85 14 [1,4,12,11,8,2,0,7,13,6,3] [] [] t188720 = true := by
  decide +kernel
def t188719 : CertTree := (.conflictDup 2 4 4 7)
theorem t188719_ok : checkTreeNode 12 85 14 [1,4,12,11,8,2,13,7,0,6,3] [] [] t188719 = true := by
  decide +kernel
def t188718 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188718_ok : checkTreeNode 12 85 14 [1,4,12,11,8,2,0,7,0,6,3] [13] [] t188718 = true := by
  decide +kernel
def t188717 : CertTree := (.conflictDup 1 3 5 7)
theorem t188717_ok : checkTreeNode 12 85 14 [1,4,11,0,8,2,13,7,12,6,3] [] [] t188717 = true := by
  decide +kernel
def t188716 : CertTree := (.conflictDup 3 5 8 11)
theorem t188716_ok : checkTreeNode 12 85 14 [1,4,11,13,8,2,0,7,12,6,3] [] [] t188716 = true := by
  decide +kernel
def t188715 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188715_ok : checkTreeNode 12 85 14 [1,4,11,0,8,2,0,7,12,6,3] [13] [] t188715 = true := by
  decide +kernel
def t188714 : CertTree := (.conflictDup 4 7 8 11)
theorem t188714_ok : checkTreeNode 12 85 14 [1,4,11,0,8,2,12,7,13,6,3] [] [] t188714 = true := by
  decide +kernel
def t188713 : CertTree := (.conflictDup 3 5 5 8)
theorem t188713_ok : checkTreeNode 12 85 14 [1,4,11,13,8,2,12,7,0,6,3] [] [] t188713 = true := by
  decide +kernel
def t188712 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t188712_ok : checkTreeNode 12 85 14 [1,4,11,0,8,2,12,7,0,6,3] [13] [] t188712 = true := by
  decide +kernel
def t188711 : CertTree := (.conflictDup 3 6 8 11)
theorem t188711_ok : checkTreeNode 12 85 14 [1,4,11,12,8,2,0,7,13,6,3] [] [] t188711 = true := by
  decide +kernel
def t188710 : CertTree := (.conflictDup 3 5 6 8)
theorem t188710_ok : checkTreeNode 12 85 14 [1,4,11,12,8,2,13,7,0,6,3] [] [] t188710 = true := by
  decide +kernel
def t188709 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188709_ok : checkTreeNode 12 85 14 [1,4,11,12,8,2,0,7,0,6,3] [13] [] t188709 = true := by
  decide +kernel
def t188708 : CertTree := (.conflictDup 2 4 8 10)
theorem t188708_ok : checkTreeNode 12 85 14 [1,4,11,8,10,2,0,7,13,6,3] [] [] t188708 = true := by
  decide +kernel
def t188707 : CertTree := (.conflictDup 3 6 6 8)
theorem t188707_ok : checkTreeNode 12 85 14 [1,4,11,8,10,2,13,7,0,6,3] [] [] t188707 = true := by
  decide +kernel
def t188706 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t188706_ok : checkTreeNode 12 85 14 [1,4,11,8,10,2,0,7,0,6,3] [13] [] t188706 = true := by
  decide +kernel
def t188705 : CertTree := (.conflictDup 4 7 7 10)
theorem t188705_ok : checkTreeNode 12 85 14 [1,4,0,7,13,2,10,11,8,6,3] [] [] t188705 = true := by
  decide +kernel
def t188704 : CertTree := (.conflictDup 1 3 8 11)
theorem t188704_ok : checkTreeNode 12 85 14 [1,4,13,7,0,2,10,11,8,6,3] [] [] t188704 = true := by
  decide +kernel
def t188703 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188703_ok : checkTreeNode 12 85 14 [1,4,0,7,0,2,10,11,8,6,3] [13] [] t188703 = true := by
  decide +kernel
def t188702 : CertTree := (.advance 8 10 t202419)
theorem t188702_ok : checkTreeNode 12 85 14 [1,4,0,7,11,2,10,0,8,6,3] [] [] t188702 = true := by
  dsimp only [t188702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202419_ok]
  decide +kernel
def t188701 : CertTree := (.conflictDup 0 4 6 8)
theorem t188701_ok : checkTreeNode 12 85 14 [1,4,11,7,0,2,10,13,8,6,3] [] [] t188701 = true := by
  decide +kernel
def t188700 : CertTree := (.conflictDup 1 3 4 6)
theorem t188700_ok : checkTreeNode 12 85 14 [1,4,11,7,13,2,10,0,8,6,3] [] [] t188700 = true := by
  decide +kernel
def t188699 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t188699_ok : checkTreeNode 12 85 14 [1,4,11,7,0,2,10,0,8,6,3] [13] [] t188699 = true := by
  decide +kernel
def t188698 : CertTree := (.conflictDup 3 6 6 8)
theorem t188698_ok : checkTreeNode 12 85 14 [1,4,0,7,12,2,8,13,11,6,3] [] [] t188698 = true := by
  decide +kernel
def t188697 : CertTree := (.conflictDup 2 4 8 11)
theorem t188697_ok : checkTreeNode 12 85 14 [1,4,13,7,12,2,8,0,11,6,3] [] [] t188697 = true := by
  decide +kernel
def t188696 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t188696_ok : checkTreeNode 12 85 14 [1,4,0,7,12,2,8,0,11,6,3] [13] [] t188696 = true := by
  decide +kernel
def t188695 : CertTree := (.conflictDup 4 7 7 9)
theorem t188695_ok : checkTreeNode 12 85 14 [1,4,0,7,8,2,13,11,12,6,3] [] [] t188695 = true := by
  decide +kernel
def t188694 : CertTree := (.conflictDup 0 3 8 10)
theorem t188694_ok : checkTreeNode 12 85 14 [1,4,13,7,8,2,0,11,12,6,3] [] [] t188694 = true := by
  decide +kernel
def t188693 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188693_ok : checkTreeNode 12 85 14 [1,4,0,7,8,2,0,11,12,6,3] [13] [] t188693 = true := by
  decide +kernel
def t188692 : CertTree := (.conflictDup 4 7 8 11)
theorem t188692_ok : checkTreeNode 12 85 14 [1,4,0,7,8,2,12,11,13,6,3] [] [] t188692 = true := by
  decide +kernel
def t188691 : CertTree := (.conflictDup 0 4 5 8)
theorem t188691_ok : checkTreeNode 12 85 14 [1,4,13,7,8,2,12,11,0,6,3] [] [] t188691 = true := by
  decide +kernel
def t188690 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188690_ok : checkTreeNode 12 85 14 [1,4,0,7,8,2,12,11,0,6,3] [13] [] t188690 = true := by
  decide +kernel
def t188689 : CertTree := (.branch false t202416 [(2,t202417),(8,t202418)])
theorem t188689_ok : checkTreeNode 12 85 14 [1,4,0,7,8,2,11,12,0,6,3] [] [] t188689 = true := by
  dsimp only [t188689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202416_ok,t202417_ok,t202418_ok]
  decide +kernel
def t161916 : CertTree := (.advance 8 10 t188728)
theorem t161916_ok : checkTreeNode 12 85 13 [1,4,0,11,0,2,8,12,7,6,3] [] [] t161916 = true := by
  dsimp only [t161916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188728_ok]
  decide +kernel
def t161915 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t161915_ok : checkTreeNode 12 85 13 [1,4,0,11,12,2,8,0,7,6,3] [] [] t161915 = true := by
  decide +kernel
def t161914 : CertTree := (.conflictDup 1 3 8 11)
theorem t161914_ok : checkTreeNode 12 85 13 [1,4,12,11,0,2,8,0,7,6,3] [] [] t161914 = true := by
  decide +kernel
def t161913 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161913_ok : checkTreeNode 12 85 13 [1,4,0,11,0,2,8,0,7,6,3] [12] [] t161913 = true := by
  decide +kernel
def t161912 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(2,p 0x1218c6)] [])
theorem t161912_ok : checkTreeNode 12 85 13 [1,4,0,0,8,2,12,11,7,6,3] [] [] t161912 = true := by
  decide +kernel
def t161911 : CertTree := (.advance 8 10 t188727)
theorem t161911_ok : checkTreeNode 12 85 13 [1,4,0,12,8,2,0,11,7,6,3] [] [] t161911 = true := by
  dsimp only [t161911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188727_ok]
  decide +kernel
def t161910 : CertTree := (.conflictDup 1 3 8 11)
theorem t161910_ok : checkTreeNode 12 85 13 [1,4,12,0,8,2,0,11,7,6,3] [] [] t161910 = true := by
  decide +kernel
def t161909 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161909_ok : checkTreeNode 12 85 13 [1,4,0,0,8,2,0,11,7,6,3] [12] [] t161909 = true := by
  decide +kernel
def t161908 : CertTree := (.conflictDup 3 5 7 9)
theorem t161908_ok : checkTreeNode 12 85 13 [1,4,0,11,8,2,0,12,7,6,3] [] [] t161908 = true := by
  decide +kernel
def t161907 : CertTree := (.dual 2 [(1,p 0x21080e18c4),(1,p 0x4210)] [])
theorem t161907_ok : checkTreeNode 12 85 13 [1,4,0,11,8,2,12,0,7,6,3] [] [] t161907 = true := by
  decide +kernel
def t161906 : CertTree := (.conflictDup 1 3 8 11)
theorem t161906_ok : checkTreeNode 12 85 13 [1,4,12,11,8,2,0,0,7,6,3] [] [] t161906 = true := by
  decide +kernel
def t161905 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t161905_ok : checkTreeNode 12 85 13 [1,4,0,11,8,2,0,0,7,6,3] [12] [] t161905 = true := by
  decide +kernel
def t161904 : CertTree := (.advance 8 10 t188726)
theorem t161904_ok : checkTreeNode 12 85 13 [1,4,0,8,0,2,10,11,7,6,3] [] [] t161904 = true := by
  dsimp only [t161904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188726_ok]
  decide +kernel
def t161903 : CertTree := (.conflictDup 4 7 8 11)
theorem t161903_ok : checkTreeNode 12 85 13 [1,4,0,0,11,2,8,7,12,6,3] [] [] t161903 = true := by
  decide +kernel
def t161902 : CertTree := (.advance 4 6 t188725)
theorem t161902_ok : checkTreeNode 12 85 13 [1,4,0,12,11,2,8,7,0,6,3] [] [] t161902 = true := by
  dsimp only [t161902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188725_ok]
  decide +kernel
def t161901 : CertTree := (.conflictDup 0 3 5 8)
theorem t161901_ok : checkTreeNode 12 85 13 [1,4,12,0,11,2,8,7,0,6,3] [] [] t161901 = true := by
  decide +kernel
def t161900 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t161900_ok : checkTreeNode 12 85 13 [1,4,0,0,11,2,8,7,0,6,3] [12] [] t161900 = true := by
  decide +kernel
def t161899 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t161899_ok : checkTreeNode 12 85 13 [1,4,0,11,0,2,8,7,12,6,3] [] [] t161899 = true := by
  decide +kernel
def t161898 : CertTree := (.branch false t188722 [(2,t188723),(8,t188724)])
theorem t161898_ok : checkTreeNode 12 85 13 [1,4,0,11,12,2,8,7,0,6,3] [] [] t161898 = true := by
  dsimp only [t161898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188722_ok,t188723_ok,t188724_ok]
  decide +kernel
def t161897 : CertTree := (.conflictDup 0 3 5 8)
theorem t161897_ok : checkTreeNode 12 85 13 [1,4,12,11,0,2,8,7,0,6,3] [] [] t161897 = true := by
  decide +kernel
def t161896 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161896_ok : checkTreeNode 12 85 13 [1,4,0,11,0,2,8,7,0,6,3] [12] [] t161896 = true := by
  decide +kernel
def t161895 : CertTree := (.dual 9999 [(3333,p 0xd1c318818c2)] [])
theorem t161895_ok : checkTreeNode 12 85 13 [1,4,0,0,8,2,12,7,11,6,3] [] [] t161895 = true := by
  decide +kernel
def t161894 : CertTree := (.conflictDup 3 5 8 11)
theorem t161894_ok : checkTreeNode 12 85 13 [1,4,0,12,8,2,0,7,11,6,3] [] [] t161894 = true := by
  decide +kernel
def t161893 : CertTree := (.conflictDup 0 3 8 10)
theorem t161893_ok : checkTreeNode 12 85 13 [1,4,12,0,8,2,0,7,11,6,3] [] [] t161893 = true := by
  decide +kernel
def t161892 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t161892_ok : checkTreeNode 12 85 13 [1,4,0,0,8,2,0,7,11,6,3] [12] [] t161892 = true := by
  decide +kernel
def t161891 : CertTree := (.conflictDup 4 7 8 11)
theorem t161891_ok : checkTreeNode 12 85 13 [1,4,0,0,8,2,11,7,12,6,3] [] [] t161891 = true := by
  decide +kernel
def t161890 : CertTree := (.conflictDup 3 5 5 8)
theorem t161890_ok : checkTreeNode 12 85 13 [1,4,0,12,8,2,11,7,0,6,3] [] [] t161890 = true := by
  decide +kernel
def t161889 : CertTree := (.advance 5 7 t188721)
theorem t161889_ok : checkTreeNode 12 85 13 [1,4,12,0,8,2,11,7,0,6,3] [] [] t161889 = true := by
  dsimp only [t161889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188721_ok]
  decide +kernel
def t161888 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t161888_ok : checkTreeNode 12 85 13 [1,4,0,0,8,2,11,7,0,6,3] [12] [] t161888 = true := by
  decide +kernel
def t161887 : CertTree := (.conflictDup 3 6 8 11)
theorem t161887_ok : checkTreeNode 12 85 13 [1,4,0,11,8,2,0,7,12,6,3] [] [] t161887 = true := by
  decide +kernel
def t161886 : CertTree := (.conflictDup 3 5 6 8)
theorem t161886_ok : checkTreeNode 12 85 13 [1,4,0,11,8,2,12,7,0,6,3] [] [] t161886 = true := by
  decide +kernel
def t161885 : CertTree := (.branch false t188718 [(6,t188719),(8,t188720)])
theorem t161885_ok : checkTreeNode 12 85 13 [1,4,12,11,8,2,0,7,0,6,3] [] [] t161885 = true := by
  dsimp only [t161885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188718_ok,t188719_ok,t188720_ok]
  decide +kernel
def t161884 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161884_ok : checkTreeNode 12 85 13 [1,4,0,11,8,2,0,7,0,6,3] [12] [] t161884 = true := by
  decide +kernel
def t161883 : CertTree := (.branch false t188715 [(3,t188716),(6,t188717)])
theorem t161883_ok : checkTreeNode 12 85 13 [1,4,11,0,8,2,0,7,12,6,3] [] [] t161883 = true := by
  dsimp only [t161883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188715_ok,t188716_ok,t188717_ok]
  decide +kernel
def t161882 : CertTree := (.branch false t188712 [(3,t188713),(8,t188714)])
theorem t161882_ok : checkTreeNode 12 85 13 [1,4,11,0,8,2,12,7,0,6,3] [] [] t161882 = true := by
  dsimp only [t161882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188712_ok,t188713_ok,t188714_ok]
  decide +kernel
def t161881 : CertTree := (.branch false t188709 [(6,t188710),(8,t188711)])
theorem t161881_ok : checkTreeNode 12 85 13 [1,4,11,12,8,2,0,7,0,6,3] [] [] t161881 = true := by
  dsimp only [t161881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188709_ok,t188710_ok,t188711_ok]
  decide +kernel
def t161880 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161880_ok : checkTreeNode 12 85 13 [1,4,11,0,8,2,0,7,0,6,3] [12] [] t161880 = true := by
  decide +kernel
def t161879 : CertTree := (.conflictDup 3 5 5 8)
theorem t161879_ok : checkTreeNode 12 85 13 [1,4,0,8,12,2,11,7,10,6,3] [] [] t161879 = true := by
  decide +kernel
def t161878 : CertTree := (.conflictDup 1 3 8 10)
theorem t161878_ok : checkTreeNode 12 85 13 [1,4,12,8,0,2,11,7,10,6,3] [] [] t161878 = true := by
  decide +kernel
def t161877 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t161877_ok : checkTreeNode 12 85 13 [1,4,0,8,0,2,11,7,10,6,3] [12] [] t161877 = true := by
  decide +kernel
def t161876 : CertTree := (.branch false t188706 [(6,t188707),(8,t188708)])
theorem t161876_ok : checkTreeNode 12 85 13 [1,4,11,8,10,2,0,7,0,6,3] [] [] t161876 = true := by
  dsimp only [t161876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188706_ok,t188707_ok,t188708_ok]
  decide +kernel
def t161875 : CertTree := (.conflictDup 3 6 8 11)
theorem t161875_ok : checkTreeNode 12 85 13 [1,4,10,8,11,2,0,7,12,6,3] [] [] t161875 = true := by
  decide +kernel
def t161874 : CertTree := (.conflictDup 3 5 6 8)
theorem t161874_ok : checkTreeNode 12 85 13 [1,4,10,8,11,2,12,7,0,6,3] [] [] t161874 = true := by
  decide +kernel
def t161873 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t161873_ok : checkTreeNode 12 85 13 [1,4,10,8,11,2,0,7,0,6,3] [12] [] t161873 = true := by
  decide +kernel
def t161872 : CertTree := (.conflictDup 4 6 8 10)
theorem t161872_ok : checkTreeNode 12 85 13 [1,4,0,7,12,2,11,10,8,6,3] [] [] t161872 = true := by
  decide +kernel
def t161871 : CertTree := (.conflictDup 0 3 8 11)
theorem t161871_ok : checkTreeNode 12 85 13 [1,4,12,7,0,2,11,10,8,6,3] [] [] t161871 = true := by
  decide +kernel
def t161870 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t161870_ok : checkTreeNode 12 85 13 [1,4,0,7,0,2,11,10,8,6,3] [12] [] t161870 = true := by
  decide +kernel
def t161869 : CertTree := (.branch false t188703 [(2,t188704),(4,t188705)])
theorem t161869_ok : checkTreeNode 12 85 13 [1,4,0,7,0,2,10,11,8,6,3] [] [] t161869 = true := by
  dsimp only [t161869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188703_ok,t188704_ok,t188705_ok]
  decide +kernel
def t161868 : CertTree := (.advance 4 6 t188702)
theorem t161868_ok : checkTreeNode 12 85 13 [1,4,0,7,11,2,10,0,8,6,3] [] [] t161868 = true := by
  dsimp only [t161868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188702_ok]
  decide +kernel
def t161867 : CertTree := (.branch false t188699 [(4,t188700),(7,t188701)])
theorem t161867_ok : checkTreeNode 12 85 13 [1,4,11,7,0,2,10,0,8,6,3] [] [] t161867 = true := by
  dsimp only [t161867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188699_ok,t188700_ok,t188701_ok]
  decide +kernel
def t161866 : CertTree := (.conflictDup 6 8 8 11)
theorem t161866_ok : checkTreeNode 12 85 13 [1,4,0,7,0,2,8,12,11,6,3] [] [] t161866 = true := by
  decide +kernel
def t161865 : CertTree := (.branch false t188696 [(2,t188697),(7,t188698)])
theorem t161865_ok : checkTreeNode 12 85 13 [1,4,0,7,12,2,8,0,11,6,3] [] [] t161865 = true := by
  dsimp only [t161865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188696_ok,t188697_ok,t188698_ok]
  decide +kernel
def t161864 : CertTree := (.conflictDup 0 3 8 10)
theorem t161864_ok : checkTreeNode 12 85 13 [1,4,12,7,0,2,8,0,11,6,3] [] [] t161864 = true := by
  decide +kernel
def t161863 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161863_ok : checkTreeNode 12 85 13 [1,4,0,7,0,2,8,0,11,6,3] [12] [] t161863 = true := by
  decide +kernel
def t161862 : CertTree := (.conflictDup 5 8 8 11)
theorem t161862_ok : checkTreeNode 12 85 13 [1,4,0,7,0,2,8,11,12,6,3] [] [] t161862 = true := by
  decide +kernel
def t161861 : CertTree := (.conflictDup 3 5 6 8)
theorem t161861_ok : checkTreeNode 12 85 13 [1,4,0,7,12,2,8,11,0,6,3] [] [] t161861 = true := by
  decide +kernel
def t161860 : CertTree := (.conflictDup 2 4 6 8)
theorem t161860_ok : checkTreeNode 12 85 13 [1,4,12,7,0,2,8,11,0,6,3] [] [] t161860 = true := by
  decide +kernel
def t161859 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161859_ok : checkTreeNode 12 85 13 [1,4,0,7,0,2,8,11,0,6,3] [12] [] t161859 = true := by
  decide +kernel
def t161858 : CertTree := (.conflictDup 4 7 8 11)
theorem t161858_ok : checkTreeNode 12 85 13 [1,4,0,7,11,2,8,0,12,6,3] [] [] t161858 = true := by
  decide +kernel
def t161857 : CertTree := (.conflictDup 3 6 6 8)
theorem t161857_ok : checkTreeNode 12 85 13 [1,4,0,7,11,2,8,12,0,6,3] [] [] t161857 = true := by
  decide +kernel
def t161856 : CertTree := (.dual 9999 [(3333,p 0xba2420e)] [])
theorem t161856_ok : checkTreeNode 12 85 13 [1,4,12,7,11,2,8,0,0,6,3] [] [] t161856 = true := by
  decide +kernel
def t161855 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t161855_ok : checkTreeNode 12 85 13 [1,4,0,7,11,2,8,0,0,6,3] [12] [] t161855 = true := by
  decide +kernel
def t161854 : CertTree := (.conflictDup 2 4 8 10)
theorem t161854_ok : checkTreeNode 12 85 13 [1,4,11,7,0,2,8,0,12,6,3] [] [] t161854 = true := by
  decide +kernel
def t161853 : CertTree := (.conflictDup 1 4 5 8)
theorem t161853_ok : checkTreeNode 12 85 13 [1,4,11,7,0,2,8,12,0,6,3] [] [] t161853 = true := by
  decide +kernel
def t161852 : CertTree := (.conflictDup 1 4 4 7)
theorem t161852_ok : checkTreeNode 12 85 13 [1,4,11,7,12,2,8,0,0,6,3] [] [] t161852 = true := by
  decide +kernel
def t161851 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t161851_ok : checkTreeNode 12 85 13 [1,4,11,7,0,2,8,0,0,6,3] [12] [] t161851 = true := by
  decide +kernel
def t161850 : CertTree := (.branch false t188693 [(2,t188694),(6,t188695)])
theorem t161850_ok : checkTreeNode 12 85 13 [1,4,0,7,8,2,0,11,12,6,3] [] [] t161850 = true := by
  dsimp only [t161850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188693_ok,t188694_ok,t188695_ok]
  decide +kernel
def t161849 : CertTree := (.branch false t188690 [(2,t188691),(8,t188692)])
theorem t161849_ok : checkTreeNode 12 85 13 [1,4,0,7,8,2,12,11,0,6,3] [] [] t161849 = true := by
  dsimp only [t161849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188690_ok,t188691_ok,t188692_ok]
  decide +kernel
def t161848 : CertTree := (.conflictDup 0 3 3 6)
theorem t161848_ok : checkTreeNode 12 85 13 [1,4,12,7,8,2,0,11,0,6,3] [] [] t161848 = true := by
  decide +kernel
def t161847 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161847_ok : checkTreeNode 12 85 13 [1,4,0,7,8,2,0,11,0,6,3] [12] [] t161847 = true := by
  decide +kernel
def t161846 : CertTree := (.conflictDup 4 7 8 11)
theorem t161846_ok : checkTreeNode 12 85 13 [1,4,0,7,8,2,11,0,12,6,3] [] [] t161846 = true := by
  decide +kernel
def t161845 : CertTree := (.advance 5 7 t188689)
theorem t161845_ok : checkTreeNode 12 85 13 [1,4,0,7,8,2,11,12,0,6,3] [] [] t161845 = true := by
  dsimp only [t161845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188689_ok]
  decide +kernel
def t161844 : CertTree := (.conflictDup 0 3 3 6)
theorem t161844_ok : checkTreeNode 12 85 13 [1,4,12,7,8,2,11,0,0,6,3] [] [] t161844 = true := by
  decide +kernel
def t161843 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t161843_ok : checkTreeNode 12 85 13 [1,4,0,7,8,2,11,0,0,6,3] [12] [] t161843 = true := by
  decide +kernel
def t123871 : CertTree := (.conflictDup 5 7 8 10)
theorem t123871_ok : checkTreeNode 12 85 12 [1,4,0,0,10,2,11,8,7,6,3] [] [] t123871 = true := by
  decide +kernel
def t123870 : CertTree := (.conflictDup 3 5 7 10)
theorem t123870_ok : checkTreeNode 12 85 12 [1,4,0,11,10,2,0,8,7,6,3] [] [] t123870 = true := by
  decide +kernel
def t123869 : CertTree := (.conflictDup 0 3 8 11)
theorem t123869_ok : checkTreeNode 12 85 12 [1,4,11,0,10,2,0,8,7,6,3] [] [] t123869 = true := by
  decide +kernel
def t123868 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123868_ok : checkTreeNode 12 85 12 [1,4,0,0,10,2,0,8,7,6,3] [11] [] t123868 = true := by
  decide +kernel
def t123867 : CertTree := (.conflictDup 5 7 8 10)
theorem t123867_ok : checkTreeNode 12 85 12 [1,4,0,10,0,2,11,8,7,6,3] [] [] t123867 = true := by
  decide +kernel
def t123866 : CertTree := (.conflictDup 4 6 8 10)
theorem t123866_ok : checkTreeNode 12 85 12 [1,4,0,10,11,2,0,8,7,6,3] [] [] t123866 = true := by
  decide +kernel
def t123865 : CertTree := (.conflictDup 0 3 8 11)
theorem t123865_ok : checkTreeNode 12 85 12 [1,4,11,10,0,2,0,8,7,6,3] [] [] t123865 = true := by
  decide +kernel
def t123864 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123864_ok : checkTreeNode 12 85 12 [1,4,0,10,0,2,0,8,7,6,3] [11] [] t123864 = true := by
  decide +kernel
def t123863 : CertTree := (.dual 10000 [(741,p 0x44f24418820c2),(740,p 0x3cd24418820c2),(371,p 0x3c91c318818c2)] [])
theorem t123863_ok : checkTreeNode 12 85 12 [1,4,0,0,0,2,8,11,7,6,3] [] [] t123863 = true := by
  decide +kernel
def t123862 : CertTree := (.conflictDup 4 6 8 10)
theorem t123862_ok : checkTreeNode 12 85 12 [1,4,0,0,11,2,8,0,7,6,3] [] [] t123862 = true := by
  decide +kernel
def t123861 : CertTree := (.branch false t161913 [(2,t161914),(4,t161915),(7,t161916)])
theorem t123861_ok : checkTreeNode 12 85 12 [1,4,0,11,0,2,8,0,7,6,3] [] [] t123861 = true := by
  dsimp only [t123861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161913_ok,t161914_ok,t161915_ok,t161916_ok]
  decide +kernel
def t123860 : CertTree := (.conflictDup 0 3 8 11)
theorem t123860_ok : checkTreeNode 12 85 12 [1,4,11,0,0,2,8,0,7,6,3] [] [] t123860 = true := by
  decide +kernel
def t123859 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t123859_ok : checkTreeNode 12 85 12 [1,4,0,0,0,2,8,0,7,6,3] [11] [] t123859 = true := by
  decide +kernel
def t123858 : CertTree := (.branch false t161909 [(2,t161910),(3,t161911),(6,t161912)])
theorem t123858_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,0,11,7,6,3] [] [] t123858 = true := by
  dsimp only [t123858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161909_ok,t161910_ok,t161911_ok,t161912_ok]
  decide +kernel
def t123857 : CertTree := (.conflictDup 5 7 8 10)
theorem t123857_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,11,0,7,6,3] [] [] t123857 = true := by
  decide +kernel
def t123856 : CertTree := (.branch false t161905 [(2,t161906),(6,t161907),(7,t161908)])
theorem t123856_ok : checkTreeNode 12 85 12 [1,4,0,11,8,2,0,0,7,6,3] [] [] t123856 = true := by
  dsimp only [t123856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161905_ok,t161906_ok,t161907_ok,t161908_ok]
  decide +kernel
def t123855 : CertTree := (.conflictDup 0 3 8 11)
theorem t123855_ok : checkTreeNode 12 85 12 [1,4,11,0,8,2,0,0,7,6,3] [] [] t123855 = true := by
  decide +kernel
def t123854 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t123854_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,0,0,7,6,3] [11] [] t123854 = true := by
  decide +kernel
def t123853 : CertTree := (.conflictDup 5 7 8 10)
theorem t123853_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,11,10,7,6,3] [] [] t123853 = true := by
  decide +kernel
def t123852 : CertTree := (.conflictDup 4 6 8 10)
theorem t123852_ok : checkTreeNode 12 85 12 [1,4,0,8,11,2,0,10,7,6,3] [] [] t123852 = true := by
  decide +kernel
def t123851 : CertTree := (.conflictDup 0 3 8 11)
theorem t123851_ok : checkTreeNode 12 85 12 [1,4,11,8,0,2,0,10,7,6,3] [] [] t123851 = true := by
  decide +kernel
def t123850 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123850_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,0,10,7,6,3] [11] [] t123850 = true := by
  decide +kernel
def t123849 : CertTree := (.advance 5 7 t161904)
theorem t123849_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,10,11,7,6,3] [] [] t123849 = true := by
  dsimp only [t123849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161904_ok]
  decide +kernel
def t123848 : CertTree := (.conflictDup 4 6 8 10)
theorem t123848_ok : checkTreeNode 12 85 12 [1,4,0,8,11,2,10,0,7,6,3] [] [] t123848 = true := by
  decide +kernel
def t123847 : CertTree := (.conflictDup 0 3 8 11)
theorem t123847_ok : checkTreeNode 12 85 12 [1,4,11,8,0,2,10,0,7,6,3] [] [] t123847 = true := by
  decide +kernel
def t123846 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123846_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,10,0,7,6,3] [11] [] t123846 = true := by
  decide +kernel
def t123845 : CertTree := (.conflictDup 3 5 7 9)
theorem t123845_ok : checkTreeNode 12 85 12 [1,4,0,8,10,2,0,11,7,6,3] [] [] t123845 = true := by
  decide +kernel
def t123844 : CertTree := (.conflictDup 5 7 8 10)
theorem t123844_ok : checkTreeNode 12 85 12 [1,4,0,8,10,2,11,0,7,6,3] [] [] t123844 = true := by
  decide +kernel
def t123843 : CertTree := (.conflictDup 0 3 8 11)
theorem t123843_ok : checkTreeNode 12 85 12 [1,4,11,8,10,2,0,0,7,6,3] [] [] t123843 = true := by
  decide +kernel
def t123842 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t123842_ok : checkTreeNode 12 85 12 [1,4,0,8,10,2,0,0,7,6,3] [11] [] t123842 = true := by
  decide +kernel
def t123841 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t123841_ok : checkTreeNode 12 85 12 [1,4,0,0,10,2,11,7,8,6,3] [] [] t123841 = true := by
  decide +kernel
def t123840 : CertTree := (.conflictDup 3 5 7 10)
theorem t123840_ok : checkTreeNode 12 85 12 [1,4,0,11,10,2,0,7,8,6,3] [] [] t123840 = true := by
  decide +kernel
def t123839 : CertTree := (.conflictDup 1 3 7 9)
theorem t123839_ok : checkTreeNode 12 85 12 [1,4,11,0,10,2,0,7,8,6,3] [] [] t123839 = true := by
  decide +kernel
def t123838 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123838_ok : checkTreeNode 12 85 12 [1,4,0,0,10,2,0,7,8,6,3] [11] [] t123838 = true := by
  decide +kernel
def t123837 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t123837_ok : checkTreeNode 12 85 12 [1,4,0,10,0,2,11,7,8,6,3] [] [] t123837 = true := by
  decide +kernel
def t123836 : CertTree := (.conflictDup 3 5 7 10)
theorem t123836_ok : checkTreeNode 12 85 12 [1,4,0,10,11,2,0,7,8,6,3] [] [] t123836 = true := by
  decide +kernel
def t123835 : CertTree := (.conflictDup 2 4 7 10)
theorem t123835_ok : checkTreeNode 12 85 12 [1,4,11,10,0,2,0,7,8,6,3] [] [] t123835 = true := by
  decide +kernel
def t123834 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123834_ok : checkTreeNode 12 85 12 [1,4,0,10,0,2,0,7,8,6,3] [11] [] t123834 = true := by
  decide +kernel
def t123833 : CertTree := (.conflictDup 5 8 8 10)
theorem t123833_ok : checkTreeNode 12 85 12 [1,4,0,0,0,2,8,7,11,6,3] [] [] t123833 = true := by
  decide +kernel
def t123832 : CertTree := (.branch false t161900 [(2,t161901),(3,t161902),(8,t161903)])
theorem t123832_ok : checkTreeNode 12 85 12 [1,4,0,0,11,2,8,7,0,6,3] [] [] t123832 = true := by
  dsimp only [t123832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161900_ok,t161901_ok,t161902_ok,t161903_ok]
  decide +kernel
def t123831 : CertTree := (.branch false t161896 [(2,t161897),(4,t161898),(8,t161899)])
theorem t123831_ok : checkTreeNode 12 85 12 [1,4,0,11,0,2,8,7,0,6,3] [] [] t123831 = true := by
  dsimp only [t123831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161896_ok,t161897_ok,t161898_ok,t161899_ok]
  decide +kernel
def t123830 : CertTree := (.conflictDup 1 3 6 8)
theorem t123830_ok : checkTreeNode 12 85 12 [1,4,11,0,0,2,8,7,0,6,3] [] [] t123830 = true := by
  decide +kernel
def t123829 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t123829_ok : checkTreeNode 12 85 12 [1,4,0,0,0,2,8,7,0,6,3] [11] [] t123829 = true := by
  decide +kernel
def t123828 : CertTree := (.branch false t161892 [(2,t161893),(3,t161894),(6,t161895)])
theorem t123828_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,0,7,11,6,3] [] [] t123828 = true := by
  dsimp only [t123828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161892_ok,t161893_ok,t161894_ok,t161895_ok]
  decide +kernel
def t123827 : CertTree := (.branch false t161888 [(2,t161889),(3,t161890),(8,t161891)])
theorem t123827_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,11,7,0,6,3] [] [] t123827 = true := by
  dsimp only [t123827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161888_ok,t161889_ok,t161890_ok,t161891_ok]
  decide +kernel
def t123826 : CertTree := (.branch false t161884 [(2,t161885),(6,t161886),(8,t161887)])
theorem t123826_ok : checkTreeNode 12 85 12 [1,4,0,11,8,2,0,7,0,6,3] [] [] t123826 = true := by
  dsimp only [t123826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161884_ok,t161885_ok,t161886_ok,t161887_ok]
  decide +kernel
def t123825 : CertTree := (.branch false t161880 [(3,t161881),(6,t161882),(8,t161883)])
theorem t123825_ok : checkTreeNode 12 85 12 [1,4,11,0,8,2,0,7,0,6,3] [] [] t123825 = true := by
  dsimp only [t123825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161880_ok,t161881_ok,t161882_ok,t161883_ok]
  decide +kernel
def t123824 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t123824_ok : checkTreeNode 12 85 12 [1,4,0,0,8,2,0,7,0,6,3] [11] [] t123824 = true := by
  decide +kernel
def t123823 : CertTree := (.branch false t161877 [(2,t161878),(4,t161879)])
theorem t123823_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,11,7,10,6,3] [] [] t123823 = true := by
  dsimp only [t123823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161877_ok,t161878_ok,t161879_ok]
  decide +kernel
def t123822 : CertTree := (.conflictDup 3 5 8 11)
theorem t123822_ok : checkTreeNode 12 85 12 [1,4,0,8,11,2,0,7,10,6,3] [] [] t123822 = true := by
  decide +kernel
def t123821 : CertTree := (.conflictDup 2 4 8 11)
theorem t123821_ok : checkTreeNode 12 85 12 [1,4,11,8,0,2,0,7,10,6,3] [] [] t123821 = true := by
  decide +kernel
def t123820 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123820_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,0,7,10,6,3] [11] [] t123820 = true := by
  decide +kernel
def t123819 : CertTree := (.conflictDup 6 8 8 10)
theorem t123819_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,10,7,11,6,3] [] [] t123819 = true := by
  decide +kernel
def t123818 : CertTree := (.conflictDup 3 5 5 8)
theorem t123818_ok : checkTreeNode 12 85 12 [1,4,0,8,11,2,10,7,0,6,3] [] [] t123818 = true := by
  decide +kernel
def t123817 : CertTree := (.conflictDup 2 4 5 8)
theorem t123817_ok : checkTreeNode 12 85 12 [1,4,11,8,0,2,10,7,0,6,3] [] [] t123817 = true := by
  decide +kernel
def t123816 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123816_ok : checkTreeNode 12 85 12 [1,4,0,8,0,2,10,7,0,6,3] [11] [] t123816 = true := by
  decide +kernel
def t123815 : CertTree := (.conflictDup 3 6 8 11)
theorem t123815_ok : checkTreeNode 12 85 12 [1,4,0,8,10,2,0,7,11,6,3] [] [] t123815 = true := by
  decide +kernel
def t123814 : CertTree := (.conflictDup 3 5 6 8)
theorem t123814_ok : checkTreeNode 12 85 12 [1,4,0,8,10,2,11,7,0,6,3] [] [] t123814 = true := by
  decide +kernel
def t123813 : CertTree := (.advance 4 6 t161876)
theorem t123813_ok : checkTreeNode 12 85 12 [1,4,11,8,10,2,0,7,0,6,3] [] [] t123813 = true := by
  dsimp only [t123813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161876_ok]
  decide +kernel
def t123812 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123812_ok : checkTreeNode 12 85 12 [1,4,0,8,10,2,0,7,0,6,3] [11] [] t123812 = true := by
  decide +kernel
def t123811 : CertTree := (.conflictDup 2 4 7 9)
theorem t123811_ok : checkTreeNode 12 85 12 [1,4,10,8,0,2,0,7,11,6,3] [] [] t123811 = true := by
  decide +kernel
def t123810 : CertTree := (.conflictDup 2 4 6 8)
theorem t123810_ok : checkTreeNode 12 85 12 [1,4,10,8,0,2,11,7,0,6,3] [] [] t123810 = true := by
  decide +kernel
def t123809 : CertTree := (.branch false t161873 [(6,t161874),(8,t161875)])
theorem t123809_ok : checkTreeNode 12 85 12 [1,4,10,8,11,2,0,7,0,6,3] [] [] t123809 = true := by
  dsimp only [t123809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161873_ok,t161874_ok,t161875_ok]
  decide +kernel
def t123808 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123808_ok : checkTreeNode 12 85 12 [1,4,10,8,0,2,0,7,0,6,3] [11] [] t123808 = true := by
  decide +kernel
def t123807 : CertTree := (.conflictDup 2 4 7 9)
theorem t123807_ok : checkTreeNode 12 85 12 [1,4,8,10,0,2,0,7,11,6,3] [] [] t123807 = true := by
  decide +kernel
def t123806 : CertTree := (.conflictDup 2 4 6 8)
theorem t123806_ok : checkTreeNode 12 85 12 [1,4,8,10,0,2,11,7,0,6,3] [] [] t123806 = true := by
  decide +kernel
def t123805 : CertTree := (.conflictDup 0 3 4 6)
theorem t123805_ok : checkTreeNode 12 85 12 [1,4,8,10,11,2,0,7,0,6,3] [] [] t123805 = true := by
  decide +kernel
def t123804 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t123804_ok : checkTreeNode 12 85 12 [1,4,8,10,0,2,0,7,0,6,3] [11] [] t123804 = true := by
  decide +kernel
def t123803 : CertTree := (.branch false t161870 [(2,t161871),(4,t161872)])
theorem t123803_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,11,10,8,6,3] [] [] t123803 = true := by
  dsimp only [t123803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161870_ok,t161871_ok,t161872_ok]
  decide +kernel
def t123802 : CertTree := (.conflictDup 3 5 7 9)
theorem t123802_ok : checkTreeNode 12 85 12 [1,4,0,7,11,2,0,10,8,6,3] [] [] t123802 = true := by
  decide +kernel
def t123801 : CertTree := (.conflictDup 2 4 7 9)
theorem t123801_ok : checkTreeNode 12 85 12 [1,4,11,7,0,2,0,10,8,6,3] [] [] t123801 = true := by
  decide +kernel
def t123800 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123800_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,0,10,8,6,3] [11] [] t123800 = true := by
  decide +kernel
def t123799 : CertTree := (.advance 5 7 t161869)
theorem t123799_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,10,11,8,6,3] [] [] t123799 = true := by
  dsimp only [t123799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161869_ok]
  decide +kernel
def t123798 : CertTree := (.advance 5 7 t161868)
theorem t123798_ok : checkTreeNode 12 85 12 [1,4,0,7,11,2,10,0,8,6,3] [] [] t123798 = true := by
  dsimp only [t123798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161868_ok]
  decide +kernel
def t123797 : CertTree := (.advance 5 7 t161867)
theorem t123797_ok : checkTreeNode 12 85 12 [1,4,11,7,0,2,10,0,8,6,3] [] [] t123797 = true := by
  dsimp only [t123797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161867_ok]
  decide +kernel
def t123796 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123796_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,10,0,8,6,3] [11] [] t123796 = true := by
  decide +kernel
def t123795 : CertTree := (.conflictDup 6 8 8 11)
theorem t123795_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,11,8,10,6,3] [] [] t123795 = true := by
  decide +kernel
def t123794 : CertTree := (.conflictDup 3 5 7 9)
theorem t123794_ok : checkTreeNode 12 85 12 [1,4,0,7,11,2,0,8,10,6,3] [] [] t123794 = true := by
  decide +kernel
def t123793 : CertTree := (.conflictDup 0 3 8 10)
theorem t123793_ok : checkTreeNode 12 85 12 [1,4,11,7,0,2,0,8,10,6,3] [] [] t123793 = true := by
  decide +kernel
def t123792 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123792_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,0,8,10,6,3] [11] [] t123792 = true := by
  decide +kernel
def t123791 : CertTree := (.conflictDup 5 8 8 11)
theorem t123791_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,10,8,11,6,3] [] [] t123791 = true := by
  decide +kernel
def t123790 : CertTree := (.conflictDup 3 5 6 8)
theorem t123790_ok : checkTreeNode 12 85 12 [1,4,0,7,11,2,10,8,0,6,3] [] [] t123790 = true := by
  decide +kernel
def t123789 : CertTree := (.conflictDup 2 4 6 8)
theorem t123789_ok : checkTreeNode 12 85 12 [1,4,11,7,0,2,10,8,0,6,3] [] [] t123789 = true := by
  decide +kernel
def t123788 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123788_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,10,8,0,6,3] [11] [] t123788 = true := by
  decide +kernel
def t123787 : CertTree := (.conflictDup 3 5 8 10)
theorem t123787_ok : checkTreeNode 12 85 12 [1,4,0,7,10,2,0,8,11,6,3] [] [] t123787 = true := by
  decide +kernel
def t123786 : CertTree := (.conflictDup 3 6 6 8)
theorem t123786_ok : checkTreeNode 12 85 12 [1,4,0,7,10,2,11,8,0,6,3] [] [] t123786 = true := by
  decide +kernel
def t123785 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t123785_ok : checkTreeNode 12 85 12 [1,4,11,7,10,2,0,8,0,6,3] [] [] t123785 = true := by
  decide +kernel
def t123784 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123784_ok : checkTreeNode 12 85 12 [1,4,0,7,10,2,0,8,0,6,3] [11] [] t123784 = true := by
  decide +kernel
def t123783 : CertTree := (.branch false t161863 [(2,t161864),(4,t161865),(7,t161866)])
theorem t123783_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,8,0,11,6,3] [] [] t123783 = true := by
  dsimp only [t123783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161863_ok,t161864_ok,t161865_ok,t161866_ok]
  decide +kernel
def t123782 : CertTree := (.branch false t161859 [(2,t161860),(4,t161861),(8,t161862)])
theorem t123782_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,8,11,0,6,3] [] [] t123782 = true := by
  dsimp only [t123782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161859_ok,t161860_ok,t161861_ok,t161862_ok]
  decide +kernel
def t123781 : CertTree := (.branch false t161855 [(2,t161856),(7,t161857),(8,t161858)])
theorem t123781_ok : checkTreeNode 12 85 12 [1,4,0,7,11,2,8,0,0,6,3] [] [] t123781 = true := by
  dsimp only [t123781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161855_ok,t161856_ok,t161857_ok,t161858_ok]
  decide +kernel
def t123780 : CertTree := (.branch false t161851 [(4,t161852),(7,t161853),(8,t161854)])
theorem t123780_ok : checkTreeNode 12 85 12 [1,4,11,7,0,2,8,0,0,6,3] [] [] t123780 = true := by
  dsimp only [t123780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161851_ok,t161852_ok,t161853_ok,t161854_ok]
  decide +kernel
def t123779 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123779_ok : checkTreeNode 12 85 12 [1,4,0,7,0,2,8,0,0,6,3] [11] [] t123779 = true := by
  decide +kernel
def t123778 : CertTree := (.conflictDup 3 6 8 10)
theorem t123778_ok : checkTreeNode 12 85 12 [1,4,0,7,8,2,0,0,11,6,3] [] [] t123778 = true := by
  decide +kernel
def t123777 : CertTree := (.branch false t161847 [(2,t161848),(6,t161849),(8,t161850)])
theorem t123777_ok : checkTreeNode 12 85 12 [1,4,0,7,8,2,0,11,0,6,3] [] [] t123777 = true := by
  dsimp only [t123777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161847_ok,t161848_ok,t161849_ok,t161850_ok]
  decide +kernel
def t123776 : CertTree := (.branch false t161843 [(2,t161844),(7,t161845),(8,t161846)])
theorem t123776_ok : checkTreeNode 12 85 12 [1,4,0,7,8,2,11,0,0,6,3] [] [] t123776 = true := by
  dsimp only [t123776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161843_ok,t161844_ok,t161845_ok,t161846_ok]
  decide +kernel
def t123775 : CertTree := (.conflictDup 1 3 3 5)
theorem t123775_ok : checkTreeNode 12 85 12 [1,4,11,7,8,2,0,0,0,6,3] [] [] t123775 = true := by
  decide +kernel
def t123774 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t123774_ok : checkTreeNode 12 85 12 [1,4,0,7,8,2,0,0,0,6,3] [11] [] t123774 = true := by
  decide +kernel
def t86782 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t86782_ok : checkTreeNode 12 85 11 [1,4,0,0,0,2,10,8,7,6,3] [] [] t86782 = true := by
  decide +kernel
def t86781 : CertTree := (.branch false t123868 [(2,t123869),(3,t123870),(6,t123871)])
theorem t86781_ok : checkTreeNode 12 85 11 [1,4,0,0,10,2,0,8,7,6,3] [] [] t86781 = true := by
  dsimp only [t86781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123868_ok,t123869_ok,t123870_ok,t123871_ok]
  decide +kernel
def t86780 : CertTree := (.branch false t123864 [(2,t123865),(4,t123866),(6,t123867)])
theorem t86780_ok : checkTreeNode 12 85 11 [1,4,0,10,0,2,0,8,7,6,3] [] [] t86780 = true := by
  dsimp only [t86780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123864_ok,t123865_ok,t123866_ok,t123867_ok]
  decide +kernel
def t86779 : CertTree := (.conflictDup 0 3 7 9)
theorem t86779_ok : checkTreeNode 12 85 11 [1,4,10,0,0,2,0,8,7,6,3] [] [] t86779 = true := by
  decide +kernel
def t86778 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t86778_ok : checkTreeNode 12 85 11 [1,4,0,0,0,2,0,8,7,6,3] [10] [] t86778 = true := by
  decide +kernel
def t86777 : CertTree := (.branch false t123859 [(2,t123860),(3,t123861),(4,t123862),(7,t123863)])
theorem t86777_ok : checkTreeNode 12 85 11 [1,4,0,0,0,2,8,0,7,6,3] [] [] t86777 = true := by
  dsimp only [t86777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123859_ok,t123860_ok,t123861_ok,t123862_ok,t123863_ok]
  decide +kernel
def t86776 : CertTree := (.branch false t123854 [(2,t123855),(3,t123856),(6,t123857),(7,t123858)])
theorem t86776_ok : checkTreeNode 12 85 11 [1,4,0,0,8,2,0,0,7,6,3] [] [] t86776 = true := by
  dsimp only [t86776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123854_ok,t123855_ok,t123856_ok,t123857_ok,t123858_ok]
  decide +kernel
def t86775 : CertTree := (.branch false t123850 [(2,t123851),(4,t123852),(6,t123853)])
theorem t86775_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,0,10,7,6,3] [] [] t86775 = true := by
  dsimp only [t86775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123850_ok,t123851_ok,t123852_ok,t123853_ok]
  decide +kernel
def t86774 : CertTree := (.branch false t123846 [(2,t123847),(4,t123848),(7,t123849)])
theorem t86774_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,10,0,7,6,3] [] [] t86774 = true := by
  dsimp only [t86774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123846_ok,t123847_ok,t123848_ok,t123849_ok]
  decide +kernel
def t86773 : CertTree := (.branch false t123842 [(2,t123843),(6,t123844),(7,t123845)])
theorem t86773_ok : checkTreeNode 12 85 11 [1,4,0,8,10,2,0,0,7,6,3] [] [] t86773 = true := by
  dsimp only [t86773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123842_ok,t123843_ok,t123844_ok,t123845_ok]
  decide +kernel
def t86772 : CertTree := (.dual 10001 [(1667,p 0x55120e61a3148),(1666,p 0x113c7398314a)] [])
theorem t86772_ok : checkTreeNode 12 85 11 [1,4,10,8,0,2,0,0,7,6,3] [] [] t86772 = true := by
  decide +kernel
def t86771 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t86771_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,0,0,7,6,3] [10] [] t86771 = true := by
  decide +kernel
def t86770 : CertTree := (.conflictDup 6 8 8 11)
theorem t86770_ok : checkTreeNode 12 85 11 [1,4,0,0,0,2,10,7,8,6,3] [] [] t86770 = true := by
  decide +kernel
def t86769 : CertTree := (.branch false t123838 [(2,t123839),(3,t123840),(6,t123841)])
theorem t86769_ok : checkTreeNode 12 85 11 [1,4,0,0,10,2,0,7,8,6,3] [] [] t86769 = true := by
  dsimp only [t86769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123838_ok,t123839_ok,t123840_ok,t123841_ok]
  decide +kernel
def t86768 : CertTree := (.branch false t123834 [(2,t123835),(4,t123836),(6,t123837)])
theorem t86768_ok : checkTreeNode 12 85 11 [1,4,0,10,0,2,0,7,8,6,3] [] [] t86768 = true := by
  dsimp only [t86768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123834_ok,t123835_ok,t123836_ok,t123837_ok]
  decide +kernel
def t86767 : CertTree := (.conflictDup 1 3 8 10)
theorem t86767_ok : checkTreeNode 12 85 11 [1,4,10,0,0,2,0,7,8,6,3] [] [] t86767 = true := by
  decide +kernel
def t86766 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t86766_ok : checkTreeNode 12 85 11 [1,4,0,0,0,2,0,7,8,6,3] [10] [] t86766 = true := by
  decide +kernel
def t86765 : CertTree := (.branch false t123829 [(2,t123830),(3,t123831),(4,t123832),(8,t123833)])
theorem t86765_ok : checkTreeNode 12 85 11 [1,4,0,0,0,2,8,7,0,6,3] [] [] t86765 = true := by
  dsimp only [t86765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123829_ok,t123830_ok,t123831_ok,t123832_ok,t123833_ok]
  decide +kernel
def t86764 : CertTree := (.branch false t123824 [(2,t123825),(3,t123826),(6,t123827),(8,t123828)])
theorem t86764_ok : checkTreeNode 12 85 11 [1,4,0,0,8,2,0,7,0,6,3] [] [] t86764 = true := by
  dsimp only [t86764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123824_ok,t123825_ok,t123826_ok,t123827_ok,t123828_ok]
  decide +kernel
def t86763 : CertTree := (.branch false t123820 [(2,t123821),(4,t123822),(6,t123823)])
theorem t86763_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,0,7,10,6,3] [] [] t86763 = true := by
  dsimp only [t86763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123820_ok,t123821_ok,t123822_ok,t123823_ok]
  decide +kernel
def t86762 : CertTree := (.branch false t123816 [(2,t123817),(4,t123818),(8,t123819)])
theorem t86762_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,10,7,0,6,3] [] [] t86762 = true := by
  dsimp only [t86762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123816_ok,t123817_ok,t123818_ok,t123819_ok]
  decide +kernel
def t86761 : CertTree := (.branch false t123812 [(2,t123813),(6,t123814),(8,t123815)])
theorem t86761_ok : checkTreeNode 12 85 11 [1,4,0,8,10,2,0,7,0,6,3] [] [] t86761 = true := by
  dsimp only [t86761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123812_ok,t123813_ok,t123814_ok,t123815_ok]
  decide +kernel
def t86760 : CertTree := (.branch false t123808 [(4,t123809),(6,t123810),(8,t123811)])
theorem t86760_ok : checkTreeNode 12 85 11 [1,4,10,8,0,2,0,7,0,6,3] [] [] t86760 = true := by
  dsimp only [t86760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123808_ok,t123809_ok,t123810_ok,t123811_ok]
  decide +kernel
def t86759 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86759_ok : checkTreeNode 12 85 11 [1,4,0,8,0,2,0,7,0,6,3] [10] [] t86759 = true := by
  decide +kernel
def t86758 : CertTree := (.dual 8 [(1,p 0x1120e61a68841842082102),(2,p 0xf1ce61a2108)] [])
theorem t86758_ok : checkTreeNode 12 85 11 [1,4,8,0,0,2,0,7,10,6,3] [] [] t86758 = true := by
  decide +kernel
def t86757 : CertTree := (.conflictDup 1 3 5 7)
theorem t86757_ok : checkTreeNode 12 85 11 [1,4,8,0,0,2,10,7,0,6,3] [] [] t86757 = true := by
  decide +kernel
def t86756 : CertTree := (.conflictDup 1 3 4 6)
theorem t86756_ok : checkTreeNode 12 85 11 [1,4,8,0,10,2,0,7,0,6,3] [] [] t86756 = true := by
  decide +kernel
def t86755 : CertTree := (.branch false t123804 [(4,t123805),(6,t123806),(8,t123807)])
theorem t86755_ok : checkTreeNode 12 85 11 [1,4,8,10,0,2,0,7,0,6,3] [] [] t86755 = true := by
  dsimp only [t86755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123804_ok,t123805_ok,t123806_ok,t123807_ok]
  decide +kernel
def t86754 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t86754_ok : checkTreeNode 12 85 11 [1,4,8,0,0,2,0,7,0,6,3] [10] [] t86754 = true := by
  decide +kernel
def t86753 : CertTree := (.branch false t123800 [(2,t123801),(4,t123802),(6,t123803)])
theorem t86753_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,0,10,8,6,3] [] [] t86753 = true := by
  dsimp only [t86753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123800_ok,t123801_ok,t123802_ok,t123803_ok]
  decide +kernel
def t86752 : CertTree := (.branch false t123796 [(2,t123797),(4,t123798),(7,t123799)])
theorem t86752_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,10,0,8,6,3] [] [] t86752 = true := by
  dsimp only [t86752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123796_ok,t123797_ok,t123798_ok,t123799_ok]
  decide +kernel
def t86751 : CertTree := (.conflictDup 3 5 8 11)
theorem t86751_ok : checkTreeNode 12 85 11 [1,4,0,7,10,2,0,0,8,6,3] [] [] t86751 = true := by
  decide +kernel
def t86750 : CertTree := (.conflictDup 2 4 8 11)
theorem t86750_ok : checkTreeNode 12 85 11 [1,4,10,7,0,2,0,0,8,6,3] [] [] t86750 = true := by
  decide +kernel
def t86749 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t86749_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,0,0,8,6,3] [10] [] t86749 = true := by
  decide +kernel
def t86748 : CertTree := (.branch false t123792 [(2,t123793),(4,t123794),(6,t123795)])
theorem t86748_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,0,8,10,6,3] [] [] t86748 = true := by
  dsimp only [t86748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123792_ok,t123793_ok,t123794_ok,t123795_ok]
  decide +kernel
def t86747 : CertTree := (.branch false t123788 [(2,t123789),(4,t123790),(8,t123791)])
theorem t86747_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,10,8,0,6,3] [] [] t86747 = true := by
  dsimp only [t86747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123788_ok,t123789_ok,t123790_ok,t123791_ok]
  decide +kernel
def t86746 : CertTree := (.branch false t123784 [(2,t123785),(6,t123786),(8,t123787)])
theorem t86746_ok : checkTreeNode 12 85 11 [1,4,0,7,10,2,0,8,0,6,3] [] [] t86746 = true := by
  dsimp only [t86746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123784_ok,t123785_ok,t123786_ok,t123787_ok]
  decide +kernel
def t86745 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t86745_ok : checkTreeNode 12 85 11 [1,4,10,7,0,2,0,8,0,6,3] [] [] t86745 = true := by
  decide +kernel
def t86744 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86744_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,0,8,0,6,3] [10] [] t86744 = true := by
  decide +kernel
def t86743 : CertTree := (.branch false t123779 [(2,t123780),(4,t123781),(7,t123782),(8,t123783)])
theorem t86743_ok : checkTreeNode 12 85 11 [1,4,0,7,0,2,8,0,0,6,3] [] [] t86743 = true := by
  dsimp only [t86743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123779_ok,t123780_ok,t123781_ok,t123782_ok,t123783_ok]
  decide +kernel
def t86742 : CertTree := (.branch false t123774 [(2,t123775),(6,t123776),(7,t123777),(8,t123778)])
theorem t86742_ok : checkTreeNode 12 85 11 [1,4,0,7,8,2,0,0,0,6,3] [] [] t86742 = true := by
  dsimp only [t86742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123774_ok,t123775_ok,t123776_ok,t123777_ok,t123778_ok]
  decide +kernel
def t86741 : CertTree := (.dual 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] [])
theorem t86741_ok : checkTreeNode 12 85 11 [1,4,7,0,0,2,0,8,10,6,3] [] [] t86741 = true := by
  decide +kernel
def t86740 : CertTree := (.conflictDup 0 3 5 7)
theorem t86740_ok : checkTreeNode 12 85 11 [1,4,7,0,0,2,10,8,0,6,3] [] [] t86740 = true := by
  decide +kernel
def t86739 : CertTree := (.conflictDup 0 3 4 6)
theorem t86739_ok : checkTreeNode 12 85 11 [1,4,7,0,10,2,0,8,0,6,3] [] [] t86739 = true := by
  decide +kernel
def t86738 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t86738_ok : checkTreeNode 12 85 11 [1,4,7,10,0,2,0,8,0,6,3] [] [] t86738 = true := by
  decide +kernel
def t86737 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t86737_ok : checkTreeNode 12 85 11 [1,4,7,0,0,2,0,8,0,6,3] [10] [] t86737 = true := by
  decide +kernel
def t50848 : CertTree := (.branch false t86778 [(2,t86779),(3,t86780),(4,t86781),(6,t86782)])
theorem t50848_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,0,8,7,6,3] [] [] t50848 = true := by
  dsimp only [t50848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86778_ok,t86779_ok,t86780_ok,t86781_ok,t86782_ok]
  decide +kernel
def t50847 : CertTree := (.advance 5 7 t86777)
theorem t50847_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,8,0,7,6,3] [] [] t50847 = true := by
  dsimp only [t50847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86777_ok]
  decide +kernel
def t50846 : CertTree := (.advance 4 6 t86776)
theorem t50846_ok : checkTreeNode 12 85 10 [1,4,0,0,8,2,0,0,7,6,3] [] [] t50846 = true := by
  dsimp only [t50846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86776_ok]
  decide +kernel
def t50845 : CertTree := (.branch false t86771 [(2,t86772),(4,t86773),(6,t86774),(7,t86775)])
theorem t50845_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,0,0,7,6,3] [] [] t50845 = true := by
  dsimp only [t50845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86771_ok,t86772_ok,t86773_ok,t86774_ok,t86775_ok]
  decide +kernel
def t50844 : CertTree := (.branch false t86766 [(2,t86767),(3,t86768),(4,t86769),(6,t86770)])
theorem t50844_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,0,7,8,6,3] [] [] t50844 = true := by
  dsimp only [t50844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86766_ok,t86767_ok,t86768_ok,t86769_ok,t86770_ok]
  decide +kernel
def t50843 : CertTree := (.advance 5 7 t86765)
theorem t50843_ok : checkTreeNode 12 85 10 [1,4,0,0,0,2,8,7,0,6,3] [] [] t50843 = true := by
  dsimp only [t50843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86765_ok]
  decide +kernel
def t50842 : CertTree := (.advance 4 6 t86764)
theorem t50842_ok : checkTreeNode 12 85 10 [1,4,0,0,8,2,0,7,0,6,3] [] [] t50842 = true := by
  dsimp only [t50842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86764_ok]
  decide +kernel
def t50841 : CertTree := (.branch false t86759 [(2,t86760),(4,t86761),(6,t86762),(8,t86763)])
theorem t50841_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,0,7,0,6,3] [] [] t50841 = true := by
  dsimp only [t50841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86759_ok,t86760_ok,t86761_ok,t86762_ok,t86763_ok]
  decide +kernel
def t50840 : CertTree := (.branch false t86754 [(3,t86755),(4,t86756),(6,t86757),(8,t86758)])
theorem t50840_ok : checkTreeNode 12 85 10 [1,4,8,0,0,2,0,7,0,6,3] [] [] t50840 = true := by
  dsimp only [t50840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86754_ok,t86755_ok,t86756_ok,t86757_ok,t86758_ok]
  decide +kernel
def t50839 : CertTree := (.branch false t86749 [(2,t86750),(4,t86751),(6,t86752),(7,t86753)])
theorem t50839_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,0,0,8,6,3] [] [] t50839 = true := by
  dsimp only [t50839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86749_ok,t86750_ok,t86751_ok,t86752_ok,t86753_ok]
  decide +kernel
def t50838 : CertTree := (.branch false t86744 [(2,t86745),(4,t86746),(6,t86747),(8,t86748)])
theorem t50838_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,0,8,0,6,3] [] [] t50838 = true := by
  dsimp only [t50838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86744_ok,t86745_ok,t86746_ok,t86747_ok,t86748_ok]
  decide +kernel
def t50837 : CertTree := (.advance 5 7 t86743)
theorem t50837_ok : checkTreeNode 12 85 10 [1,4,0,7,0,2,8,0,0,6,3] [] [] t50837 = true := by
  dsimp only [t50837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86743_ok]
  decide +kernel
def t50836 : CertTree := (.advance 4 6 t86742)
theorem t50836_ok : checkTreeNode 12 85 10 [1,4,0,7,8,2,0,0,0,6,3] [] [] t50836 = true := by
  dsimp only [t50836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86742_ok]
  decide +kernel
def t50835 : CertTree := (.branch false t86737 [(3,t86738),(4,t86739),(6,t86740),(8,t86741)])
theorem t50835_ok : checkTreeNode 12 85 10 [1,4,7,0,0,2,0,8,0,6,3] [] [] t50835 = true := by
  dsimp only [t50835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86737_ok,t86738_ok,t86739_ok,t86740_ok,t86741_ok]
  decide +kernel
def t26549 : CertTree := (.advance 9 11 t50848)
theorem t26549_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,8,7,6,3] [] [] t26549 = true := by
  dsimp only [t26549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50848_ok]
  decide +kernel
def t26548 : CertTree := (.advance 9 11 t50847)
theorem t26548_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,8,0,7,6,3] [] [] t26548 = true := by
  dsimp only [t26548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50847_ok]
  decide +kernel
def t26547 : CertTree := (.advance 9 11 t50846)
theorem t26547_ok : checkTreeNode 12 85 9 [1,4,0,0,8,2,0,0,7,6,3] [] [] t26547 = true := by
  dsimp only [t26547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50846_ok]
  decide +kernel
def t26546 : CertTree := (.advance 9 11 t50845)
theorem t26546_ok : checkTreeNode 12 85 9 [1,4,0,8,0,2,0,0,7,6,3] [] [] t26546 = true := by
  dsimp only [t26546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50845_ok]
  decide +kernel
def t26545 : CertTree := (.conflictDup 0 3 8 10)
theorem t26545_ok : checkTreeNode 12 85 9 [1,4,8,0,0,2,0,0,7,6,3] [] [] t26545 = true := by
  decide +kernel
def t26544 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t26544_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,0,7,6,3] [8] [] t26544 = true := by
  decide +kernel
def t26543 : CertTree := (.advance 9 11 t50844)
theorem t26543_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,7,8,6,3] [] [] t26543 = true := by
  dsimp only [t26543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50844_ok]
  decide +kernel
def t26542 : CertTree := (.advance 9 11 t50843)
theorem t26542_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,8,7,0,6,3] [] [] t26542 = true := by
  dsimp only [t26542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50843_ok]
  decide +kernel
def t26541 : CertTree := (.advance 9 11 t50842)
theorem t26541_ok : checkTreeNode 12 85 9 [1,4,0,0,8,2,0,7,0,6,3] [] [] t26541 = true := by
  dsimp only [t26541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50842_ok]
  decide +kernel
def t26540 : CertTree := (.advance 9 11 t50841)
theorem t26540_ok : checkTreeNode 12 85 9 [1,4,0,8,0,2,0,7,0,6,3] [] [] t26540 = true := by
  dsimp only [t26540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50841_ok]
  decide +kernel
def t26539 : CertTree := (.advance 9 11 t50840)
theorem t26539_ok : checkTreeNode 12 85 9 [1,4,8,0,0,2,0,7,0,6,3] [] [] t26539 = true := by
  dsimp only [t26539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50840_ok]
  decide +kernel
def t26538 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t26538_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,7,0,6,3] [8] [] t26538 = true := by
  decide +kernel
def t26537 : CertTree := (.advance 9 11 t50839)
theorem t26537_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,0,0,8,6,3] [] [] t26537 = true := by
  dsimp only [t26537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50839_ok]
  decide +kernel
def t26536 : CertTree := (.advance 9 11 t50838)
theorem t26536_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,0,8,0,6,3] [] [] t26536 = true := by
  dsimp only [t26536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50838_ok]
  decide +kernel
def t26535 : CertTree := (.advance 9 11 t50837)
theorem t26535_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,8,0,0,6,3] [] [] t26535 = true := by
  dsimp only [t26535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50837_ok]
  decide +kernel
def t26534 : CertTree := (.advance 9 11 t50836)
theorem t26534_ok : checkTreeNode 12 85 9 [1,4,0,7,8,2,0,0,0,6,3] [] [] t26534 = true := by
  dsimp only [t26534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50836_ok]
  decide +kernel
def t26533 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t26533_ok : checkTreeNode 12 85 9 [1,4,8,7,0,2,0,0,0,6,3] [] [] t26533 = true := by
  decide +kernel
def t26532 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t26532_ok : checkTreeNode 12 85 9 [1,4,0,7,0,2,0,0,0,6,3] [8] [] t26532 = true := by
  decide +kernel
def t26531 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t26531_ok : checkTreeNode 12 85 9 [1,4,7,0,0,2,0,0,8,6,3] [] [] t26531 = true := by
  decide +kernel
def t26530 : CertTree := (.advance 9 11 t50835)
theorem t26530_ok : checkTreeNode 12 85 9 [1,4,7,0,0,2,0,8,0,6,3] [] [] t26530 = true := by
  dsimp only [t26530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50835_ok]
  decide +kernel
def t26529 : CertTree := (.dual 10000 [(3333,p 0x152108162108),(3334,p 0x132108162108),(3333,p 0x2108162108)] [])
theorem t26529_ok : checkTreeNode 12 85 9 [1,4,7,0,0,2,8,0,0,6,3] [] [] t26529 = true := by
  decide +kernel
def t26528 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t26528_ok : checkTreeNode 12 85 9 [1,4,7,0,8,2,0,0,0,6,3] [] [] t26528 = true := by
  decide +kernel
def t26527 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t26527_ok : checkTreeNode 12 85 9 [1,4,7,8,0,2,0,0,0,6,3] [] [] t26527 = true := by
  decide +kernel
def t26526 : CertTree := (.dual 48 [(2,p 0x175d724e62278c41852082902),(1,p 0x175d320e61e68a41842082102),(2,p 0x175d120e61e68841842082102),(3,p 0x174511ce61a2908),(1,p 0x111ce7162108)] [])
theorem t26526_ok : checkTreeNode 12 85 9 [1,4,7,0,0,2,0,0,0,6,3] [8] [] t26526 = true := by
  decide +kernel
def t13135 : CertTree := (.branch false t26544 [(2,t26545),(3,t26546),(4,t26547),(6,t26548),(7,t26549)])
theorem t13135_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,0,7,6,3] [] [] t13135 = true := by
  dsimp only [t13135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26544_ok,t26545_ok,t26546_ok,t26547_ok,t26548_ok,t26549_ok]
  decide +kernel
def t13134 : CertTree := (.branch false t26538 [(2,t26539),(3,t26540),(4,t26541),(6,t26542),(8,t26543)])
theorem t13134_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,7,0,6,3] [] [] t13134 = true := by
  dsimp only [t13134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26538_ok,t26539_ok,t26540_ok,t26541_ok,t26542_ok,t26543_ok]
  decide +kernel
def t13133 : CertTree := (.conflictDup 5 7 9 11)
theorem t13133_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,7,0,0,6,3] [] [] t13133 = true := by
  decide +kernel
def t13132 : CertTree := (.conflictDup 4 6 9 11)
theorem t13132_ok : checkTreeNode 12 85 8 [1,4,0,0,7,2,0,0,0,6,3] [] [] t13132 = true := by
  decide +kernel
def t13131 : CertTree := (.branch false t26532 [(2,t26533),(4,t26534),(6,t26535),(7,t26536),(8,t26537)])
theorem t13131_ok : checkTreeNode 12 85 8 [1,4,0,7,0,2,0,0,0,6,3] [] [] t13131 = true := by
  dsimp only [t13131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26532_ok,t26533_ok,t26534_ok,t26535_ok,t26536_ok,t26537_ok]
  decide +kernel
def t13130 : CertTree := (.branch false t26526 [(3,t26527),(4,t26528),(6,t26529),(7,t26530),(8,t26531)])
theorem t13130_ok : checkTreeNode 12 85 8 [1,4,7,0,0,2,0,0,0,6,3] [] [] t13130 = true := by
  dsimp only [t13130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26526_ok,t26527_ok,t26528_ok,t26529_ok,t26530_ok,t26531_ok]
  decide +kernel
def t13129 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t13129_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,0,0,6,3] [7] [] t13129 = true := by
  decide +kernel
def t5964 : CertTree := (.dual 10001 [(465,p 0x5d754941c89e58a41852082902),(233,p 0x5d74c941c89e58a41842082102),(465,p 0x5d74c941c89e58841842082102),(232,p 0x5d74c941c79e58841842082102),(233,p 0x5d544841c79e2108),(930,p 0x5d544841c7962108),(233,p 0x5d344841c7962108)] [])
theorem t5964_ok : checkTreeNode 12 85 7 [1,3,6,0,0,0,2,0,0,0,5] [] [] t5964 = true := by
  decide +kernel
def t5963 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f34518828c2),(1,p 0xbaeb9283913cd2c418820c2),(2,p 0xbaeb9083913cd24418820c2),(3,p 0xbae890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t5963_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,2,0,0,0,5] [6] [] t5963 = true := by
  decide +kernel
def t5782 : CertTree := (.branch false t13129 [(2,t13130),(3,t13131),(4,t13132),(6,t13133),(7,t13134),(8,t13135)])
theorem t5782_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,0,0,0,6,3] [] [] t5782 = true := by
  dsimp only [t5782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13129_ok,t13130_ok,t13131_ok,t13132_ok,t13133_ok,t13134_ok,t13135_ok]
  decide +kernel
end Pure12L85
