import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210955 : CertTree := (.conflictDup 1 3 7 11)
theorem t210955_ok : checkTreeNode 12 85 18 [1,4,17,6,8,12,13,2,9,7,3] [] [] t210955 = true := by
  decide +kernel
def t210954 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210954_ok : checkTreeNode 12 85 18 [1,4,0,6,8,12,13,2,9,7,3] [17] [] t210954 = true := by
  decide +kernel
def t210306 : CertTree := (.branch false t210954 [(2,t210955)])
theorem t210306_ok : checkTreeNode 12 85 17 [1,4,0,6,8,12,13,2,9,7,3] [] [] t210306 = true := by
  dsimp only [t210306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210954_ok,t210955_ok]
  decide +kernel
def t208626 : CertTree := (.advance 8 10 t210306)
theorem t208626_ok : checkTreeNode 12 85 16 [1,4,0,6,8,12,13,2,9,7,3] [] [] t208626 = true := by
  dsimp only [t208626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210306_ok]
  decide +kernel
def t202880 : CertTree := (.advance 6 8 t208626)
theorem t202880_ok : checkTreeNode 12 85 15 [1,4,0,6,8,12,13,2,9,7,3] [] [] t202880 = true := by
  dsimp only [t202880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208626_ok]
  decide +kernel
def t202879 : CertTree := (.conflictDup 5 7 7 11)
theorem t202879_ok : checkTreeNode 12 85 15 [1,4,0,6,7,9,14,2,10,8,3] [] [] t202879 = true := by
  decide +kernel
def t202878 : CertTree := (.conflictDup 1 3 8 10)
theorem t202878_ok : checkTreeNode 12 85 15 [1,4,14,6,7,9,0,2,10,8,3] [] [] t202878 = true := by
  decide +kernel
def t202877 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202877_ok : checkTreeNode 12 85 15 [1,4,0,6,7,9,0,2,10,8,3] [14] [] t202877 = true := by
  decide +kernel
def t202876 : CertTree := (.conflictDup 3 6 6 9)
theorem t202876_ok : checkTreeNode 12 85 15 [1,4,0,6,7,11,14,2,8,9,3] [] [] t202876 = true := by
  decide +kernel
def t202875 : CertTree := (.conflictDup 2 4 8 11)
theorem t202875_ok : checkTreeNode 12 85 15 [1,4,14,6,7,11,0,2,8,9,3] [] [] t202875 = true := by
  decide +kernel
def t202874 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202874_ok : checkTreeNode 12 85 15 [1,4,0,6,7,11,0,2,8,9,3] [14] [] t202874 = true := by
  decide +kernel
def t189671 : CertTree := (.conflictDup 4 6 8 10)
theorem t189671_ok : checkTreeNode 12 85 14 [1,4,0,6,12,8,9,2,13,7,3] [] [] t189671 = true := by
  decide +kernel
def t189670 : CertTree := (.conflictDup 2 4 5 8)
theorem t189670_ok : checkTreeNode 12 85 14 [1,4,13,6,12,8,9,2,0,7,3] [] [] t189670 = true := by
  decide +kernel
def t189669 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t189669_ok : checkTreeNode 12 85 14 [1,4,0,6,12,8,9,2,0,7,3] [13] [] t189669 = true := by
  decide +kernel
def t189668 : CertTree := (.advance 3 5 t202880)
theorem t189668_ok : checkTreeNode 12 85 14 [1,4,0,6,8,12,13,2,9,7,3] [] [] t189668 = true := by
  dsimp only [t189668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202880_ok]
  decide +kernel
def t189667 : CertTree := (.conflictDup 2 4 8 11)
theorem t189667_ok : checkTreeNode 12 85 14 [1,4,13,6,8,12,0,2,9,7,3] [] [] t189667 = true := by
  decide +kernel
def t189666 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t189666_ok : checkTreeNode 12 85 14 [1,4,0,6,8,12,0,2,9,7,3] [13] [] t189666 = true := by
  decide +kernel
def t189665 : CertTree := (.conflictDup 5 7 7 10)
theorem t189665_ok : checkTreeNode 12 85 14 [1,4,0,6,9,7,13,2,10,8,3] [] [] t189665 = true := by
  decide +kernel
def t189664 : CertTree := (.conflictDup 0 3 8 10)
theorem t189664_ok : checkTreeNode 12 85 14 [1,4,13,6,9,7,0,2,10,8,3] [] [] t189664 = true := by
  decide +kernel
def t189663 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t189663_ok : checkTreeNode 12 85 14 [1,4,0,6,9,7,0,2,10,8,3] [13] [] t189663 = true := by
  decide +kernel
def t189662 : CertTree := (.branch false t202877 [(2,t202878),(6,t202879)])
theorem t189662_ok : checkTreeNode 12 85 14 [1,4,0,6,7,9,0,2,10,8,3] [] [] t189662 = true := by
  dsimp only [t189662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202877_ok,t202878_ok,t202879_ok]
  decide +kernel
def t189661 : CertTree := (.branch false t202874 [(2,t202875),(6,t202876)])
theorem t189661_ok : checkTreeNode 12 85 14 [1,4,0,6,7,11,0,2,8,9,3] [] [] t189661 = true := by
  dsimp only [t189661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202874_ok,t202875_ok,t202876_ok]
  decide +kernel
def t163441 : CertTree := (.conflictDup 5 8 8 10)
theorem t163441_ok : checkTreeNode 12 85 13 [1,4,0,6,0,8,9,2,12,7,3] [] [] t163441 = true := by
  decide +kernel
def t163440 : CertTree := (.branch false t189669 [(2,t189670),(8,t189671)])
theorem t163440_ok : checkTreeNode 12 85 13 [1,4,0,6,12,8,9,2,0,7,3] [] [] t163440 = true := by
  dsimp only [t163440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189669_ok,t189670_ok,t189671_ok]
  decide +kernel
def t163439 : CertTree := (.conflictDup 0 3 5 7)
theorem t163439_ok : checkTreeNode 12 85 13 [1,4,12,6,0,8,9,2,0,7,3] [] [] t163439 = true := by
  decide +kernel
def t163438 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163438_ok : checkTreeNode 12 85 13 [1,4,0,6,0,8,9,2,0,7,3] [12] [] t163438 = true := by
  decide +kernel
def t163437 : CertTree := (.conflictDup 5 7 8 10)
theorem t163437_ok : checkTreeNode 12 85 13 [1,4,0,6,9,8,11,2,12,7,3] [] [] t163437 = true := by
  decide +kernel
def t163436 : CertTree := (.conflictDup 0 3 4 6)
theorem t163436_ok : checkTreeNode 12 85 13 [1,4,12,6,9,8,11,2,0,7,3] [] [] t163436 = true := by
  decide +kernel
def t163435 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163435_ok : checkTreeNode 12 85 13 [1,4,0,6,9,8,11,2,0,7,3] [12] [] t163435 = true := by
  decide +kernel
def t163434 : CertTree := (.conflictDup 3 5 6 8)
theorem t163434_ok : checkTreeNode 12 85 13 [1,4,0,6,8,0,12,2,9,7,3] [] [] t163434 = true := by
  decide +kernel
def t163433 : CertTree := (.branch false t189666 [(2,t189667),(6,t189668)])
theorem t163433_ok : checkTreeNode 12 85 13 [1,4,0,6,8,12,0,2,9,7,3] [] [] t163433 = true := by
  dsimp only [t163433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189666_ok,t189667_ok,t189668_ok]
  decide +kernel
def t163432 : CertTree := (.conflictDup 1 3 8 10)
theorem t163432_ok : checkTreeNode 12 85 13 [1,4,12,6,8,0,0,2,9,7,3] [] [] t163432 = true := by
  decide +kernel
def t163431 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t163431_ok : checkTreeNode 12 85 13 [1,4,0,6,8,0,0,2,9,7,3] [12] [] t163431 = true := by
  decide +kernel
def t163430 : CertTree := (.conflictDup 5 8 8 11)
theorem t163430_ok : checkTreeNode 12 85 13 [1,4,0,6,8,9,11,2,12,7,3] [] [] t163430 = true := by
  decide +kernel
def t163429 : CertTree := (.conflictDup 1 4 5 8)
theorem t163429_ok : checkTreeNode 12 85 13 [1,4,12,6,8,9,11,2,0,7,3] [] [] t163429 = true := by
  decide +kernel
def t163428 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t163428_ok : checkTreeNode 12 85 13 [1,4,0,6,8,9,11,2,0,7,3] [12] [] t163428 = true := by
  decide +kernel
def t163427 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t163427_ok : checkTreeNode 12 85 13 [1,4,0,6,0,10,7,2,12,8,3] [] [] t163427 = true := by
  decide +kernel
def t163426 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t163426_ok : checkTreeNode 12 85 13 [1,4,0,6,12,10,7,2,0,8,3] [] [] t163426 = true := by
  decide +kernel
def t163425 : CertTree := (.conflictDup 0 3 5 7)
theorem t163425_ok : checkTreeNode 12 85 13 [1,4,12,6,0,10,7,2,0,8,3] [] [] t163425 = true := by
  decide +kernel
def t163424 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163424_ok : checkTreeNode 12 85 13 [1,4,0,6,0,10,7,2,0,8,3] [12] [] t163424 = true := by
  decide +kernel
def t163423 : CertTree := (.branch false t189663 [(2,t189664),(6,t189665)])
theorem t163423_ok : checkTreeNode 12 85 13 [1,4,0,6,9,7,0,2,10,8,3] [] [] t163423 = true := by
  dsimp only [t163423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189663_ok,t189664_ok,t189665_ok]
  decide +kernel
def t163422 : CertTree := (.advance 3 5 t189662)
theorem t163422_ok : checkTreeNode 12 85 13 [1,4,0,6,7,9,0,2,10,8,3] [] [] t163422 = true := by
  dsimp only [t163422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189662_ok]
  decide +kernel
def t163421 : CertTree := (.advance 3 5 t189661)
theorem t163421_ok : checkTreeNode 12 85 13 [1,4,0,6,7,11,0,2,8,9,3] [] [] t163421 = true := by
  dsimp only [t163421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189661_ok]
  decide +kernel
def t125711 : CertTree := (.branch false t163438 [(2,t163439),(4,t163440),(8,t163441)])
theorem t125711_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,9,2,0,7,3] [] [] t125711 = true := by
  dsimp only [t125711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163438_ok,t163439_ok,t163440_ok,t163441_ok]
  decide +kernel
def t125710 : CertTree := (.conflictDup 3 6 7 11)
theorem t125710_ok : checkTreeNode 12 85 12 [1,4,0,6,9,8,0,2,11,7,3] [] [] t125710 = true := by
  decide +kernel
def t125709 : CertTree := (.branch false t163435 [(2,t163436),(8,t163437)])
theorem t125709_ok : checkTreeNode 12 85 12 [1,4,0,6,9,8,11,2,0,7,3] [] [] t125709 = true := by
  dsimp only [t125709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163435_ok,t163436_ok,t163437_ok]
  decide +kernel
def t125708 : CertTree := (.conflictDup 2 4 4 6)
theorem t125708_ok : checkTreeNode 12 85 12 [1,4,11,6,9,8,0,2,0,7,3] [] [] t125708 = true := by
  decide +kernel
def t125707 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125707_ok : checkTreeNode 12 85 12 [1,4,0,6,9,8,0,2,0,7,3] [11] [] t125707 = true := by
  decide +kernel
def t125706 : CertTree := (.branch false t163431 [(2,t163432),(5,t163433),(6,t163434)])
theorem t125706_ok : checkTreeNode 12 85 12 [1,4,0,6,8,0,0,2,9,7,3] [] [] t125706 = true := by
  dsimp only [t125706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163431_ok,t163432_ok,t163433_ok,t163434_ok]
  decide +kernel
def t125705 : CertTree := (.conflictDup 3 6 7 11)
theorem t125705_ok : checkTreeNode 12 85 12 [1,4,0,6,8,9,0,2,11,7,3] [] [] t125705 = true := by
  decide +kernel
def t125704 : CertTree := (.branch false t163428 [(2,t163429),(8,t163430)])
theorem t125704_ok : checkTreeNode 12 85 12 [1,4,0,6,8,9,11,2,0,7,3] [] [] t125704 = true := by
  dsimp only [t125704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163428_ok,t163429_ok,t163430_ok]
  decide +kernel
def t125703 : CertTree := (.conflictDup 2 4 4 6)
theorem t125703_ok : checkTreeNode 12 85 12 [1,4,11,6,8,9,0,2,0,7,3] [] [] t125703 = true := by
  decide +kernel
def t125702 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125702_ok : checkTreeNode 12 85 12 [1,4,0,6,8,9,0,2,0,7,3] [11] [] t125702 = true := by
  decide +kernel
def t125701 : CertTree := (.branch false t163424 [(2,t163425),(4,t163426),(8,t163427)])
theorem t125701_ok : checkTreeNode 12 85 12 [1,4,0,6,0,10,7,2,0,8,3] [] [] t125701 = true := by
  dsimp only [t125701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163424_ok,t163425_ok,t163426_ok,t163427_ok]
  decide +kernel
def t125700 : CertTree := (.conflictDup 7 9 9 11)
theorem t125700_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,7,2,11,10,3] [] [] t125700 = true := by
  decide +kernel
def t125699 : CertTree := (.conflictDup 3 5 5 8)
theorem t125699_ok : checkTreeNode 12 85 12 [1,4,0,6,11,8,7,2,0,10,3] [] [] t125699 = true := by
  decide +kernel
def t125698 : CertTree := (.conflictDup 2 4 5 8)
theorem t125698_ok : checkTreeNode 12 85 12 [1,4,11,6,0,8,7,2,0,10,3] [] [] t125698 = true := by
  decide +kernel
def t125697 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125697_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,7,2,0,10,3] [11] [] t125697 = true := by
  decide +kernel
def t125696 : CertTree := (.advance 7 9 t163423)
theorem t125696_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,0,2,10,8,3] [] [] t125696 = true := by
  dsimp only [t125696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163423_ok]
  decide +kernel
def t125695 : CertTree := (.conflictDup 3 6 8 11)
theorem t125695_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,0,2,8,11,3] [] [] t125695 = true := by
  decide +kernel
def t125694 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t125694_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,11,2,8,0,3] [] [] t125694 = true := by
  decide +kernel
def t125693 : CertTree := (.conflictDup 0 3 4 6)
theorem t125693_ok : checkTreeNode 12 85 12 [1,4,11,6,9,7,0,2,8,0,3] [] [] t125693 = true := by
  decide +kernel
def t125692 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t125692_ok : checkTreeNode 12 85 12 [1,4,0,6,9,7,0,2,8,0,3] [11] [] t125692 = true := by
  decide +kernel
def t125691 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t125691_ok : checkTreeNode 12 85 12 [1,4,0,6,0,7,8,2,11,9,3] [] [] t125691 = true := by
  decide +kernel
def t125690 : CertTree := (.conflictDup 3 5 5 8)
theorem t125690_ok : checkTreeNode 12 85 12 [1,4,0,6,11,7,8,2,0,9,3] [] [] t125690 = true := by
  decide +kernel
def t125689 : CertTree := (.conflictDup 2 4 5 8)
theorem t125689_ok : checkTreeNode 12 85 12 [1,4,11,6,0,7,8,2,0,9,3] [] [] t125689 = true := by
  decide +kernel
def t125688 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125688_ok : checkTreeNode 12 85 12 [1,4,0,6,0,7,8,2,0,9,3] [11] [] t125688 = true := by
  decide +kernel
def t125687 : CertTree := (.advance 7 9 t163422)
theorem t125687_ok : checkTreeNode 12 85 12 [1,4,0,6,7,9,0,2,10,8,3] [] [] t125687 = true := by
  dsimp only [t125687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163422_ok]
  decide +kernel
def t125686 : CertTree := (.conflictDup 3 5 6 8)
theorem t125686_ok : checkTreeNode 12 85 12 [1,4,0,6,7,0,11,2,8,9,3] [] [] t125686 = true := by
  decide +kernel
def t125685 : CertTree := (.advance 9 11 t163421)
theorem t125685_ok : checkTreeNode 12 85 12 [1,4,0,6,7,11,0,2,8,9,3] [] [] t125685 = true := by
  dsimp only [t125685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163421_ok]
  decide +kernel
def t125684 : CertTree := (.conflictDup 2 4 8 10)
theorem t125684_ok : checkTreeNode 12 85 12 [1,4,11,6,7,0,0,2,8,9,3] [] [] t125684 = true := by
  decide +kernel
def t125683 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t125683_ok : checkTreeNode 12 85 12 [1,4,0,6,7,0,0,2,8,9,3] [11] [] t125683 = true := by
  decide +kernel
def t125682 : CertTree := (.conflictDup 3 6 8 11)
theorem t125682_ok : checkTreeNode 12 85 12 [1,4,0,6,7,9,0,2,8,11,3] [] [] t125682 = true := by
  decide +kernel
def t125681 : CertTree := (.conflictDup 3 5 6 8)
theorem t125681_ok : checkTreeNode 12 85 12 [1,4,0,6,7,9,11,2,8,0,3] [] [] t125681 = true := by
  decide +kernel
def t125680 : CertTree := (.conflictDup 0 3 4 6)
theorem t125680_ok : checkTreeNode 12 85 12 [1,4,11,6,7,9,0,2,8,0,3] [] [] t125680 = true := by
  decide +kernel
def t125679 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t125679_ok : checkTreeNode 12 85 12 [1,4,0,6,7,9,0,2,8,0,3] [11] [] t125679 = true := by
  decide +kernel
def t88766 : CertTree := (.advance 6 8 t125711)
theorem t88766_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,9,2,0,7,3] [] [] t88766 = true := by
  dsimp only [t88766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125711_ok]
  decide +kernel
def t88765 : CertTree := (.branch false t125707 [(2,t125708),(6,t125709),(8,t125710)])
theorem t88765_ok : checkTreeNode 12 85 11 [1,4,0,6,9,8,0,2,0,7,3] [] [] t88765 = true := by
  dsimp only [t88765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125707_ok,t125708_ok,t125709_ok,t125710_ok]
  decide +kernel
def t88764 : CertTree := (.advance 7 9 t125706)
theorem t88764_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,0,2,9,7,3] [] [] t88764 = true := by
  dsimp only [t88764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125706_ok]
  decide +kernel
def t88763 : CertTree := (.branch false t125702 [(2,t125703),(6,t125704),(8,t125705)])
theorem t88763_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,0,2,0,7,3] [] [] t88763 = true := by
  dsimp only [t88763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125702_ok,t125703_ok,t125704_ok,t125705_ok]
  decide +kernel
def t88762 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t88762_ok : checkTreeNode 12 85 11 [1,4,0,6,0,0,7,2,10,8,3] [] [] t88762 = true := by
  decide +kernel
def t88761 : CertTree := (.advance 9 11 t125701)
theorem t88761_ok : checkTreeNode 12 85 11 [1,4,0,6,0,10,7,2,0,8,3] [] [] t88761 = true := by
  dsimp only [t88761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125701_ok]
  decide +kernel
def t88760 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t88760_ok : checkTreeNode 12 85 11 [1,4,0,6,10,0,7,2,0,8,3] [] [] t88760 = true := by
  decide +kernel
def t88759 : CertTree := (.dual 10000 [(769,p 0x5cb4a05a4e45118a40a51852882942),(1539,p 0x4c94a08962948)] [])
theorem t88759_ok : checkTreeNode 12 85 11 [1,4,10,6,0,0,7,2,0,8,3] [] [] t88759 = true := by
  decide +kernel
def t88758 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t88758_ok : checkTreeNode 12 85 11 [1,4,0,6,0,0,7,2,0,8,3] [10] [] t88758 = true := by
  decide +kernel
def t88757 : CertTree := (.branch false t125697 [(2,t125698),(4,t125699),(8,t125700)])
theorem t88757_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,7,2,0,10,3] [] [] t88757 = true := by
  dsimp only [t88757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125697_ok,t125698_ok,t125699_ok,t125700_ok]
  decide +kernel
def t88756 : CertTree := (.dual 10003 [(556,p 0x2e5a922d4822414824418820c2),(1111,p 0x2e5a922d481e314824418820c2)] [])
theorem t88756_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,7,2,10,0,3] [] [] t88756 = true := by
  decide +kernel
def t88755 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t88755_ok : checkTreeNode 12 85 11 [1,4,0,6,10,8,7,2,0,0,3] [] [] t88755 = true := by
  decide +kernel
def t88754 : CertTree := (.conflictDup 0 3 5 7)
theorem t88754_ok : checkTreeNode 12 85 11 [1,4,10,6,0,8,7,2,0,0,3] [] [] t88754 = true := by
  decide +kernel
def t88753 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t88753_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,7,2,0,0,3] [10] [] t88753 = true := by
  decide +kernel
def t88752 : CertTree := (.advance 9 11 t125696)
theorem t88752_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,0,2,10,8,3] [] [] t88752 = true := by
  dsimp only [t88752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125696_ok]
  decide +kernel
def t88751 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t88751_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,10,2,0,8,3] [] [] t88751 = true := by
  decide +kernel
def t88750 : CertTree := (.conflictDup 2 4 4 6)
theorem t88750_ok : checkTreeNode 12 85 11 [1,4,10,6,9,7,0,2,0,8,3] [] [] t88750 = true := by
  decide +kernel
def t88749 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88749_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,0,2,0,8,3] [10] [] t88749 = true := by
  decide +kernel
def t88748 : CertTree := (.branch false t125692 [(2,t125693),(6,t125694),(9,t125695)])
theorem t88748_ok : checkTreeNode 12 85 11 [1,4,0,6,9,7,0,2,8,0,3] [] [] t88748 = true := by
  dsimp only [t88748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125692_ok,t125693_ok,t125694_ok,t125695_ok]
  decide +kernel
def t88747 : CertTree := (.branch false t125688 [(2,t125689),(4,t125690),(8,t125691)])
theorem t88747_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,8,2,0,9,3] [] [] t88747 = true := by
  dsimp only [t88747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125688_ok,t125689_ok,t125690_ok,t125691_ok]
  decide +kernel
def t88746 : CertTree := (.conflictDup 7 9 9 11)
theorem t88746_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,0,2,10,9,3] [] [] t88746 = true := by
  decide +kernel
def t88745 : CertTree := (.conflictDup 6 8 9 11)
theorem t88745_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,10,2,0,9,3] [] [] t88745 = true := by
  decide +kernel
def t88744 : CertTree := (.conflictDup 0 3 4 6)
theorem t88744_ok : checkTreeNode 12 85 11 [1,4,10,6,8,7,0,2,0,9,3] [] [] t88744 = true := by
  decide +kernel
def t88743 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88743_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,0,2,0,9,3] [10] [] t88743 = true := by
  decide +kernel
def t88742 : CertTree := (.conflictDup 3 6 7 10)
theorem t88742_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,0,2,9,10,3] [] [] t88742 = true := by
  decide +kernel
def t88741 : CertTree := (.conflictDup 3 6 6 9)
theorem t88741_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,10,2,9,0,3] [] [] t88741 = true := by
  decide +kernel
def t88740 : CertTree := (.conflictDup 0 3 4 6)
theorem t88740_ok : checkTreeNode 12 85 11 [1,4,10,6,8,7,0,2,9,0,3] [] [] t88740 = true := by
  decide +kernel
def t88739 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t88739_ok : checkTreeNode 12 85 11 [1,4,0,6,8,7,0,2,9,0,3] [10] [] t88739 = true := by
  decide +kernel
def t88738 : CertTree := (.advance 9 11 t125687)
theorem t88738_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,0,2,10,8,3] [] [] t88738 = true := by
  dsimp only [t88738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125687_ok]
  decide +kernel
def t88737 : CertTree := (.dual 20 [(1,p 0xb96940b49c4a4c34518828c2),(1,p 0xb96940b49c4a4c2c518828c2)] [])
theorem t88737_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,10,2,0,8,3] [] [] t88737 = true := by
  decide +kernel
def t88736 : CertTree := (.conflictDup 2 4 4 6)
theorem t88736_ok : checkTreeNode 12 85 11 [1,4,10,6,7,9,0,2,0,8,3] [] [] t88736 = true := by
  decide +kernel
def t88735 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88735_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,0,2,0,8,3] [10] [] t88735 = true := by
  decide +kernel
def t88734 : CertTree := (.branch false t125683 [(2,t125684),(5,t125685),(6,t125686)])
theorem t88734_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,0,2,8,9,3] [] [] t88734 = true := by
  dsimp only [t88734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125683_ok,t125684_ok,t125685_ok,t125686_ok]
  decide +kernel
def t88733 : CertTree := (.branch false t125679 [(2,t125680),(6,t125681),(9,t125682)])
theorem t88733_ok : checkTreeNode 12 85 11 [1,4,0,6,7,9,0,2,8,0,3] [] [] t88733 = true := by
  dsimp only [t88733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125679_ok,t125680_ok,t125681_ok,t125682_ok]
  decide +kernel
def t88732 : CertTree := (.conflictDup 7 9 9 11)
theorem t88732_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,2,10,9,3] [] [] t88732 = true := by
  decide +kernel
def t88731 : CertTree := (.conflictDup 6 8 9 11)
theorem t88731_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,10,2,0,9,3] [] [] t88731 = true := by
  decide +kernel
def t88730 : CertTree := (.conflictDup 0 3 4 6)
theorem t88730_ok : checkTreeNode 12 85 11 [1,4,10,6,7,8,0,2,0,9,3] [] [] t88730 = true := by
  decide +kernel
def t88729 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88729_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,2,0,9,3] [10] [] t88729 = true := by
  decide +kernel
def t88728 : CertTree := (.conflictDup 3 5 9 11)
theorem t88728_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,2,9,10,3] [] [] t88728 = true := by
  decide +kernel
def t88727 : CertTree := (.conflictDup 3 6 6 9)
theorem t88727_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,10,2,9,0,3] [] [] t88727 = true := by
  decide +kernel
def t88726 : CertTree := (.conflictDup 0 3 4 6)
theorem t88726_ok : checkTreeNode 12 85 11 [1,4,10,6,7,8,0,2,9,0,3] [] [] t88726 = true := by
  decide +kernel
def t88725 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t88725_ok : checkTreeNode 12 85 11 [1,4,0,6,7,8,0,2,9,0,3] [10] [] t88725 = true := by
  decide +kernel
def t52743 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t52743_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,0,2,9,7,3] [] [] t52743 = true := by
  decide +kernel
def t52742 : CertTree := (.advance 9 11 t88766)
theorem t52742_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,9,2,0,7,3] [] [] t52742 = true := by
  dsimp only [t52742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88766_ok]
  decide +kernel
def t52741 : CertTree := (.advance 9 11 t88765)
theorem t52741_ok : checkTreeNode 12 85 10 [1,4,0,6,9,8,0,2,0,7,3] [] [] t52741 = true := by
  dsimp only [t52741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88765_ok]
  decide +kernel
def t52740 : CertTree := (.dual 8 [(1,p 0x172d282241cc3462902946),(1,p 0x992941120e61a2948)] [])
theorem t52740_ok : checkTreeNode 12 85 10 [1,4,9,6,0,8,0,2,0,7,3] [] [] t52740 = true := by
  decide +kernel
def t52739 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52739_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,0,2,0,7,3] [9] [] t52739 = true := by
  decide +kernel
def t52738 : CertTree := (.advance 9 11 t88764)
theorem t52738_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,0,2,9,7,3] [] [] t52738 = true := by
  dsimp only [t52738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88764_ok]
  decide +kernel
def t52737 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t52737_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,9,2,0,7,3] [] [] t52737 = true := by
  decide +kernel
def t52736 : CertTree := (.advance 9 11 t88763)
theorem t52736_ok : checkTreeNode 12 85 10 [1,4,0,6,8,9,0,2,0,7,3] [] [] t52736 = true := by
  dsimp only [t52736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88763_ok]
  decide +kernel
def t52735 : CertTree := (.conflictDup 0 3 3 5)
theorem t52735_ok : checkTreeNode 12 85 10 [1,4,9,6,8,0,0,2,0,7,3] [] [] t52735 = true := by
  decide +kernel
def t52734 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t52734_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,0,2,0,7,3] [9] [] t52734 = true := by
  decide +kernel
def t52733 : CertTree := (.branch false t88758 [(2,t88759),(4,t88760),(5,t88761),(8,t88762)])
theorem t52733_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,7,2,0,8,3] [] [] t52733 = true := by
  dsimp only [t52733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88758_ok,t88759_ok,t88760_ok,t88761_ok,t88762_ok]
  decide +kernel
def t52732 : CertTree := (.branch false t88753 [(2,t88754),(4,t88755),(8,t88756),(9,t88757)])
theorem t52732_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,7,2,0,0,3] [] [] t52732 = true := by
  dsimp only [t52732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88753_ok,t88754_ok,t88755_ok,t88756_ok,t88757_ok]
  decide +kernel
def t52731 : CertTree := (.conflictDup 7 9 9 11)
theorem t52731_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,2,9,8,3] [] [] t52731 = true := by
  decide +kernel
def t52730 : CertTree := (.conflictDup 6 8 9 11)
theorem t52730_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,9,2,0,8,3] [] [] t52730 = true := by
  decide +kernel
def t52729 : CertTree := (.branch false t88749 [(2,t88750),(6,t88751),(8,t88752)])
theorem t52729_ok : checkTreeNode 12 85 10 [1,4,0,6,9,7,0,2,0,8,3] [] [] t52729 = true := by
  dsimp only [t52729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88749_ok,t88750_ok,t88751_ok,t88752_ok]
  decide +kernel
def t52728 : CertTree := (.dual 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] [])
theorem t52728_ok : checkTreeNode 12 85 10 [1,4,9,6,0,7,0,2,0,8,3] [] [] t52728 = true := by
  decide +kernel
def t52727 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52727_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,2,0,8,3] [9] [] t52727 = true := by
  decide +kernel
def t52726 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t52726_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,2,8,9,3] [] [] t52726 = true := by
  decide +kernel
def t52725 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t52725_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,9,2,8,0,3] [] [] t52725 = true := by
  decide +kernel
def t52724 : CertTree := (.advance 7 9 t88748)
theorem t52724_ok : checkTreeNode 12 85 10 [1,4,0,6,9,7,0,2,8,0,3] [] [] t52724 = true := by
  dsimp only [t52724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88748_ok]
  decide +kernel
def t52723 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t52723_ok : checkTreeNode 12 85 10 [1,4,9,6,0,7,0,2,8,0,3] [] [] t52723 = true := by
  decide +kernel
def t52722 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t52722_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,0,2,8,0,3] [9] [] t52722 = true := by
  decide +kernel
def t52721 : CertTree := (.advance 6 8 t88747)
theorem t52721_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,8,2,0,9,3] [] [] t52721 = true := by
  dsimp only [t52721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88747_ok]
  decide +kernel
def t52720 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t52720_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,8,2,9,0,3] [] [] t52720 = true := by
  decide +kernel
def t52719 : CertTree := (.conflictDup 3 5 5 7)
theorem t52719_ok : checkTreeNode 12 85 10 [1,4,0,6,9,7,8,2,0,0,3] [] [] t52719 = true := by
  decide +kernel
def t52718 : CertTree := (.conflictDup 2 4 5 7)
theorem t52718_ok : checkTreeNode 12 85 10 [1,4,9,6,0,7,8,2,0,0,3] [] [] t52718 = true := by
  decide +kernel
def t52717 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t52717_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,8,2,0,0,3] [9] [] t52717 = true := by
  decide +kernel
def t52716 : CertTree := (.branch false t88743 [(2,t88744),(6,t88745),(8,t88746)])
theorem t52716_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,0,2,0,9,3] [] [] t52716 = true := by
  dsimp only [t52716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88743_ok,t88744_ok,t88745_ok,t88746_ok]
  decide +kernel
def t52715 : CertTree := (.branch false t88739 [(2,t88740),(6,t88741),(9,t88742)])
theorem t52715_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,0,2,9,0,3] [] [] t52715 = true := by
  dsimp only [t52715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88739_ok,t88740_ok,t88741_ok,t88742_ok]
  decide +kernel
def t52714 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t52714_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,9,2,0,0,3] [] [] t52714 = true := by
  decide +kernel
def t52713 : CertTree := (.conflictDup 2 4 4 6)
theorem t52713_ok : checkTreeNode 12 85 10 [1,4,9,6,8,7,0,2,0,0,3] [] [] t52713 = true := by
  decide +kernel
def t52712 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t52712_ok : checkTreeNode 12 85 10 [1,4,0,6,8,7,0,2,0,0,3] [9] [] t52712 = true := by
  decide +kernel
def t52711 : CertTree := (.conflictDup 7 9 9 11)
theorem t52711_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,0,2,9,8,3] [] [] t52711 = true := by
  decide +kernel
def t52710 : CertTree := (.conflictDup 6 8 9 11)
theorem t52710_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,9,2,0,8,3] [] [] t52710 = true := by
  decide +kernel
def t52709 : CertTree := (.branch false t88735 [(2,t88736),(6,t88737),(8,t88738)])
theorem t52709_ok : checkTreeNode 12 85 10 [1,4,0,6,7,9,0,2,0,8,3] [] [] t52709 = true := by
  dsimp only [t52709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88735_ok,t88736_ok,t88737_ok,t88738_ok]
  decide +kernel
def t52708 : CertTree := (.conflictDup 1 3 3 5)
theorem t52708_ok : checkTreeNode 12 85 10 [1,4,9,6,7,0,0,2,0,8,3] [] [] t52708 = true := by
  decide +kernel
def t52707 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t52707_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,0,2,0,8,3] [9] [] t52707 = true := by
  decide +kernel
def t52706 : CertTree := (.advance 7 9 t88734)
theorem t52706_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,0,2,8,9,3] [] [] t52706 = true := by
  dsimp only [t52706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88734_ok]
  decide +kernel
def t52705 : CertTree := (.dual 10001 [(417,p 0xb96a48b5205a8e4c8314398834518828c2),(833,p 0x5cb5245a902d4726418a2c418820c2)] [])
theorem t52705_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,9,2,8,0,3] [] [] t52705 = true := by
  decide +kernel
def t52704 : CertTree := (.advance 7 9 t88733)
theorem t52704_ok : checkTreeNode 12 85 10 [1,4,0,6,7,9,0,2,8,0,3] [] [] t52704 = true := by
  dsimp only [t52704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88733_ok]
  decide +kernel
def t52703 : CertTree := (.conflictDup 1 3 3 5)
theorem t52703_ok : checkTreeNode 12 85 10 [1,4,9,6,7,0,0,2,8,0,3] [] [] t52703 = true := by
  decide +kernel
def t52702 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t52702_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,0,2,8,0,3] [9] [] t52702 = true := by
  decide +kernel
def t52701 : CertTree := (.branch false t88729 [(2,t88730),(6,t88731),(8,t88732)])
theorem t52701_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,0,2,0,9,3] [] [] t52701 = true := by
  dsimp only [t52701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88729_ok,t88730_ok,t88731_ok,t88732_ok]
  decide +kernel
def t52700 : CertTree := (.branch false t88725 [(2,t88726),(6,t88727),(9,t88728)])
theorem t52700_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,0,2,9,0,3] [] [] t52700 = true := by
  dsimp only [t52700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88725_ok,t88726_ok,t88727_ok,t88728_ok]
  decide +kernel
def t52699 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t52699_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,9,2,0,0,3] [] [] t52699 = true := by
  decide +kernel
def t52698 : CertTree := (.conflictDup 2 4 4 6)
theorem t52698_ok : checkTreeNode 12 85 10 [1,4,9,6,7,8,0,2,0,0,3] [] [] t52698 = true := by
  decide +kernel
def t52697 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t52697_ok : checkTreeNode 12 85 10 [1,4,0,6,7,8,0,2,0,0,3] [9] [] t52697 = true := by
  decide +kernel
def t27882 : CertTree := (.conflictDup 7 9 9 11)
theorem t27882_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,0,2,8,7,3] [] [] t27882 = true := by
  decide +kernel
def t27881 : CertTree := (.conflictDup 6 8 9 11)
theorem t27881_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,8,2,0,7,3] [] [] t27881 = true := by
  decide +kernel
def t27880 : CertTree := (.branch false t52739 [(2,t52740),(4,t52741),(6,t52742),(8,t52743)])
theorem t27880_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,0,2,0,7,3] [] [] t27880 = true := by
  dsimp only [t27880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52739_ok,t52740_ok,t52741_ok,t52742_ok,t52743_ok]
  decide +kernel
def t27879 : CertTree := (.branch false t52734 [(2,t52735),(5,t52736),(6,t52737),(8,t52738)])
theorem t27879_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,0,2,0,7,3] [] [] t27879 = true := by
  dsimp only [t27879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52734_ok,t52735_ok,t52736_ok,t52737_ok,t52738_ok]
  decide +kernel
def t27878 : CertTree := (.dual 2 [(1,p 0x132528226962948)] [])
theorem t27878_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,0,2,0,7,3] [] [] t27878 = true := by
  decide +kernel
def t27877 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t27877_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,0,2,0,7,3] [8] [] t27877 = true := by
  decide +kernel
def t27876 : CertTree := (.advance 6 8 t52733)
theorem t27876_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,7,2,0,8,3] [] [] t27876 = true := by
  dsimp only [t27876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52733_ok]
  decide +kernel
def t27875 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t27875_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,7,2,8,0,3] [] [] t27875 = true := by
  decide +kernel
def t27874 : CertTree := (.advance 6 8 t52732)
theorem t27874_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,7,2,0,0,3] [] [] t27874 = true := by
  dsimp only [t27874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52732_ok]
  decide +kernel
def t27873 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t27873_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,7,2,0,0,3] [] [] t27873 = true := by
  decide +kernel
def t27872 : CertTree := (.dual 10000 [(357,p 0x175cb4a05a4e4d11ca40c51852882942),(357,p 0x175cb4a05a4e4d11ca40a51852882942),(715,p 0x2ea92940949c8962948),(1071,p 0x2d4a1a294a)] [])
theorem t27872_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,7,2,0,0,3] [] [] t27872 = true := by
  decide +kernel
def t27871 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t27871_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,7,2,0,0,3] [8] [] t27871 = true := by
  decide +kernel
def t27870 : CertTree := (.branch false t52727 [(2,t52728),(4,t52729),(6,t52730),(8,t52731)])
theorem t27870_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,0,2,0,8,3] [] [] t27870 = true := by
  dsimp only [t27870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52727_ok,t52728_ok,t52729_ok,t52730_ok,t52731_ok]
  decide +kernel
def t27869 : CertTree := (.branch false t52722 [(2,t52723),(4,t52724),(6,t52725),(9,t52726)])
theorem t27869_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,0,2,8,0,3] [] [] t27869 = true := by
  dsimp only [t27869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52722_ok,t52723_ok,t52724_ok,t52725_ok,t52726_ok]
  decide +kernel
def t27868 : CertTree := (.branch false t52717 [(2,t52718),(4,t52719),(8,t52720),(9,t52721)])
theorem t27868_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,8,2,0,0,3] [] [] t27868 = true := by
  dsimp only [t27868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52717_ok,t52718_ok,t52719_ok,t52720_ok,t52721_ok]
  decide +kernel
def t27867 : CertTree := (.branch false t52712 [(2,t52713),(6,t52714),(8,t52715),(9,t52716)])
theorem t27867_ok : checkTreeNode 12 85 9 [1,4,0,6,8,7,0,2,0,0,3] [] [] t27867 = true := by
  dsimp only [t27867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52712_ok,t52713_ok,t52714_ok,t52715_ok,t52716_ok]
  decide +kernel
def t27866 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t27866_ok : checkTreeNode 12 85 9 [1,4,8,6,0,7,0,2,0,0,3] [] [] t27866 = true := by
  decide +kernel
def t27865 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t27865_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,0,2,0,0,3] [8] [] t27865 = true := by
  decide +kernel
def t27864 : CertTree := (.branch false t52707 [(2,t52708),(5,t52709),(6,t52710),(8,t52711)])
theorem t27864_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,0,2,0,8,3] [] [] t27864 = true := by
  dsimp only [t27864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52707_ok,t52708_ok,t52709_ok,t52710_ok,t52711_ok]
  decide +kernel
def t27863 : CertTree := (.branch false t52702 [(2,t52703),(5,t52704),(6,t52705),(9,t52706)])
theorem t27863_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,0,2,8,0,3] [] [] t27863 = true := by
  dsimp only [t27863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52702_ok,t52703_ok,t52704_ok,t52705_ok,t52706_ok]
  decide +kernel
def t27862 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t27862_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,8,2,0,0,3] [] [] t27862 = true := by
  decide +kernel
def t27861 : CertTree := (.branch false t52697 [(2,t52698),(6,t52699),(8,t52700),(9,t52701)])
theorem t27861_ok : checkTreeNode 12 85 9 [1,4,0,6,7,8,0,2,0,0,3] [] [] t27861 = true := by
  dsimp only [t27861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52697_ok,t52698_ok,t52699_ok,t52700_ok,t52701_ok]
  decide +kernel
def t27860 : CertTree := (.conflictDup 0 3 3 5)
theorem t27860_ok : checkTreeNode 12 85 9 [1,4,8,6,7,0,0,2,0,0,3] [] [] t27860 = true := by
  decide +kernel
def t27859 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t27859_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,0,2,0,0,3] [8] [] t27859 = true := by
  decide +kernel
def t14050 : CertTree := (.branch false t27877 [(2,t27878),(4,t27879),(5,t27880),(6,t27881),(8,t27882)])
theorem t14050_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,0,2,0,7,3] [] [] t14050 = true := by
  dsimp only [t14050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27877_ok,t27878_ok,t27879_ok,t27880_ok,t27881_ok,t27882_ok]
  decide +kernel
def t14049 : CertTree := (.dual 9999 [(323,p 0x2e5a922d482e9a2394834518828c2),(322,p 0x2e5a922d482e9a231482c518828c2),(645,p 0x2e5a922d482689a314824418820c2),(968,p 0x294a1a294a)] [])
theorem t14049_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,0,2,7,0,3] [] [] t14049 = true := by
  decide +kernel
def t14048 : CertTree := (.branch false t27871 [(2,t27872),(4,t27873),(5,t27874),(8,t27875),(9,t27876)])
theorem t14048_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,7,2,0,0,3] [] [] t14048 = true := by
  dsimp only [t14048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27871_ok,t27872_ok,t27873_ok,t27874_ok,t27875_ok,t27876_ok]
  decide +kernel
def t14047 : CertTree := (.branch false t27865 [(2,t27866),(4,t27867),(6,t27868),(8,t27869),(9,t27870)])
theorem t14047_ok : checkTreeNode 12 85 8 [1,4,0,6,0,7,0,2,0,0,3] [] [] t14047 = true := by
  dsimp only [t14047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27865_ok,t27866_ok,t27867_ok,t27868_ok,t27869_ok,t27870_ok]
  decide +kernel
def t14046 : CertTree := (.branch false t27859 [(2,t27860),(5,t27861),(6,t27862),(8,t27863),(9,t27864)])
theorem t14046_ok : checkTreeNode 12 85 8 [1,4,0,6,7,0,0,2,0,0,3] [] [] t14046 = true := by
  dsimp only [t14046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27859_ok,t27860_ok,t27861_ok,t27862_ok,t27863_ok,t27864_ok]
  decide +kernel
def t14045 : CertTree := (.dual 10000 [(135,p 0x2eb96941345118a40a51852882942),(1216,p 0xbae5a504d13c62902946),(271,p 0x5d325282289a2948),(675,p 0xb52879a294a)] [])
theorem t14045_ok : checkTreeNode 12 85 8 [1,4,7,6,0,0,0,2,0,0,3] [] [] t14045 = true := by
  decide +kernel
def t14044 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t14044_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,0,2,0,0,3] [7] [] t14044 = true := by
  decide +kernel
def t6441 : CertTree := (.branch false t14044 [(2,t14045),(4,t14046),(5,t14047),(6,t14048),(8,t14049),(9,t14050)])
theorem t6441_ok : checkTreeNode 12 85 7 [1,4,0,6,0,0,0,2,0,0,3] [] [] t6441 = true := by
  dsimp only [t6441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14044_ok,t14045_ok,t14046_ok,t14047_ok,t14048_ok,t14049_ok,t14050_ok]
  decide +kernel
end Pure12L85
