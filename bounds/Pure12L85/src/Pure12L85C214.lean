import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t163589 : CertTree := (.conflictDup 5 8 8 10)
theorem t163589_ok : checkTreeNode 12 85 13 [1,5,0,4,0,8,9,2,12,7,3] [] [] t163589 = true := by
  decide +kernel
def t163588 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t163588_ok : checkTreeNode 12 85 13 [1,5,0,4,12,8,9,2,0,7,3] [] [] t163588 = true := by
  decide +kernel
def t163587 : CertTree := (.conflictDup 1 3 5 7)
theorem t163587_ok : checkTreeNode 12 85 13 [1,5,12,4,0,8,9,2,0,7,3] [] [] t163587 = true := by
  decide +kernel
def t163586 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163586_ok : checkTreeNode 12 85 13 [1,5,0,4,0,8,9,2,0,7,3] [12] [] t163586 = true := by
  decide +kernel
def t163585 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t163585_ok : checkTreeNode 12 85 13 [1,5,0,4,0,10,7,2,12,8,3] [] [] t163585 = true := by
  decide +kernel
def t163584 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t163584_ok : checkTreeNode 12 85 13 [1,5,0,4,12,10,7,2,0,8,3] [] [] t163584 = true := by
  decide +kernel
def t163583 : CertTree := (.conflictDup 1 3 5 7)
theorem t163583_ok : checkTreeNode 12 85 13 [1,5,12,4,0,10,7,2,0,8,3] [] [] t163583 = true := by
  decide +kernel
def t163582 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t163582_ok : checkTreeNode 12 85 13 [1,5,0,4,0,10,7,2,0,8,3] [12] [] t163582 = true := by
  decide +kernel
def t163420 : CertTree := (.conflictDup 3 6 8 11)
theorem t163420_ok : checkTreeNode 12 85 13 [1,9,0,8,6,5,0,2,12,3,4] [] [] t163420 = true := by
  decide +kernel
def t163419 : CertTree := (.conflictDup 3 5 6 8)
theorem t163419_ok : checkTreeNode 12 85 13 [1,9,0,8,6,5,12,2,0,3,4] [] [] t163419 = true := by
  decide +kernel
def t163418 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t163418_ok : checkTreeNode 12 85 13 [1,9,12,8,6,5,0,2,0,3,4] [] [] t163418 = true := by
  decide +kernel
def t163417 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163417_ok : checkTreeNode 12 85 13 [1,9,0,8,6,5,0,2,0,3,4] [12] [] t163417 = true := by
  decide +kernel
def t163416 : CertTree := (.conflictDup 1 3 7 10)
theorem t163416_ok : checkTreeNode 12 85 13 [1,9,8,0,6,5,0,2,12,3,4] [] [] t163416 = true := by
  decide +kernel
def t163415 : CertTree := (.conflictDup 1 3 5 7)
theorem t163415_ok : checkTreeNode 12 85 13 [1,9,8,0,6,5,12,2,0,3,4] [] [] t163415 = true := by
  decide +kernel
def t163414 : CertTree := (.conflictDup 0 3 3 5)
theorem t163414_ok : checkTreeNode 12 85 13 [1,9,8,12,6,5,0,2,0,3,4] [] [] t163414 = true := by
  decide +kernel
def t163413 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163413_ok : checkTreeNode 12 85 13 [1,9,8,0,6,5,0,2,0,3,4] [12] [] t163413 = true := by
  decide +kernel
def t163412 : CertTree := (.conflictDup 3 6 7 11)
theorem t163412_ok : checkTreeNode 12 85 13 [1,8,0,10,6,5,0,2,12,3,4] [] [] t163412 = true := by
  decide +kernel
def t163411 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t163411_ok : checkTreeNode 12 85 13 [1,8,0,10,6,5,12,2,0,3,4] [] [] t163411 = true := by
  decide +kernel
def t163410 : CertTree := (.conflictDup 0 3 3 6)
theorem t163410_ok : checkTreeNode 12 85 13 [1,8,12,10,6,5,0,2,0,3,4] [] [] t163410 = true := by
  decide +kernel
def t163409 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163409_ok : checkTreeNode 12 85 13 [1,8,0,10,6,5,0,2,0,3,4] [12] [] t163409 = true := by
  decide +kernel
def t163408 : CertTree := (.conflictDup 0 3 8 11)
theorem t163408_ok : checkTreeNode 12 85 13 [1,8,10,0,6,5,0,2,12,3,4] [] [] t163408 = true := by
  decide +kernel
def t163407 : CertTree := (.conflictDup 0 3 5 8)
theorem t163407_ok : checkTreeNode 12 85 13 [1,8,10,0,6,5,12,2,0,3,4] [] [] t163407 = true := by
  decide +kernel
def t163406 : CertTree := (.conflictDup 1 3 3 5)
theorem t163406_ok : checkTreeNode 12 85 13 [1,8,10,12,6,5,0,2,0,3,4] [] [] t163406 = true := by
  decide +kernel
def t163405 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163405_ok : checkTreeNode 12 85 13 [1,8,10,0,6,5,0,2,0,3,4] [12] [] t163405 = true := by
  decide +kernel
def t125956 : CertTree := (.branch false t163586 [(2,t163587),(4,t163588),(8,t163589)])
theorem t125956_ok : checkTreeNode 12 85 12 [1,5,0,4,0,8,9,2,0,7,3] [] [] t125956 = true := by
  dsimp only [t125956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163586_ok,t163587_ok,t163588_ok,t163589_ok]
  decide +kernel
def t125955 : CertTree := (.conflictDup 3 6 8 11)
theorem t125955_ok : checkTreeNode 12 85 12 [1,5,0,4,9,8,0,2,11,7,3] [] [] t125955 = true := by
  decide +kernel
def t125954 : CertTree := (.conflictDup 3 5 6 8)
theorem t125954_ok : checkTreeNode 12 85 12 [1,5,0,4,9,8,11,2,0,7,3] [] [] t125954 = true := by
  decide +kernel
def t125953 : CertTree := (.conflictDup 0 3 4 6)
theorem t125953_ok : checkTreeNode 12 85 12 [1,5,11,4,9,8,0,2,0,7,3] [] [] t125953 = true := by
  decide +kernel
def t125952 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125952_ok : checkTreeNode 12 85 12 [1,5,0,4,9,8,0,2,0,7,3] [11] [] t125952 = true := by
  decide +kernel
def t125951 : CertTree := (.conflictDup 3 6 8 11)
theorem t125951_ok : checkTreeNode 12 85 12 [1,5,0,4,8,9,0,2,11,7,3] [] [] t125951 = true := by
  decide +kernel
def t125950 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t125950_ok : checkTreeNode 12 85 12 [1,5,0,4,8,9,11,2,0,7,3] [] [] t125950 = true := by
  decide +kernel
def t125949 : CertTree := (.conflictDup 0 3 4 6)
theorem t125949_ok : checkTreeNode 12 85 12 [1,5,11,4,8,9,0,2,0,7,3] [] [] t125949 = true := by
  decide +kernel
def t125948 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125948_ok : checkTreeNode 12 85 12 [1,5,0,4,8,9,0,2,0,7,3] [11] [] t125948 = true := by
  decide +kernel
def t125947 : CertTree := (.branch false t163582 [(2,t163583),(4,t163584),(8,t163585)])
theorem t125947_ok : checkTreeNode 12 85 12 [1,5,0,4,0,10,7,2,0,8,3] [] [] t125947 = true := by
  dsimp only [t125947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163582_ok,t163583_ok,t163584_ok,t163585_ok]
  decide +kernel
def t125946 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t125946_ok : checkTreeNode 12 85 12 [1,5,0,4,0,7,8,2,11,9,3] [] [] t125946 = true := by
  decide +kernel
def t125945 : CertTree := (.conflictDup 3 5 5 7)
theorem t125945_ok : checkTreeNode 12 85 12 [1,5,0,4,11,7,8,2,0,9,3] [] [] t125945 = true := by
  decide +kernel
def t125944 : CertTree := (.conflictDup 0 3 5 8)
theorem t125944_ok : checkTreeNode 12 85 12 [1,5,11,4,0,7,8,2,0,9,3] [] [] t125944 = true := by
  decide +kernel
def t125943 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125943_ok : checkTreeNode 12 85 12 [1,5,0,4,0,7,8,2,0,9,3] [11] [] t125943 = true := by
  decide +kernel
def t125678 : CertTree := (.branch false t163417 [(2,t163418),(6,t163419),(8,t163420)])
theorem t125678_ok : checkTreeNode 12 85 12 [1,9,0,8,6,5,0,2,0,3,4] [] [] t125678 = true := by
  dsimp only [t125678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163417_ok,t163418_ok,t163419_ok,t163420_ok]
  decide +kernel
def t125677 : CertTree := (.branch false t163413 [(3,t163414),(6,t163415),(8,t163416)])
theorem t125677_ok : checkTreeNode 12 85 12 [1,9,8,0,6,5,0,2,0,3,4] [] [] t125677 = true := by
  dsimp only [t125677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163413_ok,t163414_ok,t163415_ok,t163416_ok]
  decide +kernel
def t125676 : CertTree := (.branch false t163409 [(2,t163410),(6,t163411),(8,t163412)])
theorem t125676_ok : checkTreeNode 12 85 12 [1,8,0,10,6,5,0,2,0,3,4] [] [] t125676 = true := by
  dsimp only [t125676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163409_ok,t163410_ok,t163411_ok,t163412_ok]
  decide +kernel
def t125675 : CertTree := (.branch false t163405 [(3,t163406),(6,t163407),(8,t163408)])
theorem t125675_ok : checkTreeNode 12 85 12 [1,8,10,0,6,5,0,2,0,3,4] [] [] t125675 = true := by
  dsimp only [t125675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163405_ok,t163406_ok,t163407_ok,t163408_ok]
  decide +kernel
def t125674 : CertTree := (.conflictDup 3 5 8 10)
theorem t125674_ok : checkTreeNode 12 85 12 [1,9,0,6,8,5,0,2,11,3,4] [] [] t125674 = true := by
  decide +kernel
def t125673 : CertTree := (.conflictDup 4 6 6 8)
theorem t125673_ok : checkTreeNode 12 85 12 [1,9,0,6,8,5,11,2,0,3,4] [] [] t125673 = true := by
  decide +kernel
def t125672 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t125672_ok : checkTreeNode 12 85 12 [1,9,11,6,8,5,0,2,0,3,4] [] [] t125672 = true := by
  decide +kernel
def t125671 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125671_ok : checkTreeNode 12 85 12 [1,9,0,6,8,5,0,2,0,3,4] [11] [] t125671 = true := by
  decide +kernel
def t125670 : CertTree := (.conflictDup 0 3 8 11)
theorem t125670_ok : checkTreeNode 12 85 12 [1,9,8,6,0,5,0,2,11,3,4] [] [] t125670 = true := by
  decide +kernel
def t125669 : CertTree := (.conflictDup 0 3 5 8)
theorem t125669_ok : checkTreeNode 12 85 12 [1,9,8,6,0,5,11,2,0,3,4] [] [] t125669 = true := by
  decide +kernel
def t125668 : CertTree := (.conflictDup 1 3 3 5)
theorem t125668_ok : checkTreeNode 12 85 12 [1,9,8,6,11,5,0,2,0,3,4] [] [] t125668 = true := by
  decide +kernel
def t125667 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125667_ok : checkTreeNode 12 85 12 [1,9,8,6,0,5,0,2,0,3,4] [11] [] t125667 = true := by
  decide +kernel
def t125666 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t125666_ok : checkTreeNode 12 85 12 [1,8,0,6,0,5,10,2,11,3,4] [] [] t125666 = true := by
  decide +kernel
def t125665 : CertTree := (.conflictDup 3 5 5 8)
theorem t125665_ok : checkTreeNode 12 85 12 [1,8,0,6,11,5,10,2,0,3,4] [] [] t125665 = true := by
  decide +kernel
def t125664 : CertTree := (.conflictDup 2 4 5 8)
theorem t125664_ok : checkTreeNode 12 85 12 [1,8,11,6,0,5,10,2,0,3,4] [] [] t125664 = true := by
  decide +kernel
def t125663 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t125663_ok : checkTreeNode 12 85 12 [1,8,0,6,0,5,10,2,0,3,4] [11] [] t125663 = true := by
  decide +kernel
def t125662 : CertTree := (.conflictDup 3 5 7 10)
theorem t125662_ok : checkTreeNode 12 85 12 [1,8,0,6,10,5,0,2,11,3,4] [] [] t125662 = true := by
  decide +kernel
def t125661 : CertTree := (.conflictDup 3 5 5 7)
theorem t125661_ok : checkTreeNode 12 85 12 [1,8,0,6,10,5,11,2,0,3,4] [] [] t125661 = true := by
  decide +kernel
def t125660 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t125660_ok : checkTreeNode 12 85 12 [1,8,11,6,10,5,0,2,0,3,4] [] [] t125660 = true := by
  decide +kernel
def t125659 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t125659_ok : checkTreeNode 12 85 12 [1,8,0,6,10,5,0,2,0,3,4] [11] [] t125659 = true := by
  decide +kernel
def t125658 : CertTree := (.conflictDup 1 3 8 11)
theorem t125658_ok : checkTreeNode 12 85 12 [1,8,10,6,0,5,0,2,11,3,4] [] [] t125658 = true := by
  decide +kernel
def t125657 : CertTree := (.conflictDup 1 3 5 8)
theorem t125657_ok : checkTreeNode 12 85 12 [1,8,10,6,0,5,11,2,0,3,4] [] [] t125657 = true := by
  decide +kernel
def t125656 : CertTree := (.conflictDup 2 4 4 6)
theorem t125656_ok : checkTreeNode 12 85 12 [1,8,10,6,11,5,0,2,0,3,4] [] [] t125656 = true := by
  decide +kernel
def t125655 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125655_ok : checkTreeNode 12 85 12 [1,8,10,6,0,5,0,2,0,3,4] [11] [] t125655 = true := by
  decide +kernel
def t125654 : CertTree := (.conflictDup 0 3 7 10)
theorem t125654_ok : checkTreeNode 12 85 12 [1,9,6,0,8,5,0,2,11,3,4] [] [] t125654 = true := by
  decide +kernel
def t125653 : CertTree := (.conflictDup 4 6 6 8)
theorem t125653_ok : checkTreeNode 12 85 12 [1,9,6,0,8,5,11,2,0,3,4] [] [] t125653 = true := by
  decide +kernel
def t125652 : CertTree := (.dual 9998 [(385,p 0x5cb4a0990730839439c8),(1153,p 0x2e5a5044839841ca),(385,p 0x4a52)] [])
theorem t125652_ok : checkTreeNode 12 85 12 [1,9,6,11,8,5,0,2,0,3,4] [] [] t125652 = true := by
  decide +kernel
def t125651 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125651_ok : checkTreeNode 12 85 12 [1,9,6,0,8,5,0,2,0,3,4] [11] [] t125651 = true := by
  decide +kernel
def t125650 : CertTree := (.conflictDup 2 4 8 10)
theorem t125650_ok : checkTreeNode 12 85 12 [1,9,6,8,0,5,0,2,11,3,4] [] [] t125650 = true := by
  decide +kernel
def t125649 : CertTree := (.conflictDup 0 3 5 7)
theorem t125649_ok : checkTreeNode 12 85 12 [1,9,6,8,0,5,11,2,0,3,4] [] [] t125649 = true := by
  decide +kernel
def t125648 : CertTree := (.conflictDup 0 3 4 6)
theorem t125648_ok : checkTreeNode 12 85 12 [1,9,6,8,11,5,0,2,0,3,4] [] [] t125648 = true := by
  decide +kernel
def t125647 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125647_ok : checkTreeNode 12 85 12 [1,9,6,8,0,5,0,2,0,3,4] [11] [] t125647 = true := by
  decide +kernel
def t125646 : CertTree := (.conflictDup 1 3 8 10)
theorem t125646_ok : checkTreeNode 12 85 12 [1,8,6,10,0,5,0,2,11,3,4] [] [] t125646 = true := by
  decide +kernel
def t125645 : CertTree := (.conflictDup 2 4 5 7)
theorem t125645_ok : checkTreeNode 12 85 12 [1,8,6,10,0,5,11,2,0,3,4] [] [] t125645 = true := by
  decide +kernel
def t125644 : CertTree := (.conflictDup 2 4 4 6)
theorem t125644_ok : checkTreeNode 12 85 12 [1,8,6,10,11,5,0,2,0,3,4] [] [] t125644 = true := by
  decide +kernel
def t125643 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t125643_ok : checkTreeNode 12 85 12 [1,8,6,10,0,5,0,2,0,3,4] [11] [] t125643 = true := by
  decide +kernel
def t88973 : CertTree := (.advance 6 8 t125956)
theorem t88973_ok : checkTreeNode 12 85 11 [1,5,0,4,0,8,9,2,0,7,3] [] [] t88973 = true := by
  dsimp only [t88973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125956_ok]
  decide +kernel
def t88972 : CertTree := (.branch false t125952 [(2,t125953),(6,t125954),(8,t125955)])
theorem t88972_ok : checkTreeNode 12 85 11 [1,5,0,4,9,8,0,2,0,7,3] [] [] t88972 = true := by
  dsimp only [t88972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125952_ok,t125953_ok,t125954_ok,t125955_ok]
  decide +kernel
def t88971 : CertTree := (.branch false t125948 [(2,t125949),(6,t125950),(8,t125951)])
theorem t88971_ok : checkTreeNode 12 85 11 [1,5,0,4,8,9,0,2,0,7,3] [] [] t88971 = true := by
  dsimp only [t88971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125948_ok,t125949_ok,t125950_ok,t125951_ok]
  decide +kernel
def t88970 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t88970_ok : checkTreeNode 12 85 11 [1,5,0,4,0,0,7,2,10,8,3] [] [] t88970 = true := by
  decide +kernel
def t88969 : CertTree := (.advance 9 11 t125947)
theorem t88969_ok : checkTreeNode 12 85 11 [1,5,0,4,0,10,7,2,0,8,3] [] [] t88969 = true := by
  dsimp only [t88969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125947_ok]
  decide +kernel
def t88968 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t88968_ok : checkTreeNode 12 85 11 [1,5,0,4,10,0,7,2,0,8,3] [] [] t88968 = true := by
  decide +kernel
def t88967 : CertTree := (.dual 10000 [(417,p 0x5cb4a05a4e4d120a40a51852882942),(416,p 0x5cb4a05a4e4d118a40a51852882942),(834,p 0x4c94a08962948)] [])
theorem t88967_ok : checkTreeNode 12 85 11 [1,5,10,4,0,0,7,2,0,8,3] [] [] t88967 = true := by
  decide +kernel
def t88966 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t88966_ok : checkTreeNode 12 85 11 [1,5,0,4,0,0,7,2,0,8,3] [10] [] t88966 = true := by
  decide +kernel
def t88965 : CertTree := (.conflictDup 3 6 7 10)
theorem t88965_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,0,2,10,8,3] [] [] t88965 = true := by
  decide +kernel
def t88964 : CertTree := (.dual 20 [(1,p 0xb96940b49c4a4c34518828c2),(1,p 0xb96940b49c4a4c2c518828c2)] [])
theorem t88964_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,10,2,0,8,3] [] [] t88964 = true := by
  decide +kernel
def t88963 : CertTree := (.conflictDup 0 3 4 6)
theorem t88963_ok : checkTreeNode 12 85 11 [1,5,10,4,9,7,0,2,0,8,3] [] [] t88963 = true := by
  decide +kernel
def t88962 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t88962_ok : checkTreeNode 12 85 11 [1,5,0,4,9,7,0,2,0,8,3] [10] [] t88962 = true := by
  decide +kernel
def t88961 : CertTree := (.branch false t125943 [(2,t125944),(4,t125945),(8,t125946)])
theorem t88961_ok : checkTreeNode 12 85 11 [1,5,0,4,0,7,8,2,0,9,3] [] [] t88961 = true := by
  dsimp only [t88961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125943_ok,t125944_ok,t125945_ok,t125946_ok]
  decide +kernel
def t88724 : CertTree := (.advance 4 6 t125678)
theorem t88724_ok : checkTreeNode 12 85 11 [1,9,0,8,6,5,0,2,0,3,4] [] [] t88724 = true := by
  dsimp only [t88724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125678_ok]
  decide +kernel
def t88723 : CertTree := (.advance 4 6 t125677)
theorem t88723_ok : checkTreeNode 12 85 11 [1,9,8,0,6,5,0,2,0,3,4] [] [] t88723 = true := by
  dsimp only [t88723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125677_ok]
  decide +kernel
def t88722 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t88722_ok : checkTreeNode 12 85 11 [1,8,0,0,6,5,0,2,10,3,4] [] [] t88722 = true := by
  decide +kernel
def t88721 : CertTree := (.dual 10003 [(1429,p 0x172d2812938d24318818c2),(4285,p 0x1218c6)] [])
theorem t88721_ok : checkTreeNode 12 85 11 [1,8,0,0,6,5,10,2,0,3,4] [] [] t88721 = true := by
  decide +kernel
def t88720 : CertTree := (.advance 4 6 t125676)
theorem t88720_ok : checkTreeNode 12 85 11 [1,8,0,10,6,5,0,2,0,3,4] [] [] t88720 = true := by
  dsimp only [t88720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125676_ok]
  decide +kernel
def t88719 : CertTree := (.advance 4 6 t125675)
theorem t88719_ok : checkTreeNode 12 85 11 [1,8,10,0,6,5,0,2,0,3,4] [] [] t88719 = true := by
  dsimp only [t88719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125675_ok]
  decide +kernel
def t88718 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88718_ok : checkTreeNode 12 85 11 [1,8,0,0,6,5,0,2,0,3,4] [10] [] t88718 = true := by
  decide +kernel
def t88717 : CertTree := (.branch false t125671 [(2,t125672),(6,t125673),(8,t125674)])
theorem t88717_ok : checkTreeNode 12 85 11 [1,9,0,6,8,5,0,2,0,3,4] [] [] t88717 = true := by
  dsimp only [t88717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125671_ok,t125672_ok,t125673_ok,t125674_ok]
  decide +kernel
def t88716 : CertTree := (.branch false t125667 [(4,t125668),(6,t125669),(8,t125670)])
theorem t88716_ok : checkTreeNode 12 85 11 [1,9,8,6,0,5,0,2,0,3,4] [] [] t88716 = true := by
  dsimp only [t88716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125667_ok,t125668_ok,t125669_ok,t125670_ok]
  decide +kernel
def t88715 : CertTree := (.dual 8 [(1,p 0x1120e61a314824418820c2),(1,p 0x2241cc34629020c6)] [])
theorem t88715_ok : checkTreeNode 12 85 11 [1,8,0,6,0,5,0,2,10,3,4] [] [] t88715 = true := by
  decide +kernel
def t88714 : CertTree := (.branch false t125663 [(2,t125664),(4,t125665),(8,t125666)])
theorem t88714_ok : checkTreeNode 12 85 11 [1,8,0,6,0,5,10,2,0,3,4] [] [] t88714 = true := by
  dsimp only [t88714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125663_ok,t125664_ok,t125665_ok,t125666_ok]
  decide +kernel
def t88713 : CertTree := (.branch false t125659 [(2,t125660),(6,t125661),(8,t125662)])
theorem t88713_ok : checkTreeNode 12 85 11 [1,8,0,6,10,5,0,2,0,3,4] [] [] t88713 = true := by
  dsimp only [t88713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125659_ok,t125660_ok,t125661_ok,t125662_ok]
  decide +kernel
def t88712 : CertTree := (.branch false t125655 [(4,t125656),(6,t125657),(8,t125658)])
theorem t88712_ok : checkTreeNode 12 85 11 [1,8,10,6,0,5,0,2,0,3,4] [] [] t88712 = true := by
  dsimp only [t88712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125655_ok,t125656_ok,t125657_ok,t125658_ok]
  decide +kernel
def t88711 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t88711_ok : checkTreeNode 12 85 11 [1,8,0,6,0,5,0,2,0,3,4] [10] [] t88711 = true := by
  decide +kernel
def t88710 : CertTree := (.branch false t125651 [(3,t125652),(6,t125653),(8,t125654)])
theorem t88710_ok : checkTreeNode 12 85 11 [1,9,6,0,8,5,0,2,0,3,4] [] [] t88710 = true := by
  dsimp only [t88710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125651_ok,t125652_ok,t125653_ok,t125654_ok]
  decide +kernel
def t88709 : CertTree := (.branch false t125647 [(4,t125648),(6,t125649),(8,t125650)])
theorem t88709_ok : checkTreeNode 12 85 11 [1,9,6,8,0,5,0,2,0,3,4] [] [] t88709 = true := by
  dsimp only [t88709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125647_ok,t125648_ok,t125649_ok,t125650_ok]
  decide +kernel
def t88708 : CertTree := (.conflictDup 0 3 7 10)
theorem t88708_ok : checkTreeNode 12 85 11 [1,8,6,0,0,5,0,2,10,3,4] [] [] t88708 = true := by
  decide +kernel
def t88707 : CertTree := (.conflictDup 0 3 5 7)
theorem t88707_ok : checkTreeNode 12 85 11 [1,8,6,0,0,5,10,2,0,3,4] [] [] t88707 = true := by
  decide +kernel
def t88706 : CertTree := (.conflictDup 0 3 4 6)
theorem t88706_ok : checkTreeNode 12 85 11 [1,8,6,0,10,5,0,2,0,3,4] [] [] t88706 = true := by
  decide +kernel
def t88705 : CertTree := (.branch false t125643 [(4,t125644),(6,t125645),(8,t125646)])
theorem t88705_ok : checkTreeNode 12 85 11 [1,8,6,10,0,5,0,2,0,3,4] [] [] t88705 = true := by
  dsimp only [t88705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125643_ok,t125644_ok,t125645_ok,t125646_ok]
  decide +kernel
def t88704 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t88704_ok : checkTreeNode 12 85 11 [1,8,6,0,0,5,0,2,0,3,4] [10] [] t88704 = true := by
  decide +kernel
def t52937 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t52937_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,0,2,9,7,3] [] [] t52937 = true := by
  decide +kernel
def t52936 : CertTree := (.advance 9 11 t88973)
theorem t52936_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,9,2,0,7,3] [] [] t52936 = true := by
  dsimp only [t52936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88973_ok]
  decide +kernel
def t52935 : CertTree := (.advance 9 11 t88972)
theorem t52935_ok : checkTreeNode 12 85 10 [1,5,0,4,9,8,0,2,0,7,3] [] [] t52935 = true := by
  dsimp only [t52935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88972_ok]
  decide +kernel
def t52934 : CertTree := (.dual 8 [(1,p 0x172d282241cc3462902946),(1,p 0x992941120e61a2948)] [])
theorem t52934_ok : checkTreeNode 12 85 10 [1,5,9,4,0,8,0,2,0,7,3] [] [] t52934 = true := by
  decide +kernel
def t52933 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52933_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,0,2,0,7,3] [9] [] t52933 = true := by
  decide +kernel
def t52932 : CertTree := (.dual 10003 [(1429,p 0x1344631431882c418820c2),(2857,p 0x1e318c)] [])
theorem t52932_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,0,2,9,7,3] [] [] t52932 = true := by
  decide +kernel
def t52931 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t52931_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,9,2,0,7,3] [] [] t52931 = true := by
  decide +kernel
def t52930 : CertTree := (.advance 9 11 t88971)
theorem t52930_ok : checkTreeNode 12 85 10 [1,5,0,4,8,9,0,2,0,7,3] [] [] t52930 = true := by
  dsimp only [t52930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88971_ok]
  decide +kernel
def t52929 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t52929_ok : checkTreeNode 12 85 10 [1,5,9,4,8,0,0,2,0,7,3] [] [] t52929 = true := by
  decide +kernel
def t52928 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t52928_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,0,2,0,7,3] [9] [] t52928 = true := by
  decide +kernel
def t52927 : CertTree := (.branch false t88966 [(2,t88967),(4,t88968),(5,t88969),(8,t88970)])
theorem t52927_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,7,2,0,8,3] [] [] t52927 = true := by
  dsimp only [t52927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88966_ok,t88967_ok,t88968_ok,t88969_ok,t88970_ok]
  decide +kernel
def t52926 : CertTree := (.conflictDup 7 9 9 11)
theorem t52926_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,0,2,9,8,3] [] [] t52926 = true := by
  decide +kernel
def t52925 : CertTree := (.conflictDup 6 8 9 11)
theorem t52925_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,9,2,0,8,3] [] [] t52925 = true := by
  decide +kernel
def t52924 : CertTree := (.branch false t88962 [(2,t88963),(6,t88964),(8,t88965)])
theorem t52924_ok : checkTreeNode 12 85 10 [1,5,0,4,9,7,0,2,0,8,3] [] [] t52924 = true := by
  dsimp only [t52924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88962_ok,t88963_ok,t88964_ok,t88965_ok]
  decide +kernel
def t52923 : CertTree := (.dual 8 [(1,p 0x172d282241cc3462902946),(1,p 0x992941120e61a2948)] [])
theorem t52923_ok : checkTreeNode 12 85 10 [1,5,9,4,0,7,0,2,0,8,3] [] [] t52923 = true := by
  decide +kernel
def t52922 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t52922_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,0,2,0,8,3] [9] [] t52922 = true := by
  decide +kernel
def t52921 : CertTree := (.advance 6 8 t88961)
theorem t52921_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,8,2,0,9,3] [] [] t52921 = true := by
  dsimp only [t52921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88961_ok]
  decide +kernel
def t52920 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t52920_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,8,2,9,0,3] [] [] t52920 = true := by
  decide +kernel
def t52919 : CertTree := (.dual 9999 [(172,p 0x5d72d2816938a4984a4a34518828c2),(518,p 0x2eb96940b49c4a4c34518828c2),(172,p 0x2eb96940b49c4a4c2c518828c2),(517,p 0xba64a501c318818c2)] [])
theorem t52919_ok : checkTreeNode 12 85 10 [1,5,0,4,9,7,8,2,0,0,3] [] [] t52919 = true := by
  decide +kernel
def t52918 : CertTree := (.conflictDup 0 3 5 7)
theorem t52918_ok : checkTreeNode 12 85 10 [1,5,9,4,0,7,8,2,0,0,3] [] [] t52918 = true := by
  decide +kernel
def t52917 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t52917_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,8,2,0,0,3] [9] [] t52917 = true := by
  decide +kernel
def t52916 : CertTree := (.conflictDup 3 5 9 11)
theorem t52916_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,0,2,0,9,3] [] [] t52916 = true := by
  decide +kernel
def t52915 : CertTree := (.dual 10001 [(645,p 0xb96a48b520b92730939441c834618830c2),(323,p 0x2e5a922d482641cc2c418820c2)] [])
theorem t52915_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,0,2,9,0,3] [] [] t52915 = true := by
  decide +kernel
def t52914 : CertTree := (.dual 9999 [(172,p 0x5d72d2816938a4984a4a34518828c2),(518,p 0x2eb96940b49c4a4c34518828c2),(172,p 0x2eb96940b49c4a4c2c518828c2),(517,p 0xba64a501c318818c2)] [])
theorem t52914_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,9,2,0,0,3] [] [] t52914 = true := by
  decide +kernel
def t52913 : CertTree := (.conflictDup 0 3 4 6)
theorem t52913_ok : checkTreeNode 12 85 10 [1,5,9,4,8,7,0,2,0,0,3] [] [] t52913 = true := by
  decide +kernel
def t52912 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t52912_ok : checkTreeNode 12 85 10 [1,5,0,4,8,7,0,2,0,0,3] [9] [] t52912 = true := by
  decide +kernel
def t52696 : CertTree := (.conflictDup 3 5 7 10)
theorem t52696_ok : checkTreeNode 12 85 10 [1,0,0,8,6,5,0,2,9,3,4] [] [] t52696 = true := by
  decide +kernel
def t52695 : CertTree := (.conflictDup 4 6 6 8)
theorem t52695_ok : checkTreeNode 12 85 10 [1,0,0,8,6,5,9,2,0,3,4] [] [] t52695 = true := by
  decide +kernel
def t52694 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t52694_ok : checkTreeNode 12 85 10 [1,0,9,8,6,5,0,2,0,3,4] [] [] t52694 = true := by
  decide +kernel
def t52693 : CertTree := (.advance 0 2 t88724)
theorem t52693_ok : checkTreeNode 12 85 10 [1,9,0,8,6,5,0,2,0,3,4] [] [] t52693 = true := by
  dsimp only [t52693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88724_ok]
  decide +kernel
def t52692 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t52692_ok : checkTreeNode 12 85 10 [1,0,0,8,6,5,0,2,0,3,4] [9] [] t52692 = true := by
  decide +kernel
def t52691 : CertTree := (.conflictDup 4 6 7 9)
theorem t52691_ok : checkTreeNode 12 85 10 [1,0,8,0,6,5,0,2,9,3,4] [] [] t52691 = true := by
  decide +kernel
def t52690 : CertTree := (.conflictDup 4 6 6 8)
theorem t52690_ok : checkTreeNode 12 85 10 [1,0,8,0,6,5,9,2,0,3,4] [] [] t52690 = true := by
  decide +kernel
def t52689 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t52689_ok : checkTreeNode 12 85 10 [1,0,8,9,6,5,0,2,0,3,4] [] [] t52689 = true := by
  decide +kernel
def t52688 : CertTree := (.advance 0 2 t88723)
theorem t52688_ok : checkTreeNode 12 85 10 [1,9,8,0,6,5,0,2,0,3,4] [] [] t52688 = true := by
  dsimp only [t52688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88723_ok]
  decide +kernel
def t52687 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t52687_ok : checkTreeNode 12 85 10 [1,0,8,0,6,5,0,2,0,3,4] [9] [] t52687 = true := by
  decide +kernel
def t52686 : CertTree := (.branch false t88718 [(2,t88719),(3,t88720),(6,t88721),(8,t88722)])
theorem t52686_ok : checkTreeNode 12 85 10 [1,8,0,0,6,5,0,2,0,3,4] [] [] t52686 = true := by
  dsimp only [t52686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88718_ok,t88719_ok,t88720_ok,t88721_ok,t88722_ok]
  decide +kernel
def t52685 : CertTree := (.conflictDup 3 5 7 10)
theorem t52685_ok : checkTreeNode 12 85 10 [1,0,0,6,8,5,0,2,9,3,4] [] [] t52685 = true := by
  decide +kernel
def t52684 : CertTree := (.conflictDup 3 5 5 7)
theorem t52684_ok : checkTreeNode 12 85 10 [1,0,0,6,8,5,9,2,0,3,4] [] [] t52684 = true := by
  decide +kernel
def t52683 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t52683_ok : checkTreeNode 12 85 10 [1,0,9,6,8,5,0,2,0,3,4] [] [] t52683 = true := by
  decide +kernel
def t52682 : CertTree := (.advance 0 2 t88717)
theorem t52682_ok : checkTreeNode 12 85 10 [1,9,0,6,8,5,0,2,0,3,4] [] [] t52682 = true := by
  dsimp only [t52682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88717_ok]
  decide +kernel
def t52681 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t52681_ok : checkTreeNode 12 85 10 [1,0,0,6,8,5,0,2,0,3,4] [9] [] t52681 = true := by
  decide +kernel
def t52680 : CertTree := (.conflictDup 2 4 7 10)
theorem t52680_ok : checkTreeNode 12 85 10 [1,0,8,6,0,5,0,2,9,3,4] [] [] t52680 = true := by
  decide +kernel
def t52679 : CertTree := (.conflictDup 2 4 5 7)
theorem t52679_ok : checkTreeNode 12 85 10 [1,0,8,6,0,5,9,2,0,3,4] [] [] t52679 = true := by
  decide +kernel
def t52678 : CertTree := (.conflictDup 2 4 4 6)
theorem t52678_ok : checkTreeNode 12 85 10 [1,0,8,6,9,5,0,2,0,3,4] [] [] t52678 = true := by
  decide +kernel
def t52677 : CertTree := (.advance 0 2 t88716)
theorem t52677_ok : checkTreeNode 12 85 10 [1,9,8,6,0,5,0,2,0,3,4] [] [] t52677 = true := by
  dsimp only [t52677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88716_ok]
  decide +kernel
def t52676 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t52676_ok : checkTreeNode 12 85 10 [1,0,8,6,0,5,0,2,0,3,4] [9] [] t52676 = true := by
  decide +kernel
def t52675 : CertTree := (.branch false t88711 [(2,t88712),(4,t88713),(6,t88714),(8,t88715)])
theorem t52675_ok : checkTreeNode 12 85 10 [1,8,0,6,0,5,0,2,0,3,4] [] [] t52675 = true := by
  dsimp only [t52675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88711_ok,t88712_ok,t88713_ok,t88714_ok,t88715_ok]
  decide +kernel
def t52674 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t52674_ok : checkTreeNode 12 85 10 [1,0,6,0,8,5,0,2,9,3,4] [] [] t52674 = true := by
  decide +kernel
def t52673 : CertTree := (.dual 9998 [(333,p 0x5cb4a05a4e2d2614929120831a3082),(667,p 0x172d2814938d1483122082),(1333,p 0xa1082)] [])
theorem t52673_ok : checkTreeNode 12 85 10 [1,0,6,0,8,5,9,2,0,3,4] [] [] t52673 = true := by
  decide +kernel
def t52672 : CertTree := (.dual 10000 [(227,p 0x2e5a505cb39851ca20e41a3082),(682,p 0x172d282241cc20e5122082),(455,p 0x172d282241cc1ce50e1882)] [])
theorem t52672_ok : checkTreeNode 12 85 10 [1,0,6,9,8,5,0,2,0,3,4] [] [] t52672 = true := by
  decide +kernel
def t52671 : CertTree := (.advance 0 2 t88710)
theorem t52671_ok : checkTreeNode 12 85 10 [1,9,6,0,8,5,0,2,0,3,4] [] [] t52671 = true := by
  dsimp only [t52671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88710_ok]
  decide +kernel
def t52670 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t52670_ok : checkTreeNode 12 85 10 [1,0,6,0,8,5,0,2,0,3,4] [9] [] t52670 = true := by
  decide +kernel
def t52669 : CertTree := (.conflictDup 2 4 7 10)
theorem t52669_ok : checkTreeNode 12 85 10 [1,0,6,8,0,5,0,2,9,3,4] [] [] t52669 = true := by
  decide +kernel
def t52668 : CertTree := (.conflictDup 2 4 5 7)
theorem t52668_ok : checkTreeNode 12 85 10 [1,0,6,8,0,5,9,2,0,3,4] [] [] t52668 = true := by
  decide +kernel
def t52667 : CertTree := (.conflictDup 2 4 4 6)
theorem t52667_ok : checkTreeNode 12 85 10 [1,0,6,8,9,5,0,2,0,3,4] [] [] t52667 = true := by
  decide +kernel
def t52666 : CertTree := (.advance 0 2 t88709)
theorem t52666_ok : checkTreeNode 12 85 10 [1,9,6,8,0,5,0,2,0,3,4] [] [] t52666 = true := by
  dsimp only [t52666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88709_ok]
  decide +kernel
def t52665 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t52665_ok : checkTreeNode 12 85 10 [1,0,6,8,0,5,0,2,0,3,4] [9] [] t52665 = true := by
  decide +kernel
def t52664 : CertTree := (.branch false t88704 [(3,t88705),(4,t88706),(6,t88707),(8,t88708)])
theorem t52664_ok : checkTreeNode 12 85 10 [1,8,6,0,0,5,0,2,0,3,4] [] [] t52664 = true := by
  dsimp only [t52664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88704_ok,t88705_ok,t88706_ok,t88707_ok,t88708_ok]
  decide +kernel
def t28038 : CertTree := (.conflictDup 7 9 9 11)
theorem t28038_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,0,2,8,7,3] [] [] t28038 = true := by
  decide +kernel
def t28037 : CertTree := (.conflictDup 6 8 9 11)
theorem t28037_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,8,2,0,7,3] [] [] t28037 = true := by
  decide +kernel
def t28036 : CertTree := (.branch false t52933 [(2,t52934),(4,t52935),(6,t52936),(8,t52937)])
theorem t28036_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,0,2,0,7,3] [] [] t28036 = true := by
  dsimp only [t28036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52933_ok,t52934_ok,t52935_ok,t52936_ok,t52937_ok]
  decide +kernel
def t28035 : CertTree := (.branch false t52928 [(2,t52929),(5,t52930),(6,t52931),(8,t52932)])
theorem t28035_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,0,2,0,7,3] [] [] t28035 = true := by
  dsimp only [t28035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52928_ok,t52929_ok,t52930_ok,t52931_ok,t52932_ok]
  decide +kernel
def t28034 : CertTree := (.dual 10001 [(968,p 0xb96941344d18a40a51852882942),(645,p 0x1729282289a2948),(1290,p 0x89a294a),(1291,p 0x318c)] [])
theorem t28034_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,0,2,0,7,3] [] [] t28034 = true := by
  decide +kernel
def t28033 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t28033_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,0,2,0,7,3] [8] [] t28033 = true := by
  decide +kernel
def t28032 : CertTree := (.advance 6 8 t52927)
theorem t28032_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,7,2,0,8,3] [] [] t28032 = true := by
  dsimp only [t28032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52927_ok]
  decide +kernel
def t28031 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t28031_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,7,2,8,0,3] [] [] t28031 = true := by
  decide +kernel
def t28030 : CertTree := (.dual 10002 [(667,p 0x175cb4a05a4e252622414834518828c2),(444,p 0xbae5a5025271a314824418820c2),(111,p 0x5d3252816294824418820c2),(1778,p 0x5294)] [])
theorem t28030_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,7,2,0,0,3] [] [] t28030 = true := by
  decide +kernel
def t28029 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t28029_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,7,2,0,0,3] [] [] t28029 = true := by
  decide +kernel
def t28028 : CertTree := (.dual 10000 [(357,p 0x175cb4a05a4e4d11ca40c51852882942),(357,p 0x175cb4a05a4e4d11ca40a51852882942),(715,p 0x2ea92940949c8962948),(1071,p 0x2d4a1a294a)] [])
theorem t28028_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,7,2,0,0,3] [] [] t28028 = true := by
  decide +kernel
def t28027 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t28027_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,7,2,0,0,3] [8] [] t28027 = true := by
  decide +kernel
def t28026 : CertTree := (.branch false t52922 [(2,t52923),(4,t52924),(6,t52925),(8,t52926)])
theorem t28026_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,0,2,0,8,3] [] [] t28026 = true := by
  dsimp only [t28026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52922_ok,t52923_ok,t52924_ok,t52925_ok,t52926_ok]
  decide +kernel
def t28025 : CertTree := (.dual 10003 [(278,p 0x172d4916a4172ce626494834618830c2),(1111,p 0x172d4916a41320e61a314824418820c2),(555,p 0xa528294a)] [])
theorem t28025_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,0,2,8,0,3] [] [] t28025 = true := by
  decide +kernel
def t28024 : CertTree := (.branch false t52917 [(2,t52918),(4,t52919),(8,t52920),(9,t52921)])
theorem t28024_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,8,2,0,0,3] [] [] t28024 = true := by
  dsimp only [t28024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52917_ok,t52918_ok,t52919_ok,t52920_ok,t52921_ok]
  decide +kernel
def t28023 : CertTree := (.branch false t52912 [(2,t52913),(6,t52914),(8,t52915),(9,t52916)])
theorem t28023_ok : checkTreeNode 12 85 9 [1,5,0,4,8,7,0,2,0,0,3] [] [] t28023 = true := by
  dsimp only [t28023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52912_ok,t52913_ok,t52914_ok,t52915_ok,t52916_ok]
  decide +kernel
def t28022 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t28022_ok : checkTreeNode 12 85 9 [1,5,8,4,0,7,0,2,0,0,3] [] [] t28022 = true := by
  decide +kernel
def t28021 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t28021_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,0,2,0,0,3] [8] [] t28021 = true := by
  decide +kernel
def t28020 : CertTree := (.conflictDup 3 5 9 11)
theorem t28020_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,0,2,0,8,3] [] [] t28020 = true := by
  decide +kernel
def t28019 : CertTree := (.dual 10000 [(517,p 0x172d4916a4174c8314418834518828c2),(690,p 0x172d4916a41344631431882c418820c2),(345,p 0x2d4a1e318c),(517,p 0xb528318c)] [])
theorem t28019_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,0,2,8,0,3] [] [] t28019 = true := by
  decide +kernel
def t28018 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t28018_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,8,2,0,0,3] [] [] t28018 = true := by
  decide +kernel
def t28017 : CertTree := (.dual 10001 [(645,p 0x175cb4a0b92730939441c834618830c2),(323,p 0x5d72d282641cc2c418820c2),(322,p 0xba64a50)] [])
theorem t28017_ok : checkTreeNode 12 85 9 [1,5,0,4,7,8,0,2,0,0,3] [] [] t28017 = true := by
  decide +kernel
def t28016 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t28016_ok : checkTreeNode 12 85 9 [1,5,8,4,7,0,0,2,0,0,3] [] [] t28016 = true := by
  decide +kernel
def t28015 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t28015_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,0,2,0,0,3] [8] [] t28015 = true := by
  decide +kernel
def t27852 : CertTree := (.conflictDup 4 6 8 10)
theorem t27852_ok : checkTreeNode 12 85 9 [1,0,0,0,6,5,0,2,8,3,4] [] [] t27852 = true := by
  decide +kernel
def t27851 : CertTree := (.dual 10005 [(429,p 0xb96940b49c5a4c2d252289a3082),(238,p 0xb96940b49c5a4c2d25226962882),(285,p 0x1238a1082),(1334,p 0x38a1082),(285,p 0xa1082)] [])
theorem t27851_ok : checkTreeNode 12 85 9 [1,0,0,0,6,5,8,2,0,3,4] [] [] t27851 = true := by
  decide +kernel
def t27850 : CertTree := (.branch false t52692 [(1,t52693),(2,t52694),(6,t52695),(8,t52696)])
theorem t27850_ok : checkTreeNode 12 85 9 [1,0,0,8,6,5,0,2,0,3,4] [] [] t27850 = true := by
  dsimp only [t27850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52692_ok,t52693_ok,t52694_ok,t52695_ok,t52696_ok]
  decide +kernel
def t27849 : CertTree := (.branch false t52687 [(1,t52688),(3,t52689),(6,t52690),(8,t52691)])
theorem t27849_ok : checkTreeNode 12 85 9 [1,0,8,0,6,5,0,2,0,3,4] [] [] t27849 = true := by
  dsimp only [t27849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52687_ok,t52688_ok,t52689_ok,t52690_ok,t52691_ok]
  decide +kernel
def t27848 : CertTree := (.advance 0 2 t52686)
theorem t27848_ok : checkTreeNode 12 85 9 [1,8,0,0,6,5,0,2,0,3,4] [] [] t27848 = true := by
  dsimp only [t27848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52686_ok]
  decide +kernel
def t27847 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t27847_ok : checkTreeNode 12 85 9 [1,0,0,0,6,5,0,2,0,3,4] [8] [] t27847 = true := by
  decide +kernel
def t27846 : CertTree := (.dual 10002 [(1429,p 0x2241cc3c62904922082),(714,p 0x2241cc34629048a1082)] [])
theorem t27846_ok : checkTreeNode 12 85 9 [1,0,0,6,0,5,0,2,8,3,4] [] [] t27846 = true := by
  decide +kernel
def t27845 : CertTree := (.dual 9996 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t27845_ok : checkTreeNode 12 85 9 [1,0,0,6,0,5,8,2,0,3,4] [] [] t27845 = true := by
  decide +kernel
def t27844 : CertTree := (.branch false t52681 [(1,t52682),(2,t52683),(6,t52684),(8,t52685)])
theorem t27844_ok : checkTreeNode 12 85 9 [1,0,0,6,8,5,0,2,0,3,4] [] [] t27844 = true := by
  dsimp only [t27844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52681_ok,t52682_ok,t52683_ok,t52684_ok,t52685_ok]
  decide +kernel
def t27843 : CertTree := (.branch false t52676 [(1,t52677),(4,t52678),(6,t52679),(8,t52680)])
theorem t27843_ok : checkTreeNode 12 85 9 [1,0,8,6,0,5,0,2,0,3,4] [] [] t27843 = true := by
  dsimp only [t27843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52676_ok,t52677_ok,t52678_ok,t52679_ok,t52680_ok]
  decide +kernel
def t27842 : CertTree := (.advance 0 2 t52675)
theorem t27842_ok : checkTreeNode 12 85 9 [1,8,0,6,0,5,0,2,0,3,4] [] [] t27842 = true := by
  dsimp only [t27842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52675_ok]
  decide +kernel
def t27841 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t27841_ok : checkTreeNode 12 85 9 [1,0,0,6,0,5,0,2,0,3,4] [8] [] t27841 = true := by
  decide +kernel
def t27840 : CertTree := (.dual 48 [(2,p 0x2e49cc44f1883162882),(1,p 0x2641cc3cd1483122082),(2,p 0x2241cc3cd1083122082),(3,p 0x88e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t27840_ok : checkTreeNode 12 85 9 [1,0,6,0,0,5,0,2,8,3,4] [] [] t27840 = true := by
  decide +kernel
def t27839 : CertTree := (.dual 10001 [(208,p 0xb96940b49c5a4c4511883162882),(834,p 0x5cb4a0524e44d1483122082),(833,p 0x4a5234910830e1882)] [])
theorem t27839_ok : checkTreeNode 12 85 9 [1,0,6,0,0,5,8,2,0,3,4] [] [] t27839 = true := by
  decide +kernel
def t27838 : CertTree := (.branch false t52670 [(1,t52671),(3,t52672),(6,t52673),(8,t52674)])
theorem t27838_ok : checkTreeNode 12 85 9 [1,0,6,0,8,5,0,2,0,3,4] [] [] t27838 = true := by
  dsimp only [t27838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52670_ok,t52671_ok,t52672_ok,t52673_ok,t52674_ok]
  decide +kernel
def t27837 : CertTree := (.branch false t52665 [(1,t52666),(4,t52667),(6,t52668),(8,t52669)])
theorem t27837_ok : checkTreeNode 12 85 9 [1,0,6,8,0,5,0,2,0,3,4] [] [] t27837 = true := by
  dsimp only [t27837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52665_ok,t52666_ok,t52667_ok,t52668_ok,t52669_ok]
  decide +kernel
def t27836 : CertTree := (.advance 0 2 t52664)
theorem t27836_ok : checkTreeNode 12 85 9 [1,8,6,0,0,5,0,2,0,3,4] [] [] t27836 = true := by
  dsimp only [t27836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52664_ok]
  decide +kernel
def t27835 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t27835_ok : checkTreeNode 12 85 9 [1,0,6,0,0,5,0,2,0,3,4] [8] [] t27835 = true := by
  decide +kernel
def t14129 : CertTree := (.branch false t28033 [(2,t28034),(4,t28035),(5,t28036),(6,t28037),(8,t28038)])
theorem t14129_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,0,2,0,7,3] [] [] t14129 = true := by
  dsimp only [t14129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28033_ok,t28034_ok,t28035_ok,t28036_ok,t28037_ok,t28038_ok]
  decide +kernel
def t14128 : CertTree := (.dual 9999 [(323,p 0x2e5a922d482e9a2394834518828c2),(322,p 0x2e5a922d482e9a231482c518828c2),(645,p 0x2e5a922d482689a314824418820c2),(968,p 0x294a1a294a)] [])
theorem t14128_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,0,2,7,0,3] [] [] t14128 = true := by
  decide +kernel
def t14127 : CertTree := (.branch false t28027 [(2,t28028),(4,t28029),(5,t28030),(8,t28031),(9,t28032)])
theorem t14127_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,7,2,0,0,3] [] [] t14127 = true := by
  dsimp only [t14127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28027_ok,t28028_ok,t28029_ok,t28030_ok,t28031_ok,t28032_ok]
  decide +kernel
def t14126 : CertTree := (.branch false t28021 [(2,t28022),(4,t28023),(6,t28024),(8,t28025),(9,t28026)])
theorem t14126_ok : checkTreeNode 12 85 8 [1,5,0,4,0,7,0,2,0,0,3] [] [] t14126 = true := by
  dsimp only [t14126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28021_ok,t28022_ok,t28023_ok,t28024_ok,t28025_ok,t28026_ok]
  decide +kernel
def t14125 : CertTree := (.branch false t28015 [(2,t28016),(5,t28017),(6,t28018),(8,t28019),(9,t28020)])
theorem t14125_ok : checkTreeNode 12 85 8 [1,5,0,4,7,0,0,2,0,0,3] [] [] t14125 = true := by
  dsimp only [t14125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28015_ok,t28016_ok,t28017_ok,t28018_ok,t28019_ok,t28020_ok]
  decide +kernel
def t14124 : CertTree := (.dual 10000 [(135,p 0x2eb96941345118a40a51852882942),(1216,p 0xbae5a504d13c62902946),(271,p 0x5d325282289a2948),(675,p 0xb52879a294a)] [])
theorem t14124_ok : checkTreeNode 12 85 8 [1,5,7,4,0,0,0,2,0,0,3] [] [] t14124 = true := by
  decide +kernel
def t14123 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t14123_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,0,2,0,0,3] [7] [] t14123 = true := by
  decide +kernel
def t14036 : CertTree := (.branch false t27847 [(1,t27848),(2,t27849),(3,t27850),(6,t27851),(8,t27852)])
theorem t14036_ok : checkTreeNode 12 85 8 [1,0,0,0,6,5,0,2,0,3,4] [] [] t14036 = true := by
  dsimp only [t14036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27847_ok,t27848_ok,t27849_ok,t27850_ok,t27851_ok,t27852_ok]
  decide +kernel
def t14035 : CertTree := (.branch false t27841 [(1,t27842),(2,t27843),(4,t27844),(6,t27845),(8,t27846)])
theorem t14035_ok : checkTreeNode 12 85 8 [1,0,0,6,0,5,0,2,0,3,4] [] [] t14035 = true := by
  dsimp only [t14035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27841_ok,t27842_ok,t27843_ok,t27844_ok,t27845_ok,t27846_ok]
  decide +kernel
def t14034 : CertTree := (.branch false t27835 [(1,t27836),(3,t27837),(4,t27838),(6,t27839),(8,t27840)])
theorem t14034_ok : checkTreeNode 12 85 8 [1,0,6,0,0,5,0,2,0,3,4] [] [] t14034 = true := by
  dsimp only [t14034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27835_ok,t27836_ok,t27837_ok,t27838_ok,t27839_ok,t27840_ok]
  decide +kernel
def t6468 : CertTree := (.branch false t14123 [(2,t14124),(4,t14125),(5,t14126),(6,t14127),(8,t14128),(9,t14129)])
theorem t6468_ok : checkTreeNode 12 85 7 [1,5,0,4,0,0,0,2,0,0,3] [] [] t6468 = true := by
  dsimp only [t6468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14123_ok,t14124_ok,t14125_ok,t14126_ok,t14127_ok,t14128_ok,t14129_ok]
  decide +kernel
def t6438 : CertTree := (.dual 48 [(2,p 0x5c939889e6962882),(1,p 0x4c839879a5922082),(2,p 0x44839879a4922082),(3,p 0x44739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t6438_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,0,2,6,3,4] [] [] t6438 = true := by
  decide +kernel
def t6437 : CertTree := (.dual 9998 [(833,p 0x172d2816938b49889e6922082),(2500,p 0x59238a1082)] [])
theorem t6437_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,6,2,0,3,4] [] [] t6437 = true := by
  decide +kernel
def t6436 : CertTree := (.advance 9 11 t14036)
theorem t6436_ok : checkTreeNode 12 85 7 [1,0,0,0,6,5,0,2,0,3,4] [] [] t6436 = true := by
  dsimp only [t6436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14036_ok]
  decide +kernel
def t6435 : CertTree := (.advance 9 11 t14035)
theorem t6435_ok : checkTreeNode 12 85 7 [1,0,0,6,0,5,0,2,0,3,4] [] [] t6435 = true := by
  dsimp only [t6435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14035_ok]
  decide +kernel
def t6434 : CertTree := (.advance 9 11 t14034)
theorem t6434_ok : checkTreeNode 12 85 7 [1,0,6,0,0,5,0,2,0,3,4] [] [] t6434 = true := by
  dsimp only [t6434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14034_ok]
  decide +kernel
def t6433 : CertTree := (.conflictDup 0 2 9 11)
theorem t6433_ok : checkTreeNode 12 85 7 [1,6,0,0,0,5,0,2,0,3,4] [] [] t6433 = true := by
  decide +kernel
def t6432 : CertTree := (.dual 48 [(2,p 0x2e5a505c939889e6962882),(1,p 0x2e5a504c839879a5922082),(2,p 0x2e5a5044839879a4922082),(3,p 0x5a5244739869638e1882),(1,p 0xe738b10840a1082)] [])
theorem t6432_ok : checkTreeNode 12 85 7 [1,0,0,0,0,5,0,2,0,3,4] [6] [] t6432 = true := by
  decide +kernel
def t2435 : CertTree := (.dual 9998 [(588,p 0x5d72d282e89062883106962882),(588,p 0x5d72d282688e62863105922082),(589,p 0x2e4a5218c60a1082),(294,p 0x2d4a0a1082)] [])
theorem t2435_ok : checkTreeNode 12 85 6 [1,0,0,4,5,0,0,2,0,0,3] [] [] t2435 = true := by
  decide +kernel
def t2434 : CertTree := (.dual 10000 [(88,p 0x5d72d282e9a2414820a31a3082),(67,p 0x5d72d28268a2394818a3162882),(1217,p 0x5d72d282689e314814a3122082),(66,p 0x5d325282289a314814a3122082),(221,p 0x5a9444f14a50e1882)] [])
theorem t2434_ok : checkTreeNode 12 85 6 [1,0,5,4,0,0,0,2,0,0,3] [] [] t2434 = true := by
  decide +kernel
def t2433 : CertTree := (.advance 0 2 t6468)
theorem t2433_ok : checkTreeNode 12 85 6 [1,5,0,4,0,0,0,2,0,0,3] [] [] t2433 = true := by
  dsimp only [t2433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6468_ok]
  decide +kernel
def t2432 : CertTree := (.dual 48 [(2,p 0xbae5a505d34472906962882),(1,p 0xbae5a504d13c62905922082),(2,p 0xbae5a504513c62904922082),(3,p 0x2e5a5244f34529038e1882),(1,p 0x5a943cd14a50a1082)] [])
theorem t2432_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,2,0,0,3] [5] [] t2432 = true := by
  decide +kernel
def t2422 : CertTree := (.conflictDup 7 9 9 11)
theorem t2422_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,0,2,5,3,4] [] [] t2422 = true := by
  decide +kernel
def t2421 : CertTree := (.conflictDup 6 8 9 11)
theorem t2421_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,5,2,0,3,4] [] [] t2421 = true := by
  decide +kernel
def t2420 : CertTree := (.branch false t6432 [(1,t6433),(2,t6434),(3,t6435),(4,t6436),(6,t6437),(8,t6438)])
theorem t2420_ok : checkTreeNode 12 85 6 [1,0,0,0,0,5,0,2,0,3,4] [] [] t2420 = true := by
  dsimp only [t2420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6432_ok,t6433_ok,t6434_ok,t6435_ok,t6436_ok,t6437_ok,t6438_ok]
  decide +kernel
end Pure12L85
