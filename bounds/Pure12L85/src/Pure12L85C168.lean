import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208383 : CertTree := (.conflictDup 4 7 7 11)
theorem t208383_ok : checkTreeNode 12 85 16 [1,8,0,2,12,11,5,15,6,4,3] [] [] t208383 = true := by
  decide +kernel
def t208382 : CertTree := (.conflictDup 1 3 4 6)
theorem t208382_ok : checkTreeNode 12 85 16 [1,8,15,2,12,11,5,0,6,4,3] [] [] t208382 = true := by
  decide +kernel
def t208381 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t208381_ok : checkTreeNode 12 85 16 [1,8,0,2,12,11,5,0,6,4,3] [15] [] t208381 = true := by
  decide +kernel
def t208380 : CertTree := (.conflictDup 0 3 7 9)
theorem t208380_ok : checkTreeNode 12 85 16 [1,8,12,2,0,11,5,15,6,4,3] [] [] t208380 = true := by
  decide +kernel
def t208379 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t208379_ok : checkTreeNode 12 85 16 [1,8,12,2,15,11,5,0,6,4,3] [] [] t208379 = true := by
  decide +kernel
def t208378 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208378_ok : checkTreeNode 12 85 16 [1,8,12,2,0,11,5,0,6,4,3] [15] [] t208378 = true := by
  decide +kernel
def t208377 : CertTree := (.conflictDup 0 3 8 11)
theorem t208377_ok : checkTreeNode 12 85 16 [1,9,12,2,0,6,5,8,15,4,3] [] [] t208377 = true := by
  decide +kernel
def t208376 : CertTree := (.conflictDup 1 3 4 6)
theorem t208376_ok : checkTreeNode 12 85 16 [1,9,12,2,15,6,5,8,0,4,3] [] [] t208376 = true := by
  decide +kernel
def t208375 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t208375_ok : checkTreeNode 12 85 16 [1,9,12,2,0,6,5,8,0,4,3] [15] [] t208375 = true := by
  decide +kernel
def t208374 : CertTree := (.conflictDup 2 4 8 10)
theorem t208374_ok : checkTreeNode 12 85 16 [1,8,15,2,10,6,5,14,13,4,3] [] [] t208374 = true := by
  decide +kernel
def t208373 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208373_ok : checkTreeNode 12 85 16 [1,8,0,2,10,6,5,14,13,4,3] [15] [] t208373 = true := by
  decide +kernel
def t202079 : CertTree := (.branch false t208381 [(2,t208382),(7,t208383)])
theorem t202079_ok : checkTreeNode 12 85 15 [1,8,0,2,12,11,5,0,6,4,3] [] [] t202079 = true := by
  dsimp only [t202079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208381_ok,t208382_ok,t208383_ok]
  decide +kernel
def t202078 : CertTree := (.branch false t208378 [(4,t208379),(7,t208380)])
theorem t202078_ok : checkTreeNode 12 85 15 [1,8,12,2,0,11,5,0,6,4,3] [] [] t202078 = true := by
  dsimp only [t202078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208378_ok,t208379_ok,t208380_ok]
  decide +kernel
def t202077 : CertTree := (.branch false t208375 [(4,t208376),(8,t208377)])
theorem t202077_ok : checkTreeNode 12 85 15 [1,9,12,2,0,6,5,8,0,4,3] [] [] t202077 = true := by
  dsimp only [t202077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208375_ok,t208376_ok,t208377_ok]
  decide +kernel
def t202076 : CertTree := (.branch false t208373 [(2,t208374)])
theorem t202076_ok : checkTreeNode 12 85 15 [1,8,0,2,10,6,5,14,13,4,3] [] [] t202076 = true := by
  dsimp only [t202076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208373_ok,t208374_ok]
  decide +kernel
def t202075 : CertTree := (.conflictDup 2 4 4 6)
theorem t202075_ok : checkTreeNode 12 85 15 [1,8,14,2,10,6,5,0,13,4,3] [] [] t202075 = true := by
  decide +kernel
def t202074 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202074_ok : checkTreeNode 12 85 15 [1,8,0,2,10,6,5,0,13,4,3] [14] [] t202074 = true := by
  decide +kernel
def t187842 : CertTree := (.conflictDup 1 4 8 11)
theorem t187842_ok : checkTreeNode 12 85 14 [1,8,10,2,0,0,6,5,13,4,3] [] [] t187842 = true := by
  decide +kernel
def t187841 : CertTree := (.conflictDup 0 3 5 7)
theorem t187841_ok : checkTreeNode 12 85 14 [1,8,10,2,0,13,6,5,0,4,3] [] [] t187841 = true := by
  decide +kernel
def t187840 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062883103186),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t187840_ok : checkTreeNode 12 85 14 [1,8,10,2,13,0,6,5,0,4,3] [] [] t187840 = true := by
  decide +kernel
def t187839 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t187839_ok : checkTreeNode 12 85 14 [1,8,10,2,0,0,6,5,0,4,3] [13] [] t187839 = true := by
  decide +kernel
def t187838 : CertTree := (.advance 3 5 t202079)
theorem t187838_ok : checkTreeNode 12 85 14 [1,8,0,2,12,11,5,0,6,4,3] [] [] t187838 = true := by
  dsimp only [t187838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202079_ok]
  decide +kernel
def t187837 : CertTree := (.advance 2 4 t202078)
theorem t187837_ok : checkTreeNode 12 85 14 [1,8,12,2,0,11,5,0,6,4,3] [] [] t187837 = true := by
  dsimp only [t187837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202078_ok]
  decide +kernel
def t187836 : CertTree := (.conflictDup 1 4 8 11)
theorem t187836_ok : checkTreeNode 12 85 14 [1,8,10,2,0,0,5,6,13,4,3] [] [] t187836 = true := by
  decide +kernel
def t187835 : CertTree := (.conflictDup 1 3 5 7)
theorem t187835_ok : checkTreeNode 12 85 14 [1,8,10,2,0,13,5,6,0,4,3] [] [] t187835 = true := by
  decide +kernel
def t187834 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062883103186),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t187834_ok : checkTreeNode 12 85 14 [1,8,10,2,13,0,5,6,0,4,3] [] [] t187834 = true := by
  decide +kernel
def t187833 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t187833_ok : checkTreeNode 12 85 14 [1,8,10,2,0,0,5,6,0,4,3] [13] [] t187833 = true := by
  decide +kernel
def t187832 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t187832_ok : checkTreeNode 12 85 14 [1,9,0,2,0,6,5,13,8,4,3] [] [] t187832 = true := by
  decide +kernel
def t187831 : CertTree := (.conflictDup 3 5 8 11)
theorem t187831_ok : checkTreeNode 12 85 14 [1,9,0,2,13,6,5,0,8,4,3] [] [] t187831 = true := by
  decide +kernel
def t187830 : CertTree := (.conflictDup 2 4 8 11)
theorem t187830_ok : checkTreeNode 12 85 14 [1,9,13,2,0,6,5,0,8,4,3] [] [] t187830 = true := by
  decide +kernel
def t187829 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t187829_ok : checkTreeNode 12 85 14 [1,9,0,2,0,6,5,0,8,4,3] [13] [] t187829 = true := by
  decide +kernel
def t187828 : CertTree := (.advance 2 4 t202077)
theorem t187828_ok : checkTreeNode 12 85 14 [1,9,12,2,0,6,5,8,0,4,3] [] [] t187828 = true := by
  dsimp only [t187828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202077_ok]
  decide +kernel
def t187827 : CertTree := (.branch false t202074 [(2,t202075),(7,t202076)])
theorem t187827_ok : checkTreeNode 12 85 14 [1,8,0,2,10,6,5,0,13,4,3] [] [] t187827 = true := by
  dsimp only [t187827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202074_ok,t202075_ok,t202076_ok]
  decide +kernel
def t187826 : CertTree := (.conflictDup 3 6 6 8)
theorem t187826_ok : checkTreeNode 12 85 14 [1,8,0,2,10,6,5,13,0,4,3] [] [] t187826 = true := by
  decide +kernel
def t187825 : CertTree := (.conflictDup 1 3 4 7)
theorem t187825_ok : checkTreeNode 12 85 14 [1,8,13,2,10,6,5,0,0,4,3] [] [] t187825 = true := by
  decide +kernel
def t187824 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t187824_ok : checkTreeNode 12 85 14 [1,8,0,2,10,6,5,0,0,4,3] [13] [] t187824 = true := by
  decide +kernel
def t187823 : CertTree := (.conflictDup 1 4 8 11)
theorem t187823_ok : checkTreeNode 12 85 14 [1,8,10,2,0,6,5,0,13,4,3] [] [] t187823 = true := by
  decide +kernel
def t187822 : CertTree := (.conflictDup 1 3 6 8)
theorem t187822_ok : checkTreeNode 12 85 14 [1,8,10,2,0,6,5,13,0,4,3] [] [] t187822 = true := by
  decide +kernel
def t187821 : CertTree := (.conflictDup 0 3 4 6)
theorem t187821_ok : checkTreeNode 12 85 14 [1,8,10,2,13,6,5,0,0,4,3] [] [] t187821 = true := by
  decide +kernel
def t187820 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t187820_ok : checkTreeNode 12 85 14 [1,8,10,2,0,6,5,0,0,4,3] [13] [] t187820 = true := by
  decide +kernel
def t160475 : CertTree := (.conflictDup 5 7 8 10)
theorem t160475_ok : checkTreeNode 12 85 13 [1,8,0,2,0,10,6,5,12,4,3] [] [] t160475 = true := by
  decide +kernel
def t160474 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t160474_ok : checkTreeNode 12 85 13 [1,8,0,2,12,10,6,5,0,4,3] [] [] t160474 = true := by
  decide +kernel
def t160473 : CertTree := (.conflictDup 0 3 5 8)
theorem t160473_ok : checkTreeNode 12 85 13 [1,8,12,2,0,10,6,5,0,4,3] [] [] t160473 = true := by
  decide +kernel
def t160472 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t160472_ok : checkTreeNode 12 85 13 [1,8,0,2,0,10,6,5,0,4,3] [12] [] t160472 = true := by
  decide +kernel
def t160471 : CertTree := (.branch false t187839 [(4,t187840),(5,t187841),(8,t187842)])
theorem t160471_ok : checkTreeNode 12 85 13 [1,8,10,2,0,0,6,5,0,4,3] [] [] t160471 = true := by
  dsimp only [t160471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187839_ok,t187840_ok,t187841_ok,t187842_ok]
  decide +kernel
def t160470 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t160470_ok : checkTreeNode 12 85 13 [1,8,0,2,0,11,5,12,6,4,3] [] [] t160470 = true := by
  decide +kernel
def t160469 : CertTree := (.advance 8 11 t187838)
theorem t160469_ok : checkTreeNode 12 85 13 [1,8,0,2,12,11,5,0,6,4,3] [] [] t160469 = true := by
  dsimp only [t160469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187838_ok]
  decide +kernel
def t160468 : CertTree := (.advance 8 11 t187837)
theorem t160468_ok : checkTreeNode 12 85 13 [1,8,12,2,0,11,5,0,6,4,3] [] [] t160468 = true := by
  dsimp only [t160468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187837_ok]
  decide +kernel
def t160467 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t160467_ok : checkTreeNode 12 85 13 [1,8,0,2,0,11,5,0,6,4,3] [12] [] t160467 = true := by
  decide +kernel
def t160466 : CertTree := (.dual 10002 [(714,p 0x22394834418820c2),(715,p 0x1e314824418820c2)] [])
theorem t160466_ok : checkTreeNode 12 85 13 [1,8,0,2,0,10,5,6,12,4,3] [] [] t160466 = true := by
  decide +kernel
def t160465 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t160465_ok : checkTreeNode 12 85 13 [1,8,0,2,12,10,5,6,0,4,3] [] [] t160465 = true := by
  decide +kernel
def t160464 : CertTree := (.conflictDup 0 3 5 8)
theorem t160464_ok : checkTreeNode 12 85 13 [1,8,12,2,0,10,5,6,0,4,3] [] [] t160464 = true := by
  decide +kernel
def t160463 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t160463_ok : checkTreeNode 12 85 13 [1,8,0,2,0,10,5,6,0,4,3] [12] [] t160463 = true := by
  decide +kernel
def t160462 : CertTree := (.branch false t187833 [(4,t187834),(5,t187835),(8,t187836)])
theorem t160462_ok : checkTreeNode 12 85 13 [1,8,10,2,0,0,5,6,0,4,3] [] [] t160462 = true := by
  dsimp only [t160462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187833_ok,t187834_ok,t187835_ok,t187836_ok]
  decide +kernel
def t160461 : CertTree := (.branch false t187829 [(2,t187830),(4,t187831),(7,t187832)])
theorem t160461_ok : checkTreeNode 12 85 13 [1,9,0,2,0,6,5,0,8,4,3] [] [] t160461 = true := by
  dsimp only [t160461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187829_ok,t187830_ok,t187831_ok,t187832_ok]
  decide +kernel
def t160460 : CertTree := (.conflictDup 5 8 8 11)
theorem t160460_ok : checkTreeNode 12 85 13 [1,9,0,2,0,6,5,8,12,4,3] [] [] t160460 = true := by
  decide +kernel
def t160459 : CertTree := (.dual 21 [(1,p 0xb96940b49c5a4c3c618828c2),(1,p 0xb96940a49c4a4c2c418820c2)] [])
theorem t160459_ok : checkTreeNode 12 85 13 [1,9,0,2,12,6,5,8,0,4,3] [] [] t160459 = true := by
  decide +kernel
def t160458 : CertTree := (.advance 6 8 t187828)
theorem t160458_ok : checkTreeNode 12 85 13 [1,9,12,2,0,6,5,8,0,4,3] [] [] t160458 = true := by
  dsimp only [t160458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187828_ok]
  decide +kernel
def t160457 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t160457_ok : checkTreeNode 12 85 13 [1,9,0,2,0,6,5,8,0,4,3] [12] [] t160457 = true := by
  decide +kernel
def t160456 : CertTree := (.conflictDup 6 8 8 11)
theorem t160456_ok : checkTreeNode 12 85 13 [1,8,0,2,0,6,5,12,10,4,3] [] [] t160456 = true := by
  decide +kernel
def t160455 : CertTree := (.conflictDup 3 5 8 10)
theorem t160455_ok : checkTreeNode 12 85 13 [1,8,0,2,12,6,5,0,10,4,3] [] [] t160455 = true := by
  decide +kernel
def t160454 : CertTree := (.conflictDup 2 4 8 10)
theorem t160454_ok : checkTreeNode 12 85 13 [1,8,12,2,0,6,5,0,10,4,3] [] [] t160454 = true := by
  decide +kernel
def t160453 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t160453_ok : checkTreeNode 12 85 13 [1,8,0,2,0,6,5,0,10,4,3] [12] [] t160453 = true := by
  decide +kernel
def t160452 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t160452_ok : checkTreeNode 12 85 13 [1,8,0,2,0,6,5,10,12,4,3] [] [] t160452 = true := by
  decide +kernel
def t160451 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t160451_ok : checkTreeNode 12 85 13 [1,8,0,2,12,6,5,10,0,4,3] [] [] t160451 = true := by
  decide +kernel
def t160450 : CertTree := (.conflictDup 0 3 5 8)
theorem t160450_ok : checkTreeNode 12 85 13 [1,8,12,2,0,6,5,10,0,4,3] [] [] t160450 = true := by
  decide +kernel
def t160449 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t160449_ok : checkTreeNode 12 85 13 [1,8,0,2,0,6,5,10,0,4,3] [12] [] t160449 = true := by
  decide +kernel
def t160448 : CertTree := (.branch false t187824 [(2,t187825),(7,t187826),(8,t187827)])
theorem t160448_ok : checkTreeNode 12 85 13 [1,8,0,2,10,6,5,0,0,4,3] [] [] t160448 = true := by
  dsimp only [t160448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187824_ok,t187825_ok,t187826_ok,t187827_ok]
  decide +kernel
def t160447 : CertTree := (.branch false t187820 [(4,t187821),(7,t187822),(8,t187823)])
theorem t160447_ok : checkTreeNode 12 85 13 [1,8,10,2,0,6,5,0,0,4,3] [] [] t160447 = true := by
  dsimp only [t160447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187820_ok,t187821_ok,t187822_ok,t187823_ok]
  decide +kernel
def t122152 : CertTree := (.branch false t160472 [(2,t160473),(4,t160474),(8,t160475)])
theorem t122152_ok : checkTreeNode 12 85 12 [1,8,0,2,0,10,6,5,0,4,3] [] [] t122152 = true := by
  dsimp only [t122152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160472_ok,t160473_ok,t160474_ok,t160475_ok]
  decide +kernel
def t122151 : CertTree := (.advance 2 4 t160471)
theorem t122151_ok : checkTreeNode 12 85 12 [1,8,10,2,0,0,6,5,0,4,3] [] [] t122151 = true := by
  dsimp only [t122151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160471_ok]
  decide +kernel
def t122150 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t122150_ok : checkTreeNode 12 85 12 [1,9,0,2,0,6,8,5,11,4,3] [] [] t122150 = true := by
  decide +kernel
def t122149 : CertTree := (.conflictDup 3 5 6 8)
theorem t122149_ok : checkTreeNode 12 85 12 [1,9,0,2,11,6,8,5,0,4,3] [] [] t122149 = true := by
  decide +kernel
def t122148 : CertTree := (.conflictDup 2 4 6 8)
theorem t122148_ok : checkTreeNode 12 85 12 [1,9,11,2,0,6,8,5,0,4,3] [] [] t122148 = true := by
  decide +kernel
def t122147 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t122147_ok : checkTreeNode 12 85 12 [1,9,0,2,0,6,8,5,0,4,3] [11] [] t122147 = true := by
  decide +kernel
def t122146 : CertTree := (.conflictDup 5 7 8 11)
theorem t122146_ok : checkTreeNode 12 85 12 [1,8,0,2,0,6,11,5,10,4,3] [] [] t122146 = true := by
  decide +kernel
def t122145 : CertTree := (.conflictDup 4 6 8 11)
theorem t122145_ok : checkTreeNode 12 85 12 [1,8,0,2,11,6,0,5,10,4,3] [] [] t122145 = true := by
  decide +kernel
def t122144 : CertTree := (.conflictDup 0 4 7 11)
theorem t122144_ok : checkTreeNode 12 85 12 [1,8,11,2,0,6,0,5,10,4,3] [] [] t122144 = true := by
  decide +kernel
def t122143 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122143_ok : checkTreeNode 12 85 12 [1,8,0,2,0,6,0,5,10,4,3] [11] [] t122143 = true := by
  decide +kernel
def t122142 : CertTree := (.conflictDup 6 8 8 10)
theorem t122142_ok : checkTreeNode 12 85 12 [1,8,0,2,0,6,10,5,11,4,3] [] [] t122142 = true := by
  decide +kernel
def t122141 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t122141_ok : checkTreeNode 12 85 12 [1,8,0,2,11,6,10,5,0,4,3] [] [] t122141 = true := by
  decide +kernel
def t122140 : CertTree := (.conflictDup 1 4 5 8)
theorem t122140_ok : checkTreeNode 12 85 12 [1,8,11,2,0,6,10,5,0,4,3] [] [] t122140 = true := by
  decide +kernel
def t122139 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t122139_ok : checkTreeNode 12 85 12 [1,8,0,2,0,6,10,5,0,4,3] [11] [] t122139 = true := by
  decide +kernel
def t122138 : CertTree := (.conflictDup 3 6 8 11)
theorem t122138_ok : checkTreeNode 12 85 12 [1,8,0,2,10,6,0,5,11,4,3] [] [] t122138 = true := by
  decide +kernel
def t122137 : CertTree := (.conflictDup 4 6 6 8)
theorem t122137_ok : checkTreeNode 12 85 12 [1,8,0,2,10,6,11,5,0,4,3] [] [] t122137 = true := by
  decide +kernel
def t122136 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t122136_ok : checkTreeNode 12 85 12 [1,8,11,2,10,6,0,5,0,4,3] [] [] t122136 = true := by
  decide +kernel
def t122135 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t122135_ok : checkTreeNode 12 85 12 [1,8,0,2,10,6,0,5,0,4,3] [11] [] t122135 = true := by
  decide +kernel
def t122134 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t122134_ok : checkTreeNode 12 85 12 [1,8,0,2,0,0,5,11,6,4,3] [] [] t122134 = true := by
  decide +kernel
def t122133 : CertTree := (.branch false t160467 [(2,t160468),(4,t160469),(7,t160470)])
theorem t122133_ok : checkTreeNode 12 85 12 [1,8,0,2,0,11,5,0,6,4,3] [] [] t122133 = true := by
  dsimp only [t122133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160467_ok,t160468_ok,t160469_ok,t160470_ok]
  decide +kernel
def t122132 : CertTree := (.conflictDup 3 5 8 11)
theorem t122132_ok : checkTreeNode 12 85 12 [1,8,0,2,11,0,5,0,6,4,3] [] [] t122132 = true := by
  decide +kernel
def t122131 : CertTree := (.conflictDup 2 4 8 11)
theorem t122131_ok : checkTreeNode 12 85 12 [1,8,11,2,0,0,5,0,6,4,3] [] [] t122131 = true := by
  decide +kernel
def t122130 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t122130_ok : checkTreeNode 12 85 12 [1,8,0,2,0,0,5,0,6,4,3] [11] [] t122130 = true := by
  decide +kernel
def t122129 : CertTree := (.branch false t160463 [(2,t160464),(4,t160465),(8,t160466)])
theorem t122129_ok : checkTreeNode 12 85 12 [1,8,0,2,0,10,5,6,0,4,3] [] [] t122129 = true := by
  dsimp only [t122129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160463_ok,t160464_ok,t160465_ok,t160466_ok]
  decide +kernel
def t122128 : CertTree := (.advance 2 4 t160462)
theorem t122128_ok : checkTreeNode 12 85 12 [1,8,10,2,0,0,5,6,0,4,3] [] [] t122128 = true := by
  dsimp only [t122128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160462_ok]
  decide +kernel
def t122127 : CertTree := (.advance 8 10 t160461)
theorem t122127_ok : checkTreeNode 12 85 12 [1,9,0,2,0,6,5,0,8,4,3] [] [] t122127 = true := by
  dsimp only [t122127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160461_ok]
  decide +kernel
def t122126 : CertTree := (.branch false t160457 [(2,t160458),(4,t160459),(8,t160460)])
theorem t122126_ok : checkTreeNode 12 85 12 [1,9,0,2,0,6,5,8,0,4,3] [] [] t122126 = true := by
  dsimp only [t122126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160457_ok,t160458_ok,t160459_ok,t160460_ok]
  decide +kernel
def t122125 : CertTree := (.branch false t160453 [(2,t160454),(4,t160455),(7,t160456)])
theorem t122125_ok : checkTreeNode 12 85 12 [1,8,0,2,0,6,5,0,10,4,3] [] [] t122125 = true := by
  dsimp only [t122125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160453_ok,t160454_ok,t160455_ok,t160456_ok]
  decide +kernel
def t122124 : CertTree := (.branch false t160449 [(2,t160450),(4,t160451),(8,t160452)])
theorem t122124_ok : checkTreeNode 12 85 12 [1,8,0,2,0,6,5,10,0,4,3] [] [] t122124 = true := by
  dsimp only [t122124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160449_ok,t160450_ok,t160451_ok,t160452_ok]
  decide +kernel
def t122123 : CertTree := (.advance 3 5 t160448)
theorem t122123_ok : checkTreeNode 12 85 12 [1,8,0,2,10,6,5,0,0,4,3] [] [] t122123 = true := by
  dsimp only [t122123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160448_ok]
  decide +kernel
def t122122 : CertTree := (.advance 2 4 t160447)
theorem t122122_ok : checkTreeNode 12 85 12 [1,8,10,2,0,6,5,0,0,4,3] [] [] t122122 = true := by
  dsimp only [t122122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160447_ok]
  decide +kernel
def t122121 : CertTree := (.conflictDup 5 7 8 10)
theorem t122121_ok : checkTreeNode 12 85 12 [1,0,6,2,0,10,5,9,11,4,3] [] [] t122121 = true := by
  decide +kernel
def t122120 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t122120_ok : checkTreeNode 12 85 12 [1,0,6,2,11,10,5,9,0,4,3] [] [] t122120 = true := by
  decide +kernel
def t122119 : CertTree := (.dual 4 [(1,p 0x2e4a503452902946)] [])
theorem t122119_ok : checkTreeNode 12 85 12 [1,11,6,2,0,10,5,9,0,4,3] [] [] t122119 = true := by
  decide +kernel
def t122118 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t122118_ok : checkTreeNode 12 85 12 [1,0,6,2,0,10,5,9,0,4,3] [11] [] t122118 = true := by
  decide +kernel
def t122117 : CertTree := (.conflictDup 6 8 8 10)
theorem t122117_ok : checkTreeNode 12 85 12 [1,0,6,2,0,9,5,10,11,4,3] [] [] t122117 = true := by
  decide +kernel
def t122116 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t122116_ok : checkTreeNode 12 85 12 [1,0,6,2,11,9,5,10,0,4,3] [] [] t122116 = true := by
  decide +kernel
def t122115 : CertTree := (.dual 10001 [(1667,p 0x2e4a503462902946),(833,p 0x172528162948)] [])
theorem t122115_ok : checkTreeNode 12 85 12 [1,11,6,2,0,9,5,10,0,4,3] [] [] t122115 = true := by
  decide +kernel
def t122114 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t122114_ok : checkTreeNode 12 85 12 [1,0,6,2,0,9,5,10,0,4,3] [11] [] t122114 = true := by
  decide +kernel
def t85133 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t85133_ok : checkTreeNode 12 85 11 [1,8,0,2,0,0,6,5,10,4,3] [] [] t85133 = true := by
  decide +kernel
def t85132 : CertTree := (.advance 6 8 t122152)
theorem t85132_ok : checkTreeNode 12 85 11 [1,8,0,2,0,10,6,5,0,4,3] [] [] t85132 = true := by
  dsimp only [t85132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122152_ok]
  decide +kernel
def t85131 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t85131_ok : checkTreeNode 12 85 11 [1,8,0,2,10,0,6,5,0,4,3] [] [] t85131 = true := by
  decide +kernel
def t85130 : CertTree := (.advance 6 8 t122151)
theorem t85130_ok : checkTreeNode 12 85 11 [1,8,10,2,0,0,6,5,0,4,3] [] [] t85130 = true := by
  dsimp only [t85130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122151_ok]
  decide +kernel
def t85129 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t85129_ok : checkTreeNode 12 85 11 [1,8,0,2,0,0,6,5,0,4,3] [10] [] t85129 = true := by
  decide +kernel
def t85128 : CertTree := (.conflictDup 5 7 8 10)
theorem t85128_ok : checkTreeNode 12 85 11 [1,0,9,2,0,6,8,5,10,4,3] [] [] t85128 = true := by
  decide +kernel
def t85127 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t85127_ok : checkTreeNode 12 85 11 [1,0,9,2,10,6,8,5,0,4,3] [] [] t85127 = true := by
  decide +kernel
def t85126 : CertTree := (.conflictDup 1 3 5 8)
theorem t85126_ok : checkTreeNode 12 85 11 [1,10,9,2,0,6,8,5,0,4,3] [] [] t85126 = true := by
  decide +kernel
def t85125 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85125_ok : checkTreeNode 12 85 11 [1,0,9,2,0,6,8,5,0,4,3] [10] [] t85125 = true := by
  decide +kernel
def t85124 : CertTree := (.branch false t122147 [(2,t122148),(4,t122149),(8,t122150)])
theorem t85124_ok : checkTreeNode 12 85 11 [1,9,0,2,0,6,8,5,0,4,3] [] [] t85124 = true := by
  dsimp only [t85124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122147_ok,t122148_ok,t122149_ok,t122150_ok]
  decide +kernel
def t85123 : CertTree := (.branch false t122143 [(2,t122144),(4,t122145),(6,t122146)])
theorem t85123_ok : checkTreeNode 12 85 11 [1,8,0,2,0,6,0,5,10,4,3] [] [] t85123 = true := by
  dsimp only [t85123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122143_ok,t122144_ok,t122145_ok,t122146_ok]
  decide +kernel
def t85122 : CertTree := (.branch false t122139 [(2,t122140),(4,t122141),(8,t122142)])
theorem t85122_ok : checkTreeNode 12 85 11 [1,8,0,2,0,6,10,5,0,4,3] [] [] t85122 = true := by
  dsimp only [t85122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122139_ok,t122140_ok,t122141_ok,t122142_ok]
  decide +kernel
def t85121 : CertTree := (.branch false t122135 [(2,t122136),(6,t122137),(8,t122138)])
theorem t85121_ok : checkTreeNode 12 85 11 [1,8,0,2,10,6,0,5,0,4,3] [] [] t85121 = true := by
  dsimp only [t85121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122135_ok,t122136_ok,t122137_ok,t122138_ok]
  decide +kernel
def t85120 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t85120_ok : checkTreeNode 12 85 11 [1,8,10,2,0,6,0,5,0,4,3] [] [] t85120 = true := by
  decide +kernel
def t85119 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t85119_ok : checkTreeNode 12 85 11 [1,8,0,2,0,6,0,5,0,4,3] [10] [] t85119 = true := by
  decide +kernel
def t85118 : CertTree := (.branch false t122130 [(2,t122131),(4,t122132),(5,t122133),(7,t122134)])
theorem t85118_ok : checkTreeNode 12 85 11 [1,8,0,2,0,0,5,0,6,4,3] [] [] t85118 = true := by
  dsimp only [t85118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122130_ok,t122131_ok,t122132_ok,t122133_ok,t122134_ok]
  decide +kernel
def t85117 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2)] [])
theorem t85117_ok : checkTreeNode 12 85 11 [1,8,0,2,0,0,5,6,10,4,3] [] [] t85117 = true := by
  decide +kernel
def t85116 : CertTree := (.advance 6 8 t122129)
theorem t85116_ok : checkTreeNode 12 85 11 [1,8,0,2,0,10,5,6,0,4,3] [] [] t85116 = true := by
  dsimp only [t85116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122129_ok]
  decide +kernel
def t85115 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t85115_ok : checkTreeNode 12 85 11 [1,8,0,2,10,0,5,6,0,4,3] [] [] t85115 = true := by
  decide +kernel
def t85114 : CertTree := (.advance 6 8 t122128)
theorem t85114_ok : checkTreeNode 12 85 11 [1,8,10,2,0,0,5,6,0,4,3] [] [] t85114 = true := by
  dsimp only [t85114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122128_ok]
  decide +kernel
def t85113 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t85113_ok : checkTreeNode 12 85 11 [1,8,0,2,0,0,5,6,0,4,3] [10] [] t85113 = true := by
  decide +kernel
def t85112 : CertTree := (.advance 5 7 t122127)
theorem t85112_ok : checkTreeNode 12 85 11 [1,9,0,2,0,6,5,0,8,4,3] [] [] t85112 = true := by
  dsimp only [t85112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122127_ok]
  decide +kernel
def t85111 : CertTree := (.advance 5 7 t122126)
theorem t85111_ok : checkTreeNode 12 85 11 [1,9,0,2,0,6,5,8,0,4,3] [] [] t85111 = true := by
  dsimp only [t85111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122126_ok]
  decide +kernel
def t85110 : CertTree := (.advance 5 7 t122125)
theorem t85110_ok : checkTreeNode 12 85 11 [1,8,0,2,0,6,5,0,10,4,3] [] [] t85110 = true := by
  dsimp only [t85110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122125_ok]
  decide +kernel
def t85109 : CertTree := (.advance 5 7 t122124)
theorem t85109_ok : checkTreeNode 12 85 11 [1,8,0,2,0,6,5,10,0,4,3] [] [] t85109 = true := by
  dsimp only [t85109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122124_ok]
  decide +kernel
def t85108 : CertTree := (.advance 5 7 t122123)
theorem t85108_ok : checkTreeNode 12 85 11 [1,8,0,2,10,6,5,0,0,4,3] [] [] t85108 = true := by
  dsimp only [t85108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122123_ok]
  decide +kernel
def t85107 : CertTree := (.advance 5 7 t122122)
theorem t85107_ok : checkTreeNode 12 85 11 [1,8,10,2,0,6,5,0,0,4,3] [] [] t85107 = true := by
  dsimp only [t85107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122122_ok]
  decide +kernel
def t85106 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t85106_ok : checkTreeNode 12 85 11 [1,8,0,2,0,6,5,0,0,4,3] [10] [] t85106 = true := by
  decide +kernel
def t85105 : CertTree := (.conflictDup 6 8 8 10)
theorem t85105_ok : checkTreeNode 12 85 11 [1,0,6,2,0,0,5,9,10,4,3] [] [] t85105 = true := by
  decide +kernel
def t85104 : CertTree := (.branch false t122118 [(1,t122119),(4,t122120),(8,t122121)])
theorem t85104_ok : checkTreeNode 12 85 11 [1,0,6,2,0,10,5,9,0,4,3] [] [] t85104 = true := by
  dsimp only [t85104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122118_ok,t122119_ok,t122120_ok,t122121_ok]
  decide +kernel
def t85103 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t85103_ok : checkTreeNode 12 85 11 [1,0,6,2,10,0,5,9,0,4,3] [] [] t85103 = true := by
  decide +kernel
def t85102 : CertTree := (.dual 5 [(1,p 0xb9494113462902946)] [])
theorem t85102_ok : checkTreeNode 12 85 11 [1,10,6,2,0,0,5,9,0,4,3] [] [] t85102 = true := by
  decide +kernel
def t85101 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t85101_ok : checkTreeNode 12 85 11 [1,0,6,2,0,0,5,9,0,4,3] [10] [] t85101 = true := by
  decide +kernel
def t85100 : CertTree := (.conflictDup 5 7 8 10)
theorem t85100_ok : checkTreeNode 12 85 11 [1,0,6,2,0,9,5,0,10,4,3] [] [] t85100 = true := by
  decide +kernel
def t85099 : CertTree := (.branch false t122114 [(1,t122115),(4,t122116),(8,t122117)])
theorem t85099_ok : checkTreeNode 12 85 11 [1,0,6,2,0,9,5,10,0,4,3] [] [] t85099 = true := by
  dsimp only [t85099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122114_ok,t122115_ok,t122116_ok,t122117_ok]
  decide +kernel
def t85098 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t85098_ok : checkTreeNode 12 85 11 [1,0,6,2,10,9,5,0,0,4,3] [] [] t85098 = true := by
  decide +kernel
def t85097 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t85097_ok : checkTreeNode 12 85 11 [1,10,6,2,0,9,5,0,0,4,3] [] [] t85097 = true := by
  decide +kernel
def t85096 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t85096_ok : checkTreeNode 12 85 11 [1,0,6,2,0,9,5,0,0,4,3] [10] [] t85096 = true := by
  decide +kernel
def t49133 : CertTree := (.branch false t85129 [(2,t85130),(4,t85131),(5,t85132),(8,t85133)])
theorem t49133_ok : checkTreeNode 12 85 10 [1,8,0,2,0,0,6,5,0,4,3] [] [] t49133 = true := by
  dsimp only [t49133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85129_ok,t85130_ok,t85131_ok,t85132_ok,t85133_ok]
  decide +kernel
def t49132 : CertTree := (.conflictDup 6 8 8 10)
theorem t49132_ok : checkTreeNode 12 85 10 [1,0,0,2,0,6,8,5,9,4,3] [] [] t49132 = true := by
  decide +kernel
def t49131 : CertTree := (.dual 9998 [(526,p 0x172d281693894986962882),(181,p 0x172d281693894985962882),(115,p 0x172d281693894985922082),(181,p 0xb96940b49c5922082),(148,p 0x94a448e1882),(148,p 0x38e1882),(691,p 0xa1082)] [])
theorem t49131_ok : checkTreeNode 12 85 10 [1,0,0,2,9,6,8,5,0,4,3] [] [] t49131 = true := by
  decide +kernel
def t49130 : CertTree := (.branch false t85125 [(1,t85126),(4,t85127),(8,t85128)])
theorem t49130_ok : checkTreeNode 12 85 10 [1,0,9,2,0,6,8,5,0,4,3] [] [] t49130 = true := by
  dsimp only [t49130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85125_ok,t85126_ok,t85127_ok,t85128_ok]
  decide +kernel
def t49129 : CertTree := (.advance 0 2 t85124)
theorem t49129_ok : checkTreeNode 12 85 10 [1,9,0,2,0,6,8,5,0,4,3] [] [] t49129 = true := by
  dsimp only [t49129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85124_ok]
  decide +kernel
def t49128 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t49128_ok : checkTreeNode 12 85 10 [1,0,0,2,0,6,8,5,0,4,3] [9] [] t49128 = true := by
  decide +kernel
def t49127 : CertTree := (.conflictDup 3 6 8 11)
theorem t49127_ok : checkTreeNode 12 85 10 [1,0,0,2,8,6,0,5,9,4,3] [] [] t49127 = true := by
  decide +kernel
def t49126 : CertTree := (.conflictDup 4 6 6 8)
theorem t49126_ok : checkTreeNode 12 85 10 [1,0,0,2,8,6,9,5,0,4,3] [] [] t49126 = true := by
  decide +kernel
def t49125 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t49125_ok : checkTreeNode 12 85 10 [1,0,9,2,8,6,0,5,0,4,3] [] [] t49125 = true := by
  decide +kernel
def t49124 : CertTree := (.conflictDup 0 2 3 5)
theorem t49124_ok : checkTreeNode 12 85 10 [1,9,0,2,8,6,0,5,0,4,3] [] [] t49124 = true := by
  decide +kernel
def t49123 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t49123_ok : checkTreeNode 12 85 10 [1,0,0,2,8,6,0,5,0,4,3] [9] [] t49123 = true := by
  decide +kernel
def t49122 : CertTree := (.branch false t85119 [(2,t85120),(4,t85121),(6,t85122),(8,t85123)])
theorem t49122_ok : checkTreeNode 12 85 10 [1,8,0,2,0,6,0,5,0,4,3] [] [] t49122 = true := by
  dsimp only [t49122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85119_ok,t85120_ok,t85121_ok,t85122_ok,t85123_ok]
  decide +kernel
def t49121 : CertTree := (.advance 8 10 t85118)
theorem t49121_ok : checkTreeNode 12 85 10 [1,8,0,2,0,0,5,0,6,4,3] [] [] t49121 = true := by
  dsimp only [t49121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85118_ok]
  decide +kernel
def t49120 : CertTree := (.branch false t85113 [(2,t85114),(4,t85115),(5,t85116),(8,t85117)])
theorem t49120_ok : checkTreeNode 12 85 10 [1,8,0,2,0,0,5,6,0,4,3] [] [] t49120 = true := by
  dsimp only [t49120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85113_ok,t85114_ok,t85115_ok,t85116_ok,t85117_ok]
  decide +kernel
def t49119 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t49119_ok : checkTreeNode 12 85 10 [1,0,0,2,0,6,5,9,8,4,3] [] [] t49119 = true := by
  decide +kernel
def t49118 : CertTree := (.conflictDup 4 6 8 11)
theorem t49118_ok : checkTreeNode 12 85 10 [1,0,0,2,9,6,5,0,8,4,3] [] [] t49118 = true := by
  decide +kernel
def t49117 : CertTree := (.conflictDup 2 4 5 7)
theorem t49117_ok : checkTreeNode 12 85 10 [1,0,9,2,0,6,5,0,8,4,3] [] [] t49117 = true := by
  decide +kernel
def t49116 : CertTree := (.advance 0 2 t85112)
theorem t49116_ok : checkTreeNode 12 85 10 [1,9,0,2,0,6,5,0,8,4,3] [] [] t49116 = true := by
  dsimp only [t49116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85112_ok]
  decide +kernel
def t49115 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t49115_ok : checkTreeNode 12 85 10 [1,0,0,2,0,6,5,0,8,4,3] [9] [] t49115 = true := by
  decide +kernel
def t49114 : CertTree := (.conflictDup 6 8 8 10)
theorem t49114_ok : checkTreeNode 12 85 10 [1,0,0,2,0,6,5,8,9,4,3] [] [] t49114 = true := by
  decide +kernel
def t49113 : CertTree := (.conflictDup 3 5 5 7)
theorem t49113_ok : checkTreeNode 12 85 10 [1,0,0,2,9,6,5,8,0,4,3] [] [] t49113 = true := by
  decide +kernel
def t49112 : CertTree := (.conflictDup 2 4 5 7)
theorem t49112_ok : checkTreeNode 12 85 10 [1,0,9,2,0,6,5,8,0,4,3] [] [] t49112 = true := by
  decide +kernel
def t49111 : CertTree := (.advance 0 2 t85111)
theorem t49111_ok : checkTreeNode 12 85 10 [1,9,0,2,0,6,5,8,0,4,3] [] [] t49111 = true := by
  dsimp only [t49111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85111_ok]
  decide +kernel
def t49110 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t49110_ok : checkTreeNode 12 85 10 [1,0,0,2,0,6,5,8,0,4,3] [9] [] t49110 = true := by
  decide +kernel
def t49109 : CertTree := (.dual 8 [(1,p 0x2e520e21061e394818a3122082),(1,p 0xa1082)] [])
theorem t49109_ok : checkTreeNode 12 85 10 [1,0,8,2,0,6,5,0,9,4,3] [] [] t49109 = true := by
  decide +kernel
def t49108 : CertTree := (.dual 10000 [(638,p 0x5cb4a05a4e2d262241481ca3162882),(213,p 0x5cb4a05a4e29261e394818a3122082),(1809,p 0xa1082)] [])
theorem t49108_ok : checkTreeNode 12 85 10 [1,0,8,2,0,6,5,9,0,4,3] [] [] t49108 = true := by
  decide +kernel
def t49107 : CertTree := (.conflictDup 3 5 5 7)
theorem t49107_ok : checkTreeNode 12 85 10 [1,0,8,2,9,6,5,0,0,4,3] [] [] t49107 = true := by
  decide +kernel
def t49106 : CertTree := (.conflictDup 0 2 2 4)
theorem t49106_ok : checkTreeNode 12 85 10 [1,9,8,2,0,6,5,0,0,4,3] [] [] t49106 = true := by
  decide +kernel
def t49105 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t49105_ok : checkTreeNode 12 85 10 [1,0,8,2,0,6,5,0,0,4,3] [9] [] t49105 = true := by
  decide +kernel
def t49104 : CertTree := (.branch false t85106 [(2,t85107),(4,t85108),(7,t85109),(8,t85110)])
theorem t49104_ok : checkTreeNode 12 85 10 [1,8,0,2,0,6,5,0,0,4,3] [] [] t49104 = true := by
  dsimp only [t49104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85106_ok,t85107_ok,t85108_ok,t85109_ok,t85110_ok]
  decide +kernel
def t49103 : CertTree := (.dual 10002 [(1000,p 0x5ca41c89e394818a3122082),(667,p 0x4c841c796294814a3122082)] [])
theorem t49103_ok : checkTreeNode 12 85 10 [1,0,6,2,0,0,5,0,9,4,3] [] [] t49103 = true := by
  decide +kernel
def t49102 : CertTree := (.branch false t85101 [(1,t85102),(4,t85103),(5,t85104),(8,t85105)])
theorem t49102_ok : checkTreeNode 12 85 10 [1,0,6,2,0,0,5,9,0,4,3] [] [] t49102 = true := by
  dsimp only [t49102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85101_ok,t85102_ok,t85103_ok,t85104_ok,t85105_ok]
  decide +kernel
def t49101 : CertTree := (.branch false t85096 [(1,t85097),(4,t85098),(7,t85099),(8,t85100)])
theorem t49101_ok : checkTreeNode 12 85 10 [1,0,6,2,0,9,5,0,0,4,3] [] [] t49101 = true := by
  dsimp only [t49101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85096_ok,t85097_ok,t85098_ok,t85099_ok,t85100_ok]
  decide +kernel
def t49100 : CertTree := (.dual 10000 [(1000,p 0xbae5a0e447314398818c3162882),(333,p 0x2e890838f18c50e1882),(334,p 0x421018c60a1082)] [])
theorem t49100_ok : checkTreeNode 12 85 10 [1,0,6,2,9,0,5,0,0,4,3] [] [] t49100 = true := by
  decide +kernel
def t49099 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t49099_ok : checkTreeNode 12 85 10 [1,9,6,2,0,0,5,0,0,4,3] [] [] t49099 = true := by
  decide +kernel
def t49098 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t49098_ok : checkTreeNode 12 85 10 [1,0,6,2,0,0,5,0,0,4,3] [9] [] t49098 = true := by
  decide +kernel
def t25276 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t25276_ok : checkTreeNode 12 85 9 [1,0,0,2,0,0,6,5,8,4,3] [] [] t25276 = true := by
  decide +kernel
def t25275 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t25275_ok : checkTreeNode 12 85 9 [1,0,0,2,0,8,6,5,0,4,3] [] [] t25275 = true := by
  decide +kernel
def t25274 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t25274_ok : checkTreeNode 12 85 9 [1,0,0,2,8,0,6,5,0,4,3] [] [] t25274 = true := by
  decide +kernel
def t25273 : CertTree := (.dual 10003 [(682,p 0xb96940b49c9a2394818a3162882),(151,p 0xb96940b49c89e394814a3162882),(228,p 0xb96940a49c89a314814a3122082),(984,p 0x18c60a1082)] [])
theorem t25273_ok : checkTreeNode 12 85 9 [1,0,8,2,0,0,6,5,0,4,3] [] [] t25273 = true := by
  decide +kernel
def t25272 : CertTree := (.advance 0 2 t49133)
theorem t25272_ok : checkTreeNode 12 85 9 [1,8,0,2,0,0,6,5,0,4,3] [] [] t25272 = true := by
  dsimp only [t25272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49133_ok]
  decide +kernel
def t25271 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t25271_ok : checkTreeNode 12 85 9 [1,0,0,2,0,0,6,5,0,4,3] [8] [] t25271 = true := by
  decide +kernel
def t25270 : CertTree := (.dual 40 [(1,p 0x2a49cc3c62905922082),(3,p 0x2641cc3c62905922082),(1,p 0x2641cc3462904922082),(3,p 0x2239cc34629048a1082)] [])
theorem t25270_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,0,5,8,4,3] [] [] t25270 = true := by
  decide +kernel
def t25269 : CertTree := (.branch false t49128 [(1,t49129),(2,t49130),(4,t49131),(8,t49132)])
theorem t25269_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,8,5,0,4,3] [] [] t25269 = true := by
  dsimp only [t25269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49128_ok,t49129_ok,t49130_ok,t49131_ok,t49132_ok]
  decide +kernel
def t25268 : CertTree := (.branch false t49123 [(1,t49124),(2,t49125),(6,t49126),(8,t49127)])
theorem t25268_ok : checkTreeNode 12 85 9 [1,0,0,2,8,6,0,5,0,4,3] [] [] t25268 = true := by
  dsimp only [t25268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49123_ok,t49124_ok,t49125_ok,t49126_ok,t49127_ok]
  decide +kernel
def t25267 : CertTree := (.dual 9998 [(333,p 0xb9694172ce62241481ca31a3082),(1000,p 0xb96941120e61a314814a3122082),(334,p 0x1ce70a1082)] [])
theorem t25267_ok : checkTreeNode 12 85 9 [1,0,8,2,0,6,0,5,0,4,3] [] [] t25267 = true := by
  decide +kernel
def t25266 : CertTree := (.advance 0 2 t49122)
theorem t25266_ok : checkTreeNode 12 85 9 [1,8,0,2,0,6,0,5,0,4,3] [] [] t25266 = true := by
  dsimp only [t25266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49122_ok]
  decide +kernel
def t25265 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t25265_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,0,5,0,4,3] [8] [] t25265 = true := by
  decide +kernel
def t25264 : CertTree := (.conflictDup 6 8 8 11)
theorem t25264_ok : checkTreeNode 12 85 9 [1,0,0,2,0,0,5,8,6,4,3] [] [] t25264 = true := by
  decide +kernel
def t25263 : CertTree := (.conflictDup 5 7 8 11)
theorem t25263_ok : checkTreeNode 12 85 9 [1,0,0,2,0,8,5,0,6,4,3] [] [] t25263 = true := by
  decide +kernel
def t25262 : CertTree := (.conflictDup 3 5 8 10)
theorem t25262_ok : checkTreeNode 12 85 9 [1,0,0,2,8,0,5,0,6,4,3] [] [] t25262 = true := by
  decide +kernel
def t25261 : CertTree := (.conflictDup 2 4 8 10)
theorem t25261_ok : checkTreeNode 12 85 9 [1,0,8,2,0,0,5,0,6,4,3] [] [] t25261 = true := by
  decide +kernel
def t25260 : CertTree := (.advance 0 2 t49121)
theorem t25260_ok : checkTreeNode 12 85 9 [1,8,0,2,0,0,5,0,6,4,3] [] [] t25260 = true := by
  dsimp only [t25260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49121_ok]
  decide +kernel
def t25259 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t25259_ok : checkTreeNode 12 85 9 [1,0,0,2,0,0,5,0,6,4,3] [8] [] t25259 = true := by
  decide +kernel
def t25258 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t25258_ok : checkTreeNode 12 85 9 [1,0,0,2,0,0,5,6,8,4,3] [] [] t25258 = true := by
  decide +kernel
def t25257 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(834,p 0x48a1082)] [])
theorem t25257_ok : checkTreeNode 12 85 9 [1,0,0,2,0,8,5,6,0,4,3] [] [] t25257 = true := by
  decide +kernel
def t25256 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t25256_ok : checkTreeNode 12 85 9 [1,0,0,2,8,0,5,6,0,4,3] [] [] t25256 = true := by
  decide +kernel
def t25255 : CertTree := (.dual 10003 [(682,p 0xb96940b49c9a2394818a3162882),(151,p 0xb96940b49c89e394814a3162882),(228,p 0xb96940a49c89a314814a3122082),(984,p 0x18c60a1082)] [])
theorem t25255_ok : checkTreeNode 12 85 9 [1,0,8,2,0,0,5,6,0,4,3] [] [] t25255 = true := by
  decide +kernel
def t25254 : CertTree := (.advance 0 2 t49120)
theorem t25254_ok : checkTreeNode 12 85 9 [1,8,0,2,0,0,5,6,0,4,3] [] [] t25254 = true := by
  dsimp only [t25254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49120_ok]
  decide +kernel
def t25253 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t25253_ok : checkTreeNode 12 85 9 [1,0,0,2,0,0,5,6,0,4,3] [8] [] t25253 = true := by
  decide +kernel
def t25252 : CertTree := (.branch false t49115 [(1,t49116),(2,t49117),(4,t49118),(7,t49119)])
theorem t25252_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,5,0,8,4,3] [] [] t25252 = true := by
  dsimp only [t25252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49115_ok,t49116_ok,t49117_ok,t49118_ok,t49119_ok]
  decide +kernel
def t25251 : CertTree := (.branch false t49110 [(1,t49111),(2,t49112),(4,t49113),(8,t49114)])
theorem t25251_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,5,8,0,4,3] [] [] t25251 = true := by
  dsimp only [t25251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49110_ok,t49111_ok,t49112_ok,t49113_ok,t49114_ok]
  decide +kernel
def t25250 : CertTree := (.dual 4998 [(104,p 0xbae5a0e2d0616828b41079e3882),(1042,p 0x1744841c48a1082),(677,p 0x842048a1082),(156,p 0x21080a1082)] [])
theorem t25250_ok : checkTreeNode 12 85 9 [1,0,0,2,8,6,5,0,0,4,3] [] [] t25250 = true := by
  decide +kernel
def t25249 : CertTree := (.branch false t49105 [(1,t49106),(4,t49107),(7,t49108),(8,t49109)])
theorem t25249_ok : checkTreeNode 12 85 9 [1,0,8,2,0,6,5,0,0,4,3] [] [] t25249 = true := by
  dsimp only [t25249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49105_ok,t49106_ok,t49107_ok,t49108_ok,t49109_ok]
  decide +kernel
def t25248 : CertTree := (.advance 0 2 t49104)
theorem t25248_ok : checkTreeNode 12 85 9 [1,8,0,2,0,6,5,0,0,4,3] [] [] t25248 = true := by
  dsimp only [t25248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49104_ok]
  decide +kernel
def t25247 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t25247_ok : checkTreeNode 12 85 9 [1,0,0,2,0,6,5,0,0,4,3] [8] [] t25247 = true := by
  decide +kernel
def t25246 : CertTree := (.branch false t49098 [(1,t49099),(4,t49100),(5,t49101),(7,t49102),(8,t49103)])
theorem t25246_ok : checkTreeNode 12 85 9 [1,0,6,2,0,0,5,0,0,4,3] [] [] t25246 = true := by
  dsimp only [t25246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49098_ok,t49099_ok,t49100_ok,t49101_ok,t49102_ok,t49103_ok]
  decide +kernel
def t12341 : CertTree := (.branch false t25271 [(1,t25272),(2,t25273),(4,t25274),(5,t25275),(8,t25276)])
theorem t12341_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,6,5,0,4,3] [] [] t12341 = true := by
  dsimp only [t12341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25271_ok,t25272_ok,t25273_ok,t25274_ok,t25275_ok,t25276_ok]
  decide +kernel
def t12340 : CertTree := (.branch false t25265 [(1,t25266),(2,t25267),(4,t25268),(6,t25269),(8,t25270)])
theorem t12340_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,0,5,0,4,3] [] [] t12340 = true := by
  dsimp only [t12340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25265_ok,t25266_ok,t25267_ok,t25268_ok,t25269_ok,t25270_ok]
  decide +kernel
def t12339 : CertTree := (.branch false t25259 [(1,t25260),(2,t25261),(4,t25262),(5,t25263),(7,t25264)])
theorem t12339_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,5,0,6,4,3] [] [] t12339 = true := by
  dsimp only [t12339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25259_ok,t25260_ok,t25261_ok,t25262_ok,t25263_ok,t25264_ok]
  decide +kernel
def t12338 : CertTree := (.branch false t25253 [(1,t25254),(2,t25255),(4,t25256),(5,t25257),(8,t25258)])
theorem t12338_ok : checkTreeNode 12 85 8 [1,0,0,2,0,0,5,6,0,4,3] [] [] t12338 = true := by
  dsimp only [t12338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25253_ok,t25254_ok,t25255_ok,t25256_ok,t25257_ok,t25258_ok]
  decide +kernel
def t12337 : CertTree := (.branch false t25247 [(1,t25248),(2,t25249),(4,t25250),(7,t25251),(8,t25252)])
theorem t12337_ok : checkTreeNode 12 85 8 [1,0,0,2,0,6,5,0,0,4,3] [] [] t12337 = true := by
  dsimp only [t12337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25247_ok,t25248_ok,t25249_ok,t25250_ok,t25251_ok,t25252_ok]
  decide +kernel
def t12336 : CertTree := (.advance 2 4 t25246)
theorem t12336_ok : checkTreeNode 12 85 8 [1,0,6,2,0,0,5,0,0,4,3] [] [] t12336 = true := by
  dsimp only [t12336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25246_ok]
  decide +kernel
def t5218 : CertTree := (.dual 10000 [(278,p 0x5513c72905922082),(833,p 0x4d13c62905922082),(139,p 0x3cf34629048a1082),(972,p 0x3cf2c529048a1082),(556,p 0x3cd14a50a1082)] [])
theorem t5218_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,5,6,4,3] [] [] t5218 = true := by
  decide +kernel
def t5217 : CertTree := (.advance 9 11 t12341)
theorem t5217_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,6,5,0,4,3] [] [] t5217 = true := by
  dsimp only [t5217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12341_ok]
  decide +kernel
def t5216 : CertTree := (.advance 9 11 t12340)
theorem t5216_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,0,5,0,4,3] [] [] t5216 = true := by
  dsimp only [t5216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12340_ok]
  decide +kernel
def t5215 : CertTree := (.dual 10 [(1,p 0x172d282e89062873106962882),(1,p 0x4a5218c60a1082)] [])
theorem t5215_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,0,5,0,4,3] [] [] t5215 = true := by
  decide +kernel
def t5214 : CertTree := (.dual 40 [(2,p 0x172d282689e314818a3162882),(3,p 0x172d282689e314814a3122082),(1,p 0x1729282289a294814a3122082),(4,p 0x1e318c),(2,p 0x39ce)] [])
theorem t5214_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,0,5,0,4,3] [] [] t5214 = true := by
  decide +kernel
def t5213 : CertTree := (.conflictDup 0 2 9 11)
theorem t5213_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,0,5,0,4,3] [] [] t5213 = true := by
  decide +kernel
def t5212 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t5212_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,0,5,0,4,3] [6] [] t5212 = true := by
  decide +kernel
def t5211 : CertTree := (.advance 9 11 t12339)
theorem t5211_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,5,0,6,4,3] [] [] t5211 = true := by
  dsimp only [t5211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12339_ok]
  decide +kernel
def t5210 : CertTree := (.advance 9 11 t12338)
theorem t5210_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,5,6,0,4,3] [] [] t5210 = true := by
  dsimp only [t5210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12338_ok]
  decide +kernel
def t5209 : CertTree := (.advance 9 11 t12337)
theorem t5209_ok : checkTreeNode 12 85 7 [1,0,0,2,0,6,5,0,0,4,3] [] [] t5209 = true := by
  dsimp only [t5209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12337_ok]
  decide +kernel
def t5208 : CertTree := (.dual 20 [(1,p 0x175cb41c89062883106962882),(1,p 0x175cb41c88e62873106962882),(2,p 0x4a5218c60a1082)] [])
theorem t5208_ok : checkTreeNode 12 85 7 [1,0,0,2,6,0,5,0,0,4,3] [] [] t5208 = true := by
  decide +kernel
def t5207 : CertTree := (.advance 9 11 t12336)
theorem t5207_ok : checkTreeNode 12 85 7 [1,0,6,2,0,0,5,0,0,4,3] [] [] t5207 = true := by
  dsimp only [t5207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12336_ok]
  decide +kernel
def t5206 : CertTree := (.conflictDup 0 2 9 11)
theorem t5206_ok : checkTreeNode 12 85 7 [1,6,0,2,0,0,5,0,0,4,3] [] [] t5206 = true := by
  decide +kernel
def t5205 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t5205_ok : checkTreeNode 12 85 7 [1,0,0,2,0,0,5,0,0,4,3] [6] [] t5205 = true := by
  decide +kernel
def t1847 : CertTree := (.branch false t5212 [(1,t5213),(2,t5214),(4,t5215),(5,t5216),(6,t5217),(8,t5218)])
theorem t1847_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,0,5,0,4,3] [] [] t1847 = true := by
  dsimp only [t1847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5212_ok,t5213_ok,t5214_ok,t5215_ok,t5216_ok,t5217_ok,t5218_ok]
  decide +kernel
def t1846 : CertTree := (.branch false t5205 [(1,t5206),(2,t5207),(4,t5208),(5,t5209),(7,t5210),(8,t5211)])
theorem t1846_ok : checkTreeNode 12 85 6 [1,0,0,2,0,0,5,0,0,4,3] [] [] t1846 = true := by
  dsimp only [t1846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5205_ok,t5206_ok,t5207_ok,t5208_ok,t5209_ok,t5210_ok,t5211_ok]
  decide +kernel
end Pure12L85
