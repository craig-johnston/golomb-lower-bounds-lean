import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211134 : CertTree := (.conflictDup 2 4 7 9)
theorem t211134_ok : checkTreeNode 12 85 19 [1,6,18,4,9,2,14,10,12,5,3] [] [] t211134 = true := by
  decide +kernel
def t211133 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211133_ok : checkTreeNode 12 85 19 [1,6,0,4,9,2,14,10,12,5,3] [18] [] t211133 = true := by
  decide +kernel
def t210943 : CertTree := (.branch false t211133 [(2,t211134)])
theorem t210943_ok : checkTreeNode 12 85 18 [1,6,0,4,9,2,14,10,12,5,3] [] [] t210943 = true := by
  dsimp only [t210943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211133_ok,t211134_ok]
  decide +kernel
def t210280 : CertTree := (.advance 8 10 t210943)
theorem t210280_ok : checkTreeNode 12 85 17 [1,6,0,4,9,2,14,10,12,5,3] [] [] t210280 = true := by
  dsimp only [t210280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210943_ok]
  decide +kernel
def t208505 : CertTree := (.conflictDup 4 7 8 11)
theorem t208505_ok : checkTreeNode 12 85 16 [1,6,0,4,10,2,11,9,15,5,3] [] [] t208505 = true := by
  decide +kernel
def t208504 : CertTree := (.conflictDup 0 3 5 8)
theorem t208504_ok : checkTreeNode 12 85 16 [1,6,15,4,10,2,11,9,0,5,3] [] [] t208504 = true := by
  decide +kernel
def t208503 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208503_ok : checkTreeNode 12 85 16 [1,6,0,4,10,2,11,9,0,5,3] [15] [] t208503 = true := by
  decide +kernel
def t208502 : CertTree := (.advance 5 7 t210280)
theorem t208502_ok : checkTreeNode 12 85 16 [1,6,0,4,9,2,14,10,12,5,3] [] [] t208502 = true := by
  dsimp only [t208502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210280_ok]
  decide +kernel
def t208501 : CertTree := (.conflictDup 1 3 7 9)
theorem t208501_ok : checkTreeNode 12 85 16 [1,7,13,4,0,2,10,15,5,6,3] [] [] t208501 = true := by
  decide +kernel
def t208500 : CertTree := (.conflictDup 2 4 4 6)
theorem t208500_ok : checkTreeNode 12 85 16 [1,7,13,4,15,2,10,0,5,6,3] [] [] t208500 = true := by
  decide +kernel
def t208499 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t208499_ok : checkTreeNode 12 85 16 [1,7,13,4,0,2,10,0,5,6,3] [15] [] t208499 = true := by
  decide +kernel
def t202446 : CertTree := (.conflictDup 6 8 8 10)
theorem t202446_ok : checkTreeNode 12 85 15 [1,6,0,4,11,2,10,9,14,5,3] [] [] t202446 = true := by
  decide +kernel
def t202445 : CertTree := (.conflictDup 0 3 5 8)
theorem t202445_ok : checkTreeNode 12 85 15 [1,6,14,4,11,2,10,9,0,5,3] [] [] t202445 = true := by
  decide +kernel
def t202444 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t202444_ok : checkTreeNode 12 85 15 [1,6,0,4,11,2,10,9,0,5,3] [14] [] t202444 = true := by
  decide +kernel
def t202443 : CertTree := (.branch false t208503 [(2,t208504),(8,t208505)])
theorem t202443_ok : checkTreeNode 12 85 15 [1,6,0,4,10,2,11,9,0,5,3] [] [] t202443 = true := by
  dsimp only [t202443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208503_ok,t208504_ok,t208505_ok]
  decide +kernel
def t202442 : CertTree := (.advance 3 6 t208502)
theorem t202442_ok : checkTreeNode 12 85 15 [1,6,0,4,9,2,14,10,12,5,3] [] [] t202442 = true := by
  dsimp only [t202442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208502_ok]
  decide +kernel
def t202441 : CertTree := (.conflictDup 1 3 8 11)
theorem t202441_ok : checkTreeNode 12 85 15 [1,6,14,4,9,2,0,10,12,5,3] [] [] t202441 = true := by
  decide +kernel
def t202440 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202440_ok : checkTreeNode 12 85 15 [1,6,0,4,9,2,0,10,12,5,3] [14] [] t202440 = true := by
  decide +kernel
def t202439 : CertTree := (.branch false t208499 [(4,t208500),(7,t208501)])
theorem t202439_ok : checkTreeNode 12 85 15 [1,7,13,4,0,2,10,0,5,6,3] [] [] t202439 = true := by
  dsimp only [t202439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208499_ok,t208500_ok,t208501_ok]
  decide +kernel
def t188764 : CertTree := (.conflictDup 3 5 8 11)
theorem t188764_ok : checkTreeNode 12 85 14 [1,6,0,4,13,2,10,11,9,5,3] [] [] t188764 = true := by
  decide +kernel
def t188763 : CertTree := (.conflictDup 2 4 8 11)
theorem t188763_ok : checkTreeNode 12 85 14 [1,6,13,4,0,2,10,11,9,5,3] [] [] t188763 = true := by
  decide +kernel
def t188762 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188762_ok : checkTreeNode 12 85 14 [1,6,0,4,0,2,10,11,9,5,3] [13] [] t188762 = true := by
  decide +kernel
def t188761 : CertTree := (.branch false t202444 [(2,t202445),(8,t202446)])
theorem t188761_ok : checkTreeNode 12 85 14 [1,6,0,4,11,2,10,9,0,5,3] [] [] t188761 = true := by
  dsimp only [t188761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202444_ok,t202445_ok,t202446_ok]
  decide +kernel
def t188760 : CertTree := (.advance 3 5 t202443)
theorem t188760_ok : checkTreeNode 12 85 14 [1,6,0,4,10,2,11,9,0,5,3] [] [] t188760 = true := by
  dsimp only [t188760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202443_ok]
  decide +kernel
def t188759 : CertTree := (.conflictDup 4 6 8 10)
theorem t188759_ok : checkTreeNode 12 85 14 [1,6,0,4,13,2,9,12,10,5,3] [] [] t188759 = true := by
  decide +kernel
def t188758 : CertTree := (.conflictDup 1 4 5 8)
theorem t188758_ok : checkTreeNode 12 85 14 [1,6,13,4,0,2,9,12,10,5,3] [] [] t188758 = true := by
  decide +kernel
def t188757 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188757_ok : checkTreeNode 12 85 14 [1,6,0,4,0,2,9,12,10,5,3] [13] [] t188757 = true := by
  decide +kernel
def t188756 : CertTree := (.conflictDup 3 5 8 10)
theorem t188756_ok : checkTreeNode 12 85 14 [1,6,0,4,13,2,9,10,12,5,3] [] [] t188756 = true := by
  decide +kernel
def t188755 : CertTree := (.conflictDup 0 3 8 11)
theorem t188755_ok : checkTreeNode 12 85 14 [1,6,13,4,0,2,9,10,12,5,3] [] [] t188755 = true := by
  decide +kernel
def t188754 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188754_ok : checkTreeNode 12 85 14 [1,6,0,4,0,2,9,10,12,5,3] [13] [] t188754 = true := by
  decide +kernel
def t188753 : CertTree := (.conflictDup 5 8 8 11)
theorem t188753_ok : checkTreeNode 12 85 14 [1,6,0,4,12,2,9,10,13,5,3] [] [] t188753 = true := by
  decide +kernel
def t188752 : CertTree := (.conflictDup 1 3 6 8)
theorem t188752_ok : checkTreeNode 12 85 14 [1,6,13,4,12,2,9,10,0,5,3] [] [] t188752 = true := by
  decide +kernel
def t188751 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188751_ok : checkTreeNode 12 85 14 [1,6,0,4,12,2,9,10,0,5,3] [13] [] t188751 = true := by
  decide +kernel
def t188750 : CertTree := (.branch false t202440 [(2,t202441),(6,t202442)])
theorem t188750_ok : checkTreeNode 12 85 14 [1,6,0,4,9,2,0,10,12,5,3] [] [] t188750 = true := by
  dsimp only [t188750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202440_ok,t202441_ok,t202442_ok]
  decide +kernel
def t188749 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t188749_ok : checkTreeNode 12 85 14 [1,7,0,4,0,2,10,13,5,6,3] [] [] t188749 = true := by
  decide +kernel
def t188748 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t188748_ok : checkTreeNode 12 85 14 [1,7,0,4,13,2,10,0,5,6,3] [] [] t188748 = true := by
  decide +kernel
def t188747 : CertTree := (.advance 8 11 t202439)
theorem t188747_ok : checkTreeNode 12 85 14 [1,7,13,4,0,2,10,0,5,6,3] [] [] t188747 = true := by
  dsimp only [t188747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202439_ok]
  decide +kernel
def t188746 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t188746_ok : checkTreeNode 12 85 14 [1,7,0,4,0,2,10,0,5,6,3] [13] [] t188746 = true := by
  decide +kernel
def t161982 : CertTree := (.conflictDup 4 6 8 10)
theorem t161982_ok : checkTreeNode 12 85 13 [1,6,0,4,12,2,11,10,9,5,3] [] [] t161982 = true := by
  decide +kernel
def t161981 : CertTree := (.conflictDup 0 3 7 9)
theorem t161981_ok : checkTreeNode 12 85 13 [1,6,12,4,0,2,11,10,9,5,3] [] [] t161981 = true := by
  decide +kernel
def t161980 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t161980_ok : checkTreeNode 12 85 13 [1,6,0,4,0,2,11,10,9,5,3] [12] [] t161980 = true := by
  decide +kernel
def t161979 : CertTree := (.branch false t188762 [(2,t188763),(4,t188764)])
theorem t161979_ok : checkTreeNode 12 85 13 [1,6,0,4,0,2,10,11,9,5,3] [] [] t161979 = true := by
  dsimp only [t161979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188762_ok,t188763_ok,t188764_ok]
  decide +kernel
def t161978 : CertTree := (.conflictDup 3 6 8 11)
theorem t161978_ok : checkTreeNode 12 85 13 [1,6,0,4,12,2,11,9,10,5,3] [] [] t161978 = true := by
  decide +kernel
def t161977 : CertTree := (.conflictDup 1 3 8 11)
theorem t161977_ok : checkTreeNode 12 85 13 [1,6,12,4,0,2,11,9,10,5,3] [] [] t161977 = true := by
  decide +kernel
def t161976 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t161976_ok : checkTreeNode 12 85 13 [1,6,0,4,0,2,11,9,10,5,3] [12] [] t161976 = true := by
  decide +kernel
def t161975 : CertTree := (.advance 4 6 t188761)
theorem t161975_ok : checkTreeNode 12 85 13 [1,6,0,4,11,2,10,9,0,5,3] [] [] t161975 = true := by
  dsimp only [t161975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188761_ok]
  decide +kernel
def t161974 : CertTree := (.advance 5 7 t188760)
theorem t161974_ok : checkTreeNode 12 85 13 [1,6,0,4,10,2,11,9,0,5,3] [] [] t161974 = true := by
  dsimp only [t161974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188760_ok]
  decide +kernel
def t161973 : CertTree := (.branch false t188757 [(2,t188758),(4,t188759)])
theorem t161973_ok : checkTreeNode 12 85 13 [1,6,0,4,0,2,9,12,10,5,3] [] [] t161973 = true := by
  dsimp only [t161973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188757_ok,t188758_ok,t188759_ok]
  decide +kernel
def t161972 : CertTree := (.conflictDup 3 6 8 11)
theorem t161972_ok : checkTreeNode 12 85 13 [1,6,0,4,12,2,9,0,10,5,3] [] [] t161972 = true := by
  decide +kernel
def t161971 : CertTree := (.conflictDup 1 3 8 11)
theorem t161971_ok : checkTreeNode 12 85 13 [1,6,12,4,0,2,9,0,10,5,3] [] [] t161971 = true := by
  decide +kernel
def t161970 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161970_ok : checkTreeNode 12 85 13 [1,6,0,4,0,2,9,0,10,5,3] [12] [] t161970 = true := by
  decide +kernel
def t161969 : CertTree := (.branch false t188754 [(2,t188755),(4,t188756)])
theorem t161969_ok : checkTreeNode 12 85 13 [1,6,0,4,0,2,9,10,12,5,3] [] [] t161969 = true := by
  dsimp only [t161969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188754_ok,t188755_ok,t188756_ok]
  decide +kernel
def t161968 : CertTree := (.branch false t188751 [(2,t188752),(8,t188753)])
theorem t161968_ok : checkTreeNode 12 85 13 [1,6,0,4,12,2,9,10,0,5,3] [] [] t161968 = true := by
  dsimp only [t161968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188751_ok,t188752_ok,t188753_ok]
  decide +kernel
def t161967 : CertTree := (.conflictDup 0 3 6 8)
theorem t161967_ok : checkTreeNode 12 85 13 [1,6,12,4,0,2,9,10,0,5,3] [] [] t161967 = true := by
  decide +kernel
def t161966 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161966_ok : checkTreeNode 12 85 13 [1,6,0,4,0,2,9,10,0,5,3] [12] [] t161966 = true := by
  decide +kernel
def t161965 : CertTree := (.advance 3 5 t188750)
theorem t161965_ok : checkTreeNode 12 85 13 [1,6,0,4,9,2,0,10,12,5,3] [] [] t161965 = true := by
  dsimp only [t161965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188750_ok]
  decide +kernel
def t161964 : CertTree := (.dual 1 [(1,p 0x94a418c6)] [])
theorem t161964_ok : checkTreeNode 12 85 13 [1,6,0,4,9,2,12,10,0,5,3] [] [] t161964 = true := by
  decide +kernel
def t161963 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t161963_ok : checkTreeNode 12 85 13 [1,6,12,4,9,2,0,10,0,5,3] [] [] t161963 = true := by
  decide +kernel
def t161962 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161962_ok : checkTreeNode 12 85 13 [1,6,0,4,9,2,0,10,0,5,3] [12] [] t161962 = true := by
  decide +kernel
def t161961 : CertTree := (.conflictDup 5 7 8 11)
theorem t161961_ok : checkTreeNode 12 85 13 [1,7,0,4,0,2,12,10,5,6,3] [] [] t161961 = true := by
  decide +kernel
def t161960 : CertTree := (.conflictDup 4 6 8 11)
theorem t161960_ok : checkTreeNode 12 85 13 [1,7,0,4,12,2,0,10,5,6,3] [] [] t161960 = true := by
  decide +kernel
def t161959 : CertTree := (.conflictDup 0 4 7 11)
theorem t161959_ok : checkTreeNode 12 85 13 [1,7,12,4,0,2,0,10,5,6,3] [] [] t161959 = true := by
  decide +kernel
def t161958 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t161958_ok : checkTreeNode 12 85 13 [1,7,0,4,0,2,0,10,5,6,3] [12] [] t161958 = true := by
  decide +kernel
def t161957 : CertTree := (.branch false t188746 [(2,t188747),(4,t188748),(7,t188749)])
theorem t161957_ok : checkTreeNode 12 85 13 [1,7,0,4,0,2,10,0,5,6,3] [] [] t161957 = true := by
  dsimp only [t161957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188746_ok,t188747_ok,t188748_ok,t188749_ok]
  decide +kernel
def t123946 : CertTree := (.branch false t161980 [(2,t161981),(4,t161982)])
theorem t123946_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,11,10,9,5,3] [] [] t123946 = true := by
  dsimp only [t123946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161980_ok,t161981_ok,t161982_ok]
  decide +kernel
def t123945 : CertTree := (.conflictDup 3 6 8 11)
theorem t123945_ok : checkTreeNode 12 85 12 [1,6,0,4,11,2,0,10,9,5,3] [] [] t123945 = true := by
  decide +kernel
def t123944 : CertTree := (.conflictDup 1 3 8 11)
theorem t123944_ok : checkTreeNode 12 85 12 [1,6,11,4,0,2,0,10,9,5,3] [] [] t123944 = true := by
  decide +kernel
def t123943 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123943_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,0,10,9,5,3] [11] [] t123943 = true := by
  decide +kernel
def t123942 : CertTree := (.advance 5 7 t161979)
theorem t123942_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,10,11,9,5,3] [] [] t123942 = true := by
  dsimp only [t123942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161979_ok]
  decide +kernel
def t123941 : CertTree := (.conflictDup 3 6 8 11)
theorem t123941_ok : checkTreeNode 12 85 12 [1,6,0,4,11,2,10,0,9,5,3] [] [] t123941 = true := by
  decide +kernel
def t123940 : CertTree := (.conflictDup 1 3 8 11)
theorem t123940_ok : checkTreeNode 12 85 12 [1,6,11,4,0,2,10,0,9,5,3] [] [] t123940 = true := by
  decide +kernel
def t123939 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123939_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,10,0,9,5,3] [11] [] t123939 = true := by
  decide +kernel
def t123938 : CertTree := (.branch false t161976 [(2,t161977),(4,t161978)])
theorem t123938_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,11,9,10,5,3] [] [] t123938 = true := by
  dsimp only [t123938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161976_ok,t161977_ok,t161978_ok]
  decide +kernel
def t123937 : CertTree := (.conflictDup 3 5 8 10)
theorem t123937_ok : checkTreeNode 12 85 12 [1,6,0,4,11,2,0,9,10,5,3] [] [] t123937 = true := by
  decide +kernel
def t123936 : CertTree := (.conflictDup 0 3 8 11)
theorem t123936_ok : checkTreeNode 12 85 12 [1,6,11,4,0,2,0,9,10,5,3] [] [] t123936 = true := by
  decide +kernel
def t123935 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123935_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,0,9,10,5,3] [11] [] t123935 = true := by
  decide +kernel
def t123934 : CertTree := (.conflictDup 6 8 8 11)
theorem t123934_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,10,9,11,5,3] [] [] t123934 = true := by
  decide +kernel
def t123933 : CertTree := (.advance 5 7 t161975)
theorem t123933_ok : checkTreeNode 12 85 12 [1,6,0,4,11,2,10,9,0,5,3] [] [] t123933 = true := by
  dsimp only [t123933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161975_ok]
  decide +kernel
def t123932 : CertTree := (.conflictDup 1 4 5 8)
theorem t123932_ok : checkTreeNode 12 85 12 [1,6,11,4,0,2,10,9,0,5,3] [] [] t123932 = true := by
  decide +kernel
def t123931 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123931_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,10,9,0,5,3] [11] [] t123931 = true := by
  decide +kernel
def t123930 : CertTree := (.conflictDup 3 6 8 10)
theorem t123930_ok : checkTreeNode 12 85 12 [1,6,0,4,10,2,0,9,11,5,3] [] [] t123930 = true := by
  decide +kernel
def t123929 : CertTree := (.advance 4 6 t161974)
theorem t123929_ok : checkTreeNode 12 85 12 [1,6,0,4,10,2,11,9,0,5,3] [] [] t123929 = true := by
  dsimp only [t123929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161974_ok]
  decide +kernel
def t123928 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t123928_ok : checkTreeNode 12 85 12 [1,6,11,4,10,2,0,9,0,5,3] [] [] t123928 = true := by
  decide +kernel
def t123927 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t123927_ok : checkTreeNode 12 85 12 [1,6,0,4,10,2,0,9,0,5,3] [11] [] t123927 = true := by
  decide +kernel
def t123926 : CertTree := (.branch false t161970 [(2,t161971),(4,t161972),(7,t161973)])
theorem t123926_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,9,0,10,5,3] [] [] t123926 = true := by
  dsimp only [t123926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161970_ok,t161971_ok,t161972_ok,t161973_ok]
  decide +kernel
def t123925 : CertTree := (.branch false t161966 [(2,t161967),(4,t161968),(8,t161969)])
theorem t123925_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,9,10,0,5,3] [] [] t123925 = true := by
  dsimp only [t123925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161966_ok,t161967_ok,t161968_ok,t161969_ok]
  decide +kernel
def t123924 : CertTree := (.branch false t161962 [(2,t161963),(6,t161964),(8,t161965)])
theorem t123924_ok : checkTreeNode 12 85 12 [1,6,0,4,9,2,0,10,0,5,3] [] [] t123924 = true := by
  dsimp only [t123924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161962_ok,t161963_ok,t161964_ok,t161965_ok]
  decide +kernel
def t123923 : CertTree := (.branch false t161958 [(2,t161959),(4,t161960),(6,t161961)])
theorem t123923_ok : checkTreeNode 12 85 12 [1,7,0,4,0,2,0,10,5,6,3] [] [] t123923 = true := by
  dsimp only [t123923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161958_ok,t161959_ok,t161960_ok,t161961_ok]
  decide +kernel
def t123922 : CertTree := (.advance 5 7 t161957)
theorem t123922_ok : checkTreeNode 12 85 12 [1,7,0,4,0,2,10,0,5,6,3] [] [] t123922 = true := by
  dsimp only [t123922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161957_ok]
  decide +kernel
def t123921 : CertTree := (.dual 10000 [(741,p 0x22394824418820c2),(740,p 0x1e314824418820c2),(371,p 0x394a1c318818c2)] [])
theorem t123921_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,8,11,5,9,3] [] [] t123921 = true := by
  decide +kernel
def t123920 : CertTree := (.conflictDup 3 6 8 11)
theorem t123920_ok : checkTreeNode 12 85 12 [1,6,0,4,11,2,8,0,5,9,3] [] [] t123920 = true := by
  decide +kernel
def t123919 : CertTree := (.conflictDup 1 3 8 11)
theorem t123919_ok : checkTreeNode 12 85 12 [1,6,11,4,0,2,8,0,5,9,3] [] [] t123919 = true := by
  decide +kernel
def t123918 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123918_ok : checkTreeNode 12 85 12 [1,6,0,4,0,2,8,0,5,9,3] [11] [] t123918 = true := by
  decide +kernel
def t86899 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t86899_ok : checkTreeNode 12 85 11 [1,0,0,4,0,2,7,10,6,5,3] [] [] t86899 = true := by
  decide +kernel
def t86898 : CertTree := (.conflictDup 3 5 8 11)
theorem t86898_ok : checkTreeNode 12 85 11 [1,0,0,4,10,2,7,0,6,5,3] [] [] t86898 = true := by
  decide +kernel
def t86897 : CertTree := (.conflictDup 2 4 8 11)
theorem t86897_ok : checkTreeNode 12 85 11 [1,0,10,4,0,2,7,0,6,5,3] [] [] t86897 = true := by
  decide +kernel
def t86896 : CertTree := (.conflictDup 0 2 8 10)
theorem t86896_ok : checkTreeNode 12 85 11 [1,10,0,4,0,2,7,0,6,5,3] [] [] t86896 = true := by
  decide +kernel
def t86895 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t86895_ok : checkTreeNode 12 85 11 [1,0,0,4,0,2,7,0,6,5,3] [10] [] t86895 = true := by
  decide +kernel
def t86894 : CertTree := (.branch false t123943 [(2,t123944),(4,t123945),(6,t123946)])
theorem t86894_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,0,10,9,5,3] [] [] t86894 = true := by
  dsimp only [t86894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123943_ok,t123944_ok,t123945_ok,t123946_ok]
  decide +kernel
def t86893 : CertTree := (.branch false t123939 [(2,t123940),(4,t123941),(7,t123942)])
theorem t86893_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,10,0,9,5,3] [] [] t86893 = true := by
  dsimp only [t86893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123939_ok,t123940_ok,t123941_ok,t123942_ok]
  decide +kernel
def t86892 : CertTree := (.conflictDup 3 5 8 10)
theorem t86892_ok : checkTreeNode 12 85 11 [1,6,0,4,10,2,0,0,9,5,3] [] [] t86892 = true := by
  decide +kernel
def t86891 : CertTree := (.conflictDup 0 3 8 11)
theorem t86891_ok : checkTreeNode 12 85 11 [1,6,10,4,0,2,0,0,9,5,3] [] [] t86891 = true := by
  decide +kernel
def t86890 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t86890_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,0,0,9,5,3] [10] [] t86890 = true := by
  decide +kernel
def t86889 : CertTree := (.branch false t123935 [(2,t123936),(4,t123937),(6,t123938)])
theorem t86889_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,0,9,10,5,3] [] [] t86889 = true := by
  dsimp only [t86889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123935_ok,t123936_ok,t123937_ok,t123938_ok]
  decide +kernel
def t86888 : CertTree := (.branch false t123931 [(2,t123932),(4,t123933),(8,t123934)])
theorem t86888_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,10,9,0,5,3] [] [] t86888 = true := by
  dsimp only [t86888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123931_ok,t123932_ok,t123933_ok,t123934_ok]
  decide +kernel
def t86887 : CertTree := (.branch false t123927 [(2,t123928),(6,t123929),(8,t123930)])
theorem t86887_ok : checkTreeNode 12 85 11 [1,6,0,4,10,2,0,9,0,5,3] [] [] t86887 = true := by
  dsimp only [t86887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123927_ok,t123928_ok,t123929_ok,t123930_ok]
  decide +kernel
def t86886 : CertTree := (.dual 4 [(1,p 0xb92941120e61a3148)] [])
theorem t86886_ok : checkTreeNode 12 85 11 [1,6,10,4,0,2,0,9,0,5,3] [] [] t86886 = true := by
  decide +kernel
def t86885 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86885_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,0,9,0,5,3] [10] [] t86885 = true := by
  decide +kernel
def t86884 : CertTree := (.advance 5 7 t123926)
theorem t86884_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,9,0,10,5,3] [] [] t86884 = true := by
  dsimp only [t86884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123926_ok]
  decide +kernel
def t86883 : CertTree := (.advance 5 7 t123925)
theorem t86883_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,9,10,0,5,3] [] [] t86883 = true := by
  dsimp only [t86883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123925_ok]
  decide +kernel
def t86882 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t86882_ok : checkTreeNode 12 85 11 [1,6,0,4,10,2,9,0,0,5,3] [] [] t86882 = true := by
  decide +kernel
def t86881 : CertTree := (.dual 4 [(1,p 0xba2420e21061a3148),(1,p 0x264210)] [])
theorem t86881_ok : checkTreeNode 12 85 11 [1,6,10,4,0,2,9,0,0,5,3] [] [] t86881 = true := by
  decide +kernel
def t86880 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86880_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,9,0,0,5,3] [10] [] t86880 = true := by
  decide +kernel
def t86879 : CertTree := (.conflictDup 3 6 8 10)
theorem t86879_ok : checkTreeNode 12 85 11 [1,6,0,4,9,2,0,0,10,5,3] [] [] t86879 = true := by
  decide +kernel
def t86878 : CertTree := (.advance 4 6 t123924)
theorem t86878_ok : checkTreeNode 12 85 11 [1,6,0,4,9,2,0,10,0,5,3] [] [] t86878 = true := by
  dsimp only [t86878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123924_ok]
  decide +kernel
def t86877 : CertTree := (.dual 1 [(1,p 0x4c842018c6)] [])
theorem t86877_ok : checkTreeNode 12 85 11 [1,6,0,4,9,2,10,0,0,5,3] [] [] t86877 = true := by
  decide +kernel
def t86876 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t86876_ok : checkTreeNode 12 85 11 [1,6,10,4,9,2,0,0,0,5,3] [] [] t86876 = true := by
  decide +kernel
def t86875 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t86875_ok : checkTreeNode 12 85 11 [1,6,0,4,9,2,0,0,0,5,3] [10] [] t86875 = true := by
  decide +kernel
def t86874 : CertTree := (.advance 8 10 t123923)
theorem t86874_ok : checkTreeNode 12 85 11 [1,7,0,4,0,2,0,10,5,6,3] [] [] t86874 = true := by
  dsimp only [t86874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123923_ok]
  decide +kernel
def t86873 : CertTree := (.advance 8 10 t123922)
theorem t86873_ok : checkTreeNode 12 85 11 [1,7,0,4,0,2,10,0,5,6,3] [] [] t86873 = true := by
  dsimp only [t86873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123922_ok]
  decide +kernel
def t86872 : CertTree := (.conflictDup 3 5 8 11)
theorem t86872_ok : checkTreeNode 12 85 11 [1,7,0,4,10,2,0,0,5,6,3] [] [] t86872 = true := by
  decide +kernel
def t86871 : CertTree := (.conflictDup 2 4 8 11)
theorem t86871_ok : checkTreeNode 12 85 11 [1,7,10,4,0,2,0,0,5,6,3] [] [] t86871 = true := by
  decide +kernel
def t86870 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t86870_ok : checkTreeNode 12 85 11 [1,7,0,4,0,2,0,0,5,6,3] [10] [] t86870 = true := by
  decide +kernel
def t86869 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t86869_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,10,9,5,8,3] [] [] t86869 = true := by
  decide +kernel
def t86868 : CertTree := (.conflictDup 3 6 8 11)
theorem t86868_ok : checkTreeNode 12 85 11 [1,6,0,4,10,2,0,9,5,8,3] [] [] t86868 = true := by
  decide +kernel
def t86867 : CertTree := (.conflictDup 1 3 8 11)
theorem t86867_ok : checkTreeNode 12 85 11 [1,6,10,4,0,2,0,9,5,8,3] [] [] t86867 = true := by
  decide +kernel
def t86866 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86866_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,0,9,5,8,3] [10] [] t86866 = true := by
  decide +kernel
def t86865 : CertTree := (.conflictDup 5 7 9 11)
theorem t86865_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,10,8,5,9,3] [] [] t86865 = true := by
  decide +kernel
def t86864 : CertTree := (.conflictDup 4 6 9 11)
theorem t86864_ok : checkTreeNode 12 85 11 [1,6,0,4,10,2,0,8,5,9,3] [] [] t86864 = true := by
  decide +kernel
def t86863 : CertTree := (.conflictDup 0 3 8 11)
theorem t86863_ok : checkTreeNode 12 85 11 [1,6,10,4,0,2,0,8,5,9,3] [] [] t86863 = true := by
  decide +kernel
def t86862 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86862_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,0,8,5,9,3] [10] [] t86862 = true := by
  decide +kernel
def t86861 : CertTree := (.branch false t123918 [(2,t123919),(4,t123920),(7,t123921)])
theorem t86861_ok : checkTreeNode 12 85 11 [1,6,0,4,0,2,8,0,5,9,3] [] [] t86861 = true := by
  dsimp only [t86861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123918_ok,t123919_ok,t123920_ok,t123921_ok]
  decide +kernel
def t50951 : CertTree := (.branch false t86895 [(1,t86896),(2,t86897),(4,t86898),(7,t86899)])
theorem t50951_ok : checkTreeNode 12 85 10 [1,0,0,4,0,2,7,0,6,5,3] [] [] t50951 = true := by
  dsimp only [t50951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86895_ok,t86896_ok,t86897_ok,t86898_ok,t86899_ok]
  decide +kernel
def t50950 : CertTree := (.branch false t86890 [(2,t86891),(4,t86892),(6,t86893),(7,t86894)])
theorem t50950_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,0,0,9,5,3] [] [] t50950 = true := by
  dsimp only [t50950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86890_ok,t86891_ok,t86892_ok,t86893_ok,t86894_ok]
  decide +kernel
def t50949 : CertTree := (.branch false t86885 [(2,t86886),(4,t86887),(6,t86888),(8,t86889)])
theorem t50949_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,0,9,0,5,3] [] [] t50949 = true := by
  dsimp only [t50949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86885_ok,t86886_ok,t86887_ok,t86888_ok,t86889_ok]
  decide +kernel
def t50948 : CertTree := (.branch false t86880 [(2,t86881),(4,t86882),(7,t86883),(8,t86884)])
theorem t50948_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,9,0,0,5,3] [] [] t50948 = true := by
  dsimp only [t50948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86880_ok,t86881_ok,t86882_ok,t86883_ok,t86884_ok]
  decide +kernel
def t50947 : CertTree := (.branch false t86875 [(2,t86876),(6,t86877),(7,t86878),(8,t86879)])
theorem t50947_ok : checkTreeNode 12 85 10 [1,6,0,4,9,2,0,0,0,5,3] [] [] t50947 = true := by
  dsimp only [t50947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86875_ok,t86876_ok,t86877_ok,t86878_ok,t86879_ok]
  decide +kernel
def t50946 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t50946_ok : checkTreeNode 12 85 10 [1,6,9,4,0,2,0,0,0,5,3] [] [] t50946 = true := by
  decide +kernel
def t50945 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50945_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,0,0,0,5,3] [9] [] t50945 = true := by
  decide +kernel
def t50944 : CertTree := (.branch false t86870 [(2,t86871),(4,t86872),(6,t86873),(7,t86874)])
theorem t50944_ok : checkTreeNode 12 85 10 [1,7,0,4,0,2,0,0,5,6,3] [] [] t50944 = true := by
  dsimp only [t50944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86870_ok,t86871_ok,t86872_ok,t86873_ok,t86874_ok]
  decide +kernel
def t50943 : CertTree := (.branch false t86866 [(2,t86867),(4,t86868),(6,t86869)])
theorem t50943_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,0,9,5,8,3] [] [] t50943 = true := by
  dsimp only [t50943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86866_ok,t86867_ok,t86868_ok,t86869_ok]
  decide +kernel
def t50942 : CertTree := (.conflictDup 5 7 9 11)
theorem t50942_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,9,0,5,8,3] [] [] t50942 = true := by
  decide +kernel
def t50941 : CertTree := (.conflictDup 4 6 9 11)
theorem t50941_ok : checkTreeNode 12 85 10 [1,6,0,4,9,2,0,0,5,8,3] [] [] t50941 = true := by
  decide +kernel
def t50940 : CertTree := (.conflictDup 0 3 8 11)
theorem t50940_ok : checkTreeNode 12 85 10 [1,6,9,4,0,2,0,0,5,8,3] [] [] t50940 = true := by
  decide +kernel
def t50939 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50939_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,0,0,5,8,3] [9] [] t50939 = true := by
  decide +kernel
def t50938 : CertTree := (.branch false t86862 [(2,t86863),(4,t86864),(6,t86865)])
theorem t50938_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,0,8,5,9,3] [] [] t50938 = true := by
  dsimp only [t50938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86862_ok,t86863_ok,t86864_ok,t86865_ok]
  decide +kernel
def t50937 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50937_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,9,8,5,0,3] [] [] t50937 = true := by
  decide +kernel
def t50936 : CertTree := (.conflictDup 3 5 7 9)
theorem t50936_ok : checkTreeNode 12 85 10 [1,6,0,4,9,2,0,8,5,0,3] [] [] t50936 = true := by
  decide +kernel
def t50935 : CertTree := (.conflictDup 2 4 7 9)
theorem t50935_ok : checkTreeNode 12 85 10 [1,6,9,4,0,2,0,8,5,0,3] [] [] t50935 = true := by
  decide +kernel
def t50934 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t50934_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,0,8,5,0,3] [9] [] t50934 = true := by
  decide +kernel
def t50933 : CertTree := (.advance 5 7 t86861)
theorem t50933_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,8,0,5,9,3] [] [] t50933 = true := by
  dsimp only [t50933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86861_ok]
  decide +kernel
def t50932 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50932_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,8,9,5,0,3] [] [] t50932 = true := by
  decide +kernel
def t50931 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2),(1111,p 0x5294)] [])
theorem t50931_ok : checkTreeNode 12 85 10 [1,6,0,4,9,2,8,0,5,0,3] [] [] t50931 = true := by
  decide +kernel
def t50930 : CertTree := (.dual 10001 [(1667,p 0x172d4926420e21061e3148),(833,p 0x5cb5249908388418314a)] [])
theorem t50930_ok : checkTreeNode 12 85 10 [1,6,9,4,0,2,8,0,5,0,3] [] [] t50930 = true := by
  decide +kernel
def t50929 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t50929_ok : checkTreeNode 12 85 10 [1,6,0,4,0,2,8,0,5,0,3] [9] [] t50929 = true := by
  decide +kernel
def t26636 : CertTree := (.advance 5 7 t50951)
theorem t26636_ok : checkTreeNode 12 85 9 [1,0,0,4,0,2,7,0,6,5,3] [] [] t26636 = true := by
  dsimp only [t26636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50951_ok]
  decide +kernel
def t26635 : CertTree := (.branch false t50945 [(2,t50946),(4,t50947),(6,t50948),(7,t50949),(8,t50950)])
theorem t26635_ok : checkTreeNode 12 85 9 [1,6,0,4,0,2,0,0,0,5,3] [] [] t26635 = true := by
  dsimp only [t26635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50945_ok,t50946_ok,t50947_ok,t50948_ok,t50949_ok,t50950_ok]
  decide +kernel
def t26634 : CertTree := (.advance 9 11 t50944)
theorem t26634_ok : checkTreeNode 12 85 9 [1,7,0,4,0,2,0,0,5,6,3] [] [] t26634 = true := by
  dsimp only [t26634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50944_ok]
  decide +kernel
def t26633 : CertTree := (.branch false t50939 [(2,t50940),(4,t50941),(6,t50942),(7,t50943)])
theorem t26633_ok : checkTreeNode 12 85 9 [1,6,0,4,0,2,0,0,5,8,3] [] [] t26633 = true := by
  dsimp only [t26633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50939_ok,t50940_ok,t50941_ok,t50942_ok,t50943_ok]
  decide +kernel
def t26632 : CertTree := (.branch false t50934 [(2,t50935),(4,t50936),(6,t50937),(9,t50938)])
theorem t26632_ok : checkTreeNode 12 85 9 [1,6,0,4,0,2,0,8,5,0,3] [] [] t26632 = true := by
  dsimp only [t26632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50934_ok,t50935_ok,t50936_ok,t50937_ok,t50938_ok]
  decide +kernel
def t26631 : CertTree := (.branch false t50929 [(2,t50930),(4,t50931),(7,t50932),(9,t50933)])
theorem t26631_ok : checkTreeNode 12 85 9 [1,6,0,4,0,2,8,0,5,0,3] [] [] t26631 = true := by
  dsimp only [t26631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50929_ok,t50930_ok,t50931_ok,t50932_ok,t50933_ok]
  decide +kernel
def t26630 : CertTree := (.dual 9998 [(769,p 0x172d492ea92730939439c834618830c2),(769,p 0xb96a4933c739818c6),(1539,p 0x5294)] [])
theorem t26630_ok : checkTreeNode 12 85 9 [1,6,0,4,8,2,0,0,5,0,3] [] [] t26630 = true := by
  decide +kernel
def t26629 : CertTree := (.dual 9 [(1,p 0x5cb524aa649cc3c62902946),(1,p 0x2e5a924cf1ce61a2948)] [])
theorem t26629_ok : checkTreeNode 12 85 9 [1,6,8,4,0,2,0,0,5,0,3] [] [] t26629 = true := by
  decide +kernel
def t26628 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t26628_ok : checkTreeNode 12 85 9 [1,6,0,4,0,2,0,0,5,0,3] [8] [] t26628 = true := by
  decide +kernel
def t13224 : CertTree := (.dual 4 [(1,p 0x2241cc34629048e1882)] [])
theorem t13224_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,0,7,6,5,3] [] [] t13224 = true := by
  decide +kernel
def t13223 : CertTree := (.advance 9 11 t26636)
theorem t13223_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,7,0,6,5,3] [] [] t13223 = true := by
  dsimp only [t13223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26636_ok]
  decide +kernel
def t13222 : CertTree := (.conflictDup 3 5 8 10)
theorem t13222_ok : checkTreeNode 12 85 8 [1,0,0,4,7,2,0,0,6,5,3] [] [] t13222 = true := by
  decide +kernel
def t13221 : CertTree := (.conflictDup 2 4 8 10)
theorem t13221_ok : checkTreeNode 12 85 8 [1,0,7,4,0,2,0,0,6,5,3] [] [] t13221 = true := by
  decide +kernel
def t13220 : CertTree := (.conflictDup 0 2 9 11)
theorem t13220_ok : checkTreeNode 12 85 8 [1,7,0,4,0,2,0,0,6,5,3] [] [] t13220 = true := by
  decide +kernel
def t13219 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t13219_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,0,0,6,5,3] [7] [] t13219 = true := by
  decide +kernel
def t13218 : CertTree := (.dual 4 [(1,p 0x2241cc34629048e1882)] [])
theorem t13218_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,0,6,7,5,3] [] [] t13218 = true := by
  decide +kernel
def t13217 : CertTree := (.dual 80 [(4,p 0xb96940b49c5a4c44829079a3082),(2,p 0xb96940b49c524c4472907922082),(5,p 0xa4a438a1082),(5,p 0x38a1082),(4,p 0xa1082)] [])
theorem t13217_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,7,6,0,5,3] [] [] t13217 = true := by
  decide +kernel
def t13216 : CertTree := (.dual 10001 [(211,p 0xb9694172ce612728939069a3082),(578,p 0xb96941524e610728839069a3082),(264,p 0xb92940739c48a1082),(789,p 0x25290a1082)] [])
theorem t13216_ok : checkTreeNode 12 85 8 [1,0,0,4,7,2,0,6,0,5,3] [] [] t13216 = true := by
  decide +kernel
def t13215 : CertTree := (.dual 10002 [(357,p 0xb9694172ce62241481ca31a3082),(119,p 0xb96941324e61e314818a3122082),(953,p 0x5ca4a0890730d18a4122082)] [])
theorem t13215_ok : checkTreeNode 12 85 8 [1,0,7,4,0,2,0,6,0,5,3] [] [] t13215 = true := by
  decide +kernel
def t13214 : CertTree := (.conflictDup 0 2 9 11)
theorem t13214_ok : checkTreeNode 12 85 8 [1,7,0,4,0,2,0,6,0,5,3] [] [] t13214 = true := by
  decide +kernel
def t13213 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t13213_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,0,6,0,5,3] [7] [] t13213 = true := by
  decide +kernel
def t13212 : CertTree := (.advance 9 11 t26635)
theorem t13212_ok : checkTreeNode 12 85 8 [1,6,0,4,0,2,0,0,0,5,3] [] [] t13212 = true := by
  dsimp only [t13212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26635_ok]
  decide +kernel
def t13211 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t13211_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,0,7,5,6,3] [] [] t13211 = true := by
  decide +kernel
def t13210 : CertTree := (.conflictDup 5 7 9 11)
theorem t13210_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,7,0,5,6,3] [] [] t13210 = true := by
  decide +kernel
def t13209 : CertTree := (.conflictDup 4 6 9 11)
theorem t13209_ok : checkTreeNode 12 85 8 [1,0,0,4,7,2,0,0,5,6,3] [] [] t13209 = true := by
  decide +kernel
def t13208 : CertTree := (.conflictDup 2 4 8 10)
theorem t13208_ok : checkTreeNode 12 85 8 [1,0,7,4,0,2,0,0,5,6,3] [] [] t13208 = true := by
  decide +kernel
def t13207 : CertTree := (.advance 0 2 t26634)
theorem t13207_ok : checkTreeNode 12 85 8 [1,7,0,4,0,2,0,0,5,6,3] [] [] t13207 = true := by
  dsimp only [t13207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26634_ok]
  decide +kernel
def t13206 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t13206_ok : checkTreeNode 12 85 8 [1,0,0,4,0,2,0,0,5,6,3] [7] [] t13206 = true := by
  decide +kernel
def t13205 : CertTree := (.branch false t26628 [(2,t26629),(4,t26630),(6,t26631),(7,t26632),(9,t26633)])
theorem t13205_ok : checkTreeNode 12 85 8 [1,6,0,4,0,2,0,0,5,0,3] [] [] t13205 = true := by
  dsimp only [t13205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26628_ok,t26629_ok,t26630_ok,t26631_ok,t26632_ok,t26633_ok]
  decide +kernel
def t5846 : CertTree := (.branch false t13219 [(1,t13220),(2,t13221),(4,t13222),(6,t13223),(7,t13224)])
theorem t5846_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,0,0,6,5,3] [] [] t5846 = true := by
  dsimp only [t5846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13219_ok,t13220_ok,t13221_ok,t13222_ok,t13223_ok,t13224_ok]
  decide +kernel
def t5845 : CertTree := (.branch false t13213 [(1,t13214),(2,t13215),(4,t13216),(6,t13217),(8,t13218)])
theorem t5845_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,0,6,0,5,3] [] [] t5845 = true := by
  dsimp only [t5845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13213_ok,t13214_ok,t13215_ok,t13216_ok,t13217_ok,t13218_ok]
  decide +kernel
def t5844 : CertTree := (.conflictDup 5 7 9 11)
theorem t5844_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,6,0,0,5,3] [] [] t5844 = true := by
  decide +kernel
def t5843 : CertTree := (.conflictDup 4 6 9 11)
theorem t5843_ok : checkTreeNode 12 85 7 [1,0,0,4,6,2,0,0,0,5,3] [] [] t5843 = true := by
  decide +kernel
def t5842 : CertTree := (.dual 10002 [(833,p 0x175d324e61e394818a3122082),(834,p 0xba6890730d18a4122082)] [])
theorem t5842_ok : checkTreeNode 12 85 7 [1,0,6,4,0,2,0,0,0,5,3] [] [] t5842 = true := by
  decide +kernel
def t5841 : CertTree := (.advance 0 2 t13212)
theorem t5841_ok : checkTreeNode 12 85 7 [1,6,0,4,0,2,0,0,0,5,3] [] [] t5841 = true := by
  dsimp only [t5841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13212_ok]
  decide +kernel
def t5840 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t5840_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,0,0,0,5,3] [6] [] t5840 = true := by
  decide +kernel
def t5839 : CertTree := (.branch false t13206 [(1,t13207),(2,t13208),(4,t13209),(6,t13210),(7,t13211)])
theorem t5839_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,0,0,5,6,3] [] [] t5839 = true := by
  dsimp only [t5839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13206_ok,t13207_ok,t13208_ok,t13209_ok,t13210_ok,t13211_ok]
  decide +kernel
def t5838 : CertTree := (.dual 9998 [(270,p 0x2e5a922d482e59cc4c929069a3082),(271,p 0x2e5a922d482641cc3c62905922082),(810,p 0x2e5a922d482641cc3462904922082),(203,p 0xb96a48d18a40a1082)] [])
theorem t5838_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,0,6,5,0,3] [] [] t5838 = true := by
  decide +kernel
def t5837 : CertTree := (.dual 8 [(1,p 0x2e5a925c941c4a0c3c72906922082),(1,p 0x2d4a0a1082)] [])
theorem t5837_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,6,0,5,0,3] [] [] t5837 = true := by
  decide +kernel
def t5836 : CertTree := (.dual 9998 [(294,p 0x2e5a925d728e614728839079a3082),(294,p 0x2e5a925d524e612728739069a3082),(294,p 0x172d492688e730739438e1882),(294,p 0x172d492678e730739438e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t5836_ok : checkTreeNode 12 85 7 [1,0,0,4,6,2,0,0,5,0,3] [] [] t5836 = true := by
  decide +kernel
def t5835 : CertTree := (.dual 16 [(1,p 0x2e5a925d324e61e394818a3122082),(1,p 0x2e5a925d320e61e314814a3122082),(1,p 0x5cb52489e39cc18a50e1882)] [])
theorem t5835_ok : checkTreeNode 12 85 7 [1,0,6,4,0,2,0,0,5,0,3] [] [] t5835 = true := by
  decide +kernel
def t5834 : CertTree := (.advance 0 2 t13205)
theorem t5834_ok : checkTreeNode 12 85 7 [1,6,0,4,0,2,0,0,5,0,3] [] [] t5834 = true := by
  dsimp only [t5834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13205_ok]
  decide +kernel
def t5833 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t5833_ok : checkTreeNode 12 85 7 [1,0,0,4,0,2,0,0,5,0,3] [6] [] t5833 = true := by
  decide +kernel
def t2161 : CertTree := (.dual 48 [(2,p 0xbae5a505c939889e6962882),(1,p 0xbae5a504c839879a5922082),(2,p 0xbae5a5044839879a4922082),(3,p 0x2e5a5244739869638e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t2161_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,4,0,0,3] [5] [] t2161 = true := by
  decide +kernel
def t2144 : CertTree := (.branch false t5840 [(1,t5841),(2,t5842),(4,t5843),(6,t5844),(7,t5845),(8,t5846)])
theorem t2144_ok : checkTreeNode 12 85 6 [1,0,0,4,0,2,0,0,0,5,3] [] [] t2144 = true := by
  dsimp only [t2144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5840_ok,t5841_ok,t5842_ok,t5843_ok,t5844_ok,t5845_ok,t5846_ok]
  decide +kernel
def t2143 : CertTree := (.branch false t5833 [(1,t5834),(2,t5835),(4,t5836),(6,t5837),(7,t5838),(9,t5839)])
theorem t2143_ok : checkTreeNode 12 85 6 [1,0,0,4,0,2,0,0,5,0,3] [] [] t2143 = true := by
  dsimp only [t2143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5833_ok,t5834_ok,t5835_ok,t5836_ok,t5837_ok,t5838_ok,t5839_ok]
  decide +kernel
end Pure12L85
