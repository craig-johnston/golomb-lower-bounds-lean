import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199444 : CertTree := (.conflictDup 3 6 7 10)
theorem t199444_ok : checkTreeNode 12 85 14 [3,1,0,5,7,13,9,6,11,8,2] [] [] t199444 = true := by
  decide +kernel
def t199443 : CertTree := (.conflictDup 1 4 8 10)
theorem t199443_ok : checkTreeNode 12 85 14 [3,1,13,5,7,0,9,6,11,8,2] [] [] t199443 = true := by
  decide +kernel
def t199442 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199442_ok : checkTreeNode 12 85 14 [3,1,0,5,7,0,9,6,11,8,2] [13] [] t199442 = true := by
  decide +kernel
def t199441 : CertTree := (.conflictDup 3 6 8 11)
theorem t199441_ok : checkTreeNode 12 85 14 [3,1,0,5,7,11,9,6,13,8,2] [] [] t199441 = true := by
  decide +kernel
def t199440 : CertTree := (.conflictDup 1 5 5 8)
theorem t199440_ok : checkTreeNode 12 85 14 [3,1,13,5,7,11,9,6,0,8,2] [] [] t199440 = true := by
  decide +kernel
def t199439 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199439_ok : checkTreeNode 12 85 14 [3,1,0,5,7,11,9,6,0,8,2] [13] [] t199439 = true := by
  decide +kernel
def t199438 : CertTree := (.conflictDup 3 6 8 10)
theorem t199438_ok : checkTreeNode 12 85 14 [3,1,0,5,7,9,11,6,13,8,2] [] [] t199438 = true := by
  decide +kernel
def t199437 : CertTree := (.conflictDup 0 3 6 8)
theorem t199437_ok : checkTreeNode 12 85 14 [3,1,13,5,7,9,11,6,0,8,2] [] [] t199437 = true := by
  decide +kernel
def t199436 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199436_ok : checkTreeNode 12 85 14 [3,1,0,5,7,9,11,6,0,8,2] [13] [] t199436 = true := by
  decide +kernel
def t199435 : CertTree := (.conflictDup 5 7 8 11)
theorem t199435_ok : checkTreeNode 12 85 14 [3,1,0,5,7,8,13,6,10,9,2] [] [] t199435 = true := by
  decide +kernel
def t199434 : CertTree := (.conflictDup 1 4 8 10)
theorem t199434_ok : checkTreeNode 12 85 14 [3,1,13,5,7,8,0,6,10,9,2] [] [] t199434 = true := by
  decide +kernel
def t199433 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199433_ok : checkTreeNode 12 85 14 [3,1,0,5,7,8,0,6,10,9,2] [13] [] t199433 = true := by
  decide +kernel
def t182007 : CertTree := (.conflictDup 4 6 8 11)
theorem t182007_ok : checkTreeNode 12 85 13 [3,1,0,5,11,10,8,6,12,7,2] [] [] t182007 = true := by
  decide +kernel
def t182006 : CertTree := (.conflictDup 1 4 5 7)
theorem t182006_ok : checkTreeNode 12 85 13 [3,1,12,5,11,10,8,6,0,7,2] [] [] t182006 = true := by
  decide +kernel
def t182005 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182005_ok : checkTreeNode 12 85 13 [3,1,0,5,11,10,8,6,0,7,2] [12] [] t182005 = true := by
  decide +kernel
def t182004 : CertTree := (.conflictDup 5 7 8 11)
theorem t182004_ok : checkTreeNode 12 85 13 [3,1,0,5,10,12,8,6,11,7,2] [] [] t182004 = true := by
  decide +kernel
def t182003 : CertTree := (.conflictDup 1 4 8 10)
theorem t182003_ok : checkTreeNode 12 85 13 [3,1,12,5,10,0,8,6,11,7,2] [] [] t182003 = true := by
  decide +kernel
def t182002 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182002_ok : checkTreeNode 12 85 13 [3,1,0,5,10,0,8,6,11,7,2] [12] [] t182002 = true := by
  decide +kernel
def t182001 : CertTree := (.conflictDup 4 6 8 11)
theorem t182001_ok : checkTreeNode 12 85 13 [3,1,0,5,10,11,8,6,12,7,2] [] [] t182001 = true := by
  decide +kernel
def t182000 : CertTree := (.conflictDup 0 4 4 6)
theorem t182000_ok : checkTreeNode 12 85 13 [3,1,12,5,10,11,8,6,0,7,2] [] [] t182000 = true := by
  decide +kernel
def t181999 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181999_ok : checkTreeNode 12 85 13 [3,1,0,5,10,11,8,6,0,7,2] [12] [] t181999 = true := by
  decide +kernel
def t181998 : CertTree := (.conflictDup 5 7 8 10)
theorem t181998_ok : checkTreeNode 12 85 13 [3,1,0,5,10,8,11,6,12,7,2] [] [] t181998 = true := by
  decide +kernel
def t181997 : CertTree := (.conflictDup 2 4 6 8)
theorem t181997_ok : checkTreeNode 12 85 13 [3,1,12,5,10,8,11,6,0,7,2] [] [] t181997 = true := by
  decide +kernel
def t181996 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181996_ok : checkTreeNode 12 85 13 [3,1,0,5,10,8,11,6,0,7,2] [12] [] t181996 = true := by
  decide +kernel
def t181995 : CertTree := (.conflictDup 4 6 8 11)
theorem t181995_ok : checkTreeNode 12 85 13 [3,1,0,5,8,12,10,6,11,7,2] [] [] t181995 = true := by
  decide +kernel
def t181994 : CertTree := (.conflictDup 1 4 8 10)
theorem t181994_ok : checkTreeNode 12 85 13 [3,1,12,5,8,0,10,6,11,7,2] [] [] t181994 = true := by
  decide +kernel
def t181993 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t181993_ok : checkTreeNode 12 85 13 [3,1,0,5,8,0,10,6,11,7,2] [12] [] t181993 = true := by
  decide +kernel
def t181992 : CertTree := (.conflictDup 5 7 8 11)
theorem t181992_ok : checkTreeNode 12 85 13 [3,1,0,5,8,11,10,6,12,7,2] [] [] t181992 = true := by
  decide +kernel
def t181991 : CertTree := (.conflictDup 0 3 6 8)
theorem t181991_ok : checkTreeNode 12 85 13 [3,1,12,5,8,11,10,6,0,7,2] [] [] t181991 = true := by
  decide +kernel
def t181990 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181990_ok : checkTreeNode 12 85 13 [3,1,0,5,8,11,10,6,0,7,2] [12] [] t181990 = true := by
  decide +kernel
def t181989 : CertTree := (.conflictDup 5 7 8 11)
theorem t181989_ok : checkTreeNode 12 85 13 [3,1,0,5,8,10,11,6,12,7,2] [] [] t181989 = true := by
  decide +kernel
def t181988 : CertTree := (.conflictDup 2 4 6 8)
theorem t181988_ok : checkTreeNode 12 85 13 [3,1,12,5,8,10,11,6,0,7,2] [] [] t181988 = true := by
  decide +kernel
def t181987 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181987_ok : checkTreeNode 12 85 13 [3,1,0,5,8,10,11,6,0,7,2] [12] [] t181987 = true := by
  decide +kernel
def t181986 : CertTree := (.conflictDup 5 7 7 11)
theorem t181986_ok : checkTreeNode 12 85 13 [3,1,0,5,9,11,12,6,7,8,2] [] [] t181986 = true := by
  decide +kernel
def t181985 : CertTree := (.conflictDup 2 4 8 11)
theorem t181985_ok : checkTreeNode 12 85 13 [3,1,12,5,9,11,0,6,7,8,2] [] [] t181985 = true := by
  decide +kernel
def t181984 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181984_ok : checkTreeNode 12 85 13 [3,1,0,5,9,11,0,6,7,8,2] [12] [] t181984 = true := by
  decide +kernel
def t181983 : CertTree := (.conflictDup 4 6 8 11)
theorem t181983_ok : checkTreeNode 12 85 13 [3,1,0,5,12,9,7,6,11,8,2] [] [] t181983 = true := by
  decide +kernel
def t181982 : CertTree := (.conflictDup 0 4 8 11)
theorem t181982_ok : checkTreeNode 12 85 13 [3,1,12,5,0,9,7,6,11,8,2] [] [] t181982 = true := by
  decide +kernel
def t181981 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181981_ok : checkTreeNode 12 85 13 [3,1,0,5,0,9,7,6,11,8,2] [12] [] t181981 = true := by
  decide +kernel
def t181980 : CertTree := (.conflictDup 4 6 8 10)
theorem t181980_ok : checkTreeNode 12 85 13 [3,1,0,5,9,11,7,6,12,8,2] [] [] t181980 = true := by
  decide +kernel
def t181979 : CertTree := (.conflictDup 1 3 6 8)
theorem t181979_ok : checkTreeNode 12 85 13 [3,1,12,5,9,11,7,6,0,8,2] [] [] t181979 = true := by
  decide +kernel
def t181978 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181978_ok : checkTreeNode 12 85 13 [3,1,0,5,9,11,7,6,0,8,2] [12] [] t181978 = true := by
  decide +kernel
def t181977 : CertTree := (.conflictDup 4 6 8 10)
theorem t181977_ok : checkTreeNode 12 85 13 [3,1,0,5,12,7,9,6,11,8,2] [] [] t181977 = true := by
  decide +kernel
def t181976 : CertTree := (.conflictDup 0 4 8 11)
theorem t181976_ok : checkTreeNode 12 85 13 [3,1,12,5,0,7,9,6,11,8,2] [] [] t181976 = true := by
  decide +kernel
def t181975 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181975_ok : checkTreeNode 12 85 13 [3,1,0,5,0,7,9,6,11,8,2] [12] [] t181975 = true := by
  decide +kernel
def t181974 : CertTree := (.conflictDup 5 7 7 9)
theorem t181974_ok : checkTreeNode 12 85 13 [3,1,0,5,9,7,11,6,12,8,2] [] [] t181974 = true := by
  decide +kernel
def t181973 : CertTree := (.conflictDup 2 4 6 8)
theorem t181973_ok : checkTreeNode 12 85 13 [3,1,12,5,9,7,11,6,0,8,2] [] [] t181973 = true := by
  decide +kernel
def t181972 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181972_ok : checkTreeNode 12 85 13 [3,1,0,5,9,7,11,6,0,8,2] [12] [] t181972 = true := by
  decide +kernel
def t181971 : CertTree := (.conflictDup 5 7 8 10)
theorem t181971_ok : checkTreeNode 12 85 13 [3,1,0,5,8,7,12,6,10,9,2] [] [] t181971 = true := by
  decide +kernel
def t181970 : CertTree := (.conflictDup 0 4 8 11)
theorem t181970_ok : checkTreeNode 12 85 13 [3,1,12,5,8,7,0,6,10,9,2] [] [] t181970 = true := by
  decide +kernel
def t181969 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181969_ok : checkTreeNode 12 85 13 [3,1,0,5,8,7,0,6,10,9,2] [12] [] t181969 = true := by
  decide +kernel
def t181968 : CertTree := (.branch false t199442 [(2,t199443),(5,t199444)])
theorem t181968_ok : checkTreeNode 12 85 13 [3,1,0,5,7,0,9,6,11,8,2] [] [] t181968 = true := by
  dsimp only [t181968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199442_ok,t199443_ok,t199444_ok]
  decide +kernel
def t181967 : CertTree := (.branch false t199439 [(2,t199440),(8,t199441)])
theorem t181967_ok : checkTreeNode 12 85 13 [3,1,0,5,7,11,9,6,0,8,2] [] [] t181967 = true := by
  dsimp only [t181967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199439_ok,t199440_ok,t199441_ok]
  decide +kernel
def t181966 : CertTree := (.branch false t199436 [(2,t199437),(8,t199438)])
theorem t181966_ok : checkTreeNode 12 85 13 [3,1,0,5,7,9,11,6,0,8,2] [] [] t181966 = true := by
  dsimp only [t181966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199436_ok,t199437_ok,t199438_ok]
  decide +kernel
def t181965 : CertTree := (.branch false t199433 [(2,t199434),(6,t199435)])
theorem t181965_ok : checkTreeNode 12 85 13 [3,1,0,5,7,8,0,6,10,9,2] [] [] t181965 = true := by
  dsimp only [t181965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199433_ok,t199434_ok,t199435_ok]
  decide +kernel
def t151567 : CertTree := (.conflictDup 5 7 8 11)
theorem t151567_ok : checkTreeNode 12 85 12 [3,1,0,5,0,11,8,6,10,7,2] [] [] t151567 = true := by
  decide +kernel
def t151566 : CertTree := (.conflictDup 3 5 7 9)
theorem t151566_ok : checkTreeNode 12 85 12 [3,1,0,5,11,0,8,6,10,7,2] [] [] t151566 = true := by
  decide +kernel
def t151565 : CertTree := (.conflictDup 1 4 8 10)
theorem t151565_ok : checkTreeNode 12 85 12 [3,1,11,5,0,0,8,6,10,7,2] [] [] t151565 = true := by
  decide +kernel
def t151564 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t151564_ok : checkTreeNode 12 85 12 [3,1,0,5,0,0,8,6,10,7,2] [11] [] t151564 = true := by
  decide +kernel
def t151563 : CertTree := (.conflictDup 5 7 8 10)
theorem t151563_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,8,6,11,7,2] [] [] t151563 = true := by
  decide +kernel
def t151562 : CertTree := (.branch false t182005 [(2,t182006),(8,t182007)])
theorem t151562_ok : checkTreeNode 12 85 12 [3,1,0,5,11,10,8,6,0,7,2] [] [] t151562 = true := by
  dsimp only [t151562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182005_ok,t182006_ok,t182007_ok]
  decide +kernel
def t151561 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t151561_ok : checkTreeNode 12 85 12 [3,1,11,5,0,10,8,6,0,7,2] [] [] t151561 = true := by
  decide +kernel
def t151560 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151560_ok : checkTreeNode 12 85 12 [3,1,0,5,0,10,8,6,0,7,2] [11] [] t151560 = true := by
  decide +kernel
def t151559 : CertTree := (.branch false t182002 [(2,t182003),(5,t182004)])
theorem t151559_ok : checkTreeNode 12 85 12 [3,1,0,5,10,0,8,6,11,7,2] [] [] t151559 = true := by
  dsimp only [t151559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182002_ok,t182003_ok,t182004_ok]
  decide +kernel
def t151558 : CertTree := (.branch false t181999 [(2,t182000),(8,t182001)])
theorem t151558_ok : checkTreeNode 12 85 12 [3,1,0,5,10,11,8,6,0,7,2] [] [] t151558 = true := by
  dsimp only [t151558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181999_ok,t182000_ok,t182001_ok]
  decide +kernel
def t151557 : CertTree := (.conflictDup 0 3 3 5)
theorem t151557_ok : checkTreeNode 12 85 12 [3,1,11,5,10,0,8,6,0,7,2] [] [] t151557 = true := by
  decide +kernel
def t151556 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151556_ok : checkTreeNode 12 85 12 [3,1,0,5,10,0,8,6,0,7,2] [11] [] t151556 = true := by
  decide +kernel
def t151555 : CertTree := (.conflictDup 5 7 8 11)
theorem t151555_ok : checkTreeNode 12 85 12 [3,1,0,5,0,8,11,6,10,7,2] [] [] t151555 = true := by
  decide +kernel
def t151554 : CertTree := (.conflictDup 4 6 8 11)
theorem t151554_ok : checkTreeNode 12 85 12 [3,1,0,5,11,8,0,6,10,7,2] [] [] t151554 = true := by
  decide +kernel
def t151553 : CertTree := (.conflictDup 1 4 8 10)
theorem t151553_ok : checkTreeNode 12 85 12 [3,1,11,5,0,8,0,6,10,7,2] [] [] t151553 = true := by
  decide +kernel
def t151552 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t151552_ok : checkTreeNode 12 85 12 [3,1,0,5,0,8,0,6,10,7,2] [11] [] t151552 = true := by
  decide +kernel
def t151551 : CertTree := (.conflictDup 5 7 8 10)
theorem t151551_ok : checkTreeNode 12 85 12 [3,1,0,5,0,8,10,6,11,7,2] [] [] t151551 = true := by
  decide +kernel
def t151550 : CertTree := (.conflictDup 3 5 6 8)
theorem t151550_ok : checkTreeNode 12 85 12 [3,1,0,5,11,8,10,6,0,7,2] [] [] t151550 = true := by
  decide +kernel
def t151549 : CertTree := (.conflictDup 2 4 6 8)
theorem t151549_ok : checkTreeNode 12 85 12 [3,1,11,5,0,8,10,6,0,7,2] [] [] t151549 = true := by
  decide +kernel
def t151548 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151548_ok : checkTreeNode 12 85 12 [3,1,0,5,0,8,10,6,0,7,2] [11] [] t151548 = true := by
  decide +kernel
def t151547 : CertTree := (.conflictDup 4 6 8 10)
theorem t151547_ok : checkTreeNode 12 85 12 [3,1,0,5,10,8,0,6,11,7,2] [] [] t151547 = true := by
  decide +kernel
def t151546 : CertTree := (.branch false t181996 [(2,t181997),(8,t181998)])
theorem t151546_ok : checkTreeNode 12 85 12 [3,1,0,5,10,8,11,6,0,7,2] [] [] t151546 = true := by
  dsimp only [t151546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181996_ok,t181997_ok,t181998_ok]
  decide +kernel
def t151545 : CertTree := (.conflictDup 0 3 3 5)
theorem t151545_ok : checkTreeNode 12 85 12 [3,1,11,5,10,8,0,6,0,7,2] [] [] t151545 = true := by
  decide +kernel
def t151544 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151544_ok : checkTreeNode 12 85 12 [3,1,0,5,10,8,0,6,0,7,2] [11] [] t151544 = true := by
  decide +kernel
def t151543 : CertTree := (.conflictDup 6 8 8 10)
theorem t151543_ok : checkTreeNode 12 85 12 [3,1,0,5,8,0,11,6,10,7,2] [] [] t151543 = true := by
  decide +kernel
def t151542 : CertTree := (.conflictDup 4 6 8 11)
theorem t151542_ok : checkTreeNode 12 85 12 [3,1,0,5,8,11,0,6,10,7,2] [] [] t151542 = true := by
  decide +kernel
def t151541 : CertTree := (.conflictDup 1 4 8 10)
theorem t151541_ok : checkTreeNode 12 85 12 [3,1,11,5,8,0,0,6,10,7,2] [] [] t151541 = true := by
  decide +kernel
def t151540 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t151540_ok : checkTreeNode 12 85 12 [3,1,0,5,8,0,0,6,10,7,2] [11] [] t151540 = true := by
  decide +kernel
def t151539 : CertTree := (.branch false t181993 [(2,t181994),(5,t181995)])
theorem t151539_ok : checkTreeNode 12 85 12 [3,1,0,5,8,0,10,6,11,7,2] [] [] t151539 = true := by
  dsimp only [t151539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181993_ok,t181994_ok,t181995_ok]
  decide +kernel
def t151538 : CertTree := (.branch false t181990 [(2,t181991),(8,t181992)])
theorem t151538_ok : checkTreeNode 12 85 12 [3,1,0,5,8,11,10,6,0,7,2] [] [] t151538 = true := by
  dsimp only [t151538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181990_ok,t181991_ok,t181992_ok]
  decide +kernel
def t151537 : CertTree := (.conflictDup 2 4 6 8)
theorem t151537_ok : checkTreeNode 12 85 12 [3,1,11,5,8,0,10,6,0,7,2] [] [] t151537 = true := by
  decide +kernel
def t151536 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151536_ok : checkTreeNode 12 85 12 [3,1,0,5,8,0,10,6,0,7,2] [11] [] t151536 = true := by
  decide +kernel
def t151535 : CertTree := (.conflictDup 4 6 8 10)
theorem t151535_ok : checkTreeNode 12 85 12 [3,1,0,5,8,10,0,6,11,7,2] [] [] t151535 = true := by
  decide +kernel
def t151534 : CertTree := (.branch false t181987 [(2,t181988),(8,t181989)])
theorem t151534_ok : checkTreeNode 12 85 12 [3,1,0,5,8,10,11,6,0,7,2] [] [] t151534 = true := by
  dsimp only [t151534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181987_ok,t181988_ok,t181989_ok]
  decide +kernel
def t151533 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t151533_ok : checkTreeNode 12 85 12 [3,1,11,5,8,10,0,6,0,7,2] [] [] t151533 = true := by
  decide +kernel
def t151532 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151532_ok : checkTreeNode 12 85 12 [3,1,0,5,8,10,0,6,0,7,2] [11] [] t151532 = true := by
  decide +kernel
def t151531 : CertTree := (.conflictDup 6 8 8 11)
theorem t151531_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,11,6,7,8,2] [] [] t151531 = true := by
  decide +kernel
def t151530 : CertTree := (.branch false t181984 [(2,t181985),(6,t181986)])
theorem t151530_ok : checkTreeNode 12 85 12 [3,1,0,5,9,11,0,6,7,8,2] [] [] t151530 = true := by
  dsimp only [t151530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181984_ok,t181985_ok,t181986_ok]
  decide +kernel
def t151529 : CertTree := (.conflictDup 1 4 8 11)
theorem t151529_ok : checkTreeNode 12 85 12 [3,1,11,5,9,0,0,6,7,8,2] [] [] t151529 = true := by
  decide +kernel
def t151528 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t151528_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,0,6,7,8,2] [11] [] t151528 = true := by
  decide +kernel
def t151527 : CertTree := (.branch false t181981 [(2,t181982),(4,t181983)])
theorem t151527_ok : checkTreeNode 12 85 12 [3,1,0,5,0,9,7,6,11,8,2] [] [] t151527 = true := by
  dsimp only [t151527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181981_ok,t181982_ok,t181983_ok]
  decide +kernel
def t151526 : CertTree := (.conflictDup 3 5 5 7)
theorem t151526_ok : checkTreeNode 12 85 12 [3,1,0,5,11,9,7,6,0,8,2] [] [] t151526 = true := by
  decide +kernel
def t151525 : CertTree := (.conflictDup 2 4 5 7)
theorem t151525_ok : checkTreeNode 12 85 12 [3,1,11,5,0,9,7,6,0,8,2] [] [] t151525 = true := by
  decide +kernel
def t151524 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151524_ok : checkTreeNode 12 85 12 [3,1,0,5,0,9,7,6,0,8,2] [11] [] t151524 = true := by
  decide +kernel
def t151523 : CertTree := (.dual 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t151523_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,7,6,11,8,2] [] [] t151523 = true := by
  decide +kernel
def t151522 : CertTree := (.branch false t181978 [(2,t181979),(8,t181980)])
theorem t151522_ok : checkTreeNode 12 85 12 [3,1,0,5,9,11,7,6,0,8,2] [] [] t151522 = true := by
  dsimp only [t151522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181978_ok,t181979_ok,t181980_ok]
  decide +kernel
def t151521 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t151521_ok : checkTreeNode 12 85 12 [3,1,11,5,9,0,7,6,0,8,2] [] [] t151521 = true := by
  decide +kernel
def t151520 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151520_ok : checkTreeNode 12 85 12 [3,1,0,5,9,0,7,6,0,8,2] [11] [] t151520 = true := by
  decide +kernel
def t151519 : CertTree := (.conflictDup 6 8 8 10)
theorem t151519_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,11,6,9,8,2] [] [] t151519 = true := by
  decide +kernel
def t151518 : CertTree := (.conflictDup 3 6 7 10)
theorem t151518_ok : checkTreeNode 12 85 12 [3,1,0,5,11,7,0,6,9,8,2] [] [] t151518 = true := by
  decide +kernel
def t151517 : CertTree := (.conflictDup 1 4 8 10)
theorem t151517_ok : checkTreeNode 12 85 12 [3,1,11,5,0,7,0,6,9,8,2] [] [] t151517 = true := by
  decide +kernel
def t151516 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t151516_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,0,6,9,8,2] [11] [] t151516 = true := by
  decide +kernel
def t151515 : CertTree := (.branch false t181975 [(2,t181976),(4,t181977)])
theorem t151515_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,9,6,11,8,2] [] [] t151515 = true := by
  dsimp only [t151515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181975_ok,t181976_ok,t181977_ok]
  decide +kernel
def t151514 : CertTree := (.conflictDup 3 5 5 7)
theorem t151514_ok : checkTreeNode 12 85 12 [3,1,0,5,11,7,9,6,0,8,2] [] [] t151514 = true := by
  decide +kernel
def t151513 : CertTree := (.conflictDup 0 3 6 8)
theorem t151513_ok : checkTreeNode 12 85 12 [3,1,11,5,0,7,9,6,0,8,2] [] [] t151513 = true := by
  decide +kernel
def t151512 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t151512_ok : checkTreeNode 12 85 12 [3,1,0,5,0,7,9,6,0,8,2] [11] [] t151512 = true := by
  decide +kernel
def t151511 : CertTree := (.conflictDup 3 6 8 11)
theorem t151511_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,0,6,11,8,2] [] [] t151511 = true := by
  decide +kernel
def t151510 : CertTree := (.branch false t181972 [(2,t181973),(8,t181974)])
theorem t151510_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,11,6,0,8,2] [] [] t151510 = true := by
  dsimp only [t151510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181972_ok,t181973_ok,t181974_ok]
  decide +kernel
def t151509 : CertTree := (.conflictDup 2 4 4 6)
theorem t151509_ok : checkTreeNode 12 85 12 [3,1,11,5,9,7,0,6,0,8,2] [] [] t151509 = true := by
  decide +kernel
def t151508 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151508_ok : checkTreeNode 12 85 12 [3,1,0,5,9,7,0,6,0,8,2] [11] [] t151508 = true := by
  decide +kernel
def t151507 : CertTree := (.branch false t181969 [(2,t181970),(6,t181971)])
theorem t151507_ok : checkTreeNode 12 85 12 [3,1,0,5,8,7,0,6,10,9,2] [] [] t151507 = true := by
  dsimp only [t151507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181969_ok,t181970_ok,t181971_ok]
  decide +kernel
def t151506 : CertTree := (.conflictDup 6 8 8 10)
theorem t151506_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,11,6,9,8,2] [] [] t151506 = true := by
  decide +kernel
def t151505 : CertTree := (.conflictDup 3 6 7 10)
theorem t151505_ok : checkTreeNode 12 85 12 [3,1,0,5,7,11,0,6,9,8,2] [] [] t151505 = true := by
  decide +kernel
def t151504 : CertTree := (.conflictDup 1 4 8 10)
theorem t151504_ok : checkTreeNode 12 85 12 [3,1,11,5,7,0,0,6,9,8,2] [] [] t151504 = true := by
  decide +kernel
def t151503 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t151503_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,0,6,9,8,2] [11] [] t151503 = true := by
  decide +kernel
def t151502 : CertTree := (.advance 3 5 t181968)
theorem t151502_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,9,6,11,8,2] [] [] t151502 = true := by
  dsimp only [t151502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181968_ok]
  decide +kernel
def t151501 : CertTree := (.advance 3 5 t181967)
theorem t151501_ok : checkTreeNode 12 85 12 [3,1,0,5,7,11,9,6,0,8,2] [] [] t151501 = true := by
  dsimp only [t151501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181967_ok]
  decide +kernel
def t151500 : CertTree := (.conflictDup 0 3 6 8)
theorem t151500_ok : checkTreeNode 12 85 12 [3,1,11,5,7,0,9,6,0,8,2] [] [] t151500 = true := by
  decide +kernel
def t151499 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t151499_ok : checkTreeNode 12 85 12 [3,1,0,5,7,0,9,6,0,8,2] [11] [] t151499 = true := by
  decide +kernel
def t151498 : CertTree := (.conflictDup 3 6 8 11)
theorem t151498_ok : checkTreeNode 12 85 12 [3,1,0,5,7,9,0,6,11,8,2] [] [] t151498 = true := by
  decide +kernel
def t151497 : CertTree := (.advance 3 5 t181966)
theorem t151497_ok : checkTreeNode 12 85 12 [3,1,0,5,7,9,11,6,0,8,2] [] [] t151497 = true := by
  dsimp only [t151497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181966_ok]
  decide +kernel
def t151496 : CertTree := (.conflictDup 2 4 4 6)
theorem t151496_ok : checkTreeNode 12 85 12 [3,1,11,5,7,9,0,6,0,8,2] [] [] t151496 = true := by
  decide +kernel
def t151495 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t151495_ok : checkTreeNode 12 85 12 [3,1,0,5,7,9,0,6,0,8,2] [11] [] t151495 = true := by
  decide +kernel
def t151494 : CertTree := (.advance 3 5 t181965)
theorem t151494_ok : checkTreeNode 12 85 12 [3,1,0,5,7,8,0,6,10,9,2] [] [] t151494 = true := by
  dsimp only [t151494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181965_ok]
  decide +kernel
def t111862 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t111862_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,10,6,8,7,2] [] [] t111862 = true := by
  decide +kernel
def t111861 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t111861_ok : checkTreeNode 12 85 11 [3,1,0,5,0,10,0,6,8,7,2] [] [] t111861 = true := by
  decide +kernel
def t111860 : CertTree := (.conflictDup 3 5 8 10)
theorem t111860_ok : checkTreeNode 12 85 11 [3,1,0,5,10,0,0,6,8,7,2] [] [] t111860 = true := by
  decide +kernel
def t111859 : CertTree := (.conflictDup 2 4 8 10)
theorem t111859_ok : checkTreeNode 12 85 11 [3,1,10,5,0,0,0,6,8,7,2] [] [] t111859 = true := by
  decide +kernel
def t111858 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t111858_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,0,6,8,7,2] [10] [] t111858 = true := by
  decide +kernel
def t111857 : CertTree := (.branch false t151564 [(2,t151565),(4,t151566),(5,t151567)])
theorem t111857_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,8,6,10,7,2] [] [] t111857 = true := by
  dsimp only [t111857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151564_ok,t151565_ok,t151566_ok,t151567_ok]
  decide +kernel
def t111856 : CertTree := (.branch false t151560 [(2,t151561),(4,t151562),(8,t151563)])
theorem t111856_ok : checkTreeNode 12 85 11 [3,1,0,5,0,10,8,6,0,7,2] [] [] t111856 = true := by
  dsimp only [t111856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151560_ok,t151561_ok,t151562_ok,t151563_ok]
  decide +kernel
def t111855 : CertTree := (.branch false t151556 [(2,t151557),(5,t151558),(8,t151559)])
theorem t111855_ok : checkTreeNode 12 85 11 [3,1,0,5,10,0,8,6,0,7,2] [] [] t111855 = true := by
  dsimp only [t111855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151556_ok,t151557_ok,t151558_ok,t151559_ok]
  decide +kernel
def t111854 : CertTree := (.conflictDup 0 3 6 8)
theorem t111854_ok : checkTreeNode 12 85 11 [3,1,10,5,0,0,8,6,0,7,2] [] [] t111854 = true := by
  decide +kernel
def t111853 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111853_ok : checkTreeNode 12 85 11 [3,1,0,5,0,0,8,6,0,7,2] [10] [] t111853 = true := by
  decide +kernel
def t111852 : CertTree := (.branch false t151552 [(2,t151553),(4,t151554),(6,t151555)])
theorem t111852_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,0,6,10,7,2] [] [] t111852 = true := by
  dsimp only [t111852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151552_ok,t151553_ok,t151554_ok,t151555_ok]
  decide +kernel
def t111851 : CertTree := (.branch false t151548 [(2,t151549),(4,t151550),(8,t151551)])
theorem t111851_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,10,6,0,7,2] [] [] t111851 = true := by
  dsimp only [t111851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151548_ok,t151549_ok,t151550_ok,t151551_ok]
  decide +kernel
def t111850 : CertTree := (.branch false t151544 [(2,t151545),(6,t151546),(8,t151547)])
theorem t111850_ok : checkTreeNode 12 85 11 [3,1,0,5,10,8,0,6,0,7,2] [] [] t111850 = true := by
  dsimp only [t111850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151544_ok,t151545_ok,t151546_ok,t151547_ok]
  decide +kernel
def t111849 : CertTree := (.dual 3 [(1,p 0x1694911ce61a2948)] [])
theorem t111849_ok : checkTreeNode 12 85 11 [3,1,10,5,0,8,0,6,0,7,2] [] [] t111849 = true := by
  decide +kernel
def t111848 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111848_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,0,6,0,7,2] [10] [] t111848 = true := by
  decide +kernel
def t111847 : CertTree := (.branch false t151540 [(2,t151541),(5,t151542),(6,t151543)])
theorem t111847_ok : checkTreeNode 12 85 11 [3,1,0,5,8,0,0,6,10,7,2] [] [] t111847 = true := by
  dsimp only [t111847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151540_ok,t151541_ok,t151542_ok,t151543_ok]
  decide +kernel
def t111846 : CertTree := (.branch false t151536 [(2,t151537),(5,t151538),(8,t151539)])
theorem t111846_ok : checkTreeNode 12 85 11 [3,1,0,5,8,0,10,6,0,7,2] [] [] t111846 = true := by
  dsimp only [t111846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151536_ok,t151537_ok,t151538_ok,t151539_ok]
  decide +kernel
def t111845 : CertTree := (.branch false t151532 [(2,t151533),(6,t151534),(8,t151535)])
theorem t111845_ok : checkTreeNode 12 85 11 [3,1,0,5,8,10,0,6,0,7,2] [] [] t111845 = true := by
  dsimp only [t111845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151532_ok,t151533_ok,t151534_ok,t151535_ok]
  decide +kernel
def t111844 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t111844_ok : checkTreeNode 12 85 11 [3,1,10,5,8,0,0,6,0,7,2] [] [] t111844 = true := by
  decide +kernel
def t111843 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111843_ok : checkTreeNode 12 85 11 [3,1,0,5,8,0,0,6,0,7,2] [10] [] t111843 = true := by
  decide +kernel
def t111842 : CertTree := (.branch false t151528 [(2,t151529),(5,t151530),(6,t151531)])
theorem t111842_ok : checkTreeNode 12 85 11 [3,1,0,5,9,0,0,6,7,8,2] [] [] t111842 = true := by
  dsimp only [t111842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151528_ok,t151529_ok,t151530_ok,t151531_ok]
  decide +kernel
def t111841 : CertTree := (.conflictDup 5 7 8 11)
theorem t111841_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,10,6,7,9,2] [] [] t111841 = true := by
  decide +kernel
def t111840 : CertTree := (.conflictDup 4 6 8 11)
theorem t111840_ok : checkTreeNode 12 85 11 [3,1,0,5,10,8,0,6,7,9,2] [] [] t111840 = true := by
  decide +kernel
def t111839 : CertTree := (.conflictDup 1 3 9 11)
theorem t111839_ok : checkTreeNode 12 85 11 [3,1,10,5,0,8,0,6,7,9,2] [] [] t111839 = true := by
  decide +kernel
def t111838 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111838_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,0,6,7,9,2] [10] [] t111838 = true := by
  decide +kernel
def t111837 : CertTree := (.conflictDup 4 6 8 10)
theorem t111837_ok : checkTreeNode 12 85 11 [3,1,0,5,9,8,0,6,7,10,2] [] [] t111837 = true := by
  decide +kernel
def t111836 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t111836_ok : checkTreeNode 12 85 11 [3,1,0,5,9,8,10,6,7,0,2] [] [] t111836 = true := by
  decide +kernel
def t111835 : CertTree := (.conflictDup 0 3 3 5)
theorem t111835_ok : checkTreeNode 12 85 11 [3,1,10,5,9,8,0,6,7,0,2] [] [] t111835 = true := by
  decide +kernel
def t111834 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t111834_ok : checkTreeNode 12 85 11 [3,1,0,5,9,8,0,6,7,0,2] [10] [] t111834 = true := by
  decide +kernel
def t111833 : CertTree := (.branch false t151524 [(2,t151525),(4,t151526),(8,t151527)])
theorem t111833_ok : checkTreeNode 12 85 11 [3,1,0,5,0,9,7,6,0,8,2] [] [] t111833 = true := by
  dsimp only [t111833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151524_ok,t151525_ok,t151526_ok,t151527_ok]
  decide +kernel
def t111832 : CertTree := (.branch false t151520 [(2,t151521),(5,t151522),(8,t151523)])
theorem t111832_ok : checkTreeNode 12 85 11 [3,1,0,5,9,0,7,6,0,8,2] [] [] t111832 = true := by
  dsimp only [t111832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151520_ok,t151521_ok,t151522_ok,t151523_ok]
  decide +kernel
def t111831 : CertTree := (.conflictDup 5 8 8 11)
theorem t111831_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,7,6,10,9,2] [] [] t111831 = true := by
  decide +kernel
def t111830 : CertTree := (.conflictDup 3 5 5 7)
theorem t111830_ok : checkTreeNode 12 85 11 [3,1,0,5,10,8,7,6,0,9,2] [] [] t111830 = true := by
  decide +kernel
def t111829 : CertTree := (.conflictDup 1 3 9 11)
theorem t111829_ok : checkTreeNode 12 85 11 [3,1,10,5,0,8,7,6,0,9,2] [] [] t111829 = true := by
  decide +kernel
def t111828 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t111828_ok : checkTreeNode 12 85 11 [3,1,0,5,0,8,7,6,0,9,2] [10] [] t111828 = true := by
  decide +kernel
def t111827 : CertTree := (.branch false t151516 [(2,t151517),(4,t151518),(6,t151519)])
theorem t111827_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,0,6,9,8,2] [] [] t111827 = true := by
  dsimp only [t111827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151516_ok,t151517_ok,t151518_ok,t151519_ok]
  decide +kernel
def t111826 : CertTree := (.branch false t151512 [(2,t151513),(4,t151514),(8,t151515)])
theorem t111826_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,9,6,0,8,2] [] [] t111826 = true := by
  dsimp only [t111826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151512_ok,t151513_ok,t151514_ok,t151515_ok]
  decide +kernel
def t111825 : CertTree := (.branch false t151508 [(2,t151509),(6,t151510),(8,t151511)])
theorem t111825_ok : checkTreeNode 12 85 11 [3,1,0,5,9,7,0,6,0,8,2] [] [] t111825 = true := by
  dsimp only [t111825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151508_ok,t151509_ok,t151510_ok,t151511_ok]
  decide +kernel
def t111824 : CertTree := (.conflictDup 5 7 8 10)
theorem t111824_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,10,6,8,9,2] [] [] t111824 = true := by
  decide +kernel
def t111823 : CertTree := (.conflictDup 4 6 8 10)
theorem t111823_ok : checkTreeNode 12 85 11 [3,1,0,5,10,7,0,6,8,9,2] [] [] t111823 = true := by
  decide +kernel
def t111822 : CertTree := (.conflictDup 1 3 9 11)
theorem t111822_ok : checkTreeNode 12 85 11 [3,1,10,5,0,7,0,6,8,9,2] [] [] t111822 = true := by
  decide +kernel
def t111821 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111821_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,0,6,8,9,2] [10] [] t111821 = true := by
  decide +kernel
def t111820 : CertTree := (.conflictDup 5 8 8 11)
theorem t111820_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,8,6,10,9,2] [] [] t111820 = true := by
  decide +kernel
def t111819 : CertTree := (.conflictDup 3 5 5 7)
theorem t111819_ok : checkTreeNode 12 85 11 [3,1,0,5,10,7,8,6,0,9,2] [] [] t111819 = true := by
  decide +kernel
def t111818 : CertTree := (.conflictDup 1 3 9 11)
theorem t111818_ok : checkTreeNode 12 85 11 [3,1,10,5,0,7,8,6,0,9,2] [] [] t111818 = true := by
  decide +kernel
def t111817 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t111817_ok : checkTreeNode 12 85 11 [3,1,0,5,0,7,8,6,0,9,2] [10] [] t111817 = true := by
  decide +kernel
def t111816 : CertTree := (.advance 9 11 t151507)
theorem t111816_ok : checkTreeNode 12 85 11 [3,1,0,5,8,7,0,6,10,9,2] [] [] t111816 = true := by
  dsimp only [t111816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151507_ok]
  decide +kernel
def t111815 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t111815_ok : checkTreeNode 12 85 11 [3,1,0,5,8,7,10,6,0,9,2] [] [] t111815 = true := by
  decide +kernel
def t111814 : CertTree := (.conflictDup 1 3 9 11)
theorem t111814_ok : checkTreeNode 12 85 11 [3,1,10,5,8,7,0,6,0,9,2] [] [] t111814 = true := by
  decide +kernel
def t111813 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t111813_ok : checkTreeNode 12 85 11 [3,1,0,5,8,7,0,6,0,9,2] [10] [] t111813 = true := by
  decide +kernel
def t111812 : CertTree := (.branch false t151503 [(2,t151504),(5,t151505),(6,t151506)])
theorem t111812_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,0,6,9,8,2] [] [] t111812 = true := by
  dsimp only [t111812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151503_ok,t151504_ok,t151505_ok,t151506_ok]
  decide +kernel
def t111811 : CertTree := (.branch false t151499 [(2,t151500),(5,t151501),(8,t151502)])
theorem t111811_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,9,6,0,8,2] [] [] t111811 = true := by
  dsimp only [t111811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151499_ok,t151500_ok,t151501_ok,t151502_ok]
  decide +kernel
def t111810 : CertTree := (.branch false t151495 [(2,t151496),(6,t151497),(8,t151498)])
theorem t111810_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,0,6,0,8,2] [] [] t111810 = true := by
  dsimp only [t111810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151495_ok,t151496_ok,t151497_ok,t151498_ok]
  decide +kernel
def t111809 : CertTree := (.dual 9999 [(556,p 0x4c831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t111809_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,10,6,8,9,2] [] [] t111809 = true := by
  decide +kernel
def t111808 : CertTree := (.conflictDup 4 6 8 10)
theorem t111808_ok : checkTreeNode 12 85 11 [3,1,0,5,7,10,0,6,8,9,2] [] [] t111808 = true := by
  decide +kernel
def t111807 : CertTree := (.conflictDup 1 3 9 11)
theorem t111807_ok : checkTreeNode 12 85 11 [3,1,10,5,7,0,0,6,8,9,2] [] [] t111807 = true := by
  decide +kernel
def t111806 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t111806_ok : checkTreeNode 12 85 11 [3,1,0,5,7,0,0,6,8,9,2] [10] [] t111806 = true := by
  decide +kernel
def t111805 : CertTree := (.conflictDup 3 5 9 11)
theorem t111805_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,0,6,8,10,2] [] [] t111805 = true := by
  decide +kernel
def t111804 : CertTree := (.conflictDup 4 6 6 8)
theorem t111804_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,10,6,8,0,2] [] [] t111804 = true := by
  decide +kernel
def t111803 : CertTree := (.conflictDup 0 3 7 9)
theorem t111803_ok : checkTreeNode 12 85 11 [3,1,10,5,7,9,0,6,8,0,2] [] [] t111803 = true := by
  decide +kernel
def t111802 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t111802_ok : checkTreeNode 12 85 11 [3,1,0,5,7,9,0,6,8,0,2] [10] [] t111802 = true := by
  decide +kernel
def t111801 : CertTree := (.advance 9 11 t151494)
theorem t111801_ok : checkTreeNode 12 85 11 [3,1,0,5,7,8,0,6,10,9,2] [] [] t111801 = true := by
  dsimp only [t111801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151494_ok]
  decide +kernel
def t111800 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t111800_ok : checkTreeNode 12 85 11 [3,1,0,5,7,8,10,6,0,9,2] [] [] t111800 = true := by
  decide +kernel
def t111799 : CertTree := (.conflictDup 1 3 9 11)
theorem t111799_ok : checkTreeNode 12 85 11 [3,1,10,5,7,8,0,6,0,9,2] [] [] t111799 = true := by
  decide +kernel
def t111798 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t111798_ok : checkTreeNode 12 85 11 [3,1,0,5,7,8,0,6,0,9,2] [10] [] t111798 = true := by
  decide +kernel
def t73416 : CertTree := (.branch false t111858 [(2,t111859),(4,t111860),(5,t111861),(6,t111862)])
theorem t73416_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,0,6,8,7,2] [] [] t73416 = true := by
  dsimp only [t73416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111858_ok,t111859_ok,t111860_ok,t111861_ok,t111862_ok]
  decide +kernel
def t73415 : CertTree := (.branch false t111853 [(2,t111854),(4,t111855),(5,t111856),(8,t111857)])
theorem t73415_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,8,6,0,7,2] [] [] t73415 = true := by
  dsimp only [t73415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111853_ok,t111854_ok,t111855_ok,t111856_ok,t111857_ok]
  decide +kernel
def t73414 : CertTree := (.branch false t111848 [(2,t111849),(4,t111850),(6,t111851),(8,t111852)])
theorem t73414_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,0,6,0,7,2] [] [] t73414 = true := by
  dsimp only [t73414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111848_ok,t111849_ok,t111850_ok,t111851_ok,t111852_ok]
  decide +kernel
def t73413 : CertTree := (.branch false t111843 [(2,t111844),(5,t111845),(6,t111846),(8,t111847)])
theorem t73413_ok : checkTreeNode 12 85 10 [3,1,0,5,8,0,0,6,0,7,2] [] [] t73413 = true := by
  dsimp only [t73413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111843_ok,t111844_ok,t111845_ok,t111846_ok,t111847_ok]
  decide +kernel
def t73412 : CertTree := (.conflictDup 6 8 8 10)
theorem t73412_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,9,6,7,8,2] [] [] t73412 = true := by
  decide +kernel
def t73411 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] [])
theorem t73411_ok : checkTreeNode 12 85 10 [3,1,0,5,0,9,0,6,7,8,2] [] [] t73411 = true := by
  decide +kernel
def t73410 : CertTree := (.advance 9 11 t111842)
theorem t73410_ok : checkTreeNode 12 85 10 [3,1,0,5,9,0,0,6,7,8,2] [] [] t73410 = true := by
  dsimp only [t73410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111842_ok]
  decide +kernel
def t73409 : CertTree := (.conflictDup 1 3 9 11)
theorem t73409_ok : checkTreeNode 12 85 10 [3,1,9,5,0,0,0,6,7,8,2] [] [] t73409 = true := by
  decide +kernel
def t73408 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t73408_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,0,6,7,8,2] [9] [] t73408 = true := by
  decide +kernel
def t73407 : CertTree := (.branch false t111838 [(2,t111839),(4,t111840),(6,t111841)])
theorem t73407_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,0,6,7,9,2] [] [] t73407 = true := by
  dsimp only [t73407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111838_ok,t111839_ok,t111840_ok,t111841_ok]
  decide +kernel
def t73406 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73406_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,9,6,7,0,2] [] [] t73406 = true := by
  decide +kernel
def t73405 : CertTree := (.branch false t111834 [(2,t111835),(6,t111836),(9,t111837)])
theorem t73405_ok : checkTreeNode 12 85 10 [3,1,0,5,9,8,0,6,7,0,2] [] [] t73405 = true := by
  dsimp only [t73405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111834_ok,t111835_ok,t111836_ok,t111837_ok]
  decide +kernel
def t73404 : CertTree := (.conflictDup 0 3 7 9)
theorem t73404_ok : checkTreeNode 12 85 10 [3,1,9,5,0,8,0,6,7,0,2] [] [] t73404 = true := by
  decide +kernel
def t73403 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t73403_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,0,6,7,0,2] [9] [] t73403 = true := by
  decide +kernel
def t73402 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t73402_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,7,6,9,8,2] [] [] t73402 = true := by
  decide +kernel
def t73401 : CertTree := (.advance 9 11 t111833)
theorem t73401_ok : checkTreeNode 12 85 10 [3,1,0,5,0,9,7,6,0,8,2] [] [] t73401 = true := by
  dsimp only [t73401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111833_ok]
  decide +kernel
def t73400 : CertTree := (.advance 9 11 t111832)
theorem t73400_ok : checkTreeNode 12 85 10 [3,1,0,5,9,0,7,6,0,8,2] [] [] t73400 = true := by
  dsimp only [t73400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111832_ok]
  decide +kernel
def t73399 : CertTree := (.conflictDup 1 3 9 11)
theorem t73399_ok : checkTreeNode 12 85 10 [3,1,9,5,0,0,7,6,0,8,2] [] [] t73399 = true := by
  decide +kernel
def t73398 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t73398_ok : checkTreeNode 12 85 10 [3,1,0,5,0,0,7,6,0,8,2] [9] [] t73398 = true := by
  decide +kernel
def t73397 : CertTree := (.branch false t111828 [(2,t111829),(4,t111830),(8,t111831)])
theorem t73397_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,7,6,0,9,2] [] [] t73397 = true := by
  dsimp only [t73397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111828_ok,t111829_ok,t111830_ok,t111831_ok]
  decide +kernel
def t73396 : CertTree := (.conflictDup 5 7 7 9)
theorem t73396_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,7,6,9,0,2] [] [] t73396 = true := by
  decide +kernel
def t73395 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t73395_ok : checkTreeNode 12 85 10 [3,1,0,5,9,8,7,6,0,0,2] [] [] t73395 = true := by
  decide +kernel
def t73394 : CertTree := (.conflictDup 0 3 6 8)
theorem t73394_ok : checkTreeNode 12 85 10 [3,1,9,5,0,8,7,6,0,0,2] [] [] t73394 = true := by
  decide +kernel
def t73393 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t73393_ok : checkTreeNode 12 85 10 [3,1,0,5,0,8,7,6,0,0,2] [9] [] t73393 = true := by
  decide +kernel
def t73392 : CertTree := (.advance 9 11 t111827)
theorem t73392_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,0,6,9,8,2] [] [] t73392 = true := by
  dsimp only [t73392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111827_ok]
  decide +kernel
def t73391 : CertTree := (.advance 9 11 t111826)
theorem t73391_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,9,6,0,8,2] [] [] t73391 = true := by
  dsimp only [t73391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111826_ok]
  decide +kernel
def t73390 : CertTree := (.advance 9 11 t111825)
theorem t73390_ok : checkTreeNode 12 85 10 [3,1,0,5,9,7,0,6,0,8,2] [] [] t73390 = true := by
  dsimp only [t73390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111825_ok]
  decide +kernel
def t73389 : CertTree := (.conflictDup 1 3 9 11)
theorem t73389_ok : checkTreeNode 12 85 10 [3,1,9,5,0,7,0,6,0,8,2] [] [] t73389 = true := by
  decide +kernel
def t73388 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73388_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,0,6,0,8,2] [9] [] t73388 = true := by
  decide +kernel
def t73387 : CertTree := (.branch false t111821 [(2,t111822),(4,t111823),(6,t111824)])
theorem t73387_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,0,6,8,9,2] [] [] t73387 = true := by
  dsimp only [t73387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111821_ok,t111822_ok,t111823_ok,t111824_ok]
  decide +kernel
def t73386 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73386_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,9,6,8,0,2] [] [] t73386 = true := by
  decide +kernel
def t73385 : CertTree := (.conflictDup 3 5 7 9)
theorem t73385_ok : checkTreeNode 12 85 10 [3,1,0,5,9,7,0,6,8,0,2] [] [] t73385 = true := by
  decide +kernel
def t73384 : CertTree := (.conflictDup 2 4 7 9)
theorem t73384_ok : checkTreeNode 12 85 10 [3,1,9,5,0,7,0,6,8,0,2] [] [] t73384 = true := by
  decide +kernel
def t73383 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t73383_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,0,6,8,0,2] [9] [] t73383 = true := by
  decide +kernel
def t73382 : CertTree := (.branch false t111817 [(2,t111818),(4,t111819),(8,t111820)])
theorem t73382_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,8,6,0,9,2] [] [] t73382 = true := by
  dsimp only [t73382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111817_ok,t111818_ok,t111819_ok,t111820_ok]
  decide +kernel
def t73381 : CertTree := (.conflictDup 5 7 7 9)
theorem t73381_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,8,6,9,0,2] [] [] t73381 = true := by
  decide +kernel
def t73380 : CertTree := (.conflictDup 3 5 6 8)
theorem t73380_ok : checkTreeNode 12 85 10 [3,1,0,5,9,7,8,6,0,0,2] [] [] t73380 = true := by
  decide +kernel
def t73379 : CertTree := (.conflictDup 2 4 6 8)
theorem t73379_ok : checkTreeNode 12 85 10 [3,1,9,5,0,7,8,6,0,0,2] [] [] t73379 = true := by
  decide +kernel
def t73378 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t73378_ok : checkTreeNode 12 85 10 [3,1,0,5,0,7,8,6,0,0,2] [9] [] t73378 = true := by
  decide +kernel
def t73377 : CertTree := (.branch false t111813 [(2,t111814),(6,t111815),(8,t111816)])
theorem t73377_ok : checkTreeNode 12 85 10 [3,1,0,5,8,7,0,6,0,9,2] [] [] t73377 = true := by
  dsimp only [t73377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111813_ok,t111814_ok,t111815_ok,t111816_ok]
  decide +kernel
def t73376 : CertTree := (.conflictDup 4 6 7 9)
theorem t73376_ok : checkTreeNode 12 85 10 [3,1,0,5,8,7,0,6,9,0,2] [] [] t73376 = true := by
  decide +kernel
def t73375 : CertTree := (.conflictDup 4 6 6 8)
theorem t73375_ok : checkTreeNode 12 85 10 [3,1,0,5,8,7,9,6,0,0,2] [] [] t73375 = true := by
  decide +kernel
def t73374 : CertTree := (.conflictDup 1 4 4 6)
theorem t73374_ok : checkTreeNode 12 85 10 [3,1,9,5,8,7,0,6,0,0,2] [] [] t73374 = true := by
  decide +kernel
def t73373 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t73373_ok : checkTreeNode 12 85 10 [3,1,0,5,8,7,0,6,0,0,2] [9] [] t73373 = true := by
  decide +kernel
def t73372 : CertTree := (.advance 9 11 t111812)
theorem t73372_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,0,6,9,8,2] [] [] t73372 = true := by
  dsimp only [t73372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111812_ok]
  decide +kernel
def t73371 : CertTree := (.advance 9 11 t111811)
theorem t73371_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,9,6,0,8,2] [] [] t73371 = true := by
  dsimp only [t73371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111811_ok]
  decide +kernel
def t73370 : CertTree := (.advance 9 11 t111810)
theorem t73370_ok : checkTreeNode 12 85 10 [3,1,0,5,7,9,0,6,0,8,2] [] [] t73370 = true := by
  dsimp only [t73370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111810_ok]
  decide +kernel
def t73369 : CertTree := (.conflictDup 1 3 9 11)
theorem t73369_ok : checkTreeNode 12 85 10 [3,1,9,5,7,0,0,6,0,8,2] [] [] t73369 = true := by
  decide +kernel
def t73368 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t73368_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,0,6,0,8,2] [9] [] t73368 = true := by
  decide +kernel
def t73367 : CertTree := (.branch false t111806 [(2,t111807),(5,t111808),(6,t111809)])
theorem t73367_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,0,6,8,9,2] [] [] t73367 = true := by
  dsimp only [t73367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111806_ok,t111807_ok,t111808_ok,t111809_ok]
  decide +kernel
def t73366 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t73366_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,9,6,8,0,2] [] [] t73366 = true := by
  decide +kernel
def t73365 : CertTree := (.branch false t111802 [(2,t111803),(6,t111804),(9,t111805)])
theorem t73365_ok : checkTreeNode 12 85 10 [3,1,0,5,7,9,0,6,8,0,2] [] [] t73365 = true := by
  dsimp only [t73365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111802_ok,t111803_ok,t111804_ok,t111805_ok]
  decide +kernel
def t73364 : CertTree := (.conflictDup 2 4 7 9)
theorem t73364_ok : checkTreeNode 12 85 10 [3,1,9,5,7,0,0,6,8,0,2] [] [] t73364 = true := by
  decide +kernel
def t73363 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t73363_ok : checkTreeNode 12 85 10 [3,1,0,5,7,0,0,6,8,0,2] [9] [] t73363 = true := by
  decide +kernel
def t73362 : CertTree := (.branch false t111798 [(2,t111799),(6,t111800),(8,t111801)])
theorem t73362_ok : checkTreeNode 12 85 10 [3,1,0,5,7,8,0,6,0,9,2] [] [] t73362 = true := by
  dsimp only [t73362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111798_ok,t111799_ok,t111800_ok,t111801_ok]
  decide +kernel
def t73361 : CertTree := (.conflictDup 4 6 7 9)
theorem t73361_ok : checkTreeNode 12 85 10 [3,1,0,5,7,8,0,6,9,0,2] [] [] t73361 = true := by
  decide +kernel
def t73360 : CertTree := (.conflictDup 4 6 6 8)
theorem t73360_ok : checkTreeNode 12 85 10 [3,1,0,5,7,8,9,6,0,0,2] [] [] t73360 = true := by
  decide +kernel
def t73359 : CertTree := (.conflictDup 1 4 4 6)
theorem t73359_ok : checkTreeNode 12 85 10 [3,1,9,5,7,8,0,6,0,0,2] [] [] t73359 = true := by
  decide +kernel
def t73358 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t73358_ok : checkTreeNode 12 85 10 [3,1,0,5,7,8,0,6,0,0,2] [9] [] t73358 = true := by
  decide +kernel
def t39614 : CertTree := (.advance 9 11 t73416)
theorem t39614_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,0,6,8,7,2] [] [] t39614 = true := by
  dsimp only [t39614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73416_ok]
  decide +kernel
def t39613 : CertTree := (.advance 9 11 t73415)
theorem t39613_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,8,6,0,7,2] [] [] t39613 = true := by
  dsimp only [t39613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73415_ok]
  decide +kernel
def t39612 : CertTree := (.advance 9 11 t73414)
theorem t39612_ok : checkTreeNode 12 85 9 [3,1,0,5,0,8,0,6,0,7,2] [] [] t39612 = true := by
  dsimp only [t39612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73414_ok]
  decide +kernel
def t39611 : CertTree := (.advance 9 11 t73413)
theorem t39611_ok : checkTreeNode 12 85 9 [3,1,0,5,8,0,0,6,0,7,2] [] [] t39611 = true := by
  dsimp only [t39611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73413_ok]
  decide +kernel
def t39610 : CertTree := (.conflictDup 1 3 9 11)
theorem t39610_ok : checkTreeNode 12 85 9 [3,1,8,5,0,0,0,6,0,7,2] [] [] t39610 = true := by
  decide +kernel
def t39609 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t39609_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,0,6,0,7,2] [8] [] t39609 = true := by
  decide +kernel
def t39608 : CertTree := (.branch false t73408 [(2,t73409),(4,t73410),(5,t73411),(6,t73412)])
theorem t39608_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,0,6,7,8,2] [] [] t39608 = true := by
  dsimp only [t39608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73408_ok,t73409_ok,t73410_ok,t73411_ok,t73412_ok]
  decide +kernel
def t39607 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t39607_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,8,6,7,0,2] [] [] t39607 = true := by
  decide +kernel
def t39606 : CertTree := (.branch false t73403 [(2,t73404),(4,t73405),(6,t73406),(9,t73407)])
theorem t39606_ok : checkTreeNode 12 85 9 [3,1,0,5,0,8,0,6,7,0,2] [] [] t39606 = true := by
  dsimp only [t39606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73403_ok,t73404_ok,t73405_ok,t73406_ok,t73407_ok]
  decide +kernel
def t39605 : CertTree := (.conflictDup 3 5 7 9)
theorem t39605_ok : checkTreeNode 12 85 9 [3,1,0,5,8,0,0,6,7,0,2] [] [] t39605 = true := by
  decide +kernel
def t39604 : CertTree := (.conflictDup 2 4 7 9)
theorem t39604_ok : checkTreeNode 12 85 9 [3,1,8,5,0,0,0,6,7,0,2] [] [] t39604 = true := by
  decide +kernel
def t39603 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t39603_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,0,6,7,0,2] [8] [] t39603 = true := by
  decide +kernel
def t39602 : CertTree := (.branch false t73398 [(2,t73399),(4,t73400),(5,t73401),(8,t73402)])
theorem t39602_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,7,6,0,8,2] [] [] t39602 = true := by
  dsimp only [t39602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73398_ok,t73399_ok,t73400_ok,t73401_ok,t73402_ok]
  decide +kernel
def t39601 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t39601_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,7,6,8,0,2] [] [] t39601 = true := by
  decide +kernel
def t39600 : CertTree := (.branch false t73393 [(2,t73394),(4,t73395),(8,t73396),(9,t73397)])
theorem t39600_ok : checkTreeNode 12 85 9 [3,1,0,5,0,8,7,6,0,0,2] [] [] t39600 = true := by
  dsimp only [t39600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73393_ok,t73394_ok,t73395_ok,t73396_ok,t73397_ok]
  decide +kernel
def t39599 : CertTree := (.conflictDup 3 5 6 8)
theorem t39599_ok : checkTreeNode 12 85 9 [3,1,0,5,8,0,7,6,0,0,2] [] [] t39599 = true := by
  decide +kernel
def t39598 : CertTree := (.conflictDup 2 4 6 8)
theorem t39598_ok : checkTreeNode 12 85 9 [3,1,8,5,0,0,7,6,0,0,2] [] [] t39598 = true := by
  decide +kernel
def t39597 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t39597_ok : checkTreeNode 12 85 9 [3,1,0,5,0,0,7,6,0,0,2] [8] [] t39597 = true := by
  decide +kernel
def t39596 : CertTree := (.branch false t73388 [(2,t73389),(4,t73390),(6,t73391),(8,t73392)])
theorem t39596_ok : checkTreeNode 12 85 9 [3,1,0,5,0,7,0,6,0,8,2] [] [] t39596 = true := by
  dsimp only [t39596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73388_ok,t73389_ok,t73390_ok,t73391_ok,t73392_ok]
  decide +kernel
def t39595 : CertTree := (.branch false t73383 [(2,t73384),(4,t73385),(6,t73386),(9,t73387)])
theorem t39595_ok : checkTreeNode 12 85 9 [3,1,0,5,0,7,0,6,8,0,2] [] [] t39595 = true := by
  dsimp only [t39595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73383_ok,t73384_ok,t73385_ok,t73386_ok,t73387_ok]
  decide +kernel
def t39594 : CertTree := (.branch false t73378 [(2,t73379),(4,t73380),(8,t73381),(9,t73382)])
theorem t39594_ok : checkTreeNode 12 85 9 [3,1,0,5,0,7,8,6,0,0,2] [] [] t39594 = true := by
  dsimp only [t39594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73378_ok,t73379_ok,t73380_ok,t73381_ok,t73382_ok]
  decide +kernel
def t39593 : CertTree := (.branch false t73373 [(2,t73374),(6,t73375),(8,t73376),(9,t73377)])
theorem t39593_ok : checkTreeNode 12 85 9 [3,1,0,5,8,7,0,6,0,0,2] [] [] t39593 = true := by
  dsimp only [t39593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73373_ok,t73374_ok,t73375_ok,t73376_ok,t73377_ok]
  decide +kernel
def t39592 : CertTree := (.dual 10000 [(64,p 0x175cb4a0990730f18a40c51852882942),(1019,p 0x5d72d282641cc3c62902946),(63,p 0x5d725282641cc3c62902946),(128,p 0x2eb92941120e61e2948),(382,p 0xb9694911ce61a2948),(382,p 0xb92948739c314a),(64,p 0xa92948739c314a),(382,p 0x14a50739c294a)] [])
theorem t39592_ok : checkTreeNode 12 85 9 [3,1,8,5,0,7,0,6,0,0,2] [] [] t39592 = true := by
  decide +kernel
def t39591 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t39591_ok : checkTreeNode 12 85 9 [3,1,0,5,0,7,0,6,0,0,2] [8] [] t39591 = true := by
  decide +kernel
def t39590 : CertTree := (.branch false t73368 [(2,t73369),(5,t73370),(6,t73371),(8,t73372)])
theorem t39590_ok : checkTreeNode 12 85 9 [3,1,0,5,7,0,0,6,0,8,2] [] [] t39590 = true := by
  dsimp only [t39590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73368_ok,t73369_ok,t73370_ok,t73371_ok,t73372_ok]
  decide +kernel
def t39589 : CertTree := (.branch false t73363 [(2,t73364),(5,t73365),(6,t73366),(9,t73367)])
theorem t39589_ok : checkTreeNode 12 85 9 [3,1,0,5,7,0,0,6,8,0,2] [] [] t39589 = true := by
  dsimp only [t39589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73363_ok,t73364_ok,t73365_ok,t73366_ok,t73367_ok]
  decide +kernel
def t39588 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t39588_ok : checkTreeNode 12 85 9 [3,1,0,5,7,0,8,6,0,0,2] [] [] t39588 = true := by
  decide +kernel
def t39587 : CertTree := (.branch false t73358 [(2,t73359),(6,t73360),(8,t73361),(9,t73362)])
theorem t39587_ok : checkTreeNode 12 85 9 [3,1,0,5,7,8,0,6,0,0,2] [] [] t39587 = true := by
  dsimp only [t39587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73358_ok,t73359_ok,t73360_ok,t73361_ok,t73362_ok]
  decide +kernel
def t39586 : CertTree := (.conflictDup 0 3 3 5)
theorem t39586_ok : checkTreeNode 12 85 9 [3,1,8,5,7,0,0,6,0,0,2] [] [] t39586 = true := by
  decide +kernel
def t39585 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t39585_ok : checkTreeNode 12 85 9 [3,1,0,5,7,0,0,6,0,0,2] [8] [] t39585 = true := by
  decide +kernel
def t19636 : CertTree := (.branch false t39609 [(2,t39610),(4,t39611),(5,t39612),(6,t39613),(8,t39614)])
theorem t19636_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,0,6,0,7,2] [] [] t19636 = true := by
  dsimp only [t19636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39609_ok,t39610_ok,t39611_ok,t39612_ok,t39613_ok,t39614_ok]
  decide +kernel
def t19635 : CertTree := (.branch false t39603 [(2,t39604),(4,t39605),(5,t39606),(6,t39607),(9,t39608)])
theorem t19635_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,0,6,7,0,2] [] [] t19635 = true := by
  dsimp only [t19635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39603_ok,t39604_ok,t39605_ok,t39606_ok,t39607_ok,t39608_ok]
  decide +kernel
def t19634 : CertTree := (.branch false t39597 [(2,t39598),(4,t39599),(5,t39600),(8,t39601),(9,t39602)])
theorem t19634_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,7,6,0,0,2] [] [] t19634 = true := by
  dsimp only [t19634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39597_ok,t39598_ok,t39599_ok,t39600_ok,t39601_ok,t39602_ok]
  decide +kernel
def t19633 : CertTree := (.branch false t39591 [(2,t39592),(4,t39593),(6,t39594),(8,t39595),(9,t39596)])
theorem t19633_ok : checkTreeNode 12 85 8 [3,1,0,5,0,7,0,6,0,0,2] [] [] t19633 = true := by
  dsimp only [t19633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39591_ok,t39592_ok,t39593_ok,t39594_ok,t39595_ok,t39596_ok]
  decide +kernel
def t19632 : CertTree := (.branch false t39585 [(2,t39586),(5,t39587),(6,t39588),(8,t39589),(9,t39590)])
theorem t19632_ok : checkTreeNode 12 85 8 [3,1,0,5,7,0,0,6,0,0,2] [] [] t19632 = true := by
  dsimp only [t19632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39585_ok,t39586_ok,t39587_ok,t39588_ok,t39589_ok,t39590_ok]
  decide +kernel
def t19631 : CertTree := (.dual 48 [(2,p 0x2eb9694174d11ca40c51852882942),(1,p 0xbae5a504d13c62902946),(2,p 0x5d72d282289e3148),(3,p 0x172d292279a2948),(1,p 0xb52879a294a)] [])
theorem t19631_ok : checkTreeNode 12 85 8 [3,1,7,5,0,0,0,6,0,0,2] [] [] t19631 = true := by
  decide +kernel
def t19630 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t19630_ok : checkTreeNode 12 85 8 [3,1,0,5,0,0,0,6,0,0,2] [7] [] t19630 = true := by
  decide +kernel
def t9054 : CertTree := (.branch false t19630 [(2,t19631),(4,t19632),(5,t19633),(6,t19634),(8,t19635),(9,t19636)])
theorem t9054_ok : checkTreeNode 12 85 7 [3,1,0,5,0,0,0,6,0,0,2] [] [] t9054 = true := by
  dsimp only [t9054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19630_ok,t19631_ok,t19632_ok,t19633_ok,t19634_ok,t19635_ok,t19636_ok]
  decide +kernel
end Pure12L85
