import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209402 : CertTree := (.conflictDup 3 5 8 10)
theorem t209402_ok : checkTreeNode 12 85 16 [1,4,0,12,10,3,8,6,15,7,2] [] [] t209402 = true := by
  decide +kernel
def t209401 : CertTree := (.conflictDup 2 4 4 8)
theorem t209401_ok : checkTreeNode 12 85 16 [1,4,15,12,10,3,8,6,0,7,2] [] [] t209401 = true := by
  decide +kernel
def t209400 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209400_ok : checkTreeNode 12 85 16 [1,4,0,12,10,3,8,6,0,7,2] [15] [] t209400 = true := by
  decide +kernel
def t209399 : CertTree := (.conflictDup 1 4 8 10)
theorem t209399_ok : checkTreeNode 12 85 16 [1,4,8,10,0,3,11,6,15,7,2] [] [] t209399 = true := by
  decide +kernel
def t209398 : CertTree := (.conflictDup 2 4 4 6)
theorem t209398_ok : checkTreeNode 12 85 16 [1,4,8,10,15,3,11,6,0,7,2] [] [] t209398 = true := by
  decide +kernel
def t209397 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t209397_ok : checkTreeNode 12 85 16 [1,4,8,10,0,3,11,6,0,7,2] [15] [] t209397 = true := by
  decide +kernel
def t209396 : CertTree := (.conflictDup 3 6 8 11)
theorem t209396_ok : checkTreeNode 12 85 16 [1,4,8,10,11,3,0,6,15,7,2] [] [] t209396 = true := by
  decide +kernel
def t209395 : CertTree := (.conflictDup 3 5 6 8)
theorem t209395_ok : checkTreeNode 12 85 16 [1,4,8,10,11,3,15,6,0,7,2] [] [] t209395 = true := by
  decide +kernel
def t209394 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t209394_ok : checkTreeNode 12 85 16 [1,4,8,10,11,3,0,6,0,7,2] [15] [] t209394 = true := by
  decide +kernel
def t205450 : CertTree := (.conflictDup 4 7 8 11)
theorem t205450_ok : checkTreeNode 12 85 15 [1,4,0,7,9,3,10,11,14,6,2] [] [] t205450 = true := by
  decide +kernel
def t205449 : CertTree := (.conflictDup 2 4 6 8)
theorem t205449_ok : checkTreeNode 12 85 15 [1,4,14,7,9,3,10,11,0,6,2] [] [] t205449 = true := by
  decide +kernel
def t205448 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205448_ok : checkTreeNode 12 85 15 [1,4,0,7,9,3,10,11,0,6,2] [14] [] t205448 = true := by
  decide +kernel
def t205447 : CertTree := (.conflictDup 0 4 8 11)
theorem t205447_ok : checkTreeNode 12 85 15 [1,4,7,10,13,3,0,9,14,6,2] [] [] t205447 = true := by
  decide +kernel
def t205446 : CertTree := (.conflictDup 3 5 6 8)
theorem t205446_ok : checkTreeNode 12 85 15 [1,4,7,10,13,3,14,9,0,6,2] [] [] t205446 = true := by
  decide +kernel
def t205445 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t205445_ok : checkTreeNode 12 85 15 [1,4,7,10,13,3,0,9,0,6,2] [14] [] t205445 = true := by
  decide +kernel
def t205436 : CertTree := (.branch false t209400 [(2,t209401),(8,t209402)])
theorem t205436_ok : checkTreeNode 12 85 15 [1,4,0,12,10,3,8,6,0,7,2] [] [] t205436 = true := by
  dsimp only [t205436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209400_ok,t209401_ok,t209402_ok]
  decide +kernel
def t205435 : CertTree := (.conflictDup 3 6 8 11)
theorem t205435_ok : checkTreeNode 12 85 15 [1,4,0,12,8,3,10,6,14,7,2] [] [] t205435 = true := by
  decide +kernel
def t205434 : CertTree := (.conflictDup 0 3 5 8)
theorem t205434_ok : checkTreeNode 12 85 15 [1,4,14,12,8,3,10,6,0,7,2] [] [] t205434 = true := by
  decide +kernel
def t205433 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205433_ok : checkTreeNode 12 85 15 [1,4,0,12,8,3,10,6,0,7,2] [14] [] t205433 = true := by
  decide +kernel
def t205432 : CertTree := (.branch false t209397 [(4,t209398),(8,t209399)])
theorem t205432_ok : checkTreeNode 12 85 15 [1,4,8,10,0,3,11,6,0,7,2] [] [] t205432 = true := by
  dsimp only [t205432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209397_ok,t209398_ok,t209399_ok]
  decide +kernel
def t205431 : CertTree := (.branch false t209394 [(6,t209395),(8,t209396)])
theorem t205431_ok : checkTreeNode 12 85 15 [1,4,8,10,11,3,0,6,0,7,2] [] [] t205431 = true := by
  dsimp only [t205431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209394_ok,t209395_ok,t209396_ok]
  decide +kernel
def t195038 : CertTree := (.conflictDup 4 6 8 10)
theorem t195038_ok : checkTreeNode 12 85 14 [1,4,0,7,13,3,9,11,10,6,2] [] [] t195038 = true := by
  decide +kernel
def t195037 : CertTree := (.conflictDup 0 3 8 11)
theorem t195037_ok : checkTreeNode 12 85 14 [1,4,13,7,0,3,9,11,10,6,2] [] [] t195037 = true := by
  decide +kernel
def t195036 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195036_ok : checkTreeNode 12 85 14 [1,4,0,7,0,3,9,11,10,6,2] [13] [] t195036 = true := by
  decide +kernel
def t195035 : CertTree := (.conflictDup 3 6 8 11)
theorem t195035_ok : checkTreeNode 12 85 14 [1,4,0,7,11,3,9,10,13,6,2] [] [] t195035 = true := by
  decide +kernel
def t195034 : CertTree := (.conflictDup 0 3 3 5)
theorem t195034_ok : checkTreeNode 12 85 14 [1,4,13,7,11,3,9,10,0,6,2] [] [] t195034 = true := by
  decide +kernel
def t195033 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195033_ok : checkTreeNode 12 85 14 [1,4,0,7,11,3,9,10,0,6,2] [13] [] t195033 = true := by
  decide +kernel
def t195032 : CertTree := (.conflictDup 1 4 8 11)
theorem t195032_ok : checkTreeNode 12 85 14 [1,4,10,7,0,3,9,11,13,6,2] [] [] t195032 = true := by
  decide +kernel
def t195031 : CertTree := (.conflictDup 3 5 6 8)
theorem t195031_ok : checkTreeNode 12 85 14 [1,4,10,7,13,3,9,11,0,6,2] [] [] t195031 = true := by
  decide +kernel
def t195030 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t195030_ok : checkTreeNode 12 85 14 [1,4,10,7,0,3,9,11,0,6,2] [13] [] t195030 = true := by
  decide +kernel
def t195029 : CertTree := (.conflictDup 6 8 8 11)
theorem t195029_ok : checkTreeNode 12 85 14 [1,4,0,7,9,3,11,10,13,6,2] [] [] t195029 = true := by
  decide +kernel
def t195028 : CertTree := (.conflictDup 1 4 5 8)
theorem t195028_ok : checkTreeNode 12 85 14 [1,4,13,7,9,3,11,10,0,6,2] [] [] t195028 = true := by
  decide +kernel
def t195027 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195027_ok : checkTreeNode 12 85 14 [1,4,0,7,9,3,11,10,0,6,2] [13] [] t195027 = true := by
  decide +kernel
def t195026 : CertTree := (.branch false t205448 [(2,t205449),(8,t205450)])
theorem t195026_ok : checkTreeNode 12 85 14 [1,4,0,7,9,3,10,11,0,6,2] [] [] t195026 = true := by
  dsimp only [t195026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205448_ok,t205449_ok,t205450_ok]
  decide +kernel
def t195025 : CertTree := (.conflictDup 1 4 8 11)
theorem t195025_ok : checkTreeNode 12 85 14 [1,4,7,10,0,3,0,9,13,6,2] [] [] t195025 = true := by
  decide +kernel
def t195024 : CertTree := (.conflictDup 0 4 6 8)
theorem t195024_ok : checkTreeNode 12 85 14 [1,4,7,10,0,3,13,9,0,6,2] [] [] t195024 = true := by
  decide +kernel
def t195023 : CertTree := (.branch false t205445 [(6,t205446),(8,t205447)])
theorem t195023_ok : checkTreeNode 12 85 14 [1,4,7,10,13,3,0,9,0,6,2] [] [] t195023 = true := by
  dsimp only [t195023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205445_ok,t205446_ok,t205447_ok]
  decide +kernel
def t195022 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t195022_ok : checkTreeNode 12 85 14 [1,4,7,10,0,3,0,9,0,6,2] [13] [] t195022 = true := by
  decide +kernel
def t195010 : CertTree := (.advance 6 8 t205436)
theorem t195010_ok : checkTreeNode 12 85 14 [1,4,0,12,10,3,8,6,0,7,2] [] [] t195010 = true := by
  dsimp only [t195010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205436_ok]
  decide +kernel
def t195009 : CertTree := (.conflictDup 3 6 6 9)
theorem t195009_ok : checkTreeNode 12 85 14 [1,4,0,10,13,3,8,6,12,7,2] [] [] t195009 = true := by
  decide +kernel
def t195008 : CertTree := (.conflictDup 1 4 7 11)
theorem t195008_ok : checkTreeNode 12 85 14 [1,4,13,10,0,3,8,6,12,7,2] [] [] t195008 = true := by
  decide +kernel
def t195007 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195007_ok : checkTreeNode 12 85 14 [1,4,0,10,0,3,8,6,12,7,2] [13] [] t195007 = true := by
  decide +kernel
def t195006 : CertTree := (.conflictDup 3 5 8 11)
theorem t195006_ok : checkTreeNode 12 85 14 [1,4,0,10,12,3,8,6,13,7,2] [] [] t195006 = true := by
  decide +kernel
def t195005 : CertTree := (.conflictDup 1 3 5 8)
theorem t195005_ok : checkTreeNode 12 85 14 [1,4,13,10,12,3,8,6,0,7,2] [] [] t195005 = true := by
  decide +kernel
def t195004 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195004_ok : checkTreeNode 12 85 14 [1,4,0,10,12,3,8,6,0,7,2] [13] [] t195004 = true := by
  decide +kernel
def t195003 : CertTree := (.branch false t205433 [(2,t205434),(8,t205435)])
theorem t195003_ok : checkTreeNode 12 85 14 [1,4,0,12,8,3,10,6,0,7,2] [] [] t195003 = true := by
  dsimp only [t195003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205433_ok,t205434_ok,t205435_ok]
  decide +kernel
def t195002 : CertTree := (.conflictDup 2 4 8 11)
theorem t195002_ok : checkTreeNode 12 85 14 [1,4,12,10,8,3,0,6,13,7,2] [] [] t195002 = true := by
  decide +kernel
def t195001 : CertTree := (.conflictDup 2 4 5 8)
theorem t195001_ok : checkTreeNode 12 85 14 [1,4,12,10,8,3,13,6,0,7,2] [] [] t195001 = true := by
  decide +kernel
def t195000 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t195000_ok : checkTreeNode 12 85 14 [1,4,12,10,8,3,0,6,0,7,2] [13] [] t195000 = true := by
  decide +kernel
def t194999 : CertTree := (.conflictDup 6 8 8 10)
theorem t194999_ok : checkTreeNode 12 85 14 [1,4,10,0,8,3,13,6,12,7,2] [] [] t194999 = true := by
  decide +kernel
def t194998 : CertTree := (.conflictDup 3 5 8 11)
theorem t194998_ok : checkTreeNode 12 85 14 [1,4,10,13,8,3,0,6,12,7,2] [] [] t194998 = true := by
  decide +kernel
def t194997 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t194997_ok : checkTreeNode 12 85 14 [1,4,10,0,8,3,0,6,12,7,2] [13] [] t194997 = true := by
  decide +kernel
def t194996 : CertTree := (.conflictDup 2 4 8 11)
theorem t194996_ok : checkTreeNode 12 85 14 [1,4,10,12,8,3,0,6,13,7,2] [] [] t194996 = true := by
  decide +kernel
def t194995 : CertTree := (.conflictDup 2 4 5 8)
theorem t194995_ok : checkTreeNode 12 85 14 [1,4,10,12,8,3,13,6,0,7,2] [] [] t194995 = true := by
  decide +kernel
def t194994 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t194994_ok : checkTreeNode 12 85 14 [1,4,10,12,8,3,0,6,0,7,2] [13] [] t194994 = true := by
  decide +kernel
def t194993 : CertTree := (.advance 5 7 t205432)
theorem t194993_ok : checkTreeNode 12 85 14 [1,4,8,10,0,3,11,6,0,7,2] [] [] t194993 = true := by
  dsimp only [t194993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205432_ok]
  decide +kernel
def t194992 : CertTree := (.advance 4 6 t205431)
theorem t194992_ok : checkTreeNode 12 85 14 [1,4,8,10,11,3,0,6,0,7,2] [] [] t194992 = true := by
  dsimp only [t194992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205431_ok]
  decide +kernel
def t173884 : CertTree := (.conflictDup 4 6 8 10)
theorem t173884_ok : checkTreeNode 12 85 13 [1,4,0,7,12,3,11,10,9,6,2] [] [] t173884 = true := by
  decide +kernel
def t173883 : CertTree := (.conflictDup 0 3 8 11)
theorem t173883_ok : checkTreeNode 12 85 13 [1,4,12,7,0,3,11,10,9,6,2] [] [] t173883 = true := by
  decide +kernel
def t173882 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173882_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,11,10,9,6,2] [12] [] t173882 = true := by
  decide +kernel
def t173881 : CertTree := (.conflictDup 5 7 8 10)
theorem t173881_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,12,10,9,6,2] [] [] t173881 = true := by
  decide +kernel
def t173880 : CertTree := (.conflictDup 0 3 8 11)
theorem t173880_ok : checkTreeNode 12 85 13 [1,4,12,7,11,3,0,10,9,6,2] [] [] t173880 = true := by
  decide +kernel
def t173879 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173879_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,0,10,9,6,2] [12] [] t173879 = true := by
  decide +kernel
def t173878 : CertTree := (.conflictDup 4 6 8 10)
theorem t173878_ok : checkTreeNode 12 85 13 [1,4,0,7,12,3,10,11,9,6,2] [] [] t173878 = true := by
  decide +kernel
def t173877 : CertTree := (.conflictDup 0 3 8 11)
theorem t173877_ok : checkTreeNode 12 85 13 [1,4,12,7,0,3,10,11,9,6,2] [] [] t173877 = true := by
  decide +kernel
def t173876 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173876_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,10,11,9,6,2] [12] [] t173876 = true := by
  decide +kernel
def t173875 : CertTree := (.conflictDup 3 6 7 9)
theorem t173875_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,10,12,9,6,2] [] [] t173875 = true := by
  decide +kernel
def t173874 : CertTree := (.conflictDup 0 3 8 11)
theorem t173874_ok : checkTreeNode 12 85 13 [1,4,12,7,11,3,10,0,9,6,2] [] [] t173874 = true := by
  decide +kernel
def t173873 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t173873_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,10,0,9,6,2] [12] [] t173873 = true := by
  decide +kernel
def t173872 : CertTree := (.conflictDup 3 5 7 9)
theorem t173872_ok : checkTreeNode 12 85 13 [1,4,0,7,12,3,11,9,10,6,2] [] [] t173872 = true := by
  decide +kernel
def t173871 : CertTree := (.conflictDup 1 3 8 10)
theorem t173871_ok : checkTreeNode 12 85 13 [1,4,12,7,0,3,11,9,10,6,2] [] [] t173871 = true := by
  decide +kernel
def t173870 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173870_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,11,9,10,6,2] [12] [] t173870 = true := by
  decide +kernel
def t173869 : CertTree := (.conflictDup 3 5 8 10)
theorem t173869_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,10,9,12,6,2] [] [] t173869 = true := by
  decide +kernel
def t173868 : CertTree := (.conflictDup 2 4 6 8)
theorem t173868_ok : checkTreeNode 12 85 13 [1,4,12,7,11,3,10,9,0,6,2] [] [] t173868 = true := by
  decide +kernel
def t173867 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t173867_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,10,9,0,6,2] [12] [] t173867 = true := by
  decide +kernel
def t173866 : CertTree := (.conflictDup 3 6 8 11)
theorem t173866_ok : checkTreeNode 12 85 13 [1,4,11,7,10,3,0,9,12,6,2] [] [] t173866 = true := by
  decide +kernel
def t173865 : CertTree := (.conflictDup 1 3 5 7)
theorem t173865_ok : checkTreeNode 12 85 13 [1,4,11,7,10,3,12,9,0,6,2] [] [] t173865 = true := by
  decide +kernel
def t173864 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t173864_ok : checkTreeNode 12 85 13 [1,4,11,7,10,3,0,9,0,6,2] [12] [] t173864 = true := by
  decide +kernel
def t173863 : CertTree := (.branch false t195036 [(2,t195037),(4,t195038)])
theorem t173863_ok : checkTreeNode 12 85 13 [1,4,0,7,0,3,9,11,10,6,2] [] [] t173863 = true := by
  dsimp only [t173863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195036_ok,t195037_ok,t195038_ok]
  decide +kernel
def t173862 : CertTree := (.branch false t195033 [(2,t195034),(8,t195035)])
theorem t173862_ok : checkTreeNode 12 85 13 [1,4,0,7,11,3,9,10,0,6,2] [] [] t173862 = true := by
  dsimp only [t173862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195033_ok,t195034_ok,t195035_ok]
  decide +kernel
def t173861 : CertTree := (.branch false t195030 [(4,t195031),(8,t195032)])
theorem t173861_ok : checkTreeNode 12 85 13 [1,4,10,7,0,3,9,11,0,6,2] [] [] t173861 = true := by
  dsimp only [t173861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195030_ok,t195031_ok,t195032_ok]
  decide +kernel
def t173860 : CertTree := (.branch false t195027 [(2,t195028),(8,t195029)])
theorem t173860_ok : checkTreeNode 12 85 13 [1,4,0,7,9,3,11,10,0,6,2] [] [] t173860 = true := by
  dsimp only [t173860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195027_ok,t195028_ok,t195029_ok]
  decide +kernel
def t173859 : CertTree := (.advance 5 7 t195026)
theorem t173859_ok : checkTreeNode 12 85 13 [1,4,0,7,9,3,10,11,0,6,2] [] [] t173859 = true := by
  dsimp only [t173859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195026_ok]
  decide +kernel
def t173858 : CertTree := (.branch false t195022 [(4,t195023),(6,t195024),(8,t195025)])
theorem t173858_ok : checkTreeNode 12 85 13 [1,4,7,10,0,3,0,9,0,6,2] [] [] t173858 = true := by
  dsimp only [t173858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195022_ok,t195023_ok,t195024_ok,t195025_ok]
  decide +kernel
def t173813 : CertTree := (.conflictDup 4 7 8 11)
theorem t173813_ok : checkTreeNode 12 85 13 [1,4,0,0,10,3,8,6,12,7,2] [] [] t173813 = true := by
  decide +kernel
def t173812 : CertTree := (.advance 4 6 t195010)
theorem t173812_ok : checkTreeNode 12 85 13 [1,4,0,12,10,3,8,6,0,7,2] [] [] t173812 = true := by
  dsimp only [t173812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195010_ok]
  decide +kernel
def t173811 : CertTree := (.conflictDup 0 3 5 8)
theorem t173811_ok : checkTreeNode 12 85 13 [1,4,12,0,10,3,8,6,0,7,2] [] [] t173811 = true := by
  decide +kernel
def t173810 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173810_ok : checkTreeNode 12 85 13 [1,4,0,0,10,3,8,6,0,7,2] [12] [] t173810 = true := by
  decide +kernel
def t173809 : CertTree := (.branch false t195007 [(2,t195008),(4,t195009)])
theorem t173809_ok : checkTreeNode 12 85 13 [1,4,0,10,0,3,8,6,12,7,2] [] [] t173809 = true := by
  dsimp only [t173809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195007_ok,t195008_ok,t195009_ok]
  decide +kernel
def t173808 : CertTree := (.branch false t195004 [(2,t195005),(8,t195006)])
theorem t173808_ok : checkTreeNode 12 85 13 [1,4,0,10,12,3,8,6,0,7,2] [] [] t173808 = true := by
  dsimp only [t173808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195004_ok,t195005_ok,t195006_ok]
  decide +kernel
def t173807 : CertTree := (.conflictDup 0 3 5 8)
theorem t173807_ok : checkTreeNode 12 85 13 [1,4,12,10,0,3,8,6,0,7,2] [] [] t173807 = true := by
  decide +kernel
def t173806 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t173806_ok : checkTreeNode 12 85 13 [1,4,0,10,0,3,8,6,0,7,2] [12] [] t173806 = true := by
  decide +kernel
def t173805 : CertTree := (.conflictDup 4 7 7 10)
theorem t173805_ok : checkTreeNode 12 85 13 [1,4,0,0,8,3,12,6,10,7,2] [] [] t173805 = true := by
  decide +kernel
def t173804 : CertTree := (.conflictDup 3 6 7 10)
theorem t173804_ok : checkTreeNode 12 85 13 [1,4,0,12,8,3,0,6,10,7,2] [] [] t173804 = true := by
  decide +kernel
def t173803 : CertTree := (.conflictDup 0 3 8 10)
theorem t173803_ok : checkTreeNode 12 85 13 [1,4,12,0,8,3,0,6,10,7,2] [] [] t173803 = true := by
  decide +kernel
def t173802 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t173802_ok : checkTreeNode 12 85 13 [1,4,0,0,8,3,0,6,10,7,2] [12] [] t173802 = true := by
  decide +kernel
def t173801 : CertTree := (.conflictDup 4 7 8 11)
theorem t173801_ok : checkTreeNode 12 85 13 [1,4,0,0,8,3,10,6,12,7,2] [] [] t173801 = true := by
  decide +kernel
def t173800 : CertTree := (.advance 5 7 t195003)
theorem t173800_ok : checkTreeNode 12 85 13 [1,4,0,12,8,3,10,6,0,7,2] [] [] t173800 = true := by
  dsimp only [t173800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195003_ok]
  decide +kernel
def t173799 : CertTree := (.conflictDup 1 3 6 8)
theorem t173799_ok : checkTreeNode 12 85 13 [1,4,12,0,8,3,10,6,0,7,2] [] [] t173799 = true := by
  decide +kernel
def t173798 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t173798_ok : checkTreeNode 12 85 13 [1,4,0,0,8,3,10,6,0,7,2] [12] [] t173798 = true := by
  decide +kernel
def t173797 : CertTree := (.conflictDup 3 6 8 11)
theorem t173797_ok : checkTreeNode 12 85 13 [1,4,0,10,8,3,0,6,12,7,2] [] [] t173797 = true := by
  decide +kernel
def t173796 : CertTree := (.conflictDup 3 5 6 8)
theorem t173796_ok : checkTreeNode 12 85 13 [1,4,0,10,8,3,12,6,0,7,2] [] [] t173796 = true := by
  decide +kernel
def t173795 : CertTree := (.branch false t195000 [(6,t195001),(8,t195002)])
theorem t173795_ok : checkTreeNode 12 85 13 [1,4,12,10,8,3,0,6,0,7,2] [] [] t173795 = true := by
  dsimp only [t173795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195000_ok,t195001_ok,t195002_ok]
  decide +kernel
def t173794 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t173794_ok : checkTreeNode 12 85 13 [1,4,0,10,8,3,0,6,0,7,2] [12] [] t173794 = true := by
  decide +kernel
def t173793 : CertTree := (.branch false t194997 [(3,t194998),(6,t194999)])
theorem t173793_ok : checkTreeNode 12 85 13 [1,4,10,0,8,3,0,6,12,7,2] [] [] t173793 = true := by
  dsimp only [t173793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194997_ok,t194998_ok,t194999_ok]
  decide +kernel
def t173792 : CertTree := (.conflictDup 0 3 5 7)
theorem t173792_ok : checkTreeNode 12 85 13 [1,4,10,0,8,3,12,6,0,7,2] [] [] t173792 = true := by
  decide +kernel
def t173791 : CertTree := (.branch false t194994 [(6,t194995),(8,t194996)])
theorem t173791_ok : checkTreeNode 12 85 13 [1,4,10,12,8,3,0,6,0,7,2] [] [] t173791 = true := by
  dsimp only [t173791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194994_ok,t194995_ok,t194996_ok]
  decide +kernel
def t173790 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t173790_ok : checkTreeNode 12 85 13 [1,4,10,0,8,3,0,6,0,7,2] [12] [] t173790 = true := by
  decide +kernel
def t173789 : CertTree := (.conflictDup 3 5 8 11)
theorem t173789_ok : checkTreeNode 12 85 13 [1,4,0,8,12,3,10,6,11,7,2] [] [] t173789 = true := by
  decide +kernel
def t173788 : CertTree := (.conflictDup 2 4 8 11)
theorem t173788_ok : checkTreeNode 12 85 13 [1,4,12,8,0,3,10,6,11,7,2] [] [] t173788 = true := by
  decide +kernel
def t173787 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t173787_ok : checkTreeNode 12 85 13 [1,4,0,8,0,3,10,6,11,7,2] [12] [] t173787 = true := by
  decide +kernel
def t173786 : CertTree := (.conflictDup 3 6 8 11)
theorem t173786_ok : checkTreeNode 12 85 13 [1,4,0,8,10,3,11,6,12,7,2] [] [] t173786 = true := by
  decide +kernel
def t173785 : CertTree := (.conflictDup 0 3 6 8)
theorem t173785_ok : checkTreeNode 12 85 13 [1,4,12,8,10,3,11,6,0,7,2] [] [] t173785 = true := by
  decide +kernel
def t173784 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t173784_ok : checkTreeNode 12 85 13 [1,4,0,8,10,3,11,6,0,7,2] [12] [] t173784 = true := by
  decide +kernel
def t173783 : CertTree := (.conflictDup 3 6 8 11)
theorem t173783_ok : checkTreeNode 12 85 13 [1,4,11,8,10,3,0,6,12,7,2] [] [] t173783 = true := by
  decide +kernel
def t173782 : CertTree := (.conflictDup 3 5 6 8)
theorem t173782_ok : checkTreeNode 12 85 13 [1,4,11,8,10,3,12,6,0,7,2] [] [] t173782 = true := by
  decide +kernel
def t173781 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t173781_ok : checkTreeNode 12 85 13 [1,4,11,8,10,3,0,6,0,7,2] [12] [] t173781 = true := by
  decide +kernel
def t173780 : CertTree := (.advance 0 3 t194993)
theorem t173780_ok : checkTreeNode 12 85 13 [1,4,8,10,0,3,11,6,0,7,2] [] [] t173780 = true := by
  dsimp only [t173780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194993_ok]
  decide +kernel
def t173779 : CertTree := (.advance 0 3 t194992)
theorem t173779_ok : checkTreeNode 12 85 13 [1,4,8,10,11,3,0,6,0,7,2] [] [] t173779 = true := by
  dsimp only [t173779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194992_ok]
  decide +kernel
def t139815 : CertTree := (.branch false t173882 [(2,t173883),(4,t173884)])
theorem t139815_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,11,10,9,6,2] [] [] t139815 = true := by
  dsimp only [t139815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173882_ok,t173883_ok,t173884_ok]
  decide +kernel
def t139814 : CertTree := (.branch false t173879 [(2,t173880),(6,t173881)])
theorem t139814_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,0,10,9,6,2] [] [] t139814 = true := by
  dsimp only [t139814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173879_ok,t173880_ok,t173881_ok]
  decide +kernel
def t139813 : CertTree := (.conflictDup 1 3 8 10)
theorem t139813_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,0,10,9,6,2] [] [] t139813 = true := by
  decide +kernel
def t139812 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139812_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,0,10,9,6,2] [11] [] t139812 = true := by
  decide +kernel
def t139811 : CertTree := (.branch false t173876 [(2,t173877),(4,t173878)])
theorem t139811_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,10,11,9,6,2] [] [] t139811 = true := by
  dsimp only [t139811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173876_ok,t173877_ok,t173878_ok]
  decide +kernel
def t139810 : CertTree := (.branch false t173873 [(2,t173874),(7,t173875)])
theorem t139810_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,10,0,9,6,2] [] [] t139810 = true := by
  dsimp only [t139810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173873_ok,t173874_ok,t173875_ok]
  decide +kernel
def t139809 : CertTree := (.conflictDup 1 3 8 10)
theorem t139809_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,10,0,9,6,2] [] [] t139809 = true := by
  decide +kernel
def t139808 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t139808_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,10,0,9,6,2] [11] [] t139808 = true := by
  decide +kernel
def t139807 : CertTree := (.branch false t173870 [(2,t173871),(4,t173872)])
theorem t139807_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,11,9,10,6,2] [] [] t139807 = true := by
  dsimp only [t139807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173870_ok,t173871_ok,t173872_ok]
  decide +kernel
def t139806 : CertTree := (.conflictDup 3 5 8 11)
theorem t139806_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,0,9,10,6,2] [] [] t139806 = true := by
  decide +kernel
def t139805 : CertTree := (.conflictDup 2 4 8 11)
theorem t139805_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,0,9,10,6,2] [] [] t139805 = true := by
  decide +kernel
def t139804 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139804_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,0,9,10,6,2] [11] [] t139804 = true := by
  decide +kernel
def t139803 : CertTree := (.conflictDup 6 8 8 11)
theorem t139803_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,10,9,11,6,2] [] [] t139803 = true := by
  decide +kernel
def t139802 : CertTree := (.branch false t173867 [(2,t173868),(8,t173869)])
theorem t139802_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,10,9,0,6,2] [] [] t139802 = true := by
  dsimp only [t139802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173867_ok,t173868_ok,t173869_ok]
  decide +kernel
def t139801 : CertTree := (.conflictDup 1 4 5 8)
theorem t139801_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,10,9,0,6,2] [] [] t139801 = true := by
  decide +kernel
def t139800 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t139800_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,10,9,0,6,2] [11] [] t139800 = true := by
  decide +kernel
def t139799 : CertTree := (.conflictDup 3 5 8 10)
theorem t139799_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,0,9,11,6,2] [] [] t139799 = true := by
  decide +kernel
def t139798 : CertTree := (.conflictDup 3 6 6 8)
theorem t139798_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,11,9,0,6,2] [] [] t139798 = true := by
  decide +kernel
def t139797 : CertTree := (.branch false t173864 [(6,t173865),(8,t173866)])
theorem t139797_ok : checkTreeNode 12 85 12 [1,4,11,7,10,3,0,9,0,6,2] [] [] t139797 = true := by
  dsimp only [t139797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173864_ok,t173865_ok,t173866_ok]
  decide +kernel
def t139796 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t139796_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,0,9,0,6,2] [11] [] t139796 = true := by
  decide +kernel
def t139795 : CertTree := (.conflictDup 2 4 8 10)
theorem t139795_ok : checkTreeNode 12 85 12 [1,4,10,7,0,3,0,9,11,6,2] [] [] t139795 = true := by
  decide +kernel
def t139794 : CertTree := (.conflictDup 1 3 5 7)
theorem t139794_ok : checkTreeNode 12 85 12 [1,4,10,7,0,3,11,9,0,6,2] [] [] t139794 = true := by
  decide +kernel
def t139793 : CertTree := (.conflictDup 1 3 4 6)
theorem t139793_ok : checkTreeNode 12 85 12 [1,4,10,7,11,3,0,9,0,6,2] [] [] t139793 = true := by
  decide +kernel
def t139792 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t139792_ok : checkTreeNode 12 85 12 [1,4,10,7,0,3,0,9,0,6,2] [11] [] t139792 = true := by
  decide +kernel
def t139791 : CertTree := (.advance 5 7 t173863)
theorem t139791_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,9,11,10,6,2] [] [] t139791 = true := by
  dsimp only [t139791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173863_ok]
  decide +kernel
def t139790 : CertTree := (.conflictDup 3 5 8 11)
theorem t139790_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,9,0,10,6,2] [] [] t139790 = true := by
  decide +kernel
def t139789 : CertTree := (.conflictDup 2 4 8 11)
theorem t139789_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,9,0,10,6,2] [] [] t139789 = true := by
  decide +kernel
def t139788 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t139788_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,9,0,10,6,2] [11] [] t139788 = true := by
  decide +kernel
def t139787 : CertTree := (.conflictDup 6 8 8 11)
theorem t139787_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,9,10,11,6,2] [] [] t139787 = true := by
  decide +kernel
def t139786 : CertTree := (.advance 5 7 t173862)
theorem t139786_ok : checkTreeNode 12 85 12 [1,4,0,7,11,3,9,10,0,6,2] [] [] t139786 = true := by
  dsimp only [t139786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173862_ok]
  decide +kernel
def t139785 : CertTree := (.conflictDup 1 4 5 8)
theorem t139785_ok : checkTreeNode 12 85 12 [1,4,11,7,0,3,9,10,0,6,2] [] [] t139785 = true := by
  decide +kernel
def t139784 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t139784_ok : checkTreeNode 12 85 12 [1,4,0,7,0,3,9,10,0,6,2] [11] [] t139784 = true := by
  decide +kernel
def t139783 : CertTree := (.conflictDup 3 5 8 10)
theorem t139783_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,9,0,11,6,2] [] [] t139783 = true := by
  decide +kernel
def t139782 : CertTree := (.conflictDup 3 6 6 8)
theorem t139782_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,9,11,0,6,2] [] [] t139782 = true := by
  decide +kernel
def t139781 : CertTree := (.conflictDup 1 4 4 7)
theorem t139781_ok : checkTreeNode 12 85 12 [1,4,11,7,10,3,9,0,0,6,2] [] [] t139781 = true := by
  decide +kernel
def t139780 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t139780_ok : checkTreeNode 12 85 12 [1,4,0,7,10,3,9,0,0,6,2] [11] [] t139780 = true := by
  decide +kernel
def t139779 : CertTree := (.conflictDup 2 4 8 10)
theorem t139779_ok : checkTreeNode 12 85 12 [1,4,10,7,0,3,9,0,11,6,2] [] [] t139779 = true := by
  decide +kernel
def t139778 : CertTree := (.advance 5 7 t173861)
theorem t139778_ok : checkTreeNode 12 85 12 [1,4,10,7,0,3,9,11,0,6,2] [] [] t139778 = true := by
  dsimp only [t139778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173861_ok]
  decide +kernel
def t139777 : CertTree := (.conflictDup 1 3 4 6)
theorem t139777_ok : checkTreeNode 12 85 12 [1,4,10,7,11,3,9,0,0,6,2] [] [] t139777 = true := by
  decide +kernel
def t139776 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t139776_ok : checkTreeNode 12 85 12 [1,4,10,7,0,3,9,0,0,6,2] [11] [] t139776 = true := by
  decide +kernel
def t139775 : CertTree := (.conflictDup 3 6 8 11)
theorem t139775_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,0,10,11,6,2] [] [] t139775 = true := by
  decide +kernel
def t139774 : CertTree := (.advance 4 6 t173860)
theorem t139774_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,11,10,0,6,2] [] [] t139774 = true := by
  dsimp only [t139774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173860_ok]
  decide +kernel
def t139773 : CertTree := (.conflictDup 0 3 3 5)
theorem t139773_ok : checkTreeNode 12 85 12 [1,4,11,7,9,3,0,10,0,6,2] [] [] t139773 = true := by
  decide +kernel
def t139772 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t139772_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,0,10,0,6,2] [11] [] t139772 = true := by
  decide +kernel
def t139771 : CertTree := (.conflictDup 3 6 8 11)
theorem t139771_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,10,0,11,6,2] [] [] t139771 = true := by
  decide +kernel
def t139770 : CertTree := (.advance 4 6 t173859)
theorem t139770_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,10,11,0,6,2] [] [] t139770 = true := by
  dsimp only [t139770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173859_ok]
  decide +kernel
def t139769 : CertTree := (.conflictDup 1 4 4 7)
theorem t139769_ok : checkTreeNode 12 85 12 [1,4,11,7,9,3,10,0,0,6,2] [] [] t139769 = true := by
  decide +kernel
def t139768 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t139768_ok : checkTreeNode 12 85 12 [1,4,0,7,9,3,10,0,0,6,2] [11] [] t139768 = true := by
  decide +kernel
def t139767 : CertTree := (.advance 0 3 t173858)
theorem t139767_ok : checkTreeNode 12 85 12 [1,4,7,10,0,3,0,9,0,6,2] [] [] t139767 = true := by
  dsimp only [t139767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173858_ok]
  decide +kernel
def t139712 : CertTree := (.conflictDup 6 8 8 11)
theorem t139712_ok : checkTreeNode 12 85 12 [1,4,0,0,10,3,11,6,8,7,2] [] [] t139712 = true := by
  decide +kernel
def t139711 : CertTree := (.conflictDup 3 5 7 10)
theorem t139711_ok : checkTreeNode 12 85 12 [1,4,0,11,10,3,0,6,8,7,2] [] [] t139711 = true := by
  decide +kernel
def t139710 : CertTree := (.conflictDup 1 3 8 10)
theorem t139710_ok : checkTreeNode 12 85 12 [1,4,11,0,10,3,0,6,8,7,2] [] [] t139710 = true := by
  decide +kernel
def t139709 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t139709_ok : checkTreeNode 12 85 12 [1,4,0,0,10,3,0,6,8,7,2] [11] [] t139709 = true := by
  decide +kernel
def t139708 : CertTree := (.conflictDup 6 8 8 11)
theorem t139708_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,11,6,8,7,2] [] [] t139708 = true := by
  decide +kernel
def t139707 : CertTree := (.conflictDup 3 5 7 10)
theorem t139707_ok : checkTreeNode 12 85 12 [1,4,0,10,11,3,0,6,8,7,2] [] [] t139707 = true := by
  decide +kernel
def t139706 : CertTree := (.conflictDup 1 3 8 10)
theorem t139706_ok : checkTreeNode 12 85 12 [1,4,11,10,0,3,0,6,8,7,2] [] [] t139706 = true := by
  decide +kernel
def t139705 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139705_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,0,6,8,7,2] [11] [] t139705 = true := by
  decide +kernel
def t139704 : CertTree := (.branch false t173810 [(2,t173811),(3,t173812),(8,t173813)])
theorem t139704_ok : checkTreeNode 12 85 12 [1,4,0,0,10,3,8,6,0,7,2] [] [] t139704 = true := by
  dsimp only [t139704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173810_ok,t173811_ok,t173812_ok,t173813_ok]
  decide +kernel
def t139703 : CertTree := (.branch false t173806 [(2,t173807),(4,t173808),(8,t173809)])
theorem t139703_ok : checkTreeNode 12 85 12 [1,4,0,10,0,3,8,6,0,7,2] [] [] t139703 = true := by
  dsimp only [t139703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173806_ok,t173807_ok,t173808_ok,t173809_ok]
  decide +kernel
def t139702 : CertTree := (.branch false t173802 [(2,t173803),(3,t173804),(6,t173805)])
theorem t139702_ok : checkTreeNode 12 85 12 [1,4,0,0,8,3,0,6,10,7,2] [] [] t139702 = true := by
  dsimp only [t139702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173802_ok,t173803_ok,t173804_ok,t173805_ok]
  decide +kernel
def t139701 : CertTree := (.branch false t173798 [(2,t173799),(3,t173800),(8,t173801)])
theorem t139701_ok : checkTreeNode 12 85 12 [1,4,0,0,8,3,10,6,0,7,2] [] [] t139701 = true := by
  dsimp only [t139701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173798_ok,t173799_ok,t173800_ok,t173801_ok]
  decide +kernel
def t139700 : CertTree := (.branch false t173794 [(2,t173795),(6,t173796),(8,t173797)])
theorem t139700_ok : checkTreeNode 12 85 12 [1,4,0,10,8,3,0,6,0,7,2] [] [] t139700 = true := by
  dsimp only [t139700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173794_ok,t173795_ok,t173796_ok,t173797_ok]
  decide +kernel
def t139699 : CertTree := (.branch false t173790 [(3,t173791),(6,t173792),(8,t173793)])
theorem t139699_ok : checkTreeNode 12 85 12 [1,4,10,0,8,3,0,6,0,7,2] [] [] t139699 = true := by
  dsimp only [t139699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173790_ok,t173791_ok,t173792_ok,t173793_ok]
  decide +kernel
def t139698 : CertTree := (.conflictDup 6 8 8 10)
theorem t139698_ok : checkTreeNode 12 85 12 [1,4,0,8,0,3,11,6,10,7,2] [] [] t139698 = true := by
  decide +kernel
def t139697 : CertTree := (.conflictDup 3 5 8 11)
theorem t139697_ok : checkTreeNode 12 85 12 [1,4,0,8,11,3,0,6,10,7,2] [] [] t139697 = true := by
  decide +kernel
def t139696 : CertTree := (.conflictDup 2 4 8 11)
theorem t139696_ok : checkTreeNode 12 85 12 [1,4,11,8,0,3,0,6,10,7,2] [] [] t139696 = true := by
  decide +kernel
def t139695 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t139695_ok : checkTreeNode 12 85 12 [1,4,0,8,0,3,0,6,10,7,2] [11] [] t139695 = true := by
  decide +kernel
def t139694 : CertTree := (.branch false t173787 [(2,t173788),(4,t173789)])
theorem t139694_ok : checkTreeNode 12 85 12 [1,4,0,8,0,3,10,6,11,7,2] [] [] t139694 = true := by
  dsimp only [t139694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173787_ok,t173788_ok,t173789_ok]
  decide +kernel
def t139693 : CertTree := (.conflictDup 3 5 5 8)
theorem t139693_ok : checkTreeNode 12 85 12 [1,4,0,8,11,3,10,6,0,7,2] [] [] t139693 = true := by
  decide +kernel
def t139692 : CertTree := (.conflictDup 0 3 6 8)
theorem t139692_ok : checkTreeNode 12 85 12 [1,4,11,8,0,3,10,6,0,7,2] [] [] t139692 = true := by
  decide +kernel
def t139691 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t139691_ok : checkTreeNode 12 85 12 [1,4,0,8,0,3,10,6,0,7,2] [11] [] t139691 = true := by
  decide +kernel
def t139690 : CertTree := (.conflictDup 3 5 8 10)
theorem t139690_ok : checkTreeNode 12 85 12 [1,4,0,8,10,3,0,6,11,7,2] [] [] t139690 = true := by
  decide +kernel
def t139689 : CertTree := (.branch false t173784 [(2,t173785),(8,t173786)])
theorem t139689_ok : checkTreeNode 12 85 12 [1,4,0,8,10,3,11,6,0,7,2] [] [] t139689 = true := by
  dsimp only [t139689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173784_ok,t173785_ok,t173786_ok]
  decide +kernel
def t139688 : CertTree := (.branch false t173781 [(6,t173782),(8,t173783)])
theorem t139688_ok : checkTreeNode 12 85 12 [1,4,11,8,10,3,0,6,0,7,2] [] [] t139688 = true := by
  dsimp only [t139688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173781_ok,t173782_ok,t173783_ok]
  decide +kernel
def t139687 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t139687_ok : checkTreeNode 12 85 12 [1,4,0,8,10,3,0,6,0,7,2] [11] [] t139687 = true := by
  decide +kernel
def t139686 : CertTree := (.conflictDup 2 4 8 10)
theorem t139686_ok : checkTreeNode 12 85 12 [1,4,10,8,0,3,0,6,11,7,2] [] [] t139686 = true := by
  decide +kernel
def t139685 : CertTree := (.conflictDup 1 3 5 7)
theorem t139685_ok : checkTreeNode 12 85 12 [1,4,10,8,0,3,11,6,0,7,2] [] [] t139685 = true := by
  decide +kernel
def t139684 : CertTree := (.conflictDup 1 3 4 6)
theorem t139684_ok : checkTreeNode 12 85 12 [1,4,10,8,11,3,0,6,0,7,2] [] [] t139684 = true := by
  decide +kernel
def t139683 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t139683_ok : checkTreeNode 12 85 12 [1,4,10,8,0,3,0,6,0,7,2] [11] [] t139683 = true := by
  decide +kernel
def t139682 : CertTree := (.conflictDup 6 8 8 10)
theorem t139682_ok : checkTreeNode 12 85 12 [1,4,8,0,0,3,11,6,10,7,2] [] [] t139682 = true := by
  decide +kernel
def t139681 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t139681_ok : checkTreeNode 12 85 12 [1,4,8,0,11,3,0,6,10,7,2] [] [] t139681 = true := by
  decide +kernel
def t139680 : CertTree := (.conflictDup 2 4 8 11)
theorem t139680_ok : checkTreeNode 12 85 12 [1,4,8,11,0,3,0,6,10,7,2] [] [] t139680 = true := by
  decide +kernel
def t139679 : CertTree := (.dual 48 [(2,p 0x1724e62278c41852082902),(1,p 0x1320e61e68a41842082102),(2,p 0x1120e61e68841842082102),(3,p 0x111ce61a2908),(1,p 0x1ce7162108)] [])
theorem t139679_ok : checkTreeNode 12 85 12 [1,4,8,0,0,3,0,6,10,7,2] [11] [] t139679 = true := by
  decide +kernel
def t139678 : CertTree := (.conflictDup 2 4 8 10)
theorem t139678_ok : checkTreeNode 12 85 12 [1,4,8,10,0,3,0,6,11,7,2] [] [] t139678 = true := by
  decide +kernel
def t139677 : CertTree := (.advance 1 3 t173780)
theorem t139677_ok : checkTreeNode 12 85 12 [1,4,8,10,0,3,11,6,0,7,2] [] [] t139677 = true := by
  dsimp only [t139677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173780_ok]
  decide +kernel
def t139676 : CertTree := (.advance 1 3 t173779)
theorem t139676_ok : checkTreeNode 12 85 12 [1,4,8,10,11,3,0,6,0,7,2] [] [] t139676 = true := by
  dsimp only [t139676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173779_ok]
  decide +kernel
def t139675 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t139675_ok : checkTreeNode 12 85 12 [1,4,8,10,0,3,0,6,0,7,2] [11] [] t139675 = true := by
  decide +kernel
def t101018 : CertTree := (.branch false t139812 [(2,t139813),(4,t139814),(6,t139815)])
theorem t101018_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,0,10,9,6,2] [] [] t101018 = true := by
  dsimp only [t101018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139812_ok,t139813_ok,t139814_ok,t139815_ok]
  decide +kernel
def t101017 : CertTree := (.branch false t139808 [(2,t139809),(4,t139810),(7,t139811)])
theorem t101017_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,10,0,9,6,2] [] [] t101017 = true := by
  dsimp only [t101017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139808_ok,t139809_ok,t139810_ok,t139811_ok]
  decide +kernel
def t101016 : CertTree := (.conflictDup 3 5 8 11)
theorem t101016_ok : checkTreeNode 12 85 11 [1,4,0,7,10,3,0,0,9,6,2] [] [] t101016 = true := by
  decide +kernel
def t101015 : CertTree := (.conflictDup 2 4 8 11)
theorem t101015_ok : checkTreeNode 12 85 11 [1,4,10,7,0,3,0,0,9,6,2] [] [] t101015 = true := by
  decide +kernel
def t101014 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t101014_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,0,0,9,6,2] [10] [] t101014 = true := by
  decide +kernel
def t101013 : CertTree := (.branch false t139804 [(2,t139805),(4,t139806),(6,t139807)])
theorem t101013_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,0,9,10,6,2] [] [] t101013 = true := by
  dsimp only [t101013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139804_ok,t139805_ok,t139806_ok,t139807_ok]
  decide +kernel
def t101012 : CertTree := (.branch false t139800 [(2,t139801),(4,t139802),(8,t139803)])
theorem t101012_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,10,9,0,6,2] [] [] t101012 = true := by
  dsimp only [t101012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139800_ok,t139801_ok,t139802_ok,t139803_ok]
  decide +kernel
def t101011 : CertTree := (.branch false t139796 [(2,t139797),(6,t139798),(8,t139799)])
theorem t101011_ok : checkTreeNode 12 85 11 [1,4,0,7,10,3,0,9,0,6,2] [] [] t101011 = true := by
  dsimp only [t101011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139796_ok,t139797_ok,t139798_ok,t139799_ok]
  decide +kernel
def t101010 : CertTree := (.branch false t139792 [(4,t139793),(6,t139794),(8,t139795)])
theorem t101010_ok : checkTreeNode 12 85 11 [1,4,10,7,0,3,0,9,0,6,2] [] [] t101010 = true := by
  dsimp only [t101010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139792_ok,t139793_ok,t139794_ok,t139795_ok]
  decide +kernel
def t101009 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t101009_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,0,9,0,6,2] [10] [] t101009 = true := by
  decide +kernel
def t101008 : CertTree := (.branch false t139788 [(2,t139789),(4,t139790),(7,t139791)])
theorem t101008_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,9,0,10,6,2] [] [] t101008 = true := by
  dsimp only [t101008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139788_ok,t139789_ok,t139790_ok,t139791_ok]
  decide +kernel
def t101007 : CertTree := (.branch false t139784 [(2,t139785),(4,t139786),(8,t139787)])
theorem t101007_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,9,10,0,6,2] [] [] t101007 = true := by
  dsimp only [t101007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139784_ok,t139785_ok,t139786_ok,t139787_ok]
  decide +kernel
def t101006 : CertTree := (.branch false t139780 [(2,t139781),(7,t139782),(8,t139783)])
theorem t101006_ok : checkTreeNode 12 85 11 [1,4,0,7,10,3,9,0,0,6,2] [] [] t101006 = true := by
  dsimp only [t101006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139780_ok,t139781_ok,t139782_ok,t139783_ok]
  decide +kernel
def t101005 : CertTree := (.branch false t139776 [(4,t139777),(7,t139778),(8,t139779)])
theorem t101005_ok : checkTreeNode 12 85 11 [1,4,10,7,0,3,9,0,0,6,2] [] [] t101005 = true := by
  dsimp only [t101005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139776_ok,t139777_ok,t139778_ok,t139779_ok]
  decide +kernel
def t101004 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t101004_ok : checkTreeNode 12 85 11 [1,4,0,7,0,3,9,0,0,6,2] [10] [] t101004 = true := by
  decide +kernel
def t101003 : CertTree := (.conflictDup 3 5 8 10)
theorem t101003_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,0,0,10,6,2] [] [] t101003 = true := by
  decide +kernel
def t101002 : CertTree := (.branch false t139772 [(2,t139773),(6,t139774),(8,t139775)])
theorem t101002_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,0,10,0,6,2] [] [] t101002 = true := by
  dsimp only [t101002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139772_ok,t139773_ok,t139774_ok,t139775_ok]
  decide +kernel
def t101001 : CertTree := (.branch false t139768 [(2,t139769),(7,t139770),(8,t139771)])
theorem t101001_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,10,0,0,6,2] [] [] t101001 = true := by
  dsimp only [t101001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139768_ok,t139769_ok,t139770_ok,t139771_ok]
  decide +kernel
def t101000 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t101000_ok : checkTreeNode 12 85 11 [1,4,10,7,9,3,0,0,0,6,2] [] [] t101000 = true := by
  decide +kernel
def t100999 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t100999_ok : checkTreeNode 12 85 11 [1,4,0,7,9,3,0,0,0,6,2] [10] [] t100999 = true := by
  decide +kernel
def t100998 : CertTree := (.dual 2 [(1,p 0x3c73986922106)] [])
theorem t100998_ok : checkTreeNode 12 85 11 [1,4,7,0,0,3,0,9,10,6,2] [] [] t100998 = true := by
  decide +kernel
def t100997 : CertTree := (.dual 8 [(1,p 0x5c94a06922106),(2,p 0x94a46922106),(2,p 0x2529162108)] [])
theorem t100997_ok : checkTreeNode 12 85 11 [1,4,7,0,0,3,10,9,0,6,2] [] [] t100997 = true := by
  decide +kernel
def t100996 : CertTree := (.dual 10000 [(3333,p 0x52523c73982108),(3334,p 0x12948739c2108),(3333,p 0x2108)] [])
theorem t100996_ok : checkTreeNode 12 85 11 [1,4,7,0,10,3,0,9,0,6,2] [] [] t100996 = true := by
  decide +kernel
def t100995 : CertTree := (.advance 1 3 t139767)
theorem t100995_ok : checkTreeNode 12 85 11 [1,4,7,10,0,3,0,9,0,6,2] [] [] t100995 = true := by
  dsimp only [t100995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139767_ok]
  decide +kernel
def t100994 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t100994_ok : checkTreeNode 12 85 11 [1,4,7,0,0,3,0,9,0,6,2] [10] [] t100994 = true := by
  decide +kernel
def t100930 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t100930_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,10,6,8,7,2] [] [] t100930 = true := by
  decide +kernel
def t100929 : CertTree := (.branch false t139709 [(2,t139710),(3,t139711),(6,t139712)])
theorem t100929_ok : checkTreeNode 12 85 11 [1,4,0,0,10,3,0,6,8,7,2] [] [] t100929 = true := by
  dsimp only [t100929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139709_ok,t139710_ok,t139711_ok,t139712_ok]
  decide +kernel
def t100928 : CertTree := (.branch false t139705 [(2,t139706),(4,t139707),(6,t139708)])
theorem t100928_ok : checkTreeNode 12 85 11 [1,4,0,10,0,3,0,6,8,7,2] [] [] t100928 = true := by
  dsimp only [t100928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139705_ok,t139706_ok,t139707_ok,t139708_ok]
  decide +kernel
def t100927 : CertTree := (.conflictDup 0 3 8 10)
theorem t100927_ok : checkTreeNode 12 85 11 [1,4,10,0,0,3,0,6,8,7,2] [] [] t100927 = true := by
  decide +kernel
def t100926 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t100926_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,0,6,8,7,2] [10] [] t100926 = true := by
  decide +kernel
def t100925 : CertTree := (.conflictDup 5 8 8 10)
theorem t100925_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,8,6,10,7,2] [] [] t100925 = true := by
  decide +kernel
def t100924 : CertTree := (.advance 5 7 t139704)
theorem t100924_ok : checkTreeNode 12 85 11 [1,4,0,0,10,3,8,6,0,7,2] [] [] t100924 = true := by
  dsimp only [t100924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139704_ok]
  decide +kernel
def t100923 : CertTree := (.advance 5 7 t139703)
theorem t100923_ok : checkTreeNode 12 85 11 [1,4,0,10,0,3,8,6,0,7,2] [] [] t100923 = true := by
  dsimp only [t100923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139703_ok]
  decide +kernel
def t100922 : CertTree := (.conflictDup 1 3 6 8)
theorem t100922_ok : checkTreeNode 12 85 11 [1,4,10,0,0,3,8,6,0,7,2] [] [] t100922 = true := by
  decide +kernel
def t100921 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t100921_ok : checkTreeNode 12 85 11 [1,4,0,0,0,3,8,6,0,7,2] [10] [] t100921 = true := by
  decide +kernel
def t100920 : CertTree := (.advance 4 6 t139702)
theorem t100920_ok : checkTreeNode 12 85 11 [1,4,0,0,8,3,0,6,10,7,2] [] [] t100920 = true := by
  dsimp only [t100920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139702_ok]
  decide +kernel
def t100919 : CertTree := (.advance 4 6 t139701)
theorem t100919_ok : checkTreeNode 12 85 11 [1,4,0,0,8,3,10,6,0,7,2] [] [] t100919 = true := by
  dsimp only [t100919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139701_ok]
  decide +kernel
def t100918 : CertTree := (.advance 4 6 t139700)
theorem t100918_ok : checkTreeNode 12 85 11 [1,4,0,10,8,3,0,6,0,7,2] [] [] t100918 = true := by
  dsimp only [t100918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139700_ok]
  decide +kernel
def t100917 : CertTree := (.advance 4 6 t139699)
theorem t100917_ok : checkTreeNode 12 85 11 [1,4,10,0,8,3,0,6,0,7,2] [] [] t100917 = true := by
  dsimp only [t100917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139699_ok]
  decide +kernel
def t100916 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t100916_ok : checkTreeNode 12 85 11 [1,4,0,0,8,3,0,6,0,7,2] [10] [] t100916 = true := by
  decide +kernel
def t100915 : CertTree := (.branch false t139695 [(2,t139696),(4,t139697),(6,t139698)])
theorem t100915_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,0,6,10,7,2] [] [] t100915 = true := by
  dsimp only [t100915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139695_ok,t139696_ok,t139697_ok,t139698_ok]
  decide +kernel
def t100914 : CertTree := (.branch false t139691 [(2,t139692),(4,t139693),(8,t139694)])
theorem t100914_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,10,6,0,7,2] [] [] t100914 = true := by
  dsimp only [t100914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139691_ok,t139692_ok,t139693_ok,t139694_ok]
  decide +kernel
def t100913 : CertTree := (.branch false t139687 [(2,t139688),(6,t139689),(8,t139690)])
theorem t100913_ok : checkTreeNode 12 85 11 [1,4,0,8,10,3,0,6,0,7,2] [] [] t100913 = true := by
  dsimp only [t100913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139687_ok,t139688_ok,t139689_ok,t139690_ok]
  decide +kernel
def t100912 : CertTree := (.branch false t139683 [(4,t139684),(6,t139685),(8,t139686)])
theorem t100912_ok : checkTreeNode 12 85 11 [1,4,10,8,0,3,0,6,0,7,2] [] [] t100912 = true := by
  dsimp only [t100912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139683_ok,t139684_ok,t139685_ok,t139686_ok]
  decide +kernel
def t100911 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t100911_ok : checkTreeNode 12 85 11 [1,4,0,8,0,3,0,6,0,7,2] [10] [] t100911 = true := by
  decide +kernel
def t100910 : CertTree := (.branch false t139679 [(3,t139680),(4,t139681),(6,t139682)])
theorem t100910_ok : checkTreeNode 12 85 11 [1,4,8,0,0,3,0,6,10,7,2] [] [] t100910 = true := by
  dsimp only [t100910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139679_ok,t139680_ok,t139681_ok,t139682_ok]
  decide +kernel
def t100909 : CertTree := (.conflictDup 0 3 5 7)
theorem t100909_ok : checkTreeNode 12 85 11 [1,4,8,0,0,3,10,6,0,7,2] [] [] t100909 = true := by
  decide +kernel
def t100908 : CertTree := (.conflictDup 0 3 4 6)
theorem t100908_ok : checkTreeNode 12 85 11 [1,4,8,0,10,3,0,6,0,7,2] [] [] t100908 = true := by
  decide +kernel
def t100907 : CertTree := (.branch false t139675 [(4,t139676),(6,t139677),(8,t139678)])
theorem t100907_ok : checkTreeNode 12 85 11 [1,4,8,10,0,3,0,6,0,7,2] [] [] t100907 = true := by
  dsimp only [t100907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139675_ok,t139676_ok,t139677_ok,t139678_ok]
  decide +kernel
def t100906 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t100906_ok : checkTreeNode 12 85 11 [1,4,8,0,0,3,0,6,0,7,2] [10] [] t100906 = true := by
  decide +kernel
def t63085 : CertTree := (.branch false t101014 [(2,t101015),(4,t101016),(6,t101017),(7,t101018)])
theorem t63085_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,0,0,9,6,2] [] [] t63085 = true := by
  dsimp only [t63085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101014_ok,t101015_ok,t101016_ok,t101017_ok,t101018_ok]
  decide +kernel
def t63084 : CertTree := (.branch false t101009 [(2,t101010),(4,t101011),(6,t101012),(8,t101013)])
theorem t63084_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,0,9,0,6,2] [] [] t63084 = true := by
  dsimp only [t63084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101009_ok,t101010_ok,t101011_ok,t101012_ok,t101013_ok]
  decide +kernel
def t63083 : CertTree := (.branch false t101004 [(2,t101005),(4,t101006),(7,t101007),(8,t101008)])
theorem t63083_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,9,0,0,6,2] [] [] t63083 = true := by
  dsimp only [t63083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101004_ok,t101005_ok,t101006_ok,t101007_ok,t101008_ok]
  decide +kernel
def t63082 : CertTree := (.branch false t100999 [(2,t101000),(6,t101001),(7,t101002),(8,t101003)])
theorem t63082_ok : checkTreeNode 12 85 10 [1,4,0,7,9,3,0,0,0,6,2] [] [] t63082 = true := by
  dsimp only [t63082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100999_ok,t101000_ok,t101001_ok,t101002_ok,t101003_ok]
  decide +kernel
def t63081 : CertTree := (.dual 4 [(1,p 0x174d120e61a3148)] [])
theorem t63081_ok : checkTreeNode 12 85 10 [1,4,9,7,0,3,0,0,0,6,2] [] [] t63081 = true := by
  decide +kernel
def t63080 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t63080_ok : checkTreeNode 12 85 10 [1,4,0,7,0,3,0,0,0,6,2] [9] [] t63080 = true := by
  decide +kernel
def t63079 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t63079_ok : checkTreeNode 12 85 10 [1,4,7,0,0,3,0,0,9,6,2] [] [] t63079 = true := by
  decide +kernel
def t63078 : CertTree := (.branch false t100994 [(3,t100995),(4,t100996),(6,t100997),(8,t100998)])
theorem t63078_ok : checkTreeNode 12 85 10 [1,4,7,0,0,3,0,9,0,6,2] [] [] t63078 = true := by
  dsimp only [t63078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100994_ok,t100995_ok,t100996_ok,t100997_ok,t100998_ok]
  decide +kernel
def t63077 : CertTree := (.conflictDup 0 3 5 7)
theorem t63077_ok : checkTreeNode 12 85 10 [1,4,7,0,0,3,9,0,0,6,2] [] [] t63077 = true := by
  decide +kernel
def t63076 : CertTree := (.conflictDup 0 3 4 6)
theorem t63076_ok : checkTreeNode 12 85 10 [1,4,7,0,9,3,0,0,0,6,2] [] [] t63076 = true := by
  decide +kernel
def t63075 : CertTree := (.dual 5 [(1,p 0x174d11ce61a2948),(1,p 0x4d13c7398314a)] [])
theorem t63075_ok : checkTreeNode 12 85 10 [1,4,7,9,0,3,0,0,0,6,2] [] [] t63075 = true := by
  decide +kernel
def t63074 : CertTree := (.dual 48 [(2,p 0x175d724e62278c41852082902),(1,p 0x175d320e61e68a41842082102),(2,p 0x175d120e61e68841842082102),(3,p 0x174511ce61a2908),(1,p 0x111ce7162108)] [])
theorem t63074_ok : checkTreeNode 12 85 10 [1,4,7,0,0,3,0,0,0,6,2] [9] [] t63074 = true := by
  decide +kernel
def t62994 : CertTree := (.branch false t100926 [(2,t100927),(3,t100928),(4,t100929),(6,t100930)])
theorem t62994_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,0,6,8,7,2] [] [] t62994 = true := by
  dsimp only [t62994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100926_ok,t100927_ok,t100928_ok,t100929_ok,t100930_ok]
  decide +kernel
def t62993 : CertTree := (.branch false t100921 [(2,t100922),(3,t100923),(4,t100924),(8,t100925)])
theorem t62993_ok : checkTreeNode 12 85 10 [1,4,0,0,0,3,8,6,0,7,2] [] [] t62993 = true := by
  dsimp only [t62993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100921_ok,t100922_ok,t100923_ok,t100924_ok,t100925_ok]
  decide +kernel
def t62992 : CertTree := (.branch false t100916 [(2,t100917),(3,t100918),(6,t100919),(8,t100920)])
theorem t62992_ok : checkTreeNode 12 85 10 [1,4,0,0,8,3,0,6,0,7,2] [] [] t62992 = true := by
  dsimp only [t62992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100916_ok,t100917_ok,t100918_ok,t100919_ok,t100920_ok]
  decide +kernel
def t62991 : CertTree := (.branch false t100911 [(2,t100912),(4,t100913),(6,t100914),(8,t100915)])
theorem t62991_ok : checkTreeNode 12 85 10 [1,4,0,8,0,3,0,6,0,7,2] [] [] t62991 = true := by
  dsimp only [t62991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100911_ok,t100912_ok,t100913_ok,t100914_ok,t100915_ok]
  decide +kernel
def t62990 : CertTree := (.branch false t100906 [(3,t100907),(4,t100908),(6,t100909),(8,t100910)])
theorem t62990_ok : checkTreeNode 12 85 10 [1,4,8,0,0,3,0,6,0,7,2] [] [] t62990 = true := by
  dsimp only [t62990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t100906_ok,t100907_ok,t100908_ok,t100909_ok,t100910_ok]
  decide +kernel
def t33660 : CertTree := (.branch false t63080 [(2,t63081),(4,t63082),(6,t63083),(7,t63084),(8,t63085)])
theorem t33660_ok : checkTreeNode 12 85 9 [1,4,0,7,0,3,0,0,0,6,2] [] [] t33660 = true := by
  dsimp only [t33660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63080_ok,t63081_ok,t63082_ok,t63083_ok,t63084_ok,t63085_ok]
  decide +kernel
def t33659 : CertTree := (.branch false t63074 [(3,t63075),(4,t63076),(6,t63077),(7,t63078),(8,t63079)])
theorem t33659_ok : checkTreeNode 12 85 9 [1,4,7,0,0,3,0,0,0,6,2] [] [] t33659 = true := by
  dsimp only [t33659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63074_ok,t63075_ok,t63076_ok,t63077_ok,t63078_ok,t63079_ok]
  decide +kernel
def t33622 : CertTree := (.advance 9 11 t62994)
theorem t33622_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,0,6,8,7,2] [] [] t33622 = true := by
  dsimp only [t33622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62994_ok]
  decide +kernel
def t33621 : CertTree := (.advance 9 11 t62993)
theorem t33621_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,8,6,0,7,2] [] [] t33621 = true := by
  dsimp only [t33621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62993_ok]
  decide +kernel
def t33620 : CertTree := (.advance 9 11 t62992)
theorem t33620_ok : checkTreeNode 12 85 9 [1,4,0,0,8,3,0,6,0,7,2] [] [] t33620 = true := by
  dsimp only [t33620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62992_ok]
  decide +kernel
def t33619 : CertTree := (.advance 9 11 t62991)
theorem t33619_ok : checkTreeNode 12 85 9 [1,4,0,8,0,3,0,6,0,7,2] [] [] t33619 = true := by
  dsimp only [t33619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62991_ok]
  decide +kernel
def t33618 : CertTree := (.advance 9 11 t62990)
theorem t33618_ok : checkTreeNode 12 85 9 [1,4,8,0,0,3,0,6,0,7,2] [] [] t33618 = true := by
  dsimp only [t33618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t62990_ok]
  decide +kernel
def t33617 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t33617_ok : checkTreeNode 12 85 9 [1,4,0,0,0,3,0,6,0,7,2] [8] [] t33617 = true := by
  decide +kernel
def t16881 : CertTree := (.advance 9 11 t33660)
theorem t16881_ok : checkTreeNode 12 85 8 [1,4,0,7,0,3,0,0,0,6,2] [] [] t16881 = true := by
  dsimp only [t16881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33660_ok]
  decide +kernel
def t16880 : CertTree := (.advance 9 11 t33659)
theorem t16880_ok : checkTreeNode 12 85 8 [1,4,7,0,0,3,0,0,0,6,2] [] [] t16880 = true := by
  dsimp only [t16880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33659_ok]
  decide +kernel
def t16879 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t16879_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,0,0,6,2] [7] [] t16879 = true := by
  decide +kernel
def t16871 : CertTree := (.branch false t33617 [(2,t33618),(3,t33619),(4,t33620),(6,t33621),(8,t33622)])
theorem t16871_ok : checkTreeNode 12 85 8 [1,4,0,0,0,3,0,6,0,7,2] [] [] t16871 = true := by
  dsimp only [t16871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33617_ok,t33618_ok,t33619_ok,t33620_ok,t33621_ok,t33622_ok]
  decide +kernel
end Pure12L85
