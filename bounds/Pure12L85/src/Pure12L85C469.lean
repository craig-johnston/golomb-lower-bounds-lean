import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t158955 : CertTree := (.conflictDup 5 7 8 11)
theorem t158955_ok : checkTreeNode 12 85 13 [1,2,0,9,10,5,12,8,6,7,4] [] [] t158955 = true := by
  decide +kernel
def t158954 : CertTree := (.conflictDup 2 4 7 10)
theorem t158954_ok : checkTreeNode 12 85 13 [1,2,12,9,10,5,0,8,6,7,4] [] [] t158954 = true := by
  decide +kernel
def t158953 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158953_ok : checkTreeNode 12 85 13 [1,2,0,9,10,5,0,8,6,7,4] [12] [] t158953 = true := by
  decide +kernel
def t158952 : CertTree := (.conflictDup 3 5 7 9)
theorem t158952_ok : checkTreeNode 12 85 13 [1,2,0,8,10,5,9,12,6,7,4] [] [] t158952 = true := by
  decide +kernel
def t158951 : CertTree := (.conflictDup 1 3 5 7)
theorem t158951_ok : checkTreeNode 12 85 13 [1,2,12,8,10,5,9,0,6,7,4] [] [] t158951 = true := by
  decide +kernel
def t158950 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158950_ok : checkTreeNode 12 85 13 [1,2,0,8,10,5,9,0,6,7,4] [12] [] t158950 = true := by
  decide +kernel
def t158949 : CertTree := (.conflictDup 4 6 9 11)
theorem t158949_ok : checkTreeNode 12 85 13 [1,2,7,0,11,5,0,8,6,12,4] [] [] t158949 = true := by
  decide +kernel
def t158948 : CertTree := (.dual 8 [(1,p 0xb96a48b52068a41842082102),(1,p 0xb5282108)] [])
theorem t158948_ok : checkTreeNode 12 85 13 [1,2,7,0,11,5,12,8,6,0,4] [] [] t158948 = true := by
  decide +kernel
def t158947 : CertTree := (.dual 10002 [(357,p 0x5cb5245a905c939841ca),(1072,p 0x5cb5245a904c839839ca),(714,p 0x5294)] [])
theorem t158947_ok : checkTreeNode 12 85 13 [1,2,7,12,11,5,0,8,6,0,4] [] [] t158947 = true := by
  decide +kernel
def t158946 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t158946_ok : checkTreeNode 12 85 13 [1,2,7,0,11,5,0,8,6,0,4] [12] [] t158946 = true := by
  decide +kernel
def t119804 : CertTree := (.branch false t158953 [(2,t158954),(6,t158955)])
theorem t119804_ok : checkTreeNode 12 85 12 [1,2,0,9,10,5,0,8,6,7,4] [] [] t119804 = true := by
  dsimp only [t119804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158953_ok,t158954_ok,t158955_ok]
  decide +kernel
def t119803 : CertTree := (.branch false t158950 [(2,t158951),(7,t158952)])
theorem t119803_ok : checkTreeNode 12 85 12 [1,2,0,8,10,5,9,0,6,7,4] [] [] t119803 = true := by
  dsimp only [t119803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158950_ok,t158951_ok,t158952_ok]
  decide +kernel
def t119802 : CertTree := (.conflictDup 6 8 8 11)
theorem t119802_ok : checkTreeNode 12 85 12 [1,2,0,9,10,5,11,7,6,8,4] [] [] t119802 = true := by
  decide +kernel
def t119801 : CertTree := (.conflictDup 0 3 8 10)
theorem t119801_ok : checkTreeNode 12 85 12 [1,2,11,9,10,5,0,7,6,8,4] [] [] t119801 = true := by
  decide +kernel
def t119800 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119800_ok : checkTreeNode 12 85 12 [1,2,0,9,10,5,0,7,6,8,4] [11] [] t119800 = true := by
  decide +kernel
def t119799 : CertTree := (.conflictDup 6 8 8 11)
theorem t119799_ok : checkTreeNode 12 85 12 [1,2,0,10,7,5,11,8,6,9,4] [] [] t119799 = true := by
  decide +kernel
def t119798 : CertTree := (.conflictDup 1 3 9 11)
theorem t119798_ok : checkTreeNode 12 85 12 [1,2,11,10,7,5,0,8,6,9,4] [] [] t119798 = true := by
  decide +kernel
def t119797 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119797_ok : checkTreeNode 12 85 12 [1,2,0,10,7,5,0,8,6,9,4] [11] [] t119797 = true := by
  decide +kernel
def t119796 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t119796_ok : checkTreeNode 12 85 12 [1,2,7,0,0,5,0,8,6,11,4] [] [] t119796 = true := by
  decide +kernel
def t119795 : CertTree := (.dual 8 [(1,p 0x2e5a922d481e68a41842082102),(1,p 0x2d4a162108)] [])
theorem t119795_ok : checkTreeNode 12 85 12 [1,2,7,0,0,5,11,8,6,0,4] [] [] t119795 = true := by
  decide +kernel
def t119794 : CertTree := (.branch false t158946 [(3,t158947),(6,t158948),(9,t158949)])
theorem t119794_ok : checkTreeNode 12 85 12 [1,2,7,0,11,5,0,8,6,0,4] [] [] t119794 = true := by
  dsimp only [t119794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158946_ok,t158947_ok,t158948_ok,t158949_ok]
  decide +kernel
def t119793 : CertTree := (.dual 10000 [(64,p 0xb96a48b520990730f18a40c51852882942),(1019,p 0x2e5a922d482641cc3c62902946),(63,p 0x172d492641cc3c62902946),(128,p 0xb96a49120e61e2948),(382,p 0xb96a4911ce61a2948),(382,p 0x16a50739c314a),(64,p 0x14a50739c314a),(382,p 0x14a50739c294a)] [])
theorem t119793_ok : checkTreeNode 12 85 12 [1,2,7,11,0,5,0,8,6,0,4] [] [] t119793 = true := by
  decide +kernel
def t119792 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t119792_ok : checkTreeNode 12 85 12 [1,2,7,0,0,5,0,8,6,0,4] [11] [] t119792 = true := by
  decide +kernel
def t82354 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t82354_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,10,8,6,7,4] [] [] t82354 = true := by
  decide +kernel
def t82353 : CertTree := (.advance 9 11 t119804)
theorem t82353_ok : checkTreeNode 12 85 11 [1,2,0,9,10,5,0,8,6,7,4] [] [] t82353 = true := by
  dsimp only [t82353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119804_ok]
  decide +kernel
def t82352 : CertTree := (.conflictDup 0 3 8 10)
theorem t82352_ok : checkTreeNode 12 85 11 [1,2,10,9,0,5,0,8,6,7,4] [] [] t82352 = true := by
  decide +kernel
def t82351 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82351_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,0,8,6,7,4] [10] [] t82351 = true := by
  decide +kernel
def t82350 : CertTree := (.conflictDup 5 7 7 9)
theorem t82350_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,10,9,6,7,4] [] [] t82350 = true := by
  decide +kernel
def t82349 : CertTree := (.conflictDup 4 6 7 9)
theorem t82349_ok : checkTreeNode 12 85 11 [1,2,0,8,10,5,0,9,6,7,4] [] [] t82349 = true := by
  decide +kernel
def t82348 : CertTree := (.conflictDup 0 3 8 10)
theorem t82348_ok : checkTreeNode 12 85 11 [1,2,10,8,0,5,0,9,6,7,4] [] [] t82348 = true := by
  decide +kernel
def t82347 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82347_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,0,9,6,7,4] [10] [] t82347 = true := by
  decide +kernel
def t82346 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t82346_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,9,10,6,7,4] [] [] t82346 = true := by
  decide +kernel
def t82345 : CertTree := (.advance 9 11 t119803)
theorem t82345_ok : checkTreeNode 12 85 11 [1,2,0,8,10,5,9,0,6,7,4] [] [] t82345 = true := by
  dsimp only [t82345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119803_ok]
  decide +kernel
def t82344 : CertTree := (.conflictDup 0 3 8 10)
theorem t82344_ok : checkTreeNode 12 85 11 [1,2,10,8,0,5,9,0,6,7,4] [] [] t82344 = true := by
  decide +kernel
def t82343 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82343_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,9,0,6,7,4] [10] [] t82343 = true := by
  decide +kernel
def t82342 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t82342_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,10,7,6,8,4] [] [] t82342 = true := by
  decide +kernel
def t82341 : CertTree := (.branch false t119800 [(2,t119801),(6,t119802)])
theorem t82341_ok : checkTreeNode 12 85 11 [1,2,0,9,10,5,0,7,6,8,4] [] [] t82341 = true := by
  dsimp only [t82341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119800_ok,t119801_ok,t119802_ok]
  decide +kernel
def t82340 : CertTree := (.conflictDup 1 3 9 11)
theorem t82340_ok : checkTreeNode 12 85 11 [1,2,10,9,0,5,0,7,6,8,4] [] [] t82340 = true := by
  decide +kernel
def t82339 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82339_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,0,7,6,8,4] [10] [] t82339 = true := by
  decide +kernel
def t82338 : CertTree := (.conflictDup 4 6 9 11)
theorem t82338_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,0,7,6,10,4] [] [] t82338 = true := by
  decide +kernel
def t82337 : CertTree := (.conflictDup 3 5 6 8)
theorem t82337_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,10,7,6,0,4] [] [] t82337 = true := by
  decide +kernel
def t82336 : CertTree := (.conflictDup 0 3 7 9)
theorem t82336_ok : checkTreeNode 12 85 11 [1,2,10,8,9,5,0,7,6,0,4] [] [] t82336 = true := by
  decide +kernel
def t82335 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82335_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,0,7,6,0,4] [10] [] t82335 = true := by
  decide +kernel
def t82334 : CertTree := (.conflictDup 4 7 8 11)
theorem t82334_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,7,0,6,10,4] [] [] t82334 = true := by
  decide +kernel
def t82333 : CertTree := (.conflictDup 3 5 6 8)
theorem t82333_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,7,10,6,0,4] [] [] t82333 = true := by
  decide +kernel
def t82332 : CertTree := (.conflictDup 1 3 5 7)
theorem t82332_ok : checkTreeNode 12 85 11 [1,2,10,9,8,5,7,0,6,0,4] [] [] t82332 = true := by
  decide +kernel
def t82331 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82331_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,7,0,6,0,4] [10] [] t82331 = true := by
  decide +kernel
def t82330 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t82330_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,7,10,6,9,4] [] [] t82330 = true := by
  decide +kernel
def t82329 : CertTree := (.conflictDup 4 6 8 10)
theorem t82329_ok : checkTreeNode 12 85 11 [1,2,0,8,10,5,7,0,6,9,4] [] [] t82329 = true := by
  decide +kernel
def t82328 : CertTree := (.conflictDup 0 3 9 11)
theorem t82328_ok : checkTreeNode 12 85 11 [1,2,10,8,0,5,7,0,6,9,4] [] [] t82328 = true := by
  decide +kernel
def t82327 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82327_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,7,0,6,9,4] [10] [] t82327 = true := by
  decide +kernel
def t82326 : CertTree := (.conflictDup 4 6 9 11)
theorem t82326_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,7,0,6,10,4] [] [] t82326 = true := by
  decide +kernel
def t82325 : CertTree := (.conflictDup 3 5 6 8)
theorem t82325_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,7,10,6,0,4] [] [] t82325 = true := by
  decide +kernel
def t82324 : CertTree := (.conflictDup 1 3 5 7)
theorem t82324_ok : checkTreeNode 12 85 11 [1,2,10,8,9,5,7,0,6,0,4] [] [] t82324 = true := by
  decide +kernel
def t82323 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82323_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,7,0,6,0,4] [10] [] t82323 = true := by
  decide +kernel
def t82322 : CertTree := (.conflictDup 5 7 8 10)
theorem t82322_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,10,8,6,9,4] [] [] t82322 = true := by
  decide +kernel
def t82321 : CertTree := (.branch false t119797 [(2,t119798),(6,t119799)])
theorem t82321_ok : checkTreeNode 12 85 11 [1,2,0,10,7,5,0,8,6,9,4] [] [] t82321 = true := by
  dsimp only [t82321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119797_ok,t119798_ok,t119799_ok]
  decide +kernel
def t82320 : CertTree := (.conflictDup 0 3 9 11)
theorem t82320_ok : checkTreeNode 12 85 11 [1,2,10,0,7,5,0,8,6,9,4] [] [] t82320 = true := by
  decide +kernel
def t82319 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t82319_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,0,8,6,9,4] [10] [] t82319 = true := by
  decide +kernel
def t82318 : CertTree := (.conflictDup 7 9 9 11)
theorem t82318_ok : checkTreeNode 12 85 11 [1,2,0,9,7,5,0,8,6,10,4] [] [] t82318 = true := by
  decide +kernel
def t82317 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t82317_ok : checkTreeNode 12 85 11 [1,2,0,9,7,5,10,8,6,0,4] [] [] t82317 = true := by
  decide +kernel
def t82316 : CertTree := (.conflictDup 1 3 4 6)
theorem t82316_ok : checkTreeNode 12 85 11 [1,2,10,9,7,5,0,8,6,0,4] [] [] t82316 = true := by
  decide +kernel
def t82315 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t82315_ok : checkTreeNode 12 85 11 [1,2,0,9,7,5,0,8,6,0,4] [10] [] t82315 = true := by
  decide +kernel
def t82314 : CertTree := (.conflictDup 4 7 8 11)
theorem t82314_ok : checkTreeNode 12 85 11 [1,2,0,9,7,5,8,0,6,10,4] [] [] t82314 = true := by
  decide +kernel
def t82313 : CertTree := (.conflictDup 3 5 7 9)
theorem t82313_ok : checkTreeNode 12 85 11 [1,2,0,9,7,5,8,10,6,0,4] [] [] t82313 = true := by
  decide +kernel
def t82312 : CertTree := (.conflictDup 0 3 5 7)
theorem t82312_ok : checkTreeNode 12 85 11 [1,2,10,9,7,5,8,0,6,0,4] [] [] t82312 = true := by
  decide +kernel
def t82311 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82311_ok : checkTreeNode 12 85 11 [1,2,0,9,7,5,8,0,6,0,4] [10] [] t82311 = true := by
  decide +kernel
def t82310 : CertTree := (.conflictDup 5 7 9 11)
theorem t82310_ok : checkTreeNode 12 85 11 [1,2,0,8,7,5,9,0,6,10,4] [] [] t82310 = true := by
  decide +kernel
def t82309 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t82309_ok : checkTreeNode 12 85 11 [1,2,0,8,7,5,9,10,6,0,4] [] [] t82309 = true := by
  decide +kernel
def t82308 : CertTree := (.conflictDup 0 4 4 7)
theorem t82308_ok : checkTreeNode 12 85 11 [1,2,10,8,7,5,9,0,6,0,4] [] [] t82308 = true := by
  decide +kernel
def t82307 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82307_ok : checkTreeNode 12 85 11 [1,2,0,8,7,5,9,0,6,0,4] [10] [] t82307 = true := by
  decide +kernel
def t82306 : CertTree := (.conflictDup 5 7 7 9)
theorem t82306_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,10,9,6,8,4] [] [] t82306 = true := by
  decide +kernel
def t82305 : CertTree := (.conflictDup 4 6 7 9)
theorem t82305_ok : checkTreeNode 12 85 11 [1,2,0,7,10,5,0,9,6,8,4] [] [] t82305 = true := by
  decide +kernel
def t82304 : CertTree := (.conflictDup 1 3 9 11)
theorem t82304_ok : checkTreeNode 12 85 11 [1,2,10,7,0,5,0,9,6,8,4] [] [] t82304 = true := by
  decide +kernel
def t82303 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82303_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,0,9,6,8,4] [10] [] t82303 = true := by
  decide +kernel
def t82302 : CertTree := (.conflictDup 5 7 8 10)
theorem t82302_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,10,8,6,9,4] [] [] t82302 = true := by
  decide +kernel
def t82301 : CertTree := (.conflictDup 4 6 8 10)
theorem t82301_ok : checkTreeNode 12 85 11 [1,2,0,7,10,5,0,8,6,9,4] [] [] t82301 = true := by
  decide +kernel
def t82300 : CertTree := (.conflictDup 0 3 9 11)
theorem t82300_ok : checkTreeNode 12 85 11 [1,2,10,7,0,5,0,8,6,9,4] [] [] t82300 = true := by
  decide +kernel
def t82299 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t82299_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,0,8,6,9,4] [10] [] t82299 = true := by
  decide +kernel
def t82298 : CertTree := (.conflictDup 4 6 9 11)
theorem t82298_ok : checkTreeNode 12 85 11 [1,2,0,7,9,5,8,0,6,10,4] [] [] t82298 = true := by
  decide +kernel
def t82297 : CertTree := (.conflictDup 3 5 7 9)
theorem t82297_ok : checkTreeNode 12 85 11 [1,2,0,7,9,5,8,10,6,0,4] [] [] t82297 = true := by
  decide +kernel
def t82296 : CertTree := (.conflictDup 0 3 5 7)
theorem t82296_ok : checkTreeNode 12 85 11 [1,2,10,7,9,5,8,0,6,0,4] [] [] t82296 = true := by
  decide +kernel
def t82295 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82295_ok : checkTreeNode 12 85 11 [1,2,0,7,9,5,8,0,6,0,4] [10] [] t82295 = true := by
  decide +kernel
def t82294 : CertTree := (.conflictDup 5 7 9 11)
theorem t82294_ok : checkTreeNode 12 85 11 [1,2,0,7,8,5,9,0,6,10,4] [] [] t82294 = true := by
  decide +kernel
def t82293 : CertTree := (.dual 10002 [(519,p 0x172d4916a40b51c5a8c34618830c2),(222,p 0x5cb5245a9034618830c2),(370,p 0x2e5a921c318818c2)] [])
theorem t82293_ok : checkTreeNode 12 85 11 [1,2,0,7,8,5,9,10,6,0,4] [] [] t82293 = true := by
  decide +kernel
def t82292 : CertTree := (.conflictDup 0 3 4 6)
theorem t82292_ok : checkTreeNode 12 85 11 [1,2,10,7,8,5,9,0,6,0,4] [] [] t82292 = true := by
  decide +kernel
def t82291 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82291_ok : checkTreeNode 12 85 11 [1,2,0,7,8,5,9,0,6,0,4] [10] [] t82291 = true := by
  decide +kernel
def t82290 : CertTree := (.branch false t119792 [(3,t119793),(4,t119794),(6,t119795),(9,t119796)])
theorem t82290_ok : checkTreeNode 12 85 11 [1,2,7,0,0,5,0,8,6,0,4] [] [] t82290 = true := by
  dsimp only [t82290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119792_ok,t119793_ok,t119794_ok,t119795_ok,t119796_ok]
  decide +kernel
def t46555 : CertTree := (.conflictDup 6 8 8 11)
theorem t46555_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,9,8,6,7,4] [] [] t46555 = true := by
  decide +kernel
def t46554 : CertTree := (.conflictDup 4 6 7 9)
theorem t46554_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,0,8,6,7,4] [] [] t46554 = true := by
  decide +kernel
def t46553 : CertTree := (.branch false t82351 [(2,t82352),(4,t82353),(6,t82354)])
theorem t46553_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,0,8,6,7,4] [] [] t46553 = true := by
  dsimp only [t46553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82351_ok,t82352_ok,t82353_ok,t82354_ok]
  decide +kernel
def t46552 : CertTree := (.conflictDup 1 3 9 11)
theorem t46552_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,0,8,6,7,4] [] [] t46552 = true := by
  decide +kernel
def t46551 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t46551_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,0,8,6,7,4] [9] [] t46551 = true := by
  decide +kernel
def t46550 : CertTree := (.branch false t82347 [(2,t82348),(4,t82349),(6,t82350)])
theorem t46550_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,9,6,7,4] [] [] t46550 = true := by
  dsimp only [t46550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82347_ok,t82348_ok,t82349_ok,t82350_ok]
  decide +kernel
def t46549 : CertTree := (.branch false t82343 [(2,t82344),(4,t82345),(7,t82346)])
theorem t46549_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,9,0,6,7,4] [] [] t46549 = true := by
  dsimp only [t46549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82343_ok,t82344_ok,t82345_ok,t82346_ok]
  decide +kernel
def t46548 : CertTree := (.conflictDup 3 5 8 11)
theorem t46548_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,0,0,6,7,4] [] [] t46548 = true := by
  decide +kernel
def t46547 : CertTree := (.conflictDup 1 3 9 11)
theorem t46547_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,0,0,6,7,4] [] [] t46547 = true := by
  decide +kernel
def t46546 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t46546_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,0,6,7,4] [9] [] t46546 = true := by
  decide +kernel
def t46545 : CertTree := (.conflictDup 5 7 8 10)
theorem t46545_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,9,7,6,8,4] [] [] t46545 = true := by
  decide +kernel
def t46544 : CertTree := (.conflictDup 4 6 8 10)
theorem t46544_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,0,7,6,8,4] [] [] t46544 = true := by
  decide +kernel
def t46543 : CertTree := (.branch false t82339 [(2,t82340),(4,t82341),(6,t82342)])
theorem t46543_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,0,7,6,8,4] [] [] t46543 = true := by
  dsimp only [t46543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82339_ok,t82340_ok,t82341_ok,t82342_ok]
  decide +kernel
def t46542 : CertTree := (.conflictDup 0 3 9 11)
theorem t46542_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,0,7,6,8,4] [] [] t46542 = true := by
  decide +kernel
def t46541 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t46541_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,0,7,6,8,4] [9] [] t46541 = true := by
  decide +kernel
def t46540 : CertTree := (.conflictDup 7 9 9 11)
theorem t46540_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,7,6,9,4] [] [] t46540 = true := by
  decide +kernel
def t46539 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46539_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,9,7,6,0,4] [] [] t46539 = true := by
  decide +kernel
def t46538 : CertTree := (.branch false t82335 [(2,t82336),(6,t82337),(9,t82338)])
theorem t46538_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,0,7,6,0,4] [] [] t46538 = true := by
  dsimp only [t46538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82335_ok,t82336_ok,t82337_ok,t82338_ok]
  decide +kernel
def t46537 : CertTree := (.dual 10000 [(833,p 0x2e5a922d482641cc3c62902946),(834,p 0xb96a49120e61e3148),(416,p 0x2e5a923c7398314a)] [])
theorem t46537_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,0,7,6,0,4] [] [] t46537 = true := by
  decide +kernel
def t46536 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t46536_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,0,7,6,0,4] [9] [] t46536 = true := by
  decide +kernel
def t46535 : CertTree := (.conflictDup 7 9 9 11)
theorem t46535_ok : checkTreeNode 12 85 10 [1,2,8,0,0,5,0,7,6,9,4] [] [] t46535 = true := by
  decide +kernel
def t46534 : CertTree := (.dual 10000 [(789,p 0x2e5a922d482268c41842082102),(527,p 0x2e5a922d481e68841842082102),(263,p 0xb96a48b5206922106),(263,p 0xb528314a)] [])
theorem t46534_ok : checkTreeNode 12 85 10 [1,2,8,0,0,5,9,7,6,0,4] [] [] t46534 = true := by
  decide +kernel
def t46533 : CertTree := (.dual 9998 [(833,p 0xb96a48b520992730839468a41852082902),(417,p 0x5a944473982108),(2083,p 0x16a50739c2108)] [])
theorem t46533_ok : checkTreeNode 12 85 10 [1,2,8,0,9,5,0,7,6,0,4] [] [] t46533 = true := by
  decide +kernel
def t46532 : CertTree := (.dual 10000 [(833,p 0x2e5a922d482641cc3c62902946),(834,p 0xb96a49120e61e3148),(416,p 0x2e5a923c7398314a)] [])
theorem t46532_ok : checkTreeNode 12 85 10 [1,2,8,9,0,5,0,7,6,0,4] [] [] t46532 = true := by
  decide +kernel
def t46531 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t46531_ok : checkTreeNode 12 85 10 [1,2,8,0,0,5,0,7,6,0,4] [9] [] t46531 = true := by
  decide +kernel
def t46530 : CertTree := (.conflictDup 4 6 9 11)
theorem t46530_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,7,0,6,9,4] [] [] t46530 = true := by
  decide +kernel
def t46529 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t46529_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,7,9,6,0,4] [] [] t46529 = true := by
  decide +kernel
def t46528 : CertTree := (.branch false t82331 [(2,t82332),(7,t82333),(9,t82334)])
theorem t46528_ok : checkTreeNode 12 85 10 [1,2,0,9,8,5,7,0,6,0,4] [] [] t46528 = true := by
  dsimp only [t46528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82331_ok,t82332_ok,t82333_ok,t82334_ok]
  decide +kernel
def t46527 : CertTree := (.conflictDup 0 3 5 7)
theorem t46527_ok : checkTreeNode 12 85 10 [1,2,9,0,8,5,7,0,6,0,4] [] [] t46527 = true := by
  decide +kernel
def t46526 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46526_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,7,0,6,0,4] [9] [] t46526 = true := by
  decide +kernel
def t46525 : CertTree := (.branch false t82327 [(2,t82328),(4,t82329),(7,t82330)])
theorem t46525_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,7,0,6,9,4] [] [] t46525 = true := by
  dsimp only [t46525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82327_ok,t82328_ok,t82329_ok,t82330_ok]
  decide +kernel
def t46524 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46524_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,7,9,6,0,4] [] [] t46524 = true := by
  decide +kernel
def t46523 : CertTree := (.branch false t82323 [(2,t82324),(7,t82325),(9,t82326)])
theorem t46523_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,7,0,6,0,4] [] [] t46523 = true := by
  dsimp only [t46523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82323_ok,t82324_ok,t82325_ok,t82326_ok]
  decide +kernel
def t46522 : CertTree := (.conflictDup 0 3 5 7)
theorem t46522_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,7,0,6,0,4] [] [] t46522 = true := by
  decide +kernel
def t46521 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t46521_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,7,0,6,0,4] [9] [] t46521 = true := by
  decide +kernel
def t46520 : CertTree := (.branch false t82319 [(2,t82320),(3,t82321),(6,t82322)])
theorem t46520_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,0,8,6,9,4] [] [] t46520 = true := by
  dsimp only [t46520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82319_ok,t82320_ok,t82321_ok,t82322_ok]
  decide +kernel
def t46519 : CertTree := (.conflictDup 5 7 7 9)
theorem t46519_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,9,8,6,0,4] [] [] t46519 = true := by
  decide +kernel
def t46518 : CertTree := (.branch false t82315 [(2,t82316),(6,t82317),(9,t82318)])
theorem t46518_ok : checkTreeNode 12 85 10 [1,2,0,9,7,5,0,8,6,0,4] [] [] t46518 = true := by
  dsimp only [t46518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82315_ok,t82316_ok,t82317_ok,t82318_ok]
  decide +kernel
def t46517 : CertTree := (.conflictDup 0 3 4 6)
theorem t46517_ok : checkTreeNode 12 85 10 [1,2,9,0,7,5,0,8,6,0,4] [] [] t46517 = true := by
  decide +kernel
def t46516 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t46516_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,0,8,6,0,4] [9] [] t46516 = true := by
  decide +kernel
def t46515 : CertTree := (.conflictDup 5 7 9 11)
theorem t46515_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,8,0,6,9,4] [] [] t46515 = true := by
  decide +kernel
def t46514 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t46514_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,8,9,6,0,4] [] [] t46514 = true := by
  decide +kernel
def t46513 : CertTree := (.branch false t82311 [(2,t82312),(7,t82313),(9,t82314)])
theorem t46513_ok : checkTreeNode 12 85 10 [1,2,0,9,7,5,8,0,6,0,4] [] [] t46513 = true := by
  dsimp only [t46513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82311_ok,t82312_ok,t82313_ok,t82314_ok]
  decide +kernel
def t46512 : CertTree := (.conflictDup 0 3 4 6)
theorem t46512_ok : checkTreeNode 12 85 10 [1,2,9,0,7,5,8,0,6,0,4] [] [] t46512 = true := by
  decide +kernel
def t46511 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46511_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,8,0,6,0,4] [9] [] t46511 = true := by
  decide +kernel
def t46510 : CertTree := (.conflictDup 3 5 8 10)
theorem t46510_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,0,0,6,9,4] [] [] t46510 = true := by
  decide +kernel
def t46509 : CertTree := (.conflictDup 3 5 7 9)
theorem t46509_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,0,9,6,0,4] [] [] t46509 = true := by
  decide +kernel
def t46508 : CertTree := (.branch false t82307 [(2,t82308),(7,t82309),(9,t82310)])
theorem t46508_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,9,0,6,0,4] [] [] t46508 = true := by
  dsimp only [t46508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82307_ok,t82308_ok,t82309_ok,t82310_ok]
  decide +kernel
def t46507 : CertTree := (.conflictDup 0 3 4 6)
theorem t46507_ok : checkTreeNode 12 85 10 [1,2,9,8,7,5,0,0,6,0,4] [] [] t46507 = true := by
  decide +kernel
def t46506 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t46506_ok : checkTreeNode 12 85 10 [1,2,0,8,7,5,0,0,6,0,4] [9] [] t46506 = true := by
  decide +kernel
def t46505 : CertTree := (.branch false t82303 [(2,t82304),(4,t82305),(6,t82306)])
theorem t46505_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,9,6,8,4] [] [] t46505 = true := by
  dsimp only [t46505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82303_ok,t82304_ok,t82305_ok,t82306_ok]
  decide +kernel
def t46504 : CertTree := (.conflictDup 5 7 8 10)
theorem t46504_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,9,0,6,8,4] [] [] t46504 = true := by
  decide +kernel
def t46503 : CertTree := (.conflictDup 4 6 8 10)
theorem t46503_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,0,0,6,8,4] [] [] t46503 = true := by
  decide +kernel
def t46502 : CertTree := (.conflictDup 0 3 9 11)
theorem t46502_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,0,0,6,8,4] [] [] t46502 = true := by
  decide +kernel
def t46501 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t46501_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,0,6,8,4] [9] [] t46501 = true := by
  decide +kernel
def t46500 : CertTree := (.branch false t82299 [(2,t82300),(4,t82301),(6,t82302)])
theorem t46500_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,8,6,9,4] [] [] t46500 = true := by
  dsimp only [t46500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82299_ok,t82300_ok,t82301_ok,t82302_ok]
  decide +kernel
def t46499 : CertTree := (.conflictDup 5 7 7 9)
theorem t46499_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,9,8,6,0,4] [] [] t46499 = true := by
  decide +kernel
def t46498 : CertTree := (.conflictDup 4 6 7 9)
theorem t46498_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,0,8,6,0,4] [] [] t46498 = true := by
  decide +kernel
def t46497 : CertTree := (.dual 10000 [(833,p 0x2e5a922d482641cc3c62902946),(834,p 0xb96a49120e61e3148),(416,p 0x2e5a923c7398314a)] [])
theorem t46497_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,0,8,6,0,4] [] [] t46497 = true := by
  decide +kernel
def t46496 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t46496_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,0,8,6,0,4] [9] [] t46496 = true := by
  decide +kernel
def t46495 : CertTree := (.conflictDup 5 7 9 11)
theorem t46495_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,8,0,6,9,4] [] [] t46495 = true := by
  decide +kernel
def t46494 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46494_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,8,9,6,0,4] [] [] t46494 = true := by
  decide +kernel
def t46493 : CertTree := (.branch false t82295 [(2,t82296),(7,t82297),(9,t82298)])
theorem t46493_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,8,0,6,0,4] [] [] t46493 = true := by
  dsimp only [t46493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82295_ok,t82296_ok,t82297_ok,t82298_ok]
  decide +kernel
def t46492 : CertTree := (.dual 10000 [(833,p 0x2e5a925c941c420c3c62902946),(834,p 0x172d4926420e21061e3148),(416,p 0xb96a489420314a)] [])
theorem t46492_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,8,0,6,0,4] [] [] t46492 = true := by
  decide +kernel
def t46491 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t46491_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,8,0,6,0,4] [9] [] t46491 = true := by
  decide +kernel
def t46490 : CertTree := (.conflictDup 4 6 9 11)
theorem t46490_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,0,0,6,9,4] [] [] t46490 = true := by
  decide +kernel
def t46489 : CertTree := (.conflictDup 3 5 7 9)
theorem t46489_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,0,9,6,0,4] [] [] t46489 = true := by
  decide +kernel
def t46488 : CertTree := (.branch false t82291 [(2,t82292),(7,t82293),(9,t82294)])
theorem t46488_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,9,0,6,0,4] [] [] t46488 = true := by
  dsimp only [t46488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82291_ok,t82292_ok,t82293_ok,t82294_ok]
  decide +kernel
def t46487 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t46487_ok : checkTreeNode 12 85 10 [1,2,9,7,8,5,0,0,6,0,4] [] [] t46487 = true := by
  decide +kernel
def t46486 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t46486_ok : checkTreeNode 12 85 10 [1,2,0,7,8,5,0,0,6,0,4] [9] [] t46486 = true := by
  decide +kernel
def t46485 : CertTree := (.advance 0 3 t82290)
theorem t46485_ok : checkTreeNode 12 85 10 [1,2,7,0,0,5,0,8,6,0,4] [] [] t46485 = true := by
  dsimp only [t46485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82290_ok]
  decide +kernel
def t23660 : CertTree := (.branch false t46551 [(2,t46552),(3,t46553),(4,t46554),(6,t46555)])
theorem t23660_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,8,6,7,4] [] [] t23660 = true := by
  dsimp only [t23660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46551_ok,t46552_ok,t46553_ok,t46554_ok,t46555_ok]
  decide +kernel
def t23659 : CertTree := (.conflictDup 5 7 8 10)
theorem t23659_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,8,0,6,7,4] [] [] t23659 = true := by
  decide +kernel
def t23658 : CertTree := (.conflictDup 4 6 8 10)
theorem t23658_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,0,0,6,7,4] [] [] t23658 = true := by
  decide +kernel
def t23657 : CertTree := (.branch false t46546 [(2,t46547),(4,t46548),(6,t46549),(7,t46550)])
theorem t23657_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,0,0,6,7,4] [] [] t23657 = true := by
  dsimp only [t23657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46546_ok,t46547_ok,t46548_ok,t46549_ok,t46550_ok]
  decide +kernel
def t23656 : CertTree := (.conflictDup 0 3 9 11)
theorem t23656_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,0,0,6,7,4] [] [] t23656 = true := by
  decide +kernel
def t23655 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t23655_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,0,6,7,4] [8] [] t23655 = true := by
  decide +kernel
def t23654 : CertTree := (.branch false t46541 [(2,t46542),(3,t46543),(4,t46544),(6,t46545)])
theorem t23654_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,7,6,8,4] [] [] t23654 = true := by
  dsimp only [t23654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46541_ok,t46542_ok,t46543_ok,t46544_ok,t46545_ok]
  decide +kernel
def t23653 : CertTree := (.conflictDup 5 7 7 9)
theorem t23653_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,8,7,6,0,4] [] [] t23653 = true := by
  decide +kernel
def t23652 : CertTree := (.conflictDup 4 6 7 9)
theorem t23652_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,0,7,6,0,4] [] [] t23652 = true := by
  decide +kernel
def t23651 : CertTree := (.branch false t46536 [(2,t46537),(4,t46538),(6,t46539),(9,t46540)])
theorem t23651_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,0,7,6,0,4] [] [] t23651 = true := by
  dsimp only [t23651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46536_ok,t46537_ok,t46538_ok,t46539_ok,t46540_ok]
  decide +kernel
def t23650 : CertTree := (.branch false t46531 [(3,t46532),(4,t46533),(6,t46534),(9,t46535)])
theorem t23650_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,0,7,6,0,4] [] [] t23650 = true := by
  dsimp only [t23650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46531_ok,t46532_ok,t46533_ok,t46534_ok,t46535_ok]
  decide +kernel
def t23649 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t23649_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,0,7,6,0,4] [8] [] t23649 = true := by
  decide +kernel
def t23648 : CertTree := (.conflictDup 5 7 9 11)
theorem t23648_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,0,6,8,4] [] [] t23648 = true := by
  decide +kernel
def t23647 : CertTree := (.dual 10000 [(171,p 0x172d4916a40b51c5a8c4cf34618830c2),(342,p 0x5cb5245a9044d24418820c2),(940,p 0x5cb5245a903cd24418820c2),(85,p 0x2e52923491c318818c2),(342,p 0xa528314a)] [])
theorem t23647_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,8,6,0,4] [] [] t23647 = true := by
  decide +kernel
def t23646 : CertTree := (.branch false t46526 [(2,t46527),(3,t46528),(7,t46529),(9,t46530)])
theorem t23646_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,7,0,6,0,4] [] [] t23646 = true := by
  dsimp only [t23646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46526_ok,t46527_ok,t46528_ok,t46529_ok,t46530_ok]
  decide +kernel
def t23645 : CertTree := (.branch false t46521 [(2,t46522),(4,t46523),(7,t46524),(9,t46525)])
theorem t23645_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,7,0,6,0,4] [] [] t23645 = true := by
  dsimp only [t23645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46521_ok,t46522_ok,t46523_ok,t46524_ok,t46525_ok]
  decide +kernel
def t23644 : CertTree := (.dual 11 [(2,p 0x172d49264a0e21061e58841842082102),(1,p 0x2e529221081a2108)] [])
theorem t23644_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,7,0,6,0,4] [] [] t23644 = true := by
  decide +kernel
def t23643 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t23643_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,7,0,6,0,4] [8] [] t23643 = true := by
  decide +kernel
def t23642 : CertTree := (.conflictDup 4 6 9 11)
theorem t23642_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,0,6,8,4] [] [] t23642 = true := by
  decide +kernel
def t23641 : CertTree := (.branch false t46516 [(2,t46517),(3,t46518),(6,t46519),(9,t46520)])
theorem t23641_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,8,6,0,4] [] [] t23641 = true := by
  dsimp only [t23641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46516_ok,t46517_ok,t46518_ok,t46519_ok,t46520_ok]
  decide +kernel
def t23640 : CertTree := (.branch false t46511 [(2,t46512),(3,t46513),(7,t46514),(9,t46515)])
theorem t23640_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,8,0,6,0,4] [] [] t23640 = true := by
  dsimp only [t23640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46511_ok,t46512_ok,t46513_ok,t46514_ok,t46515_ok]
  decide +kernel
def t23639 : CertTree := (.branch false t46506 [(2,t46507),(6,t46508),(7,t46509),(9,t46510)])
theorem t23639_ok : checkTreeNode 12 85 9 [1,2,0,8,7,5,0,0,6,0,4] [] [] t23639 = true := by
  dsimp only [t23639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46506_ok,t46507_ok,t46508_ok,t46509_ok,t46510_ok]
  decide +kernel
def t23638 : CertTree := (.dual 16 [(1,p 0x172d492ea92730839478c41862083102),(3,p 0xb94a4933c73982108)] [])
theorem t23638_ok : checkTreeNode 12 85 9 [1,2,8,0,7,5,0,0,6,0,4] [] [] t23638 = true := by
  decide +kernel
def t23637 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t23637_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,0,0,6,0,4] [8] [] t23637 = true := by
  decide +kernel
def t23636 : CertTree := (.branch false t46501 [(2,t46502),(4,t46503),(6,t46504),(7,t46505)])
theorem t23636_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,0,6,8,4] [] [] t23636 = true := by
  dsimp only [t23636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46501_ok,t46502_ok,t46503_ok,t46504_ok,t46505_ok]
  decide +kernel
def t23635 : CertTree := (.branch false t46496 [(2,t46497),(4,t46498),(6,t46499),(9,t46500)])
theorem t23635_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,8,6,0,4] [] [] t23635 = true := by
  dsimp only [t23635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46496_ok,t46497_ok,t46498_ok,t46499_ok,t46500_ok]
  decide +kernel
def t23634 : CertTree := (.branch false t46491 [(2,t46492),(4,t46493),(7,t46494),(9,t46495)])
theorem t23634_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,8,0,6,0,4] [] [] t23634 = true := by
  dsimp only [t23634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46491_ok,t46492_ok,t46493_ok,t46494_ok,t46495_ok]
  decide +kernel
def t23633 : CertTree := (.branch false t46486 [(2,t46487),(6,t46488),(7,t46489),(9,t46490)])
theorem t23633_ok : checkTreeNode 12 85 9 [1,2,0,7,8,5,0,0,6,0,4] [] [] t23633 = true := by
  dsimp only [t23633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46486_ok,t46487_ok,t46488_ok,t46489_ok,t46490_ok]
  decide +kernel
def t23632 : CertTree := (.dual 10001 [(909,p 0x5cb524ba641cc3c62902946),(455,p 0x2e5a924d120e61a3148),(454,p 0x2e5a924511ce61a2948),(455,p 0x5a944511ce61a2948)] [])
theorem t23632_ok : checkTreeNode 12 85 9 [1,2,8,7,0,5,0,0,6,0,4] [] [] t23632 = true := by
  decide +kernel
def t23631 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t23631_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,0,0,6,0,4] [8] [] t23631 = true := by
  decide +kernel
def t23630 : CertTree := (.dual 10002 [(1429,p 0x5d120e61e68841842082102),(1428,p 0x44f1ce61a2108)] [])
theorem t23630_ok : checkTreeNode 12 85 9 [1,2,7,0,0,5,0,0,6,8,4] [] [] t23630 = true := by
  decide +kernel
def t23629 : CertTree := (.advance 1 3 t46485)
theorem t23629_ok : checkTreeNode 12 85 9 [1,2,7,0,0,5,0,8,6,0,4] [] [] t23629 = true := by
  dsimp only [t23629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46485_ok]
  decide +kernel
def t23628 : CertTree := (.dual 11 [(2,p 0x172d49264a0e21061e58841842082102),(1,p 0x2e529221081a2108)] [])
theorem t23628_ok : checkTreeNode 12 85 9 [1,2,7,0,0,5,8,0,6,0,4] [] [] t23628 = true := by
  decide +kernel
def t23627 : CertTree := (.dual 16 [(1,p 0x172d492e992730839478c41862083102),(3,p 0x5a9444739c2108),(4,p 0x294a2239ce)] [])
theorem t23627_ok : checkTreeNode 12 85 9 [1,2,7,0,8,5,0,0,6,0,4] [] [] t23627 = true := by
  decide +kernel
def t23626 : CertTree := (.dual 10001 [(909,p 0x5cb524ba641cc3c62902946),(455,p 0x2e5a924d120e61a3148),(454,p 0x2e5a924511ce61a2948),(455,p 0x5a944511ce61a2948)] [])
theorem t23626_ok : checkTreeNode 12 85 9 [1,2,7,8,0,5,0,0,6,0,4] [] [] t23626 = true := by
  decide +kernel
def t23625 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t23625_ok : checkTreeNode 12 85 9 [1,2,7,0,0,5,0,0,6,0,4] [8] [] t23625 = true := by
  decide +kernel
def t11329 : CertTree := (.branch false t23655 [(2,t23656),(3,t23657),(4,t23658),(6,t23659),(7,t23660)])
theorem t11329_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,0,6,7,4] [] [] t11329 = true := by
  dsimp only [t11329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23655_ok,t23656_ok,t23657_ok,t23658_ok,t23659_ok,t23660_ok]
  decide +kernel
def t11328 : CertTree := (.branch false t23649 [(2,t23650),(3,t23651),(4,t23652),(6,t23653),(9,t23654)])
theorem t11328_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,7,6,0,4] [] [] t11328 = true := by
  dsimp only [t11328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23649_ok,t23650_ok,t23651_ok,t23652_ok,t23653_ok,t23654_ok]
  decide +kernel
def t11327 : CertTree := (.branch false t23643 [(2,t23644),(3,t23645),(4,t23646),(7,t23647),(9,t23648)])
theorem t11327_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,7,0,6,0,4] [] [] t11327 = true := by
  dsimp only [t11327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23643_ok,t23644_ok,t23645_ok,t23646_ok,t23647_ok,t23648_ok]
  decide +kernel
def t11326 : CertTree := (.branch false t23637 [(2,t23638),(3,t23639),(6,t23640),(7,t23641),(9,t23642)])
theorem t11326_ok : checkTreeNode 12 85 8 [1,2,0,0,7,5,0,0,6,0,4] [] [] t11326 = true := by
  dsimp only [t11326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23637_ok,t23638_ok,t23639_ok,t23640_ok,t23641_ok,t23642_ok]
  decide +kernel
def t11325 : CertTree := (.branch false t23631 [(2,t23632),(4,t23633),(6,t23634),(7,t23635),(9,t23636)])
theorem t11325_ok : checkTreeNode 12 85 8 [1,2,0,7,0,5,0,0,6,0,4] [] [] t11325 = true := by
  dsimp only [t11325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23631_ok,t23632_ok,t23633_ok,t23634_ok,t23635_ok,t23636_ok]
  decide +kernel
def t11324 : CertTree := (.branch false t23625 [(3,t23626),(4,t23627),(6,t23628),(7,t23629),(9,t23630)])
theorem t11324_ok : checkTreeNode 12 85 8 [1,2,7,0,0,5,0,0,6,0,4] [] [] t11324 = true := by
  dsimp only [t11324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23625_ok,t23626_ok,t23627_ok,t23628_ok,t23629_ok,t23630_ok]
  decide +kernel
def t11323 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t11323_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,0,0,6,0,4] [7] [] t11323 = true := by
  decide +kernel
def t4573 : CertTree := (.dual 10001 [(1667,p 0x5d74c941c79e58841842082102),(1666,p 0x5d344841c7962108)] [])
theorem t4573_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,5,0,0,0,4] [] [] t4573 = true := by
  decide +kernel
def t4572 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f34518828c2),(1,p 0xbaeb9283913cd2c418820c2),(2,p 0xbaeb9083913cd24418820c2),(3,p 0xbae890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t4572_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,5,0,0,0,4] [6] [] t4572 = true := by
  decide +kernel
def t4570 : CertTree := (.branch false t11323 [(2,t11324),(3,t11325),(4,t11326),(6,t11327),(7,t11328),(9,t11329)])
theorem t4570_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,0,0,6,0,4] [] [] t4570 = true := by
  dsimp only [t4570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11323_ok,t11324_ok,t11325_ok,t11326_ok,t11327_ok,t11328_ok,t11329_ok]
  decide +kernel
end Pure12L85
