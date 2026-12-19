import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211161 : CertTree := (.conflictDup 1 3 7 10)
theorem t211161_ok : checkTreeNode 12 85 19 [1,3,18,10,12,5,11,8,6,7,2] [] [] t211161 = true := by
  decide +kernel
def t211160 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211160_ok : checkTreeNode 12 85 19 [1,3,0,10,12,5,11,8,6,7,2] [18] [] t211160 = true := by
  decide +kernel
def t210993 : CertTree := (.branch false t211160 [(2,t211161)])
theorem t210993_ok : checkTreeNode 12 85 18 [1,3,0,10,12,5,11,8,6,7,2] [] [] t210993 = true := by
  dsimp only [t210993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211160_ok,t211161_ok]
  decide +kernel
def t210459 : CertTree := (.advance 4 6 t210993)
theorem t210459_ok : checkTreeNode 12 85 17 [1,3,0,10,12,5,11,8,6,7,2] [] [] t210459 = true := by
  dsimp only [t210459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210993_ok]
  decide +kernel
def t210458 : CertTree := (.conflictDup 2 4 8 11)
theorem t210458_ok : checkTreeNode 12 85 17 [1,3,7,16,9,5,8,12,6,15,2] [] [] t210458 = true := by
  decide +kernel
def t210457 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210457_ok : checkTreeNode 12 85 17 [1,3,7,0,9,5,8,12,6,15,2] [16] [] t210457 = true := by
  decide +kernel
def t208993 : CertTree := (.advance 5 7 t210459)
theorem t208993_ok : checkTreeNode 12 85 16 [1,3,0,10,12,5,11,8,6,7,2] [] [] t208993 = true := by
  dsimp only [t208993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210459_ok]
  decide +kernel
def t208992 : CertTree := (.branch false t210457 [(3,t210458)])
theorem t208992_ok : checkTreeNode 12 85 16 [1,3,7,0,9,5,8,12,6,15,2] [] [] t208992 = true := by
  dsimp only [t208992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210457_ok,t210458_ok]
  decide +kernel
def t208991 : CertTree := (.conflictDup 0 4 6 9)
theorem t208991_ok : checkTreeNode 12 85 16 [1,3,7,15,9,5,8,12,6,0,2] [] [] t208991 = true := by
  decide +kernel
def t208990 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t208990_ok : checkTreeNode 12 85 16 [1,3,7,0,9,5,8,12,6,0,2] [15] [] t208990 = true := by
  decide +kernel
def t208989 : CertTree := (.conflictDup 6 8 8 10)
theorem t208989_ok : checkTreeNode 12 85 16 [1,3,7,0,8,5,9,12,6,15,2] [] [] t208989 = true := by
  decide +kernel
def t208988 : CertTree := (.conflictDup 0 4 5 8)
theorem t208988_ok : checkTreeNode 12 85 16 [1,3,7,15,8,5,9,12,6,0,2] [] [] t208988 = true := by
  decide +kernel
def t208987 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t208987_ok : checkTreeNode 12 85 16 [1,3,7,0,8,5,9,12,6,0,2] [15] [] t208987 = true := by
  decide +kernel
def t204287 : CertTree := (.advance 8 11 t208993)
theorem t204287_ok : checkTreeNode 12 85 15 [1,3,0,10,12,5,11,8,6,7,2] [] [] t204287 = true := by
  dsimp only [t204287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208993_ok]
  decide +kernel
def t204286 : CertTree := (.conflictDup 4 7 7 9)
theorem t204286_ok : checkTreeNode 12 85 15 [1,3,0,10,8,5,7,14,6,9,2] [] [] t204286 = true := by
  decide +kernel
def t204285 : CertTree := (.conflictDup 1 3 8 11)
theorem t204285_ok : checkTreeNode 12 85 15 [1,3,14,10,8,5,7,0,6,9,2] [] [] t204285 = true := by
  decide +kernel
def t204284 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204284_ok : checkTreeNode 12 85 15 [1,3,0,10,8,5,7,0,6,9,2] [14] [] t204284 = true := by
  decide +kernel
def t204283 : CertTree := (.branch false t208990 [(3,t208991),(9,t208992)])
theorem t204283_ok : checkTreeNode 12 85 15 [1,3,7,0,9,5,8,12,6,0,2] [] [] t204283 = true := by
  dsimp only [t204283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208990_ok,t208991_ok,t208992_ok]
  decide +kernel
def t204282 : CertTree := (.dual 10000 [(10000,p 0x2108)] [])
theorem t204282_ok : checkTreeNode 12 85 15 [1,3,7,0,8,5,12,9,6,14,2] [] [] t204282 = true := by
  decide +kernel
def t204281 : CertTree := (.conflictDup 3 6 6 9)
theorem t204281_ok : checkTreeNode 12 85 15 [1,3,7,14,8,5,12,9,6,0,2] [] [] t204281 = true := by
  decide +kernel
def t204280 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204280_ok : checkTreeNode 12 85 15 [1,3,7,0,8,5,12,9,6,0,2] [14] [] t204280 = true := by
  decide +kernel
def t204279 : CertTree := (.branch false t208987 [(3,t208988),(9,t208989)])
theorem t204279_ok : checkTreeNode 12 85 15 [1,3,7,0,8,5,9,12,6,0,2] [] [] t204279 = true := by
  dsimp only [t204279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208987_ok,t208988_ok,t208989_ok]
  decide +kernel
def t192885 : CertTree := (.advance 7 9 t204287)
theorem t192885_ok : checkTreeNode 12 85 14 [1,3,0,10,12,5,11,8,6,7,2] [] [] t192885 = true := by
  dsimp only [t192885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204287_ok]
  decide +kernel
def t192884 : CertTree := (.conflictDup 3 6 7 11)
theorem t192884_ok : checkTreeNode 12 85 14 [1,3,0,9,13,5,7,11,6,8,2] [] [] t192884 = true := by
  decide +kernel
def t192883 : CertTree := (.conflictDup 1 3 8 11)
theorem t192883_ok : checkTreeNode 12 85 14 [1,3,13,9,0,5,7,11,6,8,2] [] [] t192883 = true := by
  decide +kernel
def t192882 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192882_ok : checkTreeNode 12 85 14 [1,3,0,9,0,5,7,11,6,8,2] [13] [] t192882 = true := by
  decide +kernel
def t192881 : CertTree := (.branch false t204284 [(2,t204285),(7,t204286)])
theorem t192881_ok : checkTreeNode 12 85 14 [1,3,0,10,8,5,7,0,6,9,2] [] [] t192881 = true := by
  dsimp only [t192881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204284_ok,t204285_ok,t204286_ok]
  decide +kernel
def t192880 : CertTree := (.advance 4 6 t204283)
theorem t192880_ok : checkTreeNode 12 85 14 [1,3,7,0,9,5,8,12,6,0,2] [] [] t192880 = true := by
  dsimp only [t192880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204283_ok]
  decide +kernel
def t192879 : CertTree := (.branch false t204280 [(3,t204281),(9,t204282)])
theorem t192879_ok : checkTreeNode 12 85 14 [1,3,7,0,8,5,12,9,6,0,2] [] [] t192879 = true := by
  dsimp only [t192879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204280_ok,t204281_ok,t204282_ok]
  decide +kernel
def t192878 : CertTree := (.advance 5 7 t204279)
theorem t192878_ok : checkTreeNode 12 85 14 [1,3,7,0,8,5,9,12,6,0,2] [] [] t192878 = true := by
  dsimp only [t192878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204279_ok]
  decide +kernel
def t169562 : CertTree := (.advance 8 10 t192885)
theorem t169562_ok : checkTreeNode 12 85 13 [1,3,0,10,12,5,11,8,6,7,2] [] [] t169562 = true := by
  dsimp only [t169562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192885_ok]
  decide +kernel
def t169561 : CertTree := (.conflictDup 1 3 8 11)
theorem t169561_ok : checkTreeNode 12 85 13 [1,3,12,10,0,5,11,8,6,7,2] [] [] t169561 = true := by
  decide +kernel
def t169560 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169560_ok : checkTreeNode 12 85 13 [1,3,0,10,0,5,11,8,6,7,2] [12] [] t169560 = true := by
  decide +kernel
def t169559 : CertTree := (.branch false t192882 [(2,t192883),(4,t192884)])
theorem t169559_ok : checkTreeNode 12 85 13 [1,3,0,9,0,5,7,11,6,8,2] [] [] t169559 = true := by
  dsimp only [t169559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192882_ok,t192883_ok,t192884_ok]
  decide +kernel
def t169558 : CertTree := (.advance 4 6 t192881)
theorem t169558_ok : checkTreeNode 12 85 13 [1,3,0,10,8,5,7,0,6,9,2] [] [] t169558 = true := by
  dsimp only [t169558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192881_ok]
  decide +kernel
def t169557 : CertTree := (.conflictDup 4 6 8 11)
theorem t169557_ok : checkTreeNode 12 85 13 [1,3,0,7,12,5,8,10,6,9,2] [] [] t169557 = true := by
  decide +kernel
def t169556 : CertTree := (.conflictDup 1 3 8 10)
theorem t169556_ok : checkTreeNode 12 85 13 [1,3,12,7,0,5,8,10,6,9,2] [] [] t169556 = true := by
  decide +kernel
def t169555 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169555_ok : checkTreeNode 12 85 13 [1,3,0,7,0,5,8,10,6,9,2] [12] [] t169555 = true := by
  decide +kernel
def t169554 : CertTree := (.conflictDup 4 6 9 11)
theorem t169554_ok : checkTreeNode 12 85 13 [1,3,7,0,9,5,8,0,6,12,2] [] [] t169554 = true := by
  decide +kernel
def t169553 : CertTree := (.advance 5 7 t192880)
theorem t169553_ok : checkTreeNode 12 85 13 [1,3,7,0,9,5,8,12,6,0,2] [] [] t169553 = true := by
  dsimp only [t169553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192880_ok]
  decide +kernel
def t169552 : CertTree := (.conflictDup 1 4 4 7)
theorem t169552_ok : checkTreeNode 12 85 13 [1,3,7,12,9,5,8,0,6,0,2] [] [] t169552 = true := by
  decide +kernel
def t169551 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t169551_ok : checkTreeNode 12 85 13 [1,3,7,0,9,5,8,0,6,0,2] [12] [] t169551 = true := by
  decide +kernel
def t169550 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t169550_ok : checkTreeNode 12 85 13 [1,3,7,0,8,5,0,9,6,12,2] [] [] t169550 = true := by
  decide +kernel
def t169549 : CertTree := (.advance 4 6 t192879)
theorem t169549_ok : checkTreeNode 12 85 13 [1,3,7,0,8,5,12,9,6,0,2] [] [] t169549 = true := by
  dsimp only [t169549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192879_ok]
  decide +kernel
def t169548 : CertTree := (.dual 10000 [(714,p 0x5cb5245a904c939841ca),(1429,p 0x172d492239cc)] [])
theorem t169548_ok : checkTreeNode 12 85 13 [1,3,7,12,8,5,0,9,6,0,2] [] [] t169548 = true := by
  decide +kernel
def t169547 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t169547_ok : checkTreeNode 12 85 13 [1,3,7,0,8,5,0,9,6,0,2] [12] [] t169547 = true := by
  decide +kernel
def t169546 : CertTree := (.conflictDup 5 7 9 11)
theorem t169546_ok : checkTreeNode 12 85 13 [1,3,7,0,8,5,9,0,6,12,2] [] [] t169546 = true := by
  decide +kernel
def t169545 : CertTree := (.advance 4 6 t192878)
theorem t169545_ok : checkTreeNode 12 85 13 [1,3,7,0,8,5,9,12,6,0,2] [] [] t169545 = true := by
  dsimp only [t169545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192878_ok]
  decide +kernel
def t169544 : CertTree := (.conflictDup 1 4 4 7)
theorem t169544_ok : checkTreeNode 12 85 13 [1,3,7,12,8,5,9,0,6,0,2] [] [] t169544 = true := by
  decide +kernel
def t169543 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t169543_ok : checkTreeNode 12 85 13 [1,3,7,0,8,5,9,0,6,0,2] [12] [] t169543 = true := by
  decide +kernel
def t134247 : CertTree := (.branch false t169560 [(2,t169561),(4,t169562)])
theorem t134247_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,11,8,6,7,2] [] [] t134247 = true := by
  dsimp only [t134247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169560_ok,t169561_ok,t169562_ok]
  decide +kernel
def t134246 : CertTree := (.conflictDup 3 5 7 10)
theorem t134246_ok : checkTreeNode 12 85 12 [1,3,0,10,11,5,0,8,6,7,2] [] [] t134246 = true := by
  decide +kernel
def t134245 : CertTree := (.conflictDup 0 3 8 11)
theorem t134245_ok : checkTreeNode 12 85 12 [1,3,11,10,0,5,0,8,6,7,2] [] [] t134245 = true := by
  decide +kernel
def t134244 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134244_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,0,8,6,7,2] [11] [] t134244 = true := by
  decide +kernel
def t134243 : CertTree := (.conflictDup 5 7 7 9)
theorem t134243_ok : checkTreeNode 12 85 12 [1,3,0,8,0,5,11,10,6,7,2] [] [] t134243 = true := by
  decide +kernel
def t134242 : CertTree := (.conflictDup 4 6 7 9)
theorem t134242_ok : checkTreeNode 12 85 12 [1,3,0,8,11,5,0,10,6,7,2] [] [] t134242 = true := by
  decide +kernel
def t134241 : CertTree := (.conflictDup 0 3 8 11)
theorem t134241_ok : checkTreeNode 12 85 12 [1,3,11,8,0,5,0,10,6,7,2] [] [] t134241 = true := by
  decide +kernel
def t134240 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134240_ok : checkTreeNode 12 85 12 [1,3,0,8,0,5,0,10,6,7,2] [11] [] t134240 = true := by
  decide +kernel
def t134239 : CertTree := (.conflictDup 5 7 8 11)
theorem t134239_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,11,7,6,8,2] [] [] t134239 = true := by
  decide +kernel
def t134238 : CertTree := (.conflictDup 4 6 8 11)
theorem t134238_ok : checkTreeNode 12 85 12 [1,3,0,9,11,5,0,7,6,8,2] [] [] t134238 = true := by
  decide +kernel
def t134237 : CertTree := (.conflictDup 1 3 8 10)
theorem t134237_ok : checkTreeNode 12 85 12 [1,3,11,9,0,5,0,7,6,8,2] [] [] t134237 = true := by
  decide +kernel
def t134236 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134236_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,0,7,6,8,2] [11] [] t134236 = true := by
  decide +kernel
def t134235 : CertTree := (.conflictDup 6 8 8 11)
theorem t134235_ok : checkTreeNode 12 85 12 [1,3,0,8,9,5,11,7,6,10,2] [] [] t134235 = true := by
  decide +kernel
def t134234 : CertTree := (.conflictDup 0 4 7 10)
theorem t134234_ok : checkTreeNode 12 85 12 [1,3,11,8,9,5,0,7,6,10,2] [] [] t134234 = true := by
  decide +kernel
def t134233 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134233_ok : checkTreeNode 12 85 12 [1,3,0,8,9,5,0,7,6,10,2] [11] [] t134233 = true := by
  decide +kernel
def t134232 : CertTree := (.advance 5 7 t169559)
theorem t134232_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,7,11,6,8,2] [] [] t134232 = true := by
  dsimp only [t134232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169559_ok]
  decide +kernel
def t134231 : CertTree := (.conflictDup 4 6 8 11)
theorem t134231_ok : checkTreeNode 12 85 12 [1,3,0,9,11,5,7,0,6,8,2] [] [] t134231 = true := by
  decide +kernel
def t134230 : CertTree := (.conflictDup 1 3 8 10)
theorem t134230_ok : checkTreeNode 12 85 12 [1,3,11,9,0,5,7,0,6,8,2] [] [] t134230 = true := by
  decide +kernel
def t134229 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134229_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,7,0,6,8,2] [11] [] t134229 = true := by
  decide +kernel
def t134228 : CertTree := (.advance 5 7 t169558)
theorem t134228_ok : checkTreeNode 12 85 12 [1,3,0,10,8,5,7,0,6,9,2] [] [] t134228 = true := by
  dsimp only [t134228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169558_ok]
  decide +kernel
def t134227 : CertTree := (.conflictDup 5 7 8 11)
theorem t134227_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,11,9,6,8,2] [] [] t134227 = true := by
  decide +kernel
def t134226 : CertTree := (.conflictDup 3 6 7 10)
theorem t134226_ok : checkTreeNode 12 85 12 [1,3,0,11,7,5,0,9,6,8,2] [] [] t134226 = true := by
  decide +kernel
def t134225 : CertTree := (.conflictDup 1 3 8 10)
theorem t134225_ok : checkTreeNode 12 85 12 [1,3,11,0,7,5,0,9,6,8,2] [] [] t134225 = true := by
  decide +kernel
def t134224 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t134224_ok : checkTreeNode 12 85 12 [1,3,0,0,7,5,0,9,6,8,2] [11] [] t134224 = true := by
  decide +kernel
def t134223 : CertTree := (.conflictDup 5 7 8 11)
theorem t134223_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,11,9,6,8,2] [] [] t134223 = true := by
  decide +kernel
def t134222 : CertTree := (.conflictDup 4 6 8 11)
theorem t134222_ok : checkTreeNode 12 85 12 [1,3,0,7,11,5,0,9,6,8,2] [] [] t134222 = true := by
  decide +kernel
def t134221 : CertTree := (.conflictDup 1 3 8 10)
theorem t134221_ok : checkTreeNode 12 85 12 [1,3,11,7,0,5,0,9,6,8,2] [] [] t134221 = true := by
  decide +kernel
def t134220 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134220_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,0,9,6,8,2] [11] [] t134220 = true := by
  decide +kernel
def t134219 : CertTree := (.branch false t169555 [(2,t169556),(4,t169557)])
theorem t134219_ok : checkTreeNode 12 85 12 [1,3,0,7,0,5,8,10,6,9,2] [] [] t134219 = true := by
  dsimp only [t134219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169555_ok,t169556_ok,t169557_ok]
  decide +kernel
def t134218 : CertTree := (.conflictDup 3 7 7 11)
theorem t134218_ok : checkTreeNode 12 85 12 [1,3,0,7,8,5,9,11,6,10,2] [] [] t134218 = true := by
  decide +kernel
def t134217 : CertTree := (.conflictDup 2 4 8 11)
theorem t134217_ok : checkTreeNode 12 85 12 [1,3,11,7,8,5,9,0,6,10,2] [] [] t134217 = true := by
  decide +kernel
def t134216 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t134216_ok : checkTreeNode 12 85 12 [1,3,0,7,8,5,9,0,6,10,2] [11] [] t134216 = true := by
  decide +kernel
def t134215 : CertTree := (.conflictDup 4 6 9 11)
theorem t134215_ok : checkTreeNode 12 85 12 [1,3,0,7,8,5,9,10,6,11,2] [] [] t134215 = true := by
  decide +kernel
def t134214 : CertTree := (.conflictDup 0 5 5 9)
theorem t134214_ok : checkTreeNode 12 85 12 [1,3,11,7,8,5,9,10,6,0,2] [] [] t134214 = true := by
  decide +kernel
def t134213 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t134213_ok : checkTreeNode 12 85 12 [1,3,0,7,8,5,9,10,6,0,2] [11] [] t134213 = true := by
  decide +kernel
def t134212 : CertTree := (.branch false t169551 [(3,t169552),(7,t169553),(9,t169554)])
theorem t134212_ok : checkTreeNode 12 85 12 [1,3,7,0,9,5,8,0,6,0,2] [] [] t134212 = true := by
  dsimp only [t134212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169551_ok,t169552_ok,t169553_ok,t169554_ok]
  decide +kernel
def t134211 : CertTree := (.branch false t169547 [(3,t169548),(6,t169549),(9,t169550)])
theorem t134211_ok : checkTreeNode 12 85 12 [1,3,7,0,8,5,0,9,6,0,2] [] [] t134211 = true := by
  dsimp only [t134211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169547_ok,t169548_ok,t169549_ok,t169550_ok]
  decide +kernel
def t134210 : CertTree := (.branch false t169543 [(3,t169544),(7,t169545),(9,t169546)])
theorem t134210_ok : checkTreeNode 12 85 12 [1,3,7,0,8,5,9,0,6,0,2] [] [] t134210 = true := by
  dsimp only [t134210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169543_ok,t169544_ok,t169545_ok,t169546_ok]
  decide +kernel
def t96051 : CertTree := (.conflictDup 5 7 8 11)
theorem t96051_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,10,8,6,7,2] [] [] t96051 = true := by
  decide +kernel
def t96050 : CertTree := (.conflictDup 4 6 8 11)
theorem t96050_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,0,8,6,7,2] [] [] t96050 = true := by
  decide +kernel
def t96049 : CertTree := (.branch false t134244 [(2,t134245),(4,t134246),(6,t134247)])
theorem t96049_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,0,8,6,7,2] [] [] t96049 = true := by
  dsimp only [t96049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134244_ok,t134245_ok,t134246_ok,t134247_ok]
  decide +kernel
def t96048 : CertTree := (.conflictDup 1 3 8 10)
theorem t96048_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,0,8,6,7,2] [] [] t96048 = true := by
  decide +kernel
def t96047 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t96047_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,0,8,6,7,2] [10] [] t96047 = true := by
  decide +kernel
def t96046 : CertTree := (.branch false t134240 [(2,t134241),(4,t134242),(6,t134243)])
theorem t96046_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,0,10,6,7,2] [] [] t96046 = true := by
  dsimp only [t96046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134240_ok,t134241_ok,t134242_ok,t134243_ok]
  decide +kernel
def t96045 : CertTree := (.conflictDup 5 7 8 11)
theorem t96045_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,10,0,6,7,2] [] [] t96045 = true := by
  decide +kernel
def t96044 : CertTree := (.conflictDup 4 6 8 11)
theorem t96044_ok : checkTreeNode 12 85 11 [1,3,0,8,10,5,0,0,6,7,2] [] [] t96044 = true := by
  decide +kernel
def t96043 : CertTree := (.conflictDup 1 3 8 10)
theorem t96043_ok : checkTreeNode 12 85 11 [1,3,10,8,0,5,0,0,6,7,2] [] [] t96043 = true := by
  decide +kernel
def t96042 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t96042_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,0,0,6,7,2] [10] [] t96042 = true := by
  decide +kernel
def t96041 : CertTree := (.branch false t134236 [(2,t134237),(4,t134238),(6,t134239)])
theorem t96041_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,0,7,6,8,2] [] [] t96041 = true := by
  dsimp only [t96041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134236_ok,t134237_ok,t134238_ok,t134239_ok]
  decide +kernel
def t96040 : CertTree := (.conflictDup 6 8 8 11)
theorem t96040_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,10,7,6,9,2] [] [] t96040 = true := by
  decide +kernel
def t96039 : CertTree := (.conflictDup 4 6 8 10)
theorem t96039_ok : checkTreeNode 12 85 11 [1,3,0,8,10,5,0,7,6,9,2] [] [] t96039 = true := by
  decide +kernel
def t96038 : CertTree := (.conflictDup 0 4 7 10)
theorem t96038_ok : checkTreeNode 12 85 11 [1,3,10,8,0,5,0,7,6,9,2] [] [] t96038 = true := by
  decide +kernel
def t96037 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96037_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,0,7,6,9,2] [10] [] t96037 = true := by
  decide +kernel
def t96036 : CertTree := (.branch false t134233 [(2,t134234),(6,t134235)])
theorem t96036_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,0,7,6,10,2] [] [] t96036 = true := by
  dsimp only [t96036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134233_ok,t134234_ok,t134235_ok]
  decide +kernel
def t96035 : CertTree := (.conflictDup 3 5 6 8)
theorem t96035_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,10,7,6,0,2] [] [] t96035 = true := by
  decide +kernel
def t96034 : CertTree := (.conflictDup 1 3 7 9)
theorem t96034_ok : checkTreeNode 12 85 11 [1,3,10,8,9,5,0,7,6,0,2] [] [] t96034 = true := by
  decide +kernel
def t96033 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96033_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,0,7,6,0,2] [10] [] t96033 = true := by
  decide +kernel
def t96032 : CertTree := (.conflictDup 0 3 9 11)
theorem t96032_ok : checkTreeNode 12 85 11 [1,3,8,0,9,5,0,7,6,10,2] [] [] t96032 = true := by
  decide +kernel
def t96031 : CertTree := (.dual 4999 [(263,p 0x172d4916a40a51c78c41862083102),(1579,p 0xb5282108)] [])
theorem t96031_ok : checkTreeNode 12 85 11 [1,3,8,0,9,5,10,7,6,0,2] [] [] t96031 = true := by
  decide +kernel
def t96030 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t96030_ok : checkTreeNode 12 85 11 [1,3,8,10,9,5,0,7,6,0,2] [] [] t96030 = true := by
  decide +kernel
def t96029 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t96029_ok : checkTreeNode 12 85 11 [1,3,8,0,9,5,0,7,6,0,2] [10] [] t96029 = true := by
  decide +kernel
def t96028 : CertTree := (.branch false t134229 [(2,t134230),(4,t134231),(7,t134232)])
theorem t96028_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,7,0,6,8,2] [] [] t96028 = true := by
  dsimp only [t96028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134229_ok,t134230_ok,t134231_ok,t134232_ok]
  decide +kernel
def t96027 : CertTree := (.conflictDup 6 8 8 11)
theorem t96027_ok : checkTreeNode 12 85 11 [1,3,0,0,8,5,7,10,6,9,2] [] [] t96027 = true := by
  decide +kernel
def t96026 : CertTree := (.advance 9 11 t134228)
theorem t96026_ok : checkTreeNode 12 85 11 [1,3,0,10,8,5,7,0,6,9,2] [] [] t96026 = true := by
  dsimp only [t96026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134228_ok]
  decide +kernel
def t96025 : CertTree := (.conflictDup 1 3 4 6)
theorem t96025_ok : checkTreeNode 12 85 11 [1,3,10,0,8,5,7,0,6,9,2] [] [] t96025 = true := by
  decide +kernel
def t96024 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t96024_ok : checkTreeNode 12 85 11 [1,3,0,0,8,5,7,0,6,9,2] [10] [] t96024 = true := by
  decide +kernel
def t96023 : CertTree := (.conflictDup 5 7 9 11)
theorem t96023_ok : checkTreeNode 12 85 11 [1,3,0,9,8,5,7,0,6,10,2] [] [] t96023 = true := by
  decide +kernel
def t96022 : CertTree := (.conflictDup 3 5 6 8)
theorem t96022_ok : checkTreeNode 12 85 11 [1,3,0,9,8,5,7,10,6,0,2] [] [] t96022 = true := by
  decide +kernel
def t96021 : CertTree := (.conflictDup 1 3 4 6)
theorem t96021_ok : checkTreeNode 12 85 11 [1,3,10,9,8,5,7,0,6,0,2] [] [] t96021 = true := by
  decide +kernel
def t96020 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96020_ok : checkTreeNode 12 85 11 [1,3,0,9,8,5,7,0,6,0,2] [10] [] t96020 = true := by
  decide +kernel
def t96019 : CertTree := (.conflictDup 6 8 8 11)
theorem t96019_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,7,10,6,9,2] [] [] t96019 = true := by
  decide +kernel
def t96018 : CertTree := (.conflictDup 4 6 8 10)
theorem t96018_ok : checkTreeNode 12 85 11 [1,3,0,8,10,5,7,0,6,9,2] [] [] t96018 = true := by
  decide +kernel
def t96017 : CertTree := (.dual 3 [(1,p 0x1321071a2948)] [])
theorem t96017_ok : checkTreeNode 12 85 11 [1,3,10,8,0,5,7,0,6,9,2] [] [] t96017 = true := by
  decide +kernel
def t96016 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t96016_ok : checkTreeNode 12 85 11 [1,3,0,8,0,5,7,0,6,9,2] [10] [] t96016 = true := by
  decide +kernel
def t96015 : CertTree := (.conflictDup 5 7 9 11)
theorem t96015_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,7,0,6,10,2] [] [] t96015 = true := by
  decide +kernel
def t96014 : CertTree := (.conflictDup 3 5 6 8)
theorem t96014_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,7,10,6,0,2] [] [] t96014 = true := by
  decide +kernel
def t96013 : CertTree := (.conflictDup 1 4 4 7)
theorem t96013_ok : checkTreeNode 12 85 11 [1,3,10,8,9,5,7,0,6,0,2] [] [] t96013 = true := by
  decide +kernel
def t96012 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96012_ok : checkTreeNode 12 85 11 [1,3,0,8,9,5,7,0,6,0,2] [10] [] t96012 = true := by
  decide +kernel
def t96011 : CertTree := (.branch false t134224 [(2,t134225),(3,t134226),(6,t134227)])
theorem t96011_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,0,9,6,8,2] [] [] t96011 = true := by
  dsimp only [t96011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134224_ok,t134225_ok,t134226_ok,t134227_ok]
  decide +kernel
def t96010 : CertTree := (.conflictDup 5 7 8 10)
theorem t96010_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,10,8,6,9,2] [] [] t96010 = true := by
  decide +kernel
def t96009 : CertTree := (.conflictDup 3 5 8 11)
theorem t96009_ok : checkTreeNode 12 85 11 [1,3,0,10,7,5,0,8,6,9,2] [] [] t96009 = true := by
  decide +kernel
def t96008 : CertTree := (.conflictDup 0 3 7 9)
theorem t96008_ok : checkTreeNode 12 85 11 [1,3,10,0,7,5,0,8,6,9,2] [] [] t96008 = true := by
  decide +kernel
def t96007 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t96007_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,0,8,6,9,2] [10] [] t96007 = true := by
  decide +kernel
def t96006 : CertTree := (.conflictDup 4 6 9 11)
theorem t96006_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,0,8,6,10,2] [] [] t96006 = true := by
  decide +kernel
def t96005 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t96005_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,10,8,6,0,2] [] [] t96005 = true := by
  decide +kernel
def t96004 : CertTree := (.conflictDup 0 3 7 9)
theorem t96004_ok : checkTreeNode 12 85 11 [1,3,10,9,7,5,0,8,6,0,2] [] [] t96004 = true := by
  decide +kernel
def t96003 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t96003_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,0,8,6,0,2] [10] [] t96003 = true := by
  decide +kernel
def t96002 : CertTree := (.dual 10001 [(1429,p 0xd24318818c2),(4285,p 0x1218c6)] [])
theorem t96002_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,8,10,6,9,2] [] [] t96002 = true := by
  decide +kernel
def t96001 : CertTree := (.conflictDup 3 5 8 11)
theorem t96001_ok : checkTreeNode 12 85 11 [1,3,0,10,7,5,8,0,6,9,2] [] [] t96001 = true := by
  decide +kernel
def t96000 : CertTree := (.conflictDup 1 3 5 7)
theorem t96000_ok : checkTreeNode 12 85 11 [1,3,10,0,7,5,8,0,6,9,2] [] [] t96000 = true := by
  decide +kernel
def t95999 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t95999_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,8,0,6,9,2] [10] [] t95999 = true := by
  decide +kernel
def t95998 : CertTree := (.conflictDup 4 6 9 11)
theorem t95998_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,8,9,6,10,2] [] [] t95998 = true := by
  decide +kernel
def t95997 : CertTree := (.conflictDup 3 5 6 8)
theorem t95997_ok : checkTreeNode 12 85 11 [1,3,0,10,7,5,8,9,6,0,2] [] [] t95997 = true := by
  decide +kernel
def t95996 : CertTree := (.conflictDup 1 3 5 7)
theorem t95996_ok : checkTreeNode 12 85 11 [1,3,10,0,7,5,8,9,6,0,2] [] [] t95996 = true := by
  decide +kernel
def t95995 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t95995_ok : checkTreeNode 12 85 11 [1,3,0,0,7,5,8,9,6,0,2] [10] [] t95995 = true := by
  decide +kernel
def t95994 : CertTree := (.conflictDup 4 6 9 11)
theorem t95994_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,8,0,6,10,2] [] [] t95994 = true := by
  decide +kernel
def t95993 : CertTree := (.conflictDup 3 5 7 9)
theorem t95993_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,8,10,6,0,2] [] [] t95993 = true := by
  decide +kernel
def t95992 : CertTree := (.conflictDup 1 3 5 7)
theorem t95992_ok : checkTreeNode 12 85 11 [1,3,10,9,7,5,8,0,6,0,2] [] [] t95992 = true := by
  decide +kernel
def t95991 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95991_ok : checkTreeNode 12 85 11 [1,3,0,9,7,5,8,0,6,0,2] [10] [] t95991 = true := by
  decide +kernel
def t95990 : CertTree := (.conflictDup 4 6 9 11)
theorem t95990_ok : checkTreeNode 12 85 11 [1,3,0,8,7,5,9,0,6,10,2] [] [] t95990 = true := by
  decide +kernel
def t95989 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t95989_ok : checkTreeNode 12 85 11 [1,3,0,8,7,5,9,10,6,0,2] [] [] t95989 = true := by
  decide +kernel
def t95988 : CertTree := (.conflictDup 0 3 5 7)
theorem t95988_ok : checkTreeNode 12 85 11 [1,3,10,8,7,5,9,0,6,0,2] [] [] t95988 = true := by
  decide +kernel
def t95987 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95987_ok : checkTreeNode 12 85 11 [1,3,0,8,7,5,9,0,6,0,2] [10] [] t95987 = true := by
  decide +kernel
def t95986 : CertTree := (.branch false t134220 [(2,t134221),(4,t134222),(6,t134223)])
theorem t95986_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,0,9,6,8,2] [] [] t95986 = true := by
  dsimp only [t95986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134220_ok,t134221_ok,t134222_ok,t134223_ok]
  decide +kernel
def t95985 : CertTree := (.conflictDup 5 7 8 10)
theorem t95985_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,10,8,6,9,2] [] [] t95985 = true := by
  decide +kernel
def t95984 : CertTree := (.conflictDup 3 5 8 11)
theorem t95984_ok : checkTreeNode 12 85 11 [1,3,0,7,10,5,0,8,6,9,2] [] [] t95984 = true := by
  decide +kernel
def t95983 : CertTree := (.conflictDup 2 4 8 11)
theorem t95983_ok : checkTreeNode 12 85 11 [1,3,10,7,0,5,0,8,6,9,2] [] [] t95983 = true := by
  decide +kernel
def t95982 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95982_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,0,8,6,9,2] [10] [] t95982 = true := by
  decide +kernel
def t95981 : CertTree := (.advance 9 11 t134219)
theorem t95981_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,8,10,6,9,2] [] [] t95981 = true := by
  dsimp only [t95981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134219_ok]
  decide +kernel
def t95980 : CertTree := (.conflictDup 3 5 8 11)
theorem t95980_ok : checkTreeNode 12 85 11 [1,3,0,7,10,5,8,0,6,9,2] [] [] t95980 = true := by
  decide +kernel
def t95979 : CertTree := (.conflictDup 2 4 8 11)
theorem t95979_ok : checkTreeNode 12 85 11 [1,3,10,7,0,5,8,0,6,9,2] [] [] t95979 = true := by
  decide +kernel
def t95978 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t95978_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,8,0,6,9,2] [10] [] t95978 = true := by
  decide +kernel
def t95977 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t95977_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,8,9,6,10,2] [] [] t95977 = true := by
  decide +kernel
def t95976 : CertTree := (.conflictDup 4 6 7 9)
theorem t95976_ok : checkTreeNode 12 85 11 [1,3,0,7,10,5,8,9,6,0,2] [] [] t95976 = true := by
  decide +kernel
def t95975 : CertTree := (.conflictDup 2 4 6 8)
theorem t95975_ok : checkTreeNode 12 85 11 [1,3,10,7,0,5,8,9,6,0,2] [] [] t95975 = true := by
  decide +kernel
def t95974 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t95974_ok : checkTreeNode 12 85 11 [1,3,0,7,0,5,8,9,6,0,2] [10] [] t95974 = true := by
  decide +kernel
def t95973 : CertTree := (.conflictDup 3 5 8 10)
theorem t95973_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,8,0,6,10,2] [] [] t95973 = true := by
  decide +kernel
def t95972 : CertTree := (.conflictDup 3 5 7 9)
theorem t95972_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,8,10,6,0,2] [] [] t95972 = true := by
  decide +kernel
def t95971 : CertTree := (.conflictDup 1 3 5 7)
theorem t95971_ok : checkTreeNode 12 85 11 [1,3,10,7,9,5,8,0,6,0,2] [] [] t95971 = true := by
  decide +kernel
def t95970 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95970_ok : checkTreeNode 12 85 11 [1,3,0,7,9,5,8,0,6,0,2] [10] [] t95970 = true := by
  decide +kernel
def t95969 : CertTree := (.branch false t134216 [(2,t134217),(7,t134218)])
theorem t95969_ok : checkTreeNode 12 85 11 [1,3,0,7,8,5,9,0,6,10,2] [] [] t95969 = true := by
  dsimp only [t95969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134216_ok,t134217_ok,t134218_ok]
  decide +kernel
def t95968 : CertTree := (.branch false t134213 [(2,t134214),(9,t134215)])
theorem t95968_ok : checkTreeNode 12 85 11 [1,3,0,7,8,5,9,10,6,0,2] [] [] t95968 = true := by
  dsimp only [t95968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134213_ok,t134214_ok,t134215_ok]
  decide +kernel
def t95967 : CertTree := (.conflictDup 0 3 5 7)
theorem t95967_ok : checkTreeNode 12 85 11 [1,3,10,7,8,5,9,0,6,0,2] [] [] t95967 = true := by
  decide +kernel
def t95966 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95966_ok : checkTreeNode 12 85 11 [1,3,0,7,8,5,9,0,6,0,2] [10] [] t95966 = true := by
  decide +kernel
def t95965 : CertTree := (.advance 0 3 t134212)
theorem t95965_ok : checkTreeNode 12 85 11 [1,3,7,0,9,5,8,0,6,0,2] [] [] t95965 = true := by
  dsimp only [t95965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134212_ok]
  decide +kernel
def t95964 : CertTree := (.advance 0 3 t134211)
theorem t95964_ok : checkTreeNode 12 85 11 [1,3,7,0,8,5,0,9,6,0,2] [] [] t95964 = true := by
  dsimp only [t95964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134211_ok]
  decide +kernel
def t95963 : CertTree := (.advance 0 3 t134210)
theorem t95963_ok : checkTreeNode 12 85 11 [1,3,7,0,8,5,9,0,6,0,2] [] [] t95963 = true := by
  dsimp only [t95963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134210_ok]
  decide +kernel
def t58737 : CertTree := (.branch false t96047 [(2,t96048),(3,t96049),(4,t96050),(6,t96051)])
theorem t58737_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,0,8,6,7,2] [] [] t58737 = true := by
  dsimp only [t58737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96047_ok,t96048_ok,t96049_ok,t96050_ok,t96051_ok]
  decide +kernel
def t58736 : CertTree := (.branch false t96042 [(2,t96043),(4,t96044),(6,t96045),(7,t96046)])
theorem t58736_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,0,0,6,7,2] [] [] t58736 = true := by
  dsimp only [t58736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96042_ok,t96043_ok,t96044_ok,t96045_ok,t96046_ok]
  decide +kernel
def t58735 : CertTree := (.conflictDup 6 8 8 11)
theorem t58735_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,9,7,6,8,2] [] [] t58735 = true := by
  decide +kernel
def t58734 : CertTree := (.conflictDup 4 6 8 10)
theorem t58734_ok : checkTreeNode 12 85 10 [1,3,0,0,9,5,0,7,6,8,2] [] [] t58734 = true := by
  decide +kernel
def t58733 : CertTree := (.advance 9 11 t96041)
theorem t58733_ok : checkTreeNode 12 85 10 [1,3,0,9,0,5,0,7,6,8,2] [] [] t58733 = true := by
  dsimp only [t58733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96041_ok]
  decide +kernel
def t58732 : CertTree := (.conflictDup 0 3 7 9)
theorem t58732_ok : checkTreeNode 12 85 10 [1,3,9,0,0,5,0,7,6,8,2] [] [] t58732 = true := by
  decide +kernel
def t58731 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t58731_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,0,7,6,8,2] [9] [] t58731 = true := by
  decide +kernel
def t58730 : CertTree := (.branch false t96037 [(2,t96038),(4,t96039),(6,t96040)])
theorem t58730_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,0,7,6,9,2] [] [] t58730 = true := by
  dsimp only [t58730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96037_ok,t96038_ok,t96039_ok,t96040_ok]
  decide +kernel
def t58729 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t58729_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,9,7,6,0,2] [] [] t58729 = true := by
  decide +kernel
def t58728 : CertTree := (.branch false t96033 [(2,t96034),(6,t96035),(9,t96036)])
theorem t58728_ok : checkTreeNode 12 85 10 [1,3,0,8,9,5,0,7,6,0,2] [] [] t58728 = true := by
  dsimp only [t58728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96033_ok,t96034_ok,t96035_ok,t96036_ok]
  decide +kernel
def t58727 : CertTree := (.conflictDup 0 3 7 9)
theorem t58727_ok : checkTreeNode 12 85 10 [1,3,9,8,0,5,0,7,6,0,2] [] [] t58727 = true := by
  decide +kernel
def t58726 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t58726_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,0,7,6,0,2] [9] [] t58726 = true := by
  decide +kernel
def t58725 : CertTree := (.conflictDup 1 3 9 11)
theorem t58725_ok : checkTreeNode 12 85 10 [1,3,8,0,0,5,0,7,6,9,2] [] [] t58725 = true := by
  decide +kernel
def t58724 : CertTree := (.dual 10001 [(1667,p 0x172d491e58841842082102),(1666,p 0x2d4a1a2108)] [])
theorem t58724_ok : checkTreeNode 12 85 10 [1,3,8,0,0,5,9,7,6,0,2] [] [] t58724 = true := by
  decide +kernel
def t58723 : CertTree := (.branch false t96029 [(3,t96030),(6,t96031),(9,t96032)])
theorem t58723_ok : checkTreeNode 12 85 10 [1,3,8,0,9,5,0,7,6,0,2] [] [] t58723 = true := by
  dsimp only [t58723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96029_ok,t96030_ok,t96031_ok,t96032_ok]
  decide +kernel
def t58722 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t58722_ok : checkTreeNode 12 85 10 [1,3,8,9,0,5,0,7,6,0,2] [] [] t58722 = true := by
  decide +kernel
def t58721 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t58721_ok : checkTreeNode 12 85 10 [1,3,8,0,0,5,0,7,6,0,2] [9] [] t58721 = true := by
  decide +kernel
def t58720 : CertTree := (.conflictDup 6 8 8 11)
theorem t58720_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,7,9,6,8,2] [] [] t58720 = true := by
  decide +kernel
def t58719 : CertTree := (.conflictDup 4 6 8 10)
theorem t58719_ok : checkTreeNode 12 85 10 [1,3,0,0,9,5,7,0,6,8,2] [] [] t58719 = true := by
  decide +kernel
def t58718 : CertTree := (.advance 9 11 t96028)
theorem t58718_ok : checkTreeNode 12 85 10 [1,3,0,9,0,5,7,0,6,8,2] [] [] t58718 = true := by
  dsimp only [t58718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96028_ok]
  decide +kernel
def t58717 : CertTree := (.conflictDup 1 3 5 7)
theorem t58717_ok : checkTreeNode 12 85 10 [1,3,9,0,0,5,7,0,6,8,2] [] [] t58717 = true := by
  decide +kernel
def t58716 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t58716_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,7,0,6,8,2] [9] [] t58716 = true := by
  decide +kernel
def t58715 : CertTree := (.branch false t96024 [(2,t96025),(3,t96026),(7,t96027)])
theorem t58715_ok : checkTreeNode 12 85 10 [1,3,0,0,8,5,7,0,6,9,2] [] [] t58715 = true := by
  dsimp only [t58715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96024_ok,t96025_ok,t96026_ok,t96027_ok]
  decide +kernel
def t58714 : CertTree := (.dual 10006 [(556,p 0x5cb5245a902d4716a31134618830c2),(1111,p 0xb96a48b1c318818c2)] [])
theorem t58714_ok : checkTreeNode 12 85 10 [1,3,0,0,8,5,7,9,6,0,2] [] [] t58714 = true := by
  decide +kernel
def t58713 : CertTree := (.branch false t96020 [(2,t96021),(7,t96022),(9,t96023)])
theorem t58713_ok : checkTreeNode 12 85 10 [1,3,0,9,8,5,7,0,6,0,2] [] [] t58713 = true := by
  dsimp only [t58713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96020_ok,t96021_ok,t96022_ok,t96023_ok]
  decide +kernel
def t58712 : CertTree := (.conflictDup 1 3 5 7)
theorem t58712_ok : checkTreeNode 12 85 10 [1,3,9,0,8,5,7,0,6,0,2] [] [] t58712 = true := by
  decide +kernel
def t58711 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58711_ok : checkTreeNode 12 85 10 [1,3,0,0,8,5,7,0,6,0,2] [9] [] t58711 = true := by
  decide +kernel
def t58710 : CertTree := (.branch false t96016 [(2,t96017),(4,t96018),(7,t96019)])
theorem t58710_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,7,0,6,9,2] [] [] t58710 = true := by
  dsimp only [t58710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96016_ok,t96017_ok,t96018_ok,t96019_ok]
  decide +kernel
def t58709 : CertTree := (.dual 10002 [(833,p 0x2e5a922d4822394824418820c2),(834,p 0x2e5a922d481e314824418820c2)] [])
theorem t58709_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,7,9,6,0,2] [] [] t58709 = true := by
  decide +kernel
def t58708 : CertTree := (.branch false t96012 [(2,t96013),(7,t96014),(9,t96015)])
theorem t58708_ok : checkTreeNode 12 85 10 [1,3,0,8,9,5,7,0,6,0,2] [] [] t58708 = true := by
  dsimp only [t58708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96012_ok,t96013_ok,t96014_ok,t96015_ok]
  decide +kernel
def t58707 : CertTree := (.conflictDup 1 3 5 7)
theorem t58707_ok : checkTreeNode 12 85 10 [1,3,9,8,0,5,7,0,6,0,2] [] [] t58707 = true := by
  decide +kernel
def t58706 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t58706_ok : checkTreeNode 12 85 10 [1,3,0,8,0,5,7,0,6,0,2] [9] [] t58706 = true := by
  decide +kernel
def t58705 : CertTree := (.advance 9 11 t96011)
theorem t58705_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,9,6,8,2] [] [] t58705 = true := by
  dsimp only [t58705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96011_ok]
  decide +kernel
def t58704 : CertTree := (.conflictDup 5 7 8 10)
theorem t58704_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,9,0,6,8,2] [] [] t58704 = true := by
  decide +kernel
def t58703 : CertTree := (.conflictDup 3 5 8 11)
theorem t58703_ok : checkTreeNode 12 85 10 [1,3,0,9,7,5,0,0,6,8,2] [] [] t58703 = true := by
  decide +kernel
def t58702 : CertTree := (.conflictDup 1 3 4 6)
theorem t58702_ok : checkTreeNode 12 85 10 [1,3,9,0,7,5,0,0,6,8,2] [] [] t58702 = true := by
  decide +kernel
def t58701 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t58701_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,0,6,8,2] [9] [] t58701 = true := by
  decide +kernel
def t58700 : CertTree := (.branch false t96007 [(2,t96008),(3,t96009),(6,t96010)])
theorem t58700_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,8,6,9,2] [] [] t58700 = true := by
  dsimp only [t58700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96007_ok,t96008_ok,t96009_ok,t96010_ok]
  decide +kernel
def t58699 : CertTree := (.conflictDup 5 7 7 9)
theorem t58699_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,9,8,6,0,2] [] [] t58699 = true := by
  decide +kernel
def t58698 : CertTree := (.branch false t96003 [(2,t96004),(6,t96005),(9,t96006)])
theorem t58698_ok : checkTreeNode 12 85 10 [1,3,0,9,7,5,0,8,6,0,2] [] [] t58698 = true := by
  dsimp only [t58698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96003_ok,t96004_ok,t96005_ok,t96006_ok]
  decide +kernel
def t58697 : CertTree := (.conflictDup 1 3 4 6)
theorem t58697_ok : checkTreeNode 12 85 10 [1,3,9,0,7,5,0,8,6,0,2] [] [] t58697 = true := by
  decide +kernel
def t58696 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t58696_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,0,8,6,0,2] [9] [] t58696 = true := by
  decide +kernel
def t58695 : CertTree := (.branch false t95999 [(2,t96000),(3,t96001),(7,t96002)])
theorem t58695_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,8,0,6,9,2] [] [] t58695 = true := by
  dsimp only [t58695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95999_ok,t96000_ok,t96001_ok,t96002_ok]
  decide +kernel
def t58694 : CertTree := (.branch false t95995 [(2,t95996),(3,t95997),(9,t95998)])
theorem t58694_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,8,9,6,0,2] [] [] t58694 = true := by
  dsimp only [t58694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95995_ok,t95996_ok,t95997_ok,t95998_ok]
  decide +kernel
def t58693 : CertTree := (.branch false t95991 [(2,t95992),(7,t95993),(9,t95994)])
theorem t58693_ok : checkTreeNode 12 85 10 [1,3,0,9,7,5,8,0,6,0,2] [] [] t58693 = true := by
  dsimp only [t58693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95991_ok,t95992_ok,t95993_ok,t95994_ok]
  decide +kernel
def t58692 : CertTree := (.conflictDup 0 3 5 7)
theorem t58692_ok : checkTreeNode 12 85 10 [1,3,9,0,7,5,8,0,6,0,2] [] [] t58692 = true := by
  decide +kernel
def t58691 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58691_ok : checkTreeNode 12 85 10 [1,3,0,0,7,5,8,0,6,0,2] [9] [] t58691 = true := by
  decide +kernel
def t58690 : CertTree := (.conflictDup 3 5 8 10)
theorem t58690_ok : checkTreeNode 12 85 10 [1,3,0,8,7,5,0,0,6,9,2] [] [] t58690 = true := by
  decide +kernel
def t58689 : CertTree := (.conflictDup 3 5 7 9)
theorem t58689_ok : checkTreeNode 12 85 10 [1,3,0,8,7,5,0,9,6,0,2] [] [] t58689 = true := by
  decide +kernel
def t58688 : CertTree := (.branch false t95987 [(2,t95988),(7,t95989),(9,t95990)])
theorem t58688_ok : checkTreeNode 12 85 10 [1,3,0,8,7,5,9,0,6,0,2] [] [] t58688 = true := by
  dsimp only [t58688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95987_ok,t95988_ok,t95989_ok,t95990_ok]
  decide +kernel
def t58687 : CertTree := (.conflictDup 1 3 4 6)
theorem t58687_ok : checkTreeNode 12 85 10 [1,3,9,8,7,5,0,0,6,0,2] [] [] t58687 = true := by
  decide +kernel
def t58686 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t58686_ok : checkTreeNode 12 85 10 [1,3,0,8,7,5,0,0,6,0,2] [9] [] t58686 = true := by
  decide +kernel
def t58685 : CertTree := (.advance 9 11 t95986)
theorem t58685_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,9,6,8,2] [] [] t58685 = true := by
  dsimp only [t58685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95986_ok]
  decide +kernel
def t58684 : CertTree := (.conflictDup 5 7 8 10)
theorem t58684_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,9,0,6,8,2] [] [] t58684 = true := by
  decide +kernel
def t58683 : CertTree := (.conflictDup 3 5 8 11)
theorem t58683_ok : checkTreeNode 12 85 10 [1,3,0,7,9,5,0,0,6,8,2] [] [] t58683 = true := by
  decide +kernel
def t58682 : CertTree := (.conflictDup 2 4 8 11)
theorem t58682_ok : checkTreeNode 12 85 10 [1,3,9,7,0,5,0,0,6,8,2] [] [] t58682 = true := by
  decide +kernel
def t58681 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t58681_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,0,6,8,2] [9] [] t58681 = true := by
  decide +kernel
def t58680 : CertTree := (.branch false t95982 [(2,t95983),(4,t95984),(6,t95985)])
theorem t58680_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,8,6,9,2] [] [] t58680 = true := by
  dsimp only [t58680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95982_ok,t95983_ok,t95984_ok,t95985_ok]
  decide +kernel
def t58679 : CertTree := (.conflictDup 5 7 7 9)
theorem t58679_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,9,8,6,0,2] [] [] t58679 = true := by
  decide +kernel
def t58678 : CertTree := (.conflictDup 4 6 7 9)
theorem t58678_ok : checkTreeNode 12 85 10 [1,3,0,7,9,5,0,8,6,0,2] [] [] t58678 = true := by
  decide +kernel
def t58677 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t58677_ok : checkTreeNode 12 85 10 [1,3,9,7,0,5,0,8,6,0,2] [] [] t58677 = true := by
  decide +kernel
def t58676 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t58676_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,0,8,6,0,2] [9] [] t58676 = true := by
  decide +kernel
def t58675 : CertTree := (.branch false t95978 [(2,t95979),(4,t95980),(7,t95981)])
theorem t58675_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,8,0,6,9,2] [] [] t58675 = true := by
  dsimp only [t58675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95978_ok,t95979_ok,t95980_ok,t95981_ok]
  decide +kernel
def t58674 : CertTree := (.branch false t95974 [(2,t95975),(4,t95976),(9,t95977)])
theorem t58674_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,8,9,6,0,2] [] [] t58674 = true := by
  dsimp only [t58674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95974_ok,t95975_ok,t95976_ok,t95977_ok]
  decide +kernel
def t58673 : CertTree := (.branch false t95970 [(2,t95971),(7,t95972),(9,t95973)])
theorem t58673_ok : checkTreeNode 12 85 10 [1,3,0,7,9,5,8,0,6,0,2] [] [] t58673 = true := by
  dsimp only [t58673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95970_ok,t95971_ok,t95972_ok,t95973_ok]
  decide +kernel
def t58672 : CertTree := (.conflictDup 0 3 5 7)
theorem t58672_ok : checkTreeNode 12 85 10 [1,3,9,7,0,5,8,0,6,0,2] [] [] t58672 = true := by
  decide +kernel
def t58671 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t58671_ok : checkTreeNode 12 85 10 [1,3,0,7,0,5,8,0,6,0,2] [9] [] t58671 = true := by
  decide +kernel
def t58670 : CertTree := (.conflictDup 3 5 8 10)
theorem t58670_ok : checkTreeNode 12 85 10 [1,3,0,7,8,5,0,0,6,9,2] [] [] t58670 = true := by
  decide +kernel
def t58669 : CertTree := (.conflictDup 3 5 7 9)
theorem t58669_ok : checkTreeNode 12 85 10 [1,3,0,7,8,5,0,9,6,0,2] [] [] t58669 = true := by
  decide +kernel
def t58668 : CertTree := (.branch false t95966 [(2,t95967),(7,t95968),(9,t95969)])
theorem t58668_ok : checkTreeNode 12 85 10 [1,3,0,7,8,5,9,0,6,0,2] [] [] t58668 = true := by
  dsimp only [t58668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95966_ok,t95967_ok,t95968_ok,t95969_ok]
  decide +kernel
def t58667 : CertTree := (.conflictDup 0 3 4 6)
theorem t58667_ok : checkTreeNode 12 85 10 [1,3,9,7,8,5,0,0,6,0,2] [] [] t58667 = true := by
  decide +kernel
def t58666 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t58666_ok : checkTreeNode 12 85 10 [1,3,0,7,8,5,0,0,6,0,2] [9] [] t58666 = true := by
  decide +kernel
def t58665 : CertTree := (.conflictDup 0 3 9 11)
theorem t58665_ok : checkTreeNode 12 85 10 [1,3,7,0,0,5,0,8,6,9,2] [] [] t58665 = true := by
  decide +kernel
def t58664 : CertTree := (.conflictDup 5 7 7 9)
theorem t58664_ok : checkTreeNode 12 85 10 [1,3,7,0,0,5,9,8,6,0,2] [] [] t58664 = true := by
  decide +kernel
def t58663 : CertTree := (.conflictDup 4 6 7 9)
theorem t58663_ok : checkTreeNode 12 85 10 [1,3,7,0,9,5,0,8,6,0,2] [] [] t58663 = true := by
  decide +kernel
def t58662 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t58662_ok : checkTreeNode 12 85 10 [1,3,7,9,0,5,0,8,6,0,2] [] [] t58662 = true := by
  decide +kernel
def t58661 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t58661_ok : checkTreeNode 12 85 10 [1,3,7,0,0,5,0,8,6,0,2] [9] [] t58661 = true := by
  decide +kernel
def t58660 : CertTree := (.conflictDup 0 3 9 11)
theorem t58660_ok : checkTreeNode 12 85 10 [1,3,7,0,0,5,8,0,6,9,2] [] [] t58660 = true := by
  decide +kernel
def t58659 : CertTree := (.dual 10001 [(1667,p 0x172d491e58841842082102),(1666,p 0x2d4a1a2108)] [])
theorem t58659_ok : checkTreeNode 12 85 10 [1,3,7,0,0,5,8,9,6,0,2] [] [] t58659 = true := by
  decide +kernel
def t58658 : CertTree := (.advance 1 3 t95965)
theorem t58658_ok : checkTreeNode 12 85 10 [1,3,7,0,9,5,8,0,6,0,2] [] [] t58658 = true := by
  dsimp only [t58658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95965_ok]
  decide +kernel
def t58657 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t58657_ok : checkTreeNode 12 85 10 [1,3,7,9,0,5,8,0,6,0,2] [] [] t58657 = true := by
  decide +kernel
def t58656 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t58656_ok : checkTreeNode 12 85 10 [1,3,7,0,0,5,8,0,6,0,2] [9] [] t58656 = true := by
  decide +kernel
def t58655 : CertTree := (.conflictDup 0 3 9 11)
theorem t58655_ok : checkTreeNode 12 85 10 [1,3,7,0,8,5,0,0,6,9,2] [] [] t58655 = true := by
  decide +kernel
def t58654 : CertTree := (.advance 1 3 t95964)
theorem t58654_ok : checkTreeNode 12 85 10 [1,3,7,0,8,5,0,9,6,0,2] [] [] t58654 = true := by
  dsimp only [t58654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95964_ok]
  decide +kernel
def t58653 : CertTree := (.advance 1 3 t95963)
theorem t58653_ok : checkTreeNode 12 85 10 [1,3,7,0,8,5,9,0,6,0,2] [] [] t58653 = true := by
  dsimp only [t58653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95963_ok]
  decide +kernel
def t58652 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t58652_ok : checkTreeNode 12 85 10 [1,3,7,9,8,5,0,0,6,0,2] [] [] t58652 = true := by
  decide +kernel
def t58651 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t58651_ok : checkTreeNode 12 85 10 [1,3,7,0,8,5,0,0,6,0,2] [9] [] t58651 = true := by
  decide +kernel
def t31166 : CertTree := (.advance 9 11 t58737)
theorem t31166_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,8,6,7,2] [] [] t31166 = true := by
  dsimp only [t31166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58737_ok]
  decide +kernel
def t31165 : CertTree := (.conflictDup 5 7 8 10)
theorem t31165_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,8,0,6,7,2] [] [] t31165 = true := by
  decide +kernel
def t31164 : CertTree := (.conflictDup 4 6 8 10)
theorem t31164_ok : checkTreeNode 12 85 9 [1,3,0,0,8,5,0,0,6,7,2] [] [] t31164 = true := by
  decide +kernel
def t31163 : CertTree := (.advance 9 11 t58736)
theorem t31163_ok : checkTreeNode 12 85 9 [1,3,0,8,0,5,0,0,6,7,2] [] [] t31163 = true := by
  dsimp only [t31163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58736_ok]
  decide +kernel
def t31162 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t31162_ok : checkTreeNode 12 85 9 [1,3,8,0,0,5,0,0,6,7,2] [] [] t31162 = true := by
  decide +kernel
def t31161 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t31161_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,0,6,7,2] [8] [] t31161 = true := by
  decide +kernel
def t31160 : CertTree := (.branch false t58731 [(2,t58732),(3,t58733),(4,t58734),(6,t58735)])
theorem t31160_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,7,6,8,2] [] [] t31160 = true := by
  dsimp only [t31160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58731_ok,t58732_ok,t58733_ok,t58734_ok,t58735_ok]
  decide +kernel
def t31159 : CertTree := (.conflictDup 5 7 7 9)
theorem t31159_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,8,7,6,0,2] [] [] t31159 = true := by
  decide +kernel
def t31158 : CertTree := (.conflictDup 4 6 7 9)
theorem t31158_ok : checkTreeNode 12 85 9 [1,3,0,0,8,5,0,7,6,0,2] [] [] t31158 = true := by
  decide +kernel
def t31157 : CertTree := (.branch false t58726 [(2,t58727),(4,t58728),(6,t58729),(9,t58730)])
theorem t31157_ok : checkTreeNode 12 85 9 [1,3,0,8,0,5,0,7,6,0,2] [] [] t31157 = true := by
  dsimp only [t31157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58726_ok,t58727_ok,t58728_ok,t58729_ok,t58730_ok]
  decide +kernel
def t31156 : CertTree := (.branch false t58721 [(3,t58722),(4,t58723),(6,t58724),(9,t58725)])
theorem t31156_ok : checkTreeNode 12 85 9 [1,3,8,0,0,5,0,7,6,0,2] [] [] t31156 = true := by
  dsimp only [t31156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58721_ok,t58722_ok,t58723_ok,t58724_ok,t58725_ok]
  decide +kernel
def t31155 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t31155_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,7,6,0,2] [8] [] t31155 = true := by
  decide +kernel
def t31154 : CertTree := (.branch false t58716 [(2,t58717),(3,t58718),(4,t58719),(7,t58720)])
theorem t31154_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,7,0,6,8,2] [] [] t31154 = true := by
  dsimp only [t31154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58716_ok,t58717_ok,t58718_ok,t58719_ok,t58720_ok]
  decide +kernel
def t31153 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t31153_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,7,8,6,0,2] [] [] t31153 = true := by
  decide +kernel
def t31152 : CertTree := (.branch false t58711 [(2,t58712),(3,t58713),(7,t58714),(9,t58715)])
theorem t31152_ok : checkTreeNode 12 85 9 [1,3,0,0,8,5,7,0,6,0,2] [] [] t31152 = true := by
  dsimp only [t31152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58711_ok,t58712_ok,t58713_ok,t58714_ok,t58715_ok]
  decide +kernel
def t31151 : CertTree := (.branch false t58706 [(2,t58707),(4,t58708),(7,t58709),(9,t58710)])
theorem t31151_ok : checkTreeNode 12 85 9 [1,3,0,8,0,5,7,0,6,0,2] [] [] t31151 = true := by
  dsimp only [t31151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58706_ok,t58707_ok,t58708_ok,t58709_ok,t58710_ok]
  decide +kernel
def t31150 : CertTree := (.conflictDup 0 3 5 7)
theorem t31150_ok : checkTreeNode 12 85 9 [1,3,8,0,0,5,7,0,6,0,2] [] [] t31150 = true := by
  decide +kernel
def t31149 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t31149_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,7,0,6,0,2] [8] [] t31149 = true := by
  decide +kernel
def t31148 : CertTree := (.branch false t58701 [(2,t58702),(3,t58703),(6,t58704),(7,t58705)])
theorem t31148_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,0,0,6,8,2] [] [] t31148 = true := by
  dsimp only [t31148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58701_ok,t58702_ok,t58703_ok,t58704_ok,t58705_ok]
  decide +kernel
def t31147 : CertTree := (.branch false t58696 [(2,t58697),(3,t58698),(6,t58699),(9,t58700)])
theorem t31147_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,0,8,6,0,2] [] [] t31147 = true := by
  dsimp only [t31147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58696_ok,t58697_ok,t58698_ok,t58699_ok,t58700_ok]
  decide +kernel
def t31146 : CertTree := (.branch false t58691 [(2,t58692),(3,t58693),(7,t58694),(9,t58695)])
theorem t31146_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,8,0,6,0,2] [] [] t31146 = true := by
  dsimp only [t31146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58691_ok,t58692_ok,t58693_ok,t58694_ok,t58695_ok]
  decide +kernel
def t31145 : CertTree := (.branch false t58686 [(2,t58687),(6,t58688),(7,t58689),(9,t58690)])
theorem t31145_ok : checkTreeNode 12 85 9 [1,3,0,8,7,5,0,0,6,0,2] [] [] t31145 = true := by
  dsimp only [t31145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58686_ok,t58687_ok,t58688_ok,t58689_ok,t58690_ok]
  decide +kernel
def t31144 : CertTree := (.conflictDup 0 3 4 6)
theorem t31144_ok : checkTreeNode 12 85 9 [1,3,8,0,7,5,0,0,6,0,2] [] [] t31144 = true := by
  decide +kernel
def t31143 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t31143_ok : checkTreeNode 12 85 9 [1,3,0,0,7,5,0,0,6,0,2] [8] [] t31143 = true := by
  decide +kernel
def t31142 : CertTree := (.branch false t58681 [(2,t58682),(4,t58683),(6,t58684),(7,t58685)])
theorem t31142_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,0,0,6,8,2] [] [] t31142 = true := by
  dsimp only [t31142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58681_ok,t58682_ok,t58683_ok,t58684_ok,t58685_ok]
  decide +kernel
def t31141 : CertTree := (.branch false t58676 [(2,t58677),(4,t58678),(6,t58679),(9,t58680)])
theorem t31141_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,0,8,6,0,2] [] [] t31141 = true := by
  dsimp only [t31141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58676_ok,t58677_ok,t58678_ok,t58679_ok,t58680_ok]
  decide +kernel
def t31140 : CertTree := (.branch false t58671 [(2,t58672),(4,t58673),(7,t58674),(9,t58675)])
theorem t31140_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,8,0,6,0,2] [] [] t31140 = true := by
  dsimp only [t31140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58671_ok,t58672_ok,t58673_ok,t58674_ok,t58675_ok]
  decide +kernel
def t31139 : CertTree := (.branch false t58666 [(2,t58667),(6,t58668),(7,t58669),(9,t58670)])
theorem t31139_ok : checkTreeNode 12 85 9 [1,3,0,7,8,5,0,0,6,0,2] [] [] t31139 = true := by
  dsimp only [t31139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58666_ok,t58667_ok,t58668_ok,t58669_ok,t58670_ok]
  decide +kernel
def t31138 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t31138_ok : checkTreeNode 12 85 9 [1,3,8,7,0,5,0,0,6,0,2] [] [] t31138 = true := by
  decide +kernel
def t31137 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t31137_ok : checkTreeNode 12 85 9 [1,3,0,7,0,5,0,0,6,0,2] [8] [] t31137 = true := by
  decide +kernel
def t31136 : CertTree := (.conflictDup 1 3 9 11)
theorem t31136_ok : checkTreeNode 12 85 9 [1,3,7,0,0,5,0,0,6,8,2] [] [] t31136 = true := by
  decide +kernel
def t31135 : CertTree := (.branch false t58661 [(3,t58662),(4,t58663),(6,t58664),(9,t58665)])
theorem t31135_ok : checkTreeNode 12 85 9 [1,3,7,0,0,5,0,8,6,0,2] [] [] t31135 = true := by
  dsimp only [t31135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58661_ok,t58662_ok,t58663_ok,t58664_ok,t58665_ok]
  decide +kernel
def t31134 : CertTree := (.branch false t58656 [(3,t58657),(4,t58658),(7,t58659),(9,t58660)])
theorem t31134_ok : checkTreeNode 12 85 9 [1,3,7,0,0,5,8,0,6,0,2] [] [] t31134 = true := by
  dsimp only [t31134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58656_ok,t58657_ok,t58658_ok,t58659_ok,t58660_ok]
  decide +kernel
def t31133 : CertTree := (.branch false t58651 [(3,t58652),(6,t58653),(7,t58654),(9,t58655)])
theorem t31133_ok : checkTreeNode 12 85 9 [1,3,7,0,8,5,0,0,6,0,2] [] [] t31133 = true := by
  dsimp only [t31133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58651_ok,t58652_ok,t58653_ok,t58654_ok,t58655_ok]
  decide +kernel
def t31132 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t31132_ok : checkTreeNode 12 85 9 [1,3,7,8,0,5,0,0,6,0,2] [] [] t31132 = true := by
  decide +kernel
def t31131 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t31131_ok : checkTreeNode 12 85 9 [1,3,7,0,0,5,0,0,6,0,2] [8] [] t31131 = true := by
  decide +kernel
def t15567 : CertTree := (.branch false t31161 [(2,t31162),(3,t31163),(4,t31164),(6,t31165),(7,t31166)])
theorem t15567_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,0,6,7,2] [] [] t15567 = true := by
  dsimp only [t15567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31161_ok,t31162_ok,t31163_ok,t31164_ok,t31165_ok,t31166_ok]
  decide +kernel
def t15566 : CertTree := (.branch false t31155 [(2,t31156),(3,t31157),(4,t31158),(6,t31159),(9,t31160)])
theorem t15566_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,7,6,0,2] [] [] t15566 = true := by
  dsimp only [t15566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31155_ok,t31156_ok,t31157_ok,t31158_ok,t31159_ok,t31160_ok]
  decide +kernel
def t15565 : CertTree := (.branch false t31149 [(2,t31150),(3,t31151),(4,t31152),(7,t31153),(9,t31154)])
theorem t15565_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,7,0,6,0,2] [] [] t15565 = true := by
  dsimp only [t15565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31149_ok,t31150_ok,t31151_ok,t31152_ok,t31153_ok,t31154_ok]
  decide +kernel
def t15564 : CertTree := (.branch false t31143 [(2,t31144),(3,t31145),(6,t31146),(7,t31147),(9,t31148)])
theorem t15564_ok : checkTreeNode 12 85 8 [1,3,0,0,7,5,0,0,6,0,2] [] [] t15564 = true := by
  dsimp only [t15564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31143_ok,t31144_ok,t31145_ok,t31146_ok,t31147_ok,t31148_ok]
  decide +kernel
def t15563 : CertTree := (.branch false t31137 [(2,t31138),(4,t31139),(6,t31140),(7,t31141),(9,t31142)])
theorem t15563_ok : checkTreeNode 12 85 8 [1,3,0,7,0,5,0,0,6,0,2] [] [] t15563 = true := by
  dsimp only [t15563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31137_ok,t31138_ok,t31139_ok,t31140_ok,t31141_ok,t31142_ok]
  decide +kernel
def t15562 : CertTree := (.branch false t31131 [(3,t31132),(4,t31133),(6,t31134),(7,t31135),(9,t31136)])
theorem t15562_ok : checkTreeNode 12 85 8 [1,3,7,0,0,5,0,0,6,0,2] [] [] t15562 = true := by
  dsimp only [t15562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31131_ok,t31132_ok,t31133_ok,t31134_ok,t31135_ok,t31136_ok]
  decide +kernel
def t15561 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t15561_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,0,6,0,2] [7] [] t15561 = true := by
  decide +kernel
def t7225 : CertTree := (.dual 48 [(2,p 0xbaeb96839344f34518828c2),(1,p 0xbaeb9283913cd2c418820c2),(2,p 0xbaeb9083913cd24418820c2),(3,p 0xbae890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t7225_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,5,0,0,0,2] [6] [] t7225 = true := by
  decide +kernel
def t7223 : CertTree := (.branch false t15561 [(2,t15562),(3,t15563),(4,t15564),(6,t15565),(7,t15566),(9,t15567)])
theorem t7223_ok : checkTreeNode 12 85 7 [1,3,0,0,0,5,0,0,6,0,2] [] [] t7223 = true := by
  dsimp only [t7223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15561_ok,t15562_ok,t15563_ok,t15564_ok,t15565_ok,t15566_ok,t15567_ok]
  decide +kernel
end Pure12L85
