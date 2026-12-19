import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207486 : CertTree := (.conflictDup 6 8 8 11)
theorem t207486_ok : checkTreeNode 12 85 15 [4,1,12,0,3,6,14,7,11,8,2] [] [] t207486 = true := by
  decide +kernel
def t207485 : CertTree := (.conflictDup 2 4 7 10)
theorem t207485_ok : checkTreeNode 12 85 15 [4,1,12,14,3,6,0,7,11,8,2] [] [] t207485 = true := by
  decide +kernel
def t207484 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207484_ok : checkTreeNode 12 85 15 [4,1,12,0,3,6,0,7,11,8,2] [14] [] t207484 = true := by
  decide +kernel
def t207483 : CertTree := (.conflictDup 4 7 8 11)
theorem t207483_ok : checkTreeNode 12 85 15 [4,1,11,0,3,6,14,7,13,8,2] [] [] t207483 = true := by
  decide +kernel
def t207482 : CertTree := (.conflictDup 3 6 8 11)
theorem t207482_ok : checkTreeNode 12 85 15 [4,1,11,14,3,6,0,7,13,8,2] [] [] t207482 = true := by
  decide +kernel
def t207481 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207481_ok : checkTreeNode 12 85 15 [4,1,11,0,3,6,0,7,13,8,2] [14] [] t207481 = true := by
  decide +kernel
def t200452 : CertTree := (.branch false t207484 [(3,t207485),(6,t207486)])
theorem t200452_ok : checkTreeNode 12 85 14 [4,1,12,0,3,6,0,7,11,8,2] [] [] t200452 = true := by
  dsimp only [t200452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207484_ok,t207485_ok,t207486_ok]
  decide +kernel
def t200451 : CertTree := (.branch false t207481 [(3,t207482),(6,t207483)])
theorem t200451_ok : checkTreeNode 12 85 14 [4,1,11,0,3,6,0,7,13,8,2] [] [] t200451 = true := by
  dsimp only [t200451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207481_ok,t207482_ok,t207483_ok]
  decide +kernel
def t200450 : CertTree := (.dual 12 [(1,p 0xb96940949c78c41862082902)] [])
theorem t200450_ok : checkTreeNode 12 85 14 [4,1,11,0,3,6,13,7,0,8,2] [] [] t200450 = true := by
  decide +kernel
def t200449 : CertTree := (.conflictDup 0 3 3 5)
theorem t200449_ok : checkTreeNode 12 85 14 [4,1,11,13,3,6,0,7,0,8,2] [] [] t200449 = true := by
  decide +kernel
def t200448 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t200448_ok : checkTreeNode 12 85 14 [4,1,11,0,3,6,0,7,0,8,2] [13] [] t200448 = true := by
  decide +kernel
def t200425 : CertTree := (.conflictDup 4 7 7 10)
theorem t200425_ok : checkTreeNode 12 85 14 [4,1,0,3,9,11,7,13,6,8,2] [] [] t200425 = true := by
  decide +kernel
def t200424 : CertTree := (.conflictDup 2 4 8 11)
theorem t200424_ok : checkTreeNode 12 85 14 [4,1,13,3,9,11,7,0,6,8,2] [] [] t200424 = true := by
  decide +kernel
def t200423 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200423_ok : checkTreeNode 12 85 14 [4,1,0,3,9,11,7,0,6,8,2] [13] [] t200423 = true := by
  decide +kernel
def t184086 : CertTree := (.conflictDup 4 7 8 11)
theorem t184086_ok : checkTreeNode 12 85 13 [4,1,0,0,3,6,12,7,11,8,2] [] [] t184086 = true := by
  decide +kernel
def t184085 : CertTree := (.conflictDup 3 6 8 11)
theorem t184085_ok : checkTreeNode 12 85 13 [4,1,0,12,3,6,0,7,11,8,2] [] [] t184085 = true := by
  decide +kernel
def t184084 : CertTree := (.advance 1 3 t200452)
theorem t184084_ok : checkTreeNode 12 85 13 [4,1,12,0,3,6,0,7,11,8,2] [] [] t184084 = true := by
  dsimp only [t184084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200452_ok]
  decide +kernel
def t184083 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t184083_ok : checkTreeNode 12 85 13 [4,1,0,0,3,6,0,7,11,8,2] [12] [] t184083 = true := by
  decide +kernel
def t184082 : CertTree := (.conflictDup 4 7 8 10)
theorem t184082_ok : checkTreeNode 12 85 13 [4,1,0,0,3,6,11,7,12,8,2] [] [] t184082 = true := by
  decide +kernel
def t184081 : CertTree := (.dual 9997 [(833,p 0x172d281693894984a4a34618830c2),(834,p 0x4a52)] [])
theorem t184081_ok : checkTreeNode 12 85 13 [4,1,0,12,3,6,11,7,0,8,2] [] [] t184081 = true := by
  decide +kernel
def t184080 : CertTree := (.conflictDup 0 3 5 7)
theorem t184080_ok : checkTreeNode 12 85 13 [4,1,12,0,3,6,11,7,0,8,2] [] [] t184080 = true := by
  decide +kernel
def t184079 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184079_ok : checkTreeNode 12 85 13 [4,1,0,0,3,6,11,7,0,8,2] [12] [] t184079 = true := by
  decide +kernel
def t184078 : CertTree := (.branch false t200448 [(3,t200449),(6,t200450),(8,t200451)])
theorem t184078_ok : checkTreeNode 12 85 13 [4,1,11,0,3,6,0,7,0,8,2] [] [] t184078 = true := by
  dsimp only [t184078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200448_ok,t200449_ok,t200450_ok,t200451_ok]
  decide +kernel
def t183997 : CertTree := (.conflictDup 5 7 7 9)
theorem t183997_ok : checkTreeNode 12 85 13 [4,1,0,3,11,10,8,12,6,7,2] [] [] t183997 = true := by
  decide +kernel
def t183996 : CertTree := (.conflictDup 2 4 8 11)
theorem t183996_ok : checkTreeNode 12 85 13 [4,1,12,3,11,10,8,0,6,7,2] [] [] t183996 = true := by
  decide +kernel
def t183995 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183995_ok : checkTreeNode 12 85 13 [4,1,0,3,11,10,8,0,6,7,2] [12] [] t183995 = true := by
  decide +kernel
def t183994 : CertTree := (.conflictDup 3 5 8 11)
theorem t183994_ok : checkTreeNode 12 85 13 [4,1,0,3,12,8,11,10,6,7,2] [] [] t183994 = true := by
  decide +kernel
def t183993 : CertTree := (.conflictDup 2 4 8 11)
theorem t183993_ok : checkTreeNode 12 85 13 [4,1,12,3,0,8,11,10,6,7,2] [] [] t183993 = true := by
  decide +kernel
def t183992 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183992_ok : checkTreeNode 12 85 13 [4,1,0,3,0,8,11,10,6,7,2] [12] [] t183992 = true := by
  decide +kernel
def t183991 : CertTree := (.conflictDup 3 6 6 8)
theorem t183991_ok : checkTreeNode 12 85 13 [4,1,0,3,11,8,12,10,6,7,2] [] [] t183991 = true := by
  decide +kernel
def t183990 : CertTree := (.conflictDup 2 4 8 11)
theorem t183990_ok : checkTreeNode 12 85 13 [4,1,12,3,11,8,0,10,6,7,2] [] [] t183990 = true := by
  decide +kernel
def t183989 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183989_ok : checkTreeNode 12 85 13 [4,1,0,3,11,8,0,10,6,7,2] [12] [] t183989 = true := by
  decide +kernel
def t183988 : CertTree := (.conflictDup 3 5 8 11)
theorem t183988_ok : checkTreeNode 12 85 13 [4,1,0,3,12,8,10,11,6,7,2] [] [] t183988 = true := by
  decide +kernel
def t183987 : CertTree := (.conflictDup 2 4 8 11)
theorem t183987_ok : checkTreeNode 12 85 13 [4,1,12,3,0,8,10,11,6,7,2] [] [] t183987 = true := by
  decide +kernel
def t183986 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183986_ok : checkTreeNode 12 85 13 [4,1,0,3,0,8,10,11,6,7,2] [12] [] t183986 = true := by
  decide +kernel
def t183985 : CertTree := (.conflictDup 5 7 7 9)
theorem t183985_ok : checkTreeNode 12 85 13 [4,1,0,3,11,8,10,12,6,7,2] [] [] t183985 = true := by
  decide +kernel
def t183984 : CertTree := (.conflictDup 2 4 8 11)
theorem t183984_ok : checkTreeNode 12 85 13 [4,1,12,3,11,8,10,0,6,7,2] [] [] t183984 = true := by
  decide +kernel
def t183983 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183983_ok : checkTreeNode 12 85 13 [4,1,0,3,11,8,10,0,6,7,2] [12] [] t183983 = true := by
  decide +kernel
def t183982 : CertTree := (.branch false t200423 [(2,t200424),(7,t200425)])
theorem t183982_ok : checkTreeNode 12 85 13 [4,1,0,3,9,11,7,0,6,8,2] [] [] t183982 = true := by
  dsimp only [t183982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200423_ok,t200424_ok,t200425_ok]
  decide +kernel
def t154478 : CertTree := (.conflictDup 6 8 8 11)
theorem t154478_ok : checkTreeNode 12 85 12 [4,1,0,0,3,6,11,8,7,10,2] [] [] t154478 = true := by
  decide +kernel
def t154477 : CertTree := (.dual 9999 [(667,p 0xb92730939441c834618830c2),(166,p 0x990730839439c834618830c2)] [])
theorem t154477_ok : checkTreeNode 12 85 12 [4,1,0,11,3,6,0,8,7,10,2] [] [] t154477 = true := by
  decide +kernel
def t154476 : CertTree := (.conflictDup 1 3 9 11)
theorem t154476_ok : checkTreeNode 12 85 12 [4,1,11,0,3,6,0,8,7,10,2] [] [] t154476 = true := by
  decide +kernel
def t154475 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t154475_ok : checkTreeNode 12 85 12 [4,1,0,0,3,6,0,8,7,10,2] [11] [] t154475 = true := by
  decide +kernel
def t154474 : CertTree := (.branch false t184083 [(2,t184084),(3,t184085),(6,t184086)])
theorem t154474_ok : checkTreeNode 12 85 12 [4,1,0,0,3,6,0,7,11,8,2] [] [] t154474 = true := by
  dsimp only [t154474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184083_ok,t184084_ok,t184085_ok,t184086_ok]
  decide +kernel
def t154473 : CertTree := (.branch false t184079 [(2,t184080),(3,t184081),(8,t184082)])
theorem t154473_ok : checkTreeNode 12 85 12 [4,1,0,0,3,6,11,7,0,8,2] [] [] t154473 = true := by
  dsimp only [t154473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184079_ok,t184080_ok,t184081_ok,t184082_ok]
  decide +kernel
def t154472 : CertTree := (.dual 9999 [(667,p 0x5cb4a0b92730939441c834618830c2),(166,p 0x5cb4a0990730839439c834618830c2)] [])
theorem t154472_ok : checkTreeNode 12 85 12 [4,1,0,11,3,6,0,7,0,8,2] [] [] t154472 = true := by
  decide +kernel
def t154471 : CertTree := (.advance 1 3 t184078)
theorem t154471_ok : checkTreeNode 12 85 12 [4,1,11,0,3,6,0,7,0,8,2] [] [] t154471 = true := by
  dsimp only [t154471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184078_ok]
  decide +kernel
def t154470 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t154470_ok : checkTreeNode 12 85 12 [4,1,0,0,3,6,0,7,0,8,2] [11] [] t154470 = true := by
  decide +kernel
def t154469 : CertTree := (.conflictDup 4 7 8 11)
theorem t154469_ok : checkTreeNode 12 85 12 [4,1,0,0,3,6,11,7,8,10,2] [] [] t154469 = true := by
  decide +kernel
def t154468 : CertTree := (.conflictDup 3 6 8 11)
theorem t154468_ok : checkTreeNode 12 85 12 [4,1,0,11,3,6,0,7,8,10,2] [] [] t154468 = true := by
  decide +kernel
def t154467 : CertTree := (.conflictDup 1 3 9 11)
theorem t154467_ok : checkTreeNode 12 85 12 [4,1,11,0,3,6,0,7,8,10,2] [] [] t154467 = true := by
  decide +kernel
def t154466 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t154466_ok : checkTreeNode 12 85 12 [4,1,0,0,3,6,0,7,8,10,2] [11] [] t154466 = true := by
  decide +kernel
def t154313 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t154313_ok : checkTreeNode 12 85 12 [4,1,0,3,0,10,8,11,6,7,2] [] [] t154313 = true := by
  decide +kernel
def t154312 : CertTree := (.branch false t183995 [(2,t183996),(7,t183997)])
theorem t154312_ok : checkTreeNode 12 85 12 [4,1,0,3,11,10,8,0,6,7,2] [] [] t154312 = true := by
  dsimp only [t154312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183995_ok,t183996_ok,t183997_ok]
  decide +kernel
def t154311 : CertTree := (.conflictDup 1 4 8 11)
theorem t154311_ok : checkTreeNode 12 85 12 [4,1,11,3,0,10,8,0,6,7,2] [] [] t154311 = true := by
  decide +kernel
def t154310 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154310_ok : checkTreeNode 12 85 12 [4,1,0,3,0,10,8,0,6,7,2] [11] [] t154310 = true := by
  decide +kernel
def t154309 : CertTree := (.branch false t183992 [(2,t183993),(4,t183994)])
theorem t154309_ok : checkTreeNode 12 85 12 [4,1,0,3,0,8,11,10,6,7,2] [] [] t154309 = true := by
  dsimp only [t154309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183992_ok,t183993_ok,t183994_ok]
  decide +kernel
def t154308 : CertTree := (.branch false t183989 [(2,t183990),(6,t183991)])
theorem t154308_ok : checkTreeNode 12 85 12 [4,1,0,3,11,8,0,10,6,7,2] [] [] t154308 = true := by
  dsimp only [t154308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183989_ok,t183990_ok,t183991_ok]
  decide +kernel
def t154307 : CertTree := (.conflictDup 1 4 8 11)
theorem t154307_ok : checkTreeNode 12 85 12 [4,1,11,3,0,8,0,10,6,7,2] [] [] t154307 = true := by
  decide +kernel
def t154306 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154306_ok : checkTreeNode 12 85 12 [4,1,0,3,0,8,0,10,6,7,2] [11] [] t154306 = true := by
  decide +kernel
def t154305 : CertTree := (.branch false t183986 [(2,t183987),(4,t183988)])
theorem t154305_ok : checkTreeNode 12 85 12 [4,1,0,3,0,8,10,11,6,7,2] [] [] t154305 = true := by
  dsimp only [t154305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183986_ok,t183987_ok,t183988_ok]
  decide +kernel
def t154304 : CertTree := (.branch false t183983 [(2,t183984),(7,t183985)])
theorem t154304_ok : checkTreeNode 12 85 12 [4,1,0,3,11,8,10,0,6,7,2] [] [] t154304 = true := by
  dsimp only [t154304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183983_ok,t183984_ok,t183985_ok]
  decide +kernel
def t154303 : CertTree := (.conflictDup 1 4 8 11)
theorem t154303_ok : checkTreeNode 12 85 12 [4,1,11,3,0,8,10,0,6,7,2] [] [] t154303 = true := by
  decide +kernel
def t154302 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t154302_ok : checkTreeNode 12 85 12 [4,1,0,3,0,8,10,0,6,7,2] [11] [] t154302 = true := by
  decide +kernel
def t154301 : CertTree := (.dual 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t154301_ok : checkTreeNode 12 85 12 [4,1,0,3,9,0,7,11,6,8,2] [] [] t154301 = true := by
  decide +kernel
def t154300 : CertTree := (.advance 3 5 t183982)
theorem t154300_ok : checkTreeNode 12 85 12 [4,1,0,3,9,11,7,0,6,8,2] [] [] t154300 = true := by
  dsimp only [t154300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183982_ok]
  decide +kernel
def t154299 : CertTree := (.conflictDup 0 3 8 11)
theorem t154299_ok : checkTreeNode 12 85 12 [4,1,11,3,9,0,7,0,6,8,2] [] [] t154299 = true := by
  decide +kernel
def t154298 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t154298_ok : checkTreeNode 12 85 12 [4,1,0,3,9,0,7,0,6,8,2] [11] [] t154298 = true := by
  decide +kernel
def t154297 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t154297_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,11,9,6,8,2] [] [] t154297 = true := by
  decide +kernel
def t154296 : CertTree := (.conflictDup 3 5 8 10)
theorem t154296_ok : checkTreeNode 12 85 12 [4,1,0,3,11,7,0,9,6,8,2] [] [] t154296 = true := by
  decide +kernel
def t154295 : CertTree := (.conflictDup 0 3 8 11)
theorem t154295_ok : checkTreeNode 12 85 12 [4,1,11,3,0,7,0,9,6,8,2] [] [] t154295 = true := by
  decide +kernel
def t154294 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154294_ok : checkTreeNode 12 85 12 [4,1,0,3,0,7,0,9,6,8,2] [11] [] t154294 = true := by
  decide +kernel
def t114563 : CertTree := (.branch false t154475 [(2,t154476),(3,t154477),(6,t154478)])
theorem t114563_ok : checkTreeNode 12 85 11 [4,1,0,0,3,6,0,8,7,10,2] [] [] t114563 = true := by
  dsimp only [t114563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154475_ok,t154476_ok,t154477_ok,t154478_ok]
  decide +kernel
def t114562 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t114562_ok : checkTreeNode 12 85 11 [4,1,0,0,3,6,10,8,7,0,2] [] [] t114562 = true := by
  decide +kernel
def t114561 : CertTree := (.dual 9998 [(769,p 0xb96a48b520b92730939441c834618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t114561_ok : checkTreeNode 12 85 11 [4,1,0,10,3,6,0,8,7,0,2] [] [] t114561 = true := by
  decide +kernel
def t114560 : CertTree := (.conflictDup 0 3 7 9)
theorem t114560_ok : checkTreeNode 12 85 11 [4,1,10,0,3,6,0,8,7,0,2] [] [] t114560 = true := by
  decide +kernel
def t114559 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t114559_ok : checkTreeNode 12 85 11 [4,1,0,0,3,6,0,8,7,0,2] [10] [] t114559 = true := by
  decide +kernel
def t114558 : CertTree := (.branch false t154470 [(2,t154471),(3,t154472),(6,t154473),(8,t154474)])
theorem t114558_ok : checkTreeNode 12 85 11 [4,1,0,0,3,6,0,7,0,8,2] [] [] t114558 = true := by
  dsimp only [t114558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154470_ok,t154471_ok,t154472_ok,t154473_ok,t154474_ok]
  decide +kernel
def t114557 : CertTree := (.branch false t154466 [(2,t154467),(3,t154468),(6,t154469)])
theorem t114557_ok : checkTreeNode 12 85 11 [4,1,0,0,3,6,0,7,8,10,2] [] [] t114557 = true := by
  dsimp only [t114557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154466_ok,t154467_ok,t154468_ok,t154469_ok]
  decide +kernel
def t114556 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t114556_ok : checkTreeNode 12 85 11 [4,1,0,0,3,6,10,7,8,0,2] [] [] t114556 = true := by
  decide +kernel
def t114555 : CertTree := (.dual 9998 [(769,p 0xb96a48b520b92730939441c834618830c2),(769,p 0xb52818c6),(2308,p 0x5294)] [])
theorem t114555_ok : checkTreeNode 12 85 11 [4,1,0,10,3,6,0,7,8,0,2] [] [] t114555 = true := by
  decide +kernel
def t114554 : CertTree := (.conflictDup 0 3 7 9)
theorem t114554_ok : checkTreeNode 12 85 11 [4,1,10,0,3,6,0,7,8,0,2] [] [] t114554 = true := by
  decide +kernel
def t114553 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t114553_ok : checkTreeNode 12 85 11 [4,1,0,0,3,6,0,7,8,0,2] [10] [] t114553 = true := by
  decide +kernel
def t114460 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t114460_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,8,10,6,7,2] [] [] t114460 = true := by
  decide +kernel
def t114459 : CertTree := (.branch false t154310 [(2,t154311),(4,t154312),(7,t154313)])
theorem t114459_ok : checkTreeNode 12 85 11 [4,1,0,3,0,10,8,0,6,7,2] [] [] t114459 = true := by
  dsimp only [t114459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154310_ok,t154311_ok,t154312_ok,t154313_ok]
  decide +kernel
def t114458 : CertTree := (.conflictDup 3 5 8 10)
theorem t114458_ok : checkTreeNode 12 85 11 [4,1,0,3,10,0,8,0,6,7,2] [] [] t114458 = true := by
  decide +kernel
def t114457 : CertTree := (.conflictDup 0 3 8 11)
theorem t114457_ok : checkTreeNode 12 85 11 [4,1,10,3,0,0,8,0,6,7,2] [] [] t114457 = true := by
  decide +kernel
def t114456 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t114456_ok : checkTreeNode 12 85 11 [4,1,0,3,0,0,8,0,6,7,2] [10] [] t114456 = true := by
  decide +kernel
def t114455 : CertTree := (.branch false t154306 [(2,t154307),(4,t154308),(6,t154309)])
theorem t114455_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,0,10,6,7,2] [] [] t114455 = true := by
  dsimp only [t114455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154306_ok,t154307_ok,t154308_ok,t154309_ok]
  decide +kernel
def t114454 : CertTree := (.branch false t154302 [(2,t154303),(4,t154304),(7,t154305)])
theorem t114454_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,10,0,6,7,2] [] [] t114454 = true := by
  dsimp only [t114454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154302_ok,t154303_ok,t154304_ok,t154305_ok]
  decide +kernel
def t114453 : CertTree := (.conflictDup 3 5 8 10)
theorem t114453_ok : checkTreeNode 12 85 11 [4,1,0,3,10,8,0,0,6,7,2] [] [] t114453 = true := by
  decide +kernel
def t114452 : CertTree := (.conflictDup 0 3 8 11)
theorem t114452_ok : checkTreeNode 12 85 11 [4,1,10,3,0,8,0,0,6,7,2] [] [] t114452 = true := by
  decide +kernel
def t114451 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t114451_ok : checkTreeNode 12 85 11 [4,1,0,3,0,8,0,0,6,7,2] [10] [] t114451 = true := by
  decide +kernel
def t114450 : CertTree := (.conflictDup 3 5 9 11)
theorem t114450_ok : checkTreeNode 12 85 11 [4,1,0,3,9,8,0,7,6,10,2] [] [] t114450 = true := by
  decide +kernel
def t114449 : CertTree := (.conflictDup 4 6 6 8)
theorem t114449_ok : checkTreeNode 12 85 11 [4,1,0,3,9,8,10,7,6,0,2] [] [] t114449 = true := by
  decide +kernel
def t114448 : CertTree := (.conflictDup 2 4 7 9)
theorem t114448_ok : checkTreeNode 12 85 11 [4,1,10,3,9,8,0,7,6,0,2] [] [] t114448 = true := by
  decide +kernel
def t114447 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t114447_ok : checkTreeNode 12 85 11 [4,1,0,3,9,8,0,7,6,0,2] [10] [] t114447 = true := by
  decide +kernel
def t114446 : CertTree := (.branch false t154298 [(2,t154299),(5,t154300),(7,t154301)])
theorem t114446_ok : checkTreeNode 12 85 11 [4,1,0,3,9,0,7,0,6,8,2] [] [] t114446 = true := by
  dsimp only [t114446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154298_ok,t154299_ok,t154300_ok,t154301_ok]
  decide +kernel
def t114445 : CertTree := (.conflictDup 3 5 9 11)
theorem t114445_ok : checkTreeNode 12 85 11 [4,1,0,3,9,8,7,0,6,10,2] [] [] t114445 = true := by
  decide +kernel
def t114444 : CertTree := (.conflictDup 4 6 6 8)
theorem t114444_ok : checkTreeNode 12 85 11 [4,1,0,3,9,8,7,10,6,0,2] [] [] t114444 = true := by
  decide +kernel
def t114443 : CertTree := (.conflictDup 0 3 5 7)
theorem t114443_ok : checkTreeNode 12 85 11 [4,1,10,3,9,8,7,0,6,0,2] [] [] t114443 = true := by
  decide +kernel
def t114442 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t114442_ok : checkTreeNode 12 85 11 [4,1,0,3,9,8,7,0,6,0,2] [10] [] t114442 = true := by
  decide +kernel
def t114441 : CertTree := (.branch false t154294 [(2,t154295),(4,t154296),(6,t154297)])
theorem t114441_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,0,9,6,8,2] [] [] t114441 = true := by
  dsimp only [t114441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154294_ok,t154295_ok,t154296_ok,t154297_ok]
  decide +kernel
def t114440 : CertTree := (.conflictDup 5 7 8 11)
theorem t114440_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,10,8,6,9,2] [] [] t114440 = true := by
  decide +kernel
def t114439 : CertTree := (.conflictDup 4 6 8 11)
theorem t114439_ok : checkTreeNode 12 85 11 [4,1,0,3,10,7,0,8,6,9,2] [] [] t114439 = true := by
  decide +kernel
def t114438 : CertTree := (.conflictDup 1 3 9 11)
theorem t114438_ok : checkTreeNode 12 85 11 [4,1,10,3,0,7,0,8,6,9,2] [] [] t114438 = true := by
  decide +kernel
def t114437 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114437_ok : checkTreeNode 12 85 11 [4,1,0,3,0,7,0,8,6,9,2] [10] [] t114437 = true := by
  decide +kernel
def t114436 : CertTree := (.conflictDup 3 5 9 11)
theorem t114436_ok : checkTreeNode 12 85 11 [4,1,0,3,9,7,0,8,6,10,2] [] [] t114436 = true := by
  decide +kernel
def t114435 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t114435_ok : checkTreeNode 12 85 11 [4,1,0,3,9,7,10,8,6,0,2] [] [] t114435 = true := by
  decide +kernel
def t114434 : CertTree := (.conflictDup 1 4 7 9)
theorem t114434_ok : checkTreeNode 12 85 11 [4,1,10,3,9,7,0,8,6,0,2] [] [] t114434 = true := by
  decide +kernel
def t114433 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t114433_ok : checkTreeNode 12 85 11 [4,1,0,3,9,7,0,8,6,0,2] [10] [] t114433 = true := by
  decide +kernel
def t114432 : CertTree := (.conflictDup 3 5 9 11)
theorem t114432_ok : checkTreeNode 12 85 11 [4,1,0,3,9,7,8,0,6,10,2] [] [] t114432 = true := by
  decide +kernel
def t114431 : CertTree := (.conflictDup 4 6 7 9)
theorem t114431_ok : checkTreeNode 12 85 11 [4,1,0,3,9,7,8,10,6,0,2] [] [] t114431 = true := by
  decide +kernel
def t114430 : CertTree := (.conflictDup 0 3 5 7)
theorem t114430_ok : checkTreeNode 12 85 11 [4,1,10,3,9,7,8,0,6,0,2] [] [] t114430 = true := by
  decide +kernel
def t114429 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t114429_ok : checkTreeNode 12 85 11 [4,1,0,3,9,7,8,0,6,0,2] [10] [] t114429 = true := by
  decide +kernel
def t75382 : CertTree := (.branch false t114559 [(2,t114560),(3,t114561),(6,t114562),(9,t114563)])
theorem t75382_ok : checkTreeNode 12 85 10 [4,1,0,0,3,6,0,8,7,0,2] [] [] t75382 = true := by
  dsimp only [t75382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114559_ok,t114560_ok,t114561_ok,t114562_ok,t114563_ok]
  decide +kernel
def t75381 : CertTree := (.advance 9 11 t114558)
theorem t75381_ok : checkTreeNode 12 85 10 [4,1,0,0,3,6,0,7,0,8,2] [] [] t75381 = true := by
  dsimp only [t75381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114558_ok]
  decide +kernel
def t75380 : CertTree := (.branch false t114553 [(2,t114554),(3,t114555),(6,t114556),(9,t114557)])
theorem t75380_ok : checkTreeNode 12 85 10 [4,1,0,0,3,6,0,7,8,0,2] [] [] t75380 = true := by
  dsimp only [t75380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114553_ok,t114554_ok,t114555_ok,t114556_ok,t114557_ok]
  decide +kernel
def t75342 : CertTree := (.branch false t114456 [(2,t114457),(4,t114458),(5,t114459),(7,t114460)])
theorem t75342_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,8,0,6,7,2] [] [] t75342 = true := by
  dsimp only [t75342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114456_ok,t114457_ok,t114458_ok,t114459_ok,t114460_ok]
  decide +kernel
def t75341 : CertTree := (.branch false t114451 [(2,t114452),(4,t114453),(6,t114454),(7,t114455)])
theorem t75341_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,0,0,6,7,2] [] [] t75341 = true := by
  dsimp only [t75341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114451_ok,t114452_ok,t114453_ok,t114454_ok,t114455_ok]
  decide +kernel
def t75340 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t75340_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,0,7,6,9,2] [] [] t75340 = true := by
  decide +kernel
def t75339 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75339_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,9,7,6,0,2] [] [] t75339 = true := by
  decide +kernel
def t75338 : CertTree := (.branch false t114447 [(2,t114448),(6,t114449),(9,t114450)])
theorem t75338_ok : checkTreeNode 12 85 10 [4,1,0,3,9,8,0,7,6,0,2] [] [] t75338 = true := by
  dsimp only [t75338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114447_ok,t114448_ok,t114449_ok,t114450_ok]
  decide +kernel
def t75337 : CertTree := (.conflictDup 1 4 7 9)
theorem t75337_ok : checkTreeNode 12 85 10 [4,1,9,3,0,8,0,7,6,0,2] [] [] t75337 = true := by
  decide +kernel
def t75336 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t75336_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,0,7,6,0,2] [9] [] t75336 = true := by
  decide +kernel
def t75335 : CertTree := (.conflictDup 6 8 8 11)
theorem t75335_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,7,9,6,8,2] [] [] t75335 = true := by
  decide +kernel
def t75334 : CertTree := (.conflictDup 5 7 8 11)
theorem t75334_ok : checkTreeNode 12 85 10 [4,1,0,3,0,9,7,0,6,8,2] [] [] t75334 = true := by
  decide +kernel
def t75333 : CertTree := (.advance 9 11 t114446)
theorem t75333_ok : checkTreeNode 12 85 10 [4,1,0,3,9,0,7,0,6,8,2] [] [] t75333 = true := by
  dsimp only [t75333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114446_ok]
  decide +kernel
def t75332 : CertTree := (.conflictDup 1 3 9 11)
theorem t75332_ok : checkTreeNode 12 85 10 [4,1,9,3,0,0,7,0,6,8,2] [] [] t75332 = true := by
  decide +kernel
def t75331 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t75331_ok : checkTreeNode 12 85 10 [4,1,0,3,0,0,7,0,6,8,2] [9] [] t75331 = true := by
  decide +kernel
def t75330 : CertTree := (.conflictDup 5 7 8 10)
theorem t75330_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,7,0,6,9,2] [] [] t75330 = true := by
  decide +kernel
def t75329 : CertTree := (.conflictDup 5 7 7 9)
theorem t75329_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,7,9,6,0,2] [] [] t75329 = true := by
  decide +kernel
def t75328 : CertTree := (.branch false t114442 [(2,t114443),(7,t114444),(9,t114445)])
theorem t75328_ok : checkTreeNode 12 85 10 [4,1,0,3,9,8,7,0,6,0,2] [] [] t75328 = true := by
  dsimp only [t75328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114442_ok,t114443_ok,t114444_ok,t114445_ok]
  decide +kernel
def t75327 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t75327_ok : checkTreeNode 12 85 10 [4,1,9,3,0,8,7,0,6,0,2] [] [] t75327 = true := by
  decide +kernel
def t75326 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75326_ok : checkTreeNode 12 85 10 [4,1,0,3,0,8,7,0,6,0,2] [9] [] t75326 = true := by
  decide +kernel
def t75325 : CertTree := (.advance 9 11 t114441)
theorem t75325_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,0,9,6,8,2] [] [] t75325 = true := by
  dsimp only [t75325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114441_ok]
  decide +kernel
def t75324 : CertTree := (.conflictDup 5 7 8 11)
theorem t75324_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,9,0,6,8,2] [] [] t75324 = true := by
  decide +kernel
def t75323 : CertTree := (.conflictDup 4 6 8 11)
theorem t75323_ok : checkTreeNode 12 85 10 [4,1,0,3,9,7,0,0,6,8,2] [] [] t75323 = true := by
  decide +kernel
def t75322 : CertTree := (.conflictDup 1 3 9 11)
theorem t75322_ok : checkTreeNode 12 85 10 [4,1,9,3,0,7,0,0,6,8,2] [] [] t75322 = true := by
  decide +kernel
def t75321 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t75321_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,0,0,6,8,2] [9] [] t75321 = true := by
  decide +kernel
def t75320 : CertTree := (.branch false t114437 [(2,t114438),(4,t114439),(6,t114440)])
theorem t75320_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,0,8,6,9,2] [] [] t75320 = true := by
  dsimp only [t75320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114437_ok,t114438_ok,t114439_ok,t114440_ok]
  decide +kernel
def t75319 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t75319_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,9,8,6,0,2] [] [] t75319 = true := by
  decide +kernel
def t75318 : CertTree := (.branch false t114433 [(2,t114434),(6,t114435),(9,t114436)])
theorem t75318_ok : checkTreeNode 12 85 10 [4,1,0,3,9,7,0,8,6,0,2] [] [] t75318 = true := by
  dsimp only [t75318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114433_ok,t114434_ok,t114435_ok,t114436_ok]
  decide +kernel
def t75317 : CertTree := (.conflictDup 0 3 7 9)
theorem t75317_ok : checkTreeNode 12 85 10 [4,1,9,3,0,7,0,8,6,0,2] [] [] t75317 = true := by
  decide +kernel
def t75316 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t75316_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,0,8,6,0,2] [9] [] t75316 = true := by
  decide +kernel
def t75315 : CertTree := (.conflictDup 5 7 8 10)
theorem t75315_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,8,0,6,9,2] [] [] t75315 = true := by
  decide +kernel
def t75314 : CertTree := (.conflictDup 5 7 7 9)
theorem t75314_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,8,9,6,0,2] [] [] t75314 = true := by
  decide +kernel
def t75313 : CertTree := (.branch false t114429 [(2,t114430),(7,t114431),(9,t114432)])
theorem t75313_ok : checkTreeNode 12 85 10 [4,1,0,3,9,7,8,0,6,0,2] [] [] t75313 = true := by
  dsimp only [t75313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114429_ok,t114430_ok,t114431_ok,t114432_ok]
  decide +kernel
def t75312 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t75312_ok : checkTreeNode 12 85 10 [4,1,9,3,0,7,8,0,6,0,2] [] [] t75312 = true := by
  decide +kernel
def t75311 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75311_ok : checkTreeNode 12 85 10 [4,1,0,3,0,7,8,0,6,0,2] [9] [] t75311 = true := by
  decide +kernel
def t75310 : CertTree := (.conflictDup 3 5 9 11)
theorem t75310_ok : checkTreeNode 12 85 10 [4,1,0,3,8,7,0,0,6,9,2] [] [] t75310 = true := by
  decide +kernel
def t75309 : CertTree := (.conflictDup 4 6 7 9)
theorem t75309_ok : checkTreeNode 12 85 10 [4,1,0,3,8,7,0,9,6,0,2] [] [] t75309 = true := by
  decide +kernel
def t75308 : CertTree := (.dual 10002 [(667,p 0xb96a4972d07128308414420834618828c2),(333,p 0x2e5a9254941c420c2c518820c2)] [])
theorem t75308_ok : checkTreeNode 12 85 10 [4,1,0,3,8,7,9,0,6,0,2] [] [] t75308 = true := by
  decide +kernel
def t75307 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t75307_ok : checkTreeNode 12 85 10 [4,1,9,3,8,7,0,0,6,0,2] [] [] t75307 = true := by
  decide +kernel
def t75306 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t75306_ok : checkTreeNode 12 85 10 [4,1,0,3,8,7,0,0,6,0,2] [9] [] t75306 = true := by
  decide +kernel
def t40541 : CertTree := (.dual 10000 [(3333,p 0x4cf1ce60e728d1c318818c2),(3334,p 0x4210)] [])
theorem t40541_ok : checkTreeNode 12 85 9 [4,1,0,0,3,6,0,0,7,8,2] [] [] t40541 = true := by
  decide +kernel
def t40540 : CertTree := (.advance 4 6 t75382)
theorem t40540_ok : checkTreeNode 12 85 9 [4,1,0,0,3,6,0,8,7,0,2] [] [] t40540 = true := by
  dsimp only [t40540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75382_ok]
  decide +kernel
def t40539 : CertTree := (.dual 10000 [(588,p 0x172d492e5a0e290612828f34618828c2),(588,p 0x172d4912840d1c318818c2),(589,p 0x172d4912840b1c318818c2)] [])
theorem t40539_ok : checkTreeNode 12 85 9 [4,1,0,0,3,6,8,0,7,0,2] [] [] t40539 = true := by
  decide +kernel
def t40538 : CertTree := (.dual 16 [(1,p 0x172d492eb92730939439c834618830c2),(2,p 0x2e5a924cf1ce60e18c4)] [])
theorem t40538_ok : checkTreeNode 12 85 9 [4,1,0,8,3,6,0,0,7,0,2] [] [] t40538 = true := by
  decide +kernel
def t40537 : CertTree := (.conflictDup 1 3 4 6)
theorem t40537_ok : checkTreeNode 12 85 9 [4,1,8,0,3,6,0,0,7,0,2] [] [] t40537 = true := by
  decide +kernel
def t40536 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t40536_ok : checkTreeNode 12 85 9 [4,1,0,0,3,6,0,0,7,0,2] [8] [] t40536 = true := by
  decide +kernel
def t40535 : CertTree := (.advance 4 6 t75381)
theorem t40535_ok : checkTreeNode 12 85 9 [4,1,0,0,3,6,0,7,0,8,2] [] [] t40535 = true := by
  dsimp only [t40535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75381_ok]
  decide +kernel
def t40534 : CertTree := (.advance 4 6 t75380)
theorem t40534_ok : checkTreeNode 12 85 9 [4,1,0,0,3,6,0,7,8,0,2] [] [] t40534 = true := by
  dsimp only [t40534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75380_ok]
  decide +kernel
def t40533 : CertTree := (.dual 9998 [(476,p 0x175cb4a05a4e2d2612929134618828c2),(794,p 0x2ea92940b1c318818c2),(793,p 0xb92948b1c318818c2),(635,p 0x5c94a42108)] [])
theorem t40533_ok : checkTreeNode 12 85 9 [4,1,0,0,3,6,8,7,0,0,2] [] [] t40533 = true := by
  decide +kernel
def t40532 : CertTree := (.dual 10000 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0992730839439c834618830c2),(834,p 0x5c94a439ce),(1250,p 0x2e4a52)] [])
theorem t40532_ok : checkTreeNode 12 85 9 [4,1,0,8,3,6,0,7,0,0,2] [] [] t40532 = true := by
  decide +kernel
def t40531 : CertTree := (.conflictDup 1 3 4 6)
theorem t40531_ok : checkTreeNode 12 85 9 [4,1,8,0,3,6,0,7,0,0,2] [] [] t40531 = true := by
  decide +kernel
def t40530 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t40530_ok : checkTreeNode 12 85 9 [4,1,0,0,3,6,0,7,0,0,2] [8] [] t40530 = true := by
  decide +kernel
def t40501 : CertTree := (.dual 5 [(1,p 0x2679a314824418818c2),(1,p 0x79a294a)] [])
theorem t40501_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,0,8,6,7,2] [] [] t40501 = true := by
  decide +kernel
def t40500 : CertTree := (.advance 9 11 t75342)
theorem t40500_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,8,0,6,7,2] [] [] t40500 = true := by
  dsimp only [t40500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75342_ok]
  decide +kernel
def t40499 : CertTree := (.advance 9 11 t75341)
theorem t40499_ok : checkTreeNode 12 85 9 [4,1,0,3,0,8,0,0,6,7,2] [] [] t40499 = true := by
  dsimp only [t40499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75341_ok]
  decide +kernel
def t40498 : CertTree := (.dual 9 [(1,p 0x5d33c731439882c518828c2),(3,p 0x89e318c)] [])
theorem t40498_ok : checkTreeNode 12 85 9 [4,1,0,3,8,0,0,0,6,7,2] [] [] t40498 = true := by
  decide +kernel
def t40497 : CertTree := (.conflictDup 1 3 9 11)
theorem t40497_ok : checkTreeNode 12 85 9 [4,1,8,3,0,0,0,0,6,7,2] [] [] t40497 = true := by
  decide +kernel
def t40496 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t40496_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,0,0,6,7,2] [8] [] t40496 = true := by
  decide +kernel
def t40495 : CertTree := (.dual 5 [(1,p 0x2679a314824418818c2),(1,p 0x79a294a)] [])
theorem t40495_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,0,7,6,8,2] [] [] t40495 = true := by
  decide +kernel
def t40494 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40494_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,8,7,6,0,2] [] [] t40494 = true := by
  decide +kernel
def t40493 : CertTree := (.branch false t75336 [(2,t75337),(4,t75338),(6,t75339),(9,t75340)])
theorem t40493_ok : checkTreeNode 12 85 9 [4,1,0,3,0,8,0,7,6,0,2] [] [] t40493 = true := by
  dsimp only [t40493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75336_ok,t75337_ok,t75338_ok,t75339_ok,t75340_ok]
  decide +kernel
def t40492 : CertTree := (.dual 8 [(1,p 0x172d4916a41344731439882c518820c2),(1,p 0x2d4a1e318c)] [])
theorem t40492_ok : checkTreeNode 12 85 9 [4,1,0,3,8,0,0,7,6,0,2] [] [] t40492 = true := by
  decide +kernel
def t40491 : CertTree := (.conflictDup 0 3 7 9)
theorem t40491_ok : checkTreeNode 12 85 9 [4,1,8,3,0,0,0,7,6,0,2] [] [] t40491 = true := by
  decide +kernel
def t40490 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t40490_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,0,7,6,0,2] [8] [] t40490 = true := by
  decide +kernel
def t40489 : CertTree := (.branch false t75331 [(2,t75332),(4,t75333),(5,t75334),(7,t75335)])
theorem t40489_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,7,0,6,8,2] [] [] t40489 = true := by
  dsimp only [t40489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75331_ok,t75332_ok,t75333_ok,t75334_ok,t75335_ok]
  decide +kernel
def t40488 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40488_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,7,8,6,0,2] [] [] t40488 = true := by
  decide +kernel
def t40487 : CertTree := (.branch false t75326 [(2,t75327),(4,t75328),(7,t75329),(9,t75330)])
theorem t40487_ok : checkTreeNode 12 85 9 [4,1,0,3,0,8,7,0,6,0,2] [] [] t40487 = true := by
  dsimp only [t40487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75326_ok,t75327_ok,t75328_ok,t75329_ok,t75330_ok]
  decide +kernel
def t40486 : CertTree := (.dual 25 [(1,p 0x172d492e5a0e4c831439882c518828c2),(2,p 0x172d492e4a0e44731439882c518820c2),(2,p 0xb528318c)] [])
theorem t40486_ok : checkTreeNode 12 85 9 [4,1,0,3,8,0,7,0,6,0,2] [] [] t40486 = true := by
  decide +kernel
def t40485 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t40485_ok : checkTreeNode 12 85 9 [4,1,8,3,0,0,7,0,6,0,2] [] [] t40485 = true := by
  decide +kernel
def t40484 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t40484_ok : checkTreeNode 12 85 9 [4,1,0,3,0,0,7,0,6,0,2] [8] [] t40484 = true := by
  decide +kernel
def t40483 : CertTree := (.branch false t75321 [(2,t75322),(4,t75323),(6,t75324),(7,t75325)])
theorem t40483_ok : checkTreeNode 12 85 9 [4,1,0,3,0,7,0,0,6,8,2] [] [] t40483 = true := by
  dsimp only [t40483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75321_ok,t75322_ok,t75323_ok,t75324_ok,t75325_ok]
  decide +kernel
def t40482 : CertTree := (.branch false t75316 [(2,t75317),(4,t75318),(6,t75319),(9,t75320)])
theorem t40482_ok : checkTreeNode 12 85 9 [4,1,0,3,0,7,0,8,6,0,2] [] [] t40482 = true := by
  dsimp only [t40482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75316_ok,t75317_ok,t75318_ok,t75319_ok,t75320_ok]
  decide +kernel
def t40481 : CertTree := (.branch false t75311 [(2,t75312),(4,t75313),(7,t75314),(9,t75315)])
theorem t40481_ok : checkTreeNode 12 85 9 [4,1,0,3,0,7,8,0,6,0,2] [] [] t40481 = true := by
  dsimp only [t40481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75311_ok,t75312_ok,t75313_ok,t75314_ok,t75315_ok]
  decide +kernel
def t40480 : CertTree := (.branch false t75306 [(2,t75307),(6,t75308),(7,t75309),(9,t75310)])
theorem t40480_ok : checkTreeNode 12 85 9 [4,1,0,3,8,7,0,0,6,0,2] [] [] t40480 = true := by
  dsimp only [t40480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75306_ok,t75307_ok,t75308_ok,t75309_ok,t75310_ok]
  decide +kernel
def t40479 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t40479_ok : checkTreeNode 12 85 9 [4,1,8,3,0,7,0,0,6,0,2] [] [] t40479 = true := by
  decide +kernel
def t40478 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t40478_ok : checkTreeNode 12 85 9 [4,1,0,3,0,7,0,0,6,0,2] [8] [] t40478 = true := by
  decide +kernel
def t19928 : CertTree := (.conflictDup 4 6 9 11)
theorem t19928_ok : checkTreeNode 12 85 8 [4,1,0,0,3,6,0,0,0,7,2] [] [] t19928 = true := by
  decide +kernel
def t19927 : CertTree := (.branch false t40536 [(2,t40537),(3,t40538),(6,t40539),(7,t40540),(9,t40541)])
theorem t19927_ok : checkTreeNode 12 85 8 [4,1,0,0,3,6,0,0,7,0,2] [] [] t19927 = true := by
  dsimp only [t19927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40536_ok,t40537_ok,t40538_ok,t40539_ok,t40540_ok,t40541_ok]
  decide +kernel
def t19926 : CertTree := (.branch false t40530 [(2,t40531),(3,t40532),(6,t40533),(8,t40534),(9,t40535)])
theorem t19926_ok : checkTreeNode 12 85 8 [4,1,0,0,3,6,0,7,0,0,2] [] [] t19926 = true := by
  dsimp only [t19926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40530_ok,t40531_ok,t40532_ok,t40533_ok,t40534_ok,t40535_ok]
  decide +kernel
def t19925 : CertTree := (.dual 10003 [(388,p 0x2ebae5a0e2d061682933c718838c2),(33,p 0x2ebae5a0e25061282913c718838c2),(129,p 0x175d1210710830b1c318818c2),(971,p 0xbae890838b1c318818c2),(129,p 0xba6890838b1c318818c2)] [])
theorem t19925_ok : checkTreeNode 12 85 8 [4,1,0,0,3,6,7,0,0,0,2] [] [] t19925 = true := by
  decide +kernel
def t19924 : CertTree := (.dual 10003 [(179,p 0x2ebaeb92730839441c834618830c2),(714,p 0x2ebae990730839439c834618828c2),(2143,p 0x2e9a239ce)] [])
theorem t19924_ok : checkTreeNode 12 85 8 [4,1,0,7,3,6,0,0,0,0,2] [] [] t19924 = true := by
  decide +kernel
def t19923 : CertTree := (.dual 10004 [(690,p 0x2ebae992730839478c41862083102),(1034,p 0x174d13c73982108),(1035,p 0x2e9a239ce),(689,p 0x2a9a239ce),(1035,p 0xaa64210)] [])
theorem t19923_ok : checkTreeNode 12 85 8 [4,1,7,0,3,6,0,0,0,0,2] [] [] t19923 = true := by
  decide +kernel
def t19922 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t19922_ok : checkTreeNode 12 85 8 [4,1,0,0,3,6,0,0,0,0,2] [7] [] t19922 = true := by
  decide +kernel
def t19893 : CertTree := (.branch false t40496 [(2,t40497),(4,t40498),(5,t40499),(6,t40500),(7,t40501)])
theorem t19893_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,0,0,6,7,2] [] [] t19893 = true := by
  dsimp only [t19893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40496_ok,t40497_ok,t40498_ok,t40499_ok,t40500_ok,t40501_ok]
  decide +kernel
def t19892 : CertTree := (.branch false t40490 [(2,t40491),(4,t40492),(5,t40493),(6,t40494),(9,t40495)])
theorem t19892_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,0,7,6,0,2] [] [] t19892 = true := by
  dsimp only [t19892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40490_ok,t40491_ok,t40492_ok,t40493_ok,t40494_ok,t40495_ok]
  decide +kernel
def t19891 : CertTree := (.branch false t40484 [(2,t40485),(4,t40486),(5,t40487),(7,t40488),(9,t40489)])
theorem t19891_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,7,0,6,0,2] [] [] t19891 = true := by
  dsimp only [t19891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40484_ok,t40485_ok,t40486_ok,t40487_ok,t40488_ok,t40489_ok]
  decide +kernel
def t19890 : CertTree := (.branch false t40478 [(2,t40479),(4,t40480),(6,t40481),(7,t40482),(9,t40483)])
theorem t19890_ok : checkTreeNode 12 85 8 [4,1,0,3,0,7,0,0,6,0,2] [] [] t19890 = true := by
  dsimp only [t19890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40478_ok,t40479_ok,t40480_ok,t40481_ok,t40482_ok,t40483_ok]
  decide +kernel
def t19889 : CertTree := (.dual 9999 [(270,p 0x2e5a925d74c8314398834518828c2),(811,p 0x2e5a925d344731439882c518828c2),(1351,p 0xb52889e318c),(271,p 0xa528318c)] [])
theorem t19889_ok : checkTreeNode 12 85 8 [4,1,0,3,7,0,0,0,6,0,2] [] [] t19889 = true := by
  decide +kernel
def t19888 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t19888_ok : checkTreeNode 12 85 8 [4,1,7,3,0,0,0,0,6,0,2] [] [] t19888 = true := by
  decide +kernel
def t19887 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t19887_ok : checkTreeNode 12 85 8 [4,1,0,3,0,0,0,0,6,0,2] [7] [] t19887 = true := by
  decide +kernel
def t9119 : CertTree := (.branch false t19922 [(2,t19923),(3,t19924),(6,t19925),(7,t19926),(8,t19927),(9,t19928)])
theorem t9119_ok : checkTreeNode 12 85 7 [4,1,0,0,3,6,0,0,0,0,2] [] [] t9119 = true := by
  dsimp only [t9119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19922_ok,t19923_ok,t19924_ok,t19925_ok,t19926_ok,t19927_ok,t19928_ok]
  decide +kernel
def t9118 : CertTree := (.dual 10000 [(179,p 0x5d75d74c8314418834618828c2),(892,p 0x5d75d344731439882c518828c2),(1608,p 0xba689e318c)] [])
theorem t9118_ok : checkTreeNode 12 85 7 [4,1,0,6,3,0,0,0,0,0,2] [] [] t9118 = true := by
  decide +kernel
def t9117 : CertTree := (.dual 20 [(2,p 0x5d75d344831468a41852082902),(2,p 0x5d344f3463142108),(1,p 0x2e9a279a318a),(1,p 0x2e9a239ce),(2,p 0x94a439ce)] [])
theorem t9117_ok : checkTreeNode 12 85 7 [4,1,6,0,3,0,0,0,0,0,2] [] [] t9117 = true := by
  decide +kernel
def t9116 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t9116_ok : checkTreeNode 12 85 7 [4,1,0,0,3,0,0,0,0,0,2] [6] [] t9116 = true := by
  decide +kernel
def t9111 : CertTree := (.branch false t19887 [(2,t19888),(4,t19889),(5,t19890),(6,t19891),(7,t19892),(9,t19893)])
theorem t9111_ok : checkTreeNode 12 85 7 [4,1,0,3,0,0,0,0,6,0,2] [] [] t9111 = true := by
  dsimp only [t9111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19887_ok,t19888_ok,t19889_ok,t19890_ok,t19891_ok,t19892_ok,t19893_ok]
  decide +kernel
end Pure12L85
