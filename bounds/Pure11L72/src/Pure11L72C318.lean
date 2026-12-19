import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229718 : CertTree := (.conflictDup 0 3 6 10)
theorem t229718_ok : checkTreeNode 11 72 17 [5,4,16,1,6,14,12,3,8,2] [] [] t229718 = true := by
  decide +kernel
def t229717 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229717_ok : checkTreeNode 11 72 17 [5,4,0,1,6,14,12,3,8,2] [16] [] t229717 = true := by
  decide +kernel
def t229716 : CertTree := (.conflictDup 2 5 6 10)
theorem t229716_ok : checkTreeNode 11 72 17 [4,9,14,1,11,6,16,3,5,2] [] [] t229716 = true := by
  decide +kernel
def t229715 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t229715_ok : checkTreeNode 11 72 17 [4,9,14,1,11,6,0,3,5,2] [16] [] t229715 = true := by
  decide +kernel
def t229714 : CertTree := (.conflictDup 0 3 6 10)
theorem t229714_ok : checkTreeNode 11 72 17 [4,5,16,1,6,14,12,3,8,2] [] [] t229714 = true := by
  decide +kernel
def t229713 : CertTree := (.dual 7 [(1,p 0x2c518818c2)] [])
theorem t229713_ok : checkTreeNode 11 72 17 [4,5,0,1,6,14,12,3,8,2] [16] [] t229713 = true := by
  decide +kernel
def t228248 : CertTree := (.branch false t229717 [(2,t229718)])
theorem t228248_ok : checkTreeNode 11 72 16 [5,4,0,1,6,14,12,3,8,2] [] [] t228248 = true := by
  dsimp only [t228248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229717_ok,t229718_ok]
  decide +kernel
def t228247 : CertTree := (.conflictDup 0 4 6 9)
theorem t228247_ok : checkTreeNode 11 72 16 [5,4,15,1,6,12,14,3,8,2] [] [] t228247 = true := by
  decide +kernel
def t228246 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228246_ok : checkTreeNode 11 72 16 [5,4,0,1,6,12,14,3,8,2] [15] [] t228246 = true := by
  decide +kernel
def t228245 : CertTree := (.branch false t229715 [(6,t229716)])
theorem t228245_ok : checkTreeNode 11 72 16 [4,9,14,1,11,6,0,3,5,2] [] [] t228245 = true := by
  dsimp only [t228245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229715_ok,t229716_ok]
  decide +kernel
def t228244 : CertTree := (.branch false t229713 [(2,t229714)])
theorem t228244_ok : checkTreeNode 11 72 16 [4,5,0,1,6,14,12,3,8,2] [] [] t228244 = true := by
  dsimp only [t228244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229713_ok,t229714_ok]
  decide +kernel
def t228243 : CertTree := (.conflictDup 1 5 6 10)
theorem t228243_ok : checkTreeNode 11 72 16 [4,5,15,1,6,12,14,3,8,2] [] [] t228243 = true := by
  decide +kernel
def t228242 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228242_ok : checkTreeNode 11 72 16 [4,5,0,1,6,12,14,3,8,2] [15] [] t228242 = true := by
  decide +kernel
def t225298 : CertTree := (.advance 6 8 t228248)
theorem t225298_ok : checkTreeNode 11 72 15 [5,4,0,1,6,14,12,3,8,2] [] [] t225298 = true := by
  dsimp only [t225298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228248_ok]
  decide +kernel
def t225297 : CertTree := (.conflictDup 1 5 6 10)
theorem t225297_ok : checkTreeNode 11 72 15 [5,4,14,1,6,0,12,3,8,2] [] [] t225297 = true := by
  decide +kernel
def t225296 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225296_ok : checkTreeNode 11 72 15 [5,4,0,1,6,0,12,3,8,2] [14] [] t225296 = true := by
  decide +kernel
def t225295 : CertTree := (.branch false t228246 [(2,t228247)])
theorem t225295_ok : checkTreeNode 11 72 15 [5,4,0,1,6,12,14,3,8,2] [] [] t225295 = true := by
  dsimp only [t225295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228246_ok,t228247_ok]
  decide +kernel
def t225294 : CertTree := (.conflictDup 1 3 4 6)
theorem t225294_ok : checkTreeNode 11 72 15 [5,4,14,1,6,12,0,3,8,2] [] [] t225294 = true := by
  decide +kernel
def t225293 : CertTree := (.dual 7 [(1,p 0x2a41cc2c418820c2)] [])
theorem t225293_ok : checkTreeNode 11 72 15 [5,4,0,1,6,12,0,3,8,2] [14] [] t225293 = true := by
  decide +kernel
def t225292 : CertTree := (.conflictDup 3 6 6 9)
theorem t225292_ok : checkTreeNode 11 72 15 [5,4,0,1,6,14,8,3,10,2] [] [] t225292 = true := by
  decide +kernel
def t225291 : CertTree := (.conflictDup 2 4 7 10)
theorem t225291_ok : checkTreeNode 11 72 15 [5,4,14,1,6,0,8,3,10,2] [] [] t225291 = true := by
  decide +kernel
def t225290 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225290_ok : checkTreeNode 11 72 15 [5,4,0,1,6,0,8,3,10,2] [14] [] t225290 = true := by
  decide +kernel
def t225289 : CertTree := (.conflictDup 4 6 6 8)
theorem t225289_ok : checkTreeNode 11 72 15 [4,9,0,1,11,6,14,3,5,2] [] [] t225289 = true := by
  decide +kernel
def t225288 : CertTree := (.advance 2 4 t228245)
theorem t225288_ok : checkTreeNode 11 72 15 [4,9,14,1,11,6,0,3,5,2] [] [] t225288 = true := by
  dsimp only [t225288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228245_ok]
  decide +kernel
def t225287 : CertTree := (.dual 7 [(1,p 0x2a41cc2c418820c2)] [])
theorem t225287_ok : checkTreeNode 11 72 15 [4,9,0,1,11,6,0,3,5,2] [14] [] t225287 = true := by
  decide +kernel
def t225286 : CertTree := (.conflictDup 0 3 6 10)
theorem t225286_ok : checkTreeNode 11 72 15 [4,9,11,1,0,6,14,3,5,2] [] [] t225286 = true := by
  decide +kernel
def t225285 : CertTree := (.conflictDup 1 3 4 6)
theorem t225285_ok : checkTreeNode 11 72 15 [4,9,11,1,14,6,0,3,5,2] [] [] t225285 = true := by
  decide +kernel
def t225284 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t225284_ok : checkTreeNode 11 72 15 [4,9,11,1,0,6,0,3,5,2] [14] [] t225284 = true := by
  decide +kernel
def t225283 : CertTree := (.advance 6 8 t228244)
theorem t225283_ok : checkTreeNode 11 72 15 [4,5,0,1,6,14,12,3,8,2] [] [] t225283 = true := by
  dsimp only [t225283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228244_ok]
  decide +kernel
def t225282 : CertTree := (.conflictDup 0 3 6 9)
theorem t225282_ok : checkTreeNode 11 72 15 [4,5,14,1,6,0,12,3,8,2] [] [] t225282 = true := by
  decide +kernel
def t225281 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t225281_ok : checkTreeNode 11 72 15 [4,5,0,1,6,0,12,3,8,2] [14] [] t225281 = true := by
  decide +kernel
def t225280 : CertTree := (.branch false t228242 [(2,t228243)])
theorem t225280_ok : checkTreeNode 11 72 15 [4,5,0,1,6,12,14,3,8,2] [] [] t225280 = true := by
  dsimp only [t225280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228242_ok,t228243_ok]
  decide +kernel
def t225279 : CertTree := (.conflictDup 1 3 3 6)
theorem t225279_ok : checkTreeNode 11 72 15 [4,5,14,1,6,12,0,3,8,2] [] [] t225279 = true := by
  decide +kernel
def t225278 : CertTree := (.dual 7 [(1,p 0x2a41cc2c418820c2)] [])
theorem t225278_ok : checkTreeNode 11 72 15 [4,5,0,1,6,12,0,3,8,2] [14] [] t225278 = true := by
  decide +kernel
def t225277 : CertTree := (.conflictDup 3 6 6 9)
theorem t225277_ok : checkTreeNode 11 72 15 [4,5,0,1,6,14,8,3,10,2] [] [] t225277 = true := by
  decide +kernel
def t225276 : CertTree := (.conflictDup 2 4 7 10)
theorem t225276_ok : checkTreeNode 11 72 15 [4,5,14,1,6,0,8,3,10,2] [] [] t225276 = true := by
  decide +kernel
def t225275 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225275_ok : checkTreeNode 11 72 15 [4,5,0,1,6,0,8,3,10,2] [14] [] t225275 = true := by
  decide +kernel
def t219133 : CertTree := (.branch false t225296 [(2,t225297),(5,t225298)])
theorem t219133_ok : checkTreeNode 11 72 14 [5,4,0,1,6,0,12,3,8,2] [] [] t219133 = true := by
  dsimp only [t219133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225296_ok,t225297_ok,t225298_ok]
  decide +kernel
def t219132 : CertTree := (.branch false t225293 [(2,t225294),(6,t225295)])
theorem t219132_ok : checkTreeNode 11 72 14 [5,4,0,1,6,12,0,3,8,2] [] [] t219132 = true := by
  dsimp only [t219132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225293_ok,t225294_ok,t225295_ok]
  decide +kernel
def t219131 : CertTree := (.branch false t225290 [(2,t225291),(5,t225292)])
theorem t219131_ok : checkTreeNode 11 72 14 [5,4,0,1,6,0,8,3,10,2] [] [] t219131 = true := by
  dsimp only [t219131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225290_ok,t225291_ok,t225292_ok]
  decide +kernel
def t219130 : CertTree := (.branch false t225287 [(2,t225288),(6,t225289)])
theorem t219130_ok : checkTreeNode 11 72 14 [4,9,0,1,11,6,0,3,5,2] [] [] t219130 = true := by
  dsimp only [t219130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225287_ok,t225288_ok,t225289_ok]
  decide +kernel
def t219129 : CertTree := (.branch false t225284 [(4,t225285),(6,t225286)])
theorem t219129_ok : checkTreeNode 11 72 14 [4,9,11,1,0,6,0,3,5,2] [] [] t219129 = true := by
  dsimp only [t219129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225284_ok,t225285_ok,t225286_ok]
  decide +kernel
def t219128 : CertTree := (.branch false t225281 [(2,t225282),(5,t225283)])
theorem t219128_ok : checkTreeNode 11 72 14 [4,5,0,1,6,0,12,3,8,2] [] [] t219128 = true := by
  dsimp only [t219128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225281_ok,t225282_ok,t225283_ok]
  decide +kernel
def t219127 : CertTree := (.branch false t225278 [(2,t225279),(6,t225280)])
theorem t219127_ok : checkTreeNode 11 72 14 [4,5,0,1,6,12,0,3,8,2] [] [] t219127 = true := by
  dsimp only [t219127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225278_ok,t225279_ok,t225280_ok]
  decide +kernel
def t219126 : CertTree := (.branch false t225275 [(2,t225276),(5,t225277)])
theorem t219126_ok : checkTreeNode 11 72 14 [4,5,0,1,6,0,8,3,10,2] [] [] t219126 = true := by
  dsimp only [t219126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225275_ok,t225276_ok,t225277_ok]
  decide +kernel
def t205556 : CertTree := (.advance 7 10 t219133)
theorem t205556_ok : checkTreeNode 11 72 13 [5,4,0,1,6,0,12,3,8,2] [] [] t205556 = true := by
  dsimp only [t205556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219133_ok]
  decide +kernel
def t205555 : CertTree := (.advance 7 10 t219132)
theorem t205555_ok : checkTreeNode 11 72 13 [5,4,0,1,6,12,0,3,8,2] [] [] t205555 = true := by
  dsimp only [t205555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219132_ok]
  decide +kernel
def t205554 : CertTree := (.conflictDup 2 4 7 10)
theorem t205554_ok : checkTreeNode 11 72 13 [5,4,12,1,6,0,0,3,8,2] [] [] t205554 = true := by
  decide +kernel
def t205553 : CertTree := (.dual 10004 [(78,p 0x15549314498834618828c2),(310,p 0x154c731431882c418820c2),(620,p 0x154c631431882c418820c2),(310,p 0x1544631431882c418820c2),(232,p 0x1e68c628631020c6),(698,p 0x318c)] [])
theorem t205553_ok : checkTreeNode 11 72 13 [5,4,0,1,6,0,0,3,8,2] [12] [] t205553 = true := by
  decide +kernel
def t205552 : CertTree := (.advance 7 9 t219131)
theorem t205552_ok : checkTreeNode 11 72 13 [5,4,0,1,6,0,8,3,10,2] [] [] t205552 = true := by
  dsimp only [t205552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219131_ok]
  decide +kernel
def t205551 : CertTree := (.advance 0 2 t219130)
theorem t205551_ok : checkTreeNode 11 72 13 [4,9,0,1,11,6,0,3,5,2] [] [] t205551 = true := by
  dsimp only [t205551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219130_ok]
  decide +kernel
def t205550 : CertTree := (.advance 0 2 t219129)
theorem t205550_ok : checkTreeNode 11 72 13 [4,9,11,1,0,6,0,3,5,2] [] [] t205550 = true := by
  dsimp only [t205550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219129_ok]
  decide +kernel
def t205549 : CertTree := (.advance 7 10 t219128)
theorem t205549_ok : checkTreeNode 11 72 13 [4,5,0,1,6,0,12,3,8,2] [] [] t205549 = true := by
  dsimp only [t205549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219128_ok]
  decide +kernel
def t205548 : CertTree := (.advance 7 10 t219127)
theorem t205548_ok : checkTreeNode 11 72 13 [4,5,0,1,6,12,0,3,8,2] [] [] t205548 = true := by
  dsimp only [t205548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219127_ok]
  decide +kernel
def t205547 : CertTree := (.conflictDup 2 4 7 10)
theorem t205547_ok : checkTreeNode 11 72 13 [4,5,12,1,6,0,0,3,8,2] [] [] t205547 = true := by
  decide +kernel
def t205546 : CertTree := (.dual 10004 [(78,p 0x15549314498834618828c2),(310,p 0x154c731431882c418820c2),(620,p 0x154c631431882c418820c2),(310,p 0x1544631431882c418820c2),(232,p 0x1e68c628631020c6),(698,p 0x318c)] [])
theorem t205546_ok : checkTreeNode 11 72 13 [4,5,0,1,6,0,0,3,8,2] [12] [] t205546 = true := by
  decide +kernel
def t205545 : CertTree := (.advance 7 9 t219126)
theorem t205545_ok : checkTreeNode 11 72 13 [4,5,0,1,6,0,8,3,10,2] [] [] t205545 = true := by
  dsimp only [t205545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219126_ok]
  decide +kernel
def t180575 : CertTree := (.branch false t205553 [(2,t205554),(5,t205555),(6,t205556)])
theorem t180575_ok : checkTreeNode 11 72 12 [5,4,0,1,6,0,0,3,8,2] [] [] t180575 = true := by
  dsimp only [t180575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205553_ok,t205554_ok,t205555_ok,t205556_ok]
  decide +kernel
def t180574 : CertTree := (.advance 8 10 t205552)
theorem t180574_ok : checkTreeNode 11 72 12 [5,4,0,1,6,0,8,3,10,2] [] [] t180574 = true := by
  dsimp only [t180574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205552_ok]
  decide +kernel
def t180573 : CertTree := (.dual 4 [(1,p 0xd18a41220c4)] [])
theorem t180573_ok : checkTreeNode 11 72 12 [4,9,0,1,0,6,11,3,5,2] [] [] t180573 = true := by
  decide +kernel
def t180572 : CertTree := (.advance 3 5 t205551)
theorem t180572_ok : checkTreeNode 11 72 12 [4,9,0,1,11,6,0,3,5,2] [] [] t180572 = true := by
  dsimp only [t180572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205551_ok]
  decide +kernel
def t180571 : CertTree := (.advance 2 4 t205550)
theorem t180571_ok : checkTreeNode 11 72 12 [4,9,11,1,0,6,0,3,5,2] [] [] t180571 = true := by
  dsimp only [t180571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205550_ok]
  decide +kernel
def t180570 : CertTree := (.dual 10004 [(78,p 0x1528e626494834618828c2),(310,p 0x1524e61e31482c418820c2),(620,p 0x1524e61a31482c418820c2),(310,p 0x1520e61a31482c418820c2),(232,p 0x39ce34629020c6),(698,p 0x162948)] [])
theorem t180570_ok : checkTreeNode 11 72 12 [4,9,0,1,0,6,0,3,5,2] [11] [] t180570 = true := by
  decide +kernel
def t180569 : CertTree := (.branch false t205546 [(2,t205547),(5,t205548),(6,t205549)])
theorem t180569_ok : checkTreeNode 11 72 12 [4,5,0,1,6,0,0,3,8,2] [] [] t180569 = true := by
  dsimp only [t180569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205546_ok,t205547_ok,t205548_ok,t205549_ok]
  decide +kernel
def t180568 : CertTree := (.advance 8 10 t205545)
theorem t180568_ok : checkTreeNode 11 72 12 [4,5,0,1,6,0,8,3,10,2] [] [] t180568 = true := by
  dsimp only [t180568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205545_ok]
  decide +kernel
def t146925 : CertTree := (.conflictDup 4 6 7 9)
theorem t146925_ok : checkTreeNode 11 72 11 [5,4,0,1,7,6,0,3,10,2] [] [] t146925 = true := by
  decide +kernel
def t146924 : CertTree := (.conflictDup 4 6 6 8)
theorem t146924_ok : checkTreeNode 11 72 11 [5,4,0,1,7,6,10,3,0,2] [] [] t146924 = true := by
  decide +kernel
def t146923 : CertTree := (.conflictDup 1 3 3 6)
theorem t146923_ok : checkTreeNode 11 72 11 [5,4,10,1,7,6,0,3,0,2] [] [] t146923 = true := by
  decide +kernel
def t146922 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t146922_ok : checkTreeNode 11 72 11 [5,4,0,1,7,6,0,3,0,2] [10] [] t146922 = true := by
  decide +kernel
def t146921 : CertTree := (.advance 7 9 t180575)
theorem t146921_ok : checkTreeNode 11 72 11 [5,4,0,1,6,0,0,3,8,2] [] [] t146921 = true := by
  dsimp only [t146921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180575_ok]
  decide +kernel
def t146920 : CertTree := (.advance 6 8 t180574)
theorem t146920_ok : checkTreeNode 11 72 11 [5,4,0,1,6,0,8,3,10,2] [] [] t146920 = true := by
  dsimp only [t146920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180574_ok]
  decide +kernel
def t146919 : CertTree := (.dual 11 [(1,p 0xa94940a49c524c34618828c2)] [])
theorem t146919_ok : checkTreeNode 11 72 11 [5,4,0,1,6,10,8,3,0,2] [] [] t146919 = true := by
  decide +kernel
def t146918 : CertTree := (.conflictDup 2 4 6 8)
theorem t146918_ok : checkTreeNode 11 72 11 [5,4,10,1,6,0,8,3,0,2] [] [] t146918 = true := by
  decide +kernel
def t146917 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t146917_ok : checkTreeNode 11 72 11 [5,4,0,1,6,0,8,3,0,2] [10] [] t146917 = true := by
  decide +kernel
def t146916 : CertTree := (.conflictDup 3 6 7 10)
theorem t146916_ok : checkTreeNode 11 72 11 [5,4,0,1,6,8,0,3,10,2] [] [] t146916 = true := by
  decide +kernel
def t146915 : CertTree := (.dual 11 [(1,p 0xa94940a49c524c34618828c2)] [])
theorem t146915_ok : checkTreeNode 11 72 11 [5,4,0,1,6,8,10,3,0,2] [] [] t146915 = true := by
  decide +kernel
def t146914 : CertTree := (.conflictDup 1 3 4 6)
theorem t146914_ok : checkTreeNode 11 72 11 [5,4,10,1,6,8,0,3,0,2] [] [] t146914 = true := by
  decide +kernel
def t146913 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t146913_ok : checkTreeNode 11 72 11 [5,4,0,1,6,8,0,3,0,2] [10] [] t146913 = true := by
  decide +kernel
def t146912 : CertTree := (.branch false t180570 [(2,t180571),(4,t180572),(6,t180573)])
theorem t146912_ok : checkTreeNode 11 72 11 [4,9,0,1,0,6,0,3,5,2] [] [] t146912 = true := by
  dsimp only [t146912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180570_ok,t180571_ok,t180572_ok,t180573_ok]
  decide +kernel
def t146911 : CertTree := (.conflictDup 4 6 7 9)
theorem t146911_ok : checkTreeNode 11 72 11 [4,5,0,1,7,6,0,3,10,2] [] [] t146911 = true := by
  decide +kernel
def t146910 : CertTree := (.conflictDup 4 6 6 8)
theorem t146910_ok : checkTreeNode 11 72 11 [4,5,0,1,7,6,10,3,0,2] [] [] t146910 = true := by
  decide +kernel
def t146909 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t146909_ok : checkTreeNode 11 72 11 [4,5,10,1,7,6,0,3,0,2] [] [] t146909 = true := by
  decide +kernel
def t146908 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t146908_ok : checkTreeNode 11 72 11 [4,5,0,1,7,6,0,3,0,2] [10] [] t146908 = true := by
  decide +kernel
def t146907 : CertTree := (.advance 7 9 t180569)
theorem t146907_ok : checkTreeNode 11 72 11 [4,5,0,1,6,0,0,3,8,2] [] [] t146907 = true := by
  dsimp only [t146907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180569_ok]
  decide +kernel
def t146906 : CertTree := (.advance 6 8 t180568)
theorem t146906_ok : checkTreeNode 11 72 11 [4,5,0,1,6,0,8,3,10,2] [] [] t146906 = true := by
  dsimp only [t146906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180568_ok]
  decide +kernel
def t146905 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c34518828c2),(1053,p 0x54a4a0524e2c418820c2),(789,p 0x5252)] [])
theorem t146905_ok : checkTreeNode 11 72 11 [4,5,0,1,6,10,8,3,0,2] [] [] t146905 = true := by
  decide +kernel
def t146904 : CertTree := (.conflictDup 2 4 6 8)
theorem t146904_ok : checkTreeNode 11 72 11 [4,5,10,1,6,0,8,3,0,2] [] [] t146904 = true := by
  decide +kernel
def t146903 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t146903_ok : checkTreeNode 11 72 11 [4,5,0,1,6,0,8,3,0,2] [10] [] t146903 = true := by
  decide +kernel
def t146902 : CertTree := (.conflictDup 3 6 7 10)
theorem t146902_ok : checkTreeNode 11 72 11 [4,5,0,1,6,8,0,3,10,2] [] [] t146902 = true := by
  decide +kernel
def t146901 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t146901_ok : checkTreeNode 11 72 11 [4,5,0,1,6,8,10,3,0,2] [] [] t146901 = true := by
  decide +kernel
def t146900 : CertTree := (.conflictDup 1 3 3 6)
theorem t146900_ok : checkTreeNode 11 72 11 [4,5,10,1,6,8,0,3,0,2] [] [] t146900 = true := by
  decide +kernel
def t146899 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t146899_ok : checkTreeNode 11 72 11 [4,5,0,1,6,8,0,3,0,2] [10] [] t146899 = true := by
  decide +kernel
def t107701 : CertTree := (.branch false t146922 [(2,t146923),(6,t146924),(8,t146925)])
theorem t107701_ok : checkTreeNode 11 72 10 [5,4,0,1,7,6,0,3,0,2] [] [] t107701 = true := by
  dsimp only [t107701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146922_ok,t146923_ok,t146924_ok,t146925_ok]
  decide +kernel
def t107700 : CertTree := (.advance 8 10 t146921)
theorem t107700_ok : checkTreeNode 11 72 10 [5,4,0,1,6,0,0,3,8,2] [] [] t107700 = true := by
  dsimp only [t107700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146921_ok]
  decide +kernel
def t107699 : CertTree := (.branch false t146917 [(2,t146918),(5,t146919),(8,t146920)])
theorem t107699_ok : checkTreeNode 11 72 10 [5,4,0,1,6,0,8,3,0,2] [] [] t107699 = true := by
  dsimp only [t107699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146917_ok,t146918_ok,t146919_ok,t146920_ok]
  decide +kernel
def t107698 : CertTree := (.branch false t146913 [(2,t146914),(6,t146915),(8,t146916)])
theorem t107698_ok : checkTreeNode 11 72 10 [5,4,0,1,6,8,0,3,0,2] [] [] t107698 = true := by
  dsimp only [t107698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146913_ok,t146914_ok,t146915_ok,t146916_ok]
  decide +kernel
def t107697 : CertTree := (.dual 10004 [(78,p 0x4c929069a2882),(310,p 0x3c62905922082),(930,p 0x3462905922082),(232,p 0x34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t107697_ok : checkTreeNode 11 72 10 [4,0,0,1,0,6,9,3,5,2] [] [] t107697 = true := by
  decide +kernel
def t107696 : CertTree := (.conflictDup 3 5 7 10)
theorem t107696_ok : checkTreeNode 11 72 10 [4,0,0,1,9,6,0,3,5,2] [] [] t107696 = true := by
  decide +kernel
def t107695 : CertTree := (.conflictDup 2 4 7 10)
theorem t107695_ok : checkTreeNode 11 72 10 [4,0,9,1,0,6,0,3,5,2] [] [] t107695 = true := by
  decide +kernel
def t107694 : CertTree := (.advance 7 10 t146912)
theorem t107694_ok : checkTreeNode 11 72 10 [4,9,0,1,0,6,0,3,5,2] [] [] t107694 = true := by
  dsimp only [t107694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146912_ok]
  decide +kernel
def t107693 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t107693_ok : checkTreeNode 11 72 10 [4,0,0,1,0,6,0,3,5,2] [9] [] t107693 = true := by
  decide +kernel
def t107692 : CertTree := (.conflictDup 4 6 7 9)
theorem t107692_ok : checkTreeNode 11 72 10 [4,6,0,1,7,5,0,3,9,2] [] [] t107692 = true := by
  decide +kernel
def t107691 : CertTree := (.conflictDup 4 6 6 8)
theorem t107691_ok : checkTreeNode 11 72 10 [4,6,0,1,7,5,9,3,0,2] [] [] t107691 = true := by
  decide +kernel
def t107690 : CertTree := (.conflictDup 0 2 2 4)
theorem t107690_ok : checkTreeNode 11 72 10 [4,6,9,1,7,5,0,3,0,2] [] [] t107690 = true := by
  decide +kernel
def t107689 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t107689_ok : checkTreeNode 11 72 10 [4,6,0,1,7,5,0,3,0,2] [9] [] t107689 = true := by
  decide +kernel
def t107688 : CertTree := (.conflictDup 0 2 7 9)
theorem t107688_ok : checkTreeNode 11 72 10 [4,8,0,1,5,0,7,3,9,2] [] [] t107688 = true := by
  decide +kernel
def t107687 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t107687_ok : checkTreeNode 11 72 10 [4,8,0,1,5,9,7,3,0,2] [] [] t107687 = true := by
  decide +kernel
def t107686 : CertTree := (.conflictDup 2 4 6 8)
theorem t107686_ok : checkTreeNode 11 72 10 [4,8,9,1,5,0,7,3,0,2] [] [] t107686 = true := by
  decide +kernel
def t107685 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t107685_ok : checkTreeNode 11 72 10 [4,8,0,1,5,0,7,3,0,2] [9] [] t107685 = true := by
  decide +kernel
def t107684 : CertTree := (.conflictDup 0 2 8 10)
theorem t107684_ok : checkTreeNode 11 72 10 [4,7,0,1,5,8,0,3,9,2] [] [] t107684 = true := by
  decide +kernel
def t107683 : CertTree := (.dual 10000 [(909,p 0x54a4a0524e2c418820c2),(455,p 0x54a4a0524e24418818c2),(454,p 0x2a52501c318818c2)] [])
theorem t107683_ok : checkTreeNode 11 72 10 [4,7,0,1,5,8,9,3,0,2] [] [] t107683 = true := by
  decide +kernel
def t107682 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t107682_ok : checkTreeNode 11 72 10 [4,7,9,1,5,8,0,3,0,2] [] [] t107682 = true := by
  decide +kernel
def t107681 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t107681_ok : checkTreeNode 11 72 10 [4,7,0,1,5,8,0,3,0,2] [9] [] t107681 = true := by
  decide +kernel
def t107680 : CertTree := (.branch false t146908 [(2,t146909),(6,t146910),(8,t146911)])
theorem t107680_ok : checkTreeNode 11 72 10 [4,5,0,1,7,6,0,3,0,2] [] [] t107680 = true := by
  dsimp only [t107680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146908_ok,t146909_ok,t146910_ok,t146911_ok]
  decide +kernel
def t107679 : CertTree := (.advance 8 10 t146907)
theorem t107679_ok : checkTreeNode 11 72 10 [4,5,0,1,6,0,0,3,8,2] [] [] t107679 = true := by
  dsimp only [t107679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146907_ok]
  decide +kernel
def t107678 : CertTree := (.branch false t146903 [(2,t146904),(5,t146905),(8,t146906)])
theorem t107678_ok : checkTreeNode 11 72 10 [4,5,0,1,6,0,8,3,0,2] [] [] t107678 = true := by
  dsimp only [t107678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146903_ok,t146904_ok,t146905_ok,t146906_ok]
  decide +kernel
def t107677 : CertTree := (.branch false t146899 [(2,t146900),(6,t146901),(8,t146902)])
theorem t107677_ok : checkTreeNode 11 72 10 [4,5,0,1,6,8,0,3,0,2] [] [] t107677 = true := by
  dsimp only [t107677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146899_ok,t146900_ok,t146901_ok,t146902_ok]
  decide +kernel
def t68309 : CertTree := (.conflictDup 0 2 7 9)
theorem t68309_ok : checkTreeNode 11 72 9 [7,4,0,1,5,0,0,3,8,2] [] [] t68309 = true := by
  decide +kernel
def t68308 : CertTree := (.conflictDup 0 2 6 8)
theorem t68308_ok : checkTreeNode 11 72 9 [7,4,0,1,5,0,8,3,0,2] [] [] t68308 = true := by
  decide +kernel
def t68307 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t68307_ok : checkTreeNode 11 72 9 [7,4,0,1,5,8,0,3,0,2] [] [] t68307 = true := by
  decide +kernel
def t68306 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t68306_ok : checkTreeNode 11 72 9 [7,4,8,1,5,0,0,3,0,2] [] [] t68306 = true := by
  decide +kernel
def t68305 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t68305_ok : checkTreeNode 11 72 9 [7,4,0,1,5,0,0,3,0,2] [8] [] t68305 = true := by
  decide +kernel
def t68304 : CertTree := (.advance 0 2 t107701)
theorem t68304_ok : checkTreeNode 11 72 9 [5,4,0,1,7,6,0,3,0,2] [] [] t68304 = true := by
  dsimp only [t68304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107701_ok]
  decide +kernel
def t68303 : CertTree := (.advance 0 2 t107700)
theorem t68303_ok : checkTreeNode 11 72 9 [5,4,0,1,6,0,0,3,8,2] [] [] t68303 = true := by
  dsimp only [t68303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107700_ok]
  decide +kernel
def t68302 : CertTree := (.advance 0 2 t107699)
theorem t68302_ok : checkTreeNode 11 72 9 [5,4,0,1,6,0,8,3,0,2] [] [] t68302 = true := by
  dsimp only [t68302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107699_ok]
  decide +kernel
def t68301 : CertTree := (.advance 0 2 t107698)
theorem t68301_ok : checkTreeNode 11 72 9 [5,4,0,1,6,8,0,3,0,2] [] [] t68301 = true := by
  dsimp only [t68301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107698_ok]
  decide +kernel
def t68300 : CertTree := (.conflictDup 0 2 2 4)
theorem t68300_ok : checkTreeNode 11 72 9 [5,4,8,1,6,0,0,3,0,2] [] [] t68300 = true := by
  decide +kernel
def t68299 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t68299_ok : checkTreeNode 11 72 9 [5,4,0,1,6,0,0,3,0,2] [8] [] t68299 = true := by
  decide +kernel
def t68298 : CertTree := (.branch false t107693 [(1,t107694),(2,t107695),(4,t107696),(6,t107697)])
theorem t68298_ok : checkTreeNode 11 72 9 [4,0,0,1,0,6,0,3,5,2] [] [] t68298 = true := by
  dsimp only [t68298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107693_ok,t107694_ok,t107695_ok,t107696_ok,t107697_ok]
  decide +kernel
def t68297 : CertTree := (.branch false t107689 [(2,t107690),(6,t107691),(8,t107692)])
theorem t68297_ok : checkTreeNode 11 72 9 [4,6,0,1,7,5,0,3,0,2] [] [] t68297 = true := by
  dsimp only [t68297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107689_ok,t107690_ok,t107691_ok,t107692_ok]
  decide +kernel
def t68296 : CertTree := (.conflictDup 6 8 8 10)
theorem t68296_ok : checkTreeNode 11 72 9 [4,0,0,1,5,0,7,3,8,2] [] [] t68296 = true := by
  decide +kernel
def t68295 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t68295_ok : checkTreeNode 11 72 9 [4,0,0,1,5,8,7,3,0,2] [] [] t68295 = true := by
  decide +kernel
def t68294 : CertTree := (.dual 10000 [(769,p 0x54a4a0524e448314418818c3162882),(385,p 0x2a525029271e318a18c4122082),(769,p 0x2a525018c60a1082)] [])
theorem t68294_ok : checkTreeNode 11 72 9 [4,0,8,1,5,0,7,3,0,2] [] [] t68294 = true := by
  decide +kernel
def t68293 : CertTree := (.branch false t107685 [(2,t107686),(5,t107687),(8,t107688)])
theorem t68293_ok : checkTreeNode 11 72 9 [4,8,0,1,5,0,7,3,0,2] [] [] t68293 = true := by
  dsimp only [t68293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107685_ok,t107686_ok,t107687_ok,t107688_ok]
  decide +kernel
def t68292 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t68292_ok : checkTreeNode 11 72 9 [4,0,0,1,5,0,7,3,0,2] [8] [] t68292 = true := by
  decide +kernel
def t68291 : CertTree := (.conflictDup 0 2 7 9)
theorem t68291_ok : checkTreeNode 11 72 9 [4,7,0,1,5,0,0,3,8,2] [] [] t68291 = true := by
  decide +kernel
def t68290 : CertTree := (.conflictDup 0 2 6 8)
theorem t68290_ok : checkTreeNode 11 72 9 [4,7,0,1,5,0,8,3,0,2] [] [] t68290 = true := by
  decide +kernel
def t68289 : CertTree := (.branch false t107681 [(2,t107682),(6,t107683),(8,t107684)])
theorem t68289_ok : checkTreeNode 11 72 9 [4,7,0,1,5,8,0,3,0,2] [] [] t68289 = true := by
  dsimp only [t68289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107681_ok,t107682_ok,t107683_ok,t107684_ok]
  decide +kernel
def t68288 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t68288_ok : checkTreeNode 11 72 9 [4,7,8,1,5,0,0,3,0,2] [] [] t68288 = true := by
  decide +kernel
def t68287 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t68287_ok : checkTreeNode 11 72 9 [4,7,0,1,5,0,0,3,0,2] [8] [] t68287 = true := by
  decide +kernel
def t68286 : CertTree := (.conflictDup 6 8 8 10)
theorem t68286_ok : checkTreeNode 11 72 9 [4,5,0,1,0,6,7,3,8,2] [] [] t68286 = true := by
  decide +kernel
def t68285 : CertTree := (.conflictDup 0 2 3 5)
theorem t68285_ok : checkTreeNode 11 72 9 [4,5,0,1,8,6,7,3,0,2] [] [] t68285 = true := by
  decide +kernel
def t68284 : CertTree := (.conflictDup 1 3 5 7)
theorem t68284_ok : checkTreeNode 11 72 9 [4,5,8,1,0,6,7,3,0,2] [] [] t68284 = true := by
  decide +kernel
def t68283 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t68283_ok : checkTreeNode 11 72 9 [4,5,0,1,0,6,7,3,0,2] [8] [] t68283 = true := by
  decide +kernel
def t68282 : CertTree := (.advance 0 2 t107680)
theorem t68282_ok : checkTreeNode 11 72 9 [4,5,0,1,7,6,0,3,0,2] [] [] t68282 = true := by
  dsimp only [t68282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107680_ok]
  decide +kernel
def t68281 : CertTree := (.advance 0 2 t107679)
theorem t68281_ok : checkTreeNode 11 72 9 [4,5,0,1,6,0,0,3,8,2] [] [] t68281 = true := by
  dsimp only [t68281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107679_ok]
  decide +kernel
def t68280 : CertTree := (.advance 0 2 t107678)
theorem t68280_ok : checkTreeNode 11 72 9 [4,5,0,1,6,0,8,3,0,2] [] [] t68280 = true := by
  dsimp only [t68280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107678_ok]
  decide +kernel
def t68279 : CertTree := (.advance 0 2 t107677)
theorem t68279_ok : checkTreeNode 11 72 9 [4,5,0,1,6,8,0,3,0,2] [] [] t68279 = true := by
  dsimp only [t68279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107677_ok]
  decide +kernel
def t68278 : CertTree := (.conflictDup 0 2 2 4)
theorem t68278_ok : checkTreeNode 11 72 9 [4,5,8,1,6,0,0,3,0,2] [] [] t68278 = true := by
  decide +kernel
def t68277 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t68277_ok : checkTreeNode 11 72 9 [4,5,0,1,6,0,0,3,0,2] [8] [] t68277 = true := by
  decide +kernel
def t36727 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t36727_ok : checkTreeNode 11 72 8 [0,4,0,1,0,5,7,3,6,2] [] [] t36727 = true := by
  decide +kernel
def t36726 : CertTree := (.conflictDup 3 5 8 10)
theorem t36726_ok : checkTreeNode 11 72 8 [0,4,0,1,7,5,0,3,6,2] [] [] t36726 = true := by
  decide +kernel
def t36725 : CertTree := (.conflictDup 2 4 8 10)
theorem t36725_ok : checkTreeNode 11 72 8 [0,4,7,1,0,5,0,3,6,2] [] [] t36725 = true := by
  decide +kernel
def t36724 : CertTree := (.conflictDup 0 2 7 10)
theorem t36724_ok : checkTreeNode 11 72 8 [7,4,0,1,0,5,0,3,6,2] [] [] t36724 = true := by
  decide +kernel
def t36723 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36723_ok : checkTreeNode 11 72 8 [0,4,0,1,0,5,0,3,6,2] [7] [] t36723 = true := by
  decide +kernel
def t36722 : CertTree := (.conflictDup 0 2 7 9)
theorem t36722_ok : checkTreeNode 11 72 8 [6,4,0,1,0,5,0,3,7,2] [] [] t36722 = true := by
  decide +kernel
def t36721 : CertTree := (.conflictDup 0 2 6 8)
theorem t36721_ok : checkTreeNode 11 72 8 [6,4,0,1,0,5,7,3,0,2] [] [] t36721 = true := by
  decide +kernel
def t36720 : CertTree := (.dual 16 [(1,p 0x54a4a0a94730839441c834618830c2),(2,p 0xa94940839c20c6)] [])
theorem t36720_ok : checkTreeNode 11 72 8 [6,4,0,1,7,5,0,3,0,2] [] [] t36720 = true := by
  decide +kernel
def t36719 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36719_ok : checkTreeNode 11 72 8 [6,4,7,1,0,5,0,3,0,2] [] [] t36719 = true := by
  decide +kernel
def t36718 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36718_ok : checkTreeNode 11 72 8 [6,4,0,1,0,5,0,3,0,2] [7] [] t36718 = true := by
  decide +kernel
def t36717 : CertTree := (.dual 10000 [(222,p 0x2aa90628731068a310b),(1556,p 0x2668c62863105883105),(2889,p 0x78c6305)] [])
theorem t36717_ok : checkTreeNode 11 72 8 [0,4,0,1,5,0,0,3,7,2] [] [] t36717 = true := by
  decide +kernel
def t36716 : CertTree := (.dual 10001 [(263,p 0xa94940a49ca90628731068a310b),(1053,p 0xa94940a49c88e62863105883109),(789,p 0x29290c6305),(2895,p 0x3)] [])
theorem t36716_ok : checkTreeNode 11 72 8 [0,4,0,1,5,0,7,3,0,2] [] [] t36716 = true := by
  decide +kernel
def t36715 : CertTree := (.dual 11 [(1,p 0xa94941520e610728839068c310b),(1,p 0x29290e7385),(3,p 0x129483)] [])
theorem t36715_ok : checkTreeNode 11 72 8 [0,4,0,1,5,7,0,3,0,2] [] [] t36715 = true := by
  decide +kernel
def t36714 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t36714_ok : checkTreeNode 11 72 8 [0,4,7,1,5,0,0,3,0,2] [] [] t36714 = true := by
  decide +kernel
def t36713 : CertTree := (.branch false t68305 [(2,t68306),(5,t68307),(6,t68308),(8,t68309)])
theorem t36713_ok : checkTreeNode 11 72 8 [7,4,0,1,5,0,0,3,0,2] [] [] t36713 = true := by
  dsimp only [t36713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68305_ok,t68306_ok,t68307_ok,t68308_ok,t68309_ok]
  decide +kernel
def t36712 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t36712_ok : checkTreeNode 11 72 8 [0,4,0,1,5,0,0,3,0,2] [7] [] t36712 = true := by
  decide +kernel
def t36711 : CertTree := (.conflictDup 0 2 8 10)
theorem t36711_ok : checkTreeNode 11 72 8 [5,4,0,1,0,6,0,3,7,2] [] [] t36711 = true := by
  decide +kernel
def t36710 : CertTree := (.dual 10001 [(278,p 0x54a4a0524e292622414834518820c2),(833,p 0x54a4a0524e29261e39482c418820c2),(278,p 0x1529281a314824418820c2)] [])
theorem t36710_ok : checkTreeNode 11 72 8 [5,4,0,1,0,6,7,3,0,2] [] [] t36710 = true := by
  decide +kernel
def t36709 : CertTree := (.advance 3 5 t68304)
theorem t36709_ok : checkTreeNode 11 72 8 [5,4,0,1,7,6,0,3,0,2] [] [] t36709 = true := by
  dsimp only [t36709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68304_ok]
  decide +kernel
def t36708 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36708_ok : checkTreeNode 11 72 8 [5,4,7,1,0,6,0,3,0,2] [] [] t36708 = true := by
  decide +kernel
def t36707 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36707_ok : checkTreeNode 11 72 8 [5,4,0,1,0,6,0,3,0,2] [7] [] t36707 = true := by
  decide +kernel
def t36706 : CertTree := (.branch false t68299 [(2,t68300),(5,t68301),(6,t68302),(8,t68303)])
theorem t36706_ok : checkTreeNode 11 72 8 [5,4,0,1,6,0,0,3,0,2] [] [] t36706 = true := by
  dsimp only [t36706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68299_ok,t68300_ok,t68301_ok,t68302_ok,t68303_ok]
  decide +kernel
def t36705 : CertTree := (.advance 7 9 t68298)
theorem t36705_ok : checkTreeNode 11 72 8 [4,0,0,1,0,6,0,3,5,2] [] [] t36705 = true := by
  dsimp only [t36705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68298_ok]
  decide +kernel
def t36704 : CertTree := (.conflictDup 0 2 7 9)
theorem t36704_ok : checkTreeNode 11 72 8 [4,6,0,1,0,0,5,3,7,2] [] [] t36704 = true := by
  decide +kernel
def t36703 : CertTree := (.dual 10001 [(278,p 0x54a4a0524e292622414834518820c2),(833,p 0x54a4a0524e29261e39482c418820c2),(278,p 0x1529281a314824418820c2)] [])
theorem t36703_ok : checkTreeNode 11 72 8 [4,6,0,1,0,7,5,3,0,2] [] [] t36703 = true := by
  decide +kernel
def t36702 : CertTree := (.conflictDup 3 5 6 8)
theorem t36702_ok : checkTreeNode 11 72 8 [4,6,0,1,7,0,5,3,0,2] [] [] t36702 = true := by
  decide +kernel
def t36701 : CertTree := (.conflictDup 2 4 6 8)
theorem t36701_ok : checkTreeNode 11 72 8 [4,6,7,1,0,0,5,3,0,2] [] [] t36701 = true := by
  decide +kernel
def t36700 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t36700_ok : checkTreeNode 11 72 8 [4,6,0,1,0,0,5,3,0,2] [7] [] t36700 = true := by
  decide +kernel
def t36699 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t36699_ok : checkTreeNode 11 72 8 [4,0,0,1,0,5,7,3,6,2] [] [] t36699 = true := by
  decide +kernel
def t36698 : CertTree := (.conflictDup 3 5 8 10)
theorem t36698_ok : checkTreeNode 11 72 8 [4,0,0,1,7,5,0,3,6,2] [] [] t36698 = true := by
  decide +kernel
def t36697 : CertTree := (.conflictDup 2 4 8 10)
theorem t36697_ok : checkTreeNode 11 72 8 [4,0,7,1,0,5,0,3,6,2] [] [] t36697 = true := by
  decide +kernel
def t36696 : CertTree := (.conflictDup 0 2 7 10)
theorem t36696_ok : checkTreeNode 11 72 8 [4,7,0,1,0,5,0,3,6,2] [] [] t36696 = true := by
  decide +kernel
def t36695 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36695_ok : checkTreeNode 11 72 8 [4,0,0,1,0,5,0,3,6,2] [7] [] t36695 = true := by
  decide +kernel
def t36694 : CertTree := (.conflictDup 0 2 7 9)
theorem t36694_ok : checkTreeNode 11 72 8 [4,6,0,1,0,5,0,3,7,2] [] [] t36694 = true := by
  decide +kernel
def t36693 : CertTree := (.conflictDup 0 2 6 8)
theorem t36693_ok : checkTreeNode 11 72 8 [4,6,0,1,0,5,7,3,0,2] [] [] t36693 = true := by
  decide +kernel
def t36692 : CertTree := (.advance 3 5 t68297)
theorem t36692_ok : checkTreeNode 11 72 8 [4,6,0,1,7,5,0,3,0,2] [] [] t36692 = true := by
  dsimp only [t36692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68297_ok]
  decide +kernel
def t36691 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36691_ok : checkTreeNode 11 72 8 [4,6,7,1,0,5,0,3,0,2] [] [] t36691 = true := by
  decide +kernel
def t36690 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36690_ok : checkTreeNode 11 72 8 [4,6,0,1,0,5,0,3,0,2] [7] [] t36690 = true := by
  decide +kernel
def t36689 : CertTree := (.dual 4 [(1,p 0x2268c628631048a1082),(1,p 0x44631848a1082)] [])
theorem t36689_ok : checkTreeNode 11 72 8 [4,0,0,1,5,0,0,3,7,2] [] [] t36689 = true := by
  decide +kernel
def t36688 : CertTree := (.branch false t68292 [(1,t68293),(2,t68294),(5,t68295),(8,t68296)])
theorem t36688_ok : checkTreeNode 11 72 8 [4,0,0,1,5,0,7,3,0,2] [] [] t36688 = true := by
  dsimp only [t36688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68292_ok,t68293_ok,t68294_ok,t68295_ok,t68296_ok]
  decide +kernel
def t36687 : CertTree := (.dual 16 [(1,p 0xa94941528e610728839069a3082),(2,p 0xa94940839c48a1082)] [])
theorem t36687_ok : checkTreeNode 11 72 8 [4,0,0,1,5,7,0,3,0,2] [] [] t36687 = true := by
  decide +kernel
def t36686 : CertTree := (.dual 10001 [(541,p 0xa949415548314398818c3162882),(405,p 0xa949415447314318818c3162882),(405,p 0x54a4a099a318a18c4122082),(1217,p 0x4a52)] [])
theorem t36686_ok : checkTreeNode 11 72 8 [4,0,7,1,5,0,0,3,0,2] [] [] t36686 = true := by
  decide +kernel
def t36685 : CertTree := (.branch false t68287 [(2,t68288),(5,t68289),(6,t68290),(8,t68291)])
theorem t36685_ok : checkTreeNode 11 72 8 [4,7,0,1,5,0,0,3,0,2] [] [] t36685 = true := by
  dsimp only [t36685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68287_ok,t68288_ok,t68289_ok,t68290_ok,t68291_ok]
  decide +kernel
def t36684 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t36684_ok : checkTreeNode 11 72 8 [4,0,0,1,5,0,0,3,0,2] [7] [] t36684 = true := by
  decide +kernel
def t36683 : CertTree := (.conflictDup 0 2 8 10)
theorem t36683_ok : checkTreeNode 11 72 8 [4,5,0,1,0,6,0,3,7,2] [] [] t36683 = true := by
  decide +kernel
def t36682 : CertTree := (.branch false t68283 [(2,t68284),(4,t68285),(8,t68286)])
theorem t36682_ok : checkTreeNode 11 72 8 [4,5,0,1,0,6,7,3,0,2] [] [] t36682 = true := by
  dsimp only [t36682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68283_ok,t68284_ok,t68285_ok,t68286_ok]
  decide +kernel
def t36681 : CertTree := (.advance 3 5 t68282)
theorem t36681_ok : checkTreeNode 11 72 8 [4,5,0,1,7,6,0,3,0,2] [] [] t36681 = true := by
  dsimp only [t36681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68282_ok]
  decide +kernel
def t36680 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t36680_ok : checkTreeNode 11 72 8 [4,5,7,1,0,6,0,3,0,2] [] [] t36680 = true := by
  decide +kernel
def t36679 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36679_ok : checkTreeNode 11 72 8 [4,5,0,1,0,6,0,3,0,2] [7] [] t36679 = true := by
  decide +kernel
def t36678 : CertTree := (.branch false t68277 [(2,t68278),(5,t68279),(6,t68280),(8,t68281)])
theorem t36678_ok : checkTreeNode 11 72 8 [4,5,0,1,6,0,0,3,0,2] [] [] t36678 = true := by
  dsimp only [t36678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68277_ok,t68278_ok,t68279_ok,t68280_ok,t68281_ok]
  decide +kernel
def t17111 : CertTree := (.dual 30 [(1,p 0x1544729068a310b),(2,p 0x113c62905883109),(2,p 0xf3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t17111_ok : checkTreeNode 11 72 7 [0,4,0,1,0,0,6,3,5,2] [] [] t17111 = true := by
  decide +kernel
def t17110 : CertTree := (.dual 10000 [(833,p 0x2a41cc3462904883105),(1667,p 0x2239cc3462904883105),(5000,p 0x3)] [])
theorem t17110_ok : checkTreeNode 11 72 7 [0,4,0,1,0,6,0,3,5,2] [] [] t17110 = true := by
  decide +kernel
def t17109 : CertTree := (.conflictDup 3 5 8 10)
theorem t17109_ok : checkTreeNode 11 72 7 [0,4,0,1,6,0,0,3,5,2] [] [] t17109 = true := by
  decide +kernel
def t17108 : CertTree := (.conflictDup 2 4 8 10)
theorem t17108_ok : checkTreeNode 11 72 7 [0,4,6,1,0,0,0,3,5,2] [] [] t17108 = true := by
  decide +kernel
def t17107 : CertTree := (.conflictDup 0 2 7 10)
theorem t17107_ok : checkTreeNode 11 72 7 [6,4,0,1,0,0,0,3,5,2] [] [] t17107 = true := by
  decide +kernel
def t17106 : CertTree := (.dual 30 [(1,p 0x55544729068a310b),(2,p 0x5513c62905883109),(2,p 0x3cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t17106_ok : checkTreeNode 11 72 7 [0,4,0,1,0,0,0,3,5,2] [6] [] t17106 = true := by
  decide +kernel
def t17105 : CertTree := (.branch false t36723 [(0,t36724),(2,t36725),(4,t36726),(6,t36727)])
theorem t17105_ok : checkTreeNode 11 72 7 [0,4,0,1,0,5,0,3,6,2] [] [] t17105 = true := by
  dsimp only [t17105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36723_ok,t36724_ok,t36725_ok,t36726_ok,t36727_ok]
  decide +kernel
def t17104 : CertTree := (.dual 20 [(1,p 0xa94940a49c524c4482905883109),(1,p 0x54a4a0524e3c62905883109),(1,p 0x54a4a0524e3c62904883109)] [])
theorem t17104_ok : checkTreeNode 11 72 7 [0,4,0,1,0,5,6,3,0,2] [] [] t17104 = true := by
  decide +kernel
def t17103 : CertTree := (.dual 10 [(1,p 0xa94941520e610728839068a310b),(4,p 0x129483)] [])
theorem t17103_ok : checkTreeNode 11 72 7 [0,4,0,1,6,5,0,3,0,2] [] [] t17103 = true := by
  decide +kernel
def t17102 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t17102_ok : checkTreeNode 11 72 7 [0,4,6,1,0,5,0,3,0,2] [] [] t17102 = true := by
  decide +kernel
def t17101 : CertTree := (.branch false t36718 [(2,t36719),(4,t36720),(6,t36721),(8,t36722)])
theorem t17101_ok : checkTreeNode 11 72 7 [6,4,0,1,0,5,0,3,0,2] [] [] t17101 = true := by
  dsimp only [t17101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36718_ok,t36719_ok,t36720_ok,t36721_ok,t36722_ok]
  decide +kernel
def t17100 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t17100_ok : checkTreeNode 11 72 7 [0,4,0,1,0,5,0,3,0,2] [6] [] t17100 = true := by
  decide +kernel
def t17099 : CertTree := (.branch false t36712 [(0,t36713),(2,t36714),(5,t36715),(6,t36716),(8,t36717)])
theorem t17099_ok : checkTreeNode 11 72 7 [0,4,0,1,5,0,0,3,0,2] [] [] t17099 = true := by
  dsimp only [t17099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36712_ok,t36713_ok,t36714_ok,t36715_ok,t36716_ok,t36717_ok]
  decide +kernel
def t17098 : CertTree := (.conflictDup 0 2 7 9)
theorem t17098_ok : checkTreeNode 11 72 7 [5,4,0,1,0,0,0,3,6,2] [] [] t17098 = true := by
  decide +kernel
def t17097 : CertTree := (.conflictDup 0 2 6 8)
theorem t17097_ok : checkTreeNode 11 72 7 [5,4,0,1,0,0,6,3,0,2] [] [] t17097 = true := by
  decide +kernel
def t17096 : CertTree := (.branch false t36707 [(2,t36708),(4,t36709),(6,t36710),(8,t36711)])
theorem t17096_ok : checkTreeNode 11 72 7 [5,4,0,1,0,6,0,3,0,2] [] [] t17096 = true := by
  dsimp only [t17096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36707_ok,t36708_ok,t36709_ok,t36710_ok,t36711_ok]
  decide +kernel
def t17095 : CertTree := (.advance 3 5 t36706)
theorem t17095_ok : checkTreeNode 11 72 7 [5,4,0,1,6,0,0,3,0,2] [] [] t17095 = true := by
  dsimp only [t17095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36706_ok]
  decide +kernel
def t17094 : CertTree := (.dual 10000 [(833,p 0xa94941144d18a40c51852882942),(1667,p 0x152928228962948)] [])
theorem t17094_ok : checkTreeNode 11 72 7 [5,4,6,1,0,0,0,3,0,2] [] [] t17094 = true := by
  decide +kernel
def t17093 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t17093_ok : checkTreeNode 11 72 7 [5,4,0,1,0,0,0,3,0,2] [6] [] t17093 = true := by
  decide +kernel
def t17092 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t17092_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,6,3,5,2] [] [] t17092 = true := by
  decide +kernel
def t17091 : CertTree := (.advance 8 10 t36705)
theorem t17091_ok : checkTreeNode 11 72 7 [4,0,0,1,0,6,0,3,5,2] [] [] t17091 = true := by
  dsimp only [t17091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36705_ok]
  decide +kernel
def t17090 : CertTree := (.conflictDup 3 5 8 10)
theorem t17090_ok : checkTreeNode 11 72 7 [4,0,0,1,6,0,0,3,5,2] [] [] t17090 = true := by
  decide +kernel
def t17089 : CertTree := (.conflictDup 2 4 8 10)
theorem t17089_ok : checkTreeNode 11 72 7 [4,0,6,1,0,0,0,3,5,2] [] [] t17089 = true := by
  decide +kernel
def t17088 : CertTree := (.conflictDup 0 2 7 10)
theorem t17088_ok : checkTreeNode 11 72 7 [4,6,0,1,0,0,0,3,5,2] [] [] t17088 = true := by
  decide +kernel
def t17087 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t17087_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,0,3,5,2] [6] [] t17087 = true := by
  decide +kernel
def t17086 : CertTree := (.conflictDup 6 8 8 10)
theorem t17086_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,5,3,6,2] [] [] t17086 = true := by
  decide +kernel
def t17085 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c4482906922082),(833,p 0xa94940a49c524c3c72905922082),(417,p 0x48a1082)] [])
theorem t17085_ok : checkTreeNode 11 72 7 [4,0,0,1,0,6,5,3,0,2] [] [] t17085 = true := by
  decide +kernel
def t17084 : CertTree := (.dual 50 [(1,p 0xa94940a49ca9062883105962882),(3,p 0xa94940a49c89062883105962882),(1,p 0xa94940a49c89062883105962082),(3,p 0x15292814938631848a1082),(5,p 0x1084)] [])
theorem t17084_ok : checkTreeNode 11 72 7 [4,0,0,1,6,0,5,3,0,2] [] [] t17084 = true := by
  decide +kernel
def t17083 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t17083_ok : checkTreeNode 11 72 7 [4,0,6,1,0,0,5,3,0,2] [] [] t17083 = true := by
  decide +kernel
def t17082 : CertTree := (.branch false t36700 [(2,t36701),(4,t36702),(5,t36703),(8,t36704)])
theorem t17082_ok : checkTreeNode 11 72 7 [4,6,0,1,0,0,5,3,0,2] [] [] t17082 = true := by
  dsimp only [t17082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36700_ok,t36701_ok,t36702_ok,t36703_ok,t36704_ok]
  decide +kernel
def t17081 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t17081_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,5,3,0,2] [6] [] t17081 = true := by
  decide +kernel
def t17080 : CertTree := (.branch false t36695 [(1,t36696),(2,t36697),(4,t36698),(6,t36699)])
theorem t17080_ok : checkTreeNode 11 72 7 [4,0,0,1,0,5,0,3,6,2] [] [] t17080 = true := by
  dsimp only [t17080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36695_ok,t36696_ok,t36697_ok,t36698_ok,t36699_ok]
  decide +kernel
def t17079 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c4482906922082),(833,p 0xa94940a49c524c3c72905922082),(417,p 0x48a1082)] [])
theorem t17079_ok : checkTreeNode 11 72 7 [4,0,0,1,0,5,6,3,0,2] [] [] t17079 = true := by
  decide +kernel
def t17078 : CertTree := (.dual 10000 [(714,p 0xa94941528e610728839069a2882),(179,p 0x2a525044739848a1082),(893,p 0xa94940739c48a1082),(1428,p 0x1084)] [])
theorem t17078_ok : checkTreeNode 11 72 7 [4,0,0,1,6,5,0,3,0,2] [] [] t17078 = true := by
  decide +kernel
def t17077 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t17077_ok : checkTreeNode 11 72 7 [4,0,6,1,0,5,0,3,0,2] [] [] t17077 = true := by
  decide +kernel
def t17076 : CertTree := (.branch false t36690 [(2,t36691),(4,t36692),(6,t36693),(8,t36694)])
theorem t17076_ok : checkTreeNode 11 72 7 [4,6,0,1,0,5,0,3,0,2] [] [] t17076 = true := by
  dsimp only [t17076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36690_ok,t36691_ok,t36692_ok,t36693_ok,t36694_ok]
  decide +kernel
def t17075 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t17075_ok : checkTreeNode 11 72 7 [4,0,0,1,0,5,0,3,0,2] [6] [] t17075 = true := by
  decide +kernel
def t17074 : CertTree := (.branch false t36684 [(1,t36685),(2,t36686),(5,t36687),(6,t36688),(8,t36689)])
theorem t17074_ok : checkTreeNode 11 72 7 [4,0,0,1,5,0,0,3,0,2] [] [] t17074 = true := by
  dsimp only [t17074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36684_ok,t36685_ok,t36686_ok,t36687_ok,t36688_ok,t36689_ok]
  decide +kernel
def t17073 : CertTree := (.conflictDup 0 2 7 9)
theorem t17073_ok : checkTreeNode 11 72 7 [4,5,0,1,0,0,0,3,6,2] [] [] t17073 = true := by
  decide +kernel
def t17072 : CertTree := (.conflictDup 0 2 6 8)
theorem t17072_ok : checkTreeNode 11 72 7 [4,5,0,1,0,0,6,3,0,2] [] [] t17072 = true := by
  decide +kernel
def t17071 : CertTree := (.branch false t36679 [(2,t36680),(4,t36681),(6,t36682),(8,t36683)])
theorem t17071_ok : checkTreeNode 11 72 7 [4,5,0,1,0,6,0,3,0,2] [] [] t17071 = true := by
  dsimp only [t17071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36679_ok,t36680_ok,t36681_ok,t36682_ok,t36683_ok]
  decide +kernel
def t17070 : CertTree := (.advance 3 5 t36678)
theorem t17070_ok : checkTreeNode 11 72 7 [4,5,0,1,6,0,0,3,0,2] [] [] t17070 = true := by
  dsimp only [t17070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36678_ok]
  decide +kernel
def t17069 : CertTree := (.dual 10000 [(833,p 0xa94941144d18a40c51852882942),(1667,p 0x152928228962948)] [])
theorem t17069_ok : checkTreeNode 11 72 7 [4,5,6,1,0,0,0,3,0,2] [] [] t17069 = true := by
  decide +kernel
def t17068 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t17068_ok : checkTreeNode 11 72 7 [4,5,0,1,0,0,0,3,0,2] [6] [] t17068 = true := by
  decide +kernel
def t6050 : CertTree := (.branch false t17106 [(0,t17107),(2,t17108),(4,t17109),(5,t17110),(6,t17111)])
theorem t6050_ok : checkTreeNode 11 72 6 [0,4,0,1,0,0,0,3,5,2] [] [] t6050 = true := by
  dsimp only [t6050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17106_ok,t17107_ok,t17108_ok,t17109_ok,t17110_ok,t17111_ok]
  decide +kernel
def t6049 : CertTree := (.dual 10004 [(455,p 0x15292814939544829058a3109),(454,p 0x1529281493913c62905883109),(455,p 0x1529281493913462905883109),(227,p 0x54a4a058a5205)] [])
theorem t6049_ok : checkTreeNode 11 72 6 [0,4,0,1,0,0,5,3,0,2] [] [] t6049 = true := by
  decide +kernel
def t6048 : CertTree := (.branch false t17100 [(0,t17101),(2,t17102),(4,t17103),(6,t17104),(8,t17105)])
theorem t6048_ok : checkTreeNode 11 72 6 [0,4,0,1,0,5,0,3,0,2] [] [] t6048 = true := by
  dsimp only [t6048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17100_ok,t17101_ok,t17102_ok,t17103_ok,t17104_ok,t17105_ok]
  decide +kernel
def t6047 : CertTree := (.advance 3 5 t17099)
theorem t6047_ok : checkTreeNode 11 72 6 [0,4,0,1,5,0,0,3,0,2] [] [] t6047 = true := by
  dsimp only [t6047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17099_ok]
  decide +kernel
def t6046 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a30a510b),(2,p 0xa94941544f18a40a5189),(2,p 0x54a4a079e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t6046_ok : checkTreeNode 11 72 6 [0,4,5,1,0,0,0,3,0,2] [] [] t6046 = true := by
  decide +kernel
def t6045 : CertTree := (.branch false t17093 [(2,t17094),(4,t17095),(5,t17096),(6,t17097),(8,t17098)])
theorem t6045_ok : checkTreeNode 11 72 6 [5,4,0,1,0,0,0,3,0,2] [] [] t6045 = true := by
  dsimp only [t6045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17093_ok,t17094_ok,t17095_ok,t17096_ok,t17097_ok,t17098_ok]
  decide +kernel
def t6044 : CertTree := (.dual 30 [(1,p 0x2a525055544729068a310b),(2,p 0x2a52505513c62905883109),(2,p 0x2a52503cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t6044_ok : checkTreeNode 11 72 6 [0,4,0,1,0,0,0,3,0,2] [5] [] t6044 = true := by
  decide +kernel
def t6043 : CertTree := (.branch false t17087 [(1,t17088),(2,t17089),(4,t17090),(5,t17091),(6,t17092)])
theorem t6043_ok : checkTreeNode 11 72 6 [4,0,0,1,0,0,0,3,5,2] [] [] t6043 = true := by
  dsimp only [t6043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17087_ok,t17088_ok,t17089_ok,t17090_ok,t17091_ok,t17092_ok]
  decide +kernel
def t6042 : CertTree := (.branch false t17081 [(1,t17082),(2,t17083),(4,t17084),(5,t17085),(8,t17086)])
theorem t6042_ok : checkTreeNode 11 72 6 [4,0,0,1,0,0,5,3,0,2] [] [] t6042 = true := by
  dsimp only [t6042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17081_ok,t17082_ok,t17083_ok,t17084_ok,t17085_ok,t17086_ok]
  decide +kernel
def t6041 : CertTree := (.branch false t17075 [(1,t17076),(2,t17077),(4,t17078),(6,t17079),(8,t17080)])
theorem t6041_ok : checkTreeNode 11 72 6 [4,0,0,1,0,5,0,3,0,2] [] [] t6041 = true := by
  dsimp only [t6041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17075_ok,t17076_ok,t17077_ok,t17078_ok,t17079_ok,t17080_ok]
  decide +kernel
def t6040 : CertTree := (.advance 3 5 t17074)
theorem t6040_ok : checkTreeNode 11 72 6 [4,0,0,1,5,0,0,3,0,2] [] [] t6040 = true := by
  dsimp only [t6040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17074_ok]
  decide +kernel
def t6039 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t6039_ok : checkTreeNode 11 72 6 [4,0,5,1,0,0,0,3,0,2] [] [] t6039 = true := by
  decide +kernel
def t6038 : CertTree := (.branch false t17068 [(2,t17069),(4,t17070),(5,t17071),(6,t17072),(8,t17073)])
theorem t6038_ok : checkTreeNode 11 72 6 [4,5,0,1,0,0,0,3,0,2] [] [] t6038 = true := by
  dsimp only [t6038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17068_ok,t17069_ok,t17070_ok,t17071_ok,t17072_ok,t17073_ok]
  decide +kernel
def t6037 : CertTree := (.dual 30 [(1,p 0x2a52505554472906962882),(2,p 0x2a52505513c62905922082),(2,p 0x2a52503cf34529038e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t6037_ok : checkTreeNode 11 72 6 [4,0,0,1,0,0,0,3,0,2] [5] [] t6037 = true := by
  decide +kernel
def t1671 : CertTree := (.dual 10001 [(761,p 0x2a525055320c510620d2cb),(272,p 0x2a525054d18c50c620b245),(163,p 0x2a525044d18c50c620b245),(108,p 0x2a525044d18c50c6209145),(1957,p 0x4a52143),(3152,p 0x3)] [])
theorem t1671_ok : checkTreeNode 11 72 5 [0,0,0,1,4,0,0,3,0,2] [] [] t1671 = true := by
  decide +kernel
def t1670 : CertTree := (.dual 9999 [(833,p 0x2a52505533c629031462c9),(417,p 0x2a52504d13462903146249),(208,p 0x2a525044f3452902946249),(209,p 0x29291e318c1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t1670_ok : checkTreeNode 11 72 5 [0,0,4,1,0,0,0,3,0,2] [] [] t1670 = true := by
  decide +kernel
def t1669 : CertTree := (.branch false t6044 [(0,t6045),(2,t6046),(4,t6047),(5,t6048),(6,t6049),(8,t6050)])
theorem t1669_ok : checkTreeNode 11 72 5 [0,4,0,1,0,0,0,3,0,2] [] [] t1669 = true := by
  dsimp only [t1669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6044_ok,t6045_ok,t6046_ok,t6047_ok,t6048_ok,t6049_ok,t6050_ok]
  decide +kernel
def t1668 : CertTree := (.branch false t6037 [(1,t6038),(2,t6039),(4,t6040),(5,t6041),(6,t6042),(8,t6043)])
theorem t1668_ok : checkTreeNode 11 72 5 [4,0,0,1,0,0,0,3,0,2] [] [] t1668 = true := by
  dsimp only [t1668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6037_ok,t6038_ok,t6039_ok,t6040_ok,t6041_ok,t6042_ok,t6043_ok]
  decide +kernel
end Pure11L72
