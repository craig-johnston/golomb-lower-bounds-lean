import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t216370 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t216370_ok : checkTreeNode 11 72 14 [5,1,0,3,8,13,7,2,10,4] [] [] t216370 = true := by
  decide +kernel
def t216369 : CertTree := (.conflictDup 1 3 8 10)
theorem t216369_ok : checkTreeNode 11 72 14 [5,1,13,3,8,0,7,2,10,4] [] [] t216369 = true := by
  decide +kernel
def t216368 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t216368_ok : checkTreeNode 11 72 14 [5,1,0,3,8,0,7,2,10,4] [13] [] t216368 = true := by
  decide +kernel
def t200180 : CertTree := (.branch false t216368 [(2,t216369),(5,t216370)])
theorem t200180_ok : checkTreeNode 11 72 13 [5,1,0,3,8,0,7,2,10,4] [] [] t200180 = true := by
  dsimp only [t200180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216368_ok,t216369_ok,t216370_ok]
  decide +kernel
def t200179 : CertTree := (.conflictDup 3 6 6 9)
theorem t200179_ok : checkTreeNode 11 72 13 [4,1,0,3,8,10,12,2,7,6] [] [] t200179 = true := by
  decide +kernel
def t200178 : CertTree := (.conflictDup 1 3 8 10)
theorem t200178_ok : checkTreeNode 11 72 13 [4,1,12,3,8,10,0,2,7,6] [] [] t200178 = true := by
  decide +kernel
def t200177 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t200177_ok : checkTreeNode 11 72 13 [4,1,0,3,8,10,0,2,7,6] [12] [] t200177 = true := by
  decide +kernel
def t173079 : CertTree := (.advance 7 9 t200180)
theorem t173079_ok : checkTreeNode 11 72 12 [5,1,0,3,8,0,7,2,10,4] [] [] t173079 = true := by
  dsimp only [t173079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200180_ok]
  decide +kernel
def t173078 : CertTree := (.branch false t200177 [(2,t200178),(6,t200179)])
theorem t173078_ok : checkTreeNode 11 72 12 [4,1,0,3,8,10,0,2,7,6] [] [] t173078 = true := by
  dsimp only [t173078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200177_ok,t200178_ok,t200179_ok]
  decide +kernel
def t173077 : CertTree := (.conflictDup 6 8 8 10)
theorem t173077_ok : checkTreeNode 11 72 12 [4,1,0,3,9,10,11,2,6,7] [] [] t173077 = true := by
  decide +kernel
def t173076 : CertTree := (.conflictDup 1 4 7 10)
theorem t173076_ok : checkTreeNode 11 72 12 [4,1,11,3,9,10,0,2,6,7] [] [] t173076 = true := by
  decide +kernel
def t173075 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t173075_ok : checkTreeNode 11 72 12 [4,1,0,3,9,10,0,2,6,7] [11] [] t173075 = true := by
  decide +kernel
def t138231 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t138231_ok : checkTreeNode 11 72 11 [6,1,0,3,5,0,10,2,9,4] [] [] t138231 = true := by
  decide +kernel
def t138230 : CertTree := (.conflictDup 4 6 7 10)
theorem t138230_ok : checkTreeNode 11 72 11 [6,1,0,3,5,10,0,2,9,4] [] [] t138230 = true := by
  decide +kernel
def t138229 : CertTree := (.conflictDup 2 4 8 10)
theorem t138229_ok : checkTreeNode 11 72 11 [6,1,10,3,5,0,0,2,9,4] [] [] t138229 = true := by
  decide +kernel
def t138228 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138228_ok : checkTreeNode 11 72 11 [6,1,0,3,5,0,0,2,9,4] [10] [] t138228 = true := by
  decide +kernel
def t138227 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t138227_ok : checkTreeNode 11 72 11 [5,1,0,3,0,8,10,2,7,4] [] [] t138227 = true := by
  decide +kernel
def t138226 : CertTree := (.conflictDup 3 5 7 10)
theorem t138226_ok : checkTreeNode 11 72 11 [5,1,0,3,10,8,0,2,7,4] [] [] t138226 = true := by
  decide +kernel
def t138225 : CertTree := (.conflictDup 1 3 8 10)
theorem t138225_ok : checkTreeNode 11 72 11 [5,1,10,3,0,8,0,2,7,4] [] [] t138225 = true := by
  decide +kernel
def t138224 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138224_ok : checkTreeNode 11 72 11 [5,1,0,3,0,8,0,2,7,4] [10] [] t138224 = true := by
  decide +kernel
def t138223 : CertTree := (.advance 3 5 t173079)
theorem t138223_ok : checkTreeNode 11 72 11 [5,1,0,3,8,0,7,2,10,4] [] [] t138223 = true := by
  dsimp only [t138223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173079_ok]
  decide +kernel
def t138222 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t138222_ok : checkTreeNode 11 72 11 [5,1,0,3,8,10,7,2,0,4] [] [] t138222 = true := by
  decide +kernel
def t138221 : CertTree := (.conflictDup 1 3 3 5)
theorem t138221_ok : checkTreeNode 11 72 11 [5,1,10,3,8,0,7,2,0,4] [] [] t138221 = true := by
  decide +kernel
def t138220 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t138220_ok : checkTreeNode 11 72 11 [5,1,0,3,8,0,7,2,0,4] [10] [] t138220 = true := by
  decide +kernel
def t138219 : CertTree := (.dual 16 [(1,p 0x1e314824418820c2),(2,p 0x1a314824418818c2)] [])
theorem t138219_ok : checkTreeNode 11 72 11 [4,1,0,3,0,8,10,2,7,6] [] [] t138219 = true := by
  decide +kernel
def t138218 : CertTree := (.conflictDup 3 5 8 10)
theorem t138218_ok : checkTreeNode 11 72 11 [4,1,0,3,10,8,0,2,7,6] [] [] t138218 = true := by
  decide +kernel
def t138217 : CertTree := (.conflictDup 2 4 8 10)
theorem t138217_ok : checkTreeNode 11 72 11 [4,1,10,3,0,8,0,2,7,6] [] [] t138217 = true := by
  decide +kernel
def t138216 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t138216_ok : checkTreeNode 11 72 11 [4,1,0,3,0,8,0,2,7,6] [10] [] t138216 = true := by
  decide +kernel
def t138215 : CertTree := (.dual 8 [(1,p 0x44631431882c518820c2),(3,p 0x318c)] [])
theorem t138215_ok : checkTreeNode 11 72 11 [4,1,0,3,8,0,10,2,7,6] [] [] t138215 = true := by
  decide +kernel
def t138214 : CertTree := (.advance 3 5 t173078)
theorem t138214_ok : checkTreeNode 11 72 11 [4,1,0,3,8,10,0,2,7,6] [] [] t138214 = true := by
  dsimp only [t138214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173078_ok]
  decide +kernel
def t138213 : CertTree := (.conflictDup 2 4 8 10)
theorem t138213_ok : checkTreeNode 11 72 11 [4,1,10,3,8,0,0,2,7,6] [] [] t138213 = true := by
  decide +kernel
def t138212 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138212_ok : checkTreeNode 11 72 11 [4,1,0,3,8,0,0,2,7,6] [10] [] t138212 = true := by
  decide +kernel
def t138211 : CertTree := (.conflictDup 3 5 6 8)
theorem t138211_ok : checkTreeNode 11 72 11 [4,1,0,3,9,0,10,2,6,7] [] [] t138211 = true := by
  decide +kernel
def t138210 : CertTree := (.branch false t173075 [(2,t173076),(6,t173077)])
theorem t138210_ok : checkTreeNode 11 72 11 [4,1,0,3,9,10,0,2,6,7] [] [] t138210 = true := by
  dsimp only [t138210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t173075_ok,t173076_ok,t173077_ok]
  decide +kernel
def t138209 : CertTree := (.conflictDup 2 4 8 10)
theorem t138209_ok : checkTreeNode 11 72 11 [4,1,10,3,9,0,0,2,6,7] [] [] t138209 = true := by
  decide +kernel
def t138208 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t138208_ok : checkTreeNode 11 72 11 [4,1,0,3,9,0,0,2,6,7] [10] [] t138208 = true := by
  decide +kernel
def t99414 : CertTree := (.conflictDup 5 7 7 10)
theorem t99414_ok : checkTreeNode 11 72 10 [6,1,0,3,0,5,9,2,8,4] [] [] t99414 = true := by
  decide +kernel
def t99413 : CertTree := (.conflictDup 3 5 8 10)
theorem t99413_ok : checkTreeNode 11 72 10 [6,1,0,3,9,5,0,2,8,4] [] [] t99413 = true := by
  decide +kernel
def t99412 : CertTree := (.conflictDup 2 4 8 10)
theorem t99412_ok : checkTreeNode 11 72 10 [6,1,9,3,0,5,0,2,8,4] [] [] t99412 = true := by
  decide +kernel
def t99411 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99411_ok : checkTreeNode 11 72 10 [6,1,0,3,0,5,0,2,8,4] [9] [] t99411 = true := by
  decide +kernel
def t99410 : CertTree := (.conflictDup 4 6 8 10)
theorem t99410_ok : checkTreeNode 11 72 10 [6,1,0,3,8,5,0,2,9,4] [] [] t99410 = true := by
  decide +kernel
def t99409 : CertTree := (.conflictDup 3 5 6 8)
theorem t99409_ok : checkTreeNode 11 72 10 [6,1,0,3,8,5,9,2,0,4] [] [] t99409 = true := by
  decide +kernel
def t99408 : CertTree := (.conflictDup 1 4 4 6)
theorem t99408_ok : checkTreeNode 11 72 10 [6,1,9,3,8,5,0,2,0,4] [] [] t99408 = true := by
  decide +kernel
def t99407 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99407_ok : checkTreeNode 11 72 10 [6,1,0,3,8,5,0,2,0,4] [9] [] t99407 = true := by
  decide +kernel
def t99406 : CertTree := (.branch false t138228 [(2,t138229),(5,t138230),(6,t138231)])
theorem t99406_ok : checkTreeNode 11 72 10 [6,1,0,3,5,0,0,2,9,4] [] [] t99406 = true := by
  dsimp only [t99406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138228_ok,t138229_ok,t138230_ok,t138231_ok]
  decide +kernel
def t99405 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t99405_ok : checkTreeNode 11 72 10 [6,1,0,3,5,0,9,2,0,4] [] [] t99405 = true := by
  decide +kernel
def t99404 : CertTree := (.dual 20 [(1,p 0x54a4a0a92730839441c834518828c2),(1,p 0x54a4a0a90730839439c834518828c2),(7,p 0x4a52)] [])
theorem t99404_ok : checkTreeNode 11 72 10 [6,1,0,3,5,9,0,2,0,4] [] [] t99404 = true := by
  decide +kernel
def t99403 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t99403_ok : checkTreeNode 11 72 10 [6,1,9,3,5,0,0,2,0,4] [] [] t99403 = true := by
  decide +kernel
def t99402 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t99402_ok : checkTreeNode 11 72 10 [6,1,0,3,5,0,0,2,0,4] [9] [] t99402 = true := by
  decide +kernel
def t99401 : CertTree := (.branch false t138224 [(2,t138225),(4,t138226),(6,t138227)])
theorem t99401_ok : checkTreeNode 11 72 10 [5,1,0,3,0,8,0,2,7,4] [] [] t99401 = true := by
  dsimp only [t99401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138224_ok,t138225_ok,t138226_ok,t138227_ok]
  decide +kernel
def t99400 : CertTree := (.branch false t138220 [(2,t138221),(5,t138222),(8,t138223)])
theorem t99400_ok : checkTreeNode 11 72 10 [5,1,0,3,8,0,7,2,0,4] [] [] t99400 = true := by
  dsimp only [t99400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138220_ok,t138221_ok,t138222_ok,t138223_ok]
  decide +kernel
def t99399 : CertTree := (.dual 10001 [(263,p 0x2239482c518820c2),(790,p 0x22394824418820c2),(526,p 0x1e294824418820c2)] [])
theorem t99399_ok : checkTreeNode 11 72 10 [5,1,0,3,0,7,9,2,8,4] [] [] t99399 = true := by
  decide +kernel
def t99398 : CertTree := (.conflictDup 3 5 8 10)
theorem t99398_ok : checkTreeNode 11 72 10 [5,1,0,3,9,7,0,2,8,4] [] [] t99398 = true := by
  decide +kernel
def t99397 : CertTree := (.conflictDup 2 4 8 10)
theorem t99397_ok : checkTreeNode 11 72 10 [5,1,9,3,0,7,0,2,8,4] [] [] t99397 = true := by
  decide +kernel
def t99396 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99396_ok : checkTreeNode 11 72 10 [5,1,0,3,0,7,0,2,8,4] [9] [] t99396 = true := by
  decide +kernel
def t99395 : CertTree := (.conflictDup 4 6 7 10)
theorem t99395_ok : checkTreeNode 11 72 10 [5,1,0,3,8,7,0,2,9,4] [] [] t99395 = true := by
  decide +kernel
def t99394 : CertTree := (.conflictDup 3 5 6 8)
theorem t99394_ok : checkTreeNode 11 72 10 [5,1,0,3,8,7,9,2,0,4] [] [] t99394 = true := by
  decide +kernel
def t99393 : CertTree := (.conflictDup 0 3 4 6)
theorem t99393_ok : checkTreeNode 11 72 10 [5,1,9,3,8,7,0,2,0,4] [] [] t99393 = true := by
  decide +kernel
def t99392 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99392_ok : checkTreeNode 11 72 10 [5,1,0,3,8,7,0,2,0,4] [9] [] t99392 = true := by
  decide +kernel
def t99391 : CertTree := (.conflictDup 4 6 7 10)
theorem t99391_ok : checkTreeNode 11 72 10 [5,1,0,3,7,8,0,2,9,4] [] [] t99391 = true := by
  decide +kernel
def t99390 : CertTree := (.dual 10001 [(263,p 0xa94940a49c4a4c2c518820c2),(790,p 0xa94940a49c4a4c24418820c2),(526,p 0x54a4a04a4e24418820c2)] [])
theorem t99390_ok : checkTreeNode 11 72 10 [5,1,0,3,7,8,9,2,0,4] [] [] t99390 = true := by
  decide +kernel
def t99389 : CertTree := (.conflictDup 0 3 4 6)
theorem t99389_ok : checkTreeNode 11 72 10 [5,1,9,3,7,8,0,2,0,4] [] [] t99389 = true := by
  decide +kernel
def t99388 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99388_ok : checkTreeNode 11 72 10 [5,1,0,3,7,8,0,2,0,4] [9] [] t99388 = true := by
  decide +kernel
def t99387 : CertTree := (.branch false t138216 [(2,t138217),(4,t138218),(6,t138219)])
theorem t99387_ok : checkTreeNode 11 72 10 [4,1,0,3,0,8,0,2,7,6] [] [] t99387 = true := by
  dsimp only [t99387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138216_ok,t138217_ok,t138218_ok,t138219_ok]
  decide +kernel
def t99386 : CertTree := (.branch false t138212 [(2,t138213),(5,t138214),(6,t138215)])
theorem t99386_ok : checkTreeNode 11 72 10 [4,1,0,3,8,0,0,2,7,6] [] [] t99386 = true := by
  dsimp only [t99386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138212_ok,t138213_ok,t138214_ok,t138215_ok]
  decide +kernel
def t99385 : CertTree := (.conflictDup 5 7 7 10)
theorem t99385_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,9,2,8,6] [] [] t99385 = true := by
  decide +kernel
def t99384 : CertTree := (.conflictDup 4 6 7 10)
theorem t99384_ok : checkTreeNode 11 72 10 [4,1,0,3,9,7,0,2,8,6] [] [] t99384 = true := by
  decide +kernel
def t99383 : CertTree := (.conflictDup 0 3 8 10)
theorem t99383_ok : checkTreeNode 11 72 10 [4,1,9,3,0,7,0,2,8,6] [] [] t99383 = true := by
  decide +kernel
def t99382 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99382_ok : checkTreeNode 11 72 10 [4,1,0,3,0,7,0,2,8,6] [9] [] t99382 = true := by
  decide +kernel
def t99381 : CertTree := (.conflictDup 4 6 8 10)
theorem t99381_ok : checkTreeNode 11 72 10 [4,1,0,3,8,7,0,2,9,6] [] [] t99381 = true := by
  decide +kernel
def t99380 : CertTree := (.conflictDup 3 5 6 8)
theorem t99380_ok : checkTreeNode 11 72 10 [4,1,0,3,8,7,9,2,0,6] [] [] t99380 = true := by
  decide +kernel
def t99379 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t99379_ok : checkTreeNode 11 72 10 [4,1,9,3,8,7,0,2,0,6] [] [] t99379 = true := by
  decide +kernel
def t99378 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99378_ok : checkTreeNode 11 72 10 [4,1,0,3,8,7,0,2,0,6] [9] [] t99378 = true := by
  decide +kernel
def t99377 : CertTree := (.conflictDup 4 6 8 10)
theorem t99377_ok : checkTreeNode 11 72 10 [4,1,0,3,7,8,0,2,9,6] [] [] t99377 = true := by
  decide +kernel
def t99376 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t99376_ok : checkTreeNode 11 72 10 [4,1,0,3,7,8,9,2,0,6] [] [] t99376 = true := by
  decide +kernel
def t99375 : CertTree := (.conflictDup 1 3 3 5)
theorem t99375_ok : checkTreeNode 11 72 10 [4,1,9,3,7,8,0,2,0,6] [] [] t99375 = true := by
  decide +kernel
def t99374 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t99374_ok : checkTreeNode 11 72 10 [4,1,0,3,7,8,0,2,0,6] [9] [] t99374 = true := by
  decide +kernel
def t99373 : CertTree := (.dual 5 [(1,p 0x89a294824418818c2),(1,p 0x1a294a)] [])
theorem t99373_ok : checkTreeNode 11 72 10 [4,1,0,3,0,0,9,2,6,7] [] [] t99373 = true := by
  decide +kernel
def t99372 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t99372_ok : checkTreeNode 11 72 10 [4,1,0,3,0,9,0,2,6,7] [] [] t99372 = true := by
  decide +kernel
def t99371 : CertTree := (.branch false t138208 [(2,t138209),(5,t138210),(6,t138211)])
theorem t99371_ok : checkTreeNode 11 72 10 [4,1,0,3,9,0,0,2,6,7] [] [] t99371 = true := by
  dsimp only [t99371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t138208_ok,t138209_ok,t138210_ok,t138211_ok]
  decide +kernel
def t99370 : CertTree := (.conflictDup 1 4 8 10)
theorem t99370_ok : checkTreeNode 11 72 10 [4,1,9,3,0,0,0,2,6,7] [] [] t99370 = true := by
  decide +kernel
def t99369 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t99369_ok : checkTreeNode 11 72 10 [4,1,0,3,0,0,0,2,6,7] [9] [] t99369 = true := by
  decide +kernel
def t61235 : CertTree := (.branch false t99411 [(2,t99412),(4,t99413),(6,t99414)])
theorem t61235_ok : checkTreeNode 11 72 9 [6,1,0,3,0,5,0,2,8,4] [] [] t61235 = true := by
  dsimp only [t61235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99411_ok,t99412_ok,t99413_ok,t99414_ok]
  decide +kernel
def t61234 : CertTree := (.dual 40 [(2,p 0x54a4a0524e25262239482c518820c2),(3,p 0x54a4a0524e252622314824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t61234_ok : checkTreeNode 11 72 9 [6,1,0,3,0,5,8,2,0,4] [] [] t61234 = true := by
  decide +kernel
def t61233 : CertTree := (.branch false t99407 [(2,t99408),(6,t99409),(8,t99410)])
theorem t61233_ok : checkTreeNode 11 72 9 [6,1,0,3,8,5,0,2,0,4] [] [] t61233 = true := by
  dsimp only [t61233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99407_ok,t99408_ok,t99409_ok,t99410_ok]
  decide +kernel
def t61232 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t61232_ok : checkTreeNode 11 72 9 [6,1,8,3,0,5,0,2,0,4] [] [] t61232 = true := by
  decide +kernel
def t61231 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61231_ok : checkTreeNode 11 72 9 [6,1,0,3,0,5,0,2,0,4] [8] [] t61231 = true := by
  decide +kernel
def t61230 : CertTree := (.branch false t99402 [(2,t99403),(5,t99404),(6,t99405),(8,t99406)])
theorem t61230_ok : checkTreeNode 11 72 9 [6,1,0,3,5,0,0,2,0,4] [] [] t61230 = true := by
  dsimp only [t61230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99402_ok,t99403_ok,t99404_ok,t99405_ok,t99406_ok]
  decide +kernel
def t61229 : CertTree := (.dual 10002 [(1667,p 0x89a294824418820c2),(3333,p 0x1a294a),(1667,p 0x294a)] [])
theorem t61229_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,8,2,7,4] [] [] t61229 = true := by
  decide +kernel
def t61228 : CertTree := (.advance 7 9 t99401)
theorem t61228_ok : checkTreeNode 11 72 9 [5,1,0,3,0,8,0,2,7,4] [] [] t61228 = true := by
  dsimp only [t61228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99401_ok]
  decide +kernel
def t61227 : CertTree := (.conflictDup 3 5 8 10)
theorem t61227_ok : checkTreeNode 11 72 9 [5,1,0,3,8,0,0,2,7,4] [] [] t61227 = true := by
  decide +kernel
def t61226 : CertTree := (.conflictDup 2 4 8 10)
theorem t61226_ok : checkTreeNode 11 72 9 [5,1,8,3,0,0,0,2,7,4] [] [] t61226 = true := by
  decide +kernel
def t61225 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t61225_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,0,2,7,4] [8] [] t61225 = true := by
  decide +kernel
def t61224 : CertTree := (.dual 10002 [(1667,p 0x89a294824418820c2),(3333,p 0x1a294a),(1667,p 0x294a)] [])
theorem t61224_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,7,2,8,4] [] [] t61224 = true := by
  decide +kernel
def t61223 : CertTree := (.dual 40 [(2,p 0x54a4a0524e25262239482c518820c2),(3,p 0x54a4a0524e252622314824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t61223_ok : checkTreeNode 11 72 9 [5,1,0,3,0,8,7,2,0,4] [] [] t61223 = true := by
  decide +kernel
def t61222 : CertTree := (.advance 6 8 t99400)
theorem t61222_ok : checkTreeNode 11 72 9 [5,1,0,3,8,0,7,2,0,4] [] [] t61222 = true := by
  dsimp only [t61222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99400_ok]
  decide +kernel
def t61221 : CertTree := (.conflictDup 1 3 6 8)
theorem t61221_ok : checkTreeNode 11 72 9 [5,1,8,3,0,0,7,2,0,4] [] [] t61221 = true := by
  decide +kernel
def t61220 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t61220_ok : checkTreeNode 11 72 9 [5,1,0,3,0,0,7,2,0,4] [8] [] t61220 = true := by
  decide +kernel
def t61219 : CertTree := (.branch false t99396 [(2,t99397),(4,t99398),(6,t99399)])
theorem t61219_ok : checkTreeNode 11 72 9 [5,1,0,3,0,7,0,2,8,4] [] [] t61219 = true := by
  dsimp only [t61219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99396_ok,t99397_ok,t99398_ok,t99399_ok]
  decide +kernel
def t61218 : CertTree := (.dual 40 [(2,p 0x54a4a0524e25262239482c518820c2),(3,p 0x54a4a0524e252622314824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t61218_ok : checkTreeNode 11 72 9 [5,1,0,3,0,7,8,2,0,4] [] [] t61218 = true := by
  decide +kernel
def t61217 : CertTree := (.branch false t99392 [(2,t99393),(6,t99394),(8,t99395)])
theorem t61217_ok : checkTreeNode 11 72 9 [5,1,0,3,8,7,0,2,0,4] [] [] t61217 = true := by
  dsimp only [t61217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99392_ok,t99393_ok,t99394_ok,t99395_ok]
  decide +kernel
def t61216 : CertTree := (.dual 10000 [(1667,p 0xa94941120e61a2948),(1666,p 0x992940839c294a)] [])
theorem t61216_ok : checkTreeNode 11 72 9 [5,1,8,3,0,7,0,2,0,4] [] [] t61216 = true := by
  decide +kernel
def t61215 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61215_ok : checkTreeNode 11 72 9 [5,1,0,3,0,7,0,2,0,4] [8] [] t61215 = true := by
  decide +kernel
def t61214 : CertTree := (.conflictDup 3 5 7 9)
theorem t61214_ok : checkTreeNode 11 72 9 [5,1,0,3,7,0,0,2,8,4] [] [] t61214 = true := by
  decide +kernel
def t61213 : CertTree := (.conflictDup 3 5 6 8)
theorem t61213_ok : checkTreeNode 11 72 9 [5,1,0,3,7,0,8,2,0,4] [] [] t61213 = true := by
  decide +kernel
def t61212 : CertTree := (.branch false t99388 [(2,t99389),(6,t99390),(8,t99391)])
theorem t61212_ok : checkTreeNode 11 72 9 [5,1,0,3,7,8,0,2,0,4] [] [] t61212 = true := by
  dsimp only [t61212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99388_ok,t99389_ok,t99390_ok,t99391_ok]
  decide +kernel
def t61211 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t61211_ok : checkTreeNode 11 72 9 [5,1,8,3,7,0,0,2,0,4] [] [] t61211 = true := by
  decide +kernel
def t61210 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61210_ok : checkTreeNode 11 72 9 [5,1,0,3,7,0,0,2,0,4] [8] [] t61210 = true := by
  decide +kernel
def t61209 : CertTree := (.dual 10002 [(1667,p 0x89a294824418820c2),(3333,p 0x1a294a),(1667,p 0x294a)] [])
theorem t61209_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,8,2,7,6] [] [] t61209 = true := by
  decide +kernel
def t61208 : CertTree := (.advance 7 9 t99387)
theorem t61208_ok : checkTreeNode 11 72 9 [4,1,0,3,0,8,0,2,7,6] [] [] t61208 = true := by
  dsimp only [t61208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99387_ok]
  decide +kernel
def t61207 : CertTree := (.advance 7 9 t99386)
theorem t61207_ok : checkTreeNode 11 72 9 [4,1,0,3,8,0,0,2,7,6] [] [] t61207 = true := by
  dsimp only [t61207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99386_ok]
  decide +kernel
def t61206 : CertTree := (.conflictDup 0 3 8 10)
theorem t61206_ok : checkTreeNode 11 72 9 [4,1,8,3,0,0,0,2,7,6] [] [] t61206 = true := by
  decide +kernel
def t61205 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t61205_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,0,2,7,6] [8] [] t61205 = true := by
  decide +kernel
def t61204 : CertTree := (.branch false t99382 [(2,t99383),(4,t99384),(6,t99385)])
theorem t61204_ok : checkTreeNode 11 72 9 [4,1,0,3,0,7,0,2,8,6] [] [] t61204 = true := by
  dsimp only [t61204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99382_ok,t99383_ok,t99384_ok,t99385_ok]
  decide +kernel
def t61203 : CertTree := (.dual 40 [(2,p 0x54a4a0524e25262239482c518820c2),(3,p 0x54a4a0524e252622314824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t61203_ok : checkTreeNode 11 72 9 [4,1,0,3,0,7,8,2,0,6] [] [] t61203 = true := by
  decide +kernel
def t61202 : CertTree := (.branch false t99378 [(2,t99379),(6,t99380),(8,t99381)])
theorem t61202_ok : checkTreeNode 11 72 9 [4,1,0,3,8,7,0,2,0,6] [] [] t61202 = true := by
  dsimp only [t61202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99378_ok,t99379_ok,t99380_ok,t99381_ok]
  decide +kernel
def t61201 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t61201_ok : checkTreeNode 11 72 9 [4,1,8,3,0,7,0,2,0,6] [] [] t61201 = true := by
  decide +kernel
def t61200 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t61200_ok : checkTreeNode 11 72 9 [4,1,0,3,0,7,0,2,0,6] [8] [] t61200 = true := by
  decide +kernel
def t61199 : CertTree := (.conflictDup 3 5 7 9)
theorem t61199_ok : checkTreeNode 11 72 9 [4,1,0,3,7,0,0,2,8,6] [] [] t61199 = true := by
  decide +kernel
def t61198 : CertTree := (.conflictDup 3 5 6 8)
theorem t61198_ok : checkTreeNode 11 72 9 [4,1,0,3,7,0,8,2,0,6] [] [] t61198 = true := by
  decide +kernel
def t61197 : CertTree := (.branch false t99374 [(2,t99375),(6,t99376),(8,t99377)])
theorem t61197_ok : checkTreeNode 11 72 9 [4,1,0,3,7,8,0,2,0,6] [] [] t61197 = true := by
  dsimp only [t61197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99374_ok,t99375_ok,t99376_ok,t99377_ok]
  decide +kernel
def t61196 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t61196_ok : checkTreeNode 11 72 9 [4,1,8,3,7,0,0,2,0,6] [] [] t61196 = true := by
  decide +kernel
def t61195 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t61195_ok : checkTreeNode 11 72 9 [4,1,0,3,7,0,0,2,0,6] [8] [] t61195 = true := by
  decide +kernel
def t61194 : CertTree := (.branch false t99369 [(2,t99370),(4,t99371),(5,t99372),(6,t99373)])
theorem t61194_ok : checkTreeNode 11 72 9 [4,1,0,3,0,0,0,2,6,7] [] [] t61194 = true := by
  dsimp only [t61194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99369_ok,t99370_ok,t99371_ok,t99372_ok,t99373_ok]
  decide +kernel
def t31254 : CertTree := (.branch false t61231 [(2,t61232),(4,t61233),(6,t61234),(8,t61235)])
theorem t31254_ok : checkTreeNode 11 72 8 [6,1,0,3,0,5,0,2,0,4] [] [] t31254 = true := by
  dsimp only [t31254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61231_ok,t61232_ok,t61233_ok,t61234_ok,t61235_ok]
  decide +kernel
def t31253 : CertTree := (.advance 3 5 t61230)
theorem t31253_ok : checkTreeNode 11 72 8 [6,1,0,3,5,0,0,2,0,4] [] [] t31253 = true := by
  dsimp only [t31253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61230_ok]
  decide +kernel
def t31252 : CertTree := (.branch false t61225 [(2,t61226),(4,t61227),(5,t61228),(6,t61229)])
theorem t31252_ok : checkTreeNode 11 72 8 [5,1,0,3,0,0,0,2,7,4] [] [] t31252 = true := by
  dsimp only [t31252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61225_ok,t61226_ok,t61227_ok,t61228_ok,t61229_ok]
  decide +kernel
def t31251 : CertTree := (.branch false t61220 [(2,t61221),(4,t61222),(5,t61223),(8,t61224)])
theorem t31251_ok : checkTreeNode 11 72 8 [5,1,0,3,0,0,7,2,0,4] [] [] t31251 = true := by
  dsimp only [t31251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61220_ok,t61221_ok,t61222_ok,t61223_ok,t61224_ok]
  decide +kernel
def t31250 : CertTree := (.branch false t61215 [(2,t61216),(4,t61217),(6,t61218),(8,t61219)])
theorem t31250_ok : checkTreeNode 11 72 8 [5,1,0,3,0,7,0,2,0,4] [] [] t31250 = true := by
  dsimp only [t31250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61215_ok,t61216_ok,t61217_ok,t61218_ok,t61219_ok]
  decide +kernel
def t31249 : CertTree := (.branch false t61210 [(2,t61211),(5,t61212),(6,t61213),(8,t61214)])
theorem t31249_ok : checkTreeNode 11 72 8 [5,1,0,3,7,0,0,2,0,4] [] [] t31249 = true := by
  dsimp only [t31249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61210_ok,t61211_ok,t61212_ok,t61213_ok,t61214_ok]
  decide +kernel
def t31248 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t31248_ok : checkTreeNode 11 72 8 [5,1,7,3,0,0,0,2,0,4] [] [] t31248 = true := by
  decide +kernel
def t31247 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t31247_ok : checkTreeNode 11 72 8 [5,1,0,3,0,0,0,2,0,4] [7] [] t31247 = true := by
  decide +kernel
def t31246 : CertTree := (.branch false t61205 [(2,t61206),(4,t61207),(5,t61208),(6,t61209)])
theorem t31246_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,0,2,7,6] [] [] t31246 = true := by
  dsimp only [t31246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61205_ok,t61206_ok,t61207_ok,t61208_ok,t61209_ok]
  decide +kernel
def t31245 : CertTree := (.dual 5001 [(263,p 0xa94940a49c9a241482c518828c2),(439,p 0xa94940a49c89a314824418820c2),(175,p 0x5494a06962948)] [])
theorem t31245_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,7,2,0,6] [] [] t31245 = true := by
  decide +kernel
def t31244 : CertTree := (.branch false t61200 [(2,t61201),(4,t61202),(6,t61203),(8,t61204)])
theorem t31244_ok : checkTreeNode 11 72 8 [4,1,0,3,0,7,0,2,0,6] [] [] t31244 = true := by
  dsimp only [t31244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61200_ok,t61201_ok,t61202_ok,t61203_ok,t61204_ok]
  decide +kernel
def t31243 : CertTree := (.branch false t61195 [(2,t61196),(5,t61197),(6,t61198),(8,t61199)])
theorem t31243_ok : checkTreeNode 11 72 8 [4,1,0,3,7,0,0,2,0,6] [] [] t31243 = true := by
  dsimp only [t31243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61195_ok,t61196_ok,t61197_ok,t61198_ok,t61199_ok]
  decide +kernel
def t31242 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t31242_ok : checkTreeNode 11 72 8 [4,1,7,3,0,0,0,2,0,6] [] [] t31242 = true := by
  decide +kernel
def t31241 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t31241_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,0,2,0,6] [7] [] t31241 = true := by
  decide +kernel
def t31240 : CertTree := (.advance 7 9 t61194)
theorem t31240_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,0,2,6,7] [] [] t31240 = true := by
  dsimp only [t31240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61194_ok]
  decide +kernel
def t31239 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t31239_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,7,2,6,0] [] [] t31239 = true := by
  decide +kernel
def t31238 : CertTree := (.dual 10002 [(714,p 0x15294914a41524e62231482c518820c2),(715,p 0x15294914a41320e61a314824418820c2),(1428,p 0xa528294a),(3572,p 0x5294)] [])
theorem t31238_ok : checkTreeNode 11 72 8 [4,1,0,3,0,7,0,2,6,0] [] [] t31238 = true := by
  decide +kernel
def t31237 : CertTree := (.dual 10000 [(1111,p 0x15294914a4154c831431882c518828c2),(1111,p 0xa528318c),(4445,p 0x5294)] [])
theorem t31237_ok : checkTreeNode 11 72 8 [4,1,0,3,7,0,0,2,6,0] [] [] t31237 = true := by
  decide +kernel
def t31236 : CertTree := (.conflictDup 1 3 7 9)
theorem t31236_ok : checkTreeNode 11 72 8 [4,1,7,3,0,0,0,2,6,0] [] [] t31236 = true := by
  decide +kernel
def t31235 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t31235_ok : checkTreeNode 11 72 8 [4,1,0,3,0,0,0,2,6,0] [7] [] t31235 = true := by
  decide +kernel
def t13092 : CertTree := (.dual 10 [(1,p 0x2641cc3462904883109),(1,p 0x2641cc3462904883105),(2,p 0xa5285)] [])
theorem t13092_ok : checkTreeNode 11 72 7 [0,1,0,3,0,5,0,2,6,4] [] [] t13092 = true := by
  decide +kernel
def t13091 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t13091_ok : checkTreeNode 11 72 7 [0,1,0,3,0,5,6,2,0,4] [] [] t13091 = true := by
  decide +kernel
def t13090 : CertTree := (.dual 9997 [(583,p 0xa94941528e614728939068c310d),(250,p 0x54a4a0890730739468c310d),(646,p 0xa949405)] [])
theorem t13090_ok : checkTreeNode 11 72 7 [0,1,0,3,6,5,0,2,0,4] [] [] t13090 = true := by
  decide +kernel
def t13089 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13089_ok : checkTreeNode 11 72 7 [0,1,6,3,0,5,0,2,0,4] [] [] t13089 = true := by
  decide +kernel
def t13088 : CertTree := (.advance 0 2 t31254)
theorem t13088_ok : checkTreeNode 11 72 7 [6,1,0,3,0,5,0,2,0,4] [] [] t13088 = true := by
  dsimp only [t13088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31254_ok]
  decide +kernel
def t13087 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t13087_ok : checkTreeNode 11 72 7 [0,1,0,3,0,5,0,2,0,4] [6] [] t13087 = true := by
  decide +kernel
def t13086 : CertTree := (.conflictDup 3 5 7 9)
theorem t13086_ok : checkTreeNode 11 72 7 [0,1,0,3,5,0,0,2,6,4] [] [] t13086 = true := by
  decide +kernel
def t13085 : CertTree := (.conflictDup 3 5 6 8)
theorem t13085_ok : checkTreeNode 11 72 7 [0,1,0,3,5,0,6,2,0,4] [] [] t13085 = true := by
  decide +kernel
def t13084 : CertTree := (.dual 9997 [(583,p 0xa94941528e614728939068c310d),(250,p 0x54a4a0890730739468c310d),(646,p 0xa949405)] [])
theorem t13084_ok : checkTreeNode 11 72 7 [0,1,0,3,5,6,0,2,0,4] [] [] t13084 = true := by
  decide +kernel
def t13083 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa418a1cc40c618b),(2,p 0x2a52505511cc50c6209),(2,p 0x1529281e78c6287),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13083_ok : checkTreeNode 11 72 7 [0,1,6,3,5,0,0,2,0,4] [] [] t13083 = true := by
  decide +kernel
def t13082 : CertTree := (.advance 0 2 t31253)
theorem t13082_ok : checkTreeNode 11 72 7 [6,1,0,3,5,0,0,2,0,4] [] [] t13082 = true := by
  dsimp only [t13082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31253_ok]
  decide +kernel
def t13081 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731068a310b),(2,p 0x1529282a88e62863105883109),(2,p 0xa94940f3c63143863107),(1,p 0xa4a478c6305),(9,p 0x3)] [])
theorem t13081_ok : checkTreeNode 11 72 7 [0,1,0,3,5,0,0,2,0,4] [6] [] t13081 = true := by
  decide +kernel
def t13080 : CertTree := (.branch false t31247 [(2,t31248),(4,t31249),(5,t31250),(6,t31251),(8,t31252)])
theorem t13080_ok : checkTreeNode 11 72 7 [5,1,0,3,0,0,0,2,0,4] [] [] t13080 = true := by
  dsimp only [t13080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31247_ok,t31248_ok,t31249_ok,t31250_ok,t31251_ok,t31252_ok]
  decide +kernel
def t13079 : CertTree := (.branch false t31241 [(2,t31242),(4,t31243),(5,t31244),(6,t31245),(8,t31246)])
theorem t13079_ok : checkTreeNode 11 72 7 [4,1,0,3,0,0,0,2,0,6] [] [] t13079 = true := by
  dsimp only [t13079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31241_ok,t31242_ok,t31243_ok,t31244_ok,t31245_ok,t31246_ok]
  decide +kernel
def t13078 : CertTree := (.branch false t31235 [(2,t31236),(4,t31237),(5,t31238),(6,t31239),(9,t31240)])
theorem t13078_ok : checkTreeNode 11 72 7 [4,1,0,3,0,0,0,2,6,0] [] [] t13078 = true := by
  dsimp only [t13078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31235_ok,t31236_ok,t31237_ok,t31238_ok,t31239_ok,t31240_ok]
  decide +kernel
def t13077 : CertTree := (.dual 10001 [(667,p 0x2aa94940a49c9a241482c518828c2),(666,p 0x2aa94940a49c89a314824418820c2),(1334,p 0x2a4a52)] [])
theorem t13077_ok : checkTreeNode 11 72 7 [4,1,0,3,0,0,6,2,0,0] [] [] t13077 = true := by
  decide +kernel
def t13076 : CertTree := (.dual 9997 [(588,p 0x2aa94941528e622414834618828c2),(588,p 0x2aa94941320e61a314824418820c2),(2353,p 0x2a4a52)] [])
theorem t13076_ok : checkTreeNode 11 72 7 [4,1,0,3,0,6,0,2,0,0] [] [] t13076 = true := by
  decide +kernel
def t13075 : CertTree := (.dual 9999 [(370,p 0x2aa9494154c831441882c518828c2),(741,p 0x2aa94941544731439882c518828c2),(1111,p 0x5494a4318c),(1852,p 0x2a4a52)] [])
theorem t13075_ok : checkTreeNode 11 72 7 [4,1,0,3,6,0,0,2,0,0] [] [] t13075 = true := by
  decide +kernel
def t13074 : CertTree := (.dual 30 [(1,p 0x2aa9494155511ca40c51852882942),(2,p 0xaaa52505513c62902946),(2,p 0x55529281e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t13074_ok : checkTreeNode 11 72 7 [4,1,6,3,0,0,0,2,0,0] [] [] t13074 = true := by
  decide +kernel
def t13073 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t13073_ok : checkTreeNode 11 72 7 [4,1,0,3,0,0,0,2,0,0] [6] [] t13073 = true := by
  decide +kernel
def t4205 : CertTree := (.dual 10002 [(1667,p 0x5513462904883109),(1666,p 0x1a58a5205)] [])
theorem t4205_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,0,2,5,4] [] [] t4205 = true := by
  decide +kernel
def t4204 : CertTree := (.dual 9999 [(485,p 0x15292814939544829058a310b),(389,p 0x1529281493913c62905883109),(582,p 0x1529281493913452904883107),(292,p 0x94a458a5205)] [])
theorem t4204_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,5,2,0,4] [] [] t4204 = true := by
  decide +kernel
def t4203 : CertTree := (.branch false t13087 [(0,t13088),(2,t13089),(4,t13090),(6,t13091),(8,t13092)])
theorem t4203_ok : checkTreeNode 11 72 6 [0,1,0,3,0,5,0,2,0,4] [] [] t4203 = true := by
  dsimp only [t4203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13087_ok,t13088_ok,t13089_ok,t13090_ok,t13091_ok,t13092_ok]
  decide +kernel
def t4202 : CertTree := (.branch false t13081 [(0,t13082),(2,t13083),(5,t13084),(6,t13085),(8,t13086)])
theorem t4202_ok : checkTreeNode 11 72 6 [0,1,0,3,5,0,0,2,0,4] [] [] t4202 = true := by
  dsimp only [t4202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13081_ok,t13082_ok,t13083_ok,t13084_ok,t13085_ok,t13086_ok]
  decide +kernel
def t4201 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a30a510b),(2,p 0xa94941544f18a40a5189),(2,p 0x54a4a079e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t4201_ok : checkTreeNode 11 72 6 [0,1,5,3,0,0,0,2,0,4] [] [] t4201 = true := by
  decide +kernel
def t4200 : CertTree := (.advance 0 2 t13080)
theorem t4200_ok : checkTreeNode 11 72 6 [5,1,0,3,0,0,0,2,0,4] [] [] t4200 = true := by
  dsimp only [t4200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13080_ok]
  decide +kernel
def t4199 : CertTree := (.dual 30 [(1,p 0x2a525055544729068a310b),(2,p 0x2a52505513c62905883109),(2,p 0x2a52503cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t4199_ok : checkTreeNode 11 72 6 [0,1,0,3,0,0,0,2,0,4] [5] [] t4199 = true := by
  decide +kernel
def t4198 : CertTree := (.branch false t13073 [(2,t13074),(4,t13075),(5,t13076),(6,t13077),(8,t13078),(9,t13079)])
theorem t4198_ok : checkTreeNode 11 72 6 [4,1,0,3,0,0,0,2,0,0] [] [] t4198 = true := by
  dsimp only [t4198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13073_ok,t13074_ok,t13075_ok,t13076_ok,t13077_ok,t13078_ok,t13079_ok]
  decide +kernel
def t1020 : CertTree := (.branch false t4199 [(0,t4200),(2,t4201),(4,t4202),(5,t4203),(6,t4204),(8,t4205)])
theorem t1020_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,0,2,0,4] [] [] t1020 = true := by
  dsimp only [t1020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4199_ok,t4200_ok,t4201_ok,t4202_ok,t4203_ok,t4204_ok,t4205_ok]
  decide +kernel
def t1019 : CertTree := (.dual 10002 [(1667,p 0x54a52452904d13462904883109),(833,p 0xa94a48a52089a58a5205),(833,p 0x1529491a58a5205)] [])
theorem t1019_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,0,2,4,0] [] [] t1019 = true := by
  decide +kernel
def t1018 : CertTree := (.dual 10001 [(263,p 0x555292814939544729068a310b),(1053,p 0x55529281493913c62905883109),(789,p 0x54a4a468a5285),(2895,p 0x14a503)] [])
theorem t1018_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,4,2,0,0] [] [] t1018 = true := by
  decide +kernel
def t1017 : CertTree := (.dual 10006 [(455,p 0x55529282a51cc44829068c310d),(909,p 0x55529282641cc3462904883107),(1818,p 0xa929485),(909,p 0x14a503)] [])
theorem t1017_ok : checkTreeNode 11 72 5 [0,1,0,3,0,4,0,2,0,0] [] [] t1017 = true := by
  decide +kernel
def t1016 : CertTree := (.dual 10003 [(667,p 0x55529282a990628831068c310b),(666,p 0x55529282268c62863104883105),(1334,p 0x55325280e7385),(2666,p 0x14a503)] [])
theorem t1016_ok : checkTreeNode 11 72 5 [0,1,0,3,4,0,0,2,0,0] [] [] t1016 = true := by
  decide +kernel
def t1015 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394818a30a510b),(2,p 0x2aa94941544f18a40a5189),(2,p 0x1554a4a079e68a5207),(1,p 0x1529291e68a5285),(9,p 0x14a503)] [])
theorem t1015_ok : checkTreeNode 11 72 5 [0,1,4,3,0,0,0,2,0,0] [] [] t1015 = true := by
  decide +kernel
def t1014 : CertTree := (.advance 0 2 t4198)
theorem t1014_ok : checkTreeNode 11 72 5 [4,1,0,3,0,0,0,2,0,0] [] [] t1014 = true := by
  dsimp only [t1014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4198_ok]
  decide +kernel
def t1013 : CertTree := (.dual 30 [(1,p 0xaaa525055544729068a310b),(2,p 0xaaa52505513c62905883109),(2,p 0xaaa52503cf3452903863107),(1,p 0x1529291e68a5285),(9,p 0x14a503)] [])
theorem t1013_ok : checkTreeNode 11 72 5 [0,1,0,3,0,0,0,2,0,0] [4] [] t1013 = true := by
  decide +kernel
def t170 : CertTree := (.branch false t1013 [(0,t1014),(2,t1015),(4,t1016),(5,t1017),(6,t1018),(8,t1019),(9,t1020)])
theorem t170_ok : checkTreeNode 11 72 4 [0,1,0,3,0,0,0,2,0,0] [] [] t170 = true := by
  dsimp only [t170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1013_ok,t1014_ok,t1015_ok,t1016_ok,t1017_ok,t1018_ok,t1019_ok,t1020_ok]
  decide +kernel
end Pure11L72
