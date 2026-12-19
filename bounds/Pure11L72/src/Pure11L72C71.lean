import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225989 : CertTree := (.conflictDup 1 5 5 10)
theorem t225989_ok : checkTreeNode 11 72 16 [1,4,15,2,12,9,8,3,7,6] [] [] t225989 = true := by
  decide +kernel
def t225988 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225988_ok : checkTreeNode 11 72 16 [1,4,0,2,12,9,8,3,7,6] [15] [] t225988 = true := by
  decide +kernel
def t220622 : CertTree := (.branch false t225988 [(2,t225989)])
theorem t220622_ok : checkTreeNode 11 72 15 [1,4,0,2,12,9,8,3,7,6] [] [] t220622 = true := by
  dsimp only [t220622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225988_ok,t225989_ok]
  decide +kernel
def t220621 : CertTree := (.conflictDup 2 4 7 10)
theorem t220621_ok : checkTreeNode 11 72 15 [1,4,14,2,9,8,12,3,7,6] [] [] t220621 = true := by
  decide +kernel
def t220620 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220620_ok : checkTreeNode 11 72 15 [1,4,0,2,9,8,12,3,7,6] [14] [] t220620 = true := by
  decide +kernel
def t220619 : CertTree := (.conflictDup 4 6 6 10)
theorem t220619_ok : checkTreeNode 11 72 15 [1,4,0,2,10,14,8,3,6,7] [] [] t220619 = true := by
  decide +kernel
def t220618 : CertTree := (.conflictDup 2 4 7 10)
theorem t220618_ok : checkTreeNode 11 72 15 [1,4,14,2,10,0,8,3,6,7] [] [] t220618 = true := by
  decide +kernel
def t220617 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t220617_ok : checkTreeNode 11 72 15 [1,4,0,2,10,0,8,3,6,7] [14] [] t220617 = true := by
  decide +kernel
def t220616 : CertTree := (.conflictDup 1 3 7 10)
theorem t220616_ok : checkTreeNode 11 72 15 [1,4,14,2,10,13,6,3,8,7] [] [] t220616 = true := by
  decide +kernel
def t220615 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220615_ok : checkTreeNode 11 72 15 [1,4,0,2,10,13,6,3,8,7] [14] [] t220615 = true := by
  decide +kernel
def t208414 : CertTree := (.advance 3 5 t220622)
theorem t208414_ok : checkTreeNode 11 72 14 [1,4,0,2,12,9,8,3,7,6] [] [] t208414 = true := by
  dsimp only [t208414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220622_ok]
  decide +kernel
def t208413 : CertTree := (.branch false t220620 [(2,t220621)])
theorem t208413_ok : checkTreeNode 11 72 14 [1,4,0,2,9,8,12,3,7,6] [] [] t208413 = true := by
  dsimp only [t208413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220620_ok,t220621_ok]
  decide +kernel
def t208412 : CertTree := (.branch false t220617 [(2,t220618),(5,t220619)])
theorem t208412_ok : checkTreeNode 11 72 14 [1,4,0,2,10,0,8,3,6,7] [] [] t208412 = true := by
  dsimp only [t208412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220617_ok,t220618_ok,t220619_ok]
  decide +kernel
def t208411 : CertTree := (.branch false t220615 [(2,t220616)])
theorem t208411_ok : checkTreeNode 11 72 14 [1,4,0,2,10,13,6,3,8,7] [] [] t208411 = true := by
  dsimp only [t208411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220615_ok,t220616_ok]
  decide +kernel
def t208410 : CertTree := (.conflictDup 2 4 8 10)
theorem t208410_ok : checkTreeNode 11 72 14 [1,4,13,2,10,0,6,3,8,7] [] [] t208410 = true := by
  decide +kernel
def t208409 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t208409_ok : checkTreeNode 11 72 14 [1,4,0,2,10,0,6,3,8,7] [13] [] t208409 = true := by
  decide +kernel
def t185322 : CertTree := (.advance 8 10 t208414)
theorem t185322_ok : checkTreeNode 11 72 13 [1,4,0,2,12,9,8,3,7,6] [] [] t185322 = true := by
  dsimp only [t185322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208414_ok]
  decide +kernel
def t185321 : CertTree := (.conflictDup 1 3 7 10)
theorem t185321_ok : checkTreeNode 11 72 13 [1,4,12,2,0,9,8,3,7,6] [] [] t185321 = true := by
  decide +kernel
def t185320 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185320_ok : checkTreeNode 11 72 13 [1,4,0,2,0,9,8,3,7,6] [12] [] t185320 = true := by
  decide +kernel
def t185319 : CertTree := (.advance 8 10 t208413)
theorem t185319_ok : checkTreeNode 11 72 13 [1,4,0,2,9,8,12,3,7,6] [] [] t185319 = true := by
  dsimp only [t185319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208413_ok]
  decide +kernel
def t185318 : CertTree := (.conflictDup 1 3 7 10)
theorem t185318_ok : checkTreeNode 11 72 13 [1,4,12,2,9,8,0,3,7,6] [] [] t185318 = true := by
  decide +kernel
def t185317 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t185317_ok : checkTreeNode 11 72 13 [1,4,0,2,9,8,0,3,7,6] [12] [] t185317 = true := by
  decide +kernel
def t185316 : CertTree := (.conflictDup 3 5 8 10)
theorem t185316_ok : checkTreeNode 11 72 13 [1,4,0,2,12,9,7,3,8,6] [] [] t185316 = true := by
  decide +kernel
def t185315 : CertTree := (.conflictDup 2 4 8 10)
theorem t185315_ok : checkTreeNode 11 72 13 [1,4,12,2,0,9,7,3,8,6] [] [] t185315 = true := by
  decide +kernel
def t185314 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185314_ok : checkTreeNode 11 72 13 [1,4,0,2,0,9,7,3,8,6] [12] [] t185314 = true := by
  decide +kernel
def t185313 : CertTree := (.conflictDup 3 6 6 9)
theorem t185313_ok : checkTreeNode 11 72 13 [1,4,0,2,7,12,10,3,8,6] [] [] t185313 = true := by
  decide +kernel
def t185312 : CertTree := (.conflictDup 2 4 8 10)
theorem t185312_ok : checkTreeNode 11 72 13 [1,4,12,2,7,0,10,3,8,6] [] [] t185312 = true := by
  decide +kernel
def t185311 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185311_ok : checkTreeNode 11 72 13 [1,4,0,2,7,0,10,3,8,6] [12] [] t185311 = true := by
  decide +kernel
def t185310 : CertTree := (.conflictDup 4 6 7 10)
theorem t185310_ok : checkTreeNode 11 72 13 [1,4,0,2,7,12,8,3,10,6] [] [] t185310 = true := by
  decide +kernel
def t185309 : CertTree := (.conflictDup 1 3 8 10)
theorem t185309_ok : checkTreeNode 11 72 13 [1,4,12,2,7,0,8,3,10,6] [] [] t185309 = true := by
  decide +kernel
def t185308 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185308_ok : checkTreeNode 11 72 13 [1,4,0,2,7,0,8,3,10,6] [12] [] t185308 = true := by
  decide +kernel
def t185307 : CertTree := (.conflictDup 3 6 6 10)
theorem t185307_ok : checkTreeNode 11 72 13 [1,4,0,2,12,10,8,3,6,7] [] [] t185307 = true := by
  decide +kernel
def t185306 : CertTree := (.conflictDup 1 3 7 10)
theorem t185306_ok : checkTreeNode 11 72 13 [1,4,12,2,0,10,8,3,6,7] [] [] t185306 = true := by
  decide +kernel
def t185305 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185305_ok : checkTreeNode 11 72 13 [1,4,0,2,0,10,8,3,6,7] [12] [] t185305 = true := by
  decide +kernel
def t185304 : CertTree := (.advance 8 10 t208412)
theorem t185304_ok : checkTreeNode 11 72 13 [1,4,0,2,10,0,8,3,6,7] [] [] t185304 = true := by
  dsimp only [t185304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208412_ok]
  decide +kernel
def t185303 : CertTree := (.conflictDup 4 6 6 9)
theorem t185303_ok : checkTreeNode 11 72 13 [1,4,0,2,8,12,11,3,6,7] [] [] t185303 = true := by
  decide +kernel
def t185302 : CertTree := (.conflictDup 1 3 7 10)
theorem t185302_ok : checkTreeNode 11 72 13 [1,4,12,2,8,0,11,3,6,7] [] [] t185302 = true := by
  decide +kernel
def t185301 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t185301_ok : checkTreeNode 11 72 13 [1,4,0,2,8,0,11,3,6,7] [12] [] t185301 = true := by
  decide +kernel
def t185300 : CertTree := (.conflictDup 3 6 6 9)
theorem t185300_ok : checkTreeNode 11 72 13 [1,4,0,2,8,11,12,3,6,7] [] [] t185300 = true := by
  decide +kernel
def t185299 : CertTree := (.conflictDup 1 3 7 10)
theorem t185299_ok : checkTreeNode 11 72 13 [1,4,12,2,8,11,0,3,6,7] [] [] t185299 = true := by
  decide +kernel
def t185298 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t185298_ok : checkTreeNode 11 72 13 [1,4,0,2,8,11,0,3,6,7] [12] [] t185298 = true := by
  decide +kernel
def t185297 : CertTree := (.branch false t208409 [(2,t208410),(5,t208411)])
theorem t185297_ok : checkTreeNode 11 72 13 [1,4,0,2,10,0,6,3,8,7] [] [] t185297 = true := by
  dsimp only [t185297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208409_ok,t208410_ok,t208411_ok]
  decide +kernel
def t153524 : CertTree := (.branch false t185320 [(2,t185321),(4,t185322)])
theorem t153524_ok : checkTreeNode 11 72 12 [1,4,0,2,0,9,8,3,7,6] [] [] t153524 = true := by
  dsimp only [t153524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185320_ok,t185321_ok,t185322_ok]
  decide +kernel
def t153523 : CertTree := (.conflictDup 3 5 8 10)
theorem t153523_ok : checkTreeNode 11 72 12 [1,4,0,2,11,8,9,3,7,6] [] [] t153523 = true := by
  decide +kernel
def t153522 : CertTree := (.conflictDup 2 4 8 10)
theorem t153522_ok : checkTreeNode 11 72 12 [1,4,11,2,0,8,9,3,7,6] [] [] t153522 = true := by
  decide +kernel
def t153521 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t153521_ok : checkTreeNode 11 72 12 [1,4,0,2,0,8,9,3,7,6] [11] [] t153521 = true := by
  decide +kernel
def t153520 : CertTree := (.branch false t185317 [(2,t185318),(6,t185319)])
theorem t153520_ok : checkTreeNode 11 72 12 [1,4,0,2,9,8,0,3,7,6] [] [] t153520 = true := by
  dsimp only [t153520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185317_ok,t185318_ok,t185319_ok]
  decide +kernel
def t153519 : CertTree := (.branch false t185314 [(2,t185315),(4,t185316)])
theorem t153519_ok : checkTreeNode 11 72 12 [1,4,0,2,0,9,7,3,8,6] [] [] t153519 = true := by
  dsimp only [t153519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185314_ok,t185315_ok,t185316_ok]
  decide +kernel
def t153518 : CertTree := (.branch false t185311 [(2,t185312),(5,t185313)])
theorem t153518_ok : checkTreeNode 11 72 12 [1,4,0,2,7,0,10,3,8,6] [] [] t153518 = true := by
  dsimp only [t153518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185311_ok,t185312_ok,t185313_ok]
  decide +kernel
def t153517 : CertTree := (.branch false t185308 [(2,t185309),(5,t185310)])
theorem t153517_ok : checkTreeNode 11 72 12 [1,4,0,2,7,0,8,3,10,6] [] [] t153517 = true := by
  dsimp only [t153517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185308_ok,t185309_ok,t185310_ok]
  decide +kernel
def t153516 : CertTree := (.conflictDup 5 7 7 10)
theorem t153516_ok : checkTreeNode 11 72 12 [1,4,0,2,7,8,11,3,10,6] [] [] t153516 = true := by
  decide +kernel
def t153515 : CertTree := (.conflictDup 0 3 8 10)
theorem t153515_ok : checkTreeNode 11 72 12 [1,4,11,2,7,8,0,3,10,6] [] [] t153515 = true := by
  decide +kernel
def t153514 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t153514_ok : checkTreeNode 11 72 12 [1,4,0,2,7,8,0,3,10,6] [11] [] t153514 = true := by
  decide +kernel
def t153513 : CertTree := (.branch false t185305 [(2,t185306),(4,t185307)])
theorem t153513_ok : checkTreeNode 11 72 12 [1,4,0,2,0,10,8,3,6,7] [] [] t153513 = true := by
  dsimp only [t153513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185305_ok,t185306_ok,t185307_ok]
  decide +kernel
def t153512 : CertTree := (.advance 3 5 t185304)
theorem t153512_ok : checkTreeNode 11 72 12 [1,4,0,2,10,0,8,3,6,7] [] [] t153512 = true := by
  dsimp only [t153512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185304_ok]
  decide +kernel
def t153511 : CertTree := (.conflictDup 3 6 6 9)
theorem t153511_ok : checkTreeNode 11 72 12 [1,4,0,2,10,8,11,3,6,7] [] [] t153511 = true := by
  decide +kernel
def t153510 : CertTree := (.conflictDup 2 4 8 10)
theorem t153510_ok : checkTreeNode 11 72 12 [1,4,11,2,10,8,0,3,6,7] [] [] t153510 = true := by
  decide +kernel
def t153509 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t153509_ok : checkTreeNode 11 72 12 [1,4,0,2,10,8,0,3,6,7] [11] [] t153509 = true := by
  decide +kernel
def t153508 : CertTree := (.branch false t185301 [(2,t185302),(5,t185303)])
theorem t153508_ok : checkTreeNode 11 72 12 [1,4,0,2,8,0,11,3,6,7] [] [] t153508 = true := by
  dsimp only [t153508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185301_ok,t185302_ok,t185303_ok]
  decide +kernel
def t153507 : CertTree := (.branch false t185298 [(2,t185299),(6,t185300)])
theorem t153507_ok : checkTreeNode 11 72 12 [1,4,0,2,8,11,0,3,6,7] [] [] t153507 = true := by
  dsimp only [t153507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185298_ok,t185299_ok,t185300_ok]
  decide +kernel
def t153506 : CertTree := (.conflictDup 2 4 8 10)
theorem t153506_ok : checkTreeNode 11 72 12 [1,4,11,2,8,0,0,3,6,7] [] [] t153506 = true := by
  decide +kernel
def t153505 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t153505_ok : checkTreeNode 11 72 12 [1,4,0,2,8,0,0,3,6,7] [11] [] t153505 = true := by
  decide +kernel
def t153504 : CertTree := (.advance 3 5 t185297)
theorem t153504_ok : checkTreeNode 11 72 12 [1,4,0,2,10,0,6,3,8,7] [] [] t153504 = true := by
  dsimp only [t153504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185297_ok]
  decide +kernel
def t153503 : CertTree := (.conflictDup 3 6 7 10)
theorem t153503_ok : checkTreeNode 11 72 12 [1,4,0,2,6,11,10,3,9,7] [] [] t153503 = true := by
  decide +kernel
def t153502 : CertTree := (.conflictDup 0 3 8 10)
theorem t153502_ok : checkTreeNode 11 72 12 [1,4,11,2,6,0,10,3,9,7] [] [] t153502 = true := by
  decide +kernel
def t153501 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153501_ok : checkTreeNode 11 72 12 [1,4,0,2,6,0,10,3,9,7] [11] [] t153501 = true := by
  decide +kernel
def t115724 : CertTree := (.advance 6 8 t153524)
theorem t115724_ok : checkTreeNode 11 72 11 [1,4,0,2,0,9,8,3,7,6] [] [] t115724 = true := by
  dsimp only [t115724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153524_ok]
  decide +kernel
def t115723 : CertTree := (.branch false t153521 [(2,t153522),(4,t153523)])
theorem t115723_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,9,3,7,6] [] [] t115723 = true := by
  dsimp only [t115723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153521_ok,t153522_ok,t153523_ok]
  decide +kernel
def t115722 : CertTree := (.advance 3 5 t153520)
theorem t115722_ok : checkTreeNode 11 72 11 [1,4,0,2,9,8,0,3,7,6] [] [] t115722 = true := by
  dsimp only [t115722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153520_ok]
  decide +kernel
def t115721 : CertTree := (.advance 7 9 t153519)
theorem t115721_ok : checkTreeNode 11 72 11 [1,4,0,2,0,9,7,3,8,6] [] [] t115721 = true := by
  dsimp only [t115721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153519_ok]
  decide +kernel
def t115720 : CertTree := (.conflictDup 4 6 7 10)
theorem t115720_ok : checkTreeNode 11 72 11 [1,4,0,2,10,7,9,3,8,6] [] [] t115720 = true := by
  decide +kernel
def t115719 : CertTree := (.conflictDup 1 3 8 10)
theorem t115719_ok : checkTreeNode 11 72 11 [1,4,10,2,0,7,9,3,8,6] [] [] t115719 = true := by
  decide +kernel
def t115718 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115718_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,9,3,8,6] [10] [] t115718 = true := by
  decide +kernel
def t115717 : CertTree := (.advance 7 9 t153518)
theorem t115717_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,10,3,8,6] [] [] t115717 = true := by
  dsimp only [t115717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153518_ok]
  decide +kernel
def t115716 : CertTree := (.conflictDup 4 6 7 10)
theorem t115716_ok : checkTreeNode 11 72 11 [1,4,0,2,7,10,0,3,8,6] [] [] t115716 = true := by
  decide +kernel
def t115715 : CertTree := (.conflictDup 1 3 8 10)
theorem t115715_ok : checkTreeNode 11 72 11 [1,4,10,2,7,0,0,3,8,6] [] [] t115715 = true := by
  decide +kernel
def t115714 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115714_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,0,3,8,6] [10] [] t115714 = true := by
  decide +kernel
def t115713 : CertTree := (.advance 6 8 t153517)
theorem t115713_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,8,3,10,6] [] [] t115713 = true := by
  dsimp only [t115713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153517_ok]
  decide +kernel
def t115712 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2),(4,p 0x4a52)] [])
theorem t115712_ok : checkTreeNode 11 72 11 [1,4,0,2,7,10,8,3,0,6] [] [] t115712 = true := by
  decide +kernel
def t115711 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t115711_ok : checkTreeNode 11 72 11 [1,4,10,2,7,0,8,3,0,6] [] [] t115711 = true := by
  decide +kernel
def t115710 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t115710_ok : checkTreeNode 11 72 11 [1,4,0,2,7,0,8,3,0,6] [10] [] t115710 = true := by
  decide +kernel
def t115709 : CertTree := (.branch false t153514 [(2,t153515),(6,t153516)])
theorem t115709_ok : checkTreeNode 11 72 11 [1,4,0,2,7,8,0,3,10,6] [] [] t115709 = true := by
  dsimp only [t115709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153514_ok,t153515_ok,t153516_ok]
  decide +kernel
def t115708 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t115708_ok : checkTreeNode 11 72 11 [1,4,0,2,7,8,10,3,0,6] [] [] t115708 = true := by
  decide +kernel
def t115707 : CertTree := (.conflictDup 0 3 4 6)
theorem t115707_ok : checkTreeNode 11 72 11 [1,4,10,2,7,8,0,3,0,6] [] [] t115707 = true := by
  decide +kernel
def t115706 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t115706_ok : checkTreeNode 11 72 11 [1,4,0,2,7,8,0,3,0,6] [10] [] t115706 = true := by
  decide +kernel
def t115705 : CertTree := (.advance 6 8 t153513)
theorem t115705_ok : checkTreeNode 11 72 11 [1,4,0,2,0,10,8,3,6,7] [] [] t115705 = true := by
  dsimp only [t115705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153513_ok]
  decide +kernel
def t115704 : CertTree := (.advance 6 8 t153512)
theorem t115704_ok : checkTreeNode 11 72 11 [1,4,0,2,10,0,8,3,6,7] [] [] t115704 = true := by
  dsimp only [t115704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153512_ok]
  decide +kernel
def t115703 : CertTree := (.conflictDup 1 4 7 10)
theorem t115703_ok : checkTreeNode 11 72 11 [1,4,10,2,0,0,8,3,6,7] [] [] t115703 = true := by
  decide +kernel
def t115702 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115702_ok : checkTreeNode 11 72 11 [1,4,0,2,0,0,8,3,6,7] [10] [] t115702 = true := by
  decide +kernel
def t115701 : CertTree := (.conflictDup 6 8 8 10)
theorem t115701_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,10,3,6,7] [] [] t115701 = true := by
  decide +kernel
def t115700 : CertTree := (.branch false t153509 [(2,t153510),(6,t153511)])
theorem t115700_ok : checkTreeNode 11 72 11 [1,4,0,2,10,8,0,3,6,7] [] [] t115700 = true := by
  dsimp only [t115700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153509_ok,t153510_ok,t153511_ok]
  decide +kernel
def t115699 : CertTree := (.conflictDup 1 4 7 10)
theorem t115699_ok : checkTreeNode 11 72 11 [1,4,10,2,0,8,0,3,6,7] [] [] t115699 = true := by
  decide +kernel
def t115698 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115698_ok : checkTreeNode 11 72 11 [1,4,0,2,0,8,0,3,6,7] [10] [] t115698 = true := by
  decide +kernel
def t115697 : CertTree := (.branch false t153505 [(2,t153506),(5,t153507),(6,t153508)])
theorem t115697_ok : checkTreeNode 11 72 11 [1,4,0,2,8,0,0,3,6,7] [] [] t115697 = true := by
  dsimp only [t115697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153505_ok,t153506_ok,t153507_ok,t153508_ok]
  decide +kernel
def t115696 : CertTree := (.conflictDup 5 7 7 10)
theorem t115696_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,10,3,6,8] [] [] t115696 = true := by
  decide +kernel
def t115695 : CertTree := (.conflictDup 4 6 7 10)
theorem t115695_ok : checkTreeNode 11 72 11 [1,4,0,2,10,7,0,3,6,8] [] [] t115695 = true := by
  decide +kernel
def t115694 : CertTree := (.conflictDup 1 3 8 10)
theorem t115694_ok : checkTreeNode 11 72 11 [1,4,10,2,0,7,0,3,6,8] [] [] t115694 = true := by
  decide +kernel
def t115693 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115693_ok : checkTreeNode 11 72 11 [1,4,0,2,0,7,0,3,6,8] [10] [] t115693 = true := by
  decide +kernel
def t115692 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t115692_ok : checkTreeNode 11 72 11 [1,4,0,2,0,10,6,3,8,7] [] [] t115692 = true := by
  decide +kernel
def t115691 : CertTree := (.advance 7 9 t153504)
theorem t115691_ok : checkTreeNode 11 72 11 [1,4,0,2,10,0,6,3,8,7] [] [] t115691 = true := by
  dsimp only [t115691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153504_ok]
  decide +kernel
def t115690 : CertTree := (.conflictDup 0 3 8 10)
theorem t115690_ok : checkTreeNode 11 72 11 [1,4,10,2,0,0,6,3,8,7] [] [] t115690 = true := by
  decide +kernel
def t115689 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115689_ok : checkTreeNode 11 72 11 [1,4,0,2,0,0,6,3,8,7] [10] [] t115689 = true := by
  decide +kernel
def t115688 : CertTree := (.branch false t153501 [(2,t153502),(5,t153503)])
theorem t115688_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,10,3,9,7] [] [] t115688 = true := by
  dsimp only [t115688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153501_ok,t153502_ok,t153503_ok]
  decide +kernel
def t115687 : CertTree := (.conflictDup 4 6 8 10)
theorem t115687_ok : checkTreeNode 11 72 11 [1,4,0,2,6,10,0,3,9,7] [] [] t115687 = true := by
  decide +kernel
def t115686 : CertTree := (.conflictDup 1 4 8 10)
theorem t115686_ok : checkTreeNode 11 72 11 [1,4,10,2,6,0,0,3,9,7] [] [] t115686 = true := by
  decide +kernel
def t115685 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115685_ok : checkTreeNode 11 72 11 [1,4,0,2,6,0,0,3,9,7] [10] [] t115685 = true := by
  decide +kernel
def t77246 : CertTree := (.advance 7 9 t115724)
theorem t77246_ok : checkTreeNode 11 72 10 [1,4,0,2,0,9,8,3,7,6] [] [] t77246 = true := by
  dsimp only [t77246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115724_ok]
  decide +kernel
def t77245 : CertTree := (.conflictDup 3 5 6 8)
theorem t77245_ok : checkTreeNode 11 72 10 [1,4,0,2,9,0,8,3,7,6] [] [] t77245 = true := by
  decide +kernel
def t77244 : CertTree := (.conflictDup 1 3 8 10)
theorem t77244_ok : checkTreeNode 11 72 10 [1,4,9,2,0,0,8,3,7,6] [] [] t77244 = true := by
  decide +kernel
def t77243 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77243_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,8,3,7,6] [9] [] t77243 = true := by
  decide +kernel
def t77242 : CertTree := (.advance 7 9 t115723)
theorem t77242_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,9,3,7,6] [] [] t77242 = true := by
  dsimp only [t77242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115723_ok]
  decide +kernel
def t77241 : CertTree := (.advance 7 9 t115722)
theorem t77241_ok : checkTreeNode 11 72 10 [1,4,0,2,9,8,0,3,7,6] [] [] t77241 = true := by
  dsimp only [t77241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115722_ok]
  decide +kernel
def t77240 : CertTree := (.conflictDup 1 3 8 10)
theorem t77240_ok : checkTreeNode 11 72 10 [1,4,9,2,0,8,0,3,7,6] [] [] t77240 = true := by
  decide +kernel
def t77239 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77239_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,0,3,7,6] [9] [] t77239 = true := by
  decide +kernel
def t77238 : CertTree := (.advance 6 8 t115721)
theorem t77238_ok : checkTreeNode 11 72 10 [1,4,0,2,0,9,7,3,8,6] [] [] t77238 = true := by
  dsimp only [t77238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115721_ok]
  decide +kernel
def t77237 : CertTree := (.conflictDup 3 5 7 9)
theorem t77237_ok : checkTreeNode 11 72 10 [1,4,0,2,9,0,7,3,8,6] [] [] t77237 = true := by
  decide +kernel
def t77236 : CertTree := (.conflictDup 0 3 8 10)
theorem t77236_ok : checkTreeNode 11 72 10 [1,4,9,2,0,0,7,3,8,6] [] [] t77236 = true := by
  decide +kernel
def t77235 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t77235_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,7,3,8,6] [9] [] t77235 = true := by
  decide +kernel
def t77234 : CertTree := (.conflictDup 5 7 8 10)
theorem t77234_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,7,3,9,6] [] [] t77234 = true := by
  decide +kernel
def t77233 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2),(2,p 0x4a52)] [])
theorem t77233_ok : checkTreeNode 11 72 10 [1,4,0,2,9,8,7,3,0,6] [] [] t77233 = true := by
  decide +kernel
def t77232 : CertTree := (.conflictDup 1 4 5 7)
theorem t77232_ok : checkTreeNode 11 72 10 [1,4,9,2,0,8,7,3,0,6] [] [] t77232 = true := by
  decide +kernel
def t77231 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77231_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,7,3,0,6] [9] [] t77231 = true := by
  decide +kernel
def t77230 : CertTree := (.branch false t115718 [(2,t115719),(4,t115720)])
theorem t77230_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,9,3,8,6] [] [] t77230 = true := by
  dsimp only [t77230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115718_ok,t115719_ok,t115720_ok]
  decide +kernel
def t77229 : CertTree := (.conflictDup 3 5 7 9)
theorem t77229_ok : checkTreeNode 11 72 10 [1,4,0,2,9,7,0,3,8,6] [] [] t77229 = true := by
  decide +kernel
def t77228 : CertTree := (.conflictDup 0 3 8 10)
theorem t77228_ok : checkTreeNode 11 72 10 [1,4,9,2,0,7,0,3,8,6] [] [] t77228 = true := by
  decide +kernel
def t77227 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77227_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,0,3,8,6] [9] [] t77227 = true := by
  decide +kernel
def t77226 : CertTree := (.conflictDup 5 7 8 10)
theorem t77226_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,8,3,9,6] [] [] t77226 = true := by
  decide +kernel
def t77225 : CertTree := (.conflictDup 3 5 6 8)
theorem t77225_ok : checkTreeNode 11 72 10 [1,4,0,2,9,7,8,3,0,6] [] [] t77225 = true := by
  decide +kernel
def t77224 : CertTree := (.conflictDup 2 4 6 8)
theorem t77224_ok : checkTreeNode 11 72 10 [1,4,9,2,0,7,8,3,0,6] [] [] t77224 = true := by
  decide +kernel
def t77223 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t77223_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,8,3,0,6] [9] [] t77223 = true := by
  decide +kernel
def t77222 : CertTree := (.conflictDup 4 6 8 10)
theorem t77222_ok : checkTreeNode 11 72 10 [1,4,0,2,8,7,0,3,9,6] [] [] t77222 = true := by
  decide +kernel
def t77221 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2),(2,p 0x4a52)] [])
theorem t77221_ok : checkTreeNode 11 72 10 [1,4,0,2,8,7,9,3,0,6] [] [] t77221 = true := by
  decide +kernel
def t77220 : CertTree := (.conflictDup 1 4 4 6)
theorem t77220_ok : checkTreeNode 11 72 10 [1,4,9,2,8,7,0,3,0,6] [] [] t77220 = true := by
  decide +kernel
def t77219 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t77219_ok : checkTreeNode 11 72 10 [1,4,0,2,8,7,0,3,0,6] [9] [] t77219 = true := by
  decide +kernel
def t77218 : CertTree := (.branch false t115714 [(2,t115715),(5,t115716),(6,t115717)])
theorem t77218_ok : checkTreeNode 11 72 10 [1,4,0,2,7,0,0,3,8,6] [] [] t77218 = true := by
  dsimp only [t77218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115714_ok,t115715_ok,t115716_ok,t115717_ok]
  decide +kernel
def t77217 : CertTree := (.branch false t115710 [(2,t115711),(5,t115712),(8,t115713)])
theorem t77217_ok : checkTreeNode 11 72 10 [1,4,0,2,7,0,8,3,0,6] [] [] t77217 = true := by
  dsimp only [t77217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115710_ok,t115711_ok,t115712_ok,t115713_ok]
  decide +kernel
def t77216 : CertTree := (.branch false t115706 [(2,t115707),(6,t115708),(8,t115709)])
theorem t77216_ok : checkTreeNode 11 72 10 [1,4,0,2,7,8,0,3,0,6] [] [] t77216 = true := by
  dsimp only [t77216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115706_ok,t115707_ok,t115708_ok,t115709_ok]
  decide +kernel
def t77215 : CertTree := (.branch false t115702 [(2,t115703),(4,t115704),(5,t115705)])
theorem t77215_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,8,3,6,7] [] [] t77215 = true := by
  dsimp only [t77215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115702_ok,t115703_ok,t115704_ok,t115705_ok]
  decide +kernel
def t77214 : CertTree := (.branch false t115698 [(2,t115699),(4,t115700),(6,t115701)])
theorem t77214_ok : checkTreeNode 11 72 10 [1,4,0,2,0,8,0,3,6,7] [] [] t77214 = true := by
  dsimp only [t77214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115698_ok,t115699_ok,t115700_ok,t115701_ok]
  decide +kernel
def t77213 : CertTree := (.advance 3 5 t115697)
theorem t77213_ok : checkTreeNode 11 72 10 [1,4,0,2,8,0,0,3,6,7] [] [] t77213 = true := by
  dsimp only [t77213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115697_ok]
  decide +kernel
def t77212 : CertTree := (.branch false t115693 [(2,t115694),(4,t115695),(6,t115696)])
theorem t77212_ok : checkTreeNode 11 72 10 [1,4,0,2,0,7,0,3,6,8] [] [] t77212 = true := by
  dsimp only [t77212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115693_ok,t115694_ok,t115695_ok,t115696_ok]
  decide +kernel
def t77211 : CertTree := (.branch false t115689 [(2,t115690),(4,t115691),(5,t115692)])
theorem t77211_ok : checkTreeNode 11 72 10 [1,4,0,2,0,0,6,3,8,7] [] [] t77211 = true := by
  dsimp only [t77211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115689_ok,t115690_ok,t115691_ok,t115692_ok]
  decide +kernel
def t77210 : CertTree := (.conflictDup 5 7 8 10)
theorem t77210_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,9,3,8,7] [] [] t77210 = true := by
  decide +kernel
def t77209 : CertTree := (.conflictDup 4 6 8 10)
theorem t77209_ok : checkTreeNode 11 72 10 [1,4,0,2,9,6,0,3,8,7] [] [] t77209 = true := by
  decide +kernel
def t77208 : CertTree := (.conflictDup 1 4 8 10)
theorem t77208_ok : checkTreeNode 11 72 10 [1,4,9,2,0,6,0,3,8,7] [] [] t77208 = true := by
  decide +kernel
def t77207 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77207_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,0,3,8,7] [9] [] t77207 = true := by
  decide +kernel
def t77206 : CertTree := (.conflictDup 3 6 8 10)
theorem t77206_ok : checkTreeNode 11 72 10 [1,4,0,2,8,6,0,3,9,7] [] [] t77206 = true := by
  decide +kernel
def t77205 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2),(2,p 0x4a52)] [])
theorem t77205_ok : checkTreeNode 11 72 10 [1,4,0,2,8,6,9,3,0,7] [] [] t77205 = true := by
  decide +kernel
def t77204 : CertTree := (.conflictDup 0 3 4 6)
theorem t77204_ok : checkTreeNode 11 72 10 [1,4,9,2,8,6,0,3,0,7] [] [] t77204 = true := by
  decide +kernel
def t77203 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t77203_ok : checkTreeNode 11 72 10 [1,4,0,2,8,6,0,3,0,7] [9] [] t77203 = true := by
  decide +kernel
def t77202 : CertTree := (.conflictDup 5 7 8 10)
theorem t77202_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,9,3,7,8] [] [] t77202 = true := by
  decide +kernel
def t77201 : CertTree := (.conflictDup 4 6 8 10)
theorem t77201_ok : checkTreeNode 11 72 10 [1,4,0,2,9,6,0,3,7,8] [] [] t77201 = true := by
  decide +kernel
def t77200 : CertTree := (.conflictDup 1 4 8 10)
theorem t77200_ok : checkTreeNode 11 72 10 [1,4,9,2,0,6,0,3,7,8] [] [] t77200 = true := by
  decide +kernel
def t77199 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t77199_ok : checkTreeNode 11 72 10 [1,4,0,2,0,6,0,3,7,8] [9] [] t77199 = true := by
  decide +kernel
def t77198 : CertTree := (.branch false t115685 [(2,t115686),(5,t115687),(6,t115688)])
theorem t77198_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,0,3,9,7] [] [] t77198 = true := by
  dsimp only [t77198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115685_ok,t115686_ok,t115687_ok,t115688_ok]
  decide +kernel
def t77197 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314418834518828c2)] [])
theorem t77197_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,9,3,0,7] [] [] t77197 = true := by
  decide +kernel
def t77196 : CertTree := (.dual 9997 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce)] [])
theorem t77196_ok : checkTreeNode 11 72 10 [1,4,0,2,6,9,0,3,0,7] [] [] t77196 = true := by
  decide +kernel
def t77195 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t77195_ok : checkTreeNode 11 72 10 [1,4,9,2,6,0,0,3,0,7] [] [] t77195 = true := by
  decide +kernel
def t77194 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t77194_ok : checkTreeNode 11 72 10 [1,4,0,2,6,0,0,3,0,7] [9] [] t77194 = true := by
  decide +kernel
def t44135 : CertTree := (.branch false t77243 [(2,t77244),(4,t77245),(5,t77246)])
theorem t44135_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,8,3,7,6] [] [] t44135 = true := by
  dsimp only [t44135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77243_ok,t77244_ok,t77245_ok,t77246_ok]
  decide +kernel
def t44134 : CertTree := (.branch false t77239 [(2,t77240),(4,t77241),(6,t77242)])
theorem t44134_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,0,3,7,6] [] [] t44134 = true := by
  dsimp only [t44134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77239_ok,t77240_ok,t77241_ok,t77242_ok]
  decide +kernel
def t44133 : CertTree := (.conflictDup 3 5 7 9)
theorem t44133_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,0,3,7,6] [] [] t44133 = true := by
  decide +kernel
def t44132 : CertTree := (.conflictDup 0 3 8 10)
theorem t44132_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,0,3,7,6] [] [] t44132 = true := by
  decide +kernel
def t44131 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t44131_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,0,3,7,6] [8] [] t44131 = true := by
  decide +kernel
def t44130 : CertTree := (.branch false t77235 [(2,t77236),(4,t77237),(5,t77238)])
theorem t44130_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,7,3,8,6] [] [] t44130 = true := by
  dsimp only [t44130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77235_ok,t77236_ok,t77237_ok,t77238_ok]
  decide +kernel
def t44129 : CertTree := (.branch false t77231 [(2,t77232),(4,t77233),(8,t77234)])
theorem t44129_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,7,3,0,6] [] [] t44129 = true := by
  dsimp only [t44129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77231_ok,t77232_ok,t77233_ok,t77234_ok]
  decide +kernel
def t44128 : CertTree := (.conflictDup 3 5 6 8)
theorem t44128_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,7,3,0,6] [] [] t44128 = true := by
  decide +kernel
def t44127 : CertTree := (.conflictDup 2 4 6 8)
theorem t44127_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,7,3,0,6] [] [] t44127 = true := by
  decide +kernel
def t44126 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t44126_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,7,3,0,6] [8] [] t44126 = true := by
  decide +kernel
def t44125 : CertTree := (.branch false t77227 [(2,t77228),(4,t77229),(6,t77230)])
theorem t44125_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,0,3,8,6] [] [] t44125 = true := by
  dsimp only [t44125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77227_ok,t77228_ok,t77229_ok,t77230_ok]
  decide +kernel
def t44124 : CertTree := (.branch false t77223 [(2,t77224),(4,t77225),(8,t77226)])
theorem t44124_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,8,3,0,6] [] [] t44124 = true := by
  dsimp only [t44124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77223_ok,t77224_ok,t77225_ok,t77226_ok]
  decide +kernel
def t44123 : CertTree := (.branch false t77219 [(2,t77220),(6,t77221),(8,t77222)])
theorem t44123_ok : checkTreeNode 11 72 9 [1,4,0,2,8,7,0,3,0,6] [] [] t44123 = true := by
  dsimp only [t44123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77219_ok,t77220_ok,t77221_ok,t77222_ok]
  decide +kernel
def t44122 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44122_ok : checkTreeNode 11 72 9 [1,4,8,2,0,7,0,3,0,6] [] [] t44122 = true := by
  decide +kernel
def t44121 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t44121_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,0,3,0,6] [8] [] t44121 = true := by
  decide +kernel
def t44120 : CertTree := (.advance 3 5 t77218)
theorem t44120_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,0,3,8,6] [] [] t44120 = true := by
  dsimp only [t44120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77218_ok]
  decide +kernel
def t44119 : CertTree := (.advance 3 5 t77217)
theorem t44119_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,8,3,0,6] [] [] t44119 = true := by
  dsimp only [t44119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77217_ok]
  decide +kernel
def t44118 : CertTree := (.advance 3 5 t77216)
theorem t44118_ok : checkTreeNode 11 72 9 [1,4,0,2,7,8,0,3,0,6] [] [] t44118 = true := by
  dsimp only [t44118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77216_ok]
  decide +kernel
def t44117 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t44117_ok : checkTreeNode 11 72 9 [1,4,8,2,7,0,0,3,0,6] [] [] t44117 = true := by
  decide +kernel
def t44116 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t44116_ok : checkTreeNode 11 72 9 [1,4,0,2,7,0,0,3,0,6] [8] [] t44116 = true := by
  decide +kernel
def t44115 : CertTree := (.advance 7 9 t77215)
theorem t44115_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,8,3,6,7] [] [] t44115 = true := by
  dsimp only [t44115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77215_ok]
  decide +kernel
def t44114 : CertTree := (.advance 7 9 t77214)
theorem t44114_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,0,3,6,7] [] [] t44114 = true := by
  dsimp only [t44114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77214_ok]
  decide +kernel
def t44113 : CertTree := (.advance 7 9 t77213)
theorem t44113_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,0,3,6,7] [] [] t44113 = true := by
  dsimp only [t44113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77213_ok]
  decide +kernel
def t44112 : CertTree := (.conflictDup 0 3 8 10)
theorem t44112_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,0,3,6,7] [] [] t44112 = true := by
  decide +kernel
def t44111 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t44111_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,0,3,6,7] [8] [] t44111 = true := by
  decide +kernel
def t44110 : CertTree := (.advance 7 9 t77212)
theorem t44110_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,0,3,6,8] [] [] t44110 = true := by
  dsimp only [t44110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77212_ok]
  decide +kernel
def t44109 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t44109_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,8,3,6,0] [] [] t44109 = true := by
  decide +kernel
def t44108 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730839441c834618830c2),(6667,p 0x5294)] [])
theorem t44108_ok : checkTreeNode 11 72 9 [1,4,0,2,8,7,0,3,6,0] [] [] t44108 = true := by
  decide +kernel
def t44107 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t44107_ok : checkTreeNode 11 72 9 [1,4,8,2,0,7,0,3,6,0] [] [] t44107 = true := by
  decide +kernel
def t44106 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t44106_ok : checkTreeNode 11 72 9 [1,4,0,2,0,7,0,3,6,0] [8] [] t44106 = true := by
  decide +kernel
def t44105 : CertTree := (.advance 6 8 t77211)
theorem t44105_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,6,3,8,7] [] [] t44105 = true := by
  dsimp only [t44105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77211_ok]
  decide +kernel
def t44104 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271a314824418820c2)] [])
theorem t44104_ok : checkTreeNode 11 72 9 [1,4,0,2,0,8,6,3,0,7] [] [] t44104 = true := by
  decide +kernel
def t44103 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314418834518828c2),(4,p 0x4a52)] [])
theorem t44103_ok : checkTreeNode 11 72 9 [1,4,0,2,8,0,6,3,0,7] [] [] t44103 = true := by
  decide +kernel
def t44102 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t44102_ok : checkTreeNode 11 72 9 [1,4,8,2,0,0,6,3,0,7] [] [] t44102 = true := by
  decide +kernel
def t44101 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t44101_ok : checkTreeNode 11 72 9 [1,4,0,2,0,0,6,3,0,7] [8] [] t44101 = true := by
  decide +kernel
def t44100 : CertTree := (.branch false t77207 [(2,t77208),(4,t77209),(6,t77210)])
theorem t44100_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,0,3,8,7] [] [] t44100 = true := by
  dsimp only [t44100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77207_ok,t77208_ok,t77209_ok,t77210_ok]
  decide +kernel
def t44099 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271a314824418820c2)] [])
theorem t44099_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,8,3,0,7] [] [] t44099 = true := by
  decide +kernel
def t44098 : CertTree := (.branch false t77203 [(2,t77204),(6,t77205),(8,t77206)])
theorem t44098_ok : checkTreeNode 11 72 9 [1,4,0,2,8,6,0,3,0,7] [] [] t44098 = true := by
  dsimp only [t44098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77203_ok,t77204_ok,t77205_ok,t77206_ok]
  decide +kernel
def t44097 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t44097_ok : checkTreeNode 11 72 9 [1,4,8,2,0,6,0,3,0,7] [] [] t44097 = true := by
  decide +kernel
def t44096 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t44096_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,0,3,0,7] [8] [] t44096 = true := by
  decide +kernel
def t44095 : CertTree := (.branch false t77199 [(2,t77200),(4,t77201),(6,t77202)])
theorem t44095_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,0,3,7,8] [] [] t44095 = true := by
  dsimp only [t44095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77199_ok,t77200_ok,t77201_ok,t77202_ok]
  decide +kernel
def t44094 : CertTree := (.dual 10002 [(1667,p 0x54a524529029471e314824418820c2),(1666,p 0xa528294a)] [])
theorem t44094_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,8,3,7,0] [] [] t44094 = true := by
  decide +kernel
def t44093 : CertTree := (.conflictDup 3 5 7 9)
theorem t44093_ok : checkTreeNode 11 72 9 [1,4,0,2,8,6,0,3,7,0] [] [] t44093 = true := by
  decide +kernel
def t44092 : CertTree := (.conflictDup 2 4 7 9)
theorem t44092_ok : checkTreeNode 11 72 9 [1,4,8,2,0,6,0,3,7,0] [] [] t44092 = true := by
  decide +kernel
def t44091 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t44091_ok : checkTreeNode 11 72 9 [1,4,0,2,0,6,0,3,7,0] [8] [] t44091 = true := by
  decide +kernel
def t44090 : CertTree := (.branch false t77194 [(2,t77195),(5,t77196),(6,t77197),(8,t77198)])
theorem t44090_ok : checkTreeNode 11 72 9 [1,4,0,2,6,0,0,3,0,7] [] [] t44090 = true := by
  dsimp only [t44090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77194_ok,t77195_ok,t77196_ok,t77197_ok,t77198_ok]
  decide +kernel
def t21587 : CertTree := (.branch false t44131 [(2,t44132),(4,t44133),(5,t44134),(6,t44135)])
theorem t21587_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,0,3,7,6] [] [] t21587 = true := by
  dsimp only [t21587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44131_ok,t44132_ok,t44133_ok,t44134_ok,t44135_ok]
  decide +kernel
def t21586 : CertTree := (.branch false t44126 [(2,t44127),(4,t44128),(5,t44129),(8,t44130)])
theorem t21586_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,7,3,0,6] [] [] t21586 = true := by
  dsimp only [t21586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44126_ok,t44127_ok,t44128_ok,t44129_ok,t44130_ok]
  decide +kernel
def t21585 : CertTree := (.branch false t44121 [(2,t44122),(4,t44123),(6,t44124),(8,t44125)])
theorem t21585_ok : checkTreeNode 11 72 8 [1,4,0,2,0,7,0,3,0,6] [] [] t21585 = true := by
  dsimp only [t21585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44121_ok,t44122_ok,t44123_ok,t44124_ok,t44125_ok]
  decide +kernel
def t21584 : CertTree := (.branch false t44116 [(2,t44117),(5,t44118),(6,t44119),(8,t44120)])
theorem t21584_ok : checkTreeNode 11 72 8 [1,4,0,2,7,0,0,3,0,6] [] [] t21584 = true := by
  dsimp only [t21584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44116_ok,t44117_ok,t44118_ok,t44119_ok,t44120_ok]
  decide +kernel
def t21583 : CertTree := (.dual 10003 [(541,p 0xa94941144f18a40a51852882942),(1081,p 0x1529282289a2948),(270,p 0x1529282279a2948),(540,p 0x152528227962948),(271,p 0x1525281e7962948)] [])
theorem t21583_ok : checkTreeNode 11 72 8 [1,4,7,2,0,0,0,3,0,6] [] [] t21583 = true := by
  decide +kernel
def t21582 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t21582_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,0,3,0,6] [7] [] t21582 = true := by
  decide +kernel
def t21581 : CertTree := (.branch false t44111 [(2,t44112),(4,t44113),(5,t44114),(6,t44115)])
theorem t21581_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,0,3,6,7] [] [] t21581 = true := by
  dsimp only [t21581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44111_ok,t44112_ok,t44113_ok,t44114_ok,t44115_ok]
  decide +kernel
def t21580 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c99a314824418820c2),(3333,p 0xa528294a)] [])
theorem t21580_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,7,3,6,0] [] [] t21580 = true := by
  decide +kernel
def t21579 : CertTree := (.branch false t44106 [(2,t44107),(4,t44108),(6,t44109),(9,t44110)])
theorem t21579_ok : checkTreeNode 11 72 8 [1,4,0,2,0,7,0,3,6,0] [] [] t21579 = true := by
  dsimp only [t21579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44106_ok,t44107_ok,t44108_ok,t44109_ok,t44110_ok]
  decide +kernel
def t21578 : CertTree := (.conflictDup 3 5 7 9)
theorem t21578_ok : checkTreeNode 11 72 8 [1,4,0,2,7,0,0,3,6,0] [] [] t21578 = true := by
  decide +kernel
def t21577 : CertTree := (.conflictDup 2 4 7 9)
theorem t21577_ok : checkTreeNode 11 72 8 [1,4,7,2,0,0,0,3,6,0] [] [] t21577 = true := by
  decide +kernel
def t21576 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t21576_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,0,3,6,0] [7] [] t21576 = true := by
  decide +kernel
def t21575 : CertTree := (.branch false t44101 [(2,t44102),(4,t44103),(5,t44104),(8,t44105)])
theorem t21575_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,6,3,0,7] [] [] t21575 = true := by
  dsimp only [t21575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44101_ok,t44102_ok,t44103_ok,t44104_ok,t44105_ok]
  decide +kernel
def t21574 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c99a314824418820c2),(3333,p 0xa528294a)] [])
theorem t21574_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,6,3,7,0] [] [] t21574 = true := by
  decide +kernel
def t21573 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t21573_ok : checkTreeNode 11 72 8 [1,4,0,2,0,7,6,3,0,0] [] [] t21573 = true := by
  decide +kernel
def t21572 : CertTree := (.conflictDup 3 5 6 8)
theorem t21572_ok : checkTreeNode 11 72 8 [1,4,0,2,7,0,6,3,0,0] [] [] t21572 = true := by
  decide +kernel
def t21571 : CertTree := (.conflictDup 2 4 6 8)
theorem t21571_ok : checkTreeNode 11 72 8 [1,4,7,2,0,0,6,3,0,0] [] [] t21571 = true := by
  decide +kernel
def t21570 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t21570_ok : checkTreeNode 11 72 8 [1,4,0,2,0,0,6,3,0,0] [7] [] t21570 = true := by
  decide +kernel
def t21569 : CertTree := (.branch false t44096 [(2,t44097),(4,t44098),(6,t44099),(8,t44100)])
theorem t21569_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,0,3,0,7] [] [] t21569 = true := by
  dsimp only [t21569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44096_ok,t44097_ok,t44098_ok,t44099_ok,t44100_ok]
  decide +kernel
def t21568 : CertTree := (.branch false t44091 [(2,t44092),(4,t44093),(6,t44094),(9,t44095)])
theorem t21568_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,0,3,7,0] [] [] t21568 = true := by
  dsimp only [t21568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44091_ok,t44092_ok,t44093_ok,t44094_ok,t44095_ok]
  decide +kernel
def t21567 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t21567_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,7,3,0,0] [] [] t21567 = true := by
  decide +kernel
def t21566 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t21566_ok : checkTreeNode 11 72 8 [1,4,0,2,7,6,0,3,0,0] [] [] t21566 = true := by
  decide +kernel
def t21565 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t21565_ok : checkTreeNode 11 72 8 [1,4,7,2,0,6,0,3,0,0] [] [] t21565 = true := by
  decide +kernel
def t21564 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t21564_ok : checkTreeNode 11 72 8 [1,4,0,2,0,6,0,3,0,0] [7] [] t21564 = true := by
  decide +kernel
def t21563 : CertTree := (.advance 3 5 t44090)
theorem t21563_ok : checkTreeNode 11 72 8 [1,4,0,2,6,0,0,3,0,7] [] [] t21563 = true := by
  dsimp only [t21563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44090_ok]
  decide +kernel
def t21562 : CertTree := (.dual 10000 [(282,p 0x15294914a4154c8314418834618830c2),(565,p 0x15294914a4154c831441882c518828c2),(170,p 0x15294914a4133c631431882c518828c2),(6102,p 0x5294)] [])
theorem t21562_ok : checkTreeNode 11 72 8 [1,4,0,2,6,0,0,3,7,0] [] [] t21562 = true := by
  decide +kernel
def t21561 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t21561_ok : checkTreeNode 11 72 8 [1,4,0,2,6,0,7,3,0,0] [] [] t21561 = true := by
  decide +kernel
def t21560 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730939441c834618830c2),(3334,p 0x2a4a52)] [])
theorem t21560_ok : checkTreeNode 11 72 8 [1,4,0,2,6,7,0,3,0,0] [] [] t21560 = true := by
  decide +kernel
def t21559 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t21559_ok : checkTreeNode 11 72 8 [1,4,7,2,6,0,0,3,0,0] [] [] t21559 = true := by
  decide +kernel
def t21558 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t21558_ok : checkTreeNode 11 72 8 [1,4,0,2,6,0,0,3,0,0] [7] [] t21558 = true := by
  decide +kernel
def t8078 : CertTree := (.branch false t21582 [(2,t21583),(4,t21584),(5,t21585),(6,t21586),(8,t21587)])
theorem t8078_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,0,3,0,6] [] [] t8078 = true := by
  dsimp only [t8078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21582_ok,t21583_ok,t21584_ok,t21585_ok,t21586_ok,t21587_ok]
  decide +kernel
def t8077 : CertTree := (.branch false t21576 [(2,t21577),(4,t21578),(5,t21579),(6,t21580),(9,t21581)])
theorem t8077_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,0,3,6,0] [] [] t8077 = true := by
  dsimp only [t8077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21576_ok,t21577_ok,t21578_ok,t21579_ok,t21580_ok,t21581_ok]
  decide +kernel
def t8076 : CertTree := (.branch false t21570 [(2,t21571),(4,t21572),(5,t21573),(8,t21574),(9,t21575)])
theorem t8076_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,6,3,0,0] [] [] t8076 = true := by
  dsimp only [t8076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21570_ok,t21571_ok,t21572_ok,t21573_ok,t21574_ok,t21575_ok]
  decide +kernel
def t8075 : CertTree := (.branch false t21564 [(2,t21565),(4,t21566),(6,t21567),(8,t21568),(9,t21569)])
theorem t8075_ok : checkTreeNode 11 72 7 [1,4,0,2,0,6,0,3,0,0] [] [] t8075 = true := by
  dsimp only [t8075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21564_ok,t21565_ok,t21566_ok,t21567_ok,t21568_ok,t21569_ok]
  decide +kernel
def t8074 : CertTree := (.branch false t21558 [(2,t21559),(5,t21560),(6,t21561),(8,t21562),(9,t21563)])
theorem t8074_ok : checkTreeNode 11 72 7 [1,4,0,2,6,0,0,3,0,0] [] [] t8074 = true := by
  dsimp only [t8074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21558_ok,t21559_ok,t21560_ok,t21561_ok,t21562_ok,t21563_ok]
  decide +kernel
def t8073 : CertTree := (.dual 30 [(1,p 0x2aa9494155511ca40c51852882942),(2,p 0xaaa52505513c62902946),(2,p 0x55529281e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t8073_ok : checkTreeNode 11 72 7 [1,4,6,2,0,0,0,3,0,0] [] [] t8073 = true := by
  decide +kernel
def t8072 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t8072_ok : checkTreeNode 11 72 7 [1,4,0,2,0,0,0,3,0,0] [6] [] t8072 = true := by
  decide +kernel
def t2347 : CertTree := (.branch false t8072 [(2,t8073),(4,t8074),(5,t8075),(6,t8076),(8,t8077),(9,t8078)])
theorem t2347_ok : checkTreeNode 11 72 6 [1,4,0,2,0,0,0,3,0,0] [] [] t2347 = true := by
  dsimp only [t2347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8072_ok,t8073_ok,t8074_ok,t8075_ok,t8076_ok,t8077_ok,t8078_ok]
  decide +kernel
def t483 : CertTree := (.dual 10002 [(833,p 0x55529282a99a314818a3122082),(834,p 0x55529282689a314814a3122082)] [])
theorem t483_ok : checkTreeNode 11 72 5 [1,0,4,2,0,0,0,3,0,0] [] [] t483 = true := by
  decide +kernel
def t482 : CertTree := (.advance 0 2 t2347)
theorem t482_ok : checkTreeNode 11 72 5 [1,4,0,2,0,0,0,3,0,0] [] [] t482 = true := by
  dsimp only [t482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2347_ok]
  decide +kernel
def t481 : CertTree := (.dual 30 [(1,p 0xaaa52505554472906962882),(2,p 0xaaa52505513c62905922082),(2,p 0xaaa52503cf34529038e1882),(1,p 0x2a52523cd14a50a1082),(9,p 0x5294)] [])
theorem t481_ok : checkTreeNode 11 72 5 [1,0,0,2,0,0,0,3,0,0] [4] [] t481 = true := by
  decide +kernel
end Pure11L72
