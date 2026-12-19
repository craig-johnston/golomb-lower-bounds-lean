import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210131 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t210131_ok : checkTreeNode 11 72 14 [1,8,0,3,4,13,2,10,6,5] [] [] t210131 = true := by
  decide +kernel
def t210130 : CertTree := (.conflictDup 1 3 7 10)
theorem t210130_ok : checkTreeNode 11 72 14 [1,8,13,3,4,0,2,10,6,5] [] [] t210130 = true := by
  decide +kernel
def t210129 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210129_ok : checkTreeNode 11 72 14 [1,8,0,3,4,0,2,10,6,5] [13] [] t210129 = true := by
  decide +kernel
def t210128 : CertTree := (.conflictDup 5 7 7 9)
theorem t210128_ok : checkTreeNode 11 72 14 [1,8,0,3,4,13,2,10,5,6] [] [] t210128 = true := by
  decide +kernel
def t210127 : CertTree := (.conflictDup 1 3 7 10)
theorem t210127_ok : checkTreeNode 11 72 14 [1,8,13,3,4,0,2,10,5,6] [] [] t210127 = true := by
  decide +kernel
def t210126 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210126_ok : checkTreeNode 11 72 14 [1,8,0,3,4,0,2,10,5,6] [13] [] t210126 = true := by
  decide +kernel
def t188160 : CertTree := (.branch false t210129 [(2,t210130),(5,t210131)])
theorem t188160_ok : checkTreeNode 11 72 13 [1,8,0,3,4,0,2,10,6,5] [] [] t188160 = true := by
  dsimp only [t188160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210129_ok,t210130_ok,t210131_ok]
  decide +kernel
def t188159 : CertTree := (.branch false t210126 [(2,t210127),(5,t210128)])
theorem t188159_ok : checkTreeNode 11 72 13 [1,8,0,3,4,0,2,10,5,6] [] [] t188159 = true := by
  dsimp only [t188159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210126_ok,t210127_ok,t210128_ok]
  decide +kernel
def t188158 : CertTree := (.conflictDup 5 7 8 10)
theorem t188158_ok : checkTreeNode 11 72 13 [1,4,0,3,7,12,2,9,8,6] [] [] t188158 = true := by
  decide +kernel
def t188157 : CertTree := (.conflictDup 0 3 7 9)
theorem t188157_ok : checkTreeNode 11 72 13 [1,4,12,3,7,0,2,9,8,6] [] [] t188157 = true := by
  decide +kernel
def t188156 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188156_ok : checkTreeNode 11 72 13 [1,4,0,3,7,0,2,9,8,6] [12] [] t188156 = true := by
  decide +kernel
def t188155 : CertTree := (.conflictDup 6 8 8 10)
theorem t188155_ok : checkTreeNode 11 72 13 [1,4,0,3,7,9,2,12,8,6] [] [] t188155 = true := by
  decide +kernel
def t188154 : CertTree := (.conflictDup 1 3 4 6)
theorem t188154_ok : checkTreeNode 11 72 13 [1,4,12,3,7,9,2,0,8,6] [] [] t188154 = true := by
  decide +kernel
def t188153 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t188153_ok : checkTreeNode 11 72 13 [1,4,0,3,7,9,2,0,8,6] [12] [] t188153 = true := by
  decide +kernel
def t157573 : CertTree := (.advance 6 8 t188160)
theorem t157573_ok : checkTreeNode 11 72 12 [1,8,0,3,4,0,2,10,6,5] [] [] t157573 = true := by
  dsimp only [t157573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188160_ok]
  decide +kernel
def t157572 : CertTree := (.advance 6 8 t188159)
theorem t157572_ok : checkTreeNode 11 72 12 [1,8,0,3,4,0,2,10,5,6] [] [] t157572 = true := by
  dsimp only [t157572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188159_ok]
  decide +kernel
def t157571 : CertTree := (.conflictDup 5 7 8 10)
theorem t157571_ok : checkTreeNode 11 72 12 [1,4,0,3,9,11,2,8,7,6] [] [] t157571 = true := by
  decide +kernel
def t157570 : CertTree := (.conflictDup 1 3 7 9)
theorem t157570_ok : checkTreeNode 11 72 12 [1,4,11,3,9,0,2,8,7,6] [] [] t157570 = true := by
  decide +kernel
def t157569 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157569_ok : checkTreeNode 11 72 12 [1,4,0,3,9,0,2,8,7,6] [11] [] t157569 = true := by
  decide +kernel
def t157568 : CertTree := (.conflictDup 6 8 8 10)
theorem t157568_ok : checkTreeNode 11 72 12 [1,4,0,3,9,8,2,11,7,6] [] [] t157568 = true := by
  decide +kernel
def t157567 : CertTree := (.conflictDup 0 4 4 7)
theorem t157567_ok : checkTreeNode 11 72 12 [1,4,11,3,9,8,2,0,7,6] [] [] t157567 = true := by
  decide +kernel
def t157566 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157566_ok : checkTreeNode 11 72 12 [1,4,0,3,9,8,2,0,7,6] [11] [] t157566 = true := by
  decide +kernel
def t157565 : CertTree := (.conflictDup 4 6 7 10)
theorem t157565_ok : checkTreeNode 11 72 12 [1,4,0,3,10,11,2,7,8,6] [] [] t157565 = true := by
  decide +kernel
def t157564 : CertTree := (.conflictDup 2 4 8 10)
theorem t157564_ok : checkTreeNode 11 72 12 [1,4,11,3,10,0,2,7,8,6] [] [] t157564 = true := by
  decide +kernel
def t157563 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157563_ok : checkTreeNode 11 72 12 [1,4,0,3,10,0,2,7,8,6] [11] [] t157563 = true := by
  decide +kernel
def t157562 : CertTree := (.conflictDup 4 7 7 9)
theorem t157562_ok : checkTreeNode 11 72 12 [1,4,0,3,10,7,2,11,8,6] [] [] t157562 = true := by
  decide +kernel
def t157561 : CertTree := (.conflictDup 2 4 8 10)
theorem t157561_ok : checkTreeNode 11 72 12 [1,4,11,3,10,7,2,0,8,6] [] [] t157561 = true := by
  decide +kernel
def t157560 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157560_ok : checkTreeNode 11 72 12 [1,4,0,3,10,7,2,0,8,6] [11] [] t157560 = true := by
  decide +kernel
def t157559 : CertTree := (.branch false t188156 [(2,t188157),(5,t188158)])
theorem t157559_ok : checkTreeNode 11 72 12 [1,4,0,3,7,0,2,9,8,6] [] [] t157559 = true := by
  dsimp only [t157559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188156_ok,t188157_ok,t188158_ok]
  decide +kernel
def t157558 : CertTree := (.branch false t188153 [(2,t188154),(7,t188155)])
theorem t157558_ok : checkTreeNode 11 72 12 [1,4,0,3,7,9,2,0,8,6] [] [] t157558 = true := by
  dsimp only [t157558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188153_ok,t188154_ok,t188155_ok]
  decide +kernel
def t157557 : CertTree := (.conflictDup 5 7 8 10)
theorem t157557_ok : checkTreeNode 11 72 12 [1,4,0,3,9,11,2,8,6,7] [] [] t157557 = true := by
  decide +kernel
def t157556 : CertTree := (.conflictDup 2 4 7 9)
theorem t157556_ok : checkTreeNode 11 72 12 [1,4,11,3,9,0,2,8,6,7] [] [] t157556 = true := by
  decide +kernel
def t157555 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157555_ok : checkTreeNode 11 72 12 [1,4,0,3,9,0,2,8,6,7] [11] [] t157555 = true := by
  decide +kernel
def t157554 : CertTree := (.conflictDup 6 8 8 10)
theorem t157554_ok : checkTreeNode 11 72 12 [1,4,0,3,9,8,2,11,6,7] [] [] t157554 = true := by
  decide +kernel
def t157553 : CertTree := (.conflictDup 0 4 4 7)
theorem t157553_ok : checkTreeNode 11 72 12 [1,4,11,3,9,8,2,0,6,7] [] [] t157553 = true := by
  decide +kernel
def t157552 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t157552_ok : checkTreeNode 11 72 12 [1,4,0,3,9,8,2,0,6,7] [11] [] t157552 = true := by
  decide +kernel
def t120561 : CertTree := (.advance 8 10 t157573)
theorem t120561_ok : checkTreeNode 11 72 11 [1,8,0,3,4,0,2,10,6,5] [] [] t120561 = true := by
  dsimp only [t120561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157573_ok]
  decide +kernel
def t120560 : CertTree := (.dual 15 [(1,p 0x15290714830a41452083c718838c2)] [])
theorem t120560_ok : checkTreeNode 11 72 11 [1,8,0,3,4,10,2,0,6,5] [] [] t120560 = true := by
  decide +kernel
def t120559 : CertTree := (.dual 9998 [(667,p 0x2a520e4c73143988),(666,p 0x2a520e4473143988)] [])
theorem t120559_ok : checkTreeNode 11 72 11 [1,8,10,3,4,0,2,0,6,5] [] [] t120559 = true := by
  decide +kernel
def t120558 : CertTree := (.dual 10 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x421034631418c6)] [])
theorem t120558_ok : checkTreeNode 11 72 11 [1,8,0,3,4,0,2,0,6,5] [10] [] t120558 = true := by
  decide +kernel
def t120557 : CertTree := (.advance 8 10 t157572)
theorem t120557_ok : checkTreeNode 11 72 11 [1,8,0,3,4,0,2,10,5,6] [] [] t120557 = true := by
  dsimp only [t120557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157572_ok]
  decide +kernel
def t120556 : CertTree := (.dual 10005 [(541,p 0x15290714830a4144a083c718838c2),(270,p 0xa948389418420a2c418820c2)] [])
theorem t120556_ok : checkTreeNode 11 72 11 [1,8,0,3,4,10,2,0,5,6] [] [] t120556 = true := by
  decide +kernel
def t120555 : CertTree := (.dual 9998 [(667,p 0x2a520e4c73143988),(666,p 0x2a520e4473143988)] [])
theorem t120555_ok : checkTreeNode 11 72 11 [1,8,10,3,4,0,2,0,5,6] [] [] t120555 = true := by
  decide +kernel
def t120554 : CertTree := (.dual 10 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x421034631418c6)] [])
theorem t120554_ok : checkTreeNode 11 72 11 [1,8,0,3,4,0,2,0,5,6] [10] [] t120554 = true := by
  decide +kernel
def t120553 : CertTree := (.branch false t157569 [(2,t157570),(5,t157571)])
theorem t120553_ok : checkTreeNode 11 72 11 [1,4,0,3,9,0,2,8,7,6] [] [] t120553 = true := by
  dsimp only [t120553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157569_ok,t157570_ok,t157571_ok]
  decide +kernel
def t120552 : CertTree := (.branch false t157566 [(2,t157567),(7,t157568)])
theorem t120552_ok : checkTreeNode 11 72 11 [1,4,0,3,9,8,2,0,7,6] [] [] t120552 = true := by
  dsimp only [t120552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157566_ok,t157567_ok,t157568_ok]
  decide +kernel
def t120551 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t120551_ok : checkTreeNode 11 72 11 [1,4,0,3,0,10,2,7,8,6] [] [] t120551 = true := by
  decide +kernel
def t120550 : CertTree := (.branch false t157563 [(2,t157564),(5,t157565)])
theorem t120550_ok : checkTreeNode 11 72 11 [1,4,0,3,10,0,2,7,8,6] [] [] t120550 = true := by
  dsimp only [t120550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157563_ok,t157564_ok,t157565_ok]
  decide +kernel
def t120549 : CertTree := (.conflictDup 1 3 8 10)
theorem t120549_ok : checkTreeNode 11 72 11 [1,4,10,3,0,0,2,7,8,6] [] [] t120549 = true := by
  decide +kernel
def t120548 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120548_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,2,7,8,6] [10] [] t120548 = true := by
  decide +kernel
def t120547 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t120547_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,2,10,8,6] [] [] t120547 = true := by
  decide +kernel
def t120546 : CertTree := (.branch false t157560 [(2,t157561),(7,t157562)])
theorem t120546_ok : checkTreeNode 11 72 11 [1,4,0,3,10,7,2,0,8,6] [] [] t120546 = true := by
  dsimp only [t120546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157560_ok,t157561_ok,t157562_ok]
  decide +kernel
def t120545 : CertTree := (.conflictDup 1 3 8 10)
theorem t120545_ok : checkTreeNode 11 72 11 [1,4,10,3,0,7,2,0,8,6] [] [] t120545 = true := by
  decide +kernel
def t120544 : CertTree := (.dual 10002 [(1429,p 0x2a4a0e21061e314824418820c2),(1428,p 0x10840629418c6)] [])
theorem t120544_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,2,0,8,6] [10] [] t120544 = true := by
  decide +kernel
def t120543 : CertTree := (.advance 6 8 t157559)
theorem t120543_ok : checkTreeNode 11 72 11 [1,4,0,3,7,0,2,9,8,6] [] [] t120543 = true := by
  dsimp only [t120543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157559_ok]
  decide +kernel
def t120542 : CertTree := (.advance 5 7 t157558)
theorem t120542_ok : checkTreeNode 11 72 11 [1,4,0,3,7,9,2,0,8,6] [] [] t120542 = true := by
  dsimp only [t120542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157558_ok]
  decide +kernel
def t120541 : CertTree := (.branch false t157555 [(2,t157556),(5,t157557)])
theorem t120541_ok : checkTreeNode 11 72 11 [1,4,0,3,9,0,2,8,6,7] [] [] t120541 = true := by
  dsimp only [t120541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157555_ok,t157556_ok,t157557_ok]
  decide +kernel
def t120540 : CertTree := (.branch false t157552 [(2,t157553),(7,t157554)])
theorem t120540_ok : checkTreeNode 11 72 11 [1,4,0,3,9,8,2,0,6,7] [] [] t120540 = true := by
  dsimp only [t120540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157552_ok,t157553_ok,t157554_ok]
  decide +kernel
def t82028 : CertTree := (.conflictDup 5 7 8 10)
theorem t82028_ok : checkTreeNode 11 72 10 [1,0,0,3,4,9,2,8,6,5] [] [] t82028 = true := by
  decide +kernel
def t82027 : CertTree := (.conflictDup 2 5 6 9)
theorem t82027_ok : checkTreeNode 11 72 10 [1,0,9,3,4,0,2,8,6,5] [] [] t82027 = true := by
  decide +kernel
def t82026 : CertTree := (.conflictDup 0 2 6 8)
theorem t82026_ok : checkTreeNode 11 72 10 [1,9,0,3,4,0,2,8,6,5] [] [] t82026 = true := by
  decide +kernel
def t82025 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t82025_ok : checkTreeNode 11 72 10 [1,0,0,3,4,0,2,8,6,5] [9] [] t82025 = true := by
  decide +kernel
def t82024 : CertTree := (.branch false t120558 [(2,t120559),(5,t120560),(7,t120561)])
theorem t82024_ok : checkTreeNode 11 72 10 [1,8,0,3,4,0,2,0,6,5] [] [] t82024 = true := by
  dsimp only [t82024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120558_ok,t120559_ok,t120560_ok,t120561_ok]
  decide +kernel
def t82023 : CertTree := (.branch false t120554 [(2,t120555),(5,t120556),(7,t120557)])
theorem t82023_ok : checkTreeNode 11 72 10 [1,8,0,3,4,0,2,0,5,6] [] [] t82023 = true := by
  dsimp only [t82023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120554_ok,t120555_ok,t120556_ok,t120557_ok]
  decide +kernel
def t82022 : CertTree := (.conflictDup 6 8 8 10)
theorem t82022_ok : checkTreeNode 11 72 10 [1,0,4,3,0,8,2,9,6,5] [] [] t82022 = true := by
  decide +kernel
def t82021 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t82021_ok : checkTreeNode 11 72 10 [1,0,4,3,9,8,2,0,6,5] [] [] t82021 = true := by
  decide +kernel
def t82020 : CertTree := (.conflictDup 0 2 5 7)
theorem t82020_ok : checkTreeNode 11 72 10 [1,9,4,3,0,8,2,0,6,5] [] [] t82020 = true := by
  decide +kernel
def t82019 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82019_ok : checkTreeNode 11 72 10 [1,0,4,3,0,8,2,0,6,5] [9] [] t82019 = true := by
  decide +kernel
def t82018 : CertTree := (.conflictDup 6 8 8 10)
theorem t82018_ok : checkTreeNode 11 72 10 [1,0,4,3,0,8,2,9,5,6] [] [] t82018 = true := by
  decide +kernel
def t82017 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t82017_ok : checkTreeNode 11 72 10 [1,0,4,3,9,8,2,0,5,6] [] [] t82017 = true := by
  decide +kernel
def t82016 : CertTree := (.conflictDup 0 2 5 7)
theorem t82016_ok : checkTreeNode 11 72 10 [1,9,4,3,0,8,2,0,5,6] [] [] t82016 = true := by
  decide +kernel
def t82015 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82015_ok : checkTreeNode 11 72 10 [1,0,4,3,0,8,2,0,5,6] [9] [] t82015 = true := by
  decide +kernel
def t82014 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t82014_ok : checkTreeNode 11 72 10 [1,4,0,3,0,9,2,8,7,6] [] [] t82014 = true := by
  decide +kernel
def t82013 : CertTree := (.advance 6 8 t120553)
theorem t82013_ok : checkTreeNode 11 72 10 [1,4,0,3,9,0,2,8,7,6] [] [] t82013 = true := by
  dsimp only [t82013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120553_ok]
  decide +kernel
def t82012 : CertTree := (.conflictDup 1 3 8 10)
theorem t82012_ok : checkTreeNode 11 72 10 [1,4,9,3,0,0,2,8,7,6] [] [] t82012 = true := by
  decide +kernel
def t82011 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t82011_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,2,8,7,6] [9] [] t82011 = true := by
  decide +kernel
def t82010 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t82010_ok : checkTreeNode 11 72 10 [1,4,0,3,0,8,2,9,7,6] [] [] t82010 = true := by
  decide +kernel
def t82009 : CertTree := (.advance 5 7 t120552)
theorem t82009_ok : checkTreeNode 11 72 10 [1,4,0,3,9,8,2,0,7,6] [] [] t82009 = true := by
  dsimp only [t82009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120552_ok]
  decide +kernel
def t82008 : CertTree := (.conflictDup 1 3 8 10)
theorem t82008_ok : checkTreeNode 11 72 10 [1,4,9,3,0,8,2,0,7,6] [] [] t82008 = true := by
  decide +kernel
def t82007 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t82007_ok : checkTreeNode 11 72 10 [1,4,0,3,0,8,2,0,7,6] [9] [] t82007 = true := by
  decide +kernel
def t82006 : CertTree := (.conflictDup 3 5 6 8)
theorem t82006_ok : checkTreeNode 11 72 10 [1,4,0,3,8,0,2,9,7,6] [] [] t82006 = true := by
  decide +kernel
def t82005 : CertTree := (.conflictDup 3 5 5 7)
theorem t82005_ok : checkTreeNode 11 72 10 [1,4,0,3,8,9,2,0,7,6] [] [] t82005 = true := by
  decide +kernel
def t82004 : CertTree := (.conflictDup 1 3 8 10)
theorem t82004_ok : checkTreeNode 11 72 10 [1,4,9,3,8,0,2,0,7,6] [] [] t82004 = true := by
  decide +kernel
def t82003 : CertTree := (.dual 49 [(3,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(1,p 0x1525071e398a1c318818c2)] [])
theorem t82003_ok : checkTreeNode 11 72 10 [1,4,0,3,8,0,2,0,7,6] [9] [] t82003 = true := by
  decide +kernel
def t82002 : CertTree := (.branch false t120548 [(2,t120549),(4,t120550),(5,t120551)])
theorem t82002_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,2,7,8,6] [] [] t82002 = true := by
  dsimp only [t82002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120548_ok,t120549_ok,t120550_ok,t120551_ok]
  decide +kernel
def t82001 : CertTree := (.branch false t120544 [(2,t120545),(4,t120546),(7,t120547)])
theorem t82001_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,2,0,8,6] [] [] t82001 = true := by
  dsimp only [t82001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120544_ok,t120545_ok,t120546_ok,t120547_ok]
  decide +kernel
def t82000 : CertTree := (.advance 3 5 t120543)
theorem t82000_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,2,9,8,6] [] [] t82000 = true := by
  dsimp only [t82000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120543_ok]
  decide +kernel
def t81999 : CertTree := (.advance 3 5 t120542)
theorem t81999_ok : checkTreeNode 11 72 10 [1,4,0,3,7,9,2,0,8,6] [] [] t81999 = true := by
  dsimp only [t81999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120542_ok]
  decide +kernel
def t81998 : CertTree := (.conflictDup 0 3 8 10)
theorem t81998_ok : checkTreeNode 11 72 10 [1,4,9,3,7,0,2,0,8,6] [] [] t81998 = true := by
  decide +kernel
def t81997 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t81997_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,2,0,8,6] [9] [] t81997 = true := by
  decide +kernel
def t81996 : CertTree := (.dual 10001 [(526,p 0x2239482c418820c2),(527,p 0x22394824418820c2),(526,p 0x1e294824418820c2)] [])
theorem t81996_ok : checkTreeNode 11 72 10 [1,4,0,3,0,9,2,8,6,7] [] [] t81996 = true := by
  decide +kernel
def t81995 : CertTree := (.advance 6 8 t120541)
theorem t81995_ok : checkTreeNode 11 72 10 [1,4,0,3,9,0,2,8,6,7] [] [] t81995 = true := by
  dsimp only [t81995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120541_ok]
  decide +kernel
def t81994 : CertTree := (.conflictDup 1 3 8 10)
theorem t81994_ok : checkTreeNode 11 72 10 [1,4,9,3,0,0,2,8,6,7] [] [] t81994 = true := by
  decide +kernel
def t81993 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t81993_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,2,8,6,7] [9] [] t81993 = true := by
  decide +kernel
def t81992 : CertTree := (.dual 10001 [(526,p 0x2239482c418820c2),(527,p 0x22394824418820c2),(526,p 0x1e294824418820c2)] [])
theorem t81992_ok : checkTreeNode 11 72 10 [1,4,0,3,0,8,2,9,6,7] [] [] t81992 = true := by
  decide +kernel
def t81991 : CertTree := (.advance 5 7 t120540)
theorem t81991_ok : checkTreeNode 11 72 10 [1,4,0,3,9,8,2,0,6,7] [] [] t81991 = true := by
  dsimp only [t81991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120540_ok]
  decide +kernel
def t81990 : CertTree := (.conflictDup 1 3 8 10)
theorem t81990_ok : checkTreeNode 11 72 10 [1,4,9,3,0,8,2,0,6,7] [] [] t81990 = true := by
  decide +kernel
def t81989 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t81989_ok : checkTreeNode 11 72 10 [1,4,0,3,0,8,2,0,6,7] [9] [] t81989 = true := by
  decide +kernel
def t81988 : CertTree := (.conflictDup 3 5 6 8)
theorem t81988_ok : checkTreeNode 11 72 10 [1,4,0,3,8,0,2,9,6,7] [] [] t81988 = true := by
  decide +kernel
def t81987 : CertTree := (.conflictDup 3 5 5 7)
theorem t81987_ok : checkTreeNode 11 72 10 [1,4,0,3,8,9,2,0,6,7] [] [] t81987 = true := by
  decide +kernel
def t81986 : CertTree := (.conflictDup 1 3 8 10)
theorem t81986_ok : checkTreeNode 11 72 10 [1,4,9,3,8,0,2,0,6,7] [] [] t81986 = true := by
  decide +kernel
def t81985 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t81985_ok : checkTreeNode 11 72 10 [1,4,0,3,8,0,2,0,6,7] [9] [] t81985 = true := by
  decide +kernel
def t48146 : CertTree := (.branch false t82025 [(1,t82026),(2,t82027),(5,t82028)])
theorem t48146_ok : checkTreeNode 11 72 9 [1,0,0,3,4,0,2,8,6,5] [] [] t48146 = true := by
  dsimp only [t48146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82025_ok,t82026_ok,t82027_ok,t82028_ok]
  decide +kernel
def t48145 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t48145_ok : checkTreeNode 11 72 9 [1,0,0,3,4,8,2,0,6,5] [] [] t48145 = true := by
  decide +kernel
def t48144 : CertTree := (.conflictDup 2 4 8 10)
theorem t48144_ok : checkTreeNode 11 72 9 [1,0,8,3,4,0,2,0,6,5] [] [] t48144 = true := by
  decide +kernel
def t48143 : CertTree := (.advance 0 2 t82024)
theorem t48143_ok : checkTreeNode 11 72 9 [1,8,0,3,4,0,2,0,6,5] [] [] t48143 = true := by
  dsimp only [t48143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82024_ok]
  decide +kernel
def t48142 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t48142_ok : checkTreeNode 11 72 9 [1,0,0,3,4,0,2,0,6,5] [8] [] t48142 = true := by
  decide +kernel
def t48141 : CertTree := (.dual 20 [(2,p 0x99062883105962882),(1,p 0x48a1082),(1,p 0xa1082)] [])
theorem t48141_ok : checkTreeNode 11 72 9 [1,0,0,3,4,0,2,8,5,6] [] [] t48141 = true := by
  decide +kernel
def t48140 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t48140_ok : checkTreeNode 11 72 9 [1,0,0,3,4,8,2,0,5,6] [] [] t48140 = true := by
  decide +kernel
def t48139 : CertTree := (.conflictDup 2 4 8 10)
theorem t48139_ok : checkTreeNode 11 72 9 [1,0,8,3,4,0,2,0,5,6] [] [] t48139 = true := by
  decide +kernel
def t48138 : CertTree := (.advance 0 2 t82023)
theorem t48138_ok : checkTreeNode 11 72 9 [1,8,0,3,4,0,2,0,5,6] [] [] t48138 = true := by
  dsimp only [t48138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82023_ok]
  decide +kernel
def t48137 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t48137_ok : checkTreeNode 11 72 9 [1,0,0,3,4,0,2,0,5,6] [8] [] t48137 = true := by
  decide +kernel
def t48136 : CertTree := (.dual 10000 [(385,p 0x99e39481ca3162882),(1153,p 0x89a314814a3122082),(385,p 0x318c)] [])
theorem t48136_ok : checkTreeNode 11 72 9 [1,0,4,3,0,0,2,8,6,5] [] [] t48136 = true := by
  decide +kernel
def t48135 : CertTree := (.branch false t82019 [(1,t82020),(4,t82021),(7,t82022)])
theorem t48135_ok : checkTreeNode 11 72 9 [1,0,4,3,0,8,2,0,6,5] [] [] t48135 = true := by
  dsimp only [t48135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82019_ok,t82020_ok,t82021_ok,t82022_ok]
  decide +kernel
def t48134 : CertTree := (.conflictDup 3 5 8 10)
theorem t48134_ok : checkTreeNode 11 72 9 [1,0,4,3,8,0,2,0,6,5] [] [] t48134 = true := by
  decide +kernel
def t48133 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t48133_ok : checkTreeNode 11 72 9 [1,8,4,3,0,0,2,0,6,5] [] [] t48133 = true := by
  decide +kernel
def t48132 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t48132_ok : checkTreeNode 11 72 9 [1,0,4,3,0,0,2,0,6,5] [8] [] t48132 = true := by
  decide +kernel
def t48131 : CertTree := (.dual 10002 [(833,p 0x99a314814a3122082),(834,p 0x89a314814a3122082),(833,p 0x6962948)] [])
theorem t48131_ok : checkTreeNode 11 72 9 [1,0,4,3,0,0,2,8,5,6] [] [] t48131 = true := by
  decide +kernel
def t48130 : CertTree := (.branch false t82015 [(1,t82016),(4,t82017),(7,t82018)])
theorem t48130_ok : checkTreeNode 11 72 9 [1,0,4,3,0,8,2,0,5,6] [] [] t48130 = true := by
  dsimp only [t48130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82015_ok,t82016_ok,t82017_ok,t82018_ok]
  decide +kernel
def t48129 : CertTree := (.conflictDup 3 5 8 10)
theorem t48129_ok : checkTreeNode 11 72 9 [1,0,4,3,8,0,2,0,5,6] [] [] t48129 = true := by
  decide +kernel
def t48128 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t48128_ok : checkTreeNode 11 72 9 [1,8,4,3,0,0,2,0,5,6] [] [] t48128 = true := by
  decide +kernel
def t48127 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t48127_ok : checkTreeNode 11 72 9 [1,0,4,3,0,0,2,0,5,6] [8] [] t48127 = true := by
  decide +kernel
def t48126 : CertTree := (.branch false t82011 [(2,t82012),(4,t82013),(5,t82014)])
theorem t48126_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,2,8,7,6] [] [] t48126 = true := by
  dsimp only [t48126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82011_ok,t82012_ok,t82013_ok,t82014_ok]
  decide +kernel
def t48125 : CertTree := (.branch false t82007 [(2,t82008),(4,t82009),(7,t82010)])
theorem t48125_ok : checkTreeNode 11 72 9 [1,4,0,3,0,8,2,0,7,6] [] [] t48125 = true := by
  dsimp only [t48125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82007_ok,t82008_ok,t82009_ok,t82010_ok]
  decide +kernel
def t48124 : CertTree := (.branch false t82003 [(2,t82004),(5,t82005),(7,t82006)])
theorem t48124_ok : checkTreeNode 11 72 9 [1,4,0,3,8,0,2,0,7,6] [] [] t48124 = true := by
  dsimp only [t48124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82003_ok,t82004_ok,t82005_ok,t82006_ok]
  decide +kernel
def t48123 : CertTree := (.conflictDup 0 3 8 10)
theorem t48123_ok : checkTreeNode 11 72 9 [1,4,8,3,0,0,2,0,7,6] [] [] t48123 = true := by
  decide +kernel
def t48122 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48122_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,2,0,7,6] [8] [] t48122 = true := by
  decide +kernel
def t48121 : CertTree := (.advance 6 8 t82002)
theorem t48121_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,2,7,8,6] [] [] t48121 = true := by
  dsimp only [t48121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82002_ok]
  decide +kernel
def t48120 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25261e39482c418820c2),(527,p 0x54a4a0524e25261e394824418820c2),(526,p 0x2a525025271e394824418820c2)] [])
theorem t48120_ok : checkTreeNode 11 72 9 [1,4,0,3,0,8,2,7,0,6] [] [] t48120 = true := by
  decide +kernel
def t48119 : CertTree := (.dual 10000 [(741,p 0x54a4a0524e4c831441882c518828c2),(370,p 0x54a4a0524e44731439882c518828c2),(2593,p 0x4a52)] [])
theorem t48119_ok : checkTreeNode 11 72 9 [1,4,0,3,8,0,2,7,0,6] [] [] t48119 = true := by
  decide +kernel
def t48118 : CertTree := (.dual 9999 [(833,p 0x54a4a0524e44f18a40a51852882942),(1111,p 0xa92940949c8962948),(556,p 0x94a48962948)] [])
theorem t48118_ok : checkTreeNode 11 72 9 [1,4,8,3,0,0,2,7,0,6] [] [] t48118 = true := by
  decide +kernel
def t48117 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t48117_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,2,7,0,6] [8] [] t48117 = true := by
  decide +kernel
def t48116 : CertTree := (.advance 5 7 t82001)
theorem t48116_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,2,0,8,6] [] [] t48116 = true := by
  dsimp only [t48116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82001_ok]
  decide +kernel
def t48115 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25261e39482c418820c2),(527,p 0x54a4a0524e25261e394824418820c2),(526,p 0x2a525025271e394824418820c2)] [])
theorem t48115_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,2,8,0,6] [] [] t48115 = true := by
  decide +kernel
def t48114 : CertTree := (.dual 10005 [(667,p 0x555290714830a41442083c718838c2),(666,p 0x9a2420e),(2667,p 0x4a52)] [])
theorem t48114_ok : checkTreeNode 11 72 9 [1,4,0,3,8,7,2,0,0,6] [] [] t48114 = true := by
  decide +kernel
def t48113 : CertTree := (.dual 2 [(1,p 0x5512107162948)] [])
theorem t48113_ok : checkTreeNode 11 72 9 [1,4,8,3,0,7,2,0,0,6] [] [] t48113 = true := by
  decide +kernel
def t48112 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t48112_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,2,0,0,6] [8] [] t48112 = true := by
  decide +kernel
def t48111 : CertTree := (.branch false t81997 [(2,t81998),(5,t81999),(7,t82000)])
theorem t48111_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,2,0,8,6] [] [] t48111 = true := by
  dsimp only [t48111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81997_ok,t81998_ok,t81999_ok,t82000_ok]
  decide +kernel
def t48110 : CertTree := (.conflictDup 3 5 6 8)
theorem t48110_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,2,8,0,6] [] [] t48110 = true := by
  decide +kernel
def t48109 : CertTree := (.conflictDup 3 5 5 7)
theorem t48109_ok : checkTreeNode 11 72 9 [1,4,0,3,7,8,2,0,0,6] [] [] t48109 = true := by
  decide +kernel
def t48108 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t48108_ok : checkTreeNode 11 72 9 [1,4,8,3,7,0,2,0,0,6] [] [] t48108 = true := by
  decide +kernel
def t48107 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t48107_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,2,0,0,6] [8] [] t48107 = true := by
  decide +kernel
def t48106 : CertTree := (.branch false t81993 [(2,t81994),(4,t81995),(5,t81996)])
theorem t48106_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,2,8,6,7] [] [] t48106 = true := by
  dsimp only [t48106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81993_ok,t81994_ok,t81995_ok,t81996_ok]
  decide +kernel
def t48105 : CertTree := (.branch false t81989 [(2,t81990),(4,t81991),(7,t81992)])
theorem t48105_ok : checkTreeNode 11 72 9 [1,4,0,3,0,8,2,0,6,7] [] [] t48105 = true := by
  dsimp only [t48105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81989_ok,t81990_ok,t81991_ok,t81992_ok]
  decide +kernel
def t48104 : CertTree := (.branch false t81985 [(2,t81986),(5,t81987),(7,t81988)])
theorem t48104_ok : checkTreeNode 11 72 9 [1,4,0,3,8,0,2,0,6,7] [] [] t48104 = true := by
  dsimp only [t48104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81985_ok,t81986_ok,t81987_ok,t81988_ok]
  decide +kernel
def t48103 : CertTree := (.conflictDup 0 3 8 10)
theorem t48103_ok : checkTreeNode 11 72 9 [1,4,8,3,0,0,2,0,6,7] [] [] t48103 = true := by
  decide +kernel
def t48102 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t48102_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,2,0,6,7] [8] [] t48102 = true := by
  decide +kernel
def t24247 : CertTree := (.branch false t48142 [(1,t48143),(2,t48144),(5,t48145),(7,t48146)])
theorem t24247_ok : checkTreeNode 11 72 8 [1,0,0,3,4,0,2,0,6,5] [] [] t24247 = true := by
  dsimp only [t24247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48142_ok,t48143_ok,t48144_ok,t48145_ok,t48146_ok]
  decide +kernel
def t24246 : CertTree := (.branch false t48137 [(1,t48138),(2,t48139),(5,t48140),(7,t48141)])
theorem t24246_ok : checkTreeNode 11 72 8 [1,0,0,3,4,0,2,0,5,6] [] [] t24246 = true := by
  dsimp only [t24246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48137_ok,t48138_ok,t48139_ok,t48140_ok,t48141_ok]
  decide +kernel
def t24245 : CertTree := (.branch false t48132 [(1,t48133),(4,t48134),(5,t48135),(7,t48136)])
theorem t24245_ok : checkTreeNode 11 72 8 [1,0,4,3,0,0,2,0,6,5] [] [] t24245 = true := by
  dsimp only [t24245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48132_ok,t48133_ok,t48134_ok,t48135_ok,t48136_ok]
  decide +kernel
def t24244 : CertTree := (.branch false t48127 [(1,t48128),(4,t48129),(5,t48130),(7,t48131)])
theorem t24244_ok : checkTreeNode 11 72 8 [1,0,4,3,0,0,2,0,5,6] [] [] t24244 = true := by
  dsimp only [t24244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48127_ok,t48128_ok,t48129_ok,t48130_ok,t48131_ok]
  decide +kernel
def t24243 : CertTree := (.branch false t48122 [(2,t48123),(4,t48124),(5,t48125),(7,t48126)])
theorem t24243_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,2,0,7,6] [] [] t24243 = true := by
  dsimp only [t24243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48122_ok,t48123_ok,t48124_ok,t48125_ok,t48126_ok]
  decide +kernel
def t24242 : CertTree := (.branch false t48117 [(2,t48118),(4,t48119),(5,t48120),(8,t48121)])
theorem t24242_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,2,7,0,6] [] [] t24242 = true := by
  dsimp only [t24242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48117_ok,t48118_ok,t48119_ok,t48120_ok,t48121_ok]
  decide +kernel
def t24241 : CertTree := (.branch false t48112 [(2,t48113),(4,t48114),(7,t48115),(8,t48116)])
theorem t24241_ok : checkTreeNode 11 72 8 [1,4,0,3,0,7,2,0,0,6] [] [] t24241 = true := by
  dsimp only [t24241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48112_ok,t48113_ok,t48114_ok,t48115_ok,t48116_ok]
  decide +kernel
def t24240 : CertTree := (.branch false t48107 [(2,t48108),(5,t48109),(7,t48110),(8,t48111)])
theorem t24240_ok : checkTreeNode 11 72 8 [1,4,0,3,7,0,2,0,0,6] [] [] t24240 = true := by
  dsimp only [t24240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48107_ok,t48108_ok,t48109_ok,t48110_ok,t48111_ok]
  decide +kernel
def t24239 : CertTree := (.dual 10000 [(323,p 0x2aa9283913452902946),(322,p 0x2aa92838f3452902946),(323,p 0x154c941c79a2948),(1613,p 0x1544841c79a2948),(645,p 0x1544841c7962948),(322,p 0x55121071e294a)] [])
theorem t24239_ok : checkTreeNode 11 72 8 [1,4,7,3,0,0,2,0,0,6] [] [] t24239 = true := by
  decide +kernel
def t24238 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t24238_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,2,0,0,6] [7] [] t24238 = true := by
  decide +kernel
def t24237 : CertTree := (.branch false t48102 [(2,t48103),(4,t48104),(5,t48105),(7,t48106)])
theorem t24237_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,2,0,6,7] [] [] t24237 = true := by
  dsimp only [t24237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48102_ok,t48103_ok,t48104_ok,t48105_ok,t48106_ok]
  decide +kernel
def t24236 : CertTree := (.dual 9999 [(667,p 0x15294914a40a51c99e39482c518820c2),(666,p 0x15294914a40a51c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t24236_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,2,7,6,0] [] [] t24236 = true := by
  decide +kernel
def t24235 : CertTree := (.dual 7 [(1,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t24235_ok : checkTreeNode 11 72 8 [1,4,0,3,0,7,2,0,6,0] [] [] t24235 = true := by
  decide +kernel
def t24234 : CertTree := (.dual 9999 [(667,p 0x1529492a520e4c731439882c518820c2),(666,p 0x1529492a520e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t24234_ok : checkTreeNode 11 72 8 [1,4,0,3,7,0,2,0,6,0] [] [] t24234 = true := by
  decide +kernel
def t24233 : CertTree := (.dual 2 [(1,p 0x2a529244841c7962948)] [])
theorem t24233_ok : checkTreeNode 11 72 8 [1,4,7,3,0,0,2,0,6,0] [] [] t24233 = true := by
  decide +kernel
def t24232 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t24232_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,2,0,6,0] [7] [] t24232 = true := by
  decide +kernel
def t9623 : CertTree := (.advance 3 5 t24247)
theorem t9623_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,2,0,6,5] [] [] t9623 = true := by
  dsimp only [t9623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24247_ok]
  decide +kernel
def t9622 : CertTree := (.dual 10005 [(455,p 0xa94940a49c99262883105962882),(625,p 0xa94940a49c89062873105962882),(284,p 0xa94940949c38a1082),(397,p 0x1525280a1082)] [])
theorem t9622_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,2,6,0,5] [] [] t9622 = true := by
  decide +kernel
def t9621 : CertTree := (.dual 10001 [(304,p 0xaaa520e290614828841079e3882),(237,p 0x555290714830a4147922082),(168,p 0x555290714830841448e1882),(507,p 0x2a890838841838e1882),(1115,p 0xa4a438a1082)] [])
theorem t9621_ok : checkTreeNode 11 72 7 [1,0,0,3,4,6,2,0,0,5] [] [] t9621 = true := by
  decide +kernel
def t9620 : CertTree := (.dual 10002 [(526,p 0xaaa520e4c831439881cc3162882),(527,p 0x555290722398a18c4162882),(263,p 0x2aa94838f1cc5122082)] [])
theorem t9620_ok : checkTreeNode 11 72 7 [1,0,6,3,4,0,2,0,0,5] [] [] t9620 = true := by
  decide +kernel
def t9619 : CertTree := (.conflictDup 0 2 3 5)
theorem t9619_ok : checkTreeNode 11 72 7 [1,6,0,3,4,0,2,0,0,5] [] [] t9619 = true := by
  decide +kernel
def t9618 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873106962882),(2,p 0x1554a41c88e62863105922082),(2,p 0x2a52103c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t9618_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,2,0,0,5] [6] [] t9618 = true := by
  decide +kernel
def t9617 : CertTree := (.advance 3 5 t24246)
theorem t9617_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,2,0,5,6] [] [] t9617 = true := by
  dsimp only [t9617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24246_ok]
  decide +kernel
def t9616 : CertTree := (.dual 10000 [(1111,p 0x15294914a40a51c89062883105962882),(556,p 0x294a0a1082)] [])
theorem t9616_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,2,6,5,0] [] [] t9616 = true := by
  decide +kernel
def t9615 : CertTree := (.dual 30 [(1,p 0xa94a49529071483084146962882),(2,p 0x54a524a9483884185922082),(2,p 0xa94a48a42038e1882),(1,p 0x1529490a1082),(9,p 0x5294)] [])
theorem t9615_ok : checkTreeNode 11 72 7 [1,0,0,3,4,6,2,0,5,0] [] [] t9615 = true := by
  decide +kernel
def t9614 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9614_ok : checkTreeNode 11 72 7 [1,0,6,3,4,0,2,0,5,0] [] [] t9614 = true := by
  decide +kernel
def t9613 : CertTree := (.conflictDup 0 2 3 5)
theorem t9613_ok : checkTreeNode 11 72 7 [1,6,0,3,4,0,2,0,5,0] [] [] t9613 = true := by
  decide +kernel
def t9612 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873106962882),(2,p 0x2a529254a41c88e62863105922082),(2,p 0x54a52452103c631438e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t9612_ok : checkTreeNode 11 72 7 [1,0,0,3,4,0,2,0,5,0] [6] [] t9612 = true := by
  decide +kernel
def t9611 : CertTree := (.advance 2 4 t24245)
theorem t9611_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,2,0,6,5] [] [] t9611 = true := by
  dsimp only [t9611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24245_ok]
  decide +kernel
def t9610 : CertTree := (.dual 10000 [(263,p 0xa94940a49caa241481ca3162882),(1316,p 0xa94940a49c89a314814a3122082)] [])
theorem t9610_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,2,6,0,5] [] [] t9610 = true := by
  decide +kernel
def t9609 : CertTree := (.dual 9999 [(278,p 0xaaa520e29061e39481ca3122082),(833,p 0xaaa520e25061e39481ca3122082),(833,p 0x1521080e1882),(278,p 0x4a52)] [])
theorem t9609_ok : checkTreeNode 11 72 7 [1,0,4,3,0,6,2,0,0,5] [] [] t9609 = true := by
  decide +kernel
def t9608 : CertTree := (.dual 10002 [(526,p 0xaaa520e4c831439881cc3162882),(527,p 0x555290722398a18c4162882),(263,p 0x2aa94838f1cc5122082)] [])
theorem t9608_ok : checkTreeNode 11 72 7 [1,0,4,3,6,0,2,0,0,5] [] [] t9608 = true := by
  decide +kernel
def t9607 : CertTree := (.conflictDup 0 2 2 4)
theorem t9607_ok : checkTreeNode 11 72 7 [1,6,4,3,0,0,2,0,0,5] [] [] t9607 = true := by
  decide +kernel
def t9606 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t9606_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,2,0,0,5] [6] [] t9606 = true := by
  decide +kernel
def t9605 : CertTree := (.advance 2 4 t24244)
theorem t9605_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,2,0,5,6] [] [] t9605 = true := by
  dsimp only [t9605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24244_ok]
  decide +kernel
def t9604 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394818a3162882),(2,p 0x15294914a40a51c89e314814a3122082),(2,p 0x54a52452903cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t9604_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,2,6,5,0] [] [] t9604 = true := by
  decide +kernel
def t9603 : CertTree := (.dual 10008 [(152,p 0x1529492a520e29062641481ca31e3882),(909,p 0x1529492a520e29061e394818a3122082),(1363,p 0x294a0a1082)] [])
theorem t9603_ok : checkTreeNode 11 72 7 [1,0,4,3,0,6,2,0,5,0] [] [] t9603 = true := by
  decide +kernel
def t9602 : CertTree := (.dual 20 [(1,p 0x1529492a520e44731439881cc3162882),(1,p 0xa94a495290722398a18c4122082),(1,p 0xa94a49529071e398a18c4122082)] [])
theorem t9602_ok : checkTreeNode 11 72 7 [1,0,4,3,6,0,2,0,5,0] [] [] t9602 = true := by
  decide +kernel
def t9601 : CertTree := (.conflictDup 0 2 2 4)
theorem t9601_ok : checkTreeNode 11 72 7 [1,6,4,3,0,0,2,0,5,0] [] [] t9601 = true := by
  decide +kernel
def t9600 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394818a3162882),(2,p 0x2a529254a41c89e314814a3122082),(2,p 0x54a52452103cd14a40e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t9600_ok : checkTreeNode 11 72 7 [1,0,4,3,0,0,2,0,5,0] [6] [] t9600 = true := by
  decide +kernel
def t9599 : CertTree := (.branch false t24238 [(2,t24239),(4,t24240),(5,t24241),(7,t24242),(8,t24243)])
theorem t9599_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,2,0,0,6] [] [] t9599 = true := by
  dsimp only [t9599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24238_ok,t24239_ok,t24240_ok,t24241_ok,t24242_ok,t24243_ok]
  decide +kernel
def t9598 : CertTree := (.branch false t24232 [(2,t24233),(4,t24234),(5,t24235),(7,t24236),(9,t24237)])
theorem t9598_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,2,0,6,0] [] [] t9598 = true := by
  dsimp only [t9598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24232_ok,t24233_ok,t24234_ok,t24235_ok,t24236_ok,t24237_ok]
  decide +kernel
def t9597 : CertTree := (.dual 9999 [(435,p 0x2aa94940a49c9a239482c518828c2),(435,p 0x2aa94940a49c99e39482c418820c2),(434,p 0x2aa94940a49c89e31482c418820c2),(1305,p 0x2a4a52)] [])
theorem t9597_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,2,6,0,0] [] [] t9597 = true := by
  decide +kernel
def t9596 : CertTree := (.dual 10003 [(952,p 0x2aaaa520e25061e39482c418820c2),(477,p 0x2aaa64a0e21061e39482c418820c2),(1428,p 0x2a4a52)] [])
theorem t9596_ok : checkTreeNode 11 72 7 [1,4,0,3,0,6,2,0,0,0] [] [] t9596 = true := by
  decide +kernel
def t9595 : CertTree := (.dual 9 [(1,p 0x2aaaa520e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t9595_ok : checkTreeNode 11 72 7 [1,4,0,3,6,0,2,0,0,0] [] [] t9595 = true := by
  decide +kernel
def t9594 : CertTree := (.dual 16 [(2,p 0x1555529072278a520528c2944),(1,p 0x1555121071e394a),(1,p 0x1529291e294a),(4,p 0x5294)] [])
theorem t9594_ok : checkTreeNode 11 72 7 [1,4,6,3,0,0,2,0,0,0] [] [] t9594 = true := by
  decide +kernel
def t9593 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394834518828c2),(2,p 0x55554a41c89e31482c418820c2),(2,p 0x1554a42079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t9593_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,2,0,0,0] [6] [] t9593 = true := by
  decide +kernel
def t2956 : CertTree := (.branch false t9618 [(1,t9619),(2,t9620),(5,t9621),(7,t9622),(8,t9623)])
theorem t2956_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,2,0,0,5] [] [] t2956 = true := by
  dsimp only [t2956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9618_ok,t9619_ok,t9620_ok,t9621_ok,t9622_ok,t9623_ok]
  decide +kernel
def t2955 : CertTree := (.branch false t9612 [(1,t9613),(2,t9614),(5,t9615),(7,t9616),(9,t9617)])
theorem t2955_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,2,0,5,0] [] [] t2955 = true := by
  dsimp only [t2955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9612_ok,t9613_ok,t9614_ok,t9615_ok,t9616_ok,t9617_ok]
  decide +kernel
def t2954 : CertTree := (.conflictDup 3 5 6 8)
theorem t2954_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,2,5,0,0] [] [] t2954 = true := by
  decide +kernel
def t2953 : CertTree := (.conflictDup 3 5 5 7)
theorem t2953_ok : checkTreeNode 11 72 6 [1,0,0,3,4,5,2,0,0,0] [] [] t2953 = true := by
  decide +kernel
def t2952 : CertTree := (.dual 10002 [(526,p 0x2aaaa520e4c8314418818c3162882),(527,p 0x15555290722418a1cc4162882),(526,p 0x55321080a1082),(263,p 0x1525290a1082),(2369,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t2952_ok : checkTreeNode 11 72 6 [1,0,5,3,4,0,2,0,0,0] [] [] t2952 = true := by
  decide +kernel
def t2951 : CertTree := (.dual 10003 [(526,p 0x2aaaa520e4c8314418834518828c2),(527,p 0x2aaaa520e44831439882c518828c2),(526,p 0xaa64210),(2632,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t2951_ok : checkTreeNode 11 72 6 [1,5,0,3,4,0,2,0,0,0] [] [] t2951 = true := by
  decide +kernel
def t2950 : CertTree := (.dual 30 [(1,p 0x55554a41ca9062873106962882),(2,p 0x55554a41c88e62863105922082),(2,p 0xaaa52103c631438e1882),(1,p 0x2a525218c60a1082),(9,p 0x5294)] [])
theorem t2950_ok : checkTreeNode 11 72 6 [1,0,0,3,4,0,2,0,0,0] [5] [] t2950 = true := by
  decide +kernel
def t2949 : CertTree := (.branch false t9606 [(1,t9607),(4,t9608),(5,t9609),(7,t9610),(8,t9611)])
theorem t2949_ok : checkTreeNode 11 72 6 [1,0,4,3,0,0,2,0,0,5] [] [] t2949 = true := by
  dsimp only [t2949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9606_ok,t9607_ok,t9608_ok,t9609_ok,t9610_ok,t9611_ok]
  decide +kernel
def t2948 : CertTree := (.branch false t9600 [(1,t9601),(4,t9602),(5,t9603),(7,t9604),(9,t9605)])
theorem t2948_ok : checkTreeNode 11 72 6 [1,0,4,3,0,0,2,0,5,0] [] [] t2948 = true := by
  dsimp only [t2948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9600_ok,t9601_ok,t9602_ok,t9603_ok,t9604_ok,t9605_ok]
  decide +kernel
def t2947 : CertTree := (.conflictDup 2 4 6 8)
theorem t2947_ok : checkTreeNode 11 72 6 [1,0,4,3,0,0,2,5,0,0] [] [] t2947 = true := by
  decide +kernel
def t2946 : CertTree := (.conflictDup 2 4 5 7)
theorem t2946_ok : checkTreeNode 11 72 6 [1,0,4,3,0,5,2,0,0,0] [] [] t2946 = true := by
  decide +kernel
def t2945 : CertTree := (.dual 10002 [(526,p 0x2aaaa520e4c8314418818c3162882),(527,p 0x15555290722418a1cc4162882),(526,p 0x55321080a1082),(263,p 0x1525290a1082),(2369,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t2945_ok : checkTreeNode 11 72 6 [1,0,4,3,5,0,2,0,0,0] [] [] t2945 = true := by
  decide +kernel
def t2944 : CertTree := (.dual 30 [(1,p 0x2aaaa520e5511ca40c51852882942),(2,p 0xaaaa9483913c62902946),(2,p 0x1554a42079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t2944_ok : checkTreeNode 11 72 6 [1,5,4,3,0,0,2,0,0,0] [] [] t2944 = true := by
  decide +kernel
def t2943 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394818a3162882),(2,p 0x55554a41c89e314814a3122082),(2,p 0xaaa52103cd14a40e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t2943_ok : checkTreeNode 11 72 6 [1,0,4,3,0,0,2,0,0,0] [5] [] t2943 = true := by
  decide +kernel
def t2942 : CertTree := (.branch false t9593 [(2,t9594),(4,t9595),(5,t9596),(7,t9597),(8,t9598),(9,t9599)])
theorem t2942_ok : checkTreeNode 11 72 6 [1,4,0,3,0,0,2,0,0,0] [] [] t2942 = true := by
  dsimp only [t2942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9593_ok,t9594_ok,t9595_ok,t9596_ok,t9597_ok,t9598_ok,t9599_ok]
  decide +kernel
def t631 : CertTree := (.branch false t2950 [(1,t2951),(2,t2952),(5,t2953),(7,t2954),(8,t2955),(9,t2956)])
theorem t631_ok : checkTreeNode 11 72 5 [1,0,0,3,4,0,2,0,0,0] [] [] t631 = true := by
  dsimp only [t631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2950_ok,t2951_ok,t2952_ok,t2953_ok,t2954_ok,t2955_ok,t2956_ok]
  decide +kernel
def t630 : CertTree := (.branch false t2943 [(1,t2944),(4,t2945),(5,t2946),(7,t2947),(8,t2948),(9,t2949)])
theorem t630_ok : checkTreeNode 11 72 5 [1,0,4,3,0,0,2,0,0,0] [] [] t630 = true := by
  dsimp only [t630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2943_ok,t2944_ok,t2945_ok,t2946_ok,t2947_ok,t2948_ok,t2949_ok]
  decide +kernel
def t629 : CertTree := (.advance 0 2 t2942)
theorem t629_ok : checkTreeNode 11 72 5 [1,4,0,3,0,0,2,0,0,0] [] [] t629 = true := by
  dsimp only [t629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2942_ok]
  decide +kernel
end Pure11L72
