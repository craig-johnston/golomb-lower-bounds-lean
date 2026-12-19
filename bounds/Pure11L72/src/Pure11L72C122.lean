import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210134 : CertTree := (.conflictDup 1 4 7 9)
theorem t210134_ok : checkTreeNode 11 72 14 [1,9,8,3,0,4,2,13,7,5] [] [] t210134 = true := by
  decide +kernel
def t210133 : CertTree := (.conflictDup 1 3 4 6)
theorem t210133_ok : checkTreeNode 11 72 14 [1,9,8,3,13,4,2,0,7,5] [] [] t210133 = true := by
  decide +kernel
def t210132 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210132_ok : checkTreeNode 11 72 14 [1,9,8,3,0,4,2,0,7,5] [13] [] t210132 = true := by
  decide +kernel
def t188161 : CertTree := (.branch false t210132 [(4,t210133),(7,t210134)])
theorem t188161_ok : checkTreeNode 11 72 13 [1,9,8,3,0,4,2,0,7,5] [] [] t188161 = true := by
  dsimp only [t188161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210132_ok,t210133_ok,t210134_ok]
  decide +kernel
def t157586 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t157586_ok : checkTreeNode 11 72 12 [1,7,0,3,9,11,2,4,10,5] [] [] t157586 = true := by
  decide +kernel
def t157585 : CertTree := (.conflictDup 0 3 7 10)
theorem t157585_ok : checkTreeNode 11 72 12 [1,7,11,3,9,0,2,4,10,5] [] [] t157585 = true := by
  decide +kernel
def t157584 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t157584_ok : checkTreeNode 11 72 12 [1,7,0,3,9,0,2,4,10,5] [11] [] t157584 = true := by
  decide +kernel
def t157583 : CertTree := (.advance 8 10 t188161)
theorem t157583_ok : checkTreeNode 11 72 12 [1,9,8,3,0,4,2,0,7,5] [] [] t157583 = true := by
  dsimp only [t157583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188161_ok]
  decide +kernel
def t157582 : CertTree := (.conflictDup 1 3 7 9)
theorem t157582_ok : checkTreeNode 11 72 12 [1,8,10,3,0,4,2,11,7,5] [] [] t157582 = true := by
  decide +kernel
def t157581 : CertTree := (.conflictDup 1 3 3 6)
theorem t157581_ok : checkTreeNode 11 72 12 [1,8,10,3,11,4,2,0,7,5] [] [] t157581 = true := by
  decide +kernel
def t157580 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157580_ok : checkTreeNode 11 72 12 [1,8,10,3,0,4,2,0,7,5] [11] [] t157580 = true := by
  decide +kernel
def t157579 : CertTree := (.conflictDup 1 4 7 9)
theorem t157579_ok : checkTreeNode 11 72 12 [1,7,10,3,0,4,2,11,9,5] [] [] t157579 = true := by
  decide +kernel
def t157578 : CertTree := (.conflictDup 3 5 8 10)
theorem t157578_ok : checkTreeNode 11 72 12 [1,7,10,3,11,4,2,0,9,5] [] [] t157578 = true := by
  decide +kernel
def t157577 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157577_ok : checkTreeNode 11 72 12 [1,7,10,3,0,4,2,0,9,5] [11] [] t157577 = true := by
  decide +kernel
def t157576 : CertTree := (.conflictDup 0 3 5 8)
theorem t157576_ok : checkTreeNode 11 72 12 [1,7,9,3,0,4,2,11,10,5] [] [] t157576 = true := by
  decide +kernel
def t157575 : CertTree := (.conflictDup 4 6 8 10)
theorem t157575_ok : checkTreeNode 11 72 12 [1,7,9,3,11,4,2,0,10,5] [] [] t157575 = true := by
  decide +kernel
def t157574 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t157574_ok : checkTreeNode 11 72 12 [1,7,9,3,0,4,2,0,10,5] [11] [] t157574 = true := by
  decide +kernel
def t120582 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t120582_ok : checkTreeNode 11 72 11 [1,7,0,3,0,10,2,4,9,5] [] [] t120582 = true := by
  decide +kernel
def t120581 : CertTree := (.conflictDup 3 5 7 9)
theorem t120581_ok : checkTreeNode 11 72 11 [1,7,0,3,10,0,2,4,9,5] [] [] t120581 = true := by
  decide +kernel
def t120580 : CertTree := (.conflictDup 0 3 7 10)
theorem t120580_ok : checkTreeNode 11 72 11 [1,7,10,3,0,0,2,4,9,5] [] [] t120580 = true := by
  decide +kernel
def t120579 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120579_ok : checkTreeNode 11 72 11 [1,7,0,3,0,0,2,4,9,5] [10] [] t120579 = true := by
  decide +kernel
def t120578 : CertTree := (.branch false t157584 [(2,t157585),(5,t157586)])
theorem t120578_ok : checkTreeNode 11 72 11 [1,7,0,3,9,0,2,4,10,5] [] [] t120578 = true := by
  dsimp only [t120578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157584_ok,t157585_ok,t157586_ok]
  decide +kernel
def t120577 : CertTree := (.conflictDup 3 5 5 7)
theorem t120577_ok : checkTreeNode 11 72 11 [1,7,0,3,9,10,2,4,0,5] [] [] t120577 = true := by
  decide +kernel
def t120576 : CertTree := (.dual 10003 [(1429,p 0x54a4a0524e4483143188),(1428,p 0x4a52)] [])
theorem t120576_ok : checkTreeNode 11 72 11 [1,7,10,3,9,0,2,4,0,5] [] [] t120576 = true := by
  decide +kernel
def t120575 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t120575_ok : checkTreeNode 11 72 11 [1,7,0,3,9,0,2,4,0,5] [10] [] t120575 = true := by
  decide +kernel
def t120574 : CertTree := (.advance 2 4 t157583)
theorem t120574_ok : checkTreeNode 11 72 11 [1,9,8,3,0,4,2,0,7,5] [] [] t120574 = true := by
  dsimp only [t120574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157583_ok]
  decide +kernel
def t120573 : CertTree := (.conflictDup 6 8 8 10)
theorem t120573_ok : checkTreeNode 11 72 11 [1,8,0,3,0,4,2,10,7,5] [] [] t120573 = true := by
  decide +kernel
def t120572 : CertTree := (.dual 10005 [(541,p 0x15290714830a4144a083c718838c2),(270,p 0xa948389418420a2c418820c2)] [])
theorem t120572_ok : checkTreeNode 11 72 11 [1,8,0,3,10,4,2,0,7,5] [] [] t120572 = true := by
  decide +kernel
def t120571 : CertTree := (.branch false t157580 [(4,t157581),(7,t157582)])
theorem t120571_ok : checkTreeNode 11 72 11 [1,8,10,3,0,4,2,0,7,5] [] [] t120571 = true := by
  dsimp only [t120571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157580_ok,t157581_ok,t157582_ok]
  decide +kernel
def t120570 : CertTree := (.dual 10002 [(1429,p 0x2a4a0e21061e314824418820c2),(1428,p 0x10840629418c6)] [])
theorem t120570_ok : checkTreeNode 11 72 11 [1,8,0,3,0,4,2,0,7,5] [10] [] t120570 = true := by
  decide +kernel
def t120569 : CertTree := (.dual 10002 [(1111,p 0x22394824418820c2),(556,p 0x1e294824418820c2)] [])
theorem t120569_ok : checkTreeNode 11 72 11 [1,7,0,3,0,4,2,10,9,5] [] [] t120569 = true := by
  decide +kernel
def t120568 : CertTree := (.conflictDup 4 6 8 10)
theorem t120568_ok : checkTreeNode 11 72 11 [1,7,0,3,10,4,2,0,9,5] [] [] t120568 = true := by
  decide +kernel
def t120567 : CertTree := (.branch false t157577 [(4,t157578),(7,t157579)])
theorem t120567_ok : checkTreeNode 11 72 11 [1,7,10,3,0,4,2,0,9,5] [] [] t120567 = true := by
  dsimp only [t120567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157577_ok,t157578_ok,t157579_ok]
  decide +kernel
def t120566 : CertTree := (.dual 10002 [(1429,p 0x2a4a0e21061e314824418820c2),(1428,p 0x10840629418c6)] [])
theorem t120566_ok : checkTreeNode 11 72 11 [1,7,0,3,0,4,2,0,9,5] [10] [] t120566 = true := by
  decide +kernel
def t120565 : CertTree := (.branch false t157574 [(4,t157575),(7,t157576)])
theorem t120565_ok : checkTreeNode 11 72 11 [1,7,9,3,0,4,2,0,10,5] [] [] t120565 = true := by
  dsimp only [t120565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157574_ok,t157575_ok,t157576_ok]
  decide +kernel
def t120564 : CertTree := (.conflictDup 2 4 6 8)
theorem t120564_ok : checkTreeNode 11 72 11 [1,7,9,3,0,4,2,10,0,5] [] [] t120564 = true := by
  decide +kernel
def t120563 : CertTree := (.conflictDup 1 3 4 7)
theorem t120563_ok : checkTreeNode 11 72 11 [1,7,9,3,10,4,2,0,0,5] [] [] t120563 = true := by
  decide +kernel
def t120562 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t120562_ok : checkTreeNode 11 72 11 [1,7,9,3,0,4,2,0,0,5] [10] [] t120562 = true := by
  decide +kernel
def t82043 : CertTree := (.branch false t120579 [(2,t120580),(4,t120581),(5,t120582)])
theorem t82043_ok : checkTreeNode 11 72 10 [1,7,0,3,0,0,2,4,9,5] [] [] t82043 = true := by
  dsimp only [t82043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120579_ok,t120580_ok,t120581_ok,t120582_ok]
  decide +kernel
def t82042 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t82042_ok : checkTreeNode 11 72 10 [1,7,0,3,0,9,2,4,0,5] [] [] t82042 = true := by
  decide +kernel
def t82041 : CertTree := (.branch false t120575 [(2,t120576),(5,t120577),(8,t120578)])
theorem t82041_ok : checkTreeNode 11 72 10 [1,7,0,3,9,0,2,4,0,5] [] [] t82041 = true := by
  dsimp only [t82041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120575_ok,t120576_ok,t120577_ok,t120578_ok]
  decide +kernel
def t82040 : CertTree := (.dual 10003 [(417,p 0x54a4a0524e4d11ca40a51852882942),(833,p 0x1529281493913c52902946),(417,p 0xa94940949c89e2948)] [])
theorem t82040_ok : checkTreeNode 11 72 10 [1,7,9,3,0,0,2,4,0,5] [] [] t82040 = true := by
  decide +kernel
def t82039 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t82039_ok : checkTreeNode 11 72 10 [1,7,0,3,0,0,2,4,0,5] [9] [] t82039 = true := by
  decide +kernel
def t82038 : CertTree := (.conflictDup 2 4 6 8)
theorem t82038_ok : checkTreeNode 11 72 10 [1,0,8,3,0,4,2,9,7,5] [] [] t82038 = true := by
  decide +kernel
def t82037 : CertTree := (.conflictDup 3 5 8 10)
theorem t82037_ok : checkTreeNode 11 72 10 [1,0,8,3,9,4,2,0,7,5] [] [] t82037 = true := by
  decide +kernel
def t82036 : CertTree := (.advance 0 2 t120574)
theorem t82036_ok : checkTreeNode 11 72 10 [1,9,8,3,0,4,2,0,7,5] [] [] t82036 = true := by
  dsimp only [t82036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120574_ok]
  decide +kernel
def t82035 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t82035_ok : checkTreeNode 11 72 10 [1,0,8,3,0,4,2,0,7,5] [9] [] t82035 = true := by
  decide +kernel
def t82034 : CertTree := (.branch false t120570 [(2,t120571),(4,t120572),(7,t120573)])
theorem t82034_ok : checkTreeNode 11 72 10 [1,8,0,3,0,4,2,0,7,5] [] [] t82034 = true := by
  dsimp only [t82034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120570_ok,t120571_ok,t120572_ok,t120573_ok]
  decide +kernel
def t82033 : CertTree := (.branch false t120566 [(2,t120567),(4,t120568),(7,t120569)])
theorem t82033_ok : checkTreeNode 11 72 10 [1,7,0,3,0,4,2,0,9,5] [] [] t82033 = true := by
  dsimp only [t82033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120566_ok,t120567_ok,t120568_ok,t120569_ok]
  decide +kernel
def t82032 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622394824418820c2),(526,p 0x2a525025271e294824418820c2)] [])
theorem t82032_ok : checkTreeNode 11 72 10 [1,7,0,3,0,4,2,9,0,5] [] [] t82032 = true := by
  decide +kernel
def t82031 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c718838c2),(1,p 0x2a890838841818c6),(4,p 0x4a52)] [])
theorem t82031_ok : checkTreeNode 11 72 10 [1,7,0,3,9,4,2,0,0,5] [] [] t82031 = true := by
  decide +kernel
def t82030 : CertTree := (.branch false t120562 [(4,t120563),(7,t120564),(8,t120565)])
theorem t82030_ok : checkTreeNode 11 72 10 [1,7,9,3,0,4,2,0,0,5] [] [] t82030 = true := by
  dsimp only [t82030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120562_ok,t120563_ok,t120564_ok,t120565_ok]
  decide +kernel
def t82029 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t82029_ok : checkTreeNode 11 72 10 [1,7,0,3,0,4,2,0,0,5] [9] [] t82029 = true := by
  decide +kernel
def t48153 : CertTree := (.branch false t82039 [(2,t82040),(4,t82041),(5,t82042),(8,t82043)])
theorem t48153_ok : checkTreeNode 11 72 9 [1,7,0,3,0,0,2,4,0,5] [] [] t48153 = true := by
  dsimp only [t48153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82039_ok,t82040_ok,t82041_ok,t82042_ok,t82043_ok]
  decide +kernel
def t48152 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t48152_ok : checkTreeNode 11 72 9 [1,0,0,3,0,4,2,8,7,5] [] [] t48152 = true := by
  decide +kernel
def t48151 : CertTree := (.conflictDup 4 6 8 10)
theorem t48151_ok : checkTreeNode 11 72 9 [1,0,0,3,8,4,2,0,7,5] [] [] t48151 = true := by
  decide +kernel
def t48150 : CertTree := (.branch false t82035 [(1,t82036),(4,t82037),(7,t82038)])
theorem t48150_ok : checkTreeNode 11 72 9 [1,0,8,3,0,4,2,0,7,5] [] [] t48150 = true := by
  dsimp only [t48150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82035_ok,t82036_ok,t82037_ok,t82038_ok]
  decide +kernel
def t48149 : CertTree := (.advance 0 2 t82034)
theorem t48149_ok : checkTreeNode 11 72 9 [1,8,0,3,0,4,2,0,7,5] [] [] t48149 = true := by
  dsimp only [t48149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82034_ok]
  decide +kernel
def t48148 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t48148_ok : checkTreeNode 11 72 9 [1,0,0,3,0,4,2,0,7,5] [8] [] t48148 = true := by
  decide +kernel
def t48147 : CertTree := (.branch false t82029 [(2,t82030),(4,t82031),(7,t82032),(8,t82033)])
theorem t48147_ok : checkTreeNode 11 72 9 [1,7,0,3,0,4,2,0,0,5] [] [] t48147 = true := by
  dsimp only [t48147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82029_ok,t82030_ok,t82031_ok,t82032_ok,t82033_ok]
  decide +kernel
def t24259 : CertTree := (.dual 2 [(1,p 0xf2c529048a1082)] [])
theorem t24259_ok : checkTreeNode 11 72 8 [1,0,0,3,0,0,2,4,7,5] [] [] t24259 = true := by
  decide +kernel
def t24258 : CertTree := (.dual 10002 [(313,p 0xa94940a49c524c4482907922082),(937,p 0xa94940a49c524c4472904922082),(1250,p 0x38a1082)] [])
theorem t24258_ok : checkTreeNode 11 72 8 [1,0,0,3,0,7,2,4,0,5] [] [] t24258 = true := by
  decide +kernel
def t24257 : CertTree := (.dual 10001 [(1000,p 0xa94940a49c99062883105962882),(333,p 0xa92940949c48a1082),(334,p 0xa92940949c38a1082),(333,p 0x25290a1082)] [])
theorem t24257_ok : checkTreeNode 11 72 8 [1,0,0,3,7,0,2,4,0,5] [] [] t24257 = true := by
  decide +kernel
def t24256 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t24256_ok : checkTreeNode 11 72 8 [1,0,7,3,0,0,2,4,0,5] [] [] t24256 = true := by
  decide +kernel
def t24255 : CertTree := (.advance 0 2 t48153)
theorem t24255_ok : checkTreeNode 11 72 8 [1,7,0,3,0,0,2,4,0,5] [] [] t24255 = true := by
  dsimp only [t24255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48153_ok]
  decide +kernel
def t24254 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t24254_ok : checkTreeNode 11 72 8 [1,0,0,3,0,0,2,4,0,5] [7] [] t24254 = true := by
  decide +kernel
def t24253 : CertTree := (.branch false t48148 [(1,t48149),(2,t48150),(4,t48151),(7,t48152)])
theorem t24253_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,2,0,7,5] [] [] t24253 = true := by
  dsimp only [t24253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48148_ok,t48149_ok,t48150_ok,t48151_ok,t48152_ok]
  decide +kernel
def t24252 : CertTree := (.dual 10002 [(313,p 0xa94940a49c524c4482907922082),(937,p 0xa94940a49c524c4472904922082),(1250,p 0x38a1082)] [])
theorem t24252_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,2,7,0,5] [] [] t24252 = true := by
  decide +kernel
def t24251 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t24251_ok : checkTreeNode 11 72 8 [1,0,0,3,7,4,2,0,0,5] [] [] t24251 = true := by
  decide +kernel
def t24250 : CertTree := (.dual 25 [(1,p 0xaaa520e29061e39481ca3122082),(1,p 0xaaa520e29061e394818a3122082),(1,p 0xaaa4a0e25061e394818a3122082),(3,p 0x25290a1082)] [])
theorem t24250_ok : checkTreeNode 11 72 8 [1,0,7,3,0,4,2,0,0,5] [] [] t24250 = true := by
  decide +kernel
def t24249 : CertTree := (.advance 0 2 t48147)
theorem t24249_ok : checkTreeNode 11 72 8 [1,7,0,3,0,4,2,0,0,5] [] [] t24249 = true := by
  dsimp only [t24249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48147_ok]
  decide +kernel
def t24248 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t24248_ok : checkTreeNode 11 72 8 [1,0,0,3,0,4,2,0,0,5] [7] [] t24248 = true := by
  decide +kernel
def t9625 : CertTree := (.branch false t24254 [(1,t24255),(2,t24256),(4,t24257),(5,t24258),(8,t24259)])
theorem t9625_ok : checkTreeNode 11 72 7 [1,0,0,3,0,0,2,4,0,5] [] [] t9625 = true := by
  dsimp only [t9625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24254_ok,t24255_ok,t24256_ok,t24257_ok,t24258_ok,t24259_ok]
  decide +kernel
def t9624 : CertTree := (.branch false t24248 [(1,t24249),(2,t24250),(4,t24251),(7,t24252),(8,t24253)])
theorem t9624_ok : checkTreeNode 11 72 7 [1,0,0,3,0,4,2,0,0,5] [] [] t9624 = true := by
  dsimp only [t9624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24248_ok,t24249_ok,t24250_ok,t24251_ok,t24252_ok,t24253_ok]
  decide +kernel
def t2970 : CertTree := (.advance 6 8 t9625)
theorem t2970_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,2,4,0,5] [] [] t2970 = true := by
  dsimp only [t2970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9625_ok]
  decide +kernel
def t2969 : CertTree := (.dual 10000 [(111,p 0x2a5292294814a3934472905922082),(333,p 0x2a5292294814a3933c62905922082),(667,p 0x2a5292294814a3913c62905922082),(333,p 0x2a5292294814a39134529048a1082),(778,p 0x2a5292294814a38d2c529048a1082),(556,p 0xa94a48d14a50a1082)] [])
theorem t2969_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,2,4,5,0] [] [] t2969 = true := by
  decide +kernel
def t2968 : CertTree := (.dual 8 [(1,p 0x2aa94940a49c4a4c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t2968_ok : checkTreeNode 11 72 6 [1,0,0,3,0,5,2,4,0,0] [] [] t2968 = true := by
  decide +kernel
def t2967 : CertTree := (.dual 10002 [(870,p 0x2aa94940a49c99062883106962882),(144,p 0x2aa94940949c68c62863105962882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t2967_ok : checkTreeNode 11 72 6 [1,0,0,3,5,0,2,4,0,0] [] [] t2967 = true := by
  decide +kernel
def t2966 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c89e314818a3122082),(834,p 0x2aa94940949c89a314814a3122082),(416,p 0xaa64a50)] [])
theorem t2966_ok : checkTreeNode 11 72 6 [1,0,5,3,0,0,2,4,0,0] [] [] t2966 = true := by
  decide +kernel
def t2965 : CertTree := (.conflictDup 0 2 6 8)
theorem t2965_ok : checkTreeNode 11 72 6 [1,5,0,3,0,0,2,4,0,0] [] [] t2965 = true := by
  decide +kernel
def t2964 : CertTree := (.dual 30 [(1,p 0x55529281493954472906962882),(2,p 0x55529281493913c62905922082),(2,p 0x2aa94940f34529038e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t2964_ok : checkTreeNode 11 72 6 [1,0,0,3,0,0,2,4,0,0] [5] [] t2964 = true := by
  decide +kernel
def t2963 : CertTree := (.advance 5 7 t9624)
theorem t2963_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,2,0,0,5] [] [] t2963 = true := by
  dsimp only [t2963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9624_ok]
  decide +kernel
def t2962 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c72906922082),(1,p 0x294a0a1082)] [])
theorem t2962_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,2,0,5,0] [] [] t2962 = true := by
  decide +kernel
def t2961 : CertTree := (.dual 8 [(1,p 0x2aa94940a49c4a4c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t2961_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,2,5,0,0] [] [] t2961 = true := by
  decide +kernel
def t2960 : CertTree := (.dual 30 [(1,p 0x1555529071483084146962882),(2,p 0xaaaa9483884185922082),(2,p 0x1554a42038e1882),(1,p 0x1529290a1082),(9,p 0x5294)] [])
theorem t2960_ok : checkTreeNode 11 72 6 [1,0,0,3,5,4,2,0,0,0] [] [] t2960 = true := by
  decide +kernel
def t2959 : CertTree := (.dual 8 [(1,p 0x2aaaa520e25061e394818a3122082),(1,p 0x1525290a1082)] [])
theorem t2959_ok : checkTreeNode 11 72 6 [1,0,5,3,0,4,2,0,0,0] [] [] t2959 = true := by
  decide +kernel
def t2958 : CertTree := (.conflictDup 0 2 5 7)
theorem t2958_ok : checkTreeNode 11 72 6 [1,5,0,3,0,4,2,0,0,0] [] [] t2958 = true := by
  decide +kernel
def t2957 : CertTree := (.dual 30 [(1,p 0x55554a41c520c4472906962882),(2,p 0x55554a41c420c3c62905922082),(2,p 0xaaa521034529038e1882),(1,p 0x2a525214a50a1082),(9,p 0x5294)] [])
theorem t2957_ok : checkTreeNode 11 72 6 [1,0,0,3,0,4,2,0,0,0] [5] [] t2957 = true := by
  decide +kernel
def t633 : CertTree := (.branch false t2964 [(1,t2965),(2,t2966),(4,t2967),(5,t2968),(8,t2969),(9,t2970)])
theorem t633_ok : checkTreeNode 11 72 5 [1,0,0,3,0,0,2,4,0,0] [] [] t633 = true := by
  dsimp only [t633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2964_ok,t2965_ok,t2966_ok,t2967_ok,t2968_ok,t2969_ok,t2970_ok]
  decide +kernel
def t632 : CertTree := (.branch false t2957 [(1,t2958),(2,t2959),(4,t2960),(7,t2961),(8,t2962),(9,t2963)])
theorem t632_ok : checkTreeNode 11 72 5 [1,0,0,3,0,4,2,0,0,0] [] [] t632 = true := by
  dsimp only [t632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2957_ok,t2958_ok,t2959_ok,t2960_ok,t2961_ok,t2962_ok,t2963_ok]
  decide +kernel
end Pure11L72
