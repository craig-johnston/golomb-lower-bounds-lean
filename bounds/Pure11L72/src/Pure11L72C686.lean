import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210517 : CertTree := (.conflictDup 4 6 6 9)
theorem t210517_ok : checkTreeNode 11 72 14 [1,3,0,5,6,13,10,2,7,8] [] [] t210517 = true := by
  decide +kernel
def t210516 : CertTree := (.conflictDup 0 3 7 10)
theorem t210516_ok : checkTreeNode 11 72 14 [1,3,13,5,6,0,10,2,7,8] [] [] t210516 = true := by
  decide +kernel
def t210515 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t210515_ok : checkTreeNode 11 72 14 [1,3,0,5,6,0,10,2,7,8] [13] [] t210515 = true := by
  decide +kernel
def t210359 : CertTree := (.conflictDup 4 6 6 8)
theorem t210359_ok : checkTreeNode 11 72 14 [1,4,0,11,7,8,2,13,6,3] [12] [] t210359 = true := by
  decide +kernel
def t210358 : CertTree := (.conflictDup 1 3 4 7)
theorem t210358_ok : checkTreeNode 11 72 14 [1,4,13,11,7,8,2,0,6,3] [12] [] t210358 = true := by
  decide +kernel
def t210357 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210357_ok : checkTreeNode 11 72 14 [1,4,0,11,7,8,2,0,6,3] [13,12] [] t210357 = true := by
  decide +kernel
def t210356 : CertTree := (.conflictDup 4 7 7 9)
theorem t210356_ok : checkTreeNode 11 72 14 [1,4,0,8,7,10,2,13,6,3] [11] [] t210356 = true := by
  decide +kernel
def t210355 : CertTree := (.conflictDup 1 3 4 6)
theorem t210355_ok : checkTreeNode 11 72 14 [1,4,13,8,7,10,2,0,6,3] [11] [] t210355 = true := by
  decide +kernel
def t210354 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210354_ok : checkTreeNode 11 72 14 [1,4,0,8,7,10,2,0,6,3] [13,11] [] t210354 = true := by
  decide +kernel
def t210353 : CertTree := (.conflictDup 4 6 7 9)
theorem t210353_ok : checkTreeNode 11 72 14 [1,4,0,7,11,8,2,13,6,3] [12] [] t210353 = true := by
  decide +kernel
def t210352 : CertTree := (.conflictDup 0 3 3 5)
theorem t210352_ok : checkTreeNode 11 72 14 [1,4,13,7,11,8,2,0,6,3] [12] [] t210352 = true := by
  decide +kernel
def t210351 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t210351_ok : checkTreeNode 11 72 14 [1,4,0,7,11,8,2,0,6,3] [13,12] [] t210351 = true := by
  decide +kernel
def t210350 : CertTree := (.conflictDup 1 4 7 10)
theorem t210350_ok : checkTreeNode 11 72 14 [1,4,11,7,0,8,2,13,6,3] [12] [] t210350 = true := by
  decide +kernel
def t210349 : CertTree := (.conflictDup 0 4 4 7)
theorem t210349_ok : checkTreeNode 11 72 14 [1,4,11,7,13,8,2,0,6,3] [12] [] t210349 = true := by
  decide +kernel
def t210348 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t210348_ok : checkTreeNode 11 72 14 [1,4,11,7,0,8,2,0,6,3] [13,12] [] t210348 = true := by
  decide +kernel
def t210347 : CertTree := (.conflictDup 0 4 7 10)
theorem t210347_ok : checkTreeNode 11 72 14 [1,4,7,10,8,0,2,13,6,3] [] [] t210347 = true := by
  decide +kernel
def t210346 : CertTree := (.conflictDup 1 4 4 6)
theorem t210346_ok : checkTreeNode 11 72 14 [1,4,7,10,8,13,2,0,6,3] [] [] t210346 = true := by
  decide +kernel
def t210345 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t210345_ok : checkTreeNode 11 72 14 [1,4,7,10,8,0,2,0,6,3] [13] [] t210345 = true := by
  decide +kernel
def t210344 : CertTree := (.conflictDup 1 4 7 9)
theorem t210344_ok : checkTreeNode 11 72 14 [1,4,7,8,10,0,2,13,6,3] [] [] t210344 = true := by
  decide +kernel
def t210343 : CertTree := (.conflictDup 2 4 5 7)
theorem t210343_ok : checkTreeNode 11 72 14 [1,4,7,8,10,13,2,0,6,3] [] [] t210343 = true := by
  decide +kernel
def t210342 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t210342_ok : checkTreeNode 11 72 14 [1,4,7,8,10,0,2,0,6,3] [13] [] t210342 = true := by
  decide +kernel
def t188983 : CertTree := (.conflictDup 5 7 7 10)
theorem t188983_ok : checkTreeNode 11 72 13 [1,3,0,5,10,12,6,2,9,7] [] [] t188983 = true := by
  decide +kernel
def t188982 : CertTree := (.conflictDup 0 3 8 10)
theorem t188982_ok : checkTreeNode 11 72 13 [1,3,12,5,10,0,6,2,9,7] [] [] t188982 = true := by
  decide +kernel
def t188981 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188981_ok : checkTreeNode 11 72 13 [1,3,0,5,10,0,6,2,9,7] [12] [] t188981 = true := by
  decide +kernel
def t188980 : CertTree := (.branch false t210515 [(2,t210516),(5,t210517)])
theorem t188980_ok : checkTreeNode 11 72 13 [1,3,0,5,6,0,10,2,7,8] [] [] t188980 = true := by
  dsimp only [t188980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210515_ok,t210516_ok,t210517_ok]
  decide +kernel
def t188979 : CertTree := (.conflictDup 3 6 6 9)
theorem t188979_ok : checkTreeNode 11 72 13 [1,3,0,5,6,10,12,2,7,8] [] [] t188979 = true := by
  decide +kernel
def t188978 : CertTree := (.conflictDup 1 3 8 10)
theorem t188978_ok : checkTreeNode 11 72 13 [1,3,12,5,6,10,0,2,7,8] [] [] t188978 = true := by
  decide +kernel
def t188977 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t188977_ok : checkTreeNode 11 72 13 [1,3,0,5,6,10,0,2,7,8] [12] [] t188977 = true := by
  decide +kernel
def t188680 : CertTree := (.conflictDup 5 7 7 9)
theorem t188680_ok : checkTreeNode 11 72 13 [1,4,0,11,7,12,2,8,6,3] [] [] t188680 = true := by
  decide +kernel
def t188679 : CertTree := (.conflictDup 0 3 7 10)
theorem t188679_ok : checkTreeNode 11 72 13 [1,4,12,11,7,0,2,8,6,3] [] [] t188679 = true := by
  decide +kernel
def t188678 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188678_ok : checkTreeNode 11 72 13 [1,4,0,11,7,0,2,8,6,3] [12] [] t188678 = true := by
  decide +kernel
def t188677 : CertTree := (.conflictDup 3 5 7 9)
theorem t188677_ok : checkTreeNode 11 72 13 [1,4,0,11,7,8,2,12,6,3] [] [] t188677 = true := by
  decide +kernel
def t188676 : CertTree := (.conflictDup 0 3 4 7)
theorem t188676_ok : checkTreeNode 11 72 13 [1,4,12,11,7,8,2,0,6,3] [] [] t188676 = true := by
  decide +kernel
def t188675 : CertTree := (.branch false t210357 [(2,t210358),(7,t210359)])
theorem t188675_ok : checkTreeNode 11 72 13 [1,4,0,11,7,8,2,0,6,3] [12] [] t188675 = true := by
  dsimp only [t188675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210357_ok,t210358_ok,t210359_ok]
  decide +kernel
def t188674 : CertTree := (.branch false t210354 [(2,t210355),(7,t210356)])
theorem t188674_ok : checkTreeNode 11 72 13 [1,4,0,8,7,10,2,0,6,3] [11] [] t188674 = true := by
  dsimp only [t188674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210354_ok,t210355_ok,t210356_ok]
  decide +kernel
def t188673 : CertTree := (.conflictDup 3 5 6 10)
theorem t188673_ok : checkTreeNode 11 72 13 [1,4,0,7,12,11,2,8,6,3] [] [] t188673 = true := by
  decide +kernel
def t188672 : CertTree := (.conflictDup 0 3 7 10)
theorem t188672_ok : checkTreeNode 11 72 13 [1,4,12,7,0,11,2,8,6,3] [] [] t188672 = true := by
  decide +kernel
def t188671 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188671_ok : checkTreeNode 11 72 13 [1,4,0,7,0,11,2,8,6,3] [12] [] t188671 = true := by
  decide +kernel
def t188670 : CertTree := (.conflictDup 5 7 7 9)
theorem t188670_ok : checkTreeNode 11 72 13 [1,4,0,7,11,12,2,8,6,3] [] [] t188670 = true := by
  decide +kernel
def t188669 : CertTree := (.conflictDup 0 3 7 10)
theorem t188669_ok : checkTreeNode 11 72 13 [1,4,12,7,11,0,2,8,6,3] [] [] t188669 = true := by
  decide +kernel
def t188668 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t188668_ok : checkTreeNode 11 72 13 [1,4,0,7,11,0,2,8,6,3] [12] [] t188668 = true := by
  decide +kernel
def t188667 : CertTree := (.conflictDup 4 6 7 10)
theorem t188667_ok : checkTreeNode 11 72 13 [1,4,0,7,12,8,2,11,6,3] [] [] t188667 = true := by
  decide +kernel
def t188666 : CertTree := (.conflictDup 0 3 7 9)
theorem t188666_ok : checkTreeNode 11 72 13 [1,4,12,7,0,8,2,11,6,3] [] [] t188666 = true := by
  decide +kernel
def t188665 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t188665_ok : checkTreeNode 11 72 13 [1,4,0,7,0,8,2,11,6,3] [12] [] t188665 = true := by
  decide +kernel
def t188664 : CertTree := (.conflictDup 4 7 7 10)
theorem t188664_ok : checkTreeNode 11 72 13 [1,4,0,7,11,8,2,12,6,3] [] [] t188664 = true := by
  decide +kernel
def t188663 : CertTree := (.conflictDup 2 4 4 6)
theorem t188663_ok : checkTreeNode 11 72 13 [1,4,12,7,11,8,2,0,6,3] [] [] t188663 = true := by
  decide +kernel
def t188662 : CertTree := (.branch false t210351 [(2,t210352),(7,t210353)])
theorem t188662_ok : checkTreeNode 11 72 13 [1,4,0,7,11,8,2,0,6,3] [12] [] t188662 = true := by
  dsimp only [t188662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210351_ok,t210352_ok,t210353_ok]
  decide +kernel
def t188661 : CertTree := (.conflictDup 2 4 7 9)
theorem t188661_ok : checkTreeNode 11 72 13 [1,4,11,7,0,8,2,12,6,3] [] [] t188661 = true := by
  decide +kernel
def t188660 : CertTree := (.conflictDup 1 4 4 7)
theorem t188660_ok : checkTreeNode 11 72 13 [1,4,11,7,12,8,2,0,6,3] [] [] t188660 = true := by
  decide +kernel
def t188659 : CertTree := (.branch false t210348 [(4,t210349),(7,t210350)])
theorem t188659_ok : checkTreeNode 11 72 13 [1,4,11,7,0,8,2,0,6,3] [12] [] t188659 = true := by
  dsimp only [t188659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210348_ok,t210349_ok,t210350_ok]
  decide +kernel
def t188658 : CertTree := (.branch false t210345 [(5,t210346),(7,t210347)])
theorem t188658_ok : checkTreeNode 11 72 13 [1,4,7,10,8,0,2,0,6,3] [] [] t188658 = true := by
  dsimp only [t188658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210345_ok,t210346_ok,t210347_ok]
  decide +kernel
def t188657 : CertTree := (.branch false t210342 [(5,t210343),(7,t210344)])
theorem t188657_ok : checkTreeNode 11 72 13 [1,4,7,8,10,0,2,0,6,3] [] [] t188657 = true := by
  dsimp only [t188657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210342_ok,t210343_ok,t210344_ok]
  decide +kernel
def t158658 : CertTree := (.branch false t188981 [(2,t188982),(5,t188983)])
theorem t158658_ok : checkTreeNode 11 72 12 [1,3,0,5,10,0,6,2,9,7] [] [] t158658 = true := by
  dsimp only [t158658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188981_ok,t188982_ok,t188983_ok]
  decide +kernel
def t158657 : CertTree := (.conflictDup 5 7 8 10)
theorem t158657_ok : checkTreeNode 11 72 12 [1,3,0,5,9,11,6,2,10,7] [] [] t158657 = true := by
  decide +kernel
def t158656 : CertTree := (.conflictDup 1 4 7 10)
theorem t158656_ok : checkTreeNode 11 72 12 [1,3,11,5,9,0,6,2,10,7] [] [] t158656 = true := by
  decide +kernel
def t158655 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t158655_ok : checkTreeNode 11 72 12 [1,3,0,5,9,0,6,2,10,7] [11] [] t158655 = true := by
  decide +kernel
def t158654 : CertTree := (.advance 6 8 t188980)
theorem t158654_ok : checkTreeNode 11 72 12 [1,3,0,5,6,0,10,2,7,8] [] [] t158654 = true := by
  dsimp only [t158654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188980_ok]
  decide +kernel
def t158653 : CertTree := (.branch false t188977 [(2,t188978),(6,t188979)])
theorem t158653_ok : checkTreeNode 11 72 12 [1,3,0,5,6,10,0,2,7,8] [] [] t158653 = true := by
  dsimp only [t158653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188977_ok,t188978_ok,t188979_ok]
  decide +kernel
def t158267 : CertTree := (.dual 10000 [(769,p 0xb24318818c2),(2308,p 0xb1c318818c2)] [])
theorem t158267_ok : checkTreeNode 11 72 12 [1,4,0,0,7,11,2,8,6,3] [] [] t158267 = true := by
  decide +kernel
def t158266 : CertTree := (.branch false t188678 [(2,t188679),(5,t188680)])
theorem t158266_ok : checkTreeNode 11 72 12 [1,4,0,11,7,0,2,8,6,3] [] [] t158266 = true := by
  dsimp only [t158266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188678_ok,t188679_ok,t188680_ok]
  decide +kernel
def t158265 : CertTree := (.conflictDup 0 3 6 9)
theorem t158265_ok : checkTreeNode 11 72 12 [1,4,11,0,7,0,2,8,6,3] [] [] t158265 = true := by
  decide +kernel
def t158264 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t158264_ok : checkTreeNode 11 72 12 [1,4,0,0,7,0,2,8,6,3] [11] [] t158264 = true := by
  decide +kernel
def t158263 : CertTree := (.conflictDup 4 7 7 9)
theorem t158263_ok : checkTreeNode 11 72 12 [1,4,0,0,7,8,2,11,6,3] [] [] t158263 = true := by
  decide +kernel
def t158262 : CertTree := (.branch false t188675 [(2,t188676),(7,t188677)])
theorem t158262_ok : checkTreeNode 11 72 12 [1,4,0,11,7,8,2,0,6,3] [] [] t158262 = true := by
  dsimp only [t158262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188675_ok,t188676_ok,t188677_ok]
  decide +kernel
def t158261 : CertTree := (.conflictDup 1 3 4 6)
theorem t158261_ok : checkTreeNode 11 72 12 [1,4,11,0,7,8,2,0,6,3] [] [] t158261 = true := by
  decide +kernel
def t158260 : CertTree := (.dual 10000 [(769,p 0x15290710830b24318818c2),(2308,p 0x890838b1c318818c2)] [])
theorem t158260_ok : checkTreeNode 11 72 12 [1,4,0,0,7,8,2,0,6,3] [11] [] t158260 = true := by
  decide +kernel
def t158259 : CertTree := (.conflictDup 4 6 6 9)
theorem t158259_ok : checkTreeNode 11 72 12 [1,4,0,8,7,11,2,10,6,3] [] [] t158259 = true := by
  decide +kernel
def t158258 : CertTree := (.conflictDup 2 4 7 10)
theorem t158258_ok : checkTreeNode 11 72 12 [1,4,11,8,7,0,2,10,6,3] [] [] t158258 = true := by
  decide +kernel
def t158257 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t158257_ok : checkTreeNode 11 72 12 [1,4,0,8,7,0,2,10,6,3] [11] [] t158257 = true := by
  decide +kernel
def t158256 : CertTree := (.conflictDup 4 6 7 9)
theorem t158256_ok : checkTreeNode 11 72 12 [1,4,0,8,7,10,2,11,6,3] [] [] t158256 = true := by
  decide +kernel
def t158255 : CertTree := (.conflictDup 2 4 4 7)
theorem t158255_ok : checkTreeNode 11 72 12 [1,4,11,8,7,10,2,0,6,3] [] [] t158255 = true := by
  decide +kernel
def t158254 : CertTree := (.advance 5 7 t188674)
theorem t158254_ok : checkTreeNode 11 72 12 [1,4,0,8,7,10,2,0,6,3] [11] [] t158254 = true := by
  dsimp only [t158254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188674_ok]
  decide +kernel
def t158253 : CertTree := (.conflictDup 3 5 7 9)
theorem t158253_ok : checkTreeNode 11 72 12 [1,4,8,10,7,0,2,11,6,3] [] [] t158253 = true := by
  decide +kernel
def t158252 : CertTree := (.conflictDup 0 3 5 7)
theorem t158252_ok : checkTreeNode 11 72 12 [1,4,8,10,7,11,2,0,6,3] [] [] t158252 = true := by
  decide +kernel
def t158251 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t158251_ok : checkTreeNode 11 72 12 [1,4,8,10,7,0,2,0,6,3] [11] [] t158251 = true := by
  decide +kernel
def t158250 : CertTree := (.branch false t188671 [(2,t188672),(4,t188673)])
theorem t158250_ok : checkTreeNode 11 72 12 [1,4,0,7,0,11,2,8,6,3] [] [] t158250 = true := by
  dsimp only [t158250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188671_ok,t188672_ok,t188673_ok]
  decide +kernel
def t158249 : CertTree := (.branch false t188668 [(2,t188669),(5,t188670)])
theorem t158249_ok : checkTreeNode 11 72 12 [1,4,0,7,11,0,2,8,6,3] [] [] t158249 = true := by
  dsimp only [t158249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188668_ok,t188669_ok,t188670_ok]
  decide +kernel
def t158248 : CertTree := (.conflictDup 0 3 6 9)
theorem t158248_ok : checkTreeNode 11 72 12 [1,4,11,7,0,0,2,8,6,3] [] [] t158248 = true := by
  decide +kernel
def t158247 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t158247_ok : checkTreeNode 11 72 12 [1,4,0,7,0,0,2,8,6,3] [11] [] t158247 = true := by
  decide +kernel
def t158246 : CertTree := (.branch false t188665 [(2,t188666),(4,t188667)])
theorem t158246_ok : checkTreeNode 11 72 12 [1,4,0,7,0,8,2,11,6,3] [] [] t158246 = true := by
  dsimp only [t158246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188665_ok,t188666_ok,t188667_ok]
  decide +kernel
def t158245 : CertTree := (.branch false t188662 [(2,t188663),(7,t188664)])
theorem t158245_ok : checkTreeNode 11 72 12 [1,4,0,7,11,8,2,0,6,3] [] [] t158245 = true := by
  dsimp only [t158245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188662_ok,t188663_ok,t188664_ok]
  decide +kernel
def t158244 : CertTree := (.branch false t188659 [(4,t188660),(7,t188661)])
theorem t158244_ok : checkTreeNode 11 72 12 [1,4,11,7,0,8,2,0,6,3] [] [] t158244 = true := by
  dsimp only [t158244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188659_ok,t188660_ok,t188661_ok]
  decide +kernel
def t158243 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t158243_ok : checkTreeNode 11 72 12 [1,4,0,7,0,8,2,0,6,3] [11] [] t158243 = true := by
  decide +kernel
def t158242 : CertTree := (.conflictDup 4 6 7 10)
theorem t158242_ok : checkTreeNode 11 72 12 [1,4,0,7,8,11,2,10,6,3] [] [] t158242 = true := by
  decide +kernel
def t158241 : CertTree := (.conflictDup 0 3 7 9)
theorem t158241_ok : checkTreeNode 11 72 12 [1,4,11,7,8,0,2,10,6,3] [] [] t158241 = true := by
  decide +kernel
def t158240 : CertTree := (.dual 6 [(1,p 0x447314318824418820c2)] [])
theorem t158240_ok : checkTreeNode 11 72 12 [1,4,0,7,8,0,2,10,6,3] [11] [] t158240 = true := by
  decide +kernel
def t158239 : CertTree := (.conflictDup 4 7 7 10)
theorem t158239_ok : checkTreeNode 11 72 12 [1,4,0,7,8,10,2,11,6,3] [] [] t158239 = true := by
  decide +kernel
def t158238 : CertTree := (.conflictDup 2 4 4 6)
theorem t158238_ok : checkTreeNode 11 72 12 [1,4,11,7,8,10,2,0,6,3] [] [] t158238 = true := by
  decide +kernel
def t158237 : CertTree := (.dual 7 [(1,p 0x54a41c420c2c418820c2)] [])
theorem t158237_ok : checkTreeNode 11 72 12 [1,4,0,7,8,10,2,0,6,3] [11] [] t158237 = true := by
  decide +kernel
def t158236 : CertTree := (.conflictDup 0 4 7 10)
theorem t158236_ok : checkTreeNode 11 72 12 [1,4,8,7,10,0,2,11,6,3] [] [] t158236 = true := by
  decide +kernel
def t158235 : CertTree := (.conflictDup 0 3 5 7)
theorem t158235_ok : checkTreeNode 11 72 12 [1,4,8,7,10,11,2,0,6,3] [] [] t158235 = true := by
  decide +kernel
def t158234 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t158234_ok : checkTreeNode 11 72 12 [1,4,8,7,10,0,2,0,6,3] [11] [] t158234 = true := by
  decide +kernel
def t158233 : CertTree := (.advance 0 3 t188658)
theorem t158233_ok : checkTreeNode 11 72 12 [1,4,7,10,8,0,2,0,6,3] [] [] t158233 = true := by
  dsimp only [t158233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188658_ok]
  decide +kernel
def t158232 : CertTree := (.advance 0 3 t188657)
theorem t158232_ok : checkTreeNode 11 72 12 [1,4,7,8,10,0,2,0,6,3] [] [] t158232 = true := by
  dsimp only [t158232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188657_ok]
  decide +kernel
def t121757 : CertTree := (.conflictDup 5 7 8 10)
theorem t121757_ok : checkTreeNode 11 72 11 [1,3,0,5,0,10,6,2,9,7] [] [] t121757 = true := by
  decide +kernel
def t121756 : CertTree := (.advance 7 9 t158658)
theorem t121756_ok : checkTreeNode 11 72 11 [1,3,0,5,10,0,6,2,9,7] [] [] t121756 = true := by
  dsimp only [t121756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158658_ok]
  decide +kernel
def t121755 : CertTree := (.conflictDup 1 4 7 10)
theorem t121755_ok : checkTreeNode 11 72 11 [1,3,10,5,0,0,6,2,9,7] [] [] t121755 = true := by
  decide +kernel
def t121754 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t121754_ok : checkTreeNode 11 72 11 [1,3,0,5,0,0,6,2,9,7] [10] [] t121754 = true := by
  decide +kernel
def t121753 : CertTree := (.branch false t158655 [(2,t158656),(5,t158657)])
theorem t121753_ok : checkTreeNode 11 72 11 [1,3,0,5,9,0,6,2,10,7] [] [] t121753 = true := by
  dsimp only [t121753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158655_ok,t158656_ok,t158657_ok]
  decide +kernel
def t121752 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c2c518820c2),(666,p 0x54a4a0524e2c418820c2),(1334,p 0x4a52)] [])
theorem t121752_ok : checkTreeNode 11 72 11 [1,3,0,5,9,10,6,2,0,7] [] [] t121752 = true := by
  decide +kernel
def t121751 : CertTree := (.conflictDup 0 3 3 5)
theorem t121751_ok : checkTreeNode 11 72 11 [1,3,10,5,9,0,6,2,0,7] [] [] t121751 = true := by
  decide +kernel
def t121750 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t121750_ok : checkTreeNode 11 72 11 [1,3,0,5,9,0,6,2,0,7] [10] [] t121750 = true := by
  decide +kernel
def t121749 : CertTree := (.conflictDup 5 7 8 10)
theorem t121749_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,10,2,9,7] [] [] t121749 = true := by
  decide +kernel
def t121748 : CertTree := (.conflictDup 1 4 7 10)
theorem t121748_ok : checkTreeNode 11 72 11 [1,3,10,5,8,6,0,2,9,7] [] [] t121748 = true := by
  decide +kernel
def t121747 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t121747_ok : checkTreeNode 11 72 11 [1,3,0,5,8,6,0,2,9,7] [10] [] t121747 = true := by
  decide +kernel
def t121746 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t121746_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,10,2,7,8] [] [] t121746 = true := by
  decide +kernel
def t121745 : CertTree := (.conflictDup 3 5 8 10)
theorem t121745_ok : checkTreeNode 11 72 11 [1,3,0,5,10,6,0,2,7,8] [] [] t121745 = true := by
  decide +kernel
def t121744 : CertTree := (.conflictDup 2 4 8 10)
theorem t121744_ok : checkTreeNode 11 72 11 [1,3,10,5,0,6,0,2,7,8] [] [] t121744 = true := by
  decide +kernel
def t121743 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121743_ok : checkTreeNode 11 72 11 [1,3,0,5,0,6,0,2,7,8] [10] [] t121743 = true := by
  decide +kernel
def t121742 : CertTree := (.conflictDup 3 5 6 8)
theorem t121742_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,10,2,9,8] [] [] t121742 = true := by
  decide +kernel
def t121741 : CertTree := (.conflictDup 0 4 7 10)
theorem t121741_ok : checkTreeNode 11 72 11 [1,3,10,5,7,6,0,2,9,8] [] [] t121741 = true := by
  decide +kernel
def t121740 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t121740_ok : checkTreeNode 11 72 11 [1,3,0,5,7,6,0,2,9,8] [10] [] t121740 = true := by
  decide +kernel
def t121739 : CertTree := (.advance 3 5 t158654)
theorem t121739_ok : checkTreeNode 11 72 11 [1,3,0,5,6,0,10,2,7,8] [] [] t121739 = true := by
  dsimp only [t121739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158654_ok]
  decide +kernel
def t121738 : CertTree := (.advance 3 5 t158653)
theorem t121738_ok : checkTreeNode 11 72 11 [1,3,0,5,6,10,0,2,7,8] [] [] t121738 = true := by
  dsimp only [t121738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158653_ok]
  decide +kernel
def t121737 : CertTree := (.conflictDup 2 4 8 10)
theorem t121737_ok : checkTreeNode 11 72 11 [1,3,10,5,6,0,0,2,7,8] [] [] t121737 = true := by
  decide +kernel
def t121736 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t121736_ok : checkTreeNode 11 72 11 [1,3,0,5,6,0,0,2,7,8] [10] [] t121736 = true := by
  decide +kernel
def t121322 : CertTree := (.branch false t158264 [(2,t158265),(3,t158266),(5,t158267)])
theorem t121322_ok : checkTreeNode 11 72 11 [1,4,0,0,7,0,2,8,6,3] [] [] t121322 = true := by
  dsimp only [t121322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158264_ok,t158265_ok,t158266_ok,t158267_ok]
  decide +kernel
def t121321 : CertTree := (.branch false t158260 [(2,t158261),(3,t158262),(7,t158263)])
theorem t121321_ok : checkTreeNode 11 72 11 [1,4,0,0,7,8,2,0,6,3] [] [] t121321 = true := by
  dsimp only [t121321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158260_ok,t158261_ok,t158262_ok,t158263_ok]
  decide +kernel
def t121320 : CertTree := (.branch false t158257 [(2,t158258),(5,t158259)])
theorem t121320_ok : checkTreeNode 11 72 11 [1,4,0,8,7,0,2,10,6,3] [] [] t121320 = true := by
  dsimp only [t121320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158257_ok,t158258_ok,t158259_ok]
  decide +kernel
def t121319 : CertTree := (.branch false t158254 [(2,t158255),(7,t158256)])
theorem t121319_ok : checkTreeNode 11 72 11 [1,4,0,8,7,10,2,0,6,3] [] [] t121319 = true := by
  dsimp only [t121319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158254_ok,t158255_ok,t158256_ok]
  decide +kernel
def t121318 : CertTree := (.conflictDup 0 3 3 5)
theorem t121318_ok : checkTreeNode 11 72 11 [1,4,10,8,7,0,2,0,6,3] [] [] t121318 = true := by
  decide +kernel
def t121317 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t121317_ok : checkTreeNode 11 72 11 [1,4,0,8,7,0,2,0,6,3] [10] [] t121317 = true := by
  decide +kernel
def t121316 : CertTree := (.conflictDup 1 3 6 8)
theorem t121316_ok : checkTreeNode 11 72 11 [1,4,8,0,7,0,2,10,6,3] [] [] t121316 = true := by
  decide +kernel
def t121315 : CertTree := (.conflictDup 1 3 5 7)
theorem t121315_ok : checkTreeNode 11 72 11 [1,4,8,0,7,10,2,0,6,3] [] [] t121315 = true := by
  decide +kernel
def t121314 : CertTree := (.branch false t158251 [(5,t158252),(7,t158253)])
theorem t121314_ok : checkTreeNode 11 72 11 [1,4,8,10,7,0,2,0,6,3] [] [] t121314 = true := by
  dsimp only [t121314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158251_ok,t158252_ok,t158253_ok]
  decide +kernel
def t121313 : CertTree := (.dual 11 [(1,p 0x2a520e3c731458841842082102),(1,p 0xa92838f1cc5162106),(3,p 0x63182108)] [])
theorem t121313_ok : checkTreeNode 11 72 11 [1,4,8,0,7,0,2,0,6,3] [10] [] t121313 = true := by
  decide +kernel
def t121312 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121312_ok : checkTreeNode 11 72 11 [1,4,0,0,7,0,2,10,6,3] [8] [] t121312 = true := by
  decide +kernel
def t121311 : CertTree := (.dual 10002 [(1667,p 0xa94838b24318818c2),(3333,p 0x1218c6),(1667,p 0x2108)] [])
theorem t121311_ok : checkTreeNode 11 72 11 [1,4,0,0,7,10,2,0,6,3] [8] [] t121311 = true := by
  decide +kernel
def t121310 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t121310_ok : checkTreeNode 11 72 11 [1,4,0,10,7,0,2,0,6,3] [8] [] t121310 = true := by
  decide +kernel
def t121309 : CertTree := (.dual 11 [(1,p 0x2a520e3c731458841842082102),(1,p 0xa92838f1cc5162106),(3,p 0x63182108)] [])
theorem t121309_ok : checkTreeNode 11 72 11 [1,4,10,0,7,0,2,0,6,3] [8] [] t121309 = true := by
  decide +kernel
def t121308 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t121308_ok : checkTreeNode 11 72 11 [1,4,0,0,7,0,2,0,6,3] [10,8] [] t121308 = true := by
  decide +kernel
def t121307 : CertTree := (.branch false t158247 [(2,t158248),(4,t158249),(5,t158250)])
theorem t121307_ok : checkTreeNode 11 72 11 [1,4,0,7,0,0,2,8,6,3] [] [] t121307 = true := by
  dsimp only [t121307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158247_ok,t158248_ok,t158249_ok,t158250_ok]
  decide +kernel
def t121306 : CertTree := (.branch false t158243 [(2,t158244),(4,t158245),(7,t158246)])
theorem t121306_ok : checkTreeNode 11 72 11 [1,4,0,7,0,8,2,0,6,3] [] [] t121306 = true := by
  dsimp only [t121306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158243_ok,t158244_ok,t158245_ok,t158246_ok]
  decide +kernel
def t121305 : CertTree := (.branch false t158240 [(2,t158241),(5,t158242)])
theorem t121305_ok : checkTreeNode 11 72 11 [1,4,0,7,8,0,2,10,6,3] [] [] t121305 = true := by
  dsimp only [t121305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158240_ok,t158241_ok,t158242_ok]
  decide +kernel
def t121304 : CertTree := (.branch false t158237 [(2,t158238),(7,t158239)])
theorem t121304_ok : checkTreeNode 11 72 11 [1,4,0,7,8,10,2,0,6,3] [] [] t121304 = true := by
  dsimp only [t121304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158237_ok,t158238_ok,t158239_ok]
  decide +kernel
def t121303 : CertTree := (.conflictDup 0 3 3 5)
theorem t121303_ok : checkTreeNode 11 72 11 [1,4,10,7,8,0,2,0,6,3] [] [] t121303 = true := by
  decide +kernel
def t121302 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t121302_ok : checkTreeNode 11 72 11 [1,4,0,7,8,0,2,0,6,3] [10] [] t121302 = true := by
  decide +kernel
def t121301 : CertTree := (.conflictDup 1 4 7 10)
theorem t121301_ok : checkTreeNode 11 72 11 [1,4,8,7,0,0,2,10,6,3] [] [] t121301 = true := by
  decide +kernel
def t121300 : CertTree := (.conflictDup 1 3 5 7)
theorem t121300_ok : checkTreeNode 11 72 11 [1,4,8,7,0,10,2,0,6,3] [] [] t121300 = true := by
  decide +kernel
def t121299 : CertTree := (.branch false t158234 [(5,t158235),(7,t158236)])
theorem t121299_ok : checkTreeNode 11 72 11 [1,4,8,7,10,0,2,0,6,3] [] [] t121299 = true := by
  dsimp only [t121299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158234_ok,t158235_ok,t158236_ok]
  decide +kernel
def t121298 : CertTree := (.dual 9998 [(667,p 0x1529072678e520528c2944),(666,p 0xa9483913c72902946)] [])
theorem t121298_ok : checkTreeNode 11 72 11 [1,4,8,7,0,0,2,0,6,3] [10] [] t121298 = true := by
  decide +kernel
def t121297 : CertTree := (.conflictDup 0 3 6 8)
theorem t121297_ok : checkTreeNode 11 72 11 [1,4,7,0,8,0,2,10,6,3] [] [] t121297 = true := by
  decide +kernel
def t121296 : CertTree := (.conflictDup 0 3 5 7)
theorem t121296_ok : checkTreeNode 11 72 11 [1,4,7,0,8,10,2,0,6,3] [] [] t121296 = true := by
  decide +kernel
def t121295 : CertTree := (.advance 1 3 t158233)
theorem t121295_ok : checkTreeNode 11 72 11 [1,4,7,10,8,0,2,0,6,3] [] [] t121295 = true := by
  dsimp only [t121295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158233_ok]
  decide +kernel
def t121294 : CertTree := (.dual 11 [(1,p 0x2a520e3c731458841842082102),(1,p 0xa92838f1cc5162106),(3,p 0x63182108)] [])
theorem t121294_ok : checkTreeNode 11 72 11 [1,4,7,0,8,0,2,0,6,3] [10] [] t121294 = true := by
  decide +kernel
def t121293 : CertTree := (.conflictDup 1 4 7 10)
theorem t121293_ok : checkTreeNode 11 72 11 [1,4,7,8,0,0,2,10,6,3] [] [] t121293 = true := by
  decide +kernel
def t121292 : CertTree := (.conflictDup 0 3 5 7)
theorem t121292_ok : checkTreeNode 11 72 11 [1,4,7,8,0,10,2,0,6,3] [] [] t121292 = true := by
  decide +kernel
def t121291 : CertTree := (.advance 1 3 t158232)
theorem t121291_ok : checkTreeNode 11 72 11 [1,4,7,8,10,0,2,0,6,3] [] [] t121291 = true := by
  dsimp only [t121291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158232_ok]
  decide +kernel
def t121290 : CertTree := (.dual 10000 [(294,p 0x1529071e78a520528c2944),(1471,p 0x54841c79e2948),(588,p 0x29081e314a),(294,p 0x25081a294a),(882,p 0x1a294a)] [])
theorem t121290_ok : checkTreeNode 11 72 11 [1,4,7,8,0,0,2,0,6,3] [10] [] t121290 = true := by
  decide +kernel
def t83089 : CertTree := (.branch false t121754 [(2,t121755),(4,t121756),(5,t121757)])
theorem t83089_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,6,2,9,7] [] [] t83089 = true := by
  dsimp only [t83089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121754_ok,t121755_ok,t121756_ok,t121757_ok]
  decide +kernel
def t83088 : CertTree := (.dual 13 [(1,p 0x54a4a0524e25262239482c418820c2),(1,p 0x2a525029271e314824418820c2)] [])
theorem t83088_ok : checkTreeNode 11 72 10 [1,3,0,5,0,9,6,2,0,7] [] [] t83088 = true := by
  decide +kernel
def t83087 : CertTree := (.branch false t121750 [(2,t121751),(5,t121752),(8,t121753)])
theorem t83087_ok : checkTreeNode 11 72 10 [1,3,0,5,9,0,6,2,0,7] [] [] t83087 = true := by
  dsimp only [t83087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121750_ok,t121751_ok,t121752_ok,t121753_ok]
  decide +kernel
def t83086 : CertTree := (.dual 10003 [(417,p 0x54a4a0524e4d11ca40a51852882942),(833,p 0x1529281493913c52902946),(417,p 0xa94940949c89e2948)] [])
theorem t83086_ok : checkTreeNode 11 72 10 [1,3,9,5,0,0,6,2,0,7] [] [] t83086 = true := by
  decide +kernel
def t83085 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t83085_ok : checkTreeNode 11 72 10 [1,3,0,5,0,0,6,2,0,7] [9] [] t83085 = true := by
  decide +kernel
def t83084 : CertTree := (.conflictDup 5 7 8 10)
theorem t83084_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,9,2,8,7] [] [] t83084 = true := by
  decide +kernel
def t83083 : CertTree := (.conflictDup 4 6 8 10)
theorem t83083_ok : checkTreeNode 11 72 10 [1,3,0,5,9,6,0,2,8,7] [] [] t83083 = true := by
  decide +kernel
def t83082 : CertTree := (.conflictDup 1 4 7 10)
theorem t83082_ok : checkTreeNode 11 72 10 [1,3,9,5,0,6,0,2,8,7] [] [] t83082 = true := by
  decide +kernel
def t83081 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83081_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,0,2,8,7] [9] [] t83081 = true := by
  decide +kernel
def t83080 : CertTree := (.branch false t121747 [(2,t121748),(6,t121749)])
theorem t83080_ok : checkTreeNode 11 72 10 [1,3,0,5,8,6,0,2,9,7] [] [] t83080 = true := by
  dsimp only [t83080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121747_ok,t121748_ok,t121749_ok]
  decide +kernel
def t83079 : CertTree := (.dual 13 [(1,p 0xa94940a49c4a4c2c418820c2),(1,p 0x54a4a0524e24418820c2)] [])
theorem t83079_ok : checkTreeNode 11 72 10 [1,3,0,5,8,6,9,2,0,7] [] [] t83079 = true := by
  decide +kernel
def t83078 : CertTree := (.conflictDup 2 4 4 6)
theorem t83078_ok : checkTreeNode 11 72 10 [1,3,9,5,8,6,0,2,0,7] [] [] t83078 = true := by
  decide +kernel
def t83077 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83077_ok : checkTreeNode 11 72 10 [1,3,0,5,8,6,0,2,0,7] [9] [] t83077 = true := by
  decide +kernel
def t83076 : CertTree := (.branch false t121743 [(2,t121744),(4,t121745),(6,t121746)])
theorem t83076_ok : checkTreeNode 11 72 10 [1,3,0,5,0,6,0,2,7,8] [] [] t83076 = true := by
  dsimp only [t83076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121743_ok,t121744_ok,t121745_ok,t121746_ok]
  decide +kernel
def t83075 : CertTree := (.branch false t121740 [(2,t121741),(6,t121742)])
theorem t83075_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,0,2,9,8] [] [] t83075 = true := by
  dsimp only [t83075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121740_ok,t121741_ok,t121742_ok]
  decide +kernel
def t83074 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t83074_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,9,2,0,8] [] [] t83074 = true := by
  decide +kernel
def t83073 : CertTree := (.conflictDup 0 3 4 6)
theorem t83073_ok : checkTreeNode 11 72 10 [1,3,9,5,7,6,0,2,0,8] [] [] t83073 = true := by
  decide +kernel
def t83072 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83072_ok : checkTreeNode 11 72 10 [1,3,0,5,7,6,0,2,0,8] [9] [] t83072 = true := by
  decide +kernel
def t83071 : CertTree := (.conflictDup 3 5 6 8)
theorem t83071_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,9,2,8,7] [] [] t83071 = true := by
  decide +kernel
def t83070 : CertTree := (.conflictDup 4 6 8 10)
theorem t83070_ok : checkTreeNode 11 72 10 [1,3,0,5,6,9,0,2,8,7] [] [] t83070 = true := by
  decide +kernel
def t83069 : CertTree := (.conflictDup 1 4 7 10)
theorem t83069_ok : checkTreeNode 11 72 10 [1,3,9,5,6,0,0,2,8,7] [] [] t83069 = true := by
  decide +kernel
def t83068 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t83068_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,0,2,8,7] [9] [] t83068 = true := by
  decide +kernel
def t83067 : CertTree := (.conflictDup 3 5 7 9)
theorem t83067_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,8,2,9,7] [] [] t83067 = true := by
  decide +kernel
def t83066 : CertTree := (.dual 13 [(1,p 0xa94940a49c4a4c2c418820c2),(1,p 0x54a4a0524e24418820c2)] [])
theorem t83066_ok : checkTreeNode 11 72 10 [1,3,0,5,6,9,8,2,0,7] [] [] t83066 = true := by
  decide +kernel
def t83065 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t83065_ok : checkTreeNode 11 72 10 [1,3,9,5,6,0,8,2,0,7] [] [] t83065 = true := by
  decide +kernel
def t83064 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t83064_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,8,2,0,7] [9] [] t83064 = true := by
  decide +kernel
def t83063 : CertTree := (.conflictDup 3 5 7 9)
theorem t83063_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,0,2,9,7] [] [] t83063 = true := by
  decide +kernel
def t83062 : CertTree := (.conflictDup 3 5 6 8)
theorem t83062_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,9,2,0,7] [] [] t83062 = true := by
  decide +kernel
def t83061 : CertTree := (.conflictDup 2 4 4 6)
theorem t83061_ok : checkTreeNode 11 72 10 [1,3,9,5,6,8,0,2,0,7] [] [] t83061 = true := by
  decide +kernel
def t83060 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83060_ok : checkTreeNode 11 72 10 [1,3,0,5,6,8,0,2,0,7] [9] [] t83060 = true := by
  decide +kernel
def t83059 : CertTree := (.branch false t121736 [(2,t121737),(5,t121738),(6,t121739)])
theorem t83059_ok : checkTreeNode 11 72 10 [1,3,0,5,6,0,0,2,7,8] [] [] t83059 = true := by
  dsimp only [t83059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121736_ok,t121737_ok,t121738_ok,t121739_ok]
  decide +kernel
def t83058 : CertTree := (.conflictDup 3 5 7 9)
theorem t83058_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,0,2,9,8] [] [] t83058 = true := by
  decide +kernel
def t83057 : CertTree := (.conflictDup 3 5 6 8)
theorem t83057_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,9,2,0,8] [] [] t83057 = true := by
  decide +kernel
def t83056 : CertTree := (.conflictDup 0 3 4 6)
theorem t83056_ok : checkTreeNode 11 72 10 [1,3,9,5,6,7,0,2,0,8] [] [] t83056 = true := by
  decide +kernel
def t83055 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83055_ok : checkTreeNode 11 72 10 [1,3,0,5,6,7,0,2,0,8] [9] [] t83055 = true := by
  decide +kernel
def t82685 : CertTree := (.advance 6 8 t121322)
theorem t82685_ok : checkTreeNode 11 72 10 [1,4,0,0,7,0,2,8,6,3] [] [] t82685 = true := by
  dsimp only [t82685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121322_ok]
  decide +kernel
def t82684 : CertTree := (.advance 5 7 t121321)
theorem t82684_ok : checkTreeNode 11 72 10 [1,4,0,0,7,8,2,0,6,3] [] [] t82684 = true := by
  dsimp only [t82684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121321_ok]
  decide +kernel
def t82683 : CertTree := (.branch false t121317 [(2,t121318),(5,t121319),(7,t121320)])
theorem t82683_ok : checkTreeNode 11 72 10 [1,4,0,8,7,0,2,0,6,3] [] [] t82683 = true := by
  dsimp only [t82683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121317_ok,t121318_ok,t121319_ok,t121320_ok]
  decide +kernel
def t82682 : CertTree := (.branch false t121313 [(3,t121314),(5,t121315),(7,t121316)])
theorem t82682_ok : checkTreeNode 11 72 10 [1,4,8,0,7,0,2,0,6,3] [] [] t82682 = true := by
  dsimp only [t82682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121313_ok,t121314_ok,t121315_ok,t121316_ok]
  decide +kernel
def t82681 : CertTree := (.branch false t121308 [(2,t121309),(3,t121310),(5,t121311),(7,t121312)])
theorem t82681_ok : checkTreeNode 11 72 10 [1,4,0,0,7,0,2,0,6,3] [8] [] t82681 = true := by
  dsimp only [t82681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121308_ok,t121309_ok,t121310_ok,t121311_ok,t121312_ok]
  decide +kernel
def t82680 : CertTree := (.advance 6 8 t121307)
theorem t82680_ok : checkTreeNode 11 72 10 [1,4,0,7,0,0,2,8,6,3] [] [] t82680 = true := by
  dsimp only [t82680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121307_ok]
  decide +kernel
def t82679 : CertTree := (.advance 5 7 t121306)
theorem t82679_ok : checkTreeNode 11 72 10 [1,4,0,7,0,8,2,0,6,3] [] [] t82679 = true := by
  dsimp only [t82679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121306_ok]
  decide +kernel
def t82678 : CertTree := (.branch false t121302 [(2,t121303),(5,t121304),(7,t121305)])
theorem t82678_ok : checkTreeNode 11 72 10 [1,4,0,7,8,0,2,0,6,3] [] [] t82678 = true := by
  dsimp only [t82678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121302_ok,t121303_ok,t121304_ok,t121305_ok]
  decide +kernel
def t82677 : CertTree := (.branch false t121298 [(4,t121299),(5,t121300),(7,t121301)])
theorem t82677_ok : checkTreeNode 11 72 10 [1,4,8,7,0,0,2,0,6,3] [] [] t82677 = true := by
  dsimp only [t82677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121298_ok,t121299_ok,t121300_ok,t121301_ok]
  decide +kernel
def t82676 : CertTree := (.branch false t121294 [(3,t121295),(5,t121296),(7,t121297)])
theorem t82676_ok : checkTreeNode 11 72 10 [1,4,7,0,8,0,2,0,6,3] [] [] t82676 = true := by
  dsimp only [t82676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121294_ok,t121295_ok,t121296_ok,t121297_ok]
  decide +kernel
def t82675 : CertTree := (.branch false t121290 [(4,t121291),(5,t121292),(7,t121293)])
theorem t82675_ok : checkTreeNode 11 72 10 [1,4,7,8,0,0,2,0,6,3] [] [] t82675 = true := by
  dsimp only [t82675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121290_ok,t121291_ok,t121292_ok,t121293_ok]
  decide +kernel
def t49070 : CertTree := (.branch false t83085 [(2,t83086),(4,t83087),(5,t83088),(8,t83089)])
theorem t49070_ok : checkTreeNode 11 72 9 [1,3,0,5,0,0,6,2,0,7] [] [] t49070 = true := by
  dsimp only [t49070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83085_ok,t83086_ok,t83087_ok,t83088_ok,t83089_ok]
  decide +kernel
def t49069 : CertTree := (.branch false t83081 [(2,t83082),(4,t83083),(6,t83084)])
theorem t49069_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,0,2,8,7] [] [] t49069 = true := by
  dsimp only [t49069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83081_ok,t83082_ok,t83083_ok,t83084_ok]
  decide +kernel
def t49068 : CertTree := (.dual 10001 [(526,p 0x54a4a0524e25262239482c418820c2),(527,p 0x54a4a0524e252622314824418820c2),(526,p 0x2a525025271e314824418820c2)] [])
theorem t49068_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,8,2,0,7] [] [] t49068 = true := by
  decide +kernel
def t49067 : CertTree := (.branch false t83077 [(2,t83078),(6,t83079),(8,t83080)])
theorem t49067_ok : checkTreeNode 11 72 9 [1,3,0,5,8,6,0,2,0,7] [] [] t49067 = true := by
  dsimp only [t49067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83077_ok,t83078_ok,t83079_ok,t83080_ok]
  decide +kernel
def t49066 : CertTree := (.dual 10001 [(909,p 0xa94941120e61e3148),(1364,p 0xa94941120e61a2948),(454,p 0xa4a4314a)] [])
theorem t49066_ok : checkTreeNode 11 72 9 [1,3,8,5,0,6,0,2,0,7] [] [] t49066 = true := by
  decide +kernel
def t49065 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t49065_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,0,2,0,7] [8] [] t49065 = true := by
  decide +kernel
def t49064 : CertTree := (.advance 7 9 t83076)
theorem t49064_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,0,2,7,8] [] [] t49064 = true := by
  dsimp only [t49064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83076_ok]
  decide +kernel
def t49063 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t49063_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,8,2,7,0] [] [] t49063 = true := by
  decide +kernel
def t49062 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730939441c834618830c2),(6667,p 0x5294)] [])
theorem t49062_ok : checkTreeNode 11 72 9 [1,3,0,5,8,6,0,2,7,0] [] [] t49062 = true := by
  decide +kernel
def t49061 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t49061_ok : checkTreeNode 11 72 9 [1,3,8,5,0,6,0,2,7,0] [] [] t49061 = true := by
  decide +kernel
def t49060 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t49060_ok : checkTreeNode 11 72 9 [1,3,0,5,0,6,0,2,7,0] [8] [] t49060 = true := by
  decide +kernel
def t49059 : CertTree := (.branch false t83072 [(2,t83073),(6,t83074),(8,t83075)])
theorem t49059_ok : checkTreeNode 11 72 9 [1,3,0,5,7,6,0,2,0,8] [] [] t49059 = true := by
  dsimp only [t49059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83072_ok,t83073_ok,t83074_ok,t83075_ok]
  decide +kernel
def t49058 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t49058_ok : checkTreeNode 11 72 9 [1,3,0,5,7,6,0,2,8,0] [] [] t49058 = true := by
  decide +kernel
def t49057 : CertTree := (.dual 30 [(1,p 0x2aa94940a49c524c34518828c2),(2,p 0x1554a4a0524e2c418820c2),(2,p 0xaaa52501c318818c2),(1,p 0x2a5252),(9,p 0x5294)] [])
theorem t49057_ok : checkTreeNode 11 72 9 [1,3,0,5,7,6,8,2,0,0] [] [] t49057 = true := by
  decide +kernel
def t49056 : CertTree := (.conflictDup 2 4 4 6)
theorem t49056_ok : checkTreeNode 11 72 9 [1,3,8,5,7,6,0,2,0,0] [] [] t49056 = true := by
  decide +kernel
def t49055 : CertTree := (.dual 30 [(1,p 0x1554a4a0a94730839439c834518828c2),(2,p 0xaaa525054839839ca2c418820c2),(2,p 0x55529281e39cc1c318818c2),(1,p 0x54a4a439ce),(9,p 0x5294)] [])
theorem t49055_ok : checkTreeNode 11 72 9 [1,3,0,5,7,6,0,2,0,0] [8] [] t49055 = true := by
  decide +kernel
def t49054 : CertTree := (.branch false t83068 [(2,t83069),(5,t83070),(6,t83071)])
theorem t49054_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,0,2,8,7] [] [] t49054 = true := by
  dsimp only [t49054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83068_ok,t83069_ok,t83070_ok,t83071_ok]
  decide +kernel
def t49053 : CertTree := (.branch false t83064 [(2,t83065),(5,t83066),(8,t83067)])
theorem t49053_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,8,2,0,7] [] [] t49053 = true := by
  dsimp only [t49053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83064_ok,t83065_ok,t83066_ok,t83067_ok]
  decide +kernel
def t49052 : CertTree := (.branch false t83060 [(2,t83061),(6,t83062),(8,t83063)])
theorem t49052_ok : checkTreeNode 11 72 9 [1,3,0,5,6,8,0,2,0,7] [] [] t49052 = true := by
  dsimp only [t49052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83060_ok,t83061_ok,t83062_ok,t83063_ok]
  decide +kernel
def t49051 : CertTree := (.conflictDup 1 3 3 5)
theorem t49051_ok : checkTreeNode 11 72 9 [1,3,8,5,6,0,0,2,0,7] [] [] t49051 = true := by
  decide +kernel
def t49050 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t49050_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,0,2,0,7] [8] [] t49050 = true := by
  decide +kernel
def t49049 : CertTree := (.advance 7 9 t83059)
theorem t49049_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,0,2,7,8] [] [] t49049 = true := by
  dsimp only [t49049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83059_ok]
  decide +kernel
def t49048 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e548314398834518828c2),(2,p 0xa94a48a520528e44731431882c418820c2),(2,p 0x2a529229481e318a1c318818c2),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t49048_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,8,2,7,0] [] [] t49048 = true := by
  decide +kernel
def t49047 : CertTree := (.dual 9999 [(833,p 0xa94a48a520a92730939441c834618830c2),(6667,p 0x5294)] [])
theorem t49047_ok : checkTreeNode 11 72 9 [1,3,0,5,6,8,0,2,7,0] [] [] t49047 = true := by
  decide +kernel
def t49046 : CertTree := (.conflictDup 1 3 3 5)
theorem t49046_ok : checkTreeNode 11 72 9 [1,3,8,5,6,0,0,2,7,0] [] [] t49046 = true := by
  decide +kernel
def t49045 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t49045_ok : checkTreeNode 11 72 9 [1,3,0,5,6,0,0,2,7,0] [8] [] t49045 = true := by
  decide +kernel
def t49044 : CertTree := (.branch false t83055 [(2,t83056),(6,t83057),(8,t83058)])
theorem t49044_ok : checkTreeNode 11 72 9 [1,3,0,5,6,7,0,2,0,8] [] [] t49044 = true := by
  dsimp only [t49044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83055_ok,t83056_ok,t83057_ok,t83058_ok]
  decide +kernel
def t49043 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730939441c834618830c2)] [])
theorem t49043_ok : checkTreeNode 11 72 9 [1,3,0,5,6,7,0,2,8,0] [] [] t49043 = true := by
  decide +kernel
def t49042 : CertTree := (.dual 30 [(1,p 0x2aa94940a49c524c34518828c2),(2,p 0x1554a4a0524e2c418820c2),(2,p 0xaaa52501c318818c2),(1,p 0x2a5252),(9,p 0x5294)] [])
theorem t49042_ok : checkTreeNode 11 72 9 [1,3,0,5,6,7,8,2,0,0] [] [] t49042 = true := by
  decide +kernel
def t49041 : CertTree := (.conflictDup 2 4 4 6)
theorem t49041_ok : checkTreeNode 11 72 9 [1,3,8,5,6,7,0,2,0,0] [] [] t49041 = true := by
  decide +kernel
def t49040 : CertTree := (.dual 30 [(1,p 0x1554a4a0a94730839439c834518828c2),(2,p 0xaaa525054839839ca2c418820c2),(2,p 0x55529281e39cc1c318818c2),(1,p 0x54a4a439ce),(9,p 0x5294)] [])
theorem t49040_ok : checkTreeNode 11 72 9 [1,3,0,5,6,7,0,2,0,0] [8] [] t49040 = true := by
  decide +kernel
def t48755 : CertTree := (.advance 8 10 t82685)
theorem t48755_ok : checkTreeNode 11 72 9 [1,4,0,0,7,0,2,8,6,3] [] [] t48755 = true := by
  dsimp only [t48755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82685_ok]
  decide +kernel
def t48754 : CertTree := (.advance 8 10 t82684)
theorem t48754_ok : checkTreeNode 11 72 9 [1,4,0,0,7,8,2,0,6,3] [] [] t48754 = true := by
  dsimp only [t48754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82684_ok]
  decide +kernel
def t48753 : CertTree := (.advance 8 10 t82683)
theorem t48753_ok : checkTreeNode 11 72 9 [1,4,0,8,7,0,2,0,6,3] [] [] t48753 = true := by
  dsimp only [t48753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82683_ok]
  decide +kernel
def t48752 : CertTree := (.advance 8 10 t82682)
theorem t48752_ok : checkTreeNode 11 72 9 [1,4,8,0,7,0,2,0,6,3] [] [] t48752 = true := by
  dsimp only [t48752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82682_ok]
  decide +kernel
def t48751 : CertTree := (.advance 8 10 t82681)
theorem t48751_ok : checkTreeNode 11 72 9 [1,4,0,0,7,0,2,0,6,3] [8] [] t48751 = true := by
  dsimp only [t48751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82681_ok]
  decide +kernel
def t48750 : CertTree := (.advance 8 10 t82680)
theorem t48750_ok : checkTreeNode 11 72 9 [1,4,0,7,0,0,2,8,6,3] [] [] t48750 = true := by
  dsimp only [t48750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82680_ok]
  decide +kernel
def t48749 : CertTree := (.advance 8 10 t82679)
theorem t48749_ok : checkTreeNode 11 72 9 [1,4,0,7,0,8,2,0,6,3] [] [] t48749 = true := by
  dsimp only [t48749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82679_ok]
  decide +kernel
def t48748 : CertTree := (.advance 8 10 t82678)
theorem t48748_ok : checkTreeNode 11 72 9 [1,4,0,7,8,0,2,0,6,3] [] [] t48748 = true := by
  dsimp only [t48748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82678_ok]
  decide +kernel
def t48747 : CertTree := (.advance 8 10 t82677)
theorem t48747_ok : checkTreeNode 11 72 9 [1,4,8,7,0,0,2,0,6,3] [] [] t48747 = true := by
  dsimp only [t48747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82677_ok]
  decide +kernel
def t48746 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t48746_ok : checkTreeNode 11 72 9 [1,4,0,7,0,0,2,0,6,3] [8] [] t48746 = true := by
  decide +kernel
def t48745 : CertTree := (.dual 4 [(1,p 0x226962106),(1,p 0x162108)] [])
theorem t48745_ok : checkTreeNode 11 72 9 [1,4,7,0,0,0,2,8,6,3] [] [] t48745 = true := by
  decide +kernel
def t48744 : CertTree := (.dual 10000 [(3333,p 0x132107162108),(6667,p 0x162108)] [])
theorem t48744_ok : checkTreeNode 11 72 9 [1,4,7,0,0,8,2,0,6,3] [] [] t48744 = true := by
  decide +kernel
def t48743 : CertTree := (.advance 8 10 t82676)
theorem t48743_ok : checkTreeNode 11 72 9 [1,4,7,0,8,0,2,0,6,3] [] [] t48743 = true := by
  dsimp only [t48743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82676_ok]
  decide +kernel
def t48742 : CertTree := (.advance 8 10 t82675)
theorem t48742_ok : checkTreeNode 11 72 9 [1,4,7,8,0,0,2,0,6,3] [] [] t48742 = true := by
  dsimp only [t48742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82675_ok]
  decide +kernel
def t48741 : CertTree := (.dual 8 [(1,p 0x54a41c89e68a41842082102),(1,p 0x842069a2108)] [])
theorem t48741_ok : checkTreeNode 11 72 9 [1,4,7,0,0,0,2,0,6,3] [8] [] t48741 = true := by
  decide +kernel
def t24872 : CertTree := (.advance 6 8 t49070)
theorem t24872_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,6,2,0,7] [] [] t24872 = true := by
  dsimp only [t24872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49070_ok]
  decide +kernel
def t24871 : CertTree := (.dual 10002 [(1667,p 0x15294914a40a51c99e294824418820c2),(3333,p 0xa528294a)] [])
theorem t24871_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,6,2,7,0] [] [] t24871 = true := by
  decide +kernel
def t24870 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t24870_ok : checkTreeNode 11 72 8 [1,3,0,5,0,7,6,2,0,0] [] [] t24870 = true := by
  decide +kernel
def t24869 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(1,p 0xaa64a50)] [])
theorem t24869_ok : checkTreeNode 11 72 8 [1,3,0,5,7,0,6,2,0,0] [] [] t24869 = true := by
  decide +kernel
def t24868 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e5511ca40c51852882942),(2,p 0x55529281493913c62902946),(2,p 0x1554a4a079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t24868_ok : checkTreeNode 11 72 8 [1,3,7,5,0,0,6,2,0,0] [] [] t24868 = true := by
  decide +kernel
def t24867 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t24867_ok : checkTreeNode 11 72 8 [1,3,0,5,0,0,6,2,0,0] [7] [] t24867 = true := by
  decide +kernel
def t24866 : CertTree := (.branch false t49065 [(2,t49066),(4,t49067),(6,t49068),(8,t49069)])
theorem t24866_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,0,2,0,7] [] [] t24866 = true := by
  dsimp only [t24866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49065_ok,t49066_ok,t49067_ok,t49068_ok,t49069_ok]
  decide +kernel
def t24865 : CertTree := (.branch false t49060 [(2,t49061),(4,t49062),(6,t49063),(9,t49064)])
theorem t24865_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,0,2,7,0] [] [] t24865 = true := by
  dsimp only [t24865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49060_ok,t49061_ok,t49062_ok,t49063_ok,t49064_ok]
  decide +kernel
def t24864 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t24864_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,7,2,0,0] [] [] t24864 = true := by
  decide +kernel
def t24863 : CertTree := (.branch false t49055 [(2,t49056),(6,t49057),(8,t49058),(9,t49059)])
theorem t24863_ok : checkTreeNode 11 72 8 [1,3,0,5,7,6,0,2,0,0] [] [] t24863 = true := by
  dsimp only [t24863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49055_ok,t49056_ok,t49057_ok,t49058_ok,t49059_ok]
  decide +kernel
def t24862 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t24862_ok : checkTreeNode 11 72 8 [1,3,7,5,0,6,0,2,0,0] [] [] t24862 = true := by
  decide +kernel
def t24861 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t24861_ok : checkTreeNode 11 72 8 [1,3,0,5,0,6,0,2,0,0] [7] [] t24861 = true := by
  decide +kernel
def t24860 : CertTree := (.branch false t49050 [(2,t49051),(5,t49052),(6,t49053),(8,t49054)])
theorem t24860_ok : checkTreeNode 11 72 8 [1,3,0,5,6,0,0,2,0,7] [] [] t24860 = true := by
  dsimp only [t24860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49050_ok,t49051_ok,t49052_ok,t49053_ok,t49054_ok]
  decide +kernel
def t24859 : CertTree := (.branch false t49045 [(2,t49046),(5,t49047),(6,t49048),(9,t49049)])
theorem t24859_ok : checkTreeNode 11 72 8 [1,3,0,5,6,0,0,2,7,0] [] [] t24859 = true := by
  dsimp only [t24859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49045_ok,t49046_ok,t49047_ok,t49048_ok,t49049_ok]
  decide +kernel
def t24858 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(1,p 0xaa64a50)] [])
theorem t24858_ok : checkTreeNode 11 72 8 [1,3,0,5,6,0,7,2,0,0] [] [] t24858 = true := by
  decide +kernel
def t24857 : CertTree := (.branch false t49040 [(2,t49041),(6,t49042),(8,t49043),(9,t49044)])
theorem t24857_ok : checkTreeNode 11 72 8 [1,3,0,5,6,7,0,2,0,0] [] [] t24857 = true := by
  dsimp only [t24857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49040_ok,t49041_ok,t49042_ok,t49043_ok,t49044_ok]
  decide +kernel
def t24856 : CertTree := (.conflictDup 0 3 3 5)
theorem t24856_ok : checkTreeNode 11 72 8 [1,3,7,5,6,0,0,2,0,0] [] [] t24856 = true := by
  decide +kernel
def t24855 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t24855_ok : checkTreeNode 11 72 8 [1,3,0,5,6,0,0,2,0,0] [7] [] t24855 = true := by
  decide +kernel
def t24633 : CertTree := (.conflictDup 6 8 8 10)
theorem t24633_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,2,7,6,3] [] [] t24633 = true := by
  decide +kernel
def t24632 : CertTree := (.conflictDup 5 7 8 10)
theorem t24632_ok : checkTreeNode 11 72 8 [1,4,0,0,0,7,2,0,6,3] [] [] t24632 = true := by
  decide +kernel
def t24631 : CertTree := (.branch false t48751 [(2,t48752),(3,t48753),(5,t48754),(7,t48755)])
theorem t24631_ok : checkTreeNode 11 72 8 [1,4,0,0,7,0,2,0,6,3] [] [] t24631 = true := by
  dsimp only [t24631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48751_ok,t48752_ok,t48753_ok,t48754_ok,t48755_ok]
  decide +kernel
def t24630 : CertTree := (.branch false t48746 [(2,t48747),(4,t48748),(5,t48749),(7,t48750)])
theorem t24630_ok : checkTreeNode 11 72 8 [1,4,0,7,0,0,2,0,6,3] [] [] t24630 = true := by
  dsimp only [t24630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48746_ok,t48747_ok,t48748_ok,t48749_ok,t48750_ok]
  decide +kernel
def t24629 : CertTree := (.branch false t48741 [(3,t48742),(4,t48743),(5,t48744),(7,t48745)])
theorem t24629_ok : checkTreeNode 11 72 8 [1,4,7,0,0,0,2,0,6,3] [] [] t24629 = true := by
  dsimp only [t24629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t48741_ok,t48742_ok,t48743_ok,t48744_ok,t48745_ok]
  decide +kernel
def t24628 : CertTree := (.dual 10003 [(1429,p 0xa9483913cd2c418820c2),(714,p 0x1e294a)] [])
theorem t24628_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,2,0,6,3] [7] [] t24628 = true := by
  decide +kernel
def t10022 : CertTree := (.branch false t24867 [(2,t24868),(4,t24869),(5,t24870),(8,t24871),(9,t24872)])
theorem t10022_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,6,2,0,0] [] [] t10022 = true := by
  dsimp only [t10022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24867_ok,t24868_ok,t24869_ok,t24870_ok,t24871_ok,t24872_ok]
  decide +kernel
def t10021 : CertTree := (.branch false t24861 [(2,t24862),(4,t24863),(6,t24864),(8,t24865),(9,t24866)])
theorem t10021_ok : checkTreeNode 11 72 7 [1,3,0,5,0,6,0,2,0,0] [] [] t10021 = true := by
  dsimp only [t10021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24861_ok,t24862_ok,t24863_ok,t24864_ok,t24865_ok,t24866_ok]
  decide +kernel
def t10020 : CertTree := (.branch false t24855 [(2,t24856),(5,t24857),(6,t24858),(8,t24859),(9,t24860)])
theorem t10020_ok : checkTreeNode 11 72 7 [1,3,0,5,6,0,0,2,0,0] [] [] t10020 = true := by
  dsimp only [t10020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24855_ok,t24856_ok,t24857_ok,t24858_ok,t24859_ok,t24860_ok]
  decide +kernel
def t10019 : CertTree := (.dual 10001 [(833,p 0xaaa52505533462903146),(834,p 0xaaa52504d13462902946)] [])
theorem t10019_ok : checkTreeNode 11 72 7 [1,3,6,5,0,0,0,2,0,0] [] [] t10019 = true := by
  decide +kernel
def t10018 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t10018_ok : checkTreeNode 11 72 7 [1,3,0,5,0,0,0,2,0,0] [6] [] t10018 = true := by
  decide +kernel
def t9891 : CertTree := (.branch false t24628 [(2,t24629),(3,t24630),(4,t24631),(5,t24632),(7,t24633)])
theorem t9891_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,2,0,6,3] [] [] t9891 = true := by
  dsimp only [t9891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24628_ok,t24629_ok,t24630_ok,t24631_ok,t24632_ok,t24633_ok]
  decide +kernel
end Pure11L72
