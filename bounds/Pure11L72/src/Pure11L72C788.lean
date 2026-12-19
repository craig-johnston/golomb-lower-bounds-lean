import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230145 : CertTree := (.conflictDup 3 5 7 10)
theorem t230145_ok : checkTreeNode 11 72 18 [1,8,6,10,12,7,4,17,3,2] [13] [] t230145 = true := by
  decide +kernel
def t230144 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230144_ok : checkTreeNode 11 72 18 [1,8,6,10,12,7,4,0,3,2] [17,13] [] t230144 = true := by
  decide +kernel
def t229380 : CertTree := (.conflictDup 3 6 7 10)
theorem t229380_ok : checkTreeNode 11 72 17 [1,9,14,6,7,8,4,16,3,2] [11] [] t229380 = true := by
  decide +kernel
def t229379 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229379_ok : checkTreeNode 11 72 17 [1,9,14,6,7,8,4,0,3,2] [16,11] [] t229379 = true := by
  decide +kernel
def t229378 : CertTree := (.conflictDup 4 7 7 10)
theorem t229378_ok : checkTreeNode 11 72 17 [1,8,6,12,10,7,4,16,3,2] [13] [] t229378 = true := by
  decide +kernel
def t229377 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229377_ok : checkTreeNode 11 72 17 [1,8,6,12,10,7,4,0,3,2] [16,13] [] t229377 = true := by
  decide +kernel
def t229376 : CertTree := (.conflictDup 4 7 7 10)
theorem t229376_ok : checkTreeNode 11 72 17 [1,8,6,13,10,7,4,16,3,2] [12] [] t229376 = true := by
  decide +kernel
def t229375 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229375_ok : checkTreeNode 11 72 17 [1,8,6,13,10,7,4,0,3,2] [16,12] [] t229375 = true := by
  decide +kernel
def t229374 : CertTree := (.branch false t230144 [(7,t230145)])
theorem t229374_ok : checkTreeNode 11 72 17 [1,8,6,10,12,7,4,0,3,2] [13] [] t229374 = true := by
  dsimp only [t229374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230144_ok,t230145_ok]
  decide +kernel
def t227447 : CertTree := (.branch false t229379 [(7,t229380)])
theorem t227447_ok : checkTreeNode 11 72 16 [1,9,14,6,7,8,4,0,3,2] [11] [] t227447 = true := by
  dsimp only [t227447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229379_ok,t229380_ok]
  decide +kernel
def t227446 : CertTree := (.branch false t229377 [(7,t229378)])
theorem t227446_ok : checkTreeNode 11 72 16 [1,8,6,12,10,7,4,0,3,2] [13] [] t227446 = true := by
  dsimp only [t227446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229377_ok,t229378_ok]
  decide +kernel
def t227445 : CertTree := (.branch false t229375 [(7,t229376)])
theorem t227445_ok : checkTreeNode 11 72 16 [1,8,6,13,10,7,4,0,3,2] [12] [] t227445 = true := by
  dsimp only [t227445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229375_ok,t229376_ok]
  decide +kernel
def t227444 : CertTree := (.advance 2 4 t229374)
theorem t227444_ok : checkTreeNode 11 72 16 [1,8,6,10,12,7,4,0,3,2] [13] [] t227444 = true := by
  dsimp only [t227444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229374_ok]
  decide +kernel
def t223839 : CertTree := (.conflictDup 4 7 7 10)
theorem t223839_ok : checkTreeNode 11 72 15 [1,9,0,6,7,8,4,14,3,2] [11] [] t223839 = true := by
  decide +kernel
def t223838 : CertTree := (.advance 4 6 t227447)
theorem t223838_ok : checkTreeNode 11 72 15 [1,9,14,6,7,8,4,0,3,2] [11] [] t223838 = true := by
  dsimp only [t223838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227447_ok]
  decide +kernel
def t223837 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223837_ok : checkTreeNode 11 72 15 [1,9,0,6,7,8,4,0,3,2] [14,11] [] t223837 = true := by
  decide +kernel
def t223836 : CertTree := (.conflictDup 0 3 7 9)
theorem t223836_ok : checkTreeNode 11 72 15 [1,9,7,6,0,8,4,14,3,2] [11] [] t223836 = true := by
  decide +kernel
def t223835 : CertTree := (.conflictDup 1 4 4 6)
theorem t223835_ok : checkTreeNode 11 72 15 [1,9,7,6,14,8,4,0,3,2] [11] [] t223835 = true := by
  decide +kernel
def t223834 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t223834_ok : checkTreeNode 11 72 15 [1,9,7,6,0,8,4,0,3,2] [14,11] [] t223834 = true := by
  decide +kernel
def t223833 : CertTree := (.advance 0 3 t227446)
theorem t223833_ok : checkTreeNode 11 72 15 [1,8,6,12,10,7,4,0,3,2] [13] [] t223833 = true := by
  dsimp only [t223833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227446_ok]
  decide +kernel
def t223832 : CertTree := (.advance 0 3 t227445)
theorem t223832_ok : checkTreeNode 11 72 15 [1,8,6,13,10,7,4,0,3,2] [12] [] t223832 = true := by
  dsimp only [t223832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227445_ok]
  decide +kernel
def t223831 : CertTree := (.advance 0 3 t227444)
theorem t223831_ok : checkTreeNode 11 72 15 [1,8,6,10,12,7,4,0,3,2] [13] [] t223831 = true := by
  dsimp only [t223831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227444_ok]
  decide +kernel
def t223830 : CertTree := (.conflictDup 0 4 6 10)
theorem t223830_ok : checkTreeNode 11 72 15 [1,9,6,7,0,8,4,14,3,2] [11] [] t223830 = true := by
  decide +kernel
def t223829 : CertTree := (.conflictDup 1 4 4 6)
theorem t223829_ok : checkTreeNode 11 72 15 [1,9,6,7,14,8,4,0,3,2] [11] [] t223829 = true := by
  decide +kernel
def t223828 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t223828_ok : checkTreeNode 11 72 15 [1,9,6,7,0,8,4,0,3,2] [14,11] [] t223828 = true := by
  decide +kernel
def t215278 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215278_ok : checkTreeNode 11 72 14 [1,9,0,6,8,7,4,13,3,2] [12] [] t215278 = true := by
  decide +kernel
def t215277 : CertTree := (.conflictDup 2 4 4 7)
theorem t215277_ok : checkTreeNode 11 72 14 [1,9,13,6,8,7,4,0,3,2] [12] [] t215277 = true := by
  decide +kernel
def t215276 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215276_ok : checkTreeNode 11 72 14 [1,9,0,6,8,7,4,0,3,2] [13,12] [] t215276 = true := by
  decide +kernel
def t215275 : CertTree := (.conflictDup 0 3 7 10)
theorem t215275_ok : checkTreeNode 11 72 14 [1,9,8,6,0,7,4,13,3,2] [12] [] t215275 = true := by
  decide +kernel
def t215274 : CertTree := (.conflictDup 0 4 4 7)
theorem t215274_ok : checkTreeNode 11 72 14 [1,9,8,6,13,7,4,0,3,2] [12] [] t215274 = true := by
  decide +kernel
def t215273 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215273_ok : checkTreeNode 11 72 14 [1,9,8,6,0,7,4,0,3,2] [13,12] [] t215273 = true := by
  decide +kernel
def t215272 : CertTree := (.conflictDup 3 5 7 9)
theorem t215272_ok : checkTreeNode 11 72 14 [1,8,0,6,10,7,4,13,3,2] [12] [] t215272 = true := by
  decide +kernel
def t215271 : CertTree := (.conflictDup 1 3 4 7)
theorem t215271_ok : checkTreeNode 11 72 14 [1,8,13,6,10,7,4,0,3,2] [12] [] t215271 = true := by
  decide +kernel
def t215270 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215270_ok : checkTreeNode 11 72 14 [1,8,0,6,10,7,4,0,3,2] [13,12] [] t215270 = true := by
  decide +kernel
def t215269 : CertTree := (.conflictDup 1 3 7 10)
theorem t215269_ok : checkTreeNode 11 72 14 [1,8,10,6,0,7,4,13,3,2] [12] [] t215269 = true := by
  decide +kernel
def t215268 : CertTree := (.conflictDup 1 4 4 7)
theorem t215268_ok : checkTreeNode 11 72 14 [1,8,10,6,13,7,4,0,3,2] [12] [] t215268 = true := by
  decide +kernel
def t215267 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215267_ok : checkTreeNode 11 72 14 [1,8,10,6,0,7,4,0,3,2] [13,12] [] t215267 = true := by
  decide +kernel
def t215266 : CertTree := (.branch false t223837 [(2,t223838),(7,t223839)])
theorem t215266_ok : checkTreeNode 11 72 14 [1,9,0,6,7,8,4,0,3,2] [11] [] t215266 = true := by
  dsimp only [t215266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223837_ok,t223838_ok,t223839_ok]
  decide +kernel
def t215265 : CertTree := (.branch false t223834 [(4,t223835),(7,t223836)])
theorem t215265_ok : checkTreeNode 11 72 14 [1,9,7,6,0,8,4,0,3,2] [11] [] t215265 = true := by
  dsimp only [t215265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223834_ok,t223835_ok,t223836_ok]
  decide +kernel
def t215264 : CertTree := (.conflictDup 0 3 7 9)
theorem t215264_ok : checkTreeNode 11 72 14 [1,9,6,8,0,7,4,13,3,2] [12] [] t215264 = true := by
  decide +kernel
def t215263 : CertTree := (.conflictDup 0 4 4 7)
theorem t215263_ok : checkTreeNode 11 72 14 [1,9,6,8,13,7,4,0,3,2] [12] [] t215263 = true := by
  decide +kernel
def t215262 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215262_ok : checkTreeNode 11 72 14 [1,9,6,8,0,7,4,0,3,2] [13,12] [] t215262 = true := by
  decide +kernel
def t215261 : CertTree := (.conflictDup 2 4 7 10)
theorem t215261_ok : checkTreeNode 11 72 14 [1,8,6,12,10,7,4,13,3,2] [] [] t215261 = true := by
  decide +kernel
def t215260 : CertTree := (.advance 1 3 t223833)
theorem t215260_ok : checkTreeNode 11 72 14 [1,8,6,12,10,7,4,0,3,2] [13] [] t215260 = true := by
  dsimp only [t215260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223833_ok]
  decide +kernel
def t215259 : CertTree := (.conflictDup 4 6 6 8)
theorem t215259_ok : checkTreeNode 11 72 14 [1,8,6,0,10,7,4,13,3,2] [12] [] t215259 = true := by
  decide +kernel
def t215258 : CertTree := (.advance 1 3 t223832)
theorem t215258_ok : checkTreeNode 11 72 14 [1,8,6,13,10,7,4,0,3,2] [12] [] t215258 = true := by
  dsimp only [t215258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223832_ok]
  decide +kernel
def t215257 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t215257_ok : checkTreeNode 11 72 14 [1,8,6,0,10,7,4,0,3,2] [13,12] [] t215257 = true := by
  decide +kernel
def t215256 : CertTree := (.conflictDup 2 4 7 9)
theorem t215256_ok : checkTreeNode 11 72 14 [1,8,6,10,12,7,4,13,3,2] [] [] t215256 = true := by
  decide +kernel
def t215255 : CertTree := (.advance 1 3 t223831)
theorem t215255_ok : checkTreeNode 11 72 14 [1,8,6,10,12,7,4,0,3,2] [13] [] t215255 = true := by
  dsimp only [t215255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223831_ok]
  decide +kernel
def t215254 : CertTree := (.conflictDup 2 4 7 9)
theorem t215254_ok : checkTreeNode 11 72 14 [1,8,6,10,0,7,4,13,3,2] [12] [] t215254 = true := by
  decide +kernel
def t215253 : CertTree := (.conflictDup 1 4 4 7)
theorem t215253_ok : checkTreeNode 11 72 14 [1,8,6,10,13,7,4,0,3,2] [12] [] t215253 = true := by
  decide +kernel
def t215252 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t215252_ok : checkTreeNode 11 72 14 [1,8,6,10,0,7,4,0,3,2] [13,12] [] t215252 = true := by
  decide +kernel
def t215251 : CertTree := (.conflictDup 1 3 7 9)
theorem t215251_ok : checkTreeNode 11 72 14 [1,10,6,0,7,8,4,13,3,2] [9] [] t215251 = true := by
  decide +kernel
def t215250 : CertTree := (.conflictDup 2 4 4 7)
theorem t215250_ok : checkTreeNode 11 72 14 [1,10,6,13,7,8,4,0,3,2] [9] [] t215250 = true := by
  decide +kernel
def t215249 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t215249_ok : checkTreeNode 11 72 14 [1,10,6,0,7,8,4,0,3,2] [13,9] [] t215249 = true := by
  decide +kernel
def t215248 : CertTree := (.branch false t223828 [(4,t223829),(7,t223830)])
theorem t215248_ok : checkTreeNode 11 72 14 [1,9,6,7,0,8,4,0,3,2] [11] [] t215248 = true := by
  dsimp only [t215248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223828_ok,t223829_ok,t223830_ok]
  decide +kernel
def t197608 : CertTree := (.conflictDup 4 6 7 9)
theorem t197608_ok : checkTreeNode 11 72 13 [1,9,0,6,8,7,4,12,3,2] [] [] t197608 = true := by
  decide +kernel
def t197607 : CertTree := (.conflictDup 1 3 3 6)
theorem t197607_ok : checkTreeNode 11 72 13 [1,9,12,6,8,7,4,0,3,2] [] [] t197607 = true := by
  decide +kernel
def t197606 : CertTree := (.branch false t215276 [(2,t215277),(7,t215278)])
theorem t197606_ok : checkTreeNode 11 72 13 [1,9,0,6,8,7,4,0,3,2] [12] [] t197606 = true := by
  dsimp only [t197606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215276_ok,t215277_ok,t215278_ok]
  decide +kernel
def t197605 : CertTree := (.conflictDup 1 3 7 10)
theorem t197605_ok : checkTreeNode 11 72 13 [1,9,8,6,0,7,4,12,3,2] [] [] t197605 = true := by
  decide +kernel
def t197604 : CertTree := (.conflictDup 1 4 4 7)
theorem t197604_ok : checkTreeNode 11 72 13 [1,9,8,6,12,7,4,0,3,2] [] [] t197604 = true := by
  decide +kernel
def t197603 : CertTree := (.branch false t215273 [(4,t215274),(7,t215275)])
theorem t197603_ok : checkTreeNode 11 72 13 [1,9,8,6,0,7,4,0,3,2] [12] [] t197603 = true := by
  dsimp only [t197603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215273_ok,t215274_ok,t215275_ok]
  decide +kernel
def t197602 : CertTree := (.conflictDup 4 6 6 10)
theorem t197602_ok : checkTreeNode 11 72 13 [1,8,0,6,12,7,4,10,3,2] [] [] t197602 = true := by
  decide +kernel
def t197601 : CertTree := (.conflictDup 1 4 5 10)
theorem t197601_ok : checkTreeNode 11 72 13 [1,8,12,6,0,7,4,10,3,2] [] [] t197601 = true := by
  decide +kernel
def t197600 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197600_ok : checkTreeNode 11 72 13 [1,8,0,6,0,7,4,10,3,2] [12] [] t197600 = true := by
  decide +kernel
def t197599 : CertTree := (.conflictDup 4 6 7 10)
theorem t197599_ok : checkTreeNode 11 72 13 [1,8,0,6,10,7,4,12,3,2] [] [] t197599 = true := by
  decide +kernel
def t197598 : CertTree := (.conflictDup 0 3 4 7)
theorem t197598_ok : checkTreeNode 11 72 13 [1,8,12,6,10,7,4,0,3,2] [] [] t197598 = true := by
  decide +kernel
def t197597 : CertTree := (.branch false t215270 [(2,t215271),(7,t215272)])
theorem t197597_ok : checkTreeNode 11 72 13 [1,8,0,6,10,7,4,0,3,2] [12] [] t197597 = true := by
  dsimp only [t197597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215270_ok,t215271_ok,t215272_ok]
  decide +kernel
def t197596 : CertTree := (.conflictDup 0 3 6 9)
theorem t197596_ok : checkTreeNode 11 72 13 [1,8,10,6,0,7,4,12,3,2] [] [] t197596 = true := by
  decide +kernel
def t197595 : CertTree := (.conflictDup 0 3 4 6)
theorem t197595_ok : checkTreeNode 11 72 13 [1,8,10,6,12,7,4,0,3,2] [] [] t197595 = true := by
  decide +kernel
def t197594 : CertTree := (.branch false t215267 [(4,t215268),(7,t215269)])
theorem t197594_ok : checkTreeNode 11 72 13 [1,8,10,6,0,7,4,0,3,2] [12] [] t197594 = true := by
  dsimp only [t197594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215267_ok,t215268_ok,t215269_ok]
  decide +kernel
def t197593 : CertTree := (.advance 3 5 t215266)
theorem t197593_ok : checkTreeNode 11 72 13 [1,9,0,6,7,8,4,0,3,2] [11] [] t197593 = true := by
  dsimp only [t197593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215266_ok]
  decide +kernel
def t197592 : CertTree := (.conflictDup 4 6 7 10)
theorem t197592_ok : checkTreeNode 11 72 13 [1,8,0,6,7,10,4,12,3,2] [11] [] t197592 = true := by
  decide +kernel
def t197591 : CertTree := (.conflictDup 0 3 4 7)
theorem t197591_ok : checkTreeNode 11 72 13 [1,8,12,6,7,10,4,0,3,2] [11] [] t197591 = true := by
  decide +kernel
def t197590 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197590_ok : checkTreeNode 11 72 13 [1,8,0,6,7,10,4,0,3,2] [12,11] [] t197590 = true := by
  decide +kernel
def t197589 : CertTree := (.conflictDup 5 7 7 9)
theorem t197589_ok : checkTreeNode 11 72 13 [1,8,0,6,7,11,4,12,3,2] [10] [] t197589 = true := by
  decide +kernel
def t197588 : CertTree := (.conflictDup 2 4 4 6)
theorem t197588_ok : checkTreeNode 11 72 13 [1,8,12,6,7,11,4,0,3,2] [10] [] t197588 = true := by
  decide +kernel
def t197587 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197587_ok : checkTreeNode 11 72 13 [1,8,0,6,7,11,4,0,3,2] [12,10] [] t197587 = true := by
  decide +kernel
def t197586 : CertTree := (.advance 2 4 t215265)
theorem t197586_ok : checkTreeNode 11 72 13 [1,9,7,6,0,8,4,0,3,2] [11] [] t197586 = true := by
  dsimp only [t197586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215265_ok]
  decide +kernel
def t197585 : CertTree := (.conflictDup 4 6 6 9)
theorem t197585_ok : checkTreeNode 11 72 13 [1,7,0,6,10,9,4,12,3,2] [11] [] t197585 = true := by
  decide +kernel
def t197584 : CertTree := (.conflictDup 1 3 4 6)
theorem t197584_ok : checkTreeNode 11 72 13 [1,7,12,6,10,9,4,0,3,2] [11] [] t197584 = true := by
  decide +kernel
def t197583 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197583_ok : checkTreeNode 11 72 13 [1,7,0,6,10,9,4,0,3,2] [12,11] [] t197583 = true := by
  decide +kernel
def t197582 : CertTree := (.conflictDup 1 3 7 10)
theorem t197582_ok : checkTreeNode 11 72 13 [1,7,10,6,0,9,4,12,3,2] [11] [] t197582 = true := by
  decide +kernel
def t197581 : CertTree := (.conflictDup 0 3 3 5)
theorem t197581_ok : checkTreeNode 11 72 13 [1,7,10,6,12,9,4,0,3,2] [11] [] t197581 = true := by
  decide +kernel
def t197580 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197580_ok : checkTreeNode 11 72 13 [1,7,10,6,0,9,4,0,3,2] [12,11] [] t197580 = true := by
  decide +kernel
def t197579 : CertTree := (.conflictDup 3 5 7 10)
theorem t197579_ok : checkTreeNode 11 72 13 [1,7,0,6,11,9,4,12,3,2] [10] [] t197579 = true := by
  decide +kernel
def t197578 : CertTree := (.conflictDup 0 3 4 6)
theorem t197578_ok : checkTreeNode 11 72 13 [1,7,12,6,11,9,4,0,3,2] [10] [] t197578 = true := by
  decide +kernel
def t197577 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197577_ok : checkTreeNode 11 72 13 [1,7,0,6,11,9,4,0,3,2] [12,10] [] t197577 = true := by
  decide +kernel
def t197576 : CertTree := (.conflictDup 2 4 7 10)
theorem t197576_ok : checkTreeNode 11 72 13 [1,7,11,6,0,9,4,12,3,2] [10] [] t197576 = true := by
  decide +kernel
def t197575 : CertTree := (.conflictDup 0 4 4 7)
theorem t197575_ok : checkTreeNode 11 72 13 [1,7,11,6,12,9,4,0,3,2] [10] [] t197575 = true := by
  decide +kernel
def t197574 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197574_ok : checkTreeNode 11 72 13 [1,7,11,6,0,9,4,0,3,2] [12,10] [] t197574 = true := by
  decide +kernel
def t197573 : CertTree := (.conflictDup 3 5 7 9)
theorem t197573_ok : checkTreeNode 11 72 13 [1,7,0,6,9,10,4,12,3,2] [11] [] t197573 = true := by
  decide +kernel
def t197572 : CertTree := (.conflictDup 1 3 4 6)
theorem t197572_ok : checkTreeNode 11 72 13 [1,7,12,6,9,10,4,0,3,2] [11] [] t197572 = true := by
  decide +kernel
def t197571 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197571_ok : checkTreeNode 11 72 13 [1,7,0,6,9,10,4,0,3,2] [12,11] [] t197571 = true := by
  decide +kernel
def t197570 : CertTree := (.conflictDup 1 3 7 10)
theorem t197570_ok : checkTreeNode 11 72 13 [1,7,10,6,9,0,4,12,3,2] [11] [] t197570 = true := by
  decide +kernel
def t197569 : CertTree := (.conflictDup 2 4 5 7)
theorem t197569_ok : checkTreeNode 11 72 13 [1,7,10,6,9,12,4,0,3,2] [11] [] t197569 = true := by
  decide +kernel
def t197568 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197568_ok : checkTreeNode 11 72 13 [1,7,10,6,9,0,4,0,3,2] [12,11] [] t197568 = true := by
  decide +kernel
def t197567 : CertTree := (.conflictDup 2 4 7 10)
theorem t197567_ok : checkTreeNode 11 72 13 [1,7,11,6,9,0,4,12,3,2] [10] [] t197567 = true := by
  decide +kernel
def t197566 : CertTree := (.conflictDup 0 4 4 7)
theorem t197566_ok : checkTreeNode 11 72 13 [1,7,11,6,9,12,4,0,3,2] [10] [] t197566 = true := by
  decide +kernel
def t197565 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197565_ok : checkTreeNode 11 72 13 [1,7,11,6,9,0,4,0,3,2] [12,10] [] t197565 = true := by
  decide +kernel
def t197564 : CertTree := (.conflictDup 0 3 7 10)
theorem t197564_ok : checkTreeNode 11 72 13 [1,7,9,6,0,10,4,12,3,2] [11] [] t197564 = true := by
  decide +kernel
def t197563 : CertTree := (.conflictDup 1 4 4 6)
theorem t197563_ok : checkTreeNode 11 72 13 [1,7,9,6,12,10,4,0,3,2] [11] [] t197563 = true := by
  decide +kernel
def t197562 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197562_ok : checkTreeNode 11 72 13 [1,7,9,6,0,10,4,0,3,2] [12,11] [] t197562 = true := by
  decide +kernel
def t197561 : CertTree := (.conflictDup 3 5 7 10)
theorem t197561_ok : checkTreeNode 11 72 13 [1,7,0,6,11,10,4,12,3,2] [9] [] t197561 = true := by
  decide +kernel
def t197560 : CertTree := (.conflictDup 1 4 4 7)
theorem t197560_ok : checkTreeNode 11 72 13 [1,7,12,6,11,10,4,0,3,2] [9] [] t197560 = true := by
  decide +kernel
def t197559 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197559_ok : checkTreeNode 11 72 13 [1,7,0,6,11,10,4,0,3,2] [12,9] [] t197559 = true := by
  decide +kernel
def t197558 : CertTree := (.conflictDup 2 4 7 10)
theorem t197558_ok : checkTreeNode 11 72 13 [1,7,11,6,0,10,4,12,3,2] [9] [] t197558 = true := by
  decide +kernel
def t197557 : CertTree := (.conflictDup 1 3 3 5)
theorem t197557_ok : checkTreeNode 11 72 13 [1,7,11,6,12,10,4,0,3,2] [9] [] t197557 = true := by
  decide +kernel
def t197556 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t197556_ok : checkTreeNode 11 72 13 [1,7,11,6,0,10,4,0,3,2] [12,9] [] t197556 = true := by
  decide +kernel
def t197555 : CertTree := (.conflictDup 5 7 7 9)
theorem t197555_ok : checkTreeNode 11 72 13 [1,7,0,6,10,11,4,12,3,2] [9] [] t197555 = true := by
  decide +kernel
def t197554 : CertTree := (.conflictDup 1 4 4 7)
theorem t197554_ok : checkTreeNode 11 72 13 [1,7,12,6,10,11,4,0,3,2] [9] [] t197554 = true := by
  decide +kernel
def t197553 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197553_ok : checkTreeNode 11 72 13 [1,7,0,6,10,11,4,0,3,2] [12,9] [] t197553 = true := by
  decide +kernel
def t197552 : CertTree := (.conflictDup 1 3 7 9)
theorem t197552_ok : checkTreeNode 11 72 13 [1,9,6,8,0,7,4,12,3,2] [] [] t197552 = true := by
  decide +kernel
def t197551 : CertTree := (.conflictDup 1 4 4 7)
theorem t197551_ok : checkTreeNode 11 72 13 [1,9,6,8,12,7,4,0,3,2] [] [] t197551 = true := by
  decide +kernel
def t197550 : CertTree := (.branch false t215262 [(4,t215263),(7,t215264)])
theorem t197550_ok : checkTreeNode 11 72 13 [1,9,6,8,0,7,4,0,3,2] [12] [] t197550 = true := by
  dsimp only [t197550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215262_ok,t215263_ok,t215264_ok]
  decide +kernel
def t197549 : CertTree := (.conflictDup 4 6 7 10)
theorem t197549_ok : checkTreeNode 11 72 13 [1,8,6,0,10,7,4,12,3,2] [] [] t197549 = true := by
  decide +kernel
def t197548 : CertTree := (.branch false t215260 [(7,t215261)])
theorem t197548_ok : checkTreeNode 11 72 13 [1,8,6,12,10,7,4,0,3,2] [] [] t197548 = true := by
  dsimp only [t197548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215260_ok,t215261_ok]
  decide +kernel
def t197547 : CertTree := (.branch false t215257 [(3,t215258),(7,t215259)])
theorem t197547_ok : checkTreeNode 11 72 13 [1,8,6,0,10,7,4,0,3,2] [12] [] t197547 = true := by
  dsimp only [t197547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215257_ok,t215258_ok,t215259_ok]
  decide +kernel
def t197546 : CertTree := (.conflictDup 0 3 7 9)
theorem t197546_ok : checkTreeNode 11 72 13 [1,8,6,10,0,7,4,12,3,2] [] [] t197546 = true := by
  decide +kernel
def t197545 : CertTree := (.branch false t215255 [(7,t215256)])
theorem t197545_ok : checkTreeNode 11 72 13 [1,8,6,10,12,7,4,0,3,2] [] [] t197545 = true := by
  dsimp only [t197545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215255_ok,t215256_ok]
  decide +kernel
def t197544 : CertTree := (.branch false t215252 [(4,t215253),(7,t215254)])
theorem t197544_ok : checkTreeNode 11 72 13 [1,8,6,10,0,7,4,0,3,2] [12] [] t197544 = true := by
  dsimp only [t197544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215252_ok,t215253_ok,t215254_ok]
  decide +kernel
def t197543 : CertTree := (.branch false t215249 [(3,t215250),(7,t215251)])
theorem t197543_ok : checkTreeNode 11 72 13 [1,10,6,0,7,8,4,0,3,2] [9] [] t197543 = true := by
  dsimp only [t197543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215249_ok,t215250_ok,t215251_ok]
  decide +kernel
def t197542 : CertTree := (.conflictDup 3 5 7 10)
theorem t197542_ok : checkTreeNode 11 72 13 [1,8,6,10,7,0,4,12,3,2] [11] [] t197542 = true := by
  decide +kernel
def t197541 : CertTree := (.conflictDup 2 4 5 7)
theorem t197541_ok : checkTreeNode 11 72 13 [1,8,6,10,7,12,4,0,3,2] [11] [] t197541 = true := by
  decide +kernel
def t197540 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t197540_ok : checkTreeNode 11 72 13 [1,8,6,10,7,0,4,0,3,2] [12,11] [] t197540 = true := by
  decide +kernel
def t197539 : CertTree := (.advance 2 4 t215248)
theorem t197539_ok : checkTreeNode 11 72 13 [1,9,6,7,0,8,4,0,3,2] [11] [] t197539 = true := by
  dsimp only [t197539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215248_ok]
  decide +kernel
def t169376 : CertTree := (.branch false t197606 [(2,t197607),(7,t197608)])
theorem t169376_ok : checkTreeNode 11 72 12 [1,9,0,6,8,7,4,0,3,2] [] [] t169376 = true := by
  dsimp only [t169376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197606_ok,t197607_ok,t197608_ok]
  decide +kernel
def t169375 : CertTree := (.branch false t197603 [(4,t197604),(7,t197605)])
theorem t169375_ok : checkTreeNode 11 72 12 [1,9,8,6,0,7,4,0,3,2] [] [] t169375 = true := by
  dsimp only [t169375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197603_ok,t197604_ok,t197605_ok]
  decide +kernel
def t169374 : CertTree := (.branch false t197600 [(2,t197601),(4,t197602)])
theorem t169374_ok : checkTreeNode 11 72 12 [1,8,0,6,0,7,4,10,3,2] [] [] t169374 = true := by
  dsimp only [t169374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197600_ok,t197601_ok,t197602_ok]
  decide +kernel
def t169373 : CertTree := (.branch false t197597 [(2,t197598),(7,t197599)])
theorem t169373_ok : checkTreeNode 11 72 12 [1,8,0,6,10,7,4,0,3,2] [] [] t169373 = true := by
  dsimp only [t169373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197597_ok,t197598_ok,t197599_ok]
  decide +kernel
def t169372 : CertTree := (.branch false t197594 [(4,t197595),(7,t197596)])
theorem t169372_ok : checkTreeNode 11 72 12 [1,8,10,6,0,7,4,0,3,2] [] [] t169372 = true := by
  dsimp only [t169372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197594_ok,t197595_ok,t197596_ok]
  decide +kernel
def t169371 : CertTree := (.conflictDup 4 6 6 8)
theorem t169371_ok : checkTreeNode 11 72 12 [1,9,0,6,7,8,4,11,3,2] [] [] t169371 = true := by
  decide +kernel
def t169370 : CertTree := (.conflictDup 0 3 3 6)
theorem t169370_ok : checkTreeNode 11 72 12 [1,9,11,6,7,8,4,0,3,2] [] [] t169370 = true := by
  decide +kernel
def t169369 : CertTree := (.advance 5 7 t197593)
theorem t169369_ok : checkTreeNode 11 72 12 [1,9,0,6,7,8,4,0,3,2] [11] [] t169369 = true := by
  dsimp only [t169369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197593_ok]
  decide +kernel
def t169368 : CertTree := (.conflictDup 2 4 7 9)
theorem t169368_ok : checkTreeNode 11 72 12 [1,9,8,6,7,0,4,11,3,2] [] [] t169368 = true := by
  decide +kernel
def t169367 : CertTree := (.conflictDup 0 3 4 6)
theorem t169367_ok : checkTreeNode 11 72 12 [1,9,8,6,7,11,4,0,3,2] [] [] t169367 = true := by
  decide +kernel
def t169366 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t169366_ok : checkTreeNode 11 72 12 [1,9,8,6,7,0,4,0,3,2] [11] [] t169366 = true := by
  decide +kernel
def t169365 : CertTree := (.conflictDup 5 7 7 9)
theorem t169365_ok : checkTreeNode 11 72 12 [1,8,0,6,7,10,4,11,3,2] [] [] t169365 = true := by
  decide +kernel
def t169364 : CertTree := (.conflictDup 2 4 4 6)
theorem t169364_ok : checkTreeNode 11 72 12 [1,8,11,6,7,10,4,0,3,2] [] [] t169364 = true := by
  decide +kernel
def t169363 : CertTree := (.branch false t197590 [(2,t197591),(7,t197592)])
theorem t169363_ok : checkTreeNode 11 72 12 [1,8,0,6,7,10,4,0,3,2] [11] [] t169363 = true := by
  dsimp only [t169363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197590_ok,t197591_ok,t197592_ok]
  decide +kernel
def t169362 : CertTree := (.conflictDup 2 4 7 10)
theorem t169362_ok : checkTreeNode 11 72 12 [1,8,10,6,7,0,4,11,3,2] [] [] t169362 = true := by
  decide +kernel
def t169361 : CertTree := (.conflictDup 1 3 4 6)
theorem t169361_ok : checkTreeNode 11 72 12 [1,8,10,6,7,11,4,0,3,2] [] [] t169361 = true := by
  decide +kernel
def t169360 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t169360_ok : checkTreeNode 11 72 12 [1,8,10,6,7,0,4,0,3,2] [11] [] t169360 = true := by
  decide +kernel
def t169359 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t169359_ok : checkTreeNode 11 72 12 [1,8,0,6,7,0,4,11,3,2] [10] [] t169359 = true := by
  decide +kernel
def t169358 : CertTree := (.branch false t197587 [(2,t197588),(7,t197589)])
theorem t169358_ok : checkTreeNode 11 72 12 [1,8,0,6,7,11,4,0,3,2] [10] [] t169358 = true := by
  dsimp only [t169358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197587_ok,t197588_ok,t197589_ok]
  decide +kernel
def t169357 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t169357_ok : checkTreeNode 11 72 12 [1,8,11,6,7,0,4,0,3,2] [10] [] t169357 = true := by
  decide +kernel
def t169356 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t169356_ok : checkTreeNode 11 72 12 [1,8,0,6,7,0,4,0,3,2] [11,10] [] t169356 = true := by
  decide +kernel
def t169355 : CertTree := (.conflictDup 1 3 7 10)
theorem t169355_ok : checkTreeNode 11 72 12 [1,9,7,6,0,8,4,11,3,2] [] [] t169355 = true := by
  decide +kernel
def t169354 : CertTree := (.conflictDup 0 4 4 7)
theorem t169354_ok : checkTreeNode 11 72 12 [1,9,7,6,11,8,4,0,3,2] [] [] t169354 = true := by
  decide +kernel
def t169353 : CertTree := (.advance 5 7 t197586)
theorem t169353_ok : checkTreeNode 11 72 12 [1,9,7,6,0,8,4,0,3,2] [11] [] t169353 = true := by
  dsimp only [t169353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197586_ok]
  decide +kernel
def t169352 : CertTree := (.conflictDup 1 3 7 10)
theorem t169352_ok : checkTreeNode 11 72 12 [1,9,7,6,8,0,4,11,3,2] [] [] t169352 = true := by
  decide +kernel
def t169351 : CertTree := (.conflictDup 0 4 4 7)
theorem t169351_ok : checkTreeNode 11 72 12 [1,9,7,6,8,11,4,0,3,2] [] [] t169351 = true := by
  decide +kernel
def t169350 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t169350_ok : checkTreeNode 11 72 12 [1,9,7,6,8,0,4,0,3,2] [11] [] t169350 = true := by
  decide +kernel
def t169349 : CertTree := (.conflictDup 0 3 7 10)
theorem t169349_ok : checkTreeNode 11 72 12 [1,8,7,6,0,10,4,11,3,2] [] [] t169349 = true := by
  decide +kernel
def t169348 : CertTree := (.conflictDup 1 4 4 6)
theorem t169348_ok : checkTreeNode 11 72 12 [1,8,7,6,11,10,4,0,3,2] [] [] t169348 = true := by
  decide +kernel
def t169347 : CertTree := (.dual 6 [(1,p 0x2a520e3c62902946)] [])
theorem t169347_ok : checkTreeNode 11 72 12 [1,8,7,6,0,10,4,0,3,2] [11] [] t169347 = true := by
  decide +kernel
def t169346 : CertTree := (.conflictDup 3 5 7 10)
theorem t169346_ok : checkTreeNode 11 72 12 [1,7,0,6,10,9,4,11,3,2] [] [] t169346 = true := by
  decide +kernel
def t169345 : CertTree := (.conflictDup 0 3 4 6)
theorem t169345_ok : checkTreeNode 11 72 12 [1,7,11,6,10,9,4,0,3,2] [] [] t169345 = true := by
  decide +kernel
def t169344 : CertTree := (.branch false t197583 [(2,t197584),(7,t197585)])
theorem t169344_ok : checkTreeNode 11 72 12 [1,7,0,6,10,9,4,0,3,2] [11] [] t169344 = true := by
  dsimp only [t169344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197583_ok,t197584_ok,t197585_ok]
  decide +kernel
def t169343 : CertTree := (.conflictDup 2 4 7 10)
theorem t169343_ok : checkTreeNode 11 72 12 [1,7,10,6,0,9,4,11,3,2] [] [] t169343 = true := by
  decide +kernel
def t169342 : CertTree := (.conflictDup 0 4 4 7)
theorem t169342_ok : checkTreeNode 11 72 12 [1,7,10,6,11,9,4,0,3,2] [] [] t169342 = true := by
  decide +kernel
def t169341 : CertTree := (.branch false t197580 [(4,t197581),(7,t197582)])
theorem t169341_ok : checkTreeNode 11 72 12 [1,7,10,6,0,9,4,0,3,2] [11] [] t169341 = true := by
  dsimp only [t169341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197580_ok,t197581_ok,t197582_ok]
  decide +kernel
def t169340 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t169340_ok : checkTreeNode 11 72 12 [1,7,0,6,0,9,4,11,3,2] [10] [] t169340 = true := by
  decide +kernel
def t169339 : CertTree := (.branch false t197577 [(2,t197578),(7,t197579)])
theorem t169339_ok : checkTreeNode 11 72 12 [1,7,0,6,11,9,4,0,3,2] [10] [] t169339 = true := by
  dsimp only [t169339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197577_ok,t197578_ok,t197579_ok]
  decide +kernel
def t169338 : CertTree := (.branch false t197574 [(4,t197575),(7,t197576)])
theorem t169338_ok : checkTreeNode 11 72 12 [1,7,11,6,0,9,4,0,3,2] [10] [] t169338 = true := by
  dsimp only [t169338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197574_ok,t197575_ok,t197576_ok]
  decide +kernel
def t169337 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t169337_ok : checkTreeNode 11 72 12 [1,7,0,6,0,9,4,0,3,2] [11,10] [] t169337 = true := by
  decide +kernel
def t169336 : CertTree := (.conflictDup 5 7 7 9)
theorem t169336_ok : checkTreeNode 11 72 12 [1,7,0,6,9,10,4,11,3,2] [] [] t169336 = true := by
  decide +kernel
def t169335 : CertTree := (.conflictDup 0 3 4 6)
theorem t169335_ok : checkTreeNode 11 72 12 [1,7,11,6,9,10,4,0,3,2] [] [] t169335 = true := by
  decide +kernel
def t169334 : CertTree := (.branch false t197571 [(2,t197572),(7,t197573)])
theorem t169334_ok : checkTreeNode 11 72 12 [1,7,0,6,9,10,4,0,3,2] [11] [] t169334 = true := by
  dsimp only [t169334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197571_ok,t197572_ok,t197573_ok]
  decide +kernel
def t169333 : CertTree := (.conflictDup 2 4 7 10)
theorem t169333_ok : checkTreeNode 11 72 12 [1,7,10,6,9,0,4,11,3,2] [] [] t169333 = true := by
  decide +kernel
def t169332 : CertTree := (.conflictDup 3 5 5 7)
theorem t169332_ok : checkTreeNode 11 72 12 [1,7,10,6,9,11,4,0,3,2] [] [] t169332 = true := by
  decide +kernel
def t169331 : CertTree := (.branch false t197568 [(5,t197569),(7,t197570)])
theorem t169331_ok : checkTreeNode 11 72 12 [1,7,10,6,9,0,4,0,3,2] [11] [] t169331 = true := by
  dsimp only [t169331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197568_ok,t197569_ok,t197570_ok]
  decide +kernel
def t169330 : CertTree := (.conflictDup 3 5 6 8)
theorem t169330_ok : checkTreeNode 11 72 12 [1,7,0,6,9,0,4,11,3,2] [10] [] t169330 = true := by
  decide +kernel
def t169329 : CertTree := (.conflictDup 3 5 5 7)
theorem t169329_ok : checkTreeNode 11 72 12 [1,7,0,6,9,11,4,0,3,2] [10] [] t169329 = true := by
  decide +kernel
def t169328 : CertTree := (.branch false t197565 [(5,t197566),(7,t197567)])
theorem t169328_ok : checkTreeNode 11 72 12 [1,7,11,6,9,0,4,0,3,2] [10] [] t169328 = true := by
  dsimp only [t169328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197565_ok,t197566_ok,t197567_ok]
  decide +kernel
def t169327 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t169327_ok : checkTreeNode 11 72 12 [1,7,0,6,9,0,4,0,3,2] [11,10] [] t169327 = true := by
  decide +kernel
def t169326 : CertTree := (.conflictDup 1 3 7 10)
theorem t169326_ok : checkTreeNode 11 72 12 [1,7,9,6,0,10,4,11,3,2] [] [] t169326 = true := by
  decide +kernel
def t169325 : CertTree := (.conflictDup 0 3 3 5)
theorem t169325_ok : checkTreeNode 11 72 12 [1,7,9,6,11,10,4,0,3,2] [] [] t169325 = true := by
  decide +kernel
def t169324 : CertTree := (.branch false t197562 [(4,t197563),(7,t197564)])
theorem t169324_ok : checkTreeNode 11 72 12 [1,7,9,6,0,10,4,0,3,2] [11] [] t169324 = true := by
  dsimp only [t169324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197562_ok,t197563_ok,t197564_ok]
  decide +kernel
def t169323 : CertTree := (.conflictDup 5 7 7 9)
theorem t169323_ok : checkTreeNode 11 72 12 [1,7,0,6,0,10,4,11,3,2] [9] [] t169323 = true := by
  decide +kernel
def t169322 : CertTree := (.branch false t197559 [(2,t197560),(7,t197561)])
theorem t169322_ok : checkTreeNode 11 72 12 [1,7,0,6,11,10,4,0,3,2] [9] [] t169322 = true := by
  dsimp only [t169322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197559_ok,t197560_ok,t197561_ok]
  decide +kernel
def t169321 : CertTree := (.branch false t197556 [(4,t197557),(7,t197558)])
theorem t169321_ok : checkTreeNode 11 72 12 [1,7,11,6,0,10,4,0,3,2] [9] [] t169321 = true := by
  dsimp only [t169321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197556_ok,t197557_ok,t197558_ok]
  decide +kernel
def t169320 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t169320_ok : checkTreeNode 11 72 12 [1,7,0,6,0,10,4,0,3,2] [11,9] [] t169320 = true := by
  decide +kernel
def t169319 : CertTree := (.conflictDup 3 5 7 10)
theorem t169319_ok : checkTreeNode 11 72 12 [1,7,0,6,10,0,4,11,3,2] [9] [] t169319 = true := by
  decide +kernel
def t169318 : CertTree := (.branch false t197553 [(2,t197554),(7,t197555)])
theorem t169318_ok : checkTreeNode 11 72 12 [1,7,0,6,10,11,4,0,3,2] [9] [] t169318 = true := by
  dsimp only [t169318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197553_ok,t197554_ok,t197555_ok]
  decide +kernel
def t169317 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t169317_ok : checkTreeNode 11 72 12 [1,7,11,6,10,0,4,0,3,2] [9] [] t169317 = true := by
  decide +kernel
def t169316 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t169316_ok : checkTreeNode 11 72 12 [1,7,0,6,10,0,4,0,3,2] [11,9] [] t169316 = true := by
  decide +kernel
def t169315 : CertTree := (.branch false t197550 [(4,t197551),(7,t197552)])
theorem t169315_ok : checkTreeNode 11 72 12 [1,9,6,8,0,7,4,0,3,2] [] [] t169315 = true := by
  dsimp only [t169315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197550_ok,t197551_ok,t197552_ok]
  decide +kernel
def t169314 : CertTree := (.branch false t197547 [(3,t197548),(7,t197549)])
theorem t169314_ok : checkTreeNode 11 72 12 [1,8,6,0,10,7,4,0,3,2] [] [] t169314 = true := by
  dsimp only [t169314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197547_ok,t197548_ok,t197549_ok]
  decide +kernel
def t169313 : CertTree := (.branch false t197544 [(4,t197545),(7,t197546)])
theorem t169313_ok : checkTreeNode 11 72 12 [1,8,6,10,0,7,4,0,3,2] [] [] t169313 = true := by
  dsimp only [t169313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197544_ok,t197545_ok,t197546_ok]
  decide +kernel
def t169312 : CertTree := (.advance 5 7 t197543)
theorem t169312_ok : checkTreeNode 11 72 12 [1,10,6,0,7,8,4,0,3,2] [9] [] t169312 = true := by
  dsimp only [t169312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197543_ok]
  decide +kernel
def t169311 : CertTree := (.conflictDup 2 4 7 10)
theorem t169311_ok : checkTreeNode 11 72 12 [1,8,6,10,7,0,4,11,3,2] [] [] t169311 = true := by
  decide +kernel
def t169310 : CertTree := (.conflictDup 0 3 5 7)
theorem t169310_ok : checkTreeNode 11 72 12 [1,8,6,10,7,11,4,0,3,2] [] [] t169310 = true := by
  decide +kernel
def t169309 : CertTree := (.branch false t197540 [(5,t197541),(7,t197542)])
theorem t169309_ok : checkTreeNode 11 72 12 [1,8,6,10,7,0,4,0,3,2] [11] [] t169309 = true := by
  dsimp only [t169309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197540_ok,t197541_ok,t197542_ok]
  decide +kernel
def t169308 : CertTree := (.conflictDup 1 3 7 9)
theorem t169308_ok : checkTreeNode 11 72 12 [1,8,6,0,7,0,4,11,3,2] [10] [] t169308 = true := by
  decide +kernel
def t169307 : CertTree := (.conflictDup 0 3 5 7)
theorem t169307_ok : checkTreeNode 11 72 12 [1,8,6,0,7,11,4,0,3,2] [10] [] t169307 = true := by
  decide +kernel
def t169306 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t169306_ok : checkTreeNode 11 72 12 [1,8,6,11,7,0,4,0,3,2] [10] [] t169306 = true := by
  decide +kernel
def t169305 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t169305_ok : checkTreeNode 11 72 12 [1,8,6,0,7,0,4,0,3,2] [11,10] [] t169305 = true := by
  decide +kernel
def t169304 : CertTree := (.conflictDup 0 3 7 10)
theorem t169304_ok : checkTreeNode 11 72 12 [1,9,6,7,0,8,4,11,3,2] [] [] t169304 = true := by
  decide +kernel
def t169303 : CertTree := (.conflictDup 0 4 4 7)
theorem t169303_ok : checkTreeNode 11 72 12 [1,9,6,7,11,8,4,0,3,2] [] [] t169303 = true := by
  decide +kernel
def t169302 : CertTree := (.advance 5 7 t197539)
theorem t169302_ok : checkTreeNode 11 72 12 [1,9,6,7,0,8,4,0,3,2] [11] [] t169302 = true := by
  dsimp only [t169302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197539_ok]
  decide +kernel
def t169301 : CertTree := (.conflictDup 1 3 7 9)
theorem t169301_ok : checkTreeNode 11 72 12 [1,8,6,7,10,0,4,11,3,2] [] [] t169301 = true := by
  decide +kernel
def t169300 : CertTree := (.conflictDup 0 3 5 7)
theorem t169300_ok : checkTreeNode 11 72 12 [1,8,6,7,10,11,4,0,3,2] [] [] t169300 = true := by
  decide +kernel
def t169299 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t169299_ok : checkTreeNode 11 72 12 [1,8,6,7,10,0,4,0,3,2] [11] [] t169299 = true := by
  decide +kernel
def t169298 : CertTree := (.conflictDup 2 4 7 10)
theorem t169298_ok : checkTreeNode 11 72 12 [1,7,6,10,9,0,4,11,3,2] [] [] t169298 = true := by
  decide +kernel
def t169297 : CertTree := (.conflictDup 0 4 4 7)
theorem t169297_ok : checkTreeNode 11 72 12 [1,7,6,10,9,11,4,0,3,2] [] [] t169297 = true := by
  decide +kernel
def t169296 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t169296_ok : checkTreeNode 11 72 12 [1,7,6,10,9,0,4,0,3,2] [11] [] t169296 = true := by
  decide +kernel
def t169295 : CertTree := (.conflictDup 0 3 7 9)
theorem t169295_ok : checkTreeNode 11 72 12 [1,7,6,9,10,0,4,11,3,2] [] [] t169295 = true := by
  decide +kernel
def t169294 : CertTree := (.conflictDup 2 4 5 7)
theorem t169294_ok : checkTreeNode 11 72 12 [1,7,6,9,10,11,4,0,3,2] [] [] t169294 = true := by
  decide +kernel
def t169293 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t169293_ok : checkTreeNode 11 72 12 [1,7,6,9,10,0,4,0,3,2] [11] [] t169293 = true := by
  decide +kernel
def t132631 : CertTree := (.advance 5 7 t169376)
theorem t132631_ok : checkTreeNode 11 72 11 [1,9,0,6,8,7,4,0,3,2] [] [] t132631 = true := by
  dsimp only [t132631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169376_ok]
  decide +kernel
def t132630 : CertTree := (.conflictDup 3 5 7 10)
theorem t132630_ok : checkTreeNode 11 72 11 [1,0,8,6,9,7,4,10,3,2] [] [] t132630 = true := by
  decide +kernel
def t132629 : CertTree := (.conflictDup 0 2 5 7)
theorem t132629_ok : checkTreeNode 11 72 11 [1,10,8,6,9,7,4,0,3,2] [] [] t132629 = true := by
  decide +kernel
def t132628 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132628_ok : checkTreeNode 11 72 11 [1,0,8,6,9,7,4,0,3,2] [10] [] t132628 = true := by
  decide +kernel
def t132627 : CertTree := (.advance 5 7 t169375)
theorem t132627_ok : checkTreeNode 11 72 11 [1,9,8,6,0,7,4,0,3,2] [] [] t132627 = true := by
  dsimp only [t132627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169375_ok]
  decide +kernel
def t132626 : CertTree := (.advance 5 7 t169374)
theorem t132626_ok : checkTreeNode 11 72 11 [1,8,0,6,0,7,4,10,3,2] [] [] t132626 = true := by
  dsimp only [t132626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169374_ok]
  decide +kernel
def t132625 : CertTree := (.advance 5 7 t169373)
theorem t132625_ok : checkTreeNode 11 72 11 [1,8,0,6,10,7,4,0,3,2] [] [] t132625 = true := by
  dsimp only [t132625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169373_ok]
  decide +kernel
def t132624 : CertTree := (.advance 5 7 t169372)
theorem t132624_ok : checkTreeNode 11 72 11 [1,8,10,6,0,7,4,0,3,2] [] [] t132624 = true := by
  dsimp only [t132624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169372_ok]
  decide +kernel
def t132623 : CertTree := (.dual 9 [(1,p 0x2a520e29061e39482c418820c2),(2,p 0x529418c6)] [])
theorem t132623_ok : checkTreeNode 11 72 11 [1,8,0,6,0,7,4,0,3,2] [10] [] t132623 = true := by
  decide +kernel
def t132622 : CertTree := (.branch false t169369 [(2,t169370),(7,t169371)])
theorem t132622_ok : checkTreeNode 11 72 11 [1,9,0,6,7,8,4,0,3,2] [] [] t132622 = true := by
  dsimp only [t132622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169369_ok,t169370_ok,t169371_ok]
  decide +kernel
def t132621 : CertTree := (.branch false t169366 [(5,t169367),(7,t169368)])
theorem t132621_ok : checkTreeNode 11 72 11 [1,9,8,6,7,0,4,0,3,2] [] [] t132621 = true := by
  dsimp only [t132621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169366_ok,t169367_ok,t169368_ok]
  decide +kernel
def t132620 : CertTree := (.conflictDup 3 5 7 9)
theorem t132620_ok : checkTreeNode 11 72 11 [1,8,0,6,7,0,4,10,3,2] [] [] t132620 = true := by
  decide +kernel
def t132619 : CertTree := (.branch false t169363 [(2,t169364),(7,t169365)])
theorem t132619_ok : checkTreeNode 11 72 11 [1,8,0,6,7,10,4,0,3,2] [] [] t132619 = true := by
  dsimp only [t132619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169363_ok,t169364_ok,t169365_ok]
  decide +kernel
def t132618 : CertTree := (.branch false t169360 [(5,t169361),(7,t169362)])
theorem t132618_ok : checkTreeNode 11 72 11 [1,8,10,6,7,0,4,0,3,2] [] [] t132618 = true := by
  dsimp only [t132618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169360_ok,t169361_ok,t169362_ok]
  decide +kernel
def t132617 : CertTree := (.branch false t169356 [(2,t169357),(5,t169358),(7,t169359)])
theorem t132617_ok : checkTreeNode 11 72 11 [1,8,0,6,7,0,4,0,3,2] [10] [] t132617 = true := by
  dsimp only [t132617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169356_ok,t169357_ok,t169358_ok,t169359_ok]
  decide +kernel
def t132616 : CertTree := (.conflictDup 3 5 7 10)
theorem t132616_ok : checkTreeNode 11 72 11 [1,0,7,6,9,8,4,10,3,2] [] [] t132616 = true := by
  decide +kernel
def t132615 : CertTree := (.conflictDup 1 3 4 6)
theorem t132615_ok : checkTreeNode 11 72 11 [1,10,7,6,9,8,4,0,3,2] [] [] t132615 = true := by
  decide +kernel
def t132614 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t132614_ok : checkTreeNode 11 72 11 [1,0,7,6,9,8,4,0,3,2] [10] [] t132614 = true := by
  decide +kernel
def t132613 : CertTree := (.branch false t169353 [(4,t169354),(7,t169355)])
theorem t132613_ok : checkTreeNode 11 72 11 [1,9,7,6,0,8,4,0,3,2] [] [] t132613 = true := by
  dsimp only [t132613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169353_ok,t169354_ok,t169355_ok]
  decide +kernel
def t132612 : CertTree := (.branch false t169350 [(5,t169351),(7,t169352)])
theorem t132612_ok : checkTreeNode 11 72 11 [1,9,7,6,8,0,4,0,3,2] [] [] t132612 = true := by
  dsimp only [t132612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169350_ok,t169351_ok,t169352_ok]
  decide +kernel
def t132611 : CertTree := (.conflictDup 1 3 7 10)
theorem t132611_ok : checkTreeNode 11 72 11 [1,8,7,6,0,0,4,10,3,2] [] [] t132611 = true := by
  decide +kernel
def t132610 : CertTree := (.branch false t169347 [(4,t169348),(7,t169349)])
theorem t132610_ok : checkTreeNode 11 72 11 [1,8,7,6,0,10,4,0,3,2] [] [] t132610 = true := by
  dsimp only [t132610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169347_ok,t169348_ok,t169349_ok]
  decide +kernel
def t132609 : CertTree := (.conflictDup 0 3 3 5)
theorem t132609_ok : checkTreeNode 11 72 11 [1,8,7,6,10,0,4,0,3,2] [] [] t132609 = true := by
  decide +kernel
def t132608 : CertTree := (.dual 10002 [(1667,p 0xa94838f3c52902946),(1666,p 0x1a294a)] [])
theorem t132608_ok : checkTreeNode 11 72 11 [1,8,7,6,0,0,4,0,3,2] [10] [] t132608 = true := by
  decide +kernel
def t132607 : CertTree := (.conflictDup 5 7 7 10)
theorem t132607_ok : checkTreeNode 11 72 11 [1,7,0,6,0,10,4,9,3,2] [] [] t132607 = true := by
  decide +kernel
def t132606 : CertTree := (.conflictDup 3 5 6 9)
theorem t132606_ok : checkTreeNode 11 72 11 [1,7,0,6,10,0,4,9,3,2] [] [] t132606 = true := by
  decide +kernel
def t132605 : CertTree := (.conflictDup 0 3 6 10)
theorem t132605_ok : checkTreeNode 11 72 11 [1,7,10,6,0,0,4,9,3,2] [] [] t132605 = true := by
  decide +kernel
def t132604 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t132604_ok : checkTreeNode 11 72 11 [1,7,0,6,0,0,4,9,3,2] [10] [] t132604 = true := by
  decide +kernel
def t132603 : CertTree := (.conflictDup 5 7 7 9)
theorem t132603_ok : checkTreeNode 11 72 11 [1,7,0,6,0,9,4,10,3,2] [] [] t132603 = true := by
  decide +kernel
def t132602 : CertTree := (.branch false t169344 [(2,t169345),(7,t169346)])
theorem t132602_ok : checkTreeNode 11 72 11 [1,7,0,6,10,9,4,0,3,2] [] [] t132602 = true := by
  dsimp only [t132602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169344_ok,t169345_ok,t169346_ok]
  decide +kernel
def t132601 : CertTree := (.branch false t169341 [(4,t169342),(7,t169343)])
theorem t132601_ok : checkTreeNode 11 72 11 [1,7,10,6,0,9,4,0,3,2] [] [] t132601 = true := by
  dsimp only [t132601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169341_ok,t169342_ok,t169343_ok]
  decide +kernel
def t132600 : CertTree := (.branch false t169337 [(2,t169338),(4,t169339),(7,t169340)])
theorem t132600_ok : checkTreeNode 11 72 11 [1,7,0,6,0,9,4,0,3,2] [10] [] t132600 = true := by
  dsimp only [t132600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169337_ok,t169338_ok,t169339_ok,t169340_ok]
  decide +kernel
def t132599 : CertTree := (.conflictDup 3 5 7 10)
theorem t132599_ok : checkTreeNode 11 72 11 [1,7,0,6,9,0,4,10,3,2] [] [] t132599 = true := by
  decide +kernel
def t132598 : CertTree := (.branch false t169334 [(2,t169335),(7,t169336)])
theorem t132598_ok : checkTreeNode 11 72 11 [1,7,0,6,9,10,4,0,3,2] [] [] t132598 = true := by
  dsimp only [t132598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169334_ok,t169335_ok,t169336_ok]
  decide +kernel
def t132597 : CertTree := (.branch false t169331 [(5,t169332),(7,t169333)])
theorem t132597_ok : checkTreeNode 11 72 11 [1,7,10,6,9,0,4,0,3,2] [] [] t132597 = true := by
  dsimp only [t132597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169331_ok,t169332_ok,t169333_ok]
  decide +kernel
def t132596 : CertTree := (.branch false t169327 [(2,t169328),(5,t169329),(7,t169330)])
theorem t132596_ok : checkTreeNode 11 72 11 [1,7,0,6,9,0,4,0,3,2] [10] [] t132596 = true := by
  dsimp only [t132596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169327_ok,t169328_ok,t169329_ok,t169330_ok]
  decide +kernel
def t132595 : CertTree := (.conflictDup 2 4 7 10)
theorem t132595_ok : checkTreeNode 11 72 11 [1,7,9,6,0,0,4,10,3,2] [] [] t132595 = true := by
  decide +kernel
def t132594 : CertTree := (.branch false t169324 [(4,t169325),(7,t169326)])
theorem t132594_ok : checkTreeNode 11 72 11 [1,7,9,6,0,10,4,0,3,2] [] [] t132594 = true := by
  dsimp only [t132594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169324_ok,t169325_ok,t169326_ok]
  decide +kernel
def t132593 : CertTree := (.conflictDup 1 3 3 5)
theorem t132593_ok : checkTreeNode 11 72 11 [1,7,9,6,10,0,4,0,3,2] [] [] t132593 = true := by
  decide +kernel
def t132592 : CertTree := (.dual 10002 [(1667,p 0xa94838f3c52902946),(1666,p 0x1a294a)] [])
theorem t132592_ok : checkTreeNode 11 72 11 [1,7,9,6,0,0,4,0,3,2] [10] [] t132592 = true := by
  decide +kernel
def t132591 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t132591_ok : checkTreeNode 11 72 11 [1,7,0,6,0,0,4,10,3,2] [9] [] t132591 = true := by
  decide +kernel
def t132590 : CertTree := (.branch false t169320 [(2,t169321),(4,t169322),(7,t169323)])
theorem t132590_ok : checkTreeNode 11 72 11 [1,7,0,6,0,10,4,0,3,2] [9] [] t132590 = true := by
  dsimp only [t132590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169320_ok,t169321_ok,t169322_ok,t169323_ok]
  decide +kernel
def t132589 : CertTree := (.branch false t169316 [(2,t169317),(5,t169318),(7,t169319)])
theorem t132589_ok : checkTreeNode 11 72 11 [1,7,0,6,10,0,4,0,3,2] [9] [] t132589 = true := by
  dsimp only [t132589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169316_ok,t169317_ok,t169318_ok,t169319_ok]
  decide +kernel
def t132588 : CertTree := (.dual 10002 [(1667,p 0x54a41c79e2948),(3333,p 0x1a294a)] [])
theorem t132588_ok : checkTreeNode 11 72 11 [1,7,10,6,0,0,4,0,3,2] [9] [] t132588 = true := by
  decide +kernel
def t132587 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t132587_ok : checkTreeNode 11 72 11 [1,7,0,6,0,0,4,0,3,2] [10,9] [] t132587 = true := by
  decide +kernel
def t132586 : CertTree := (.conflictDup 4 6 7 10)
theorem t132586_ok : checkTreeNode 11 72 11 [1,0,6,0,8,7,4,10,3,2] [9] [] t132586 = true := by
  decide +kernel
def t132585 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882)] [])
theorem t132585_ok : checkTreeNode 11 72 11 [1,0,6,10,8,7,4,0,3,2] [9] [] t132585 = true := by
  decide +kernel
def t132584 : CertTree := (.conflictDup 0 2 5 7)
theorem t132584_ok : checkTreeNode 11 72 11 [1,10,6,0,8,7,4,0,3,2] [9] [] t132584 = true := by
  decide +kernel
def t132583 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t132583_ok : checkTreeNode 11 72 11 [1,0,6,0,8,7,4,0,3,2] [10,9] [] t132583 = true := by
  decide +kernel
def t132582 : CertTree := (.conflictDup 3 5 6 9)
theorem t132582_ok : checkTreeNode 11 72 11 [1,0,6,8,9,7,4,10,3,2] [] [] t132582 = true := by
  decide +kernel
def t132581 : CertTree := (.conflictDup 0 2 5 7)
theorem t132581_ok : checkTreeNode 11 72 11 [1,10,6,8,9,7,4,0,3,2] [] [] t132581 = true := by
  decide +kernel
def t132580 : CertTree := (.dual 5001 [(682,p 0x2a520e2106122082),(227,p 0x21080e1882)] [])
theorem t132580_ok : checkTreeNode 11 72 11 [1,0,6,8,9,7,4,0,3,2] [10] [] t132580 = true := by
  decide +kernel
def t132579 : CertTree := (.advance 5 7 t169315)
theorem t132579_ok : checkTreeNode 11 72 11 [1,9,6,8,0,7,4,0,3,2] [] [] t132579 = true := by
  dsimp only [t132579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169315_ok]
  decide +kernel
def t132578 : CertTree := (.conflictDup 0 3 7 10)
theorem t132578_ok : checkTreeNode 11 72 11 [1,8,6,0,0,7,4,10,3,2] [] [] t132578 = true := by
  decide +kernel
def t132577 : CertTree := (.advance 5 7 t169314)
theorem t132577_ok : checkTreeNode 11 72 11 [1,8,6,0,10,7,4,0,3,2] [] [] t132577 = true := by
  dsimp only [t132577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169314_ok]
  decide +kernel
def t132576 : CertTree := (.advance 5 7 t169313)
theorem t132576_ok : checkTreeNode 11 72 11 [1,8,6,10,0,7,4,0,3,2] [] [] t132576 = true := by
  dsimp only [t132576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169313_ok]
  decide +kernel
def t132575 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t132575_ok : checkTreeNode 11 72 11 [1,8,6,0,0,7,4,0,3,2] [10] [] t132575 = true := by
  decide +kernel
def t132574 : CertTree := (.conflictDup 4 6 7 10)
theorem t132574_ok : checkTreeNode 11 72 11 [1,0,6,0,7,8,4,10,3,2] [9] [] t132574 = true := by
  decide +kernel
def t132573 : CertTree := (.dual 10 [(1,p 0x54a41c520c2105162882)] [])
theorem t132573_ok : checkTreeNode 11 72 11 [1,0,6,10,7,8,4,0,3,2] [9] [] t132573 = true := by
  decide +kernel
def t132572 : CertTree := (.advance 0 2 t169312)
theorem t132572_ok : checkTreeNode 11 72 11 [1,10,6,0,7,8,4,0,3,2] [9] [] t132572 = true := by
  dsimp only [t132572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169312_ok]
  decide +kernel
def t132571 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t132571_ok : checkTreeNode 11 72 11 [1,0,6,0,7,8,4,0,3,2] [10,9] [] t132571 = true := by
  decide +kernel
def t132570 : CertTree := (.conflictDup 3 5 7 10)
theorem t132570_ok : checkTreeNode 11 72 11 [1,0,6,8,7,9,4,10,3,2] [] [] t132570 = true := by
  decide +kernel
def t132569 : CertTree := (.conflictDup 1 3 4 6)
theorem t132569_ok : checkTreeNode 11 72 11 [1,10,6,8,7,9,4,0,3,2] [] [] t132569 = true := by
  decide +kernel
def t132568 : CertTree := (.dual 5001 [(682,p 0x2a520e2106122082),(227,p 0x21080e1882)] [])
theorem t132568_ok : checkTreeNode 11 72 11 [1,0,6,8,7,9,4,0,3,2] [10] [] t132568 = true := by
  decide +kernel
def t132567 : CertTree := (.conflictDup 0 3 7 10)
theorem t132567_ok : checkTreeNode 11 72 11 [1,8,6,0,7,0,4,10,3,2] [] [] t132567 = true := by
  decide +kernel
def t132566 : CertTree := (.conflictDup 1 3 5 7)
theorem t132566_ok : checkTreeNode 11 72 11 [1,8,6,0,7,10,4,0,3,2] [] [] t132566 = true := by
  decide +kernel
def t132565 : CertTree := (.branch false t169309 [(5,t169310),(7,t169311)])
theorem t132565_ok : checkTreeNode 11 72 11 [1,8,6,10,7,0,4,0,3,2] [] [] t132565 = true := by
  dsimp only [t132565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169309_ok,t169310_ok,t169311_ok]
  decide +kernel
def t132564 : CertTree := (.branch false t169305 [(3,t169306),(5,t169307),(7,t169308)])
theorem t132564_ok : checkTreeNode 11 72 11 [1,8,6,0,7,0,4,0,3,2] [10] [] t132564 = true := by
  dsimp only [t132564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169305_ok,t169306_ok,t169307_ok,t169308_ok]
  decide +kernel
def t132563 : CertTree := (.conflictDup 5 7 7 9)
theorem t132563_ok : checkTreeNode 11 72 11 [1,0,6,0,7,9,4,10,3,2] [8] [] t132563 = true := by
  decide +kernel
def t132562 : CertTree := (.conflictDup 2 4 4 6)
theorem t132562_ok : checkTreeNode 11 72 11 [1,0,6,10,7,9,4,0,3,2] [8] [] t132562 = true := by
  decide +kernel
def t132561 : CertTree := (.conflictDup 1 3 4 6)
theorem t132561_ok : checkTreeNode 11 72 11 [1,10,6,0,7,9,4,0,3,2] [8] [] t132561 = true := by
  decide +kernel
def t132560 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t132560_ok : checkTreeNode 11 72 11 [1,0,6,0,7,9,4,0,3,2] [10,8] [] t132560 = true := by
  decide +kernel
def t132559 : CertTree := (.conflictDup 2 4 7 9)
theorem t132559_ok : checkTreeNode 11 72 11 [1,0,6,7,9,8,4,10,3,2] [] [] t132559 = true := by
  decide +kernel
def t132558 : CertTree := (.conflictDup 0 3 4 6)
theorem t132558_ok : checkTreeNode 11 72 11 [1,10,6,7,9,8,4,0,3,2] [] [] t132558 = true := by
  decide +kernel
def t132557 : CertTree := (.dual 5001 [(682,p 0x2a520e2106122082),(227,p 0x21080e1882)] [])
theorem t132557_ok : checkTreeNode 11 72 11 [1,0,6,7,9,8,4,0,3,2] [10] [] t132557 = true := by
  decide +kernel
def t132556 : CertTree := (.branch false t169302 [(4,t169303),(7,t169304)])
theorem t132556_ok : checkTreeNode 11 72 11 [1,9,6,7,0,8,4,0,3,2] [] [] t132556 = true := by
  dsimp only [t132556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169302_ok,t169303_ok,t169304_ok]
  decide +kernel
def t132555 : CertTree := (.conflictDup 0 3 7 10)
theorem t132555_ok : checkTreeNode 11 72 11 [1,8,6,7,0,0,4,10,3,2] [] [] t132555 = true := by
  decide +kernel
def t132554 : CertTree := (.conflictDup 1 3 5 7)
theorem t132554_ok : checkTreeNode 11 72 11 [1,8,6,7,0,10,4,0,3,2] [] [] t132554 = true := by
  decide +kernel
def t132553 : CertTree := (.branch false t169299 [(5,t169300),(7,t169301)])
theorem t132553_ok : checkTreeNode 11 72 11 [1,8,6,7,10,0,4,0,3,2] [] [] t132553 = true := by
  dsimp only [t132553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169299_ok,t169300_ok,t169301_ok]
  decide +kernel
def t132552 : CertTree := (.dual 10002 [(1667,p 0x54a41c79e2948),(3333,p 0x1a294a)] [])
theorem t132552_ok : checkTreeNode 11 72 11 [1,8,6,7,0,0,4,0,3,2] [10] [] t132552 = true := by
  decide +kernel
def t132551 : CertTree := (.conflictDup 1 3 7 9)
theorem t132551_ok : checkTreeNode 11 72 11 [1,7,6,0,9,0,4,10,3,2] [] [] t132551 = true := by
  decide +kernel
def t132550 : CertTree := (.conflictDup 0 3 5 7)
theorem t132550_ok : checkTreeNode 11 72 11 [1,7,6,0,9,10,4,0,3,2] [] [] t132550 = true := by
  decide +kernel
def t132549 : CertTree := (.branch false t169296 [(5,t169297),(7,t169298)])
theorem t132549_ok : checkTreeNode 11 72 11 [1,7,6,10,9,0,4,0,3,2] [] [] t132549 = true := by
  dsimp only [t132549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169296_ok,t169297_ok,t169298_ok]
  decide +kernel
def t132548 : CertTree := (.dual 6 [(1,p 0x2a520e3c731458a41842082102)] [])
theorem t132548_ok : checkTreeNode 11 72 11 [1,7,6,0,9,0,4,0,3,2] [10] [] t132548 = true := by
  decide +kernel
def t132547 : CertTree := (.conflictDup 2 4 7 10)
theorem t132547_ok : checkTreeNode 11 72 11 [1,7,6,9,0,0,4,10,3,2] [] [] t132547 = true := by
  decide +kernel
def t132546 : CertTree := (.conflictDup 0 3 5 7)
theorem t132546_ok : checkTreeNode 11 72 11 [1,7,6,9,0,10,4,0,3,2] [] [] t132546 = true := by
  decide +kernel
def t132545 : CertTree := (.branch false t169293 [(5,t169294),(7,t169295)])
theorem t132545_ok : checkTreeNode 11 72 11 [1,7,6,9,10,0,4,0,3,2] [] [] t132545 = true := by
  dsimp only [t132545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169293_ok,t169294_ok,t169295_ok]
  decide +kernel
def t132544 : CertTree := (.dual 10002 [(1667,p 0x54a41c79e2948),(3333,p 0x1a294a)] [])
theorem t132544_ok : checkTreeNode 11 72 11 [1,7,6,9,0,0,4,0,3,2] [10] [] t132544 = true := by
  decide +kernel
def t92881 : CertTree := (.conflictDup 3 5 7 10)
theorem t92881_ok : checkTreeNode 11 72 10 [1,0,0,6,8,7,4,9,3,2] [] [] t92881 = true := by
  decide +kernel
def t92880 : CertTree := (.conflictDup 2 4 4 6)
theorem t92880_ok : checkTreeNode 11 72 10 [1,0,9,6,8,7,4,0,3,2] [] [] t92880 = true := by
  decide +kernel
def t92879 : CertTree := (.advance 0 2 t132631)
theorem t92879_ok : checkTreeNode 11 72 10 [1,9,0,6,8,7,4,0,3,2] [] [] t92879 = true := by
  dsimp only [t92879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132631_ok]
  decide +kernel
def t92878 : CertTree := (.dual 9999 [(667,p 0xa9483894185962082),(666,p 0xa9483884185922082),(1334,p 0x1084)] [])
theorem t92878_ok : checkTreeNode 11 72 10 [1,0,0,6,8,7,4,0,3,2] [9] [] t92878 = true := by
  decide +kernel
def t92877 : CertTree := (.conflictDup 2 4 7 10)
theorem t92877_ok : checkTreeNode 11 72 10 [1,0,8,6,0,7,4,9,3,2] [] [] t92877 = true := by
  decide +kernel
def t92876 : CertTree := (.branch false t132628 [(1,t132629),(7,t132630)])
theorem t92876_ok : checkTreeNode 11 72 10 [1,0,8,6,9,7,4,0,3,2] [] [] t92876 = true := by
  dsimp only [t92876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132628_ok,t132629_ok,t132630_ok]
  decide +kernel
def t92875 : CertTree := (.advance 0 2 t132627)
theorem t92875_ok : checkTreeNode 11 72 10 [1,9,8,6,0,7,4,0,3,2] [] [] t92875 = true := by
  dsimp only [t92875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132627_ok]
  decide +kernel
def t92874 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394818a3122082),(1,p 0x14a50a1082)] [])
theorem t92874_ok : checkTreeNode 11 72 10 [1,0,8,6,0,7,4,0,3,2] [9] [] t92874 = true := by
  decide +kernel
def t92873 : CertTree := (.branch false t132623 [(2,t132624),(4,t132625),(7,t132626)])
theorem t92873_ok : checkTreeNode 11 72 10 [1,8,0,6,0,7,4,0,3,2] [] [] t92873 = true := by
  dsimp only [t92873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132623_ok,t132624_ok,t132625_ok,t132626_ok]
  decide +kernel
def t92872 : CertTree := (.conflictDup 5 7 7 9)
theorem t92872_ok : checkTreeNode 11 72 10 [1,0,0,6,7,8,4,9,3,2] [] [] t92872 = true := by
  decide +kernel
def t92871 : CertTree := (.conflictDup 2 4 4 6)
theorem t92871_ok : checkTreeNode 11 72 10 [1,0,9,6,7,8,4,0,3,2] [] [] t92871 = true := by
  decide +kernel
def t92870 : CertTree := (.advance 0 2 t132622)
theorem t92870_ok : checkTreeNode 11 72 10 [1,9,0,6,7,8,4,0,3,2] [] [] t92870 = true := by
  dsimp only [t92870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132622_ok]
  decide +kernel
def t92869 : CertTree := (.dual 9999 [(667,p 0xa9483894185962082),(666,p 0xa9483884185922082),(1334,p 0x1084)] [])
theorem t92869_ok : checkTreeNode 11 72 10 [1,0,0,6,7,8,4,0,3,2] [9] [] t92869 = true := by
  decide +kernel
def t92868 : CertTree := (.conflictDup 2 4 7 10)
theorem t92868_ok : checkTreeNode 11 72 10 [1,0,8,6,7,0,4,9,3,2] [] [] t92868 = true := by
  decide +kernel
def t92867 : CertTree := (.conflictDup 3 5 5 7)
theorem t92867_ok : checkTreeNode 11 72 10 [1,0,8,6,7,9,4,0,3,2] [] [] t92867 = true := by
  decide +kernel
def t92866 : CertTree := (.advance 0 2 t132621)
theorem t92866_ok : checkTreeNode 11 72 10 [1,9,8,6,7,0,4,0,3,2] [] [] t92866 = true := by
  dsimp only [t92866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132621_ok]
  decide +kernel
def t92865 : CertTree := (.dual 6 [(1,p 0x1529071e398a18c4122082)] [])
theorem t92865_ok : checkTreeNode 11 72 10 [1,0,8,6,7,0,4,0,3,2] [9] [] t92865 = true := by
  decide +kernel
def t92864 : CertTree := (.branch false t132617 [(2,t132618),(5,t132619),(7,t132620)])
theorem t92864_ok : checkTreeNode 11 72 10 [1,8,0,6,7,0,4,0,3,2] [] [] t92864 = true := by
  dsimp only [t92864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132617_ok,t132618_ok,t132619_ok,t132620_ok]
  decide +kernel
def t92863 : CertTree := (.conflictDup 5 7 7 9)
theorem t92863_ok : checkTreeNode 11 72 10 [1,0,7,6,0,8,4,9,3,2] [] [] t92863 = true := by
  decide +kernel
def t92862 : CertTree := (.branch false t132614 [(1,t132615),(7,t132616)])
theorem t92862_ok : checkTreeNode 11 72 10 [1,0,7,6,9,8,4,0,3,2] [] [] t92862 = true := by
  dsimp only [t92862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132614_ok,t132615_ok,t132616_ok]
  decide +kernel
def t92861 : CertTree := (.advance 0 2 t132613)
theorem t92861_ok : checkTreeNode 11 72 10 [1,9,7,6,0,8,4,0,3,2] [] [] t92861 = true := by
  dsimp only [t92861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132613_ok]
  decide +kernel
def t92860 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394818a3122082),(1,p 0x14a50a1082)] [])
theorem t92860_ok : checkTreeNode 11 72 10 [1,0,7,6,0,8,4,0,3,2] [9] [] t92860 = true := by
  decide +kernel
def t92859 : CertTree := (.conflictDup 3 5 7 10)
theorem t92859_ok : checkTreeNode 11 72 10 [1,0,7,6,8,0,4,9,3,2] [] [] t92859 = true := by
  decide +kernel
def t92858 : CertTree := (.conflictDup 2 4 5 7)
theorem t92858_ok : checkTreeNode 11 72 10 [1,0,7,6,8,9,4,0,3,2] [] [] t92858 = true := by
  decide +kernel
def t92857 : CertTree := (.advance 0 2 t132612)
theorem t92857_ok : checkTreeNode 11 72 10 [1,9,7,6,8,0,4,0,3,2] [] [] t92857 = true := by
  dsimp only [t92857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132612_ok]
  decide +kernel
def t92856 : CertTree := (.dual 6 [(1,p 0x1529071e398a18c4122082)] [])
theorem t92856_ok : checkTreeNode 11 72 10 [1,0,7,6,8,0,4,0,3,2] [9] [] t92856 = true := by
  decide +kernel
def t92855 : CertTree := (.branch false t132608 [(4,t132609),(5,t132610),(7,t132611)])
theorem t92855_ok : checkTreeNode 11 72 10 [1,8,7,6,0,0,4,0,3,2] [] [] t92855 = true := by
  dsimp only [t92855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132608_ok,t132609_ok,t132610_ok,t132611_ok]
  decide +kernel
def t92854 : CertTree := (.branch false t132604 [(2,t132605),(4,t132606),(5,t132607)])
theorem t92854_ok : checkTreeNode 11 72 10 [1,7,0,6,0,0,4,9,3,2] [] [] t92854 = true := by
  dsimp only [t92854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132604_ok,t132605_ok,t132606_ok,t132607_ok]
  decide +kernel
def t92853 : CertTree := (.branch false t132600 [(2,t132601),(4,t132602),(7,t132603)])
theorem t92853_ok : checkTreeNode 11 72 10 [1,7,0,6,0,9,4,0,3,2] [] [] t92853 = true := by
  dsimp only [t92853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132600_ok,t132601_ok,t132602_ok,t132603_ok]
  decide +kernel
def t92852 : CertTree := (.branch false t132596 [(2,t132597),(5,t132598),(7,t132599)])
theorem t92852_ok : checkTreeNode 11 72 10 [1,7,0,6,9,0,4,0,3,2] [] [] t92852 = true := by
  dsimp only [t92852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132596_ok,t132597_ok,t132598_ok,t132599_ok]
  decide +kernel
def t92851 : CertTree := (.branch false t132592 [(4,t132593),(5,t132594),(7,t132595)])
theorem t92851_ok : checkTreeNode 11 72 10 [1,7,9,6,0,0,4,0,3,2] [] [] t92851 = true := by
  dsimp only [t92851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132592_ok,t132593_ok,t132594_ok,t132595_ok]
  decide +kernel
def t92850 : CertTree := (.branch false t132587 [(2,t132588),(4,t132589),(5,t132590),(7,t132591)])
theorem t92850_ok : checkTreeNode 11 72 10 [1,7,0,6,0,0,4,0,3,2] [9] [] t92850 = true := by
  dsimp only [t92850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132587_ok,t132588_ok,t132589_ok,t132590_ok,t132591_ok]
  decide +kernel
def t92849 : CertTree := (.dual 9998 [(833,p 0xf1883122082),(2500,p 0x10840a1082)] [])
theorem t92849_ok : checkTreeNode 11 72 10 [1,0,6,0,8,7,4,9,3,2] [] [] t92849 = true := by
  decide +kernel
def t92848 : CertTree := (.conflictDup 2 4 4 6)
theorem t92848_ok : checkTreeNode 11 72 10 [1,0,6,9,8,7,4,0,3,2] [] [] t92848 = true := by
  decide +kernel
def t92847 : CertTree := (.conflictDup 1 3 4 6)
theorem t92847_ok : checkTreeNode 11 72 10 [1,9,6,0,8,7,4,0,3,2] [] [] t92847 = true := by
  decide +kernel
def t92846 : CertTree := (.branch false t132583 [(1,t132584),(3,t132585),(7,t132586)])
theorem t92846_ok : checkTreeNode 11 72 10 [1,0,6,0,8,7,4,0,3,2] [9] [] t92846 = true := by
  dsimp only [t92846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132583_ok,t132584_ok,t132585_ok,t132586_ok]
  decide +kernel
def t92845 : CertTree := (.conflictDup 2 4 7 10)
theorem t92845_ok : checkTreeNode 11 72 10 [1,0,6,8,0,7,4,9,3,2] [] [] t92845 = true := by
  decide +kernel
def t92844 : CertTree := (.branch false t132580 [(1,t132581),(7,t132582)])
theorem t92844_ok : checkTreeNode 11 72 10 [1,0,6,8,9,7,4,0,3,2] [] [] t92844 = true := by
  dsimp only [t92844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132580_ok,t132581_ok,t132582_ok]
  decide +kernel
def t92843 : CertTree := (.advance 0 2 t132579)
theorem t92843_ok : checkTreeNode 11 72 10 [1,9,6,8,0,7,4,0,3,2] [] [] t92843 = true := by
  dsimp only [t92843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132579_ok]
  decide +kernel
def t92842 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394818a3122082),(1,p 0x14a50a1082)] [])
theorem t92842_ok : checkTreeNode 11 72 10 [1,0,6,8,0,7,4,0,3,2] [9] [] t92842 = true := by
  decide +kernel
def t92841 : CertTree := (.branch false t132575 [(3,t132576),(4,t132577),(7,t132578)])
theorem t92841_ok : checkTreeNode 11 72 10 [1,8,6,0,0,7,4,0,3,2] [] [] t92841 = true := by
  dsimp only [t92841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132575_ok,t132576_ok,t132577_ok,t132578_ok]
  decide +kernel
def t92840 : CertTree := (.conflictDup 5 7 7 10)
theorem t92840_ok : checkTreeNode 11 72 10 [1,0,6,0,7,9,4,8,3,2] [] [] t92840 = true := by
  decide +kernel
def t92839 : CertTree := (.conflictDup 2 4 6 9)
theorem t92839_ok : checkTreeNode 11 72 10 [1,0,6,9,7,0,4,8,3,2] [] [] t92839 = true := by
  decide +kernel
def t92838 : CertTree := (.conflictDup 1 3 6 9)
theorem t92838_ok : checkTreeNode 11 72 10 [1,9,6,0,7,0,4,8,3,2] [] [] t92838 = true := by
  decide +kernel
def t92837 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92837_ok : checkTreeNode 11 72 10 [1,0,6,0,7,0,4,8,3,2] [9] [] t92837 = true := by
  decide +kernel
def t92836 : CertTree := (.conflictDup 5 7 7 9)
theorem t92836_ok : checkTreeNode 11 72 10 [1,0,6,0,7,8,4,9,3,2] [] [] t92836 = true := by
  decide +kernel
def t92835 : CertTree := (.conflictDup 2 4 4 6)
theorem t92835_ok : checkTreeNode 11 72 10 [1,0,6,9,7,8,4,0,3,2] [] [] t92835 = true := by
  decide +kernel
def t92834 : CertTree := (.conflictDup 1 3 4 6)
theorem t92834_ok : checkTreeNode 11 72 10 [1,9,6,0,7,8,4,0,3,2] [] [] t92834 = true := by
  decide +kernel
def t92833 : CertTree := (.branch false t132571 [(1,t132572),(3,t132573),(7,t132574)])
theorem t92833_ok : checkTreeNode 11 72 10 [1,0,6,0,7,8,4,0,3,2] [9] [] t92833 = true := by
  dsimp only [t92833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132571_ok,t132572_ok,t132573_ok,t132574_ok]
  decide +kernel
def t92832 : CertTree := (.conflictDup 2 4 7 10)
theorem t92832_ok : checkTreeNode 11 72 10 [1,0,6,8,7,0,4,9,3,2] [] [] t92832 = true := by
  decide +kernel
def t92831 : CertTree := (.branch false t132568 [(1,t132569),(7,t132570)])
theorem t92831_ok : checkTreeNode 11 72 10 [1,0,6,8,7,9,4,0,3,2] [] [] t92831 = true := by
  dsimp only [t92831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132568_ok,t132569_ok,t132570_ok]
  decide +kernel
def t92830 : CertTree := (.conflictDup 1 3 3 5)
theorem t92830_ok : checkTreeNode 11 72 10 [1,9,6,8,7,0,4,0,3,2] [] [] t92830 = true := by
  decide +kernel
def t92829 : CertTree := (.dual 6 [(1,p 0x1529071e398a18c4122082)] [])
theorem t92829_ok : checkTreeNode 11 72 10 [1,0,6,8,7,0,4,0,3,2] [9] [] t92829 = true := by
  decide +kernel
def t92828 : CertTree := (.branch false t132564 [(3,t132565),(5,t132566),(7,t132567)])
theorem t92828_ok : checkTreeNode 11 72 10 [1,8,6,0,7,0,4,0,3,2] [] [] t92828 = true := by
  dsimp only [t92828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132564_ok,t132565_ok,t132566_ok,t132567_ok]
  decide +kernel
def t92827 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92827_ok : checkTreeNode 11 72 10 [1,0,6,0,7,0,4,9,3,2] [8] [] t92827 = true := by
  decide +kernel
def t92826 : CertTree := (.branch false t132560 [(1,t132561),(3,t132562),(7,t132563)])
theorem t92826_ok : checkTreeNode 11 72 10 [1,0,6,0,7,9,4,0,3,2] [8] [] t92826 = true := by
  dsimp only [t92826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132560_ok,t132561_ok,t132562_ok,t132563_ok]
  decide +kernel
def t92825 : CertTree := (.dual 6 [(1,p 0x1529071e398a18c4122082)] [])
theorem t92825_ok : checkTreeNode 11 72 10 [1,0,6,9,7,0,4,0,3,2] [8] [] t92825 = true := by
  decide +kernel
def t92824 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c731458a41842082102),(3333,p 0x318c)] [])
theorem t92824_ok : checkTreeNode 11 72 10 [1,9,6,0,7,0,4,0,3,2] [8] [] t92824 = true := by
  decide +kernel
def t92823 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t92823_ok : checkTreeNode 11 72 10 [1,0,6,0,7,0,4,0,3,2] [9,8] [] t92823 = true := by
  decide +kernel
def t92822 : CertTree := (.conflictDup 5 7 7 9)
theorem t92822_ok : checkTreeNode 11 72 10 [1,0,6,7,0,8,4,9,3,2] [] [] t92822 = true := by
  decide +kernel
def t92821 : CertTree := (.branch false t132557 [(1,t132558),(7,t132559)])
theorem t92821_ok : checkTreeNode 11 72 10 [1,0,6,7,9,8,4,0,3,2] [] [] t92821 = true := by
  dsimp only [t92821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132557_ok,t132558_ok,t132559_ok]
  decide +kernel
def t92820 : CertTree := (.advance 0 2 t132556)
theorem t92820_ok : checkTreeNode 11 72 10 [1,9,6,7,0,8,4,0,3,2] [] [] t92820 = true := by
  dsimp only [t92820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132556_ok]
  decide +kernel
def t92819 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394818a3122082),(1,p 0x14a50a1082)] [])
theorem t92819_ok : checkTreeNode 11 72 10 [1,0,6,7,0,8,4,0,3,2] [9] [] t92819 = true := by
  decide +kernel
def t92818 : CertTree := (.conflictDup 2 4 6 8)
theorem t92818_ok : checkTreeNode 11 72 10 [1,0,6,7,8,0,4,9,3,2] [] [] t92818 = true := by
  decide +kernel
def t92817 : CertTree := (.conflictDup 2 4 5 7)
theorem t92817_ok : checkTreeNode 11 72 10 [1,0,6,7,8,9,4,0,3,2] [] [] t92817 = true := by
  decide +kernel
def t92816 : CertTree := (.conflictDup 1 3 3 5)
theorem t92816_ok : checkTreeNode 11 72 10 [1,9,6,7,8,0,4,0,3,2] [] [] t92816 = true := by
  decide +kernel
def t92815 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t92815_ok : checkTreeNode 11 72 10 [1,0,6,7,8,0,4,0,3,2] [9] [] t92815 = true := by
  decide +kernel
def t92814 : CertTree := (.branch false t132552 [(4,t132553),(5,t132554),(7,t132555)])
theorem t92814_ok : checkTreeNode 11 72 10 [1,8,6,7,0,0,4,0,3,2] [] [] t92814 = true := by
  dsimp only [t92814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132552_ok,t132553_ok,t132554_ok,t132555_ok]
  decide +kernel
def t92813 : CertTree := (.conflictDup 0 3 7 10)
theorem t92813_ok : checkTreeNode 11 72 10 [1,7,6,0,0,0,4,9,3,2] [] [] t92813 = true := by
  decide +kernel
def t92812 : CertTree := (.conflictDup 1 3 5 7)
theorem t92812_ok : checkTreeNode 11 72 10 [1,7,6,0,0,9,4,0,3,2] [] [] t92812 = true := by
  decide +kernel
def t92811 : CertTree := (.branch false t132548 [(3,t132549),(5,t132550),(7,t132551)])
theorem t92811_ok : checkTreeNode 11 72 10 [1,7,6,0,9,0,4,0,3,2] [] [] t92811 = true := by
  dsimp only [t92811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132548_ok,t132549_ok,t132550_ok,t132551_ok]
  decide +kernel
def t92810 : CertTree := (.branch false t132544 [(4,t132545),(5,t132546),(7,t132547)])
theorem t92810_ok : checkTreeNode 11 72 10 [1,7,6,9,0,0,4,0,3,2] [] [] t92810 = true := by
  dsimp only [t92810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132544_ok,t132545_ok,t132546_ok,t132547_ok]
  decide +kernel
def t92809 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e58841842082102),(2857,p 0x6962108)] [])
theorem t92809_ok : checkTreeNode 11 72 10 [1,7,6,0,0,0,4,0,3,2] [9] [] t92809 = true := by
  decide +kernel
def t56148 : CertTree := (.conflictDup 5 7 7 9)
theorem t56148_ok : checkTreeNode 11 72 9 [1,0,0,6,0,7,4,8,3,2] [] [] t56148 = true := by
  decide +kernel
def t56147 : CertTree := (.branch false t92878 [(1,t92879),(2,t92880),(7,t92881)])
theorem t56147_ok : checkTreeNode 11 72 9 [1,0,0,6,8,7,4,0,3,2] [] [] t56147 = true := by
  dsimp only [t56147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92878_ok,t92879_ok,t92880_ok,t92881_ok]
  decide +kernel
def t56146 : CertTree := (.branch false t92874 [(1,t92875),(4,t92876),(7,t92877)])
theorem t56146_ok : checkTreeNode 11 72 9 [1,0,8,6,0,7,4,0,3,2] [] [] t56146 = true := by
  dsimp only [t56146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92874_ok,t92875_ok,t92876_ok,t92877_ok]
  decide +kernel
def t56145 : CertTree := (.advance 0 2 t92873)
theorem t56145_ok : checkTreeNode 11 72 9 [1,8,0,6,0,7,4,0,3,2] [] [] t56145 = true := by
  dsimp only [t56145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92873_ok]
  decide +kernel
def t56144 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72906922082),(1,p 0x529438a1082)] [])
theorem t56144_ok : checkTreeNode 11 72 9 [1,0,0,6,0,7,4,0,3,2] [8] [] t56144 = true := by
  decide +kernel
def t56143 : CertTree := (.conflictDup 3 5 7 10)
theorem t56143_ok : checkTreeNode 11 72 9 [1,0,0,6,7,0,4,8,3,2] [] [] t56143 = true := by
  decide +kernel
def t56142 : CertTree := (.branch false t92869 [(1,t92870),(2,t92871),(7,t92872)])
theorem t56142_ok : checkTreeNode 11 72 9 [1,0,0,6,7,8,4,0,3,2] [] [] t56142 = true := by
  dsimp only [t56142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92869_ok,t92870_ok,t92871_ok,t92872_ok]
  decide +kernel
def t56141 : CertTree := (.branch false t92865 [(1,t92866),(5,t92867),(7,t92868)])
theorem t56141_ok : checkTreeNode 11 72 9 [1,0,8,6,7,0,4,0,3,2] [] [] t56141 = true := by
  dsimp only [t56141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92865_ok,t92866_ok,t92867_ok,t92868_ok]
  decide +kernel
def t56140 : CertTree := (.advance 0 2 t92864)
theorem t56140_ok : checkTreeNode 11 72 9 [1,8,0,6,7,0,4,0,3,2] [] [] t56140 = true := by
  dsimp only [t56140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92864_ok]
  decide +kernel
def t56139 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t56139_ok : checkTreeNode 11 72 9 [1,0,0,6,7,0,4,0,3,2] [8] [] t56139 = true := by
  decide +kernel
def t56138 : CertTree := (.conflictDup 2 4 7 10)
theorem t56138_ok : checkTreeNode 11 72 9 [1,0,7,6,0,0,4,8,3,2] [] [] t56138 = true := by
  decide +kernel
def t56137 : CertTree := (.branch false t92860 [(1,t92861),(4,t92862),(7,t92863)])
theorem t56137_ok : checkTreeNode 11 72 9 [1,0,7,6,0,8,4,0,3,2] [] [] t56137 = true := by
  dsimp only [t56137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92860_ok,t92861_ok,t92862_ok,t92863_ok]
  decide +kernel
def t56136 : CertTree := (.branch false t92856 [(1,t92857),(5,t92858),(7,t92859)])
theorem t56136_ok : checkTreeNode 11 72 9 [1,0,7,6,8,0,4,0,3,2] [] [] t56136 = true := by
  dsimp only [t56136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92856_ok,t92857_ok,t92858_ok,t92859_ok]
  decide +kernel
def t56135 : CertTree := (.advance 0 2 t92855)
theorem t56135_ok : checkTreeNode 11 72 9 [1,8,7,6,0,0,4,0,3,2] [] [] t56135 = true := by
  dsimp only [t56135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92855_ok]
  decide +kernel
def t56134 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e314814a3122082),(714,p 0xd14a50a1082)] [])
theorem t56134_ok : checkTreeNode 11 72 9 [1,0,7,6,0,0,4,0,3,2] [8] [] t56134 = true := by
  decide +kernel
def t56133 : CertTree := (.branch false t92850 [(2,t92851),(4,t92852),(5,t92853),(7,t92854)])
theorem t56133_ok : checkTreeNode 11 72 9 [1,7,0,6,0,0,4,0,3,2] [] [] t56133 = true := by
  dsimp only [t56133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92850_ok,t92851_ok,t92852_ok,t92853_ok,t92854_ok]
  decide +kernel
def t56132 : CertTree := (.conflictDup 5 7 7 9)
theorem t56132_ok : checkTreeNode 11 72 9 [1,0,6,0,0,7,4,8,3,2] [] [] t56132 = true := by
  decide +kernel
def t56131 : CertTree := (.branch false t92846 [(1,t92847),(3,t92848),(7,t92849)])
theorem t56131_ok : checkTreeNode 11 72 9 [1,0,6,0,8,7,4,0,3,2] [] [] t56131 = true := by
  dsimp only [t56131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92846_ok,t92847_ok,t92848_ok,t92849_ok]
  decide +kernel
def t56130 : CertTree := (.branch false t92842 [(1,t92843),(4,t92844),(7,t92845)])
theorem t56130_ok : checkTreeNode 11 72 9 [1,0,6,8,0,7,4,0,3,2] [] [] t56130 = true := by
  dsimp only [t56130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92842_ok,t92843_ok,t92844_ok,t92845_ok]
  decide +kernel
def t56129 : CertTree := (.advance 0 2 t92841)
theorem t56129_ok : checkTreeNode 11 72 9 [1,8,6,0,0,7,4,0,3,2] [] [] t56129 = true := by
  dsimp only [t56129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92841_ok]
  decide +kernel
def t56128 : CertTree := (.dual 5001 [(379,p 0x54a41c520c3cf1883122082),(227,p 0x54a41c420c3cb10830e1882),(909,p 0xb10840a1082)] [])
theorem t56128_ok : checkTreeNode 11 72 9 [1,0,6,0,0,7,4,0,3,2] [8] [] t56128 = true := by
  decide +kernel
def t56127 : CertTree := (.branch false t92837 [(1,t92838),(3,t92839),(5,t92840)])
theorem t56127_ok : checkTreeNode 11 72 9 [1,0,6,0,7,0,4,8,3,2] [] [] t56127 = true := by
  dsimp only [t56127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92837_ok,t92838_ok,t92839_ok,t92840_ok]
  decide +kernel
def t56126 : CertTree := (.branch false t92833 [(1,t92834),(3,t92835),(7,t92836)])
theorem t56126_ok : checkTreeNode 11 72 9 [1,0,6,0,7,8,4,0,3,2] [] [] t56126 = true := by
  dsimp only [t56126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92833_ok,t92834_ok,t92835_ok,t92836_ok]
  decide +kernel
def t56125 : CertTree := (.branch false t92829 [(1,t92830),(5,t92831),(7,t92832)])
theorem t56125_ok : checkTreeNode 11 72 9 [1,0,6,8,7,0,4,0,3,2] [] [] t56125 = true := by
  dsimp only [t56125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92829_ok,t92830_ok,t92831_ok,t92832_ok]
  decide +kernel
def t56124 : CertTree := (.advance 0 2 t92828)
theorem t56124_ok : checkTreeNode 11 72 9 [1,8,6,0,7,0,4,0,3,2] [] [] t56124 = true := by
  dsimp only [t56124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92828_ok]
  decide +kernel
def t56123 : CertTree := (.branch false t92823 [(1,t92824),(3,t92825),(5,t92826),(7,t92827)])
theorem t56123_ok : checkTreeNode 11 72 9 [1,0,6,0,7,0,4,0,3,2] [8] [] t56123 = true := by
  dsimp only [t56123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92823_ok,t92824_ok,t92825_ok,t92826_ok,t92827_ok]
  decide +kernel
def t56122 : CertTree := (.conflictDup 2 4 7 10)
theorem t56122_ok : checkTreeNode 11 72 9 [1,0,6,7,0,0,4,8,3,2] [] [] t56122 = true := by
  decide +kernel
def t56121 : CertTree := (.branch false t92819 [(1,t92820),(4,t92821),(7,t92822)])
theorem t56121_ok : checkTreeNode 11 72 9 [1,0,6,7,0,8,4,0,3,2] [] [] t56121 = true := by
  dsimp only [t56121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92819_ok,t92820_ok,t92821_ok,t92822_ok]
  decide +kernel
def t56120 : CertTree := (.branch false t92815 [(1,t92816),(5,t92817),(7,t92818)])
theorem t56120_ok : checkTreeNode 11 72 9 [1,0,6,7,8,0,4,0,3,2] [] [] t56120 = true := by
  dsimp only [t56120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92815_ok,t92816_ok,t92817_ok,t92818_ok]
  decide +kernel
def t56119 : CertTree := (.advance 0 2 t92814)
theorem t56119_ok : checkTreeNode 11 72 9 [1,8,6,7,0,0,4,0,3,2] [] [] t56119 = true := by
  dsimp only [t56119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92814_ok]
  decide +kernel
def t56118 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e314814a3122082),(714,p 0xd14a50a1082)] [])
theorem t56118_ok : checkTreeNode 11 72 9 [1,0,6,7,0,0,4,0,3,2] [8] [] t56118 = true := by
  decide +kernel
def t56117 : CertTree := (.branch false t92809 [(3,t92810),(4,t92811),(5,t92812),(7,t92813)])
theorem t56117_ok : checkTreeNode 11 72 9 [1,7,6,0,0,0,4,0,3,2] [] [] t56117 = true := by
  dsimp only [t56117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92809_ok,t92810_ok,t92811_ok,t92812_ok,t92813_ok]
  decide +kernel
def t28951 : CertTree := (.dual 10000 [(833,p 0x1134629048a1082),(1667,p 0xf2c529048a1082),(833,p 0xd2c529048a1082),(1667,p 0x34529448a1082)] [])
theorem t28951_ok : checkTreeNode 11 72 8 [1,0,0,6,0,0,4,7,3,2] [] [] t28951 = true := by
  decide +kernel
def t28950 : CertTree := (.branch false t56144 [(1,t56145),(2,t56146),(4,t56147),(7,t56148)])
theorem t28950_ok : checkTreeNode 11 72 8 [1,0,0,6,0,7,4,0,3,2] [] [] t28950 = true := by
  dsimp only [t28950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56144_ok,t56145_ok,t56146_ok,t56147_ok,t56148_ok]
  decide +kernel
def t28949 : CertTree := (.branch false t56139 [(1,t56140),(2,t56141),(5,t56142),(7,t56143)])
theorem t28949_ok : checkTreeNode 11 72 8 [1,0,0,6,7,0,4,0,3,2] [] [] t28949 = true := by
  dsimp only [t28949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56139_ok,t56140_ok,t56141_ok,t56142_ok,t56143_ok]
  decide +kernel
def t28948 : CertTree := (.branch false t56134 [(1,t56135),(4,t56136),(5,t56137),(7,t56138)])
theorem t28948_ok : checkTreeNode 11 72 8 [1,0,7,6,0,0,4,0,3,2] [] [] t28948 = true := by
  dsimp only [t28948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56134_ok,t56135_ok,t56136_ok,t56137_ok,t56138_ok]
  decide +kernel
def t28947 : CertTree := (.advance 0 2 t56133)
theorem t28947_ok : checkTreeNode 11 72 8 [1,7,0,6,0,0,4,0,3,2] [] [] t28947 = true := by
  dsimp only [t28947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56133_ok]
  decide +kernel
def t28946 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t28946_ok : checkTreeNode 11 72 8 [1,0,0,6,0,0,4,0,3,2] [7] [] t28946 = true := by
  decide +kernel
def t28945 : CertTree := (.dual 10000 [(1667,p 0x1134b10830e1882),(1666,p 0xf2cb10830a1082)] [])
theorem t28945_ok : checkTreeNode 11 72 8 [1,0,6,0,0,0,4,7,3,2] [] [] t28945 = true := by
  decide +kernel
def t28944 : CertTree := (.branch false t56128 [(1,t56129),(3,t56130),(4,t56131),(7,t56132)])
theorem t28944_ok : checkTreeNode 11 72 8 [1,0,6,0,0,7,4,0,3,2] [] [] t28944 = true := by
  dsimp only [t28944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56128_ok,t56129_ok,t56130_ok,t56131_ok,t56132_ok]
  decide +kernel
def t28943 : CertTree := (.branch false t56123 [(1,t56124),(3,t56125),(5,t56126),(7,t56127)])
theorem t28943_ok : checkTreeNode 11 72 8 [1,0,6,0,7,0,4,0,3,2] [] [] t28943 = true := by
  dsimp only [t28943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56123_ok,t56124_ok,t56125_ok,t56126_ok,t56127_ok]
  decide +kernel
def t28942 : CertTree := (.branch false t56118 [(1,t56119),(4,t56120),(5,t56121),(7,t56122)])
theorem t28942_ok : checkTreeNode 11 72 8 [1,0,6,7,0,0,4,0,3,2] [] [] t28942 = true := by
  dsimp only [t28942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56118_ok,t56119_ok,t56120_ok,t56121_ok,t56122_ok]
  decide +kernel
def t28941 : CertTree := (.advance 0 2 t56117)
theorem t28941_ok : checkTreeNode 11 72 8 [1,7,6,0,0,0,4,0,3,2] [] [] t28941 = true := by
  dsimp only [t28941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56117_ok]
  decide +kernel
def t28940 : CertTree := (.dual 20 [(2,p 0xa9483913cd1483122082),(1,p 0xa94838f3cb14830e1882),(1,p 0x3cb10840a1082),(1,p 0x34b10840a1082),(1,p 0x1a294a)] [])
theorem t28940_ok : checkTreeNode 11 72 8 [1,0,6,0,0,0,4,0,3,2] [7] [] t28940 = true := by
  decide +kernel
def t12077 : CertTree := (.branch false t28946 [(1,t28947),(2,t28948),(4,t28949),(5,t28950),(7,t28951)])
theorem t12077_ok : checkTreeNode 11 72 7 [1,0,0,6,0,0,4,0,3,2] [] [] t12077 = true := by
  dsimp only [t12077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28946_ok,t28947_ok,t28948_ok,t28949_ok,t28950_ok,t28951_ok]
  decide +kernel
def t12076 : CertTree := (.branch false t28940 [(1,t28941),(3,t28942),(4,t28943),(5,t28944),(7,t28945)])
theorem t12076_ok : checkTreeNode 11 72 7 [1,0,6,0,0,0,4,0,3,2] [] [] t12076 = true := by
  dsimp only [t12076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28940_ok,t28941_ok,t28942_ok,t28943_ok,t28944_ok,t28945_ok]
  decide +kernel
end Pure11L72
